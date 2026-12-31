From Candidate Require Import ProofBatch0095 ProofBatch0099 ProofBatch0098 ProofBatch0097 ProofBatch0096 ProofBatch0100 ProofBatch0102 ProofBatch0090 ProofBatch0054 ProofBatch0006 ProofBatch0000 ProofBatch0085 ProofBatch0067 ProofBatch0034 ProofBatch0002 ProofBatch0007 ProofBatch0062 ProofBatch0055 ProofBatch0057 ProofBatch0039 ProofBatch0013 ProofBatch0080 ProofBatch0003 ProofBatch0084 ProofBatch0024 ProofBatch0014 ProofBatch0086 ProofBatch0073 ProofBatch0021 ProofBatch0001 ProofBatch0032 ProofBatch0012 ProofBatch0043 ProofBatch0058 ProofBatch0011 ProofBatch0035 ProofBatch0081 ProofBatch0036 ProofBatch0066 ProofBatch0004 ProofBatch0082 ProofBatch0077 ProofBatch0040 ProofBatch0089 ProofBatch0094 ProofBatch0047 ProofBatch0044 ProofBatch0074 ProofBatch0046 ProofBatch0023 ProofBatch0056 ProofBatch0065 ProofBatch0051 ProofBatch0049 ProofBatch0045 ProofBatch0022 ProofBatch0083 ProofBatch0037 ProofBatch0018 ProofBatch0092 ProofBatch0091 ProofBatch0093 ProofBatch0101 ProofBatch0071 ProofBatch0078 ProofBatch0075 ProofBatch0019 ProofBatch0063 ProofBatch0061 ProofBatch0028 ProofBatch0072 ProofBatch0059 ProofBatch0064 ProofBatch0010 ProofBatch0026 ProofBatch0009 ProofBatch0025 ProofBatch0088 ProofBatch0076 ProofBatch0053 ProofBatch0069 ProofBatch0029 ProofBatch0005 ProofBatch0038 ProofBatch0008 ProofBatch0070 ProofBatch0041 ProofBatch0060 ProofBatch0087.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list.
Module Qblf.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QC9 Qbdr QHE QbcA QgW Qbbt QGC Q7r QbcD QdU QbcZ Qble QC8 Qat QZ QT QU QkL QbZ Qan Qaa Qao QaE Qgy Qa9 Qi0 Qai QJ Qab QY QnA QN QG Qa6.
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
Theorem YgtV input ctxt s0 k sys lower kb ev rec pre en x ls z val target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let a:=(ev+n2w 112)%w in let g:=set_locals ls(dec_clock x)in reached QG.entry_call start main sys ->reached main sys YbT en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yl pre=Yl en ->Live ev rec a pre ->YJE en x ev ->reached YbT en(Yh guestFn_get_account)g ->Ya g(strlit "addr")target ->Ycv bs tx msg fence first en target ->evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->let post:=set_var(strlit "sender")val(set_locals(locals x)z)in forall i,i=16 \/i=232 ->Yj post ev i=Yj pre ev i.
Proof.
intros D start main a g Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run post.
destruct(YkJ s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Clear:YeN ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.Ydy in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Frame:YJE pre x ev).
{ destruct ClearStep as(G&Dom&Byte&Words).
unfold YJE;rewrite(f_equal globals E:globals pre=globals en),(f_equal(@memaddrs 64 _)E:memaddrs pre=memaddrs en), (f_equal(@be 64 _)E:be pre=be en),(f_equal memory E:memory pre=memory en);auto. }
destruct(YgcM s bs pl rows n bo arr tx log buf address msg fence first lo ev rec pre x Fr Gap Before After Frame L)as(Lx&Wx).
pose proof(Ylz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g Fr Gap Clear Before After eq_refl eq_refl eq_refl Lx)as Le.
intros i J;unfold Yj;transitivity(memory x(ev+n2w i)%w).
2:{ apply(proj2(proj2(proj2 Frame)));intros j Small Eq.
apply Qa6.Ydy in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in Small;lia. }
change(Yj z ev i=Yj g ev i).
destruct Mode as[Mode|Mode].
{
assert(KeyArg:Yec g bs tx target).
{ destruct Mode as[Low|Hi];[|now left].
destruct Le as((_&_& (Ix&_) &_) &_).
exact(YpH g bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Low). }
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
exact(proj2(YgtR i ltac:(lia)input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run)). }
assert(Key:Yci g bs tx msg fence first target).
{ refine(Ycf en g _ _ _ _ _ _ _ Mode).
intros owns R.
refine(Yjg en g _ _ _ _ _ _ R(proj1(proj2 ClearStep)) (proj1(proj2(proj2 ClearStep)))_ _).
- intros key _;rewrite<-(proj1 ClearStep);reflexivity.
- intros q B;apply(proj2(proj2(proj2 ClearStep)));intros j I;apply YqX;[exact Fr|cbn in I;lia|lia]. }
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
destruct(YgYr input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr(proj1 Key) (proj2(proj2 Key))Le Run)as(_&Lz&High).
apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YgtW(post v t:S)ev(rec:word 64):YH ev ->w2n rec+104<=w2n ev -> (forall q,w2n rec<=w2n q ->memory v q=memory post q) ->gas_step v t ev -> (forall q,w2n rec<=w2n q<w2n ev ->memory t q=memory post q) /\(forall i,(i=168 \/i=176) \/i=88 \/i=216 \/i=16 \/i=232 ->Yj t ev i=Yj post ev i).
Proof.
intros(_&End&_)Gap High(_&_&_&Keep).
change(w2n ev+280<=2965299200)in End.
assert(Top:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
split.
- intros q I;rewrite Keep.
+apply High;lia.
+intros j J Eq;subst q;cbn in J;rewrite Yo in I by lia;lia.
- intros i I;unfold Yj;rewrite Keep.
+apply High;rewrite Yo by lia;lia.
+intros j J Eq;apply Qa6.Ydy in Eq;cbn in J;change(dimword 64)with 18446744073709551616 in*;lia.
Qed.
End Loss.
End Qblf.
Module Qblg.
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
Import Qbf5 QC9 QbcE QbcT QbcU QHE QY8 QbaH Qblc QblZ Qbld Qbca Qbci Qbcb QJb Qbbt QAB Q7r QbcD QdU QLm QbYe Qbcm QC8 Qbcp Qat QZ QT QU QkL QbZ Qan Qao Q6L QaE QQ Qa9 QYh Qac Qai QJ Qab Qaj QY QaQ QN QG Qa6 Qblf.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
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
Local Abbreviation Watched:=(creation_watched s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YgtX(post last:S)ev rec ca o:Prop:=exists v final,reached after_sender post YG7 v/\Ya v(strlit "contract_address")ca/\ Live ev rec(ev+n2w 112)%w v/\ Watched ev rec v/\ (forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 \/i=16 \/i=232 ->Yj v ev i=Yj post ev i) /\ (exists owns,YZ v bs tx msg fence first owns/\owns ca 24) /\ evaluate(YG7,v)=(o,final) /\Yl last=Yl final.
Theorem YgtY post last ev rec ca o:mapped post ->YH ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->Watched ev rec post ->YgYQ s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o -> (exists v,Live ev rec(ev+n2w 112)%w v/\(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj v ev i=Yj post ev i) /\reached after_sender post YUQ v/\ (forall q,w2n rec<=w2n q ->memory v q=memory post q) /\YsJ v last ev) \/YgtX post last ev rec ca o.
Proof.
intros M Fr Gap Before After F Old(v&final&At&Key&L&High& (owns&R&Own) &Run&Exit).
pose proof(proj1(proj2(proj1(proj1 L))))as St.
assert(Self:gas_step v v ev)by(repeat split;intros;reflexivity).
destruct(YgYf ev v v final o(path_mapped _ _ _ _ M At)(proj1(proj1 St)) (reached_root _ _)Self(fun _ _=>eq_refl)F Run)as[(G&D&B&W)|(u&stop&Site&Move&Loc&Tail&End)].
- left;exists v.
destruct(YSx post v v ev rec Fr Gap High Self)as(Rec&Fields).
refine(conj L(conj Rec(conj Fields(conj At(conj High _))))).
refine(YgtG v final last ev _(YgtF _ _ _ Exit)).
intros orig b t m f i cont a Frame Space Cls Away Watch.
refine(YgQO orig v b t m f i ev cont a Frame Space Away v final G D B _(conj Watch(YC1 v v eq_refl))).
intros x Free;apply W;intros j J;apply Free;cbn[Ykb List.In]in*;tauto.
- right;exists u,stop.
destruct(YgYT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec v u Fr Gap Before After Move L)as(Lu&_&Hold).
destruct(YgtW post v u ev rec Fr Gap High Move)as(Rec&Fields).
refine(conj(reached_trans _ _ _ _ _ _ At Site)(conj _(conj Lu(conj _(conj Rec(conj Fields(conj _(conj Tail(eq_trans Exit End))))))))).
+unfold Ya;rewrite Loc by(left;reflexivity);exact Key.
+exact(creation_watch_gas s bs pl rows n bo arr tx log buf address msg fence first lo v u ev rec Fr Gap(YgtP s bs pl rows n bo arr tx log buf address msg fence first lo post v ev rec Fr Gap Old L High)Lu Move).
+exists owns;exact(conj(Hold owns R)Own).
Qed.
Definition YgtZ(post last:S)ev rec ca o:Prop:=exists x exit z v final,reached after_sender post deploy_checks x/\Ya x(strlit "addr")ca/\ Live ev rec(ev+n2w 112)%w x/\ Watched ev rec x/\ (forall q,w2n rec<=w2n q<w2n ev ->memory x q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 \/i=16 \/i=232 ->Yj x ev i=Yj post ev i) /\ (exists owns,YZ x bs tx msg fence first owns/\owns ca 24) /\ evaluate(deploy_checks,x)=(Some(panSem.Return v),exit) /\ Yl z=Yl exit/\reached after_sender post gc_t2 z/\ Ya z(strlit "contract_address")ca/\FLOOKUP(locals z)(strlit "deployable")=Some v/\ evaluate(gc_t2,z)=(o,final) /\Yl last=Yl final.
Theorem Ygta input ctxt s0 k sys lower kb post last ev rec ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys after_sender post ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->aligned 3 ca -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YgtX post last ev rec ca o ->YgtZ post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow(w&fin&At&Key&L&Watch&Rec&Fields& (owns&R&Own) &Run&Exit).
destruct(YgYu w fin o ca(path_mapped _ _ _ _ M At)Key Flow Run)as(ls&z&val&final&Visit&Addr&Read&Tail&Arg&Eval&End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "deployable")val(set_locals(locals w)z)).
destruct(YkJ s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:YeN ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa6.Ydy in E;change(dimword 64)with 18446744073709551616 in*;lia. }
pose proof(Ylz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(YgYs input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al(ex_intro _ owns(conj(YhI w en bs tx msg fence first owns eq_refl R)Own))Le Read)as(x&exit&SiteX&KeyX&Held&Lx&Keep&Rest&Done).
assert(Self:gas_step x x ev)by(repeat split;intros;reflexivity).
destruct(YgtW w x x ev rec Fr Gap Keep Self)as(Rx&Fx).
exists x,exit,v,val,final.
refine(conj _(conj KeyX(conj Lx(conj(YgtP s bs pl rows n bo arr tx log buf address msg fence first lo w x ev rec Fr Gap Watch Lx Keep)(conj _(conj _(conj Held(conj Rest(conj Done(conj _(conj Arg(conj _(conj Eval(eq_trans Exit End)))))))))))))).
- exact(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit SiteX)).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
- exact(reached_trans _ _ _ _ _ _ At Tail).
- unfold v;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Definition Ygtb(post last:S)ev rec ca o:Prop:=exists z v final,reached after_sender post gc_t2 z/\Ya z(strlit "contract_address")ca/\ FLOOKUP(locals z)(strlit "deployable")=Some v/\ Live ev rec(ev+n2w 112)%w z/\ Watched ev rec z/\ (forall q,w2n rec<=w2n q<w2n ev ->memory z q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 \/i=16 \/i=232 ->Yj z ev i=Yj post ev i) /\ (exists owns,YZ z bs tx msg fence first owns/\owns ca 24) /\ evaluate(gc_t2,z)=(o,final) /\Yl last=Yl final.
Theorem Ygtc input ctxt s0 k sys lower kb post last ev rec ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys after_sender post ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->aligned 3 ca ->YgtZ post last ev rec ca o ->Ygtb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Before After Layout M Fr Gap St Al(x&exit&z&v&final&At&Key&L&Watch&Rec&Fields& (owns&R&Own) &Run&Ez&To&LocalKey&Val&Tail&End).
destruct(YkJ s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:YeN ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa6.Ydy in E;change(dimword 64)with 18446744073709551616 in*;lia. }
set(C:=Live ev rec(ev+n2w 112)%w).
set(Hold:=fun u:S=>YZ u bs tx msg fence first owns).
set(Ok:=fun u:S=>C u/\Hold u/\forall q,w2n rec<=w2n q ->memory u q=memory x q).
assert(Move:forall a b:S,Yl b=Yl a ->Ok a ->Ok b).
{ intros a b E(I&H&Keep).
refine(conj(Ylz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ a b Fr Gap Cls Before After(f_equal(@Yx HostMemory.HostMemory)E)(f_equal(@memaddrs 64 HostMemory.HostMemory)E)(f_equal(@be 64 HostMemory.HostMemory)E)I) (conj(YhI a b _ _ _ _ _ _ E H)_)).
intros q Q;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Keep q Q)). }
assert(Initial:Ok x)by exact(conj L(conj R(fun _ _=>eq_refl))).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Result:Ok exit).
{ destruct(YgZS _ _ _ _ _ _(reached_root _ _) (proj1 Mx)Key Run)as[Same|(m&y&a&b&r&q&Mark&Em&Km&Write&Root&Ea&Read&Eb)].
- exact(Move x exit Same Initial).
- destruct(Move x m Em Initial)as(Lm&Rm&High).
pose proof Lm as((_&_& ((Ix&_) &_) &_) &_).
destruct(YWf m bs tx msg fence first ca(ex_intro _ owns(conj Rm Own))Al(proj2(proj2 Ix)))as(_&Kb).
destruct(deploy_mark m y r s ev rec _ bs pl rows n bo arr tx log buf address msg fence first lo ca(path_mapped _ _ _ _ Mx Mark)Before After Fr Gap Cls Km Kb Lm Write)as(Res&Hy&Ly).
assert(Oy:Ok y)by exact(conj Ly(conj(Res owns Rm)(fun c Q=>eq_trans(Hy c Q)(High c Q)))).
destruct(Move y a Ea Oy)as(La&Ra&Ha).
destruct(root_paid input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Root))U P Time Floor Before After Fr Gap Cls Layout La Read)as(Held&Hb&Lb).
exact(Move b exit Eb(conj Lb(conj(Held owns Ra)(fun c Q=>eq_trans(Hb c Q)(Ha c Q))))). }
destruct(Move exit z Ez Result)as(Lz&Rz&Keep).
assert(Self:gas_step z z ev)by(repeat split;intros;reflexivity).
destruct(YgtW x z z ev rec Fr Gap Keep Self)as(Rx&Fx).
exists z,v,final;refine(conj To(conj LocalKey(conj Val(conj Lz(conj(YgtP s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec Fr Gap Watch Lz Keep)(conj _(conj _(conj(ex_intro _ owns(conj Rz Own))(conj Tail End))))))))).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
Qed.
Definition Ygtd(post last:S)ev rec ca o:Prop:=exists hit en fin rv after stop addr,reached after_sender post(Yh guestFn_increment_nonce)en/\ Ya en(strlit "addr")addr/\Ycv bs tx msg fence first en addr/\ Live ev rec(ev+n2w 112)%w en/\ Watched ev rec en/\ (forall q,w2n rec<=w2n q<w2n ev ->memory en q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 \/i=16 \/i=232 ->Yj en ev i=Yj post ev i) /\ (exists owns,YZ en bs tx msg fence first owns/\owns ca 24) /\ evaluate(Yh guestFn_increment_nonce,en)=(Some(panSem.Return rv),fin) /\ Yl after=Yl fin/\Ya after(strlit "contract_address")ca/\ Ya after(strlit "sender_address")addr/\ reached after_sender post(nonce_tail hit)after/\evaluate(nonce_tail hit,after)=(o,stop) /\ Yl last=Yl stop.
Theorem Ygte(x z last:S)ls rt val addr ev rec ca o:code x=Yi ->QJ.entry_call x(strlit "get_account")sender_args(Yh guestFn_get_account)ls rt ->Ya(set_locals ls(dec_clock x))(strlit "addr")addr ->Ycv bs tx msg fence first s addr ->let post:=set_var(strlit "sender")val(set_locals(locals x)z)in mapped post ->YH ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->Ygtb post last ev rec ca o ->Ygtd post last ev rec ca o.
Proof.
intros C Ent A Key post M Fr Gap Before After F(p&v&final&At&CA&Val&L&Watch&Rec&Fields& (owns&R&Own) &Run&End).
pose proof(YgfP x z p ls rt val addr C Ent A(proj1 M)At)as Sender.
pose proof(path_mapped _ _ _ _ M At)as Mp.
pose proof(proj1(proj2(proj1(proj1 L))))as St.
destruct(nonce_route p final ev o Mp(proj1(proj1 St))F Run)as(hit&u&stop&To&Step&Loc&Arm&Exit).
assert(K:Ya u(strlit "sender_address")addr)by(unfold Ya;rewrite Loc by(right;reflexivity);exact Sender).
destruct(YgfS u stop hit addr o(path_mapped _ _ _ _ Mp To)K F Arm)as(en&fin&rv&after&Site&Init&Arg&Body&Out&Names&Next&Tail).
assert(G:gas_step p en ev).
{ destruct Step as(G&D&B&W).
refine(conj(eq_trans(f_equal(@globals 64 HostMemory.HostMemory)Init)G) (conj(eq_trans(f_equal(@memaddrs 64 HostMemory.HostMemory)Init)D) (conj(eq_trans(f_equal(@be 64 HostMemory.HostMemory)Init)B)_))).
intros q I;exact(eq_trans(f_equal(fun st:S=>memory st q)Init)(W q I)). }
destruct(YgYT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec p en Fr Gap Before After G L)as(Le&_&Hold).
destruct(YgtW p p en ev rec Fr Gap(fun _ _=>eq_refl)G)as(Re&Fe).
pose proof(reached_trans _ _ _ _ _ _ At To)as Here.
exists hit,en,fin,rv,after,stop,addr.
split;[exact(reached_trans _ _ _ _ _ _ Here Site)|].
refine(conj Arg(conj(Ymg bs tx msg fence first s en addr(proj1(proj1(proj1 Le)))Key)(conj Le(conj(creation_watch_gas s bs pl rows n bo arr tx log buf address msg fence first lo p en ev rec Fr Gap Watch Le G)(conj _(conj _(conj(ex_intro _ owns(conj(Hold owns R)Own)) (conj Body(conj Out(conj _(conj _(conj(reached_trans _ _ _ _ _ _ Here Next)(conj Tail(eq_trans End Exit)))))))))))))).
- intros i I;exact(eq_trans(Re i I)(Rec i I)).
- intros i I;exact(eq_trans(Fe i I)(Fields i I)).
- unfold Ya;rewrite Names,Loc by(left;reflexivity);exact CA.
- unfold Ya;rewrite Names;exact K.
Qed.
End Loss.
End Qblg.
Module Qblh.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QLn QDI QY8 Qblc Qblg Qbld QA3 QAB Q7r QbgO QbgP QdU Qb3 QC8 Qat QZ QT QU QbZ Qan QaF Qaa Qao QaE QQ Qa9 Qac Qai QJ Qab Qaj QY QaQ QN QkG Qdm QG.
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
  Definition Ygtf(post u after:S)ev rec addr:Prop:=creation_watched s bs pl rows n bo arr tx log buf address msg fence first lo ev rec u/\ reached after_sender post(Yh guestFn_modify_state_commit)u/\ Ya u(strlit "addr")addr/\Ycv bs tx msg fence first u addr/\ exists v t,evaluate(Yh guestFn_modify_state_commit,u)=(Some(panSem.Return v),t) /\ Yl after=Yl t.
Definition Ygtg(post last:S)ev rec ca o(hit:bool):Prop:=exists u after stop addr,Ygtf post u after ev rec addr/\ Live ev rec(ev+n2w 112)%w u/\(forall q,w2n rec<=w2n q<w2n ev ->memory u q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 \/i=16 \/i=232 ->Yj u ev i=Yj post ev i) /\ (exists owns,YZ after bs tx msg fence first owns/\owns ca 24) /\ Ybw after bs pl rows n bo arr tx log builder msg fence first/\ YaB after ev rec/\ (forall q,w2n rec<=w2n q ->memory after q=memory u q) /\ YnX u after bs tx msg fence first/\ Ya after(strlit "contract_address")ca/\Ya after(strlit "sender_address")addr/\ Ycv bs tx msg fence first after addr/\ reached after_sender post(nonce_tail hit)after/\evaluate(nonce_tail hit,after)=(o,stop) /\ Yl last=Yl stop.
Theorem Ygth input ctxt s0 k sys lower kb ev rec(post last d:S)ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Yz d ->reached Yz d after_sender post ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Ygtd s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o ->exists hit,Ygtg post last ev rec ca o hit.
Proof.
intros D start main Sys Dispatch Body U P Time Floor Order Before After Layout Mp Fr Gap Stack(hit&en&fin&rv&after&stop&addr&Site&Arg&Key&L&Watch&Rec&Fields&R&Run&Out&CA&Sender&Next&Tail&End).
pose proof(path_mapped _ _ _ _ Mp Site)as M.
pose proof(reached_trans _ _ _ _ _ _ Body Site)as Path.
destruct(YgtQ s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec en fin rv addr ca D Sys(reached_trans _ _ _ _ _ _ Dispatch Path)U P Time Floor Order Before After Layout Fr Gap Stack M Arg Key Watch L R Run)as(u&t&v&At&A&KeyU&Wu&Lu& (owns&Ru&Own) &Hi&Edit&Finish).
destruct(YgiY s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr D(reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At)Order Before After Layout Fr Gap(path_mapped _ _ _ _ M At)A KeyU Lu Edit)as(Tables&St& (Keep&Msg&Marks) &High).
pose proof(eq_trans Out Finish)as E.
pose proof(f_equal(@Yx _)E:Yx after=Yx t)as Data.
pose proof(Yfa u t after bs tx msg fence first Keep(Ya3 t after _ _ _ _ _ E))as Pres.
exists hit,u,after,stop,addr.
split.
{ refine(conj Wu(conj(reached_trans _ _ _ _ _ _ Site At)(conj A(conj KeyU _)))).
exists v,t;exact(conj Edit E). }
split;[exact Lu|];split.
- intros i I;exact(eq_trans(Hi i(proj1 I)) (Rec i I)).
- split.
+intros i I;refine(eq_trans(Hi _ _) (Fields i I)).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
+split;[exists owns;exact(conj(Pres owns Ru)Own)|].
split;[exact(Yeg t after _ _ _ _ _ _ _ _ _ _ _ _ Data(f_equal memaddrs E)(f_equal be E)Tables)|].
split;[exact(Yey t after ev rec Data St)|].
split.
*destruct(Yfo s ev rec Stack)as(sp&_&Low&Cap).
intros q Bound;rewrite(f_equal memory E:memory after=memory t);apply High;lia.
*split.
-- refine(conj Pres(conj _(proj2(YgP t after tx msg E)Marks))).
intros i I;exact(eq_trans(f_equal(fun st:S=>Yj st msg i)E)(Msg i I)).
-- exact(conj CA(conj Sender(conj(YgU u after bs tx msg fence first addr Pres KeyU)(conj Next(conj Tail End))))).
Qed.
Lemma Ygti post last ev rec ca o hit:Ygtg post last ev rec ca o hit ->Ygib s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o hit.
Proof.
intros(u&after&stop&addr&_&L&R&W&Run);exists u,after,stop,addr.
split;[exact L|split;[exact R|split;[intros i I;apply W;tauto|exact Run]]].
Qed.
End Loss.
End Qblh.
Module Qbli.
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
Import QbcT Qbcc Qbcq QbcB QbcU QY8 Qbc7 Qbcu QBJ Qbcv QbdQ QZZ QbcA Qbc6 QbdS QVL QbdU Qbbv Q7r Qbcs QbgH QbgN Qbg1 Qbfw QbgP QdU QC8 Qat QZ QT QU QkL Qaw QbZ QvH Qan QaF Qaa FrameIterationWork QbL Qao QbU QaG Qah QaE QbEz Qcm Q4F QaN QQ Qa9 Qac Qai QJ Qab Qbv Qae0 QY QN QG Qae Qad.
Import QbYe QblZ Qbla Qblb QbcE QAB Qbm Qblc Qblg Qblh Qblf.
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
Local Abbreviation Ready:=(YghT bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Launch:=(YeW bs tx msg fence first).
Definition Ygtj(h t:S)second r:Prop:=exists pre u ls rt mid o ev rec x ls' z val last,let en:=set_locals ls(dec_clock u)in let post:=set_var(strlit "sender")val(set_locals(locals x)z)in evaluate(creation_prefix second,h)=(None,pre) /\Yl pre=Yl en/\ caller_path Yjy(YDi second)u(creation_body second)h/\ QJ.entry_call u(strlit "generic_create")(creation_args second)YbT ls rt/\ reached(creation_body second)h YbT en/\Y21 u en mid t r/\ Ready s h pre second/\evaluate(YbT,en)=(o,mid) /\ ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\ YE pre ev/\YH ev/\w2n rec+104<=w2n ev/\YaB pre ev rec/\ caller_path account_mark Qbc7.sender_site x YbT en/\ reached YbT en(Yh guestFn_get_account)(set_locals ls'(dec_clock x)) /\ evaluate(Yh guestFn_get_account,set_locals ls'(dec_clock x))=(Some(panSem.Return val),z) /\ reached YbT en after_sender post/\evaluate(after_sender,post)=(o,last) /\Yl mid=Yl last/\ (creation_watched s bs pl rows n bo arr tx log buf address msg fence first lo ev rec post/\ ((Live ev rec(ev+n2w 112)%w post/\(forall q,w2n rec<=w2n q<w2n ev ->memory post q=memory pre q) /\Launch post/\YgXn post last o/\ (forall i,(i=168 \/i=176) \/i=88 \/i=16 \/i=232 ->Yj post ev i=Yj pre ev i) /\Yj post ev 216=panSem.Word(n2w 0)) /\ (exists prior ca,evaluate(creation_cut true second,h)=(None,prior) /\ Live ev rec(ev+n2w 112)%w prior/\Yn prior ca/\aligned 3 ca/\ w2n ca+24<=w2n(Yac ca(n2w 24)) /\w2n(Yac ca(n2w 24))<=w2n Yy/\ Ya post(strlit "contract_address")ca/\YJE en x ev/\ Yn pre(Yac ca(n2w 24)) /\YxS post(Y8(memory post)ev 168)ca/\ YgYQ s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o/\ ((exists v,Live ev rec(ev+n2w 112)%w v/\(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj v ev i=Yj post ev i) /\reached after_sender post YUQ v/\ (forall q,w2n rec<=w2n q ->memory v q=memory post q) /\YsJ v t ev) \/exists hit,Ygtg s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o hit/\ (hit=true ->forall after stop,reached after_sender post(nonce_tail true)after ->evaluate(nonce_tail true,after)=(o,stop) ->Yl last=Yl stop ->YsJ after t ev))))).
Theorem Ygtk pc h t second r input ctxt s0 k sys lower kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->reached YR s Yz(Ybg(YaX s)pc) ->reached Yz(Ybg(YaX s)pc)(creation_body second)h ->Yl h=Yl s ->Launch h ->YaZ r ->YgtN s bs pl rows n bo arr tx log buf address msg fence first lo t ->YgiJ bs pl rows n bo arr tx log buf address msg fence first lo s h t second r ->Ygtj h t second r.
Proof.
intros D start main Sys Iter U P Time Floor Order Before After Layout Site Via E Good Result SafeRefund.
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Iter Site)Via)as Handler.
intros(pre&u&ls&rt&mid&o&Exec&Eq&Origin&Entry&At&Out&Setup&Body&Flow&Get).
pose proof Setup as(ev&rec&Fr&Gap&Stack&PreStack&Slot&_&Quiet&_& (Current&_) &_&_&LivePre&Early&Resume&Commit&_).
pose proof(proj1(proj1 PreStack))as Act.
destruct(Get ev Act)as(x&ls' &rt' &z&val&last&addr&Caller&Xsite&Clear&Xentry&Visit&A& (Key&pm&Ptr&MsgAt) &Read&Post&Tail&Exit).
assert(OriginKey:Ycv bs tx msg fence first s addr).
{ pose proof(Yn6 bs tx msg fence first h s(eq_sym E)Good)as Initial.
destruct(proj1 Initial ev(proj1(proj1 Stack)))as(pm0&addr0&P0&A0&K0&_).
destruct Current as(pm1&addr1&P1&_&A1&B1&_).
unfold Yj in P0,A0,P1,A1,Slot,Ptr,MsgAt,B1.
rewrite(f_equal memory E:memory h=memory s)in P1,A1.
rewrite<-(f_equal memory Eq:memory pre=memory(set_locals ls(dec_clock u)))in Ptr,MsgAt.
rewrite Slot,P0 in Ptr;injection Ptr as<-.
rewrite P0 in P1;injection P1 as<-.
rewrite A0 in A1;injection A1 as<-.
rewrite B1 in MsgAt;now injection MsgAt as<-. }
exists pre,u,ls,rt,mid,o,ev,rec,x,ls',z,val,last.
split;[exact Exec|];split;[exact Eq|];split;[exact Origin|];split;[exact Entry|];split;[exact At|].
split;[exact Out|];split;[exact Setup|];split;[exact Body|];split;[exact Flow|].
split;[exact Act|];split;[exact Fr|];split;[exact Gap|];split;[exact PreStack|].
split;[exact Caller|];split;[exact Visit|];split;[exact Read|];split;[exact Post|];split;[exact Tail|];split;[exact Exit|].
pose proof(YgtV s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec pre _ x ls' z val addr D Sys(reached_trans _ _ _ _ _ _ Handler At)U P Time Floor Order Before After Layout Fr Gap Stack Eq LivePre Clear Visit A Key Read)as Slots.
destruct(YgiW s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec pre _ x ls' z val addr D Sys(reached_trans _ _ _ _ _ _ Handler At)U P Time Floor Order Before After Layout Fr Gap Stack Eq LivePre Clear Visit A Key Read)as(L&Record&Fields&Zero&Preserve&Transfer).
assert(AllSlots:forall i,(i=168 \/i=176) \/i=88 \/i=16 \/i=232 ->Yj(set_var(strlit "sender")val(set_locals(locals x)z))ev i=Yj pre ev i).
{ intros i[old|[logslot|roomslot]];[apply Fields;tauto|apply Fields;tauto|apply Slots;assumption]. }
assert(Rpre:forall i,i<=96 ->Yj(set_var(strlit "sender")val(set_locals(locals x)z))rec i=Yj pre rec i).
{ intros i I;apply Record;rewrite Yo by(pose proof(w2n_lt ev);lia);lia. }
pose proof(Resume _ L Rpre(fun i I=>Fields i(or_introl I)))as Go.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Handler))as Mh.
pose proof(path_mapped _ _ _ _ Mh At)as Me.
pose proof(path_mapped _ _ _ _ Me Post)as Mp.
pose proof(proj1(proj2(proj1(proj1 L))))as St.
pose proof(YgtL s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec pre _ x ls' z val addr D Sys(reached_trans _ _ _ _ _ _ Handler At)U P Time Floor Order Before After Layout Fr Gap Stack Eq LivePre Clear Visit A Key Read Quiet)as WatchPost.
split;[exact WatchPost|].
destruct(YgtI _ _ ev o Mp Flow Tail)as[Reject|Warm].
{ exfalso;exact(SafeRefund ev rec _ Stack WatchPost(creation_packet_exit u _ mid t _ last ev r Me Result Out Exit Reject)). }
assert(Cap:Yj x ev 216=panSem.Word(n2w 0)).
{ refine(YgbL _ _ _(proj1 Me)_ _ Caller).
- unfold YE;rewrite<-(f_equal globals Eq:globals pre=globals(set_locals ls(dec_clock u)));exact Act.
- unfold empty_word;rewrite<-(f_equal globals Eq:globals pre=globals(set_locals ls(dec_clock u)));exact(proj1(proj2(proj2(proj1 PreStack)))). }
refine(conj(conj L(conj Record(conj Go(conj Warm(conj AllSlots(eq_trans Zero Cap))))))_).
destruct(YgZg h u x z second ls rt val Mh Origin Entry Caller)as(prior&ca&Cut&Hp&Room&Limit&LocalKey).
pose proof(Early prior Cut)as BeforeAlloc.
destruct(proj2(proj2 BeforeAlloc))as(q&fp&sp& (Q&_) &_&Bound&_&_&_&Align&_).
pose proof(Yde prior ca q Hp Q)as Equal;subst q.
exists prior,ca;refine(conj Cut(conj BeforeAlloc(conj Hp(conj Align(conj(Room Bound)(conj Limit(conj LocalKey(conj Clear _)))))))).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yab _ _ _ D);reflexivity. }
pose proof(YHM start _ Yz M0 Base ltac:(vm_compute;reflexivity) (reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Iter Site)))as Scratch.
pose proof(proj1(proj1(proj2(proj2(proj1 BeforeAlloc)))))as PriorHandle.
destruct BeforeAlloc as((_& (_&aa&ak&Link) & ((_&Handle&_) &_) &_) &_).
assert(ScratchH:Yb5 h Yc2 Yc1 YG).
{ unfold Yb5;rewrite(f_equal globals E:globals h=globals s);exact Scratch. }
pose proof(proj1(proj1(proj2(proj2(proj1 LivePre)))))as PreHandle.
destruct(YgbF h u prior pre ca second bs pl rows n bo arr tx log builder msg fence first Mh ScratchH Origin Cut Exec Hp(Room Bound)Floor PriorHandle PreHandle)as(owns&R&Own).
destruct(Preserve owns R)as(more&Rp&Ext).
destruct(YgbJ h u prior pre ca second bs pl rows n bo arr tx log builder msg fence first ev aa ak Mh ScratchH Origin Cut Exec Hp(Room Bound)Fr Floor Link Handle)as(Allocated&Safe).
refine(conj Allocated(conj(Transfer ca Safe)_)).
pose proof(YgYR s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ Handler(reached_trans _ _ _ _ _ _ At Post))U P Time Floor Order Before After Layout Mp Fr Gap Stack Align Flow(YgY2 s bs pl rows n bo arr tx log buf address msg fence first lo _ last ev rec ca o Mp Fr Gap Stack Before After LocalKey(Transfer ca Safe)L Flow(ex_intro _ more(conj Rp(Ext ca 24 Own)))Warm))as Alive.
split;[exact Alive|].
destruct(YgtY s bs pl rows n bo arr tx log buf address msg fence first lo _ last ev rec ca o Mp Fr Gap Before After Flow WatchPost Alive)as[(v&Lv&RecV&FieldsV&PathV&HiV&Reject)|Done].
{ left;exists v;exact(conj Lv(conj RecV(conj FieldsV(conj PathV(conj HiV(creation_packet_exit u _ mid t v last ev r Me Result Out Exit Reject)))))). }
right.
enough(exists hit,Ygtg s bs pl rows n bo arr tx log buf address msg fence first lo(set_var(strlit "sender")val(set_locals(locals x)z))last ev rec ca o hit)as(hit&Nonce).
{ exists hit;split;[exact Nonce|intros ->].
intros after stop Reach Eval Stop.
exact(creation_packet_exit u _ mid t after last ev r Me Result Out Exit(YgtG after stop last ev(YgtK after stop ev o(path_mapped _ _ _ _ Mp Reach)Flow Eval) (YgtF _ _ _ Stop))). }
refine(Ygth s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec _ last _ ca o D Sys(reached_trans _ _ _ _ _ _ Iter Site) (reached_trans _ _ _ _ _ _ Via(reached_trans _ _ _ _ _ _ At Post))U P Time Floor Order Before After Layout Mp Fr Gap Stack _).
refine(Ygte s bs pl rows n bo arr tx log buf address msg fence first lo x z last ls' rt' val addr ev rec ca o(proj1(path_mapped _ _ _ _ Me Xsite))Xentry A OriginKey Mp Fr Gap Before After Flow _).
refine(Ygtc s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ Handler(reached_trans _ _ _ _ _ _ At Post))U P Time Floor Before After Layout Mp Fr Gap Stack Align _).
exact(Ygta s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ Handler(reached_trans _ _ _ _ _ _ At Post))U P Time Floor Order Before After Layout Mp Fr Gap Stack Align Flow Done).
Qed.
End Loss.
End Qbli.
Module Qblj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZZ QgW QMg QbfE QblX QblY QbfD QbWc QbWZ QbgQ QbgH QbgR Qbg1 Qbfw Qb3 QC8 Qat QZ Qhg QT QU QbFB Qd5 Qan QaF FrameIterationWork QfE QaE QQ Qa9 QbF Qac Qai QaA QJ Qab QeK QgM QN Qar Qdm QG Qap.
Import Qbli QbU Qblc.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Loss.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Definition Ygtl(s d y:S)op:Prop:=exists second h t r,op=(if second:bool then 245 else 240) /\ reached Yz d(creation_body second)h/\Yl h=Yl s/\ evaluate(creation_body second,h)=(r,t) /\ ((exists val,r=Some(panSem.Return val) /\Yl y=Yl t) \/ (exists exn z u,r=Some(Exception(strlit "EvmErr")exn) /\Yl z=Yl t/\ FLOOKUP(locals z)(strlit "err")=Some exn/\evaluate(YwF,z)=(None,u) /\Yl y=Yl u)) /\ YgiJ bs pl rows n bo arr tx log buf address msg fence first lo s h t second r/\ Ygtj s bs pl rows n bo arr tx log buf address msg fence first lo h t second r/\ (Ygie s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->exists en ca z last o m,Ygin bs pl rows n bo arr tx log buf msg fence first h second en ca o last t r/\ Y9s en z/\Y0X en z/\Ya z(strlit "cm")m/\Ya z(strlit "kind")(n2w 2) /\ Ya z(strlit "contract_address")ca/\YiX z(strlit "csnap"::YfT) /\ FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\ scratchStart<=w2n m/\w2n m+176<=dimword 64/\ (forall a,w2n m<=w2n a ->memory z a=memory en a) /\Yj z m 32=panSem.Word ca/\ reached Yz d YUZ z/\ Ybw z bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\Yci z bs tx msg fence first ca/\Ycc en z bs tx msg fence first/\ (forall a,YA msg 176 a ->memory z a=memory en a) /\ Yl t=Yl last/\ (exists x,r=Some(Exception(strlit "EvmErr")x) /\Yl t=Yl z/\YeW bs tx msg fence first t)).
Lemma Ygtm(s d u y:S) (b:word 8)pc sys input ctxt s0 k lower kb root stack parent cont tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YR s ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->d=Ybg(YaX s)pc ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yz,d))) ->w2n YG<=w2n bs ->Yal bs tx ->YeW bs tx msg fence first s ->mapped d ->(w2n b=240 \/w2n b=245) ->eval d Yar=Some(ValWord(w2w b)) ->evaluate(Yz,d)=(None,u) ->Yl y=Yl u ->YghU bs pl rows n bo arr tx log buf address msg fence first lo s ->reached YR s Yz d ->Yl d=Yl s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->nested_frames root stack((parent,cont)::tail) ->xinv parent cont tail l s ->Ycx s bs tx msg fence first((parent,cont)::tail) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfW s bs pl rows n bo arr tx log buf address msg fence first lo -> ~YfW y bs pl rows n bo arr tx log buf address msg fence first lo ->YIx y ->Ygtl s d y(w2n b).
Proof.
intros D start Site Sys Iter TimeSys Disp U P Time Floor SK Fresh M Kind Fetch Call End Prepare Local Frame Before After Nest X Chain Layout Old Lost Shape.
set(op:=w2n b)in*.
assert(Use:forall h t r,reached Yz d(Yh(Yax op))h ->Yl h=Yl d ->evaluate(Yh(Yax op),h)=(r,t) -> ((exists val,r=Some(panSem.Return val) /\Yl y=Yl t) \/ (exists exn z u,r=Some(Exception(strlit "EvmErr")exn) /\Yl z=Yl t/\ FLOOKUP(locals z)(strlit "err")=Some exn/\evaluate(YwF,z)=(None,u) /\Yl y=Yl u)) ->Ygtl s d y op).
{ intros h t r Via Eq Run Out.
assert(Which:exists second,op=(if second:bool then 245 else 240) /\Yh(Yax op)=creation_body second).
{ destruct Kind as[->| ->];[exists false|exists true];split;reflexivity. }
destruct Which as(second&Num&Body);rewrite Body in Via,Run.
pose proof(path_mapped _ _ _ _ M Via)as Mh.
pose proof(YgtD bs pl rows n bo arr tx log buf address msg fence first lo s d h t y second r start kb root stack parent cont tail l Prepare Local Frame Via(eq_trans Eq Frame)Mh Run Out Before After Nest X Chain Layout Old Lost)as Sender.
exists second,h,t,r;refine(conj Num(conj Via(conj(eq_trans Eq Frame)(conj Run(conj Out(conj Sender(conj _ _))))))).
- assert(Fl:Qbm.YaZ r)by(destruct Out as[(val& -> &_)|(ex&w&q& -> &_)];[exact I|reflexivity]).
subst d;exact(Ygtk s bs pl rows n bo arr tx log buf address msg fence first lo pc h t second r input ctxt s0 k sys lower kb D Sys Iter U P TimeSys Floor SK Before After Layout Local Via(eq_trans Eq Frame) (Yn6 bs tx msg fence first s h(eq_trans Eq Frame)Fresh)Fl(YgtO s bs pl rows n bo arr tx log buf address msg fence first lo start kb root stack parent cont tail l t y r Before After Nest X Chain Layout Old Lost(YI _ _ _ _ Run Mh)Out)Sender).
- intro Loss;refine(YgtE s bs pl rows n bo arr tx log buf address msg fence first lo y input ctxt s0 k d kb h t second r lower D Site Via U P Time Floor Frame Layout SK Before After Mh Loss Shape _).
destruct Out as[V|(ex&z&w&E&_)];[now left|right;now exists ex]. }
destruct(YaD YF Yz d)as(j&W).
pose proof(Yix _ d d u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY d(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:code(YaY d(n2w op))=Yi)by exact(proj1 M).
destruct(YgS d u _ j(proj1 M)Fetch Call W)as(z&jj&J& [(rv&Run& -> &_)|(exn&hh&Run&Handler&HH&_)]).
- destruct(YfXi _ d _ z op rv Kind Cen Hop DL Run)as(h&t&v&At&En&Hr&Fin).
refine(Use h t _ At En Hr _);left;exists v;split;[reflexivity|now rewrite End].
- destruct(YfXj _ d _ z op exn Kind Cen Hop DL Run)as(h&t&At&En&Hr&Fin).
refine(Use h t _ At En Hr _);right;exists exn,(set_var(strlit "err")exn(set_locals(locals d)z)),u.
exact(conj eq_refl(conj Fin(conj eq_refl(conj Handler End)))).
Qed.
End Loss.
End Qblj.
Module Qblk.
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
Import QbcT QbcB QY8 Qbc7 QBJ QZZ QbcA Qbc6 Qbli Qbld Qblh Qblc QAB Q7r Qbcs QbgQ Qbg1 Qbfw QbgP QbYe Qat QZ QT QU QkL QbZ Qao QaG Q4F QaN QJ Qab Qbv Qae0 QN Qae Qad.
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
Local Abbreviation Ready:=(YghT bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Launch:=(YeW bs tx msg fence first).
Local Abbreviation Watch:=(creation_watched s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition Ygtn(h t:S)second r:Prop:=exists pre u ls rt mid o ev rec x ls' z val last,let en:=set_locals ls(dec_clock u)in let post:=set_var(strlit "sender")val(set_locals(locals x)z)in evaluate(creation_prefix second,h)=(None,pre) /\Yl pre=Yl en/\ caller_path Yjy(YDi second)u(creation_body second)h/\ QJ.entry_call u(strlit "generic_create")(creation_args second)YbT ls rt/\ reached(creation_body second)h YbT en/\Y21 u en mid t r/\ Ready s h pre second/\evaluate(YbT,en)=(o,mid) /\ ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\ YE pre ev/\YH ev/\w2n rec+104<=w2n ev/\YaB pre ev rec/\ caller_path account_mark Qbc7.sender_site x YbT en/\ reached YbT en(Yh guestFn_get_account)(set_locals ls'(dec_clock x)) /\ evaluate(Yh guestFn_get_account,set_locals ls'(dec_clock x))=(Some(panSem.Return val),z) /\ reached YbT en after_sender post/\evaluate(after_sender,post)=(o,last) /\Yl mid=Yl last/\ (creation_watched s bs pl rows n bo arr tx log buf address msg fence first lo ev rec post/\ ((Live ev rec(ev+n2w 112)%w post/\(forall q,w2n rec<=w2n q<w2n ev ->memory post q=memory pre q) /\Launch post/\YgXn post last o/\ (forall i,(i=168 \/i=176) \/i=88 ->Yj post ev i=Yj pre ev i) /\Yj post ev 216=panSem.Word(n2w 0)) /\ (exists prior ca,evaluate(creation_cut true second,h)=(None,prior) /\ Live ev rec(ev+n2w 112)%w prior/\Yn prior ca/\aligned 3 ca/\ w2n ca+24<=w2n(Yac ca(n2w 24)) /\w2n(Yac ca(n2w 24))<=w2n Yy/\ Ya post(strlit "contract_address")ca/\YJE en x ev/\ Yn pre(Yac ca(n2w 24)) /\YxS post(Y8(memory post)ev 168)ca/\ YgYQ s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o/\ Ygtg s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o true/\ (forall after stop,reached after_sender post(nonce_tail true)after ->evaluate(nonce_tail true,after)=(o,stop) ->Yl last=Yl stop ->YsJ after t ev)))).
End Loss.
End Qblk.
Module Qbll.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QFe Qjn QY8 Qbkw Qblh Qhb Q7r QFt QbNy Qr2 QFh Qat QT Qvk QaF Qah QyM QaE QQ Qa9 Qac QJ Qeq QY QaL QN Qdm QG Qay Qbx QdS QkR Qa0.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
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
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation Rows:=(fun L(x:S)=>YbK x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L).
Local Abbreviation Cache:=(fun ws item kb(x:S)=>YbQ x ws item kb bs pl rows n bo arr tx log builder msg fence first).
  Definition Ygto(en:S)L ws item kb:Prop:=exists u v value,reached commit en clear_storage u/\ Ybw u bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals u)sk_key=Some(ValWord(YD bs)) /\ Rows L u/\Cache ws item kb u/\evaluate(clear_storage,u)=(Some(panSem.Return value),v) /\ ~(Rows L v/\Cache ws item kb v).
Theorem Ygtp input ctxt s0 k d post u after ev rec addr L ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d after_sender post ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Rows L s ->Cache ws item kb s ->Ych s ws bs ->Yhe bs pl bo tx log msg fence L item ->Ygtf s bs pl rows n bo arr tx log buf address msg fence first lo post u after ev rec addr ->Live ev rec(ev+n2w 112)%w u -> (Rows L after/\Cache ws item kb after) \/Ygto u L ws item kb.
Proof.
intros D start Site Body Order Before After Seed Prefix Placed Gap(_&At&Arg&Read&v&t&Run&E) ((_& ((Keep&CacheKeep) &_) & ((Ix&_) &Fields&Links) &_) &_).
destruct(classic(Ygto u L ws item kb))as[Lost|Safe];[now right|left].
pose proof(reached_trans _ _ _ _ _ _ Body At)as Path.
pose proof(reached_trans _ _ _ _ _ _ Site Path)as Visit.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Ylq s ws bs item(proj1 Prefix)Placed)as(Base&Span).
pose proof(Keep L Seed)as Ru.
pose proof(CacheKeep ws item kb Prefix)as Cu.
destruct(Y6i u bs pl rows n bo arr tx log buf address msg fence first lo L Ru Ix Fields Links)as((RM&Index&Floor&All) &J).
pose proof Ru as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
destruct Dir as(_&_&_&_&_&_&_&Cap&_).
pose proof RM as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YkZ input ctxt s0 k d _ u D Site Path)as(base&BG&K).
rewrite B in BG;injection BG as<-.
assert(Clear:forall x y value,reached commit u clear_storage x ->Yam x bs pl rows n bo arr tx log builder msg fence first ->Yb1 x bs tx ->Yb6 x tx -> (forall spec,List.In spec tx_rows ->Ygq x tx spec) ->FLOOKUP(globals x)sk_key=Some(ValWord(YD bs)) ->Rows L x ->Cache ws item kb x ->evaluate(clear_storage,x)=(Some(panSem.Return value),y) ->Rows L y/\Cache ws item kb y).
{ intros x y value A R I F LinksX Sk Rx Cx Eval.
apply NNPP;intros Bad;apply Safe;exists x,y,value.
exact(conj A(conj(conj R(conj I(conj F LinksX)))(conj Sk(conj Rx(conj Cx(conj Eval Bad)))))). }
destruct(YgsM start u t first(n2w 0)address lo L ws item kb bs pl rows n bo arr tx log builder msg fence first v addr M0 Visit ltac:(lia)Base Span Gap Ru Cu Clear(path_mapped _ _ _ _ M0 Visit)RM Index Floor All Order K Before After J Cap Arg Read Run)as(Rt&Ct).
split.
- exact(YcW t after bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Before After E Rt).
- exact(YcT t after ws item kb bs pl rows n bo arr tx log builder msg fence first E Ct).
Qed.
End Loss.
End Qbll.
Module Qblm.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjn Qbjy QY8 Qblh QblZ Qbkk Qbll Qhb QbWZ QAB Q7r QLm QbYe QbNy QC8 Qat QZ Qd5 Qvk QaF Qaa QaE QQ Qa9 QbF QJ Qab QeK QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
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
Definition Ygtq(post:S)ev rec kb:Prop:=exists u after addr ws item L,Ygtf s bs pl rows n bo arr tx log buf address msg fence first lo post u after ev rec addr/\ Live ev rec(ev+n2w 112)%w u/\ Ych s ws bs/\Yhe bs pl bo tx log msg fence L item/\ YbK s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L/\ YbQ s ws item kb bs pl rows n bo arr tx log builder msg fence first/\ Ygto bs pl rows n bo arr tx log buf address msg fence first lo u L ws item kb.
Theorem Ygtr input ctxt s0 k d kb root stack ev rec tail l(post last t y:S)ca o(r:option(result 64)):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d after_sender post ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfW s bs pl rows n bo arr tx log buf address msg fence first lo ->Ygtg s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o true -> (forall after stop,reached after_sender post(nonce_tail true)after ->evaluate(nonce_tail true,after)=(o,stop) ->Yl last=Yl stop ->YsJ after t ev) ->mapped t -> ((exists val,r=Some(panSem.Return val) /\Yl y=Yl t) \/ (exists exn z u,r=Some(Exception(strlit "EvmErr")exn) /\Yl z=Yl t/\ FLOOKUP(locals z)(strlit "err")=Some exn/\evaluate(YwF,z)=(None,u) /\Yl y=Yl u)) -> ~YfW y bs pl rows n bo arr tx log buf address msg fence first lo ->Ygtq post ev rec kb.
Proof.
intros D start Site Body Order Before After N X C Layout Old(en&post' &stop&addr&Witness&Lu&_&_&_&_&St&Keep& (Pass&_) &_&_&_&Next&Run&Finish)Refund M End Bad.
pose proof(Refund post' stop Next Run Finish)as Reject.
apply NNPP;intro Safe;apply Bad.
refine(Ygrr s post' ev bs pl rows n bo arr tx log buf address msg fence first lo start y root stack rec tail l kb Before After N X C Layout Old _ _ _).
{ destruct End as[(v&_&Y)|(ex&z&u&_&Z&Err&Catch&Y)].
- intros cont a Fr0 Gap0 Cls0 Away0 _ W.
destruct(YgtG post' t y ev Reject(YgtF t y ev Y)s bs tx msg fence first cont a Fr0 Gap0 Cls0 Away0 W)as((Regions& ((Et&_) &_) &_&Eq) &Path).
refine(conj Regions(conj Eq(conj Et(conj _ _)))).
+intro L;exact(YH5 post' y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path).
+intros ws item key;exact(YH4 post' y ws item key bs pl rows n bo arr tx log builder msg fence first Path).
- exact(YgqU s post' t y ev bs pl rows n bo arr tx log buf address msg fence first lo Before After Reject(YgqT s t y z u ev bs pl rows n bo arr tx log buf address msg fence first lo ex Before After M Z Err Catch Y)). }
{ intros q Clear Away Hand Cell.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
destruct(proj1 Witness q Clear Away Hand Cell)as(((Reg&_&Apart&Eq) &_) &_).
refine(conj _(conj St(conj _ _))).
- intros owns R;destruct(Reg owns R)as(more&T&Add).
exists more;exact(conj(Pass more T)Add).
- pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
intros b c L8 L232;apply(Apart b c);unfold Yj in*.
+rewrite<-Keep;[exact L8|rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia].
+rewrite<-Keep;[exact L232|rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia].
- rewrite Keep;[exact Eq|exact(proj1(proj2(proj2 Clear)))]. }
intros ws item L Placed Gap Seed Prefix.
destruct(Ygtp s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d post en post' ev rec addr L ws item kb D Site Body Order Before After Seed Prefix Placed Gap Witness Lu)as[Good|Loss];[exact Good|].
exfalso;apply Safe;exists en,post',addr,ws,item,L.
exact(conj Witness(conj Lu(conj Placed(conj Gap(conj Seed(conj Prefix Loss)))))).
Qed.
End Loss.
End Qblm.
Module Qbln.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QZY Qjn Qbll QFt Qat QZ QT QbMP Qvk QaE QQ Qa9 Qac QJ Qab Qaj QN Qdm Qay QbMU Qbx Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation Rows:=(fun L(x:S)=>YbK x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L).
Local Abbreviation Cache:=(fun ws item kb(x:S)=>YbQ x ws item kb bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation jdel:=(Yh guestFn_jdel).
Local Abbreviation Tables:=(fun x:S=>Ybw x bs pl rows n bo arr tx log builder msg fence first).
Lemma Ygts en L ws item kb:mapped en ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ygto bs pl rows n bo arr tx log buf address msg fence first lo en L ws item kb ->exists u caller z last value,reached commit en clear_storage u/\Tables u/\ FLOOKUP(globals u)sk_key=Some(ValWord(YD bs)) /\ Rows L u/\Cache ws item kb u/\ reached clear_storage u YJq caller/\ reached clear_storage u jdel z/\Yl z=Yl caller/\ Tables z/\Yj z tx 32=Yj u tx 32/\ evaluate(jdel,z)=(Some(panSem.Return value),last) /\ (~(Rows L caller/\Cache ws item kb caller) \/ (Rows L z/\Cache ws item kb z/\~(Rows L last/\Cache ws item kb last))).
Proof.
intros M Order Before After(u&t&ret&Site&Init&Key&Ru&Cu&Run&Bad).
pose proof(path_mapped _ _ _ _ M Site)as Map.
set(P:=fun x:S=>Rows L x/\Cache ws item kb x).
assert(Same:forall x y:S,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros a b Data Dom Byte(Ra&Ca).
assert(G:globals b=globals a)by exact(f_equal snd Data).
assert(E:memory b=memory a)by exact(f_equal fst Data).
split.
- pose proof Ra as(prior& (rn&_&_&_&_& (hp&old&fresh&warm&H&A&Max&_) &_) &_).
refine(Yxr a b hp hp bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Ra _ _ Before After).
+constructor;[exact H|unfold Yn;rewrite G;exact H|exact A|exact(conj(N.le_refl _)Max)|now rewrite G|now rewrite G|exact Dom|exact Byte|].
intros;now rewrite E.
+intros;now rewrite G.
- refine(YyK ws item kb bs pl rows n bo arr tx log builder msg fence first a b _ _ Dom Byte _ Ca).
all:intros;first[now rewrite G|now rewrite E]. }
destruct(Yfsb u t ret(proj1 Map)Run)as[Early|(caller&z&last&value&At&Seen&Entry&Eval&Exit)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
exact(False_rect _(Bad(Same u t Early Domain Byte(conj Ru Cu)))).
- exists u,caller,z,last,value.
refine(conj Site(conj Init(conj Key(conj Ru(conj Cu(conj At(conj Seen(conj Entry _)))))))).
destruct Init as(Ready&Reads&Floor&Links).
destruct(YVj u caller(YJq)(strlit "jdel")Y8J bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At ltac:(split;reflexivity)ltac:(vm_compute;reflexivity))as(R&Indexes&Ordered&Linked&Whole&Scratch&Message).
split.
+exact(Yeg caller z _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)Entry)(f_equal memaddrs Entry)(f_equal be Entry) (conj R(conj Indexes(conj Ordered Linked)))).
+split.
*change(Yj(Yl z)tx 32=Yj u tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)).
*split;[exact Eval|].
destruct(classic(P caller))as[Good|Lost];[right|now left].
destruct(Same caller z(f_equal(@Yx _)Entry)(f_equal memaddrs Entry)(f_equal be Entry)Good)as(Rz&Cz).
split;[exact Rz|split;[exact Cz|]].
intros Finish;exact(Bad(Same last t(f_equal(@Yx _)Exit)(f_equal memaddrs Exit)(f_equal be Exit)Finish)).
Qed.
End Loss.
End Qbln.
Module Qblo.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjn Qbln Qbkx Qbky Qbll QbNy Qat QT QT4 Qbjl Qvk QaE QQ Qa9 Qac QJ QY QN Qdm QG Qay QbMU Qbx QaT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation Rows:=(fun L(x:S)=>YbK x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L).
Local Abbreviation Cache:=(fun ws item kb(x:S)=>YbQ x ws item kb bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation jdel:=(Yh guestFn_jdel).
Local Abbreviation Tables:=(fun x:S=>Ybw x bs pl rows n bo arr tx log builder msg fence first).
Theorem Ygtt start en L ws item kb:mapped start ->reached QG.entry_call start commit en ->88<=w2n ws ->w2n ws+40<=w2n bs ->Yhe bs pl bo tx log msg fence L item ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ygto bs pl rows n bo arr tx log buf address msg fence first lo en L ws item kb ->exists u caller,reached commit en clear_storage u/\Tables u/\ FLOOKUP(globals u)sk_key=Some(ValWord(YD bs)) /\ Rows L u/\Cache ws item kb u/\ reached clear_storage u YJq caller/\ ~(Rows L caller/\Cache ws item kb caller).
Proof.
intros M Vis Base Span Gap Order Before After Loss.
destruct(Ygts bs pl rows n bo arr tx log buf address msg fence first lo en L ws item kb(path_mapped _ _ _ _ M Vis)Order Before After Loss)as(u&caller&z&last&value&Site&Init&Key&Ru&Cu&At&Seen&Entry&Tz&Eq&Eval& [Bad|(Rz&Cz&Bad)]).
- exists u,caller;exact(conj Site(conj Init(conj Key(conj Ru(conj Cu(conj At Bad)))))).
- exfalso;apply Bad.
pose proof(reached_trans _ _ _ _ _ _ Vis Site)as Visit.
pose proof(reached_trans _ _ _ _ _ _ Visit Seen)as Path.
pose proof(proj1 Init)as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(YZf u z tx(proj1(path_mapped _ _ _ _ M Visit))Seen Ts)as(tab&addr&_&Slot&T&K).
rewrite<-Eq in Slot.
pose proof Rz as(prior& (rn&State) &_).
pose proof State as(_&_& (_&outer&_&_&_&Id& (_& (_&Field) &_) &_) &_).
rewrite Slot in Field;injection Field as A.
assert(tab=address)by congruence;rewrite H in T,Slot.
assert(High:w2n tx+72<=w2n address).
{ exact(proj1(proj2(proj2 Tz))(Build_record_table 32 20 24 8)address ltac:(do 3 right;now left)Slot). }
destruct(YgqG z addr bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(path_mapped _ _ _ _ M Path)Before After High T K(ex_intro _ rn(ex_intro _ prior(ex_intro _ L State))))as(_&_&_&Updates).
pose proof(YgsP QG.entry_call start z last addr value bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L M ltac:(lia)ltac:(lia)Before After Path Eval T K Rz Updates)as Last.
split;[exact Last|].
pose proof Last as(_& (_&_&_&_&_&RM&_) &_).
exact(YgsO start z last addr value bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ws item kb M Before ltac:(lia)After T K Rz Base Span Cz Gap RM Path Eval).
Qed.
End Loss.
End Qblo.
Module Qblp.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QY8 Qblm Qblo Qbkz Qbl0 QFh Qat QaF QaE QQ Qa9 Qac QJ QY QN QG Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Theorem Ygtu(s start d post:S)ev rec kb:mapped start ->reached QG.entry_call start Yz d ->reached Yz d after_sender post ->Yal bs tx ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Ygtq s bs pl rows n bo arr tx log buf address msg fence first lo post ev rec kb ->False.
Proof.
intros M Site Path Order High After(en&after&addr&ws&item&L& (_&Visit&_) &_&Placed&Gap&_&Prefix&Loss).
pose proof(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Path Visit))as At.
destruct(Ylq s ws bs item(proj1 Prefix)Placed)as(Base&Span).
destruct(Ygtt bs pl rows n bo arr tx log buf address msg fence first lo start en L ws item kb M At Base Span Gap Order ltac:(pose proof(proj1 Order);lia)After Loss)as(u&caller&Clear&Tables&Key&Ru&Cu&Call&Bad).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ At Clear))as Mu.
apply Bad.
refine(YgsT u caller bs pl rows n bo arr tx log builder msg fence first first(n2w 0)address lo L ws item kb Mu Tables Order Key High After Ru Cu Call _).
intros z t ret tab Entered Tz Field T K V Rz Cz Run.
exact(YgsS z t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ws item kb tab ret(path_mapped _ _ _ _ Mu Entered)Order After Tz Field T K V Rz Cz Run).
Qed.
End Loss.
End Qblp.
Module Qblq.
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
Import Qez QaC QaD Qmq QcC QFe Qjn QgW Qbkz Qb9C Qb9G Qb3 QFt QXO QZ QT Qag QU Quw QvH Qvk QaE QQ Qab Qaj Qb8e QN Qar Qdm Qau QqV QnX QaT Qae QbA Qa0 Qaz Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Lemma Ygtv {F}(s t:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first spec dst key value ret hp stop:YbQ s ws item kb bs pl rows n bo arr tx log builder msg fence first ->List.In spec tx_rows ->Yj s tx(record_offset spec)=Word dst ->Yn s hp ->Yn t stop ->w2n hp<=w2n stop<=w2n Yy ->Yf0T s dst key ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YbQ t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros P Member Field H Ptr(Grow&Cap)Sup M T K V Run.
pose proof(YFS s ws item kb bs pl rows n bo arr tx log builder msg fence first P)as Tables.
set(O:=Ynh ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(Yf0W s t bs tx msg fence first spec dst key value ret O BsR TxR MsgR M Tables Member Sup Field T K V Run)as(Post&Keep&_).
destruct P as((h&Old&_&_&Low&C) &A&Gap&_).
refine(YP5 t ws item kb bs pl rows n bo arr tx log builder msg fence first _ A Gap Post).
unfold Yn in Old,H;rewrite H in Old;injection Old as<-.
destruct Post as(h' &_&_&_&Hp&Align&_).
unfold Yn in Hp,Ptr;rewrite Ptr in Hp;injection Hp as<-.
exists stop;refine(conj Ptr(conj Align(conj Cap(conj Low _)))).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(YiR s t hp stop ws item C Grow _ D B _).
- exact(Yap _ _(proj1 decoder_keeps_ws) (Yh guestFn_htab_set,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run).
- intros b len a Reg Cell;exact(Keep b len a(or_intror Reg)Cell).
Qed.
Theorem Ygtw {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws row kb tab ret buf:let Rows:=fun st=>YbK st bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in let Cache:=fun st=>YbQ st ws row kb bs pl rows n bo arr tx log builder msg fence first in mapped s ->Yci s bs tx msg fence first buf ->w2n log+YP<=w2n tx ->Ybw s bs pl rows n bo arr tx log builder msg fence first ->Yj s tx 56=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")buf ->Ya s(strlit "value")(n2w 1) ->Rows s ->Cache s ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Rows t/\Cache t.
Proof.
intros RowsP Cache M Order After(Ready&Index&Floor&Links)Field T K V Rows Prefix Run.
set(spec:=Build_record_table 56 20 24 8).
assert(Member:List.In spec tx_rows)by(do 6 right;now left).
destruct(Links spec Member)as(hp&item&H&Slot&Row).
change(Yj s tx 56=Word(Yq item))in Slot.
rewrite Slot in Field;injection Field as<-.
pose proof Ready as(h&_&_&_&Ptr&Al&Limit&_).
pose proof(Yde s hp h H Ptr)as E;subst h.
assert(Query:Yf0T s(Yq item)buf).
{ exists hp,item;refine(conj H(conj eq_refl(conj Row _))).
exact(YgTe s bs tx msg fence first buf spec hp item Order Member eq_refl Slot H(proj1 Row)). }
destruct(YpM s t hp ret M H Al Limit Run)as(_&stop&Stop&_&Span).
pose proof(proj1 Span)as Grow.
split.
2:{ exact(Ygtv s t ws row kb bs pl rows n bo arr tx log builder msg fence first spec _ buf(n2w 1)ret hp stop Prefix Member Slot H Stop Span Query M T K V Run). }
pose proof Rows as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
pose proof(Yf1m s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=YHd(YS bs pl rows n bo arr tx log builder fence first)L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(Yf0W s t bs tx msg fence first spec _ buf(n2w 1)ret O BsR TxR MsgR M Tables Member Query Slot T K V Run)as(Own&Keep&_).
pose proof(YgsR s t bs tx msg fence first O hp spec buf _ ret Tables Member M T Slot K V Run(or_intror(or_intror(or_intror(or_introl eq_refl))))H)as Mutable.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
assert(Inner:forall q b len a,List.In q L ->YV q b len ->YA b len a ->memory t a=memory s a).
{ intros q b len a I Seg Cell;apply(Keep b len a);[right;exists q;auto|exact Cell]. }
pose proof(Yf1n s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Stop Grow Dom B Inner Own)as Et.
destruct RM as(h&old&fresh&warm&Lay).
pose proof(Yde s hp h H(proj1 Lay))as E;subst h.
clear Al.
destruct Own as(top&old' &fresh' &warm' &Pt&Al&Hi&BT&TF&FM&MF&Fh&Bs&Ts&Bl&Tl&Wl&Gr&ND&Bounds).
pose proof(Yde t stop top Stop Pt)as E;subst top.
pose proof Lay as(_&_&_&_&_&_&_&_&Bs0&Ts0&_).
refine(Yf25 s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L Rows Lay _ Grow After Dom B _ _ _ Et Mutable _).
- refine(conj Pt(conj Al(conj Hi(conj BT(conj TF(conj FM(conj MF(conj Fh(conj Bs(conj Ts(conj Bl(conj Tl(conj Wl(conj _(conj ND _))))))))))))))).
+exact(Yf06 t stop _ O _(fun b len Own=>or_introl Own)Gr).
+intros b len Own;exact(Bounds b len(or_introl Own)).
- intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;apply(YgsQ s t _(proj1 M)Run);cbn;auto.
- intros a Cell;exact(Keep tx 72 a TxR Cell).
- intros a Cell;apply(Keep log YP a);[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
- intros q I b len a;exact(Inner q b len a I).
Qed.
Local Abbreviation body:=(Yh guestFn_mark_account_created).
Local Definition created_row:=Build_record_table 56 20 24 8.
Local Definition created_mark:=Yd5 56 "addr".
Local Definition marked_return:prog 64:=panLang.Return(panLang.Const(n2w 0)).
Local Example created_mark_shape:body=Seq created_mark marked_return.
Proof. reflexivity. Qed.
Theorem Ygtx {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb addr ret:let Rows:=fun st=>YbK st bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in let Cache:=fun st=>YbQ st ws item kb bs pl rows n bo arr tx log builder msg fence first in mapped s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ybw s bs pl rows n bo arr tx log builder msg fence first ->Ya s(strlit "addr")addr ->Yci s bs tx msg fence first addr ->Rows s ->Cache s ->evaluate(body,s)=(Some(panSem.Return ret),t) ->Rows t/\Cache t.
Proof.
intros R C Map Before After Ready Addr Safe Rs Cs Run.
rewrite created_mark_shape in Run.
destruct(YaE created_mark marked_return s t ret eq_refl Run)as(mid&Mark&Tail).
change(evaluate(panLang.Return(panLang.Const(n2w 0)),mid)=(Some(panSem.Return ret),t))in Tail.
apply YpX in Tail;subst t.
pose proof(proj1 Ready)as(hp&old&fresh&warm&Ptr&Align&Hi&BsTx&TxFence&Fence&Msg&First&Bs&Ts&BlockRows&TxRows&WarmRows&OriginalGroup&Distinct&Bounds).
assert(Member:List.In created_row tx_rows)by(cbn[created_row tx_rows List.In];tauto).
destruct(Ybo s tx _ fresh created_row TxRows Member)as(pre&stored&post&Rows& (Slot&_)).
destruct(proj2(proj2(proj2 Ready))created_row Member)as(h&row&Hp&Cell&Live).
change(Yn s hp)in Ptr.
unfold Yn in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-.
assert(Val:Yq stored=Yq row)by(pose proof(proj2 Slot)as Stored;change(Yj s tx 56=Word(Yq stored))in Stored;change(Yj s tx 56=Word(Yq row))in Cell;congruence).
rewrite Val in Slot.
destruct(YlX s mid 56 "addr" tx(Yq row)addr(proj1 Map)Ts Slot Addr Mark)as(en&fin&value&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Map).
assert(Pe:Yn en hp)by(change(Yn(Yl en)hp);rewrite Entry;exact Ptr).
assert(Ce:Yj en tx 56=Word(Yq row))by(change(Yj(Yl en)tx 56=Word(Yq row));rewrite Entry;exact Cell).
pose proof(Yeg s en bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx F)Entry)(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Ready)as LiveE.
destruct(Ygtw en fin bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb(Yq row)value addr Me(Ycf s en bs tx msg fence first addr(Ya3 s en _ _ _ _ _ Entry)Safe)After LiveE Ce T K V(YcW s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Entry Rs) (YcT s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Cs)Body)as(Rf&Cf).
split.
- exact(YcW fin(empty_locals mid)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Exit Rf).
- exact(YcT fin(empty_locals mid)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit Cf).
Qed.
End Qblq.
Module Qblr.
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
Import Qbw QFe Qjn QgW Qbl2 Q1w Qb3 QbcJ QbcQ QFt Qat QT QU Qaw Qan Qvk Qah QaE QQ Qdc Qac Qai QRe QJ QaW Qb0 Qeq Qfn QY QN Qte QG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation optional_body:= (Yh guestFn_get_account_optional).
Local Abbreviation final_account:= (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test:= (If Yri YgK panLang.Skip).
Local Example optional_decl:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional_body,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem Ygty input ctxt s0 k sys en z ret lower ws item L kb bs pl rows n bo arr tx log buf address msg fence first lo target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let Rows:=fun x=>YbK x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in let Cache:=fun x=>YbQ x ws item kb bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_account)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya5 start ws ->Ya en(strlit "addr")target ->Yb1 en bs tx ->Yci en bs tx msg fence first target ->Rows en ->Cache en ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return ret),z) ->Rows z/\Cache z.
Proof.
intros D start main builder Rows Cache Sys Visit U P Time Sponge Before After Work Addr Index Key Ren Cen Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as Root.
destruct(Yd7Z input ctxt s0 k en z ret D Root Run)as(args&ls0&result&y&A0&L0&Get0&HighK).
rewrite YwG in Visit,Run.
destruct(Yfc _ _ _ _ _ _ _ _ _ _ Visit Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
rewrite A0 in Args;injection Args as<-.
rewrite(proj1 M),L0 in Lookup;injection Lookup as Eb Els Er;subst body ls rt.
pose proof(eq_trans(eq_sym Get)Get0)as Same;injection Same as Ev Ez;subst value mid.
destruct(Yd8 _ _ _ _ _ _ _ _ optional_decl L0)as(m0& -> &Lm&_).
assert(Em:m0=target).
{ cbn[extra.OPT_MMAP eval]in A0;unfold Ya in Addr;change(FLOOKUP(locals en)(strlit "addr"))with(eval en(Qdc.loc "addr"))in Addr;rewrite Addr in A0;injection A0 as E;exact(eq_sym E). }
subst m0.
set(e:=set_locals ls0(dec_clock en))in*.
assert(K:Ya e(strlit "addr")target)by(unfold Ya,e;cbn[set_locals locals];exact Lm).
destruct(YlT e bs tx msg fence first target(Ycf en e _ _ _ _ _ _(Ya3 en e _ _ _ _ _ eq_refl)Key) (YFt en e bs tx Index eq_refl eq_refl eq_refl eq_refl))as(Tk&Bk).
pose proof(YaP _ _ _ _ ReadSite)as Bound;change(clock(snd(evaluate(main,sys)))<=clock(snd(evaluate(optional_body,e))))in Bound;rewrite Get0 in Bound;cbn[snd]in Bound.
pose proof(YgYN input ctxt s0 k e y result lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L D(reached_trans _ _ _ _ _ _ Sys ReadSite)U P Get0(N.le_trans _ _ _ Time Bound)Sponge Before After target Tk Bk K(YcW en e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Ren))as Ry.
pose proof(YgYE input ctxt s0 k sys e y result lower ws item kb bs pl rows n bo arr tx log builder msg fence first D Sys ReadSite U P Get0(N.le_trans _ _ _ Time Bound)Work Sponge target Tk Bk K(YcT en e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cen))as Cy.
pose proof Ry as(_& (_&_&_&_&_& (hp&old&fresh&warm&Ptr&Align&Lim&Bt&Tf&Fm&Mf&Fh&_) &_) &_).
destruct(YgYl start sys y(set_var(strlit "a")result(set_locals(locals en)y))last z main hp ret M0(Qaw.Yab _ _ _ D)Sys Post Ptr Align Lim ltac:(lia)eq_refl Tail Frame HighK)as(stop&Out).
exact(fresh_layout y z hp stop bs pl rows n bo arr tx log buf msg fence first address lo L ws item kb Out Sponge(proj1 Work)Before After Ry Cy).
Qed.
End Qblr.
Module Qbls.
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
Import QFe Qjn QgW QUl Qblr Qbl1 Qbl2 Qbf8 QE2 Qb3 QFt QbNy Qat QT QU Qan Qvk QaF Qah Qvg QyM QaE QQ QbO Qa9 Qai QJ QaW Qb0 Qab Qaj QY QN Qdm QG Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation nonce:=(Yh guestFn_increment_nonce).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Theorem Ygtz input ctxt initial k sys d(s t:S)ca lower ws item kb L bs pl rows n bo arr tx log buf address msg fence first lo ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let Tables:=fun u:S=>Ybw u bs pl rows n bo arr tx log builder msg fence first in let Rows:=fun x:S=>YbK x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in let Cache:=fun x:S=>YbQ x ws item kb bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call boot main sys ->reached main sys Yz d ->reached Yz d nonce s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->lower<=clock(snd(evaluate(main,sys))) ->mapped s ->Tables s ->Ya s(strlit "addr")ca ->Yci s bs tx msg fence first ca ->w2n YG<=w2n bs ->Yal bs tx ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Ya5 boot ws ->88<=w2n ws ->w2n ws+40<=w2n bs ->Yhe bs pl bo tx log msg fence L item ->Rows s ->Cache s ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->Rows t/\Cache t.
Proof.
intros D boot main builder Tables Rows Cache Sys Dispatch Path U P Clock M I Addr Key Floor Order High After Work Base Span Gap Rs Cs Call.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(reached_trans _ _ _ _ _ _ Dispatch Path)as Sub.
pose proof(reached_trans _ _ _ _ _ _ Sys Sub)as Site.
pose proof(YaP _ _ _ _ Sub)as Bound.
change(clock(snd(evaluate(main,sys)))<=clock(snd(evaluate(nonce,s))))in Bound.
rewrite Call in Bound;cbn[snd]in Bound.
assert(Read:forall g z val,reached nonce s(Yh guestFn_get_account)g ->Yl g=Yl s ->Ya g(strlit "addr")ca ->evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->Tables z/\Ycc s z bs tx msg fence first/\Rows z/\Cache z).
{ intros g z val At E Arg Get.
pose proof(Yeg s g bs pl rows n bo arr tx log builder msg fence first(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)I)as Tg.
pose proof(Ya3 s g bs tx msg fence first E)as Pass.
pose proof(Ycf s g _ _ _ _ _ _ Pass Key)as K.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(QY.reached_trans _ _ _ _ _ _ Site At)as Root.
destruct(Y0W input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val D Root U P Tg Arg K Floor Get ltac:(lia))as(New&Keep&Words).
split;[exact New|split;[intros X H;exact(Keep X(Pass X H))|]].
exact(Ygty input ctxt initial k sys g z val lower ws item L kb bs pl rows n bo arr tx log buf address msg fence first lo ca D Sys(reached_trans _ _ _ _ _ _ Sub At)U P Clock Floor Before After Work Arg(proj1(proj2 Tg))K(YcW s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E Rs) (YcT s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Cs)Get). }
unshelve epose proof(YgfV s t ret ca M Addr _ Call)as Case.
2:destruct Case as(g&z&val&u&last&v&hp&top&Visit&E&Arg&Get&At&A&Fresh&Frame&Body&End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live&Ix&Ord&Links) &Own&Rz&Cz).
pose proof(Ysn z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Pass:Ycc s u bs tx msg fence first)by(intros X H;exact(proj1(Yxq z u bs tx msg fence first hp top Frame X(Own X H)))).
destruct(fresh_layout z u hp top bs pl rows n bo arr tx log buf msg fence first address lo L ws item kb Fresh Floor(proj1 Work)Before After Rz Cz)as(Ru&Cu).
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Sd.
destruct(YkZ input ctxt initial k d _ u D Sd(reached_trans _ _ _ _ _ _ Path At))as(base&BG&K).
pose proof(proj1 New)as(_&_&_&_&_&_&_&_&_&_&_&_&B&_).
rewrite B in BG;injection BG as<-.
assert(M0:mapped boot)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
destruct(commit_layout bs pl rows n bo arr tx log buf address msg fence first lo boot u last v ca L ws item kb M0(reached_trans _ _ _ _ _ _ Site At)Base Span Gap Order High After New K Ru Cu A(or_intror(Ycf s u _ _ _ _ _ _ Pass Key))Body)as(Rt&Ct).
split.
- exact(YcW last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After End Rt).
- exact(YcT last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Ct).
Qed.
End Qbls.
Module Qblt.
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
Import QFe Qjn QgW Qbl1 Qblq QxL Qbls QbfY QbgR Qbfa QFt QbNy QC8 Qat QT Qan Qvk QaF Qah QyM QaE QQ Qa9 Qac Qai QJ Qb0 Qab QY QN Qdm QG Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Ygu0 input ctxt initial k sys d(s z:S)ca lower ws item kb L bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let Tables:=fun u:S=>Ybw u bs pl rows n bo arr tx log builder msg fence first in let Rows:=fun x:S=>YbK x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in let Cache:=fun x:S=>YbQ x ws item kb bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call boot main sys ->reached main sys Yz d ->reached Yz d(Yh guestFn_start_child)s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->lower<=clock(snd(evaluate(main,sys))) ->storage_layout boot d bs pl rows n bo arr tx log buf address msg fence first lo kb ->Tables s ->Yci s bs tx msg fence first ca ->w2n YG<=w2n bs ->Yal bs tx ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Ya5 boot ws ->88<=w2n ws ->w2n ws+40<=w2n bs ->Yhe bs pl bo tx log msg fence L item ->Rows s ->Cache s ->creation_trace s ca z ->Rows z/\Cache z.
Proof.
intros D boot main builder Tables Rows Cache Sys Dispatch Path U P Clock Layout Ts Ks Floor Order High After Work Base Span Gap Rs Cs(a&b&c&v&e&f&A& (Del&_&ret&Done) &B& (Mark&Arg&rv&Mk) &E& (Inc&Addr&ri&Run) &F).
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(M0:mapped boot)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Sd.
pose proof(reached_trans _ _ _ _ _ _ Path Del)as Da.
pose proof(reached_trans _ _ _ _ _ _ Sd Da)as Sa.
pose proof(path_mapped _ _ _ _ M0 Sa)as Ma.
assert(Frame:forall x y:S,Yl y=Yl x ->Rows x ->Cache x ->Rows y/\Cache y).
{ intros x y Eq R C;exact(conj(YcW x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq R) (YcT x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq C)). }
destruct(Frame s a A Rs Cs)as(Ra&Ca).
destruct(YNE bs pl rows n bo arr tx log buf msg fence first s a ca A Ts Ks)as(Ta&Ka).
destruct(YkZ input ctxt initial k d _ a D Sd Da)as(base&BG&K).
pose proof(proj1 Ta)as(_&_&_&_&_&_&_&_&_&_&_&_&Block&_).
rewrite Block in BG;injection BG as<-.
destruct(YgsV bs pl rows n bo arr tx log buf address msg fence first lo boot a b ret L ws item kb M0 Sa Base Span Gap Order High After Ta K Ra Ca Done)as(Rb&Cb).
destruct(Ygg1 input ctxt initial k d d a b bs pl rows n bo arr tx log buf address msg fence first lo kb ca ret D Sd Da eq_refl Layout Ma Ta Ka Order Before After Done)as(Tb&Kb&_).
destruct(Frame b c B Rb Cb)as(Rc&Cc).
destruct(YNE bs pl rows n bo arr tx log buf msg fence first b c ca B Tb Kb)as(Tc&Kc).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sd(reached_trans _ _ _ _ _ _ Path Mark)))as Mc.
destruct(Ygtx c v bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ws item kb ca rv Mc Before After Tc Arg Kc Rc Cc Mk)as(Rv&Cv).
destruct(YUr c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Arg Kc Mk)as(Tv&Pass&_).
destruct(Frame v e E Rv Cv)as(Re&Ce).
destruct(YNE bs pl rows n bo arr tx log buf msg fence first v e ca E Tv(Ycf c v _ _ _ _ _ _ Pass Kc))as(Te&Ke).
pose proof(reached_trans _ _ _ _ _ _ Path Inc)as De.
destruct(Ygtz input ctxt initial k sys d e f ca lower ws item kb L bs pl rows n bo arr tx log buf address msg fence first lo ri D Sys Dispatch De U P Clock(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sd De))Te Addr Ke Floor Order High After Work Base Span Gap Re Ce Run)as(Rf&Cf).
exact(Frame f z F Rf Cf).
Qed.
End Qblt.
Module Qblu.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QC9 QY8 Qblh Qblp Qbkk Qbll Q7r Qb3 Qat QZ Qd3 QbZ QaF Qaa Qao Qah Q6L QaE QfJ QQ Qa9 QJ QN QG Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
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
Definition Ygu1(pre:S)ev rec kb:Prop:= (forall a,YeN ev rec a ->(forall i,List.In i Ykb ->a<>(ev+n2w i)%w) ->Ye3 ev rec a ->cellP s ev rec a(memory s a) ->Ylk s pre bs tx msg fence first ev rec a) /\ Ygrq s pre bs pl rows n bo arr tx log buf address msg fence first lo kb.
Theorem Ygu2 input ctxt s0 k d kb ev rec(post en post':S)addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d after_sender post ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YD bs)+64<=w2n log ->YH ev ->w2n rec+104<=w2n ev ->Ygtf s bs pl rows n bo arr tx log buf address msg fence first lo post en post' ev rec addr ->Live ev rec(ev+n2w 112)%w en ->YaB post' ev rec -> (forall q,w2n rec<=w2n q ->memory post' q=memory en q) ->Ycc en post' bs tx msg fence first ->Ygu1 post' ev rec kb.
Proof.
intros D start Site Body Order Before After KeyGap Fr Bound Witness Lu St Keep Pass.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Ygtu bs pl rows n bo arr tx log buf address msg fence first lo s start d post ev rec kb M0 Site Body Order KeyGap After)as Safe.
split.
{ intros q Clear Away Hand Cell.
destruct(proj1 Witness q Clear Away Hand Cell)as(((Reg&_&Apart&Eq) &_) &_).
refine(conj _(conj St(conj _ _))).
- intros owns R;destruct(Reg owns R)as(more&T&Add).
exists more;exact(conj(Pass more T)Add).
- pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
intros b c L8 L232;apply(Apart b c);unfold Yj in*.
+rewrite<-Keep;[exact L8|rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia].
+rewrite<-Keep;[exact L232|rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia].
- rewrite Keep;[exact Eq|exact(proj1(proj2(proj2 Clear)))]. }
intros ws item L Placed Gap Seed Prefix.
destruct(Ygtp s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d post en post' ev rec addr L ws item kb D Site Body Order Before After Seed Prefix Placed Gap Witness Lu)as[Good|Loss];[exact Good|].
exfalso;apply Safe;exists en,post',addr,ws,item,L.
exact(conj Witness(conj Lu(conj Placed(conj Gap(conj Seed(conj Prefix Loss)))))).
Qed.
End Loss.
End Qblu.
Module Qblv.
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
Import QbcT QbcB QY8 Qbc7 QBJ QZZ QbcA Qbc6 Qbli Qblh Qblk Qblc Qbld Q7r Qbcs QbgQ Qbg1 Qbfw Qat QZ QT QU QkL QbZ Qao QaG Q4F QaN QJ Qab Qbv Qae0 QN Qae Qad.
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
Local Abbreviation Ready:=(YghT bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Launch:=(YeW bs tx msg fence first).
Local Abbreviation Watch:=(creation_watched s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition Ygu3(h t:S)second r:Prop:=exists pre u ls rt mid o ev rec x ls' z val last,let en:=set_locals ls(dec_clock u)in let post:=set_var(strlit "sender")val(set_locals(locals x)z)in evaluate(creation_prefix second,h)=(None,pre) /\Yl pre=Yl en/\ caller_path Yjy(YDi second)u(creation_body second)h/\ QJ.entry_call u(strlit "generic_create")(creation_args second)YbT ls rt/\ reached(creation_body second)h YbT en/\Y21 u en mid t r/\ Ready s h pre second/\evaluate(YbT,en)=(o,mid) /\ ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\ YE pre ev/\YH ev/\w2n rec+104<=w2n ev/\YaB pre ev rec/\ caller_path account_mark Qbc7.sender_site x YbT en/\ reached YbT en(Yh guestFn_get_account)(set_locals ls'(dec_clock x)) /\ evaluate(Yh guestFn_get_account,set_locals ls'(dec_clock x))=(Some(panSem.Return val),z) /\ reached YbT en after_sender post/\evaluate(after_sender,post)=(o,last) /\Yl mid=Yl last/\ (creation_watched s bs pl rows n bo arr tx log buf address msg fence first lo ev rec post/\ ((Live ev rec(ev+n2w 112)%w post/\(forall q,w2n rec<=w2n q<w2n ev ->memory post q=memory pre q) /\Launch post/\YgXn post last o/\ (forall i,(i=168 \/i=176) \/i=88 \/i=16 \/i=232 ->Yj post ev i=Yj pre ev i) /\Yj post ev 216=panSem.Word(n2w 0)) /\ (exists prior ca,evaluate(creation_cut true second,h)=(None,prior) /\ Live ev rec(ev+n2w 112)%w prior/\Yn prior ca/\aligned 3 ca/\ w2n ca+24<=w2n(Yac ca(n2w 24)) /\w2n(Yac ca(n2w 24))<=w2n Yy/\ Ya post(strlit "contract_address")ca/\YJE en x ev/\ Yn pre(Yac ca(n2w 24)) /\YxS post(Y8(memory post)ev 168)ca/\ YgYQ s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o/\ Ygtg s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o false))).
Theorem Ygu4(h t:S)second r:YgtN s bs pl rows n bo arr tx log buf address msg fence first lo t ->Ygtj s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->Ygtn s bs pl rows n bo arr tx log buf address msg fence first lo h t second r \/ (Ygie s bs pl rows n bo arr tx log buf address msg fence first lo h t second r/\ Ygu3 h t second r).
Proof.
intros Safe(pre&u&ls&rt&mid&o&ev&rec&x&ls' &z&val&last&Exec&Eq&Origin&Entry&At&Out&Setup&Body&Flow&Act&Fr&Gap&St&Caller&Visit&Read&Post&Tail&Exit&Old&Warm&prior&ca&Cut&Before&Hp&Align&Room&Limit&LocalKey&Clear&Alloc&Key&Alive& [(v&Lv&_&_&_&Hi&Refund)|(hit&Nonce&Reject)]).
- exfalso;refine(Safe ev rec v _(YgtP s bs pl rows n bo arr tx log buf address msg fence first lo _ v ev rec Fr Gap Old Lv Hi)Refund).
destruct Setup as(e&c&_&_&Stack&Live0&_).
pose proof(proj1 St)as(E&R&_);pose proof(proj1 Live0)as(E0&R0&_).
unfold YE in E,E0;rewrite E in E0;injection E0 as<-.
rewrite R in R0;injection R0 as<-;exact Stack.
- pose proof Warm as Weak.
destruct Warm as(W1&W2&W3&W4&W5&W6).
assert(OldFields:forall i,(i=168 \/i=176) \/i=88 ->Yj(set_var(strlit "sender")val(set_locals(locals x)z))ev i=Yj pre ev i)by(intros;apply W5;tauto).
pose proof(conj W1(conj W2(conj W3(conj W4(conj OldFields W6)))))as Warm.
destruct hit.
+left;exists pre,u,ls,rt,mid,o,ev,rec,x,ls',z,val,last.
do 19(split;[assumption|]).
split;[exact Old|split;[exact Warm|]].
exists prior,ca;do 12(split;[assumption|]);exact(Reject eq_refl).
+right;split.
*exists pre,u,ls,rt,mid,o,ev,rec,x,ls',z,val,last.
do 19(split;[assumption|]).
split;[exact Warm|];exists prior,ca;do 10(split;[assumption|]);exact(Ygti s bs pl rows n bo arr tx log buf address msg fence first lo _ last ev rec ca o false Nonce).
*exists pre,u,ls,rt,mid,o,ev,rec,x,ls',z,val,last.
do 19(split;[assumption|]).
split;[exact Old|split;[exact Weak|]].
exists prior,ca;do 11(split;[assumption|]);exact Nonce.
Qed.
End Loss.
End Qblv.
Module Qblw.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QZ QbZ Qao QaU QQ QRJ QlD QJ QbD Qaj QB8 QzO QN Qa3 QHV Qak.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Lemma Y1e {F}(x z:state 64 F)ev:YiV x ev ->(forall i,i=16 \/i=232 ->Yj z ev i=Yj x ev i) ->YiV z ev.
Proof. unfold YiV,Ybk;intros Fit K;rewrite !K by auto;exact Fit. Qed.
Lemma Ygu5 {F}(x z:state 64 F)ev rec args p ls rt rv:mapped x ->YH ev ->YaB x ev rec ->QJ.entry_call x(strlit "stack_pop")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return rv),z) ->YiV z ev.
Proof.
intros M Fr((E&_&_&b&h&c&fp&top&B&H&C&Size&Lim&_) &_) (vs&A&L&_)Body.
assert(Bounds:YcML x ev)by(unfold YcML,Ybk;rewrite H,C;cbn;lia).
set(mid:=set_var(strlit "gasv")rv(set_locals(locals x)z)).
destruct(YcMP x mid(strlit "gasv")(strlit "stack_pop")args ev 1 eq_refl M Fr E Bounds ltac:(exists vs,p,ls,rt,rv,z;auto))as(_&_&Count&Cap).
change(YiV mid ev);unfold YiV,YcML in*;lia.
Qed.
Lemma Ygu6 {F}(x z:state 64 F)ev rec args p ls rt r:mapped x ->YH ev ->YaB x ev rec ->QJ.entry_call x(strlit "stack_pop")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YiV x ev ->YiV z ev.
Proof.
intros M Fr St Enter Run Flow Fits.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction Flow.
- exact(Ygu5 x z ev rec args p ls rt v M Fr St Enter Run).
- destruct Enter as(vs&_&L&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)QHV.YGf L)as ->.
pose proof(YQF(set_locals ls(dec_clock x))z tag ex(proj1 M)Run)as Eq.
apply(Y1e x z ev Fits);intros;unfold Yj;rewrite(f_equal fst Eq:memory z=memory x);reflexivity.
Qed.
Lemma Ygu7 {F}(e y:state 64 F)key sh args q ev rec(I:state 64 F->Prop):let stmt:=DecCall key sh(strlit "stack_pop")args q in mapped e ->YH ev ->YaB e ev rec -> (forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->I x ->I z) ->YcQ stmt e I stmt(strlit "stack_pop")args ->Yea stmt e(fun x=>I x/\YiV x ev)q ->I e ->evaluate(stmt,e)=(None,y) ->I y/\YiV y ev.
Proof.
intros stmt M Fr St Same Pop Next Seed Run.
unfold stmt in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[p[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock e=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call e(strlit "stack_pop")args p ls rt)by(exists vs;auto).
destruct(evaluate(p,_))as[[res|]z]eqn:B in Run;[destruct res as[| | | |rv| |]|];try discriminate Run.
destruct(_&&_)%bool eqn:Sh in Run;[|discriminate Run];apply andb_true_iff in Sh as(S&T);apply bool_decide_spec in S,T.
lazymatch type of Run with context[evaluate(q,?st)]=>set(en:=st)in Run end.
destruct(evaluate(q,en))as[r u]eqn:Body in Run;injection Run as -> <-.
assert(At:reached stmt e q en)by(eapply reached_child;[exact(reached_root _ _)|unfold stmt;eapply continuation_run;eassumption]).
pose proof(Pop _ _ _ _ _ _(reached_root _ _)Seed Enter B Logic.I)as K.
destruct(Next en None u At(conj(Same z en eq_refl eq_refl eq_refl K) (Ygu5 e z ev rec args p ls rt rv M Fr St Enter B))Body Logic.I)as(Final&Fit).
split;[apply(Same u);try reflexivity;exact Final|exact Fit].
Qed.
End Qblw.
Module Qblx.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QZZ QgW Qblu QbfN QbfR QzQ QNu Qblv QAB QdU Qb3 Qat QZ Qhg QT QU QbZ QaF Qao Qbj QaE QQ Qa9 Qac QJ Qab QY QnA QN Qdm QaG QG Qay Qba QnD QGb QbdV Qaa.
Import lemmas.
Import Qblw QB8 QBJ.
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
Theorem Ygu8 input ctxt s0 k d kb h t second r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d(creation_body second)h ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YD bs)+64<=w2n log ->Ygu3 s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->exists after stop o ev rec ca sender,Ygg2 t r stop o/\ reached(creation_body second)h(nonce_tail false)after/\ evaluate(nonce_tail false,after)=(o,stop) /\ ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\ YH ev/\w2n rec+104<=w2n ev/\YaB after ev rec/\ Ybw after bs pl rows n bo arr tx log builder msg fence first/\ Ya after(strlit "sender_address")sender/\Ycv bs tx msg fence first after sender/\ Ya after(strlit "contract_address")ca/\Yci after bs tx msg fence first ca/\ YaB s ev rec/\ ((forall pre,evaluate(creation_prefix second,h)=(None,pre) ->YiV pre ev) ->YiV after ev) /\ record_words s after rec/\YpO s after ev/\ Ygu1 s bs pl rows n bo arr tx log buf address msg fence first lo after ev rec kb.
Proof.
intros D start Site Via SK Before After HighGap(pre&u&ls&rt&mid&o&ev&rec&x&ls' &z&val&last&PrefixRun&_&_&_&At&Out&Setup&Generic&Flow&_&Fr&Gap&Pre&_&_&_&Post&_&Back&_& (LivePost&Rec&_&_&Log&Zero) &prior&ca&_&LiveP&Hp&Al&_&_&_&_&_&_&_&entry&after&stop&sender&Witness&LiveU&Record&Fields&R&Tables&Stack&High&Heap&CA&Sender&Key&Next&Run&Final).
pose proof LiveP as((_&_& (((RM&_) &_) &_) &_) &_).
pose proof(YgTc prior after bs tx msg fence first ca pl rows n bo arr log builder RM Hp Al R)as Owner.
exists after,stop,o,ev,rec,ca,sender.
split;[exact(Ygg4 _ _ _ _ _ _ _ Out Generic(eq_trans Back Final))|].
split;[exact(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Post Next))|].
split;[exact Run|];split;[exact Flow|];split;[exact Fr|];split;[exact Gap|];split;[exact Stack|].
split;[exact Tables|];split;[exact Sender|];split;[exact Key|];split;[exact CA|];split;[exact Owner|].
destruct Setup as(p&c&_&_&Original&Old&_&_&_&_&_&_& (tail&root&stack&_&_&hp&_&_&_&_&_&Up&_) &_).
pose proof(proj1 Pre)as(E0&C0&_);pose proof(proj1 Old)as(E1&C1&_).
unfold YE in E0,E1;rewrite E0 in E1;injection E1 as<-;rewrite C0 in C1;injection C1 as<-.
split;[exact Original|].
split.
{ intro Fit;apply(Y1e pre after ev(Fit pre PrefixRun));intros i I.
transitivity(Yj entry ev i).
- unfold Yj;apply High.
destruct Fr as(_&Top&_);change(w2n ev+280<=2965299200)in Top.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite Fields by tauto;apply Log;tauto. }
split.
{ intros i I;unfold Yj.
assert(Slot:w2n(rec+n2w i)%w=w2n rec+i)by(apply Yo;pose proof(w2n_lt ev);lia).
rewrite High,Record,Rec by lia;exact(proj1(proj2 Up)i I). }
split.
{ intros q H;rewrite High by lia.
destruct LiveU as((_&_&_&_&Hi) &_);exact(Hi q H). }
exact(Ygu2 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec _ entry after sender D Site(reached_trans _ _ _ _ _ _ Via(reached_trans _ _ _ _ _ _ At Post))SK Before After HighGap Fr Gap Witness LiveU Stack High(proj1 Heap)).
Qed.
End Loss.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Theorem Ygu9 input ctxt s0 k d kb h t second r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d(creation_body second)h ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YD bs)+64<=w2n log ->mapped h ->Ygu3 s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->exists after ev rec ca sender sp fp m site last o,Ygg2 t r last o/\ reached(creation_body second)h(nonce_tail false)after/\ reached(nonce_tail false)after YWC site/\ Yq1 o/\evaluate(YWC,site)=(o,last) /\ Ya site(strlit "cm")m/\Ya site(strlit "contract_address")ca/\ Ya site(strlit "child_mark")sp/\Ya site(strlit "child_mem_mark")fp/\ scratchStart<=w2n fp/\w2n fp<=w2n m/\w2n m+176<=w2n sp/\w2n sp<=w2n ev/\ globals site=globals after|+ (strlit "scratch_ptr",ValWord m) /\ Yj site m 16=panSem.Word sender/\Yj site m 32=panSem.Word ca/\ Yj site m 152=Yj after ev 168/\Yj site m 160=Yj after ev 176/\ (forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory site a=memory after a) /\ YH ev/\w2n rec+104<=w2n ev/\YaB after ev rec/\ Ybw after bs pl rows n bo arr tx log builder msg fence first/\ Ycv bs tx msg fence first after sender/\Yci site bs tx msg fence first ca/\ FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp) /\ FLOOKUP(globals after)(strlit "frame_mem_ptr")=Some(ValWord fp) /\ YaB s ev rec/\ ((forall pre,evaluate(creation_prefix second,h)=(None,pre) ->YiV pre ev) ->YiV after ev) /\ record_words s after rec/\YpO s after ev/\ Ygu1 s bs pl rows n bo arr tx log buf address msg fence first lo after ev rec kb.
Proof.
intros D start Site Via SK Before After HighGap M Loss.
destruct(Ygu8 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb h t second r D Site Via SK Before After HighGap Loss)as(a&stop&o&ev&rec&ca&sender&Return&Path&Run&Flow&Fr&Gap&Stack&Tables&Sender&Key&Ca&New&Family).
pose proof(path_mapped _ _ _ _ M Path)as Ma.
pose proof Stack as((Ev&_&_&base&ht&cap&fp&sp&_&_&_&_&_&_&_&Sp&Fp&Low&Ord&Parent) &_).
destruct(Ygfj a stop sp fp ca sender o Ma Sp Fp Ca Sender Flow Run)as(x&z&At&Eq&Cx&Sx&Mark&Mem&Body&End).
pose proof(path_mapped _ _ _ _ Ma At)as Mx.
pose proof(f_equal globals Eq:globals x=globals a)as G.
pose proof(f_equal memory Eq:memory x=memory a)as W.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(Ygg9 x z ev sp fp ca sender o Mx ltac:(rewrite G;exact Ev)ltac:(rewrite G;exact Sp)ltac:(rewrite G;exact Fp)Ord Parent ltac:(change(dimword 64)with 18446744073709551616;lia)Cx Sx Mark Mem Flow Body)as(m&site&last&Visit&Cm&Cs&Ms&Fs&_&Bound&Room&Gl&From&To&A&B&Outside&Tail&Exit).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Next.
rewrite G in Gl;unfold Yj in A,B;rewrite W in A,B,Outside.
exists a,ev,rec,ca,sender,sp,fp,m,site,last,o.
split;[intros f child Link;exact(Return f child(eq_trans End(eq_trans Exit Link)))|].
refine(conj Path(conj Next(conj Flow(conj Tail(conj Cm(conj Cs(conj Ms(conj Fs _)))))))).
refine(conj Low(conj Bound(conj Room(conj Parent(conj Gl(conj From(conj To(conj A(conj B _))))))))).
refine(conj Outside(conj Fr(conj Gap(conj Stack(conj Tables(conj Key(conj _(conj Sp(conj Fp Family))))))))).
refine(Ycf a site bs tx msg fence first ca _ New).
intros owns R.
refine(Yjg a site bs tx msg fence first owns R(YbJ _ _ _ _ Next) (reached_byte_order _ _ _ _ Next)_ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia.
Qed.
Theorem YguA input ctxt s0 k d kb h t second r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d(creation_body second)h ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YD bs)+64<=w2n log ->mapped h ->Ygu3 s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->exists after ev rec ca sender sp fp m en fin o,Yl t=Yl fin/\ ((exists v w,o=Some(panSem.Return v) /\r=Some(panSem.Return w)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex) /\r=o) /\ reached(creation_body second)h(nonce_tail false)after/\ reached(nonce_tail false)after(Yh guestFn_start_child)en/\ Yq1 o/\evaluate(Yh guestFn_start_child,en)=(o,fin) /\ Ya en(strlit "cm")m/\Ya en(strlit "kind")(n2w 2) /\ Ya en(strlit "contract_address")ca/\Ya en(strlit "child_mark")sp/\ Ya en(strlit "child_mem_mark")fp/\Ya en(strlit "out_start")(n2w 0) /\ Ya en(strlit "out_size")(n2w 0) /\YiX en YfT/\ scratchStart<=w2n fp/\w2n fp<=w2n m/\w2n m+176<=w2n sp/\w2n sp<=w2n ev/\ globals en=globals after|+ (strlit "scratch_ptr",ValWord m) /\ Yj en m 16=panSem.Word sender/\Yj en m 32=panSem.Word ca/\ Yj en m 152=Yj after ev 168/\Yj en m 160=Yj after ev 176/\ (forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory en a=memory after a) /\ YH ev/\w2n rec+104<=w2n ev/\YaB after ev rec/\ Ybw after bs pl rows n bo arr tx log builder msg fence first/\ Ycv bs tx msg fence first after sender/\Yci en bs tx msg fence first ca/\ FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp) /\ FLOOKUP(globals after)(strlit "frame_mem_ptr")=Some(ValWord fp) /\ YaB s ev rec/\ ((forall pre,evaluate(creation_prefix second,h)=(None,pre) ->YiV pre ev) ->YiV after ev) /\ record_words s after rec/\YpO s after ev/\ Ygu1 s bs pl rows n bo arr tx log buf address msg fence first lo after ev rec kb.
Proof.
intros D start Site Via SK Before After HighGap M Loss.
destruct(Ygu9 input ctxt s0 k d kb h t second r D Site Via SK Before After HighGap M Loss)as(a&ev&rec&ca&sender&sp&fp&m&site&last&v&Return&Path&Next&Flow&Tail&Cm&Ca&Ms&Fs&Low&Bound&Room&Parent&G&From&To&A&B&Outside&Fr&Gap&Stack&Tables&Key&New&Ptr).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Path)Next)as Msite.
destruct(YggB site last m sp fp ca v(proj1 Msite)Cm Ms Fs Ca Flow Tail)as(en&fin&o&At&Eq&Msg&Kind&Mark&Mem&Start&Size&Contract&Scalar&Run&End&Result).
exists a,ev,rec,ca,sender,sp,fp,m,en,fin,o.
destruct(Return fin o End Result)as(Back&Exit).
split;[exact Back|split;[exact Exit|]].
split;[exact Path|split;[exact(reached_trans _ _ _ _ _ _ Next At)|]].
split;[destruct Result as[(_&V)|(ex& -> & ->)];[now left|right;now exists ex]|].
refine(conj Run(conj Msg(conj Kind(conj Contract(conj Mark(conj Mem(conj Start(conj Size(conj Scalar _))))))))).
refine(conj Low(conj Bound(conj Room(conj Parent _)))).
pose proof(f_equal(@memory 64 _)Eq:memory en=memory site)as W.
unfold Yj;rewrite W,(f_equal globals Eq:globals en=globals site).
refine(conj G(conj From(conj To(conj A(conj B(conj Outside _)))))).
refine(conj Fr(conj Gap(conj Stack(conj Tables(conj Key(conj _ Ptr)))))).
exact(Ycf site en bs tx msg fence first ca(Ya3 site en _ _ _ _ _ Eq)New).
Qed.
End Loss.
End Qblx.
Module Qbly.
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
Import QFe QgW Qbl1 Qbls QbfY QbgR QFt QC8 Qat QT Qan QaF QaE Qa9 Qai QJ Qab QN Qdm QG Qay Qblt Qbkk QZY Qfk QFh QbWV Qae Qbs Qba Qbj.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YguB input ctxt initial k sys d(s a en z t:S)ca lower kb m(fp:word 64)root site bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let Step:=fun x:S=>Ygrq s x bs pl rows n bo arr tx log buf address msg fence first lo kb in reached QG.entry_call boot main sys ->reached main sys Yz d ->reached Yz d(Yh guestFn_start_child)en ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->lower<=clock(snd(evaluate(main,sys))) ->storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yl d=Yl s ->Ybw en bs pl rows n bo arr tx log builder msg fence first ->Yci en bs tx msg fence first ca ->w2n YG<=w2n bs ->Yal bs tx ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->reached root a site en ->globals en=globals a|+ (strlit "scratch_ptr",ValWord m) ->scratchStart<=w2n fp ->(forall q,w2n q<w2n fp ->memory en q=memory a q) ->creation_trace en ca z ->Yl t=Yl z ->Step a ->Step t.
Proof.
intros D boot main builder Step Sys Dispatch Path U P Clock Layout Frame Tables K Floor Order High After Reach Gl Low Outside Trace End Old ws item L Placed Gap Seed Prefix.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
destruct(Old ws item L Placed Gap Seed Prefix)as(Ra&Ca).
pose proof Layout as(w&q&_&Work&_&_&_&C&_).
destruct(live_cache_unique s ws item w q(proj1 Prefix)(proj1 C))as(-> & ->).
destruct(Ylq s ws bs item(proj1 Prefix)Placed)as(Base&Span).
pose proof(YbJ _ _ _ _ Reach)as Dom.
pose proof(reached_byte_order _ _ _ _ Reach)as Byte.
unshelve epose proof(Ygu0 input ctxt initial k sys d en z ca lower ws item kb L bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Path U P Clock(YjF boot s d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Layout)Tables K Floor Order High After Work Base Span Gap _ _ Trace)as Result.
- pose proof Ra as(prior& (rn&_&_&_&_& (hp&old&fresh&warm&H&A&Max&_) &_) &_).
refine(Yxr a en hp hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra _ _ Before After).
+constructor;[exact H|unfold Yn;rewrite Gl,FLOOKUP_UPDATE;exact H|exact A|exact(conj(N.le_refl _)Max)|rewrite Gl,FLOOKUP_UPDATE;reflexivity|rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact Dom|exact Byte|].
change(w2n hp<=scratchStart)in Max;intros;apply Outside;lia.
+intros key[<-|[<-|[<-|[]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- refine(YyK ws item kb bs pl rows n bo arr tx log builder msg fence first a en _ _ Dom Byte _ Ca).
+intros key[<-|[<-|[<-|[]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+intros;apply Outside;lia.
- exact(conj(YcW z t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After End(proj1 Result)) (YcT z t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End(proj2 Result))).
Qed.
End Qbly.
Module Qblz.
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
Import QgW QbfI QbfM QxL QMg QbfY QbgR Qb3 Qbfa QC8 QeB Qat QT Qan QaF QFv QyM QaE QQ Qa9 Qac Qai QJ QaW QY QN Qdm QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YguC input ctxt s0 k d kb(entry z:S)ca lower m bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start Yz d ->reached Yz d(Yh guestFn_start_child)entry ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yz,d))) ->w2n YG<=w2n bs ->storage_layout start d bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped entry ->Ybw entry bs pl rows n bo arr tx log builder msg fence first ->Yci entry bs tx msg fence first ca ->FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord m) ->creation_trace entry ca z ->Ybw z bs pl rows n bo arr tx log builder msg fence first/\ Yci z bs tx msg fence first ca/\ Y0X entry z/\Ycc entry z bs tx msg fence first/\ (forall q,scratchStart<=w2n q ->w2n m<=w2n q ->memory z q=memory entry q).
Proof.
intros D start builder Site Dispatch U P Time Floor Layout SK Before After M T K0 Sp(a&b&c&v0&e&f&A& (Del&_&rv&Done) &B& (Mark&Addr0&val&Mk) &E& (Visit0&Arg&ret&Run) &F).
destruct(YNE bs pl rows n bo arr tx log buf msg fence first entry a ca A T K0)as(Ta&Ka).
destruct(Ygg1 input ctxt s0 k d d a b bs pl rows n bo arr tx log buf address msg fence first lo kb ca rv D Site(reached_trans _ _ _ _ _ _ Dispatch Del)eq_refl Layout(path_mapped _ _ _ _ M Del)Ta Ka SK Before After Done)as(Tb&Kb&Step&High&Msg).
destruct(YNE bs pl rows n bo arr tx log buf msg fence first b c ca B Tb Kb)as(Tc&Kmark).
pose proof(path_mapped _ _ _ _ M Mark)as Mc.
destruct(YUr c v0 bs pl rows n bo arr tx log builder msg fence first ca val Mc Tc Addr0 Kmark Mk)as(Tv&Pass0&Hi0&_).
destruct(YNE bs pl rows n bo arr tx log buf msg fence first v0 e ca E Tv(Ycf c v0 _ _ _ _ _ _ Pass0 Kmark))as(Te&Ke).
assert(Keys:Y0X entry e).
{ intros key H;rewrite(f_equal globals E:globals e=globals v0), (Ygfp c v0 guestFn_mark_account_created val(proj1 Mc) (or_intror(or_introl eq_refl))Mk key H), (f_equal globals B:globals c=globals b),(Ygfp a b guestFn_destroy_storage rv(proj1(path_mapped _ _ _ _ M Del)) (or_introl eq_refl)Done key H).
now rewrite(f_equal globals A:globals a=globals entry). }
pose proof(reached_trans _ _ _ _ _ _ Dispatch Visit0)as At.
pose proof(path_mapped _ _ _ _ M Visit0)as Me.
pose proof(YaP _ _ _ _ At)as Bound;rewrite Run in Bound;cbn[snd]in Bound.
destruct(Ygg0 input ctxt s0 k e f ca lower bs pl rows n bo arr tx log builder msg fence first ret D(reached_trans _ _ _ _ _ _ Site At)U P Me Te Arg Ke Floor Run(N.le_trans _ _ _ Time Bound))as(en&fin&v&Visit&Addr& (R&Ix&Order&Links) &Kc&Own&Message&Scratch&Body&End).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Path.
destruct Layout as(ws&item&L&_&_&_&_&_&_&Seed).
destruct Seed as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
destruct Dir as(_&_&_&_&_&_&J&Cap&_).
pose proof R as(heap&old&fresh&warm&_&_&_&_&_&_&_&_&Block&_).
destruct(YkZ input ctxt s0 k d _ en D Site Path)as(base&BG&K).
rewrite Block in BG;injection BG as<-.
rewrite<-(dispatch_journal input ctxt s0 k d _ en _ D Site Path(proj1 journal_globals_fixed))in J.
rewrite<-(dispatch_journal input ctxt s0 k d _ en _ D Site Path(proj2 journal_globals_fixed))in Cap.
destruct(Ygfu en fin bs pl rows n bo arr tx log builder msg fence first v ca(path_mapped _ _ _ _ Me Visit)R Ix Order Links SK K Before After J Cap Addr Kc Body)as(New&Idx&Fields&All&Keep&Hi&Words).
pose proof(eq_trans F End)as Final.
assert(Gm:FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Keys;[exact Sp|cbn[frame_keys List.map List.In];auto 8]).
destruct(YNE bs pl rows n bo arr tx log buf msg fence first fin z ca Final(conj New(conj Idx(conj Fields All))) (Ycf en fin _ _ _ _ _ _ Keep Kc))as(Tz&Kz).
split;[exact Tz|split;[exact Kz|]].
split.
{ intros k0 I;rewrite(f_equal globals Final:globals z=globals fin).
rewrite(Ygfp en fin guestFn_modify_state_commit v(proj1(path_mapped _ _ _ _ Me Visit)) (or_intror(or_intror eq_refl))Body k0 I),(proj1(Scratch m Gm)k0 I);exact(Keys k0 I). }
split.
- intros X H;apply(Ya3 fin z _ _ _ _ _ Final X),Keep,Own.
apply(Ya3 v0 e _ _ _ _ _ E X),Pass0.
apply(Ya3 b c _ _ _ _ _ B X).
exact(proj1(proj2 Step X(Ya3 entry a _ _ _ _ _ A X H))).
- intros q Low Above;rewrite(f_equal memory Final:memory z=memory fin),Hi by exact Low.
rewrite(proj2(Scratch m Gm)q Low Above),(f_equal memory E:memory e=memory v0),Hi0 by exact Low.
rewrite(f_equal memory B:memory c=memory b),High by exact Low.
now rewrite(f_equal memory A:memory a=memory entry).
Qed.
End Qblz.
Module Qbm0.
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
Import Qbl1 Qbls QbfY QbgR QC8 Qat QT Qan QaF QaE QQ Qa9 Qac Qai QJ Qab QY QN QG Qay Qblt Qbkk QbWV Qbs Qba Qbj Qblx Qbly Qblz Qblv Qblu QbfF QKf Qbfr QC9 QbZ QkG Qaa QZ QnA QZZ QnD QGb Qaj.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YguD input ctxt initial k sys d(s h t:S)second r lower kb bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in reached QG.entry_call boot main sys ->reached main sys Yz d ->reached Yz d(creation_body second)h ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->lower<=clock(snd(evaluate(main,sys))) ->lower<=clock(snd(evaluate(Yz,d))) ->storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yl d=Yl s ->mapped h ->w2n YG<=w2n bs ->Yal bs tx ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Ygu3 s bs pl rows n bo arr tx log buf address msg fence first lo h t second r -> (exists x,r=Some(Exception(strlit "EvmErr")x)) ->exists ev rec,YaB s ev rec/\ YaB t ev rec/\record_words s t rec/\YpO s t ev/\ Ygu1 s bs pl rows n bo arr tx log buf address msg fence first lo t ev rec kb.
Proof.
intros D boot main builder Sys Dispatch Via U P Clock Time Layout Frame M Floor Order High After Loss(x&Bad).
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
destruct(YguA s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt initial k d kb h t second r D Site Via Order Before After High M Loss)as(a&ev&rec&ca&sender&sp&fp&m&en&fin&o&Back&Result&At&Next&Flow&Run&Cm&Kind&_&_&_&_&_&_&Low&Bound&Room&_&Gl&_&Cell&_&_&Outside&Fr&Gap&Stack&T&_&K&Sp&Fp&Orig&_&Saved&Above&Watch&Step).
destruct Result as[(v&w&_&Ret)|(ex&Err&_)];[congruence|].
pose proof(YggD a en _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp Next T Gl Low Outside)as Te.
pose proof(reached_trans _ _ _ _ _ _ At Next)as Reach.
pose proof(reached_trans _ _ _ _ _ _ Via Reach)as Path.
pose proof(path_mapped _ _ _ _ M Reach)as Me.
destruct(YggX en fin m ca o(proj1 Me)Cm Kind Cell Flow Run)as(z&last&Loc&Trace&Guard&Rest&Exit).
destruct(Ygfo en z last m o(proj1(path_mapped _ _ _ _ Me Guard))Loc Cm Flow Rest)as[(_&_&Finish)|(v&depth&Ret&_)];[|congruence].
pose proof(eq_trans Back(eq_trans Exit Finish))as End.
assert(Gm:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(YguC input ctxt initial k d kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo D Site Path U P Time Floor(YjF boot s d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Layout)Order Before After Me Te K Gm Trace)as(_&_&Keys&Pass&Keep).
destruct(Yfo a ev rec Stack)as(ptr&Ptr&_&Top).
rewrite Sp in Ptr;injection Ptr as<-.
assert(Hi:forall q,w2n rec<=w2n q ->memory z q=memory a q).
{ intros q H;rewrite Keep by lia;apply Outside;right;lia. }
pose proof(Yggq a en z ev rec m fp Fr Gap Gl Keys Fp Bound ltac:(lia)Hi Stack)as Ready.
exists ev,rec;split;[exact Orig|].
split;[exact(Yey z t ev rec(f_equal(@Yx _)End)Ready)|].
assert(Upper:forall q,w2n rec<=w2n q ->memory t q=memory a q).
{ intros q I;rewrite(f_equal(@memory 64 _)End:memory t=memory z);exact(Hi q I). }
split.
{ intros i I;unfold Yj;rewrite Upper by(rewrite Yo by(pose proof(w2n_lt ev);lia);lia).
exact(Saved i I). }
split;[intros q I;rewrite Upper by lia;exact(Above q I)|].
split.
2:exact(YguB input ctxt initial k sys d s a en z t ca lower kb m fp _ _ bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Path U P Clock Layout Frame Te K Floor Order High After Next Gl Low(fun q H=>Outside q(or_introl H))Trace End Step).
intros q Clear Away Hand Cell0.
refine(watch_frame s z t _ _ _ _ _ _ _ _ End _).
destruct(Watch q Clear Away Hand Cell0)as(Reg&_&Apart&Eq).
refine(conj _(conj Ready(conj _ _))).
- intros owns R;destruct(Reg owns R)as(more&Tm&Add).
exists more;split;[apply Pass|exact Add].
refine(Yjg a en bs tx msg fence first more Tm(YbJ _ _ _ _ Next) (reached_byte_order _ _ _ _ Next)_ _).
+intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
+intros b Small;apply Outside;left;lia.
- pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
intros b c L8 L232;apply(Apart b c);unfold Yj in*.
+rewrite<-Hi;[exact L8|rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia].
+rewrite<-Hi;[exact L232|rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia].
- rewrite Hi;[exact Eq|exact(proj1(proj2(proj2 Clear)))].
Qed.
End Qbm0.
Module Qbm1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZZ QgW Qblj Qblk Qblc QbfD QbWZ QbgQ QbgH QbgR Qbfw QC8 Qat Qd5 QaF QaE QQ QbF Qac QJ Qab QeK QN Qblm QY8 Qa9 QG QaG QY Qblp Qay Qah QT Qbm0 Qbkk Qbjy Qblv Qai Qan.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Loss.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Theorem YguE(s d y:S)op input ctxt s0 k kb root stack parent cont tail l sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Yz d ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->lower<=clock(snd(evaluate(Yz,d))) ->Yl d=Yl s ->w2n YG<=w2n bs ->Yal bs tx ->w2n(YD bs)+64<=w2n log ->mapped d ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->nested_frames root stack((parent,cont)::tail) ->xinv parent cont tail l s ->Ycx s bs tx msg fence first((parent,cont)::tail) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfW s bs pl rows n bo arr tx log buf address msg fence first lo -> ~YfW y bs pl rows n bo arr tx log buf address msg fence first lo ->Ygtl bs pl rows n bo arr tx log buf address msg fence first lo s d y op ->False.
Proof.
intros D start main Sys Dispatch U P Clock Time Frame Floor Order KeyGap M Before After Nest X Chain Layout Old Lost(second&h&t&r&Num&Via&Eq&Run&Out&Sender&Cases&Guard).
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
pose proof(YgtO s bs pl rows n bo arr tx log buf address msg fence first lo start kb root stack parent cont tail l t y r Before After Nest X Chain Layout Old Lost(YI _ _ _ _ Run(path_mapped _ _ _ _ M Via))Out)as Safe.
destruct(Ygu4 s bs pl rows n bo arr tx log buf address msg fence first lo h t second r Safe Cases)as[Hit|(Miss&Witness)].
- exfalso.
destruct Hit as(pre&u&ls&rt&mid&o&ev&rec&x&ls' &z&val&last&Exec&EqPre&Origin&Entry&At&Outcome&Setup&Body&Flow&Act&Fr&Gap&St&Caller&Visit&Read&Post&Tail&Exit&OldWatch&Warm&prior&ca&Cut&PriorLive&Hp&Align&Room&Limit&LocalKey&Clear&Alloc&Key&Alive&Nonce&Reject).
destruct Setup as(e&c&_&_&Stack&Live0&_).
pose proof(proj1 St)as(E&R&_);pose proof(proj1 Live0)as(E0&R0&_).
unfold YE in E,E0;rewrite E in E0;injection E0 as<-.
rewrite R in R0;injection R0 as<-.
pose proof(proj1 Stack)as(A&B&_);pose proof(proj1(proj1 X))as(A0&B0&_).
unfold YE in A,A0;rewrite A in A0;injection A0 as<-.
rewrite B in B0;injection B0 as<-.
pose proof(reached_trans _ _ _ _ _ _ Via(reached_trans _ _ _ _ _ _ At Post))as Path.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
refine(Ygtu bs pl rows n bo arr tx log buf address msg fence first lo s start d _ ev rec kb M0 Site Path Order KeyGap After _).
exact(Ygtr s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb root stack ev rec tail l _ last t y ca o r D Site Path Order Before After Nest X Chain Layout Old Nonce Reject(YI _ _ _ _ Run(path_mapped _ _ _ _ M Via))Out Lost).
- pose proof(Guard Miss)as G.
destruct G as(en&ca&z&last&o&m&G).
repeat match type of G with _/\ _=>destruct G as(_&G)end.
destruct G as(ex&Err&_).
pose proof(path_mapped _ _ _ _ M Via)as Mh.
destruct(YguD input ctxt s0 k sys d s h t second r lower kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Via U P Clock Time Layout Frame Mh Floor Order KeyGap After Witness(ex_intro _ ex Err))as(ev&rec&Stack&_&_&_&Watch&Step).
pose proof(proj1 Stack)as(A&B&_);pose proof(proj1(proj1 X))as(A0&B0&_).
unfold YE in A,A0;rewrite A in A0;injection A0 as<-.
rewrite B in B0;injection B0 as<-.
destruct Out as[(v&Ret&_)|(exn&a&u&_&Z&LocalErr&Catch&Y)];[congruence|].
apply Lost.
exact(Ygrr s t ev bs pl rows n bo arr tx log buf address msg fence first lo start y root stack rec tail l kb Before After Nest X Chain Layout Old(YgqT s t y a u ev bs pl rows n bo arr tx log buf address msg fence first lo exn Before After(YI _ _ _ _ Run Mh)Z LocalErr Catch Y)Watch Step).
Qed.
End Loss.
End Qbm1.
Module Qbm2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qbat Qbax Qbay Qlk QJ QG Qcn Qnf Qbav Qbaw QbY5 QZ Qfb Qaa FrameIterationWork QbU QaG QQ QbF Qbd QaA Qb9 Qab QaL QN Qap.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YguF input ctxt s0 k(s t:S)bs pl rows n bo arr tx log builder msg fence first buf address lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YR s ->mapped s ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->evaluate(YR,s)=(None,t) ->Ywl s msg bs ->~Ywl t msg bs ->YgUe s t.
Proof.
intros D start Site M((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &_) &_) (hp&_&_&_&H&_&Max&_&_&_&Msg&Bound&_)Run Located Bad.
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(YaD YF YR s)as(j&W).
exists j;split;[exact W|].
destruct(YlL s t j(proj1 M)Run W)as[Finish|(pc&u&op&cost&Pc&Fetch&Call&Grade&End&Cost)];[now left|].
set(en:=Ybg(YaX s)pc)in*.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(classic(YbE s t j))as[Cleanup|Non];[now left|right].
exists pc,op;refine(conj Pc(conj Fetch _));intro Price.
assert(Kept:YE u ev/\Yj u ev 112=Yj s ev 112/\ (forall a,w2n ev+280<=w2n a ->memory u a=memory s a)).
{ destruct Price as[Simple|Short].
2:{ exact(YgUg en u ev rec op Short Fetch M Fr Gap(proj1 Xs)Call). }
destruct(YgUY op Simple)as[Check|LoadCase].
- destruct(xinv_extended_bank_byteLog s en u root stack ev rec tail l hp(w2n op)Check Fetch M Nest H Max(conj Xs(logFields_refl s ev))Call)as(Y&Ptr&Upper&_).
exact(conj(proj1(proj1(proj1 Y)))(conj Ptr Upper)).
- exact(YgUZ input ctxt s0 k en u root stack ev rec tail l op D(Yka _ _ _ _ j pc(proj1 M)Site Run W Non Pc)LoadCase Fetch M Nest Xs Call). }
destruct Kept as(New&Ptr&Upper).
exfalso;apply Bad;intros child Act.
change(YE(Yl t)child)in Act;rewrite End in Act.
change(YE u child)in Act;unfold YE in Act,New;rewrite New in Act;injection Act as<-.
destruct(Located ev Ev)as(pm&addr&Slot&Field&Key&Place).
exists pm,addr;unfold Yj;rewrite(f_equal memory End:memory t=memory u).
refine(conj(eq_trans Ptr Slot)(conj _(conj Key Place))).
destruct Place as[->|High];[|rewrite Upper by exact High;exact Field].
pose proof(YcS s ev rec(proj1 Xs))as Low.
destruct(YGE en u ev rec hp op Price Fetch M Fr Low Gap(proj1(proj1 Xs))H Max Call)as(_&_&Keep).
rewrite Keep by(rewrite Yo by(pose proof(w2n_lt hp);lia);lia);exact Field.
Qed.
End Qbm2.
Module Qbm3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qbb8 Qbdd Q3h Qbaf QC9 Qbbr Qbbq Qbgx QbRx Qnf Qbh4 QbY5 QcM Qat QZ QT QlQ Qan QaF Qaa FrameIterationWork Qao QbU QaG QyX QaE Qn2 QfJ QsP Qbd Qai QJ Qab QY QN QG QkI Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Import Qbbt.
Theorem YguG input ctxt s0 k sys s t op lower bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in Yem s ->Ywl s msg bs ->((op=49 \/op=63 \/op=59) \/op=60 \/op=71) ->reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YD bs)+64<=w2n log ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->Yx8 s ->Yx8 t.
Proof.
intros D start main builder Copy Loc Kind Root Site U P Time Floor Before After KeyGap(((B&Xs) &Chain) &_) (Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf)Fetch Call Saved.
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
pose proof(proj1 Se)as Ee.
unfold YE in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfN input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
destruct(YkJ s ev rec 112 Fr Gap Live eq_refl)as(Cls&Hand&Unt&Rx&Cell).
assert(Clear:YeN ev rec(ev+n2w 112)%w).
{ refine(conj Cls(conj Unt(conj Rx _))).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
split;intro Q;apply(f_equal w2n)in Q;rewrite !Yo in Q by(change(dimword 64)with 18446744073709551616;lia);lia. }
enough(Pair:YdL s t ev rec/\ Yj t ev 112=Yj s ev 112).
{ destruct Pair as((((A&T&_) &_) &Obs) &Ptr).
exact(YgWa s t ev rec tail root stack Spill N A T Obs Ptr(Saved ev rec tail(conj Ev(conj Cur Spill)))). }
destruct Kind as[Acc|[->| ->]].
- split.
+destruct(Ygbe input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak D Acc Root Site U P Time Floor Order N Lo J Ix L Buf Fetch Call)as((((Xt&_) &_&Obs) &_) &_);exact(conj Xt Obs).
+exact(YgUx input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak _ D Acc Root Site U P Time Floor Order N Lo J Ix L Cls Hand Unt Rx Cell Fetch Call).
- split.
+destruct(YgDW input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak D Copy Buf Root Site U P Time Floor Order N Lo J Ix L Fetch Call)as((((Xt&_) &_&Obs) &_) &_);exact(conj Xt Obs).
+exact(proj2(YgUC input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak _ D Copy Buf Root Site U P Time Floor Order N Lo J Ix L Fetch Call Before KeyGap After Clear Hand Cell)).
- pose proof(Loc ev Ev)as PlaceEv.
destruct PlaceEv as(cm&target&Ptr&Tgt&TK&Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right].
change(w2n hp<=scratchStart)in Hi;lia. }
pose proof(Ygl3 input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak)as W.
destruct(W _ D Root Site U P Time Floor Order N Lim Ptr Tgt TK Lo J Ix L Fetch Call(or_intror Clear)Hand Cell)as(Bank&_&Keep).
exact(conj Bank Keep).
Qed.
Theorem YguH input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo(R:S->word 8->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in(forall en:S,Yl en=Yl s ->Yem en) ->Ywl s msg bs ->reached QG.entry_call start main sys ->reached main sys YR s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YD bs)+64<=w2n log ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo s ->YbX start s ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->Yx8 s ->~Yx8(dec_clock t) ->Ygkq s t R ->Ygkq s t(fun en op=>R en op/\~((w2n op=49 \/w2n op=63 \/w2n op=59) \/w2n op=60 \/w2n op=71)).
Proof.
intros D start main builder Copy Loc Root At U P Time Floor Before After KeyGap Sep Bank Live Old Bad(pc&op&u&Pc&Fetch&Site&Call&End&Long&Other).
set(en:=Ybg(YaX s)pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Long(conj Other _))))))).
intro Hit;apply Bad;apply(creation_frame u(dec_clock t)End).
exact(YguG input ctxt s0 k sys en u(w2n op)lower bs pl rows n bo arr tx log buf address msg fence first lo D(Copy en eq_refl)Loc Hit Root(reached_trans _ _ _ _ _ _ At Site)U P Time Floor Before After KeyGap(YAR start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(YtZ start s en eq_refl(N.le_refl _)Bank)Sep) (YpD bs pl rows n bo arr tx log builder msg fence first s en eq_refl Live)Fetch Call(creation_frame s en eq_refl Old)).
Qed.
End Qbm3.
Module Qbm4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qbbr Qbbq Qbgx QbSq QbSt Qrp Qp7 QbRx Qnf QcM Qet Qcq FrameIterationWork QbU QaG QbI QQ QbF Qbd Qac QAk QJ Qab QY QN QG Qas.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem YguI(start s t:S)bs pl rows n bo arr tx log buf address msg fence first lo(R:S->word 8->Prop):mapped start ->reached QG.entry_call start YR s ->Y7 s ->log_ready s bs tx msg fence first ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo s ->YbX start s -> (forall en:S,Yl en=Yl s ->Yem en) ->Yx8 s ->~Yx8(dec_clock t) ->Ygkq s t R ->Ygkq s t(fun en op=>R en op/\~160<=w2n op<=164).
Proof.
intros M At Arena Res Sep Bank Copy Saved Bad(pc&op&u&Pc&Fetch&Site&Call&End&Long&Other).
set(en:=Ybg(YaX s)pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Long(conj Other _))))))).
intro Hit;apply Bad;apply(creation_frame u(dec_clock t)End).
pose proof(reached_trans _ _ _ _ _ _ At Site)as Reach.
pose proof(path_mapped _ _ _ _ M Reach)as Men.
pose proof(YtZ start s en eq_refl(N.le_refl _)Bank)as Bn.
destruct(YAR start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl Bn Sep)as(((B&Xs) &_) & (P&Rt&_) &_).
destruct B as(ev&rec&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
assert(Buf:Yad en ev).
{ destruct Bn as(e&r&tl&rt&st&L' &_&_&_&_&Buf&_).
pose proof(proj1(proj1 L'))as E;unfold YE in E,Ev.
rewrite Ev in E;injection E as<-;exact Buf. }
destruct(Yvr en ev Buf Arena(Copy en eq_refl ev Ev))as(H32&H64&Gas&Align&_).
pose proof(Ybs en ev 16)as H16.
pose proof(ex_intro _ _(conj H32 Align):YdH en ev)as Al.
destruct(YgCM start en u root stack ev rec tail l(w2n op)_ _ M Reach Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as((((A&C&_) &_) &Obs) &_).
refine(YgWa en u ev rec tail root stack Spill N A C Obs _(creation_frame s en eq_refl Saved ev rec tail(conj Ev(conj Cur Spill)))).
assert(Pen:YuS en ev rec[])by(split;[exact(proj1(proj1(proj2 X)))|split;[intros p r[]|intros tab stride _ _ _ p r b len[]]]).
assert(Tail:YVp en ev[])by(intros l' d c _ _ _ _ _ p r b len[]).
pose proof(Ys3 s en bs tx msg fence first ev eq_refl(Res ev Ev))as ResE.
pose proof Rt as(hp&_&_&_&Ptr&_&Hi&_).
pose proof(YgCd en ev rec[]l bs tx msg fence first hp P Pen(proj2(proj2(proj2 X)))ResE Tail Rt Ptr Hi)as Storage.
destruct(Y7R start en u root stack ev rec tail l(w2n op)_ _ hp _ Storage M Reach Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as(_&_&_&_&Slots&_).
exact(Slots 112(or_introl eq_refl)).
Qed.
End Qbm4.
Module Qbm5.
Import Qm0 Qzw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qlt Qbbr Qbbq Qbgx Qbbt QbZj Qb8T QbaP QbZn Qrp Qp7 QbXD Qy7 QbRx Qnf Qt4 QbgW Qbir Qbdi Qbbp Qbhw Qbh2 QbbN Qpu QbaT QbaU QC8 QbWV QbY5 Qr2 QbbM QcM Qat QZ QT Qaw QZy QlQ Qan Qcq QaF Qaa FrameIterationWork QbU QaG Qah QyX QaE Qn2 QsP QQ Qno Qbd Qac Qai QJ Qab QY QN QG Qay QdS Qd2.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem YguJ input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in Yem s ->reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock sys ->w2n log+YP<=w2n tx ->Yb6 s tx ->FLOOKUP(globals s)Yeo=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yfh bs pl rows n bo arr tx log builder msg fence first t ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->eval s Yar=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) ->Yx8 s ->Yx8 t.
Proof.
intros D start main builder Copy Root Site U P Cut After Fields Key Kpl PL Layout Post(((B&Xs) &Chain) &_) (Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf)Fetch Call Saved.
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
pose proof(proj1 Se)as Ee.
unfold YE in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Qaw.Yab guestAst _ s0 D)as Base.
assert(Align:Yh4 s ev rec).
{ split;[exact Live|].
specialize(Copy ev Ev);unfold Yzc in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybs s ev 32)A). }
assert(Watch:forall i,i=72 \/i=80 ->YdL s t ev rec/\Yfk s t bs tx msg fence first/\Yj t rec i=Yj s rec i).
{ intros i Choice;destruct(YA9 ev rec i Fr Gap Choice)as(Unt&Hand).
set(a:=(rec+n2w i)%w).
assert(OffR:w2n a=w2n rec+i)by(apply Yo;pose proof(w2n_lt ev);lia).
assert(Slot:saved_slot ev rec a)by(split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]).
assert(Clear:YUx ev rec a).
{ refine(conj Slot(conj Unt(conj(proj1 Slot)_))).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
split;intro Q;apply(f_equal w2n)in Q;rewrite Yo in Q by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(Ygl0 input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb a D M Base Root Site Cut U P After Fr Gap Lo Align Fields Key Kpl PL Layout Fetch Call Clear Hand(YK2 s ev rec a _ Slot(conj Live eq_refl))). }
destruct(Watch 72(or_introl eq_refl))as((Xt&Obs) &Reg&_).
destruct(proj1 Xt)as(A&Cnew&_).
refine(YgWa s t ev rec tail root stack Spill N A Cnew Obs _(Saved ev rec tail(conj Ev(conj Cur Spill)))).
destruct(YkJ s ev rec 112 Fr Gap Live eq_refl)as(Cls&Hand&Unt&Rx&Cell).
destruct Layout as(ws&item&items&_&_&_&_&_&_&Rows).
exact(proj2(proj2(YgVH input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items _ D M Base Root Site Cut U P After Fr Gap Lo St Fields Rows Fetch Call(conj Cls Rx)Hand Cell))).
Qed.
Theorem YguK input ctxt s0 k sys lower(s t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb(R:S->word 8->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yb6 s tx ->FLOOKUP(globals s)Yeo=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yfh bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock t) ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo s ->YbX start s ->Yfh bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s -> (forall en:S,Yl en=Yl s ->Yem en) ->Yx8 s ->~Yx8(dec_clock t) ->Ygkq s t R ->Ygkq s t(fun en op=>R en op/\w2n op<>93).
Proof.
intros D start main Sys At U P Time Before After Fields Key Kpl PL Layout Post Sep Bank Live Copy Saved Bad(pc&op&u&Pc&Fetch&Site&Call&End&Long&Other).
set(en:=Ybg(YaX s)pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Long(conj Other _))))))).
intro Hit;apply Bad;apply(creation_frame u(dec_clock t)End).
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Cut:lower<=clock sys).
{ destruct(evaluate(main,sys))as[o fin]eqn:R0;cbn in Time;pose proof(evaluate_clock _ _ _ _ R0);lia. }
exact(YguJ input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D(Copy en eq_refl)Sys(reached_trans _ _ _ _ _ _ At Site)U P Cut After Fields Key Kpl PL(YjF start s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout) (YpD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock t)u(eq_sym End)Post) (YAR start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(YtZ start s en eq_refl(N.le_refl _)Bank)Sep) (YpD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en eq_refl Live)Fetch Call(creation_frame s en eq_refl Saved)).
Qed.
Theorem YguL input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in Yem s ->reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybc start pl ->w2n(YD bs)+64<=w2n log ->Ywl s msg bs ->Ygg s tx ->YbD s msg ->YgVJ s bs pl rows n bo arr tx log buf address msg fence first ->w2n log+YP<=w2n tx ->Yb6 s tx ->FLOOKUP(globals s)Yeo=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yfh bs pl rows n bo arr tx log builder msg fence first t ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->eval s Yar=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->Yx8 s ->Yx8 t.
Proof.
intros D start main builder Copy Root Site U P Time Sponge Nib KeyGap Loc Marks Warm(head&cell&dir&floor&packet&stop&G&O&BA&Low&_)After Fields Key Kpl PL Layout Post(((B&Xs) &Chain) &_) (Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf)Fetch Call Saved.
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
pose proof(proj1 Se)as Ee.
unfold YE in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Qaw.Yab guestAst _ s0 D)as Base.
assert(Align:Yh4 s ev rec).
{ split;[exact Live|].
specialize(Copy ev Ev);unfold Yzc in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybs s ev 32)A). }
pose proof(layout_head_cache start s bs pl rows n bo arr tx log buf address msg fence first lo kb Key Layout)as Head.
destruct(YgDj input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first aa ak lower D M Base Root Site Fr Gap Align L Time U P Head Fetch Call)as((Xt&Obs) &_).
destruct(proj1 Xt)as(A&Cnew&_).
refine(YgWa s t ev rec tail root stack Spill N A Cnew Obs _(Saved ev rec tail(conj Ev(conj Cur Spill)))).
destruct(YkJ s ev rec 112 Fr Gap Live eq_refl)as(Cls&Hand&Unt&Rx&Cell).
exact(YgTw input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first aa ak lower _ D M Base Root Site Fr Gap Align L Time U P Head Fetch Call Cls Rx Hand Cell).
Qed.
Theorem YguM input ctxt s0 k sys lower(s t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb(R:S->word 8->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybc start pl ->w2n(YD bs)+64<=w2n log ->Ywl s msg bs ->Ygg s tx ->YbD s msg ->YgVJ s bs pl rows n bo arr tx log buf address msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yb6 s tx ->FLOOKUP(globals s)Yeo=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yfh bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock t) ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo s ->YbX start s ->Yfh bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s -> (forall en:S,Yl en=Yl s ->Yem en) ->Yx8 s ->~Yx8(dec_clock t) ->Ygkq s t R ->Ygkq s t(fun en op=>R en op/\w2n op<>84).
Proof.
intros D start main Sys At U P Time Sponge Nib KeyGap Loc Marks Warm G Before After Fields Key Kpl PL Layout Post Sep Bank Live Copy Saved Bad(pc&op&u&Pc&Fetch&Site&Call&End&Long&Other).
set(en:=Ybg(YaX s)pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Long(conj Other _))))))).
intro Hit;apply Bad;apply(creation_frame u(dec_clock t)End).
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Ge:YgVJ en bs pl rows n bo arr tx log buf address msg fence first).
{ destruct G as(head&cell&dir&floor&packet&stop&State&Bounds).
exists head,cell,dir,floor,packet,stop;exact(conj(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en eq_refl State)Bounds). }
exact(YguL input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D(Copy en eq_refl)Sys(reached_trans _ _ _ _ _ _ At Site)U P Time Sponge Nib KeyGap Loc(Y7T s en tx eq_refl eq_refl eq_refl Marks)Warm Ge After Fields Key Kpl PL(YjF start s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout) (YpD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock t)u(eq_sym End)Post) (YAR start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(YtZ start s en eq_refl(N.le_refl _)Bank)Sep) (YpD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en eq_refl Live)Fetch Call(creation_frame s en eq_refl Saved)).
Qed.
Theorem YguN input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in Yem s ->reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybc start pl ->w2n(YD bs)+64<=w2n log ->Ywl s msg bs ->Ygg s tx ->YgVJ s bs pl rows n bo arr tx log buf address msg fence first ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)Yeo=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yfh bs pl rows n bo arr tx log builder msg fence first t ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->Yx8 s ->Yx8 t.
Proof.
intros D start main builder Copy Root Site U P Time Sponge Nib KeyGap Loc Marks(head&cell&dir&floor&packet&stop&G&O&BA&Low&Older)After Key Kpl PL Layout Post(((B&Xs) &Chain) &_) (Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf)Fetch Call Saved.
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
pose proof(proj1 Se)as Ee.
unfold YE in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Qaw.Yab guestAst _ s0 D)as Base.
assert(Align:Yh4 s ev rec).
{ split;[exact Live|].
specialize(Copy ev Ev);unfold Yzc in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybs s ev 32)A). }
pose proof(Yj3 input ctxt s0 k sys _ s D Root Site)as HandlerOrigin.
assert(LocalG:Yby s bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s).
{ exact(conj(proj1 G)(conj(proj1(proj2 G))(fun _ _=>eq_refl))). }
destruct(Ygn2 input ctxt s0 k lower sys s s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec aa ak kb D M Base Root Site Time U P Sponge Nib HandlerOrigin Kpl PL Fr Gap Align L(proj1 Ix) (Loc ev Ev)LocalG KeyGap After O BA Low Older Marks Key Layout Fetch Call)as(Pres&Et&Ct).
destruct Layout as(ws&cache&items&Work&PW&Placed&Location&Prefix&Sep&Rows).
destruct(YgSz s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (Loc ev Ev))as(cm&target&Ptr&Cell&Slot&Lookup).
destruct(Loc ev Ev)as(pm&addr&Ep&Ec&Position&_).
rewrite Ptr in Ep;injection Ep as<-;rewrite Cell in Ec;injection Ec as<-.
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Keep:forall a,w2n rec<=w2n a ->a<>(rec+n2w 32)%w -> (forall i,i<=192 ->i<>112 ->i<>176 ->a<>(ev+n2w i)%w) ->memory t a=memory s a).
{ intros a H Diff Ne.
refine(proj2(YgTs input ctxt s0 k lower sys s s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec aa ak kb cm target items ws cache a D M Base Root Site Time U P Sponge Nib HandlerOrigin Kpl PL KeyGap After O BA Low Marks(proj2(proj2(proj1 Ix)))Fr Gap Align L Key Slot Ptr Cell Position Work PW Placed Location Prefix Sep Rows LocalG Fetch Call _ ltac:(lia)H(conj _ Diff)));intros i I;apply Ne;cbn in I;lia. }
refine(YgWa s t ev rec tail root stack Spill N Et Ct _ _(Saved ev rec tail(conj Ev(conj Cur Spill)))).
- intros a(Obs&Diff).
assert(Bound:w2n rec<=w2n a/\(w2n a<w2n ev \/w2n ev+280<=w2n a)).
{ destruct Obs as[(i&I& ->)|Hi];[rewrite Yo by(pose proof(w2n_lt ev);lia)|];lia. }
apply Keep;[lia|exact Diff|].
intros i I _ _ Q;apply(f_equal w2n)in Q;rewrite Off in Q by lia;lia.
- unfold Yj;apply Keep.
+rewrite Off by lia;lia.
+intro Q;apply(f_equal w2n)in Q;rewrite Off in Q by lia;rewrite Yo in Q by(pose proof(w2n_lt ev);lia);lia.
+intros m Im A Bm Q;apply(f_equal w2n)in Q;rewrite !Off in Q by lia;lia.
Qed.
Theorem YguO input ctxt s0 k sys lower(s t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb(R:S->word 8->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybc start pl ->w2n(YD bs)+64<=w2n log ->Ywl s msg bs ->Ygg s tx ->YgVJ s bs pl rows n bo arr tx log buf address msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)Yeo=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yfh bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock t) ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo s ->YbX start s ->Yfh bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s -> (forall en:S,Yl en=Yl s ->Yem en) ->Yx8 s ->~Yx8(dec_clock t) ->Ygkq s t R ->Ygkq s t(fun en op=>R en op/\w2n op<>85).
Proof.
intros D start main Sys At U P Time Sponge Nib KeyGap Loc Marks G Before After Key Kpl PL Layout Post Sep Bank Live Copy Saved Bad(pc&op&u&Pc&Fetch&Site&Call&End&Long&Other).
set(en:=Ybg(YaX s)pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Long(conj Other _))))))).
intro Hit;apply Bad;apply(creation_frame u(dec_clock t)End).
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Ge:YgVJ en bs pl rows n bo arr tx log buf address msg fence first).
{ destruct G as(head&cell&dir&floor&packet&stop&State&Bounds).
exists head,cell,dir,floor,packet,stop;exact(conj(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en eq_refl State)Bounds). }
exact(YguN input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D(Copy en eq_refl)Sys(reached_trans _ _ _ _ _ _ At Site)U P Time Sponge Nib KeyGap Loc(Y7T s en tx eq_refl eq_refl eq_refl Marks)Ge After Key Kpl PL(YjF start s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout) (YpD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock t)u(eq_sym End)Post) (YAR start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(YtZ start s en eq_refl(N.le_refl _)Bank)Sep) (YpD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en eq_refl Live)Fetch Call(creation_frame s en eq_refl Saved)).
Qed.
Theorem YguP input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Ywl s msg bs ->Ygg s tx ->Yr6 msg tx s ->log_ready s bs tx msg fence first ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yfh bs pl rows n bo arr tx log builder msg fence first t ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->eval s Yar=Some(ValWord(n2w 255)) ->evaluate(Yz,s)=(None,t) ->Yx8 s ->Yx8 t.
Proof.
intros D start main builder Root Site U P Time Floor Loc Marks Orders Res Layout Post(((B&Xs) &Chain) &_) (Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf)Fetch Call Saved.
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
pose proof(proj1 Se)as Ee.
unfold YE in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfN input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(Ygop input ctxt s0 k main sys s t start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower D Root U P Ms Site Fetch(conj N(conj J(conj(conj St L)Ix))) (Loc ev Ev)Order Floor Time Layout Orders Marks(Res ev Ev)Call)as(Pres&Et&Ct&Keep).
destruct(YgSu input ctxt s0 k main sys s t start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower D Root U P Ms Site Fetch(conj N(conj J(conj(conj St L)Ix))) (Loc ev Ev)Order Floor Time Layout Orders Marks(Res ev Ev)Call)as(_&_&Ptr&High).
refine(YgWa s t ev rec tail root stack Spill N Et Ct _ Ptr(Saved ev rec tail(conj Ev(conj Cur Spill)))).
intros a([(i&I& ->)|HiA] &Diff);[|exact(High _ HiA)].
apply Keep;split;[left;exists i;split;[lia|reflexivity]|exact Diff].
Qed.
Theorem YguQ input ctxt s0 k sys lower(s t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb(R:S->word 8->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Ywl s msg bs ->Ygg s tx ->Yr6 msg tx s ->log_ready s bs tx msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yfh bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock t) ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo s ->YbX start s ->Yfh bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->Yx8 s ->~Yx8(dec_clock t) ->Ygkq s t R ->Ygkq s t(fun en op=>R en op/\w2n op<>255).
Proof.
intros D start main Sys At U P Time Floor Loc Marks Orders Res Before After Layout Post Sep Bank Live Saved Bad(pc&op&u&Pc&Fetch&Site&Call&End&Long&Other).
set(en:=Ybg(YaX s)pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Long(conj Other _))))))).
intro Hit;apply Bad;apply(creation_frame u(dec_clock t)End).
unfold w2w in Fetch;rewrite Hit in Fetch.
exact(YguP input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D Sys(reached_trans _ _ _ _ _ _ At Site)U P Time Floor Loc(Y7T s en tx eq_refl eq_refl eq_refl Marks) (Y8a msg tx s en eq_refl Orders) (fun e A=>Ys3 s en bs tx msg fence first e eq_refl(Res e A)) (YjF start s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout) (YpD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock t)u(eq_sym End)Post) (YAR start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(YtZ start s en eq_refl(N.le_refl _)Bank)Sep) (YpD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en eq_refl Live)Fetch Call(creation_frame s en eq_refl Saved)).
Qed.
End Qbm5.
Module Qbm6.
Import Qm0 QbgV QbgG Qbfx QbiN Qp7 QbRx Qbbp Qbid Qbie Qbig Qbii Qbik Qbim Qbio Qbip Qbis Qbit Q9c Qbjv Qbbk Qbbj Qzw Qb9 Qbjw QoD Ql3 QbbO Qno Qd2 QZy Qbjx QFt QbbN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QbdA Qan Qay QbYw Qat Qaw Qcj QcM QaG QTq Qbjy QbYn QbWV QaE QbYl QbO Qai Qnf QbF Qb8 Qah Qac QQ QG Qcs QaI Qlk QY QJ Qaj.
Import QbiT QbWc QbWZ QC8 QaF Qcn FrameIterationWork Qa5 QbU Qam Qbr QaR Qbd QaA QN Qap.
Import QbdC Qab QbYe QfE QbeU Qbjz Qzr Qbp Qbm Qbdu QbcD QbWm Q7r QbWk Qr2 Qbk1 Qbk0 QbWh Qbdv Qbdw Qbdx QbXC QbXD Qbax QbXB QZ Qbf2 QbeT Qbf3 Qbf4 QbfC Qbft Qbfu Qbk3 Qbfy QbgA QdU QC9 Qbbt Qa6 Qbga Qbfw Qbgy Qbk8 QbWa Qql QdN QpS Qd5 QdS QbkC Qt4 Qn2 Qbkg QblW Qjr Qblj Qbm1 QaW Qbg1.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Import Qrp QeD Qe4 QbY5 Qbm2 Qbb7 QbbA QbbB QLn QbI Qa9 Qbbq Qbbr Qbgx Qe5 Qbm3 Qbm4 Qbm5 Qbc2 Qbbs Qb9 QwR QEy Qbf1 Qbeq Qbem Qbel Qbek Qbef QQ7 Qld Qas QbO Qgq.
Section LogCases.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 HostMemory.HostMemory=>YfW x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Layout:=(fun start kb(x:S)=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Definition YguR(s d y:S)op:Prop:=let f:=Yax op in exists ev h t r,YE s ev/\reached Yz d(Yh f)h/\Yl h=Yl s/\ evaluate(Yh f,h)=(r,t) /\ ((exists val,r=Some(panSem.Return val) /\Yl y=Yl t) \/ (exists exn z v,r=Some(Exception(strlit "EvmErr")exn) /\Yl z=Yl t/\ FLOOKUP(locals z)(strlit "err")=Some exn/\evaluate(YwF,z)=(None,v) /\Yl y=Yl v)) /\ ((YgqV s bs pl rows n bo arr tx log buf address msg fence first lo h f ev/\ (Ygg s tx ->YgcT s bs pl rows n bo arr tx log buf address msg fence first lo h f ev/\ ~YcD bs tx msg fence first s ev)) \/ (YgqX f h t r ev/\exists pre,evaluate(before_mark Yb4(Yh f),h)=(None,pre) /\ YD2 s pre ev bs pl rows n bo arr tx log buf address msg fence first lo/\ ~paid_ready bs pl rows n bo arr tx log buf msg fence first h pre ev/\ (Ygg s tx ->~YcD bs tx msg fence first s ev))).
Lemma YguS s d y op:Ygg s tx ->(forall ev,YE s ev ->YcD bs tx msg fence first s ev) -> ~YguR s d y op.
Proof.
intros Links Loc(ev&h&t&r&Active&_&_&_&_&Cases).
destruct Cases as[(_&Failed)|(_&pre&_&_&_&Failed)].
- exact(proj2(Failed Links)(Loc ev Active)).
- exact(Failed Links(Loc ev Active)).
Qed.
Definition creation_writers(_:S)(op:word 8):Prop:= (List.In(w2n op)YfP/\~160<=w2n op<=164) /\ ~((w2n op=49 \/w2n op=63 \/w2n op=59) \/w2n op=60 \/w2n op=71).
Definition YguT(s:S)(op:word 8):=creation_writers s op/\w2n op<>93.
Definition YguU(s:S)(op:word 8):=YguT s op/\w2n op<>84.
Definition YguV(s:S)(op:word 8):=YguU s op/\w2n op<>85.
Lemma creation_boundary(s t:S):Ygkq s t(fun en op=>YguV en op/\w2n op<>255) ->YVL s t.
Proof.
intros(pc&op&u&Pc&Fetch&Site&Call&End& (_&Early&Short) &Other).
destruct Other as((((((Bytes&Logs) &Accounts) &Store) &LoadNo) &Sstore) &Kill).
assert(Launch:w2n op=240 \/w2n op=241 \/w2n op=242 \/w2n op=244 \/w2n op=245 \/w2n op=250).
{ clear - Bytes Accounts Store LoadNo Sstore Logs Kill.
unfold YfP in Bytes;cbn[List.In]in Bytes;lia. }
exists pc,op,u;refine(conj Pc(conj Fetch(conj _(conj Launch(conj Site(conj Call End)))))).
intros[Paid|[E|Sh]];[|exact(Early E)|exact(Short Sh)].
clear - Paid Launch.
destruct Paid as[Test|[A|[A|[A|[([] &J)|([] &Sw)]]]]];try(cbn[YGu YMk]in*;lia).
exact(Ygov op Launch Test).
Qed.
  Definition YguW(head:S)cut C G:Prop:=YgqR head msg bs tx fence first YVL cut C G \/YgWD bs tx msg fence first head(fun s t=>YVL s t/\Yx8 s)cut C G \/YgOq head msg bs(fun s t=>YVL s t/\Ygg s tx/\YgMF head t msg/\ YpL bs tx msg fence first s/\Yx8 s)cut C G \/YgMM head tx(fun s t=>YVL s t/\Ywl s msg bs/\ YpL bs tx msg fence first s/\Yx8 s)cut C G.
  Local Abbreviation launch_facts:=(YDp bs tx msg fence first).
Definition YguX(start x:S):Prop:=YfY start bs pl rows n bo arr tx log buf address msg fence first lo x/\ YbX start x/\Yfh bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x).
Definition YguY(start head:S)cut(C G:S->Prop):Prop:=exists x y,Qbr.driver_prefix head x/\Yan Yaq x=true/\ evaluate(YR,dec_clock x)=(None,y) /\Yan Yaq y=true/\ cut<=clock y/\clock y<clock x/\C x/\G x/\C y/\G y/\ YguX start x/\YguX start y/\Yli x/\Good x/\ launch_facts(dec_clock x) /\YyT(dec_clock x)y(Yggu(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo) /\ Yggz bs tx msg fence first y/\~Ywl y msg bs.
Lemma YguZ input ctxt s0 k lower(head:S)cut C G:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=cut ->mapped head ->reached QG.entry_call start driver head -> (forall en,reached QG.entry_call start Ybm en ->cut<=clock en ->Y7 en) -> (forall x,Qbr.driver_prefix head x ->Yan Yaq x=true ->cut<=clock x ->YguX start x) ->Yq6 head cut -> (forall x,Qbr.driver_prefix head x ->cut<clock x ->Good x) -> (forall x,Qbr.driver_prefix head x ->Yan Yaq x=true ->cut<clock x ->C x ->G x ->YguX start x ->launch_facts(dec_clock x) ->YgeZ bs pl rows n bo arr tx log buf address msg fence first lo(dec_clock x) /\ Ygen bs pl rows n bo arr tx log buf address msg fence first lo(dec_clock x) /\ creation_setup bs pl rows n bo arr tx log buf address msg fence first lo(dec_clock x) /\ Ygfd(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo/\ (forall y,YyT(dec_clock x)y(Ygfc(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo) ->YyT(dec_clock x)y(Yggu(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo))) ->YguW head cut C G ->YguY start head cut C G.
Proof.
intros D start U P Floor M At Arena Past Credit Earlier Setup Loss.
assert(Build:forall x y,Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->cut<=clock y ->clock y<clock x ->C x ->G x ->C y ->G y ->Ywl(dec_clock x)msg bs ->Ygg(dec_clock x)tx ->YpL bs tx msg fence first(dec_clock x) ->Yx8(dec_clock x) ->YVL(dec_clock x)y ->~launch_facts y ->YguY start head cut C G).
{ intros x y Tr On Run Next Bound Less Cx Gx Cy Gy Loc Marks Saved Links Launch Bad.
pose proof(Past x Tr On ltac:(lia))as Pre.
pose proof(Past y(Qbr.prefix_next head x y Tr On Run)Next Bound)as Post.
pose proof(Credit x Tr On ltac:(lia))as Meter.
pose proof(Earlier x Tr ltac:(lia))as Packet.
pose proof(reached_trans _ _ _ _ _ _ At(Yck head x Tr))as Loop.
destruct(Ye8 x On)as(w&Enter&Pos&Cl).
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Enter Pos Cl))as Iter.
assert(Arenas:forall en,reached YR(dec_clock x)Ybm en ->Y7 en).
{ intros en R;apply(Arena en(reached_trans _ _ _ _ _ _ Iter R)).
pose proof(Yw5 _ _ _ _ R)as Time;rewrite Run in Time;cbn[snd]in Time;lia. }
pose proof(YgXE start(dec_clock x)y bs pl rows n bo arr tx log buf address msg fence first lo(path_mapped _ _ _ _ M(Yck head x Tr))Launch(proj1 Post)Arenas(conj Loc(conj Marks(conj Saved Links)))Bad)as Handler.
pose proof(Setup x Tr On ltac:(lia)Cx Gx Pre(conj Loc(conj Marks(conj Saved Links))))as(Ready&PaidReady&CreateReady&Bridge&Success).
pose proof(Qbek.Ygeh x(dec_clock x)y bs pl rows n bo arr tx log buf address msg fence first lo(path_mapped _ _ _ _ M(Yck head x Tr))Meter eq_refl(QSl.YMq(dec_clock y)y _ _ _ _ _ _ _ _ _ _ _ _ eq_refl(proj1(proj2(proj2 Post))))Arenas Ready Handler)as Gap.
pose proof(Ygei input ctxt s0 k(dec_clock x)y bs tx msg fence first D Iter Gap)as Rest.
pose proof(Ygem start(dec_clock x)y bs pl rows n bo arr tx log buf address msg fence first lo(path_mapped _ _ _ _ M(Yck head x Tr)) (proj1 Post)Arenas Bad Rest)as Cases.
pose proof(Ygev input ctxt s0 k lower(dec_clock x)y bs pl rows n bo arr tx log buf address msg fence first lo D U P Iter ltac:(rewrite Run;cbn[snd];lia)Arenas(path_mapped _ _ _ _ M(Yck head x Tr))PaidReady Cases)as ActiveLaunch.
pose proof(YgfC input ctxt s0 k lower _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D U P Iter ltac:(rewrite Run;cbn[snd];lia)PaidReady ActiveLaunch)as Paid.
pose proof(YgfE(dec_clock x)y bs tx msg fence first(path_mapped _ _ _ _ M(Yck head x Tr))Paid)as Switch.
pose proof(YgfH bs pl rows n bo arr tx log buf address msg fence first lo(dec_clock x)y CreateReady Switch)as Generic.
pose proof(YgfL bs pl rows n bo arr tx log buf address msg fence first lo(dec_clock x)y(path_mapped _ _ _ _ M(Yck head x Tr))Generic)as Sender.
pose proof(Success y(Bridge y start(proj1 Post)Bad Sender))as Created.
pose proof(Ygh1(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo y Created)as NewHead.
exists x,y;exact(conj Tr(conj On(conj Run(conj Next(conj Bound(conj Less(conj Cx(conj Gx(conj Cy(conj Gy(conj Pre(conj Post(conj Meter(conj Packet(conj(conj Loc(conj Marks(conj Saved Links))) (conj Created NewHead)))))))))))))))). }
destruct Loss as[Creation|[Suspended|[Target|Mark]]].
- destruct Creation as(x&y&Tr&On&Run&Next&Bound&Less&Cx&Gx&Cy&Gy&Loc&Marks&Saved&Links&Bad&Launch).
apply(Build x y Tr On Run Next Bound Less Cx Gx Cy Gy Loc Marks Saved Links Launch).
intros(_&_&_&Good);exact(Bad(creation_frame y(dec_clock y)eq_refl Good)).
- destruct Suspended as(x&y&rec&p&Tr&On&Run&Next&Bound&Less&Cx&Gx&Cy&Gy&Loc&Marks&Saved& (Launch&Links) &Edge&Lost).
apply(Build x y Tr On Run Next Bound Less Cx Gx Cy Gy Loc Marks Saved Links Launch).
intros(_&_&Good&_);exact(Lost(Good rec p Edge)).
- destruct Target as(x&y&ev&Tr&On&Run&Next&Bound&Less&Cx&Gx&Cy&Gy&Loc&Active&Bad& (Launch&Marks&_&Saved&Links) &_).
apply(Build x y Tr On Run Next Bound Less Cx Gx Cy Gy Loc Marks Saved Links Launch).
intros(Good&_);exact(Bad(Good ev Active)).
- destruct Mark as(x&y&Tr&On&Run&Next&Bound&Less&Cx&Gx&Cy&Gy&Marks&Bad&_&Launch&Loc&Saved&Links).
apply(Build x y Tr On Run Next Bound Less Cx Gx Cy Gy Loc Marks Saved Links Launch).
intros(_&Good&_);exact(Bad Good).
Qed.
Lemma Ygua input ctxt s0 k sys lower bound head kb(G:S->Prop)dst x:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver head ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys driver head ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yq6 head bound ->lower<=bound ->bound<clock x ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Yj head msg 32=panSem.Word dst ->w2n dst+20<=w2n bs -> (forall ev,YE head ev ->Yj head ev 112=panSem.Word msg) ->Ygg head tx ->Yx8(dec_clock(Yc8 head)) ->YpL bs tx msg fence first(dec_clock(Yc8 head)) ->Qbr.driver_prefix head x ->Yan Yaq x=true -> (forall z,Qbr.driver_prefix head z ->clock x<=clock z ->Layout start kb z/\G z) -> (forall z,Qbr.driver_prefix head z ->clock x<=clock z ->Good z) -> (forall z,G z ->Yb6 z tx) -> (forall v,G v ->YbD v msg) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence -> (forall v,G v ->exists cell dir floor packet stop,lo=w2n packet+96/\w2n msg+176<=w2n packet/\lo<=w2n stop/\ w2n log+YP<=w2n bo/\w2n bo+88<=w2n arr/\w2n log+YP<=floor/\ Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop(dec_clock v)) -> (forall v,G v ->YgVJ(dec_clock v)bs pl rows n bo arr tx log buf address msg fence first) ->w2n YG<=w2n pl ->Ybc start pl ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs -> (forall p v,reached driver head p v ->FLOOKUP(globals v)Yeo=Some(ValWord kb)) ->mapped head -> (forall z,Qbr.driver_prefix head z ->Yan Yaq z=true ->clock x<=clock z ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo z/\YbX start z/\ Yfh bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock z)) -> ~YeW bs tx msg fence first(dec_clock x) ->Yal bs tx ->YguW head(clock x) (Layout start kb)G/\ Ygkt bs tx msg fence first head(clock x).
Proof.
intros D start At Sys Route Time U P Credit LeBound Lt Sponge LogStart KeyGap JournalEnd To End HeadSlot SeedMarks CreationSeed SavedSeed Prefix On States Earlier Orders WarmOrd PlFence BoFence PopState Storage SP Nib Kpl PL StableKey M Past Fail StorageOrder.
assert(Filter:forall z out,Qbr.driver_prefix head z ->Yan Yaq z=true ->clock x<=clock z ->evaluate(YR,dec_clock z)=(None,out) ->Ygg(dec_clock z)tx -> ((Ywl(dec_clock z)msg bs/\~Ywl out msg bs) \/YgMK(dec_clock z)out tx) ->YgUv(dec_clock z)out/\ (YgV1(dec_clock z)out ->YfV(dec_clock z)out tx msg) /\ (Ywl(dec_clock z)msg bs ->YgVK(dec_clock z)out ->YfV(dec_clock z)out tx msg/\Ywl out msg bs) /\ (Ywl(dec_clock z)msg bs ->~Ywl out msg bs ->YgUz(dec_clock z)out msg)).
{ intros z out Path Guard Bound Run MarkSeed Loss.
destruct(Past z Path Guard Bound)as(Sep&Bank&J).
pose proof(reached_trans _ _ _ _ _ _ At(Yck head z Path))as Loop.
destruct(Ye8 z Guard)as(w&Enter&Pos&Cl).
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Enter Pos Cl))as Iter.
pose proof(path_mapped _ _ _ _ M(Yck head z Path))as MapZ.
pose proof(YXf start bs pl rows n bo arr tx log buf address msg fence first lo z Sep)as Tick.
pose proof(proj1(proj1(proj1 J)))as Rt.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yma start z Yb7 lower M0(Qaw.Yab guestAst _ s0 D)U P eq_refl Loop ltac:(lia))as Arena.
assert(Buffer:forall e,YE(dec_clock z)e ->Yad(dec_clock z)e).
{ intros e Active;destruct Bank as(ev&rec&tail&root&stack&Live&_&_&_&_&Buf&_).
change(YE z e)in Active;unfold YE in Active;rewrite(proj1(proj1 Live))in Active;injection Active as<-;exact Buf. }
split.
2:{ pose proof(reached_trans _ _ _ _ _ _ Route(Yck head z Path))as SysLoop.
pose proof(reached_child _ _ _ _ _ _ SysLoop(while_body_run _ _ _ w Enter Pos Cl))as SysIter.
split.
- exact(YgV4 input ctxt s0 k sys lower(dec_clock z)out bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first buf address lo D Sys SysIter U P Time Sponge MapZ Tick J Run).
- destruct(States z Path Bound)as((ws&item&items&_&_&_&_&_&_&Rows) &Gz).
split;[exact(YgVL input ctxt s0 k sys lower(dec_clock z)out bs pl rows n bo arr tx log msg fence first buf address lo items kb D Sys SysIter U P Time Sponge MapZ Tick J Arena(proj1(Yry z(dec_clock z) (Credit z Path Guard ltac:(lia))eq_refl))Buffer KeyGap JournalEnd(Orders z Gz) (YcW z(dec_clock z)bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items LogStart JournalEnd eq_refl Rows)SP Nib Kpl PL(StableKey _ _(Yck head z Path)) (YjF start z(dec_clock z)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ LogStart JournalEnd eq_refl(proj1(States z Path Bound))) (Storage z Gz) (WarmOrd z Gz)MarkSeed(fun e A=>Ys3 z(dec_clock z)bs tx msg fence first e eq_refl(proj1(proj1(Earlier z Path Bound))e A))Run)|].
exact(YgV0 input ctxt s0 k sys lower(dec_clock z)out bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first buf address lo D Sys SysIter U P Time Sponge MapZ Tick J Arena(proj1(Yry z(dec_clock z) (Credit z Path Guard ltac:(lia))eq_refl))Buffer Run). }
refine(YgUw input ctxt s0 k(dec_clock z)out bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first buf address lo D Iter MapZ Tick Rt(Orders z(proj2(States z Path Bound)))Sponge Arena(proj1(Yry z(dec_clock z) (Credit z Path Guard ltac:(lia))eq_refl)) (fun e A=>Ys3 z(dec_clock z)bs tx msg fence first e eq_refl(proj1(proj1(Earlier z Path Bound))e A)) (proj2(proj2(Yry z(dec_clock z) (Credit z Path Guard ltac:(lia))eq_refl)))Buffer Run Loss _).
destruct Loss as[(Before&After)|Damage].
- exact(YguF input ctxt s0 k(dec_clock z)out bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first buf address lo D Iter MapZ Tick Rt Run Before After).
- exact(YgUf start(dec_clock z)out bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first buf address lo MapZ Tick Rt Run Damage). }
assert(Restore:forall z,Qbr.driver_prefix head z ->clock x<=clock z ->forall mid ep,Yl mid=Yl(dec_clock z) ->evaluate(epilogue_call,mid)=(None,ep) ->YfV mid ep tx msg).
{ intros z Path Bound mid ep Frame Epi.
destruct(States z Path Bound)as((ws&item&items&_&_&_&_&_&_&prior& (rn&Data) &Base) &Gz).
destruct(Storage z Gz)as(_&_&_&_&_&_&_&_&_&_&Addr).
assert(Mid:mapped mid).
{ change(mapped(Yl mid));rewrite Frame;exact(path_mapped _ _ _ _ M(Yck head z Path)). }
assert(Live:YhG bs pl rows n bo arr tx log buf address msg fence first lo z).
{ exists prior;split;[exists rn,items;exact Data|exact Base]. }
exact(YgqQ bs pl rows n bo arr tx log buf msg fence first address lo mid ep Mid(YyH bs pl rows n bo arr tx log buf address msg fence first lo z mid Frame Live)LogStart JournalEnd ltac:(change(2701132496<=w2n bs)in Sponge;lia)Addr Epi). }
assert(Boundary:forall z out,Qbr.driver_prefix head z ->Yan Yaq z=true ->clock x<=clock z ->evaluate(YR,dec_clock z)=(None,out) ->Yan Yaq out=true ->clock x<=clock out ->YgVM(dec_clock z)out ->YgVO(dec_clock z)out tx msg bs \/YVL(dec_clock z)out).
{ intros z out Path Guard Cut Run Next TimeOut.
destruct(Past out(Qbr.prefix_next head z out Path Guard Run)Next TimeOut)as(_&_&J).
apply(YgVP(dec_clock z)out tx msg bs(path_mapped _ _ _ _ M(Yck head z Path))Run Next(Restore z Path Cut)).
- destruct J as(_& (ev&rec&aa&ak&Fr&Lo&Gap&Stack&_) &_).
exists ev,rec;exact(conj Fr(conj Lo(conj Gap Stack))).
- destruct(proj1(proj1(proj1 J)))as(hp&old&fresh&warm&Hp&_&Cap&_&T&F&A&B&_).
exists hp;split;[exact Hp|split;[exact Cap|split;lia]]. }
assert(BothLoss:forall z out,Qbr.driver_prefix head z ->Yan Yaq z=true ->clock x<=clock z ->evaluate(YR,dec_clock z)=(None,out) ->Yan Yaq out=true ->clock x<=clock out ->YeW bs tx msg fence first(dec_clock z) -> ((YpL bs tx msg fence first(dec_clock z) /\ (YpL bs tx msg fence first(dec_clock out) ->Ygg out tx ->Ywl out msg bs ->Yx8(dec_clock out) ->False)) \/ ~YeW bs tx msg fence first out) ->YgVM(dec_clock z)out ->YVL(dec_clock z)out).
{ intros z out Path Guard Bound Run Next TimeOut Live Loss Dmg.
pose proof Live as(Located&Links&_&Matched).
destruct(Boundary z out Path Guard Bound Run Next TimeOut Dmg)as[Pop|Launch];[exfalso|exact Launch].
destruct(Past z Path Guard Bound)as(Sep&Bank&J).
destruct(States z Path Bound)as((ws&item&items&_&_&_&_&_&_&prior& (rn&Data) &Base) &Gz).
destruct(Storage z Gz)as(_&_&_&_&_&_&_&_&_&_&Addr).
destruct(PopState z Gz)as(cell&dir&floor&packet&stop&Len&Fit&_&Output&Array&Height&Gpre).
assert(LiveZ:YhG bs pl rows n bo arr tx log buf address msg fence first lo z).
{ exists prior;split;[exists rn,items;exact Data|exact Base]. }
rewrite Len in Sep,LiveZ.
apply(YgWV _ Matched).
destruct(Ye8 z Guard)as(w&Enter&Pos&Cl).
pose proof(reached_trans _ _ _ _ _ _ Route(Yck head z Path))as SysLoop.
pose proof(reached_child _ _ _ _ _ _ SysLoop(while_body_run _ _ _ w Enter Pos Cl))as SysIter.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
refine(YgqP input ctxt s0 k lower sys head(dec_clock z)out bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address D M0(Qaw.Yab guestAst _ s0 D)Sys SysIter U P Time PL LogStart JournalEnd Output Array Height SP Nib(Yj3 input ctxt s0 k sys driver head D Sys Route)StorageOrder(YtZ start z(dec_clock z)eq_refl ltac:(change(clock z-1<=clock z);lia)Bank)Located _).
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 J)))as(hp&old&fresh&warm&Hp&_&Cap&_&T&F&A&B&_);change(w2n hp<=scratchStart)in Cap;lia. }
assert(Placed:Ycp out).
{ destruct(Past out(Qbr.prefix_next head z out Path Guard Run)Next TimeOut)as(_&_&_& (ev&rec&aa&ak&Fr&Lo&Gap&Stack&_) &_).
exists ev,rec;exact(conj Fr(conj Lo(conj Gap Stack))). }
destruct Loss as[(Saved&Lost)|Lost].
- exact(YgkL bs pl rows n bo arr tx log buf address msg fence first start head z out cell dir floor packet stop(path_mapped _ _ _ _ M(Yck head z Path))Gpre LiveZ Fit LogStart JournalEnd ltac:(change(2701132496<=w2n bs)in Sponge;lia)Addr PlFence BoFence Sep Bank J Links Limit Placed Matched Saved Lost Pop).
- exact(Ygks bs pl rows n bo arr tx log buf address msg fence first start head z out cell dir floor packet stop(path_mapped _ _ _ _ M(Yck head z Path))Gpre LiveZ Fit LogStart JournalEnd ltac:(change(2701132496<=w2n bs)in Sponge;lia)Addr PlFence BoFence Sep Bank J Links Limit Placed Live Lost Pop). }
split.
2:{ intros z out Path Guard Bound Run Next TimeOut Live Lost.
exact(BothLoss z out Path Guard Bound Run Next TimeOut Live(or_intror Lost)). }
assert(AtLoss:forall z out,Qbr.driver_prefix head z ->Yan Yaq z=true ->clock x<=clock z ->evaluate(YR,dec_clock z)=(None,out) ->Yan Yaq out=true ->clock x<=clock out ->Ywl(dec_clock z)msg bs ->Ygg(dec_clock z)tx ->YpL bs tx msg fence first(dec_clock z) ->Yx8(dec_clock z) -> (YpL bs tx msg fence first(dec_clock out) ->Ygg out tx ->Ywl out msg bs ->Yx8(dec_clock out) ->False) ->YgVM(dec_clock z)out ->YVL(dec_clock z)out).
{ intros z out Path Guard Bound Run Next TimeOut Located Links Saved Matched Lost.
exact(BothLoss z out Path Guard Bound Run Next TimeOut(Ygh8 bs tx msg fence first(dec_clock z)(conj Located(conj Links(conj Saved Matched)))) (or_introl(conj Saved Lost))). }
unfold YguW.
refine(YgqS head msg bs tx _ _ _ _(clock x) (Layout start kb)G pl rows n bo arr log(BuilderKeyBuffer buf)fence first CreationSeed SavedSeed(YgOp head msg bs dst HeadSlot To End)SeedMarks States _ _ _ _ _ x Prefix On(N.le_refl _)_).
- intros z Path _ Bound.
destruct(proj1(States z Path Bound))as(ws&item&L&_&_&_&_&_&_&prior& (rn&_&_&_&_&Runtime&_) &_);exact Runtime.
- intros z out Path Guard Cut Run Next TimeOut Before Links Saved Matched After.
destruct(Filter z out Path Guard Cut Run Links(or_introl(conj Before After)))as(A&Records&Self&B).
split.
+refine(AtLoss z out Path Guard Cut Run Next TimeOut Before Links Saved Matched(fun _ _ H _=>After H)_).
apply YgVN;[exact(YgV3 _ _ tx msg A(B Before After)Records)|].
intro Hit;exact(After(proj2(Self Before Hit))).
+split;[exact Links|split;[|exact(conj Saved Matched)]];apply NNPP;intro Stable;apply After;intros ev Active.
exact(YgMJ head out ev msg bs dst To End Stable Active).
- intros z out Path Guard Bound Run Next TimeOut Loc Links Saved Matched Lost Damage.
destruct(Filter z out Path Guard Bound Run Links(or_intror Damage))as(A&B&Self&_).
split;[|exact(conj Loc(conj Saved Matched))].
assert(Dmg:YgVM(dec_clock z)out).
{ apply YgVN;[split;[exact A|intro Hit;exact(Lost(proj2(B Hit)Links))]|].
intro Hit;exact(Lost(proj2(proj1(Self Loc Hit))Links)). }
refine(AtLoss z out Path Guard Bound Run Next TimeOut Loc Links Saved Matched(fun _ L _ _=>Lost L)Dmg).
- intros z out Path Guard Bound Run Next TimeOut Loc Marks Saved Matched Bad.
split;[|exact Matched].
destruct(Past z Path Guard Bound)as(Sep&Bank&J).
pose proof(YXf start bs pl rows n bo arr tx log buf address msg fence first lo z Sep)as Live.
pose proof(reached_trans _ _ _ _ _ _ At(Yck head z Path))as Loop.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yma start z Yb7 lower M0(Qaw.Yab guestAst _ s0 D)U P eq_refl Loop ltac:(lia))as Arena.
destruct(YaD YF YR(dec_clock z))as(j&W).
enough(Pending:YrY(dec_clock z)out j Ygor).
{ destruct(Ygow _ _ _ Pending)as[Finish|Launch];[|exact Launch].
exact(AtLoss z out Path Guard Bound Run Next TimeOut Loc Marks Saved Matched(fun Ok _ _ _=>Bad Ok) (ex_intro _ j(conj W(or_introl Finish)))). }
destruct(Ye8 z Guard)as(w&Enter&Pos&Cl).
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Enter Pos Cl))as Iter.
pose proof(reached_trans _ _ _ _ _ _ Route(Yck head z Path))as SysLoop.
pose proof(reached_child _ _ _ _ _ _ SysLoop(while_body_run _ _ _ w Enter Pos Cl))as SysIter.
pose proof(Qbr.prefix_next head z out Path Guard Run)as Follow.
pose proof(proj2(proj2(Past out Follow Next TimeOut)))as Jout.
pose proof(YjF start z(dec_clock z)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ LogStart JournalEnd eq_refl(proj1(States z Path Bound)))as LayoutZ.
pose proof(YtZ start z(dec_clock z)eq_refl ltac:(change(clock z-1<=clock z);lia)Bank)as BankZ.
pose proof(proj2(States z Path Bound))as Gz.
refine(Ygos input ctxt s0 k sys lower(dec_clock z)out bs pl rows n bo arr tx log buf address msg fence first lo kb j D Sys SysIter U P Time Sponge Loc Marks(conj(WarmOrd z Gz) (Orders z Gz)) (fun e A=>Ys3 z(dec_clock z)bs tx msg fence first e eq_refl(proj1(proj1(Earlier z Path Bound))e A))LogStart JournalEnd LayoutZ Jout Live BankZ J Saved Bad _).
refine(Ygon start(dec_clock z)out bs pl rows n bo arr tx log buf address msg fence first lo j M0 Iter Arena(fun e A=>Ys3 z(dec_clock z)bs tx msg fence first e eq_refl(proj1(proj1(Earlier z Path Bound))e A))Live BankZ(fun en Eq=>proj1(Yry z en(Credit z Path Guard ltac:(lia))Eq))Saved Bad _).
refine(Ygom input ctxt s0 k sys lower(dec_clock z)out bs pl rows n bo arr tx log buf address msg fence first lo kb j D Sys SysIter U P Time SP Nib KeyGap Loc Marks(Storage z Gz)LogStart JournalEnd(StableKey _ _(Yck head z Path))Kpl PL LayoutZ Jout Live BankZ J(fun en Eq=>proj1(Yry z en(Credit z Path Guard ltac:(lia))Eq))Saved Bad _).
refine(Ygoj input ctxt s0 k sys lower(dec_clock z)out bs pl rows n bo arr tx log buf address msg fence first lo kb j D Sys SysIter U P Time SP Nib KeyGap Loc Marks(WarmOrd z Gz) (Storage z Gz)LogStart JournalEnd(Orders z Gz) (StableKey _ _(Yck head z Path))Kpl PL LayoutZ Jout Live BankZ J(fun en Eq=>proj1(Yry z en(Credit z Path Guard ltac:(lia))Eq))Saved Bad _).
refine(Ygog input ctxt s0 k sys lower(dec_clock z)out bs pl rows n bo arr tx log buf address msg fence first lo j D Sys SysIter U P Time Sponge Loc Jout Live BankZ J Saved Bad _).
refine(Ygoe input ctxt s0 k sys lower(dec_clock z)out bs pl rows n bo arr tx log buf address msg fence first lo kb j D Sys SysIter U P Time LogStart JournalEnd(Orders z(proj2(States z Path Bound))) (StableKey _ _(Yck head z Path))Kpl PL LayoutZ Jout Live BankZ J(fun en Eq=>proj1(Yry z en(Credit z Path Guard ltac:(lia))Eq))Saved Bad _).
refine(Ygob input ctxt s0 k sys lower(dec_clock z)out bs pl rows n bo arr tx log buf address msg fence first lo j D Sys SysIter U P Time Sponge LogStart JournalEnd KeyGap Live BankZ J(fun en Eq=>proj1(Yry z en(Credit z Path Guard ltac:(lia))Eq))Saved Bad _).
refine(YgoY input ctxt s0 k sys lower(dec_clock z)out bs pl rows n bo arr tx log buf address msg fence first lo kb j D Sys SysIter U P Time Sponge LogStart JournalEnd KeyGap Live BankZ J LayoutZ Saved Bad _).
exact(YgoV input ctxt s0 k(dec_clock z)out bs pl rows n bo arr tx log buf address msg fence first lo j D(path_mapped _ _ _ _ M0 Loop)Iter Live BankZ Arena Run W Saved Bad Sponge(fun en Eq=>proj2(proj2(Yry z en(Credit z Path Guard ltac:(lia))Eq)))).
- intros z out Path Guard Bound Run Next TimeOut Loc Marks Saved Matched Bad.
destruct(YaD YF YR(dec_clock z))as(j&W).
destruct(Past z Path Guard Bound)as(Sep&Bank&J).
pose proof(YXf start bs pl rows n bo arr tx log buf address msg fence first lo z Sep)as Live.
pose proof(reached_trans _ _ _ _ _ _ At(Yck head z Path))as Loop.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yma start z Yb7 lower M0(Qaw.Yab guestAst _ s0 D)U P eq_refl Loop ltac:(lia))as Arena.
destruct(YgWe start(dec_clock z)out bs pl rows n bo arr tx log buf address msg fence first lo j(path_mapped _ _ _ _ M(Yck head z Path)) (YXf start bs pl rows n bo arr tx log buf address msg fence first lo z(proj1(Past z Path Guard Bound)))Run W Matched Bad)as[Finish|Dispatch].
2:{ destruct(Ye8 z Guard)as(w&Enter&Pos&Cl).
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Enter Pos Cl))as Iter.
pose proof(YtZ start z(dec_clock z)eq_refl ltac:(change(clock z-1<=clock z);lia)Bank)as BankZ.
pose proof(reached_trans _ _ _ _ _ _ Route(Yck head z Path))as SysLoop.
pose proof(reached_child _ _ _ _ _ _ SysLoop(while_body_run _ _ _ w Enter Pos Cl))as SysIter.
apply creation_boundary.
pose proof(Qbr.prefix_next head z out Path Guard Run)as Follow.
pose proof(proj2(proj2(Past out Follow Next TimeOut)))as Jout.
pose proof(YjF start z(dec_clock z)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ LogStart JournalEnd eq_refl(proj1(States z Path Bound)))as LayoutZ.
pose proof(proj2(States z Path Bound))as Gz.
refine(YguQ input ctxt s0 k sys lower(dec_clock z)out bs pl rows n bo arr tx log buf address msg fence first lo kb YguV D Sys SysIter U P Time Sponge Loc Marks(conj(WarmOrd z Gz) (Orders z Gz)) (fun e A=>Ys3 z(dec_clock z)bs tx msg fence first e eq_refl(proj1(proj1(Earlier z Path Bound))e A))LogStart JournalEnd LayoutZ Jout Live BankZ J Matched Bad _).
refine(YguO input ctxt s0 k sys lower(dec_clock z)out bs pl rows n bo arr tx log buf address msg fence first lo kb YguU D Sys SysIter U P Time SP Nib KeyGap Loc Marks(Storage z Gz)LogStart JournalEnd(StableKey _ _(Yck head z Path))Kpl PL LayoutZ Jout Live BankZ J(fun en Eq=>proj1(Yry z en(Credit z Path Guard ltac:(lia))Eq))Matched Bad _).
refine(YguM input ctxt s0 k sys lower(dec_clock z)out bs pl rows n bo arr tx log buf address msg fence first lo kb YguT D Sys SysIter U P Time SP Nib KeyGap Loc Marks(WarmOrd z Gz) (Storage z Gz)LogStart JournalEnd(Orders z Gz) (StableKey _ _(Yck head z Path))Kpl PL LayoutZ Jout Live BankZ J(fun en Eq=>proj1(Yry z en(Credit z Path Guard ltac:(lia))Eq))Matched Bad _).
refine(YguK input ctxt s0 k sys lower(dec_clock z)out bs pl rows n bo arr tx log buf address msg fence first lo kb creation_writers D Sys SysIter U P Time LogStart JournalEnd(Orders z(proj2(States z Path Bound))) (StableKey _ _(Yck head z Path))Kpl PL LayoutZ Jout Live BankZ J(fun en Eq=>proj1(Yry z en(Credit z Path Guard ltac:(lia))Eq))Matched Bad _).
refine(YguH input ctxt s0 k sys(dec_clock z)out lower bs pl rows n bo arr tx log buf address msg fence first lo(fun _ op=>List.In(w2n op)YfP/\~160<=w2n op<=164)D(fun en Eq=>proj1(Yry z en(Credit z Path Guard ltac:(lia))Eq))Loc Sys SysIter U P Time Sponge LogStart JournalEnd KeyGap Live BankZ J Matched Bad _).
refine(YguI start(dec_clock z)out bs pl rows n bo arr tx log buf address msg fence first lo(fun _ op=>List.In(w2n op)YfP)M0 Iter Arena(fun e A=>Ys3 z(dec_clock z)bs tx msg fence first e eq_refl(proj1(proj1(Earlier z Path Bound))e A))Live BankZ(fun en Eq=>proj1(Yry z en(Credit z Path Guard ltac:(lia))Eq))Matched Bad _).
exact(Ygkr input ctxt s0 k(dec_clock z)out bs pl rows n bo arr tx log buf address msg fence first lo D(path_mapped _ _ _ _ M0 Loop)Live Iter BankZ Arena Sponge(fun en Eq=>proj2(proj2(Yry z en(Credit z Path Guard ltac:(lia))Eq)))Matched Bad Dispatch). }
exact(AtLoss z out Path Guard Bound Run Next TimeOut Loc Marks Saved Matched(fun _ _ _ Ok=>Bad Ok) (ex_intro _ j(conj W(or_introl Finish)))).
- intros(Loc&Links&Saved&Matched);apply Fail;apply Ygh8.
exact(conj Loc(conj(Y7T x(dec_clock x)tx eq_refl eq_refl eq_refl Links)(conj Saved Matched))).
Qed.
  Definition Ygub(start head:S)hi cut:Prop:=exists x y,Qbr.driver_prefix head x/\Yan Yaq x=true/\ evaluate(YR,dec_clock x)=(None,y) /\Yan Yaq y=true/\ cut<=clock y/\clock y<clock x/\clock x<=hi/\ YguX start x/\YguX start y/\ YeW bs tx msg fence first(dec_clock x) /\~YeW bs tx msg fence first y/\ YyT(dec_clock x)y(Ygi8 bs tx msg fence first).
Lemma Yguc input ctxt s0 k sys lower kb head hi cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YD bs)+64<=w2n log -> (forall en,reached QG.entry_call start Yb7 en ->cut<=clock en ->Y7 en) ->Yq6 head cut -> (forall z,Qbr.driver_prefix head z ->cut<clock z ->Yb6 z tx/\ log_ready z bs tx msg fence first/\Layout start kb z) -> (forall z,Qbr.driver_prefix head z ->Yan Yaq z=true ->cut<=clock z ->YguX start z) ->Ygnv bs tx msg fence first head hi cut ->Ygub start head hi cut.
Proof.
intros D start main Sys Route U P Time Floor Before After Key Arena Credit Earlier Past(x&y&pc&op&u&Path&On&Run&Next&Low&Less&High&Old&Bad&Pc&Fetch&Site&Call&End&Long&Bytes).
pose proof(Past x Path On ltac:(lia))as Pre.
pose proof(Past y(Qbr.prefix_next head x y Path On Run)Next Low)as Post.
exists x,y;refine(conj Path(conj On(conj Run(conj Next(conj Low(conj Less(conj High(conj Pre(conj Post(conj Old(conj Bad _))))))))))).
refine(YgiA input ctxt s0 k sys head cut lower bs pl rows n bo arr tx log buf address msg fence first lo kb x y D Sys Route U P Time Floor Before After Key Arena Credit Earlier Path On Run Low Less Pre Post Old Bad _).
apply creation_boundary.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Long _)))))).
clear - Bytes.
unfold YguV,YguU,YguT,creation_writers,YfP.
cbn[List.In]in Bytes|-*;lia.
Qed.
Lemma Ygud input ctxt s0 k sys lower kb head x C G:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver head ->w2n YG<=w2n bs -> (forall en,reached QG.entry_call start Yb7 en ->clock x<=clock en ->Y7 en) ->Yq6 head(clock x) ->Qbr.driver_prefix head x ->Yan Yaq x=true -> ~YeW bs tx msg fence first(dec_clock x) ->mapped head ->Ygkt bs tx msg fence first head(clock x) -> (forall z,Qbr.driver_prefix head z ->Yan Yaq z=true ->clock x<=clock z ->YguX start z) ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys driver head ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YD bs)+64<=w2n log ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs -> (forall p v,reached driver head p v ->FLOOKUP(globals v)Yeo=Some(ValWord kb)) -> (forall z,Qbr.driver_prefix head z ->clock x<clock z ->Yb6 z tx/\log_ready z bs tx msg fence first/\Layout start kb z) ->w2n YG<=w2n pl ->Ybc start pl -> (forall z,Qbr.driver_prefix head z ->clock x<clock z ->YbD z msg/\YgVJ(dec_clock z)bs pl rows n bo arr tx log buf address msg fence first) ->YguY start head(clock x)C G ->Yal bs tx ->False.
Proof.
intros D start Root Sponge Arena MeterPast Path On Fail Map Boundary Past Sys Route U P Time Before After Key Kpl PL Stable Earlier SP Nib Storage(z&out&Pz&Guard&Run&Next&Bound&Less&Cz&Gz&Co&Go&Hz&Ho&Meter&GoodZ&Facts&Handler&Ready&Bad).
intro Order.
enough(Ygub start head(clock out) (clock x))as Later.
{ destruct Later as(u&v&Tr&Enter&Step&_&Low&Drop&_&Pre&Post&Old&Lost&Launch).
exact(Ygix input ctxt s0 k sys head(clock x)lower bs pl rows n bo arr tx log buf address msg fence first lo kb u v D Sys Route U P Time Sponge Before After Key Arena MeterPast Earlier Tr Enter Step Low Drop Pre Post Old Lost Order Launch). }
refine(Yguc input ctxt s0 k sys lower kb head(clock out) (clock x)D Sys Route U P Time Sponge Before After Key Arena MeterPast Earlier Past _).
refine(Ygnw bs tx msg fence first input ctxt s0 k sys head(clock x) (clock out)lower pl rows n bo arr log buf address lo kb D Sys Route U P Time Sponge Before After Key Arena MeterPast Past Kpl PL Stable Earlier SP Nib Storage _).
refine(Ygkv bs tx msg fence first head(clock out) (clock x)Map Boundary input ctxt s0 k pl rows n bo arr log buf address lo D Root Sponge Arena MeterPast Past _).
refine(YgjL bs tx msg fence first head out x(Qbr.prefix_next head z out Pz Guard Run)Path Bound On Ready _).
exact Fail.
Qed.
Definition Ygue(head:S)cut(C G:S->Prop):Prop:=exists x y j,Qbr.driver_prefix head x/\Yan Yaq x=true/\ evaluate(YR,dec_clock x)=(None,y) /\Yan Yaq y=true/\ cut<=clock y/\C x/\G x/\C y/\G y/\YIx y/\Good(dec_clock x) /\~Good y/\ source_work YF YR(dec_clock x)=Some j/\ YbE(dec_clock x)y j/\YeW bs tx msg fence first x.
Definition Yguf(head:S)cut(C G:S->Prop)(R:S->word 8->Prop):Prop:=exists x y j,Qbr.driver_prefix head x/\Yan Yaq x=true/\ evaluate(YR,dec_clock x)=(None,y) /\Yan Yaq y=true/\ cut<=clock y/\C x/\G x/\C y/\G y/\YIx y/\Good(dec_clock x) /\~Good y/\ source_work YF YR(dec_clock x)=Some j/\ ((YbE(dec_clock x)y j/\YeW bs tx msg fence first x) \/ ~YbE(dec_clock x)y j/\exists pc(b:word 8),eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc/\ eval(Ybg(YaX(dec_clock x))pc)Yar=Some(ValWord(w2w b)) /\ R(dec_clock x)b/\ YeW bs tx msg fence first(dec_clock x) /\ w2n b<>255/\ ~(w2n b=240 \/w2n b=245) /\ w2n b<>85/\ w2n b<>84/\ w2n b<>71/\ (w2n b<>244/\w2n b<>250) /\ ~(w2n b=241 \/w2n b=242)).
Lemma Ygug input ctxt s0 k sys head lower bound cut final kb(G:S->Prop)R dst:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys driver head ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->reached QG.entry_call start driver head ->lower<=bound ->bound<cut ->final<=cut ->Yq6 head bound ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (forall x,Qbr.driver_prefix head x ->Yan Yaq x=true ->bound<clock x ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo x/\YbX start x/\ Yfh bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)) -> (forall x,Qbr.driver_prefix head x ->cut<=clock x ->Layout start kb x/\G x) -> (forall x,Qbr.driver_prefix head x ->cut<clock x ->Good x) -> (forall x,G x ->Yb6 x tx) -> (forall v,G v ->YbD v msg) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence -> (forall v,G v ->exists cell dir floor packet stop,lo=w2n packet+96/\w2n msg+176<=w2n packet/\lo<=w2n stop/\ w2n log+YP<=w2n bo/\w2n bo+88<=w2n arr/\w2n log+YP<=floor/\ Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop(dec_clock v)) -> (forall v,G v ->YgVJ(dec_clock v)bs pl rows n bo arr tx log buf address msg fence first) ->w2n YG<=w2n pl ->Ybc start pl ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs -> (forall p v,reached driver head p v ->FLOOKUP(globals v)Yeo=Some(ValWord kb)) ->Yj head msg 32=panSem.Word dst ->w2n dst+20<=w2n bs -> (forall ev,YE head ev ->Yj head ev 112=panSem.Word msg) ->Ygg head tx ->Yx8(dec_clock(Yc8 head)) ->YpL bs tx msg fence first(dec_clock(Yc8 head)) ->Yal bs tx ->Ygo6 bs pl rows n bo arr tx log buf address msg fence first lo head cut(Layout start kb)R -> (forall z,Qbr.driver_prefix head z ->Yan Yaq z=true ->cut<clock z ->YeW bs tx msg fence first z) /\ Yguf head final(Layout start kb)G R.
Proof.
intros D start U P Sys Path Time Sponge KeyGap At LeBound EarlyClock Bound Credit Before After Past States Earlier Orders WarmOrd PlFence BoFence PopState Storage SP Nib Kpl PL StableKey ToDst DstEnd HeadSlot SeedMarks CreationSeed SavedSeed Order(x&y&j&Trace&On&Iter&Next&End&Cx&Old&Bad&Rest).
pose proof(evaluate_clock _ _ _ _ Iter)as Le;change(clock y<=clock x-1)in Le.
pose proof(proj2(States x Trace ltac:(lia)))as Gx.
assert(TxOrder:Yb6(dec_clock x)tx)by exact(Orders x Gx).
destruct(States y(Qbr.prefix_next head x y Trace On Iter)End)as(Cy&Gy).
pose proof(YgL5 bs pl rows n bo arr tx log buf address msg fence first lo start y kb Cy Bad)as Shape.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Ready:forall pre,Qbr.driver_prefix head pre ->Yan Yaq pre=true ->cut<clock pre ->YeW bs tx msg fence first(dec_clock pre)).
{ intros pre TracePre OnPre CutPre;apply NNPP;intro Paid.
destruct(Ygua input ctxt s0 k sys lower bound head kb G dst pre D At Sys Path Time U P Credit LeBound ltac:(lia)Sponge Before KeyGap After ToDst DstEnd HeadSlot SeedMarks CreationSeed SavedSeed TracePre OnPre(fun z Pz BoundZ=>States z Pz ltac:(lia)) (fun z Pz BoundZ=>Earlier z Pz ltac:(lia))Orders WarmOrd PlFence BoFence PopState Storage SP Nib Kpl PL StableKey(path_mapped _ _ _ _ M At) (fun z Pz GuardZ BoundZ=>Past z Pz GuardZ ltac:(lia))Paid Order)as(TraceLoss&Boundary).
refine(Ygud input ctxt s0 k sys lower kb head pre(Layout start kb)G D At Sponge(fun en PathEn BoundEn=>Yma start en Yb7 lower M(Qaw.Yab guestAst _ s0 D)U P eq_refl PathEn ltac:(lia)) (fun z Pz GuardZ BoundZ=>Credit z Pz GuardZ ltac:(lia))TracePre OnPre Paid(path_mapped _ _ _ _ M At)Boundary(fun z Pz GuardZ BoundZ=>Past z Pz GuardZ ltac:(lia))Sys Path U P Time Before After KeyGap Kpl PL StableKey(fun z Pz BoundZ=>conj(Orders z(proj2(States z Pz ltac:(lia)))) (conj(proj1(proj1(Earlier z Pz ltac:(lia)))) (proj1(States z Pz ltac:(lia)))))SP Nib(fun z Pz BoundZ=>conj(WarmOrd z(proj2(States z Pz ltac:(lia)))) (Storage z(proj2(States z Pz ltac:(lia)))))_ Order).
apply(YguZ input ctxt s0 k lower head(clock pre) (Layout start kb)G D U P ltac:(lia) (path_mapped _ _ _ _ M At)At(fun en PathEn BoundEn=>Ywj input ctxt s0 k lower en D U P PathEn ltac:(lia)) (fun z Pz GuardZ BoundZ=>Past z Pz GuardZ ltac:(lia)) (fun z Pz GuardZ BoundZ=>Credit z Pz GuardZ ltac:(lia)) (fun z Pz BoundZ=>Earlier z Pz ltac:(lia))).
- intros z Pz GuardZ BoundZ LayoutZ Gz(Separated&Banked&JointZ)OldZ.
pose proof(reached_trans _ _ _ _ _ _ Path(Yck head z Pz))as SL.
destruct(Ye8 z GuardZ)as(wz&EnterZ&PosZ&ClZ).
pose proof(reached_child _ _ _ _ _ _ SL(while_body_run _ _ _ wz EnterZ PosZ ClZ))as SI.
split.
+exact(Ygea bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower z kb D U P Sys SI Time Sponge KeyGap Before After(Yma start z Yb7 lower M(Qaw.Yab guestAst _ s0 D)U P eq_refl(reached_trans _ _ _ _ _ _ Sys SL)ltac:(lia))LayoutZ Separated Banked JointZ(Orders z Gz)OldZ(proj1(proj1(Earlier z Pz ltac:(lia))))).
+split.
*exact(Ygeo bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower z kb D U P Sys SI Time Sponge KeyGap Before After(Yma start z Yb7 lower M(Qaw.Yab guestAst _ s0 D)U P eq_refl(reached_trans _ _ _ _ _ _ Sys SL)ltac:(lia))LayoutZ Separated Banked JointZ(Orders z Gz)OldZ(proj1(proj1(Earlier z Pz ltac:(lia)))) (fun h Eq=>proj1(Yry z h(Credit z Pz GuardZ ltac:(lia))Eq))).
*split.
-- exact(Ygdp bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower z kb D U P Sys SI Time Sponge KeyGap Before After(Yma start z Yb7 lower M(Qaw.Yab guestAst _ s0 D)U P eq_refl(reached_trans _ _ _ _ _ _ Sys SL)ltac:(lia))LayoutZ Separated Banked JointZ(Orders z Gz)OldZ(proj1(proj1(Earlier z Pz ltac:(lia))))).
-- split.
2:{ intros yy;exact(Yggv(dec_clock z)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb yy D Sys SI U P Time Sponge(YjF start z(dec_clock z)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl LayoutZ)Order Before After). }
exact(Ygfe(dec_clock z)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb D Sys SI U P Time Sponge Order Before After(YjF start z(dec_clock z)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl LayoutZ)).
- exact TraceLoss. }
split.
{ intros z Pz Onz Tz;exact(Yn6 bs tx msg fence first(dec_clock z)z eq_refl(Ready z Pz Onz Tz)). }
pose proof(Ready x Trace On ltac:(lia))as ReadyAtLoss.
exists x,y,j;refine(conj Trace(conj On(conj Iter(conj Next(conj(N.le_trans _ _ _ Bound End) (conj Cx(conj Gx(conj Cy(conj Gy(conj Shape(conj Old(conj Bad _)))))))))))).
destruct Rest as(W& [Clean|(NC&pc&b&Pc&Fetch&Other)]);split;try exact W;[|right;split;[exact NC|]].
{ left;split;[exact Clean|exact(Yn6 bs tx msg fence first(dec_clock x)x eq_refl ReadyAtLoss)]. }
exists pc,b;split;[exact Pc|split;[exact Fetch|split;[exact Other|]]].
assert(Loop:reached QG.entry_call start Yb7 x)by exact(reached_trans _ _ _ _ _ _ At(Yck head x Trace)).
destruct(Ye8 x On)as(w&Guard&Pos&Cl).
assert(ReachedIter:reached QG.entry_call start YR(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Guard Pos Cl)).
pose proof(path_mapped _ _ _ _ M ReachedIter)as Mx.
pose proof(Yka _ _ _ _ j pc(proj1 Mx)ReachedIter Iter W NC Pc)as Site.
destruct(YlL(dec_clock x)y j(proj1 Mx)Iter W)as[Clean|(p&u&byte&j' &P0&B0&Call&W' &Last&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
pose proof(Yka _ _ _ _ j pc(proj1 Mx)(reached_root _ _)Iter W NC Pc)as LocalSite.
pose proof(Ya7 _ _ _ _ _ _ _ _ LocalSite Iter Call)as Tick.
destruct(Past x Trace On ltac:(lia))as(Sep0& (e0&bankrec&t0&b0&st0&Bank&_&_&_&_&Buf&_) &Joint).
pose proof(Yma start x Yb7 lower M(Qaw.Yab guestAst _ s0 D)U P eq_refl Loop ltac:(lia))as Arena.
pose proof(YXf start bs pl rows n bo arr tx log buf address msg fence first lo x Sep0)as Sep.
destruct Sep as((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &CR) &Owned&_).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(proj1(proj2(proj1 Xs)))as(base&cap&top&_&_&Top&TR&_).
assert(LayoutTick:Layout start kb(dec_clock x))by exact(YjF start x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx).
pose proof Joint as Joint0.
pose proof(proj1(proj1 Bank))as Ev0.
assert(e0=ev)by(change(YE x ev)in Ev;unfold YE in Ev,Ev0;rewrite Ev in Ev0;now injection Ev0).
subst e0.
destruct Joint as(Ix& (child&rec0&aa&ak&Fr' &Lo&Sep' & (E' &R' &_) &Linked) &_).
assert(child=ev)by(unfold YE in E',Ev;rewrite Ev in E';now injection E').
subst child.
set(Fail:=fun pre=>~YD2(dec_clock x)pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
assert(Reject:forall pre,YsJ pre y ev ->Fail pre).
{ intros pre Tail Ok;apply Bad.
exact(YgQo(dec_clock x)pre ev bs pl rows n bo arr tx log buf address msg fence first lo start y root stack rec tail l kb Before After Nest Xs(CR ev rec tail(conj Ev(conj Cur Spill)))LayoutTick Old Tail Ok).
}
assert(Catch:forall pre t z v exn,YsJ pre t ev ->mapped t ->Yl z=Yl t ->FLOOKUP(locals z)(strlit "err")=Some exn ->evaluate(YwF,z)=(None,v) ->Yl y=Yl v ->Fail pre).
{ intros pre t z v exn Rt Mt Z Err CallErr Y Ok;apply Bad.
exact(YgQn(dec_clock x)pre ev bs pl rows n bo arr tx log buf address msg fence first lo start y root stack rec tail l kb Before After Nest Xs(CR ev rec tail(conj Ev(conj Cur Spill)))LayoutTick Old(YgqU(dec_clock x)pre t y ev bs pl rows n bo arr tx log buf address msg fence first lo Before After Rt(YgqT(dec_clock x)t y z v ev bs pl rows n bo arr tx log buf address msg fence first lo exn Before After Mt Z Err CallErr Y))Ok).
}
pose proof(proj1 Linked)as(hp&_&_&_&_&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(reached_trans _ _ _ _ _ _ Path(Yck head x Trace))as SysLoop.
pose proof(reached_child _ _ _ _ _ _ SysLoop(while_body_run _ _ _ w Guard Pos Cl))as SysIter.
split;[exact ReadyAtLoss|].
split.
{ intro Kind.
set(en:=Ybg(YaX(dec_clock x))pc)in*.
unfold w2w in Fetch;rewrite Kind in Fetch.
pose proof(reached_trans _ _ _ _ _ _ SysIter LocalSite)as Sub.
assert(Bal:Ycj en root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak en).
{ apply(Ygr en(dec_clock x)en root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak eq_refl).
exact(conj Nest(conj(conj Xs(conj(CR ev rec tail(conj Ev(conj Cur Spill)))(fun _ _=>eq_refl))) (conj(conj(proj1(proj1 Xs))Linked)Ix))). }
refine(YgtC en u bs pl rows n bo arr tx log buf address msg fence first lo kb input ctxt s0 k sys lower D Sys Sub U P Time Sponge(conj(WarmOrd x Gx)TxOrder)Before After(Ywm bs pl rows n bo arr tx log buf address msg fence first lo(dec_clock x)en eq_refl Old) (YjF start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx)root stack ev rec tail l aa ak Bal Fetch Call(Yn6 bs tx msg fence first(dec_clock x)en eq_refl ReadyAtLoss)_).
intro GoodU;exact(Bad(Ywm bs pl rows n bo arr tx log buf address msg fence first lo u y Last GoodU)). }
split.
{ intro Kind.
destruct(Past x Trace On ltac:(lia))as(SepX&BankX&LiveX).
pose proof(YghV bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower x kb D U P Sys SysIter Time Sponge KeyGap Before After Arena Cx SepX BankX LiveX(Orders x Gx)ReadyAtLoss(proj1(proj1(Earlier x Trace ltac:(lia)))))as Setup.
pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ SysIter LocalSite))as BoundSite.
refine(YguE bs pl rows n bo arr tx log buf address msg fence first lo(dec_clock x) (Ybg(YaX(dec_clock x))pc)y(w2n b)input ctxt s0 k kb root stack ev rec tail l sys lower D Sys(reached_trans _ _ _ _ _ _ SysIter LocalSite)U P Time(N.le_trans _ _ _ Time BoundSite)eq_refl Sponge Order KeyGap Mx Before After Nest Xs(CR ev rec tail(conj Ev(conj Cur Spill)))LayoutTick Old Bad _).
exact(Ygtm bs pl rows n bo arr tx log buf address msg fence first lo(dec_clock x) (Ybg(YaX(dec_clock x))pc)u y b pc sys input ctxt s0 k lower kb root stack ev rec tail l D Site Sys SysIter Time eq_refl U P(N.le_trans _ _ _ Time BoundSite)Sponge Order ReadyAtLoss Mx Kind Fetch Call Last Setup LocalSite eq_refl Before After Nest Xs(CR ev rec tail(conj Ev(conj Cur Spill)))LayoutTick Old Bad Shape). }
split.
{ intro Kind;apply Bad.
set(en:=Ybg(YaX(dec_clock x))pc)in*.
unfold w2w in Fetch;rewrite Kind in Fetch.
destruct(Storage x Gx)as(_&_&_&_&_&_&_&_&_&_&AddressBound).
destruct(PopState x Gx)as(cell&dir&floor&packet&stop&Len&Fit&LimitStop&Out&Arr&Low&State).
refine(Ywm bs pl rows n bo arr tx log buf address msg fence first lo u y Last _).
exact(Ygrl input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l D M(Qaw.Yab guestAst _ s0 D)U P Sys(reached_trans _ _ _ _ _ _ SysIter LocalSite)Time Nest(Ygw(dec_clock x)en root stack ev rec tail l Nest eq_refl eq_refl Xs) (Yi3(dec_clock x)en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl(CR ev rec tail(conj Ev(conj Cur Spill)))) (proj1(Yry x en(Credit x Trace On ltac:(lia))eq_refl)) (YpD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl Joint0)SP Nib(Yj3 input ctxt s0 k sys driver head D Sys Path) (ex_intro _ driver Path)PL Before After Out Arr Low KeyGap Kpl Fetch Call(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop(dec_clock x)en eq_refl State) (StableKey _ _(Yck head x Trace))AddressBound ltac:(lia)LimitStop(Yn6 bs tx msg fence first(dec_clock x)en eq_refl ReadyAtLoss) (YjF start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Cx) (Ywm bs pl rows n bo arr tx log buf address msg fence first lo(dec_clock x)en eq_refl Old)). }
split.
{ intro Kind;apply Bad.
set(en:=Ybg(YaX(dec_clock x))pc)in*.
unfold w2w in Fetch;rewrite Kind in Fetch.
destruct(PopState x Gx)as(cell&dir&floor&packet&stop&_&_&_&Out&Arr&Low&State).
refine(Ywm bs pl rows n bo arr tx log buf address msg fence first lo u y Last _).
exact(Ygqq input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l D M(Qaw.Yab guestAst _ s0 D)U P Sys(reached_trans _ _ _ _ _ _ SysIter LocalSite)Time Nest(Ygw(dec_clock x)en root stack ev rec tail l Nest eq_refl eq_refl Xs) (Yi3(dec_clock x)en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl(CR ev rec tail(conj Ev(conj Cur Spill)))) (proj1(Yry x en(Credit x Trace On ltac:(lia))eq_refl)) (YpD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl Joint0)SP Nib(ex_intro _ driver Path)PL Before After ltac:(lia)Arr ltac:(lia)KeyGap Kpl Fetch Call(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop(dec_clock x)en eq_refl State) (StableKey _ _(Yck head x Trace)) (Yn6 bs tx msg fence first(dec_clock x)en eq_refl ReadyAtLoss) (Ywm bs pl rows n bo arr tx log buf address msg fence first lo(dec_clock x)en eq_refl Old) (YjF start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Cx)). }
split.
{ intro Kind;apply Bad.
set(en:=Ybg(YaX(dec_clock x))pc)in*.
unfold w2w in Fetch;rewrite Kind in Fetch.
assert(SameRec:rec0=rec).
{ rewrite Cur in R';now injection R'. }
subst rec0.
refine(Ywm bs pl rows n bo arr tx log buf address msg fence first lo u y Last _).
refine(Ygqi input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb root stack ev rec tail l aa ak D Sys(reached_trans _ _ _ _ _ _ SysIter LocalSite)U P Time Sponge _ Before After(YjF start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Cx)Nest(Ygw(dec_clock x)en root stack ev rec tail l Nest eq_refl eq_refl Xs) (Yi3(dec_clock x)en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl(CR ev rec tail(conj Ev(conj Cur Spill))))Lo(proj2(YkF(dec_clock x)en ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first eq_refl(conj(proj1 Live)Ix))) (proj2(Yhw(dec_clock x)en ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak eq_refl(conj(proj1 Live)Linked)))Fetch Call(Yn6 bs tx msg fence first(dec_clock x)en eq_refl ReadyAtLoss) (Ywm bs pl rows n bo arr tx log buf address msg fence first lo(dec_clock x)en eq_refl Old)).
apply(Yh7(dec_clock x)en tx TxOrder);intros;reflexivity. }
split.
2:{ intro Op.
enough(YguR(dec_clock x) (Ybg(YaX(dec_clock x))pc)y(w2n b))as Paid.
{ exact(YguS(dec_clock x) (Ybg(YaX(dec_clock x))pc)y(w2n b) (proj1(proj2 ReadyAtLoss))(proj1 ReadyAtLoss)Paid). }
pose proof(Ygds(Ybg(YaX(dec_clock x))pc)u y(w2n b)j' ev Fail Op Mx Fetch Call W' Last Reject Catch)as Dispatch.
destruct Dispatch as(h&t&r&Local&Entry&Run&Out&Cases).
exists ev,h,t,r;refine(conj Ev(conj Local(conj Entry(conj Run(conj _ _))))).
- destruct Out as[Val|(ex&z&E&Z&Lz&V)];[now left|right;exists ex,z,u;auto].
- assert(K:Yax(w2n b)=guestFn_op_call \/Yax(w2n b)=guestFn_op_callcode)by(destruct Op as[->| ->];[now left|now right]).
pose proof(YPx(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax(w2n b))ev lower kb D Sys(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ SysIter LocalSite)Local)U P Time Sponge KeyGap After Order LayoutTick)as Safe.
pose proof(YgXw(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo h(w2n b)ev Op Entry Arena(ex_intro _ aa(ex_intro _ ak Linked)) (path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Local))Before After Safe)as Reduce.
pose proof(YgcS(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(w2n b)ev lower D Sys(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ SysIter LocalSite)Local)U P Time Sponge Order Op(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Local))Entry Arena(ex_intro _ aa(ex_intro _ ak Linked))Ix)as Accounts.
pose proof(YgcU(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax(w2n b))ev lower kb D Sys(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ SysIter LocalSite)Local)U P Time Sponge Order Before After LayoutTick)as Get.
pose proof(YgcX(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax(w2n b))ev lower kb D Sys(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ SysIter LocalSite)Local)U P Time Sponge Order Before After LayoutTick)as NoAlive.
assert(Mh:mapped h)by exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Local)).
assert(Eh:YE h ev)by(unfold YE;rewrite(f_equal globals Entry:globals h=globals(dec_clock x));exact Ev).
pose proof(Yghx(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb h(w2n b)ev D Sys(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ SysIter LocalSite)Local)U P Time Sponge Order Before After LayoutTick Op Mh Eh Entry Arena(ex_intro _ aa(ex_intro _ ak Linked)))as Sender.
pose proof(YgqW(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo start h)as Prefix.
assert(F:forall pre r0,evaluate(before_mark Yb4(Yh(Yax(w2n b))),h)=(r0,pre) ->YaZ r0 ->Fail pre ->YgqV(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo h(Yax(w2n b))ev/\ (Ygg(dec_clock x)tx ->YgcT(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo h(Yax(w2n b))ev/\ ~YcD bs tx msg fence first(dec_clock x)ev)).
{ intros pre r0 Exec Flow Lost;split.
2:{ intros Links;enough(YgcT(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo h(Yax(w2n b))ev)as KeyFailure by(split;[exact KeyFailure|intro Key;exact(NoAlive(Sender(conj Ix(conj TxOrder Links))Key KeyFailure))]).
apply Get;apply Accounts;apply Reduce.
refine(YgRR(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo start h pre _ r0 ev root stack rec tail l kb K(reached_trans _ _ _ _ _ _ Site Local)Entry Exec Flow Before After M Buf Arena Mx Nest Xs LayoutTick(ex_intro _ aa(ex_intro _ ak Linked))Safe(conj Ix(conj TxOrder Links))_).
intros(_&_&GoodPre);exact(Lost GoodPre). }
exact(Prefix pre _ r0 ev root stack rec tail l kb K(reached_trans _ _ _ _ _ _ Site Local)Entry Exec Flow Before After M Buf Arena Mx Nest Xs LayoutTick(ex_intro _ aa(ex_intro _ ak Linked))Lost). }
destruct Cases as[(ex&Early&Err)|(target&pre&m&last&Cut&Exec&Data&Pm&Rm&Bind&Exit&Suffix)].
+left;exact(F t _ Early eq_refl Err).
+destruct Suffix as[Err|BadTail];[left;exact(F pre _ Exec Logic.I Err)|].
destruct(classic(Fail pre))as[Lost|Ok];[left;exact(F pre _ Exec Logic.I Lost)|right].
unfold Fail in Ok;apply NNPP in Ok.
enough(YgqX(Yax(w2n b))h t r ev)as Tr.
{ split;[exact Tr|exists pre;refine(conj Exec(conj Ok _))].
pose proof(YgqZ(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo start kb _ h pre t r ev LayoutTick Exec Ok Tr)as Missing.
pose proof(Ygqc(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k lower _ u kb _ h pre t r ev D U P Site Call ltac:(lia)Local K Mh Fr Eh LayoutTick Exec Ok Tr)as LostRows.
destruct(YkJ(dec_clock x)ev rec 112 Fr Gap(proj1 Xs)eq_refl)as(K0&Hand&Unt&Lev&Cell).
assert(Cls:YeN ev rec(ev+n2w 112)%w).
{ refine(conj K0(conj Unt(conj Lev _)));split;intro Eq;apply Qa6.Ydy in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
pose proof(proj1(proj1 Ok rec _ Fr Gap Cls Hand Cell))as Pass.
split;[exact Missing|intros Links Key];apply NoAlive;apply(Sender(conj Ix(conj TxOrder Links))Key);apply Get;apply Accounts;apply Reduce.
refine(YgRR(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo start h pre _ None ev root stack rec tail l kb K(reached_trans _ _ _ _ _ _ Site Local)Entry Exec Logic.I Before After M Buf Arena Mx Nest Xs LayoutTick(ex_intro _ aa(ex_intro _ ak Linked))Safe _ _).
- exact(conj Ix(conj TxOrder Links)).
- intros(((Look&_) &Ord&Lk) &Saved&_);apply LostRows.
exact(conj Look(conj Ord(conj Lk(Y1z(dec_clock x)h pre ev bs pl rows n bo arr tx log buf msg fence first Fr Entry(conj Ix(conj TxOrder Links))Key Saved Pass)))). }
refine(YgqY input ctxt s0 k lower _ u _ h t r ev D U P Site Call ltac:(lia)K Mh Eh Local _ _).
*destruct Out as[(val&Vr&EndFrame)|(ex&z&Err&_)];[left|right;now exists ex].
exists val;exact(conj Vr(YgLK y t(f_equal(@Yx _)EndFrame)Shape)).
*exists target,pre,m,last;exact(conj Cut(conj Exec(conj Data(conj Pm(conj Rm(conj Bind(conj Exit(or_intror BadTail)))))))). }
enough(~(w2n b=244 \/w2n b=250))by tauto;intro Kind.
enough(YgQi start(Ybg(YaX(dec_clock x))pc)y(w2n b) (fun pre ev=>~YD2(dec_clock x)pre ev bs pl rows n bo arr tx log buf address msg fence first lo))as Loss.
{
apply(YgaO input ctxt s0 k sys(dec_clock x) (Ybg(YaX(dec_clock x))pc) (w2n b)lower bs pl rows n bo arr tx log buf address msg fence first lo D Sys(reached_trans _ _ _ _ _ _ SysIter LocalSite)U P Time Sponge Order Arena Joint0).
apply(YgaL(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys(Ybg(YaX(dec_clock x))pc) (w2n b)lower kb D Sys(reached_trans _ _ _ _ _ _ SysIter LocalSite)U P Time Sponge KeyGap After Order LayoutTick).
apply(YgRJ(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo start(Ybg(YaX(dec_clock x))pc) (w2n b)Mx Before After).
exact(YgR4(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo start(Ybg(YaX(dec_clock x))pc)y(w2n b)ev root stack rec tail l kb Before After M Buf Arena Mx eq_refl Nest Xs LayoutTick(ex_intro _ aa(ex_intro _ ak Linked))Loss). }
refine(YgQj input ctxt s0 k(Ybg(YaX(dec_clock x))pc)u y(w2n b)j' ev rec lower(fun pre e=>~YD2(dec_clock x)pre e bs pl rows n bo arr tx log buf address msg fence first lo)D U P ltac:(lia)Ev Fr Gap(ex_intro _ top(conj Top TR))Kind Site Mx Fetch Call W' Last Shape Reject Catch).
Qed.
End LogCases.
End Qbm6.
Module Qbm7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbY3 QnS Qbm6 QbWc QbWZ Qnf QcM Qat FrameIterationWork Qa5 Qcs Qn2 Qbr QaR QQ Qbd Qac QN.
Import Qbfw.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Section LogCases.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 HostMemory.HostMemory=>YfW x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YBB(start x:S):Prop:=YfY start bs pl rows n bo arr tx log buf address msg fence first lo x/\ YbX start x/\ Yfh bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x).
Definition Yguh(start head:S)cut(C G:S->Prop):Prop:=exists x y,Qbr.driver_prefix head x/\Yan Yaq x=true/\ evaluate(YR,dec_clock x)=(None,y) /\Yan Yaq y=true/\ cut<=clock y/\C x/\G x/\C y/\G y/\YIx y/\Good(dec_clock x) /\~Good y/\ YBB start x/\YBB start y/\YeW bs tx msg fence first x/\YgOm(dec_clock x)y.
Lemma Ygui start head cut lower C G:mapped head ->lower<cut ->YAZ start head bs pl rows n bo arr tx log buf address msg fence first lo lower ->Ygue bs pl rows n bo arr tx log buf address msg fence first lo head cut C G ->Yguh start head cut C G.
Proof.
intros M Bound Prior(x&y&j&Trace&On&Iter&Next&End&Cx&Gx&Cy&Gy&Shape&Old&Bad&Work&Clean&Ready).
pose proof(evaluate_clock _ _ _ _ Iter)as Le;change(clock y<=clock x-1)in Le.
pose proof(path_mapped _ _ _ _ M(Yck head x Trace))as Mx.
exists x,y;do 12(split;[assumption|]).
split;[exact(Prior x Trace On ltac:(lia))|].
split;[exact(Prior y(Qbr.prefix_next head x y Trace On Iter)Next ltac:(lia))|].
split;[exact Ready|].
exact(continuing_cleanup(dec_clock x)y j Mx Iter Next Clean).
Qed.
End LogCases.
End Qbm7.
Module Qbm8.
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
Import QcC QbOZ QbWX Qt4 QZ Qaa Qao QfI QaG QP5 Qab QeK QN Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YKe(x:S)parent msg:Prop:=YgKr x parent msg \/exists l,Yj x parent 88=panSem.Word l/\Yj x l 16=panSem.Word(n2w 1).
Lemma Yguj(x en u:S)parent previous msg:YkO x en ->Yl u=Yl(YfL en parent previous) -> (exists ws item,Yaz x ws item/\Yaz en ws item) ->YE u parent ->YH parent ->YcC u parent previous -> (YgKr u parent msg \/ ~Yfyb u) ->YKe x parent msg.
Proof.
intros(Keep&_)Frame(ws&item&Old&New)Active(Floor&Roof&_) (tab&k&n&o&cap&size&stride&Tab&_& (A&B&C&D&E) & (l&data&count&max&L&_&_&Room&_) &Lower&Above&_)Bad.
specialize(Above l L).
change(w2n parent+280<=2965299200)in Roof.
assert(High:forall p i,scratchStart<=w2n p ->w2n p+i<=w2n parent+280 ->Yj u p i=Yj x p i).
{ intros p i H Bound;unfold Yj;rewrite(f_equal(@memory _ _)Frame:memory u=memory en).
apply Keep;change(w2n Yy)with scratchStart;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Slot:Yj x parent 88=panSem.Word l)by(rewrite<-High by lia;exact L).
destruct Bad as[(w&q&b&len&c&j&Live&Alloc&Rest)|Tiny].
- left;pose proof(YgKq en en u parent previous ws item w q eq_refl Frame New Live)as Eq;subst q.
exists ws,item,b,len,c,j;split;[exact Old|split;[|exact Rest]].
destruct Alloc as[T|(l' &z&P&Data&Cap&Small&Heap& ->)].
+left;refine(YC2 x u parent tab b len(eq_trans(eq_sym(High parent 136 ltac:(lia)ltac:(lia)))Tab)_ _ T).
*apply(High parent 136);lia.
*intros i Ii;apply(High tab i);destruct Ii as[<-|[<-|[<-|[<-|[]]]]];lia.
+rewrite L in P;injection P as<-.
right;exists l,z;rewrite<-High by lia;rewrite<-High by lia;rewrite<-High by lia;auto 8.
- right;exists l;split;[exact Slot|].
rewrite<-High by lia;apply NNPP;intro Wide;apply Tiny.
intros e Ev g d P Data;unfold YE in Active,Ev;rewrite Active in Ev;injection Ev as<-.
rewrite L in P;injection P as<-;exact Wide.
Qed.
End Qbm8.
Module Qbm9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import QbWm QbY5 Qbbj Qab Qa3 QfP Qg3 Qb8 Qbr FrameIterationWork QaR Qa5.
Open Scope N_scope.
Local Opaque evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbbk Qbm8.
Definition YxN(x:S)msg:Prop:=forall rec parent,Yyi x rec parent ->~YKe x parent msg.
Lemma Yguk head n msg:YAa 1 head=Some n ->YxN(Yc8 head)msg.
Proof.
intros Meter rec p(ev&top&tail& (A&B&Ch) &Edge).
destruct(YdXn head n Meter)as(e&r&E&R&Tag).
change(FLOOKUP(globals head)(strlit "ev")=Some(ValWord ev))in A.
change(FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord top))in B.
rewrite E in A;injection A as<-;rewrite R in B;injection B as<-.
pose proof(Ymq _ e r _ Ch _(spill_root(Yc8 head)e r Tag))as Eq.
injection Eq as ->;exfalso;exact Edge.
Qed.
  Definition Ygul head msg(cut:N) (Valid:S->Prop):Prop:=exists a b r p,Qbr.driver_prefix head a/\Yan Yaq a=true/\ evaluate(YR,dec_clock a)=(None,b) /\Yan Yaq b=true/\ cut<clock b/\Valid a/\Valid b/\YxN a msg/\Yyi b r p/\YKe b p msg.
Lemma Ygum head msg cut(Valid:S->Prop)n:YAa 1 head=Some n -> (forall x,Qbr.driver_prefix head x ->Yan Yaq x=true ->cut<clock x ->Valid x) ->forall x,Qbr.driver_prefix head x ->Yan Yaq x=true ->cut<clock x -> ~YxN x msg ->Ygul head msg cut Valid.
Proof.
intros Meter Prior x Trace;induction Trace as[|a b P IH On Iter];intros Next After Bad.
- exfalso;exact(Bad(Yguk head n msg Meter)).
- pose proof(evaluate_clock _ _ _ _ Iter)as Le;change(clock b<=clock a-1)in Le.
destruct(classic(YxN a msg))as[Clear|Lost].
+assert(Fail:exists r p,Yyi b r p/\YKe b p msg).
{ apply NNPP;intro None;apply Bad;intros r p Edge Loss;apply None;exists r,p;auto. }
destruct Fail as(r&p&Edge&Loss).
exists a,b,r,p;refine(conj P(conj On(conj Iter(conj Next(conj After(conj _(conj _(conj Clear(conj Edge Loss))))))))).
*exact(Prior a P On ltac:(lia)).
*exact(Prior b(Qbr.prefix_next head a b P On Iter)Next After).
+exact(IH On ltac:(lia)Lost).
Qed.
End Qbm9.
Module QbmA.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import QnD QdU Qbbk Qbbl QbdV QZ Qaa QfI QbR QaP QbF Qab Qa3 Qru.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcC QbTj QbOJ QeK Qau Qae Qbk9 Qbfv Qbm9 Qbm8 QbRv.
Theorem Ygun(s t:S)ev top tail root stack r p bs pl tx msg fence first hp ws item next:YaI s ev top tail ->nested_frames root stack((ev,top)::tail) ->Yzu s tail ->List.In(r,p)(saved_pairs top tail) ->YpO s t ev ->Ycx s bs tx msg fence first((ev,top)::tail) ->YVK bs tx msg fence first s ->YxN s msg ->Yn s hp ->Yaz s ws item ->Yk9 pl bs msg item ->cache_carry hp item next ->Yaz t ws next -> ~YKe t p msg.
Proof.
intros Cs N Full Edge Hi C Old Clear Ptr Live Loc Carry New.
assert(Park:Yyi s r p)by(exists ev,top,tail;auto).
destruct(Old r p Park)as((_&_&Log) &_).
destruct(YgWF root stack ev top tail r p N Edge)as(prev&I&Fit&Bound&Pos).
destruct(Ymt _ _ _ _ _ N p prev I)as(Gap&Fr).
pose proof(Full p prev I)as Pk.
assert(Single:Ycx s bs tx msg fence first[(p,prev)]).
{ destruct C as(owns&T&R);exists owns;split;[exact T|].
intros q v[Eq|[]];injection Eq as<- <-;apply R with(r:=prev);now right. }
intros[Bad|(l&L&Tiny)].
- refine(Ygqk s t bs pl tx msg fence first p prev[]hp ws item next Ptr Single Log Live Loc _ Carry New(Y3U s t ev p prev Hi Fr Gap Pk)Bad).
intro Fail;exact(Clear r p Park(or_introl Fail)).
- destruct Pk as(tab&k&n&o&cap&size&stride&Tab&_& (A&B&D&E&F) & (v&data&count&max&V&_&_&Room&_) &Lower&Above&_).
specialize(Above v V).
pose proof Fr as(_&Roof&_);change(w2n p+280<=2965299200)in Roof.
assert(High:forall q i,w2n prev<=w2n q ->w2n q+i<=w2n p+280 ->Yj t q i=Yj s q i).
{ intros q i H End;unfold Yj;apply Hi;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite High in L by lia;rewrite V in L;injection L as<-.
rewrite High in Tiny by lia;apply(Clear r p Park);right;exists v;auto.
Qed.
Import Q3U QaG.
Definition cache_step(s t:S)pl bs msg:Prop:=exists hp ws item next,Yn s hp/\Yaz s ws item/\Yk9 pl bs msg item/\ cache_carry hp item next/\Yaz t ws next.
Definition YYS(s t:S)pl bs msg r p:Prop:= ~Yyi s r p \/ (exists ev,YE s ev/\~YpO s t ev) \/ ~cache_step s t pl bs msg.
Theorem Yguo(start s t:S)r p bs pl tx msg fence first:Yv6 start s bs tx msg fence first ->YVK bs tx msg fence first s ->YxN s msg ->YKe t p msg ->YYS s t pl bs msg r p.
Proof.
intros(((e&top&stack0&root&stack& ((Act&Cur&_) &_) &N&Spill&_) &Full) &Chain)Read Clear Loss.
destruct(classic(Yyi s r p))as[(ev&rec&tail&Cs&Edge)|No];[right|now left].
destruct(classic(YpO s t e))as[Hi|Bad];[right|left;exists e;auto].
intros(hp&ws&item&next&Ptr&Live&Loc&Carry&New).
pose proof Cs as(A&B&Ch);unfold YE in Act;rewrite Act in A;injection A as<-.
rewrite Cur in B;injection B as<-.
pose proof(Ymq s e top _ Spill _ Ch)as Eq;injection Eq as ->.
destruct(Full e top tail Cs)as((_&_& (_&Tf&_) &_) &_).
exact(Ygun s t e top tail root stack r p bs pl tx msg fence first hp ws item next Cs N Tf Edge Hi(Chain e top tail Cs)Read Clear Ptr Live Loc Carry New Loss).
Qed.
End QbmA.
Module QbmB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaC QkO QeR Qbf Qlt QbYq QC9 QbNm QtI QPE QbNk QFt QbIR QbbH Qbh1 QbNj QbIU QbOE QbIT Qat QZ QT Q70 Qa2 QDr Qvk Qaa Qao QFv Qhq QaE QaU QfJ QqW QQ Qa9 Qy6 QfH QxQ Qac QbC QdH Qj6 QJ Qaj QfU Qbh0 Qb5T QY QnA QaQ QN Qar Qyv SiteTracker QG QKH QkI Qay Qbx Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Ygup {F}(start h t:state 64 F)bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ev rec kb r addr:let builder:=BuilderKeyBuffer buf in let Q:=fun x=>YbK x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in mapped start ->reached QG.entry_call start(Yh guestFn_op_tstore)h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YCD ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+32<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals h)sk_key=Some(ValWord(YD bs)) ->Yal bs tx -> (forall tab,Yj h tx 64=Word tab ->w2n log+YP<=w2n tab) ->scratchStart<=w2n rec ->YeN ev rec addr ->cellP h ev rec addr(memory h addr) ->Q h ->evaluate(Yh guestFn_op_tstore,h)=(r,t) ->Yah r ->Ylk h t bs tx msg fence first ev rec addr.
Proof.
intros builder Q M0 Site Rh Ev Fr Gap Kb Low Kgap KeyGap After Sk Order Floor Lo Clear Live Rows Run Good.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Rows as(_& (_&_&_& (hp0&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_) &_& (hp&_&_&_&_&_&Max&_&TxEnd&FM&MF&FH&_&_&_&_&_&_&_&Bnd) &_) &_).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Fit:w2n kb+32<=scratchStart)by(change scratchStart with 2952790016;change(w2n Yy)with 2952790016 in Max;lia).
assert(Adr:YA tx 72(tx+n2w 64)%w)by(unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia).
assert(Tx:forall a,Yfxc bs pl rows n bo arr tx log builder fence first kb a ->w2n a+8<=scratchStart)by(intros a(_&_&_&b&len&Rg&Cell);pose proof(Bnd b len Rg);unfold YA in Cell;change scratchStart with 2952790016;change(w2n Yy)with 2952790016 in Max;lia).
set(P:=fun x=>Q x/\Yfk h x bs tx msg fence first/\(forall a,Yfxc bs pl rows n bo arr tx log builder fence first kb a ->memory x a=memory h a) /\cellP x ev rec addr(memory h addr)).
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx E D B(Rx&PairX&Slot&Current).
split;[|split].
2:{ refine(YqH h x y _ _ _ _ _ PairX _).
intros owns Rt;exists owns;split;[|auto].
apply(Yjg x y _ _ _ _ _ owns Rt D B);intros;rewrite ?(f_equal fst E:memory y=memory x), ?(f_equal snd E:globals y=globals x);reflexivity. }
2:{ split;[rewrite(f_equal fst E:memory y=memory x);exact Slot|exact(cellP_data x y ev rec addr _ E Current)]. }
refine(Yzk x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After _ Rx).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;rewrite(f_equal fst E:memory y=memory x);reflexivity. }
assert(Out:P t);[|exact(conj(proj1(proj2 Out))(proj2(proj2(proj2 Out))))].
assert(Id:Yfk h h bs tx msg fence first)by(intros owns Rt;exists owns;auto).
refine(Y2W(Yh guestFn_op_tstore)h P Move YL8 _ M tstore_checked r t(conj Rows(conj Id(conj(fun _ _=>eq_refl)Live)))Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here.
unfold YL8 in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:Yz7 f=true \/f=strlit "charge_gas").
{ unfold YtU in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcP f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply Yt8;intros x b ls rt o z At(Rx&PairX&Slot&Current)En Body Flow.
destruct(YEu _ h x ev rec M Fr site f args Stack Here x b ls rt o z At(conj(proj1(proj1 Current))(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(StackZ&Keys&LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split;[|split].
2:{ refine(YqH h x z _ _ _ _ _ PairX _).
intros owns Rt;exists owns;split;[|auto].
pose proof Rt as(top&_&_&_&Ptr&A&Lim&_).
refine(YtW x z _ _ _ _ _ owns top top Rt _).
constructor;[exact Ptr|unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|].
intros a End;apply LowW;exact(N.le_trans _ _ _ End Lim). }
2:{ split;[intros i Hi;rewrite LowW by exact(Tx i Hi);exact(Slot i Hi)|].
exact(YDv _ h ev rec addr _ M Fr Gap(proj1 Clear)site f args Stack Here x b ls rt o z At Current En Body Flow). }
pose proof Rx as(_& (_&_&_&_&_& (top&_&_&_&Ptr&A&Lim&_) &_) &_).
refine(Yxr x z top top bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Rx _ _ Before After).
+constructor;[exact Ptr|unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|].
intros a End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+intros key In;destruct En as(vs&_&Lookup&_).
pose proof(path_mapped _ _ _ _ M At)as Mx;rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(YbL key 7 f((proj1(forallb_forall _ _))Check f(YCi f Stack))vs b ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body).
- intros x b ls rt o z At W(vs&A&Lk&_)Body Flow.
pose proof(Yda _ _ _ _(proj1 M)At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(Move x z(path_mapped _ _ _ _ M(Yaa _ _ _ _ At)) (Yb2 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x))z o C Body)D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx&PairX&Slot&Current)En Body Flow.
destruct(Yxa guestFn_op_tstore h x z site args b ls rt o kb ltac:(unfold YGv;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split;[exact(Y7o x z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L kb Low Kgap Before After G D B Words Rx)|split].
+refine(YqH h x z _ _ _ _ _ PairX _).
pose proof Rx as(_& (_&_&_&_&_&RM&_) &_).
intros extra Rt.
set(owns:=fun b len=>extra b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:YZ x bs tx msg fence first owns)by exact(Yrg x bs tx msg fence first extra _ Rt RM).
exists owns;split;[|intros;now left].
pose proof RO as(top&_&_&_&Ptr&A&Lim&_).
refine(Ygkx x z bs tx msg fence first top top owns kb 32 RO Ptr _ A(conj(N.le_refl _)Lim) (or_intror Kgap)ltac:(lia)_ _ _ D B Words).
*unfold Yn;now rewrite G.
*exists(n2w 88),(w2n bs+80-88);split;[right;left;left;unfold Ybz;right;right;right;right;right;split;reflexivity|change(w2n(n2w 88:word 64))with 88;lia].
*now rewrite G.
*now rewrite G.
+split.
*intros i Hi;rewrite Words by exact(proj1 Hi);exact(Slot i Hi).
*assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a)by(intros;apply Words;right;lia).
exact(YPp x z ev rec addr _ Fr Gap(proj1(proj2(proj2 Clear)))Current(YKD x z ev rec Fr Gap ltac:(intros;now rewrite G)High(proj1 Current))High).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx&PairX&Slot&Current)En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(YeVI h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt M Rh Ev Fr Kb Fit64 At Here En)as(_&_&G).
pose proof(Yda _ _ _ _(proj1 M)At)as C.
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a).
{ intros a A;exact(YfgH h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow a ltac:(lia)). }
pose proof(YPp x z ev rec addr _ Fr Gap(proj1(proj2(proj2 Clear)))Current(YKD x z ev rec Fr Gap(YfgD x z args b ls rt o C En Body)High(proj1 Current))High)as End.
assert(Quiet:YeV(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(YcN _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(ret& ->).
pose proof(Qyv.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _ C En YeVJ)as ->.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Site(Yaa _ _ _ _ At))as Hit.
destruct(Yfvy start en z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ret M0(reached_child _ _ _ _ _ _ Hit(Qj6.call_child _ _ _ _ _ _ _ Here En))Order KeyGap After ltac:(rewrite G;exact Sk) (fun tab F0=>Floor tab(eq_trans(eq_sym(Slot(tx+n2w 64)%w(Yfxd bs pl rows n bo arr tx log builder fence first kb _ Kgap Before KeyGap After TxEnd(or_introl Adr))))F0))So(YcW x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx)Body)as(Rz&PairEn&Keep).
split;[exact Rz|split].
+refine(YqH h x z _ _ _ _ _ PairX _).
refine(YqH x en z _ _ _ _ _ _ _).
{ intros owns Rt;exists owns;split;[exact(YTu x en _ _ _ _ _ owns eq_refl Rt)|auto]. }
exact(Ygky start en z bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret M0(reached_child _ _ _ _ _ _ Hit(Qj6.call_child _ _ _ _ _ _ _ Here En))Order KeyGap After ltac:(rewrite G;exact Sk)So(YcW x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx)Body).
+split;[|exact End].
intros i Hi;pose proof Hi as(_&KeyAway&Away&b0&len&Rg&Cell).
exact(eq_trans(Keep b0 len i Rg Cell Away KeyAway)(Slot i Hi)).
Qed.
End QbmB.
Module QbmC.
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
Import Qlt Q9p QhU QcC QFe QZY Qjn QC9 Qhb Qyx QbNG QFt QC8 QbVb QbOE QbmB Qat QZ QT Qag QU QZy QfX Qd3 QSb QJ8 Qayy Qayx QDr QI6 Qvk QaF Qao Qaz0 QyX QaE QaxP QaU QfJ QQ Qbd QxQ Qac Qai QaA Qcp Qaf Qc0 QJ Qab Qaj QrL QgM QY QaxO QN QJV Qds QG Qap QaT Qf0 Qae QdS.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Theorem Yguq input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Ya6 s ev rec ->Yb6 s tx ->FLOOKUP(globals s)Yeo=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->eval s Yar=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) ->YeN ev rec addr ->Ye3 ev rec addr ->cellP s ev rec addr(memory s addr) -> (exists w q,Yaz s w q/\Yaz t w q) /\ Yfk s t bs tx msg fence first/\memory t addr=memory s addr.
Proof.
intros D start main builder M Base Sys Path Time U P After Fr Gap Lo Live Fields K0s Kpl PL(ws&cache&items&Work&PW&Placed&Loc&Prefix&Sep&Rows)Fetch Call Clear Hand Cell.
assert(Floor:forall tab,Yj s tx 64=Word tab ->w2n log+YP<=w2n tab).
{ intros tab Slot;pose proof(Fields(Build_record_table 64 52 56 8)tab ltac:(cbn;auto 10)Slot);lia. }
pose proof Rows as(_& (_&_&_& (_&_&_&_&_&_& (_&_&_&_&_&_&Journal&_) &_) &_&R&_) &_).
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof R as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_&_&_&_&_&Bnd).
pose proof(YfN input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YId input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
destruct(YeVj input ctxt s0 k sys lower D Sys Time U P)as(key&log0&bo0&KeyGap&_&_&Globals).
destruct(Globals _ _ Path)as(J&Cap&Sk).
rewrite Journal in J;injection J as<-.
destruct(All _ _ Path)as(_&K0);rewrite K0 in Sk;injection Sk as<-.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Fresh:reached QG.entry_call start Qc0.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YGg;constructor]. }
destruct(YHQ start sys Qc0.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yeo=Some(ValWord kb0)).
{ rewrite(proj2(Yaj _ _ Stable _ _ _ _(YJ _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
rewrite K0s in Key;injection Key as<-;rename K0s into Key.
destruct(YLx input ctxt s0 k s D Site)as(bs' &kb' &_&B&K&Hi).
rewrite Bs in B;injection B as<-;rewrite Key in K;injection K as<-.
assert(Low88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
split.
{ exists ws,cache;split;[exact(proj1 Prefix)|].
set(Post:=Ych t ws bs/\YbQ t ws cache kb bs pl rows n bo arr tx log builder msg fence first).
set(Q:=fun x:state 64 HostMemory.HostMemory=>memaddrs t=memaddrs x ->be t=be x -> (forall name,List.In name YmO ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) -> (forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->Post).
assert(KeepQ:forall x y,YU6 x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y Frame W H Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];destruct Frame as[Eq|(_&D' &B' &K' &_)];try assumption.
- exact(f_equal(@memaddrs 64 _)Eq).
- exact(f_equal(@be 64 _)Eq).
- now rewrite(f_equal(@globals 64 _)Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:YbK t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items/\Q t/\Ya6 t ev rec).
2:{ destruct Result as(_&Qt&_);exact(proj1(proj2(Qt eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl)))). }
refine(Yfuv Q KeepQ main sys s t ev rec 93 bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ltac:(cbn;auto 9)Path Fetch(path_mapped _ _ _ _ M Site)Fr Gap Lo Before After _ Call).
intros h y r Hit Eq Body Good.
pose proof(YcW s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as H.
pose proof H as(_& (_&_&_&_&_&Rh&_) &_).
pose proof(YRw h bs pl rows n bo arr tx log builder msg fence first kb Low88 Hi)as Apart.
pose proof(YRy h bs pl rows n bo arr tx log builder msg fence first ev kb(YRx h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
pose proof(YiC s h ev rec(f_equal(@Yx _)Eq)Live)as Stack.
pose proof(f_equal(@globals 64 _)Eq:globals h=globals s)as G.
assert(F:forall tab,Yj h tx 64=Word tab ->w2n log+YP<=w2n tab).
{ unfold Yj;rewrite(f_equal(@memory 64 _)Eq:memory h=memory s);exact Floor. }
destruct(Yfxe start h y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ev rec kb r M(reached_trans _ _ _ _ _ _ Sys Hit)Ready(proj1 Stack)Fr Gap ltac:(rewrite G;exact Key)Low88 ltac:(lia)KeyGap After ltac:(rewrite G;exact K0)Order F Stack H Body Good)as(Ry&Py&Saved&St).
split;[exact Ry|split;[|exact St]].
destruct(YgJD start h y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ev rec kb r ws cache ltac:(lia)ltac:(lia)Sep(conj(YoJ s h ws bs Eq Placed) (YcT s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix))M(reached_trans _ _ _ _ _ _ Sys Hit)Ready(proj1 Stack)Fr Gap ltac:(rewrite G;exact Key)Low88 ltac:(lia)KeyGap After ltac:(rewrite G;exact K0)Order F Stack H Body Good)as(Py0&Cy).
intros Dm Byte Keys Words.
assert(Ws:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals y)(strlit "ws")).
{ rewrite(Yap _ _(proj1 ws_pointer_after_init) (Yz,s)(proj1 Ms)eq_refl _ _ Call).
pose proof(proj1 Prefix)as(_&_&_&_&_&Ws&_).
pose proof(proj1 Cy)as(_&_&_&_&_&Wy&_).
exact(eq_trans Ws(eq_sym Wy)). }
split.
- apply(Yhn y t ws bs cache kb pl rows n bo arr tx log builder msg fence first Cy Py0).
intros;apply Words;assert(LimHp:w2n hp<=scratchStart)by exact Top;lia.
- exact(YyK ws cache kb bs pl rows n bo arr tx log builder msg fence first y t Keys Ws Dm Byte Words Cy).
}
set(op:=93).
rename Key into Kbuf.
assert(Byte:List.In op YB2)by(unfold op;cbn;auto 9).
set(en:=YaY s(n2w op)).
pose proof(Yix _ sys s t _(proj1 Ms)Path Fetch Call)as Dispatch.
assert(BodyCell:forall h y r,reached main sys(Yh(YuK op))h ->Yl h=Yl s ->evaluate(Yh(YuK op),h)=(r,y) ->Yah r ->Ylk s y bs tx msg fence first ev rec addr).
{
intros h y r Hit Eq Body Good.
change(reached main sys(Yh guestFn_op_tstore)h)in Hit.
change(evaluate(Yh guestFn_op_tstore,h)=(r,y))in Body.
pose proof(YcW s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as H.
pose proof H as(_& (_&_&_&_&_&Rh&_) &_).
pose proof(YRw h bs pl rows n bo arr tx log builder msg fence first kb Low88 Hi)as Apart.
pose proof(YRy h bs pl rows n bo arr tx log builder msg fence first ev kb(YRx h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
pose proof(YiC s h ev rec(f_equal(@Yx _)Eq)Live)as Stack.
pose proof(f_equal(@globals 64 _)Eq:globals h=globals s)as G.
assert(F:forall tab,Yj h tx 64=Word tab ->w2n log+YP<=w2n tab).
{ unfold Yj;rewrite(f_equal(@memory 64 _)Eq:memory h=memory s);exact Floor. }
assert(Mem:memory h=memory s)by exact(f_equal(@memory 64 _)Eq).
assert(Ch:cellP h ev rec addr(memory h addr))by(rewrite Mem;exact(cellP_data s h ev rec addr _(f_equal(@Yx _)Eq)Cell)).
destruct(Ygup start h y bs pl rows n bo arr tx first log(n2w 0)address buf msg fence first lo items ev rec kb r addr M(reached_trans _ _ _ _ _ _ Sys Hit)Ready(proj1 Stack)Fr Gap ltac:(rewrite G;exact Kbuf)Low88 ltac:(lia)KeyGap After ltac:(rewrite G;exact K0)Order F Lo Clear Ch H Body Good)as(Reg&Cy).
split;[|now rewrite Mem in Cy].
refine(YqH s h y _ _ _ _ _(Yvk s s h _ _ _ _ _ Eq _)Reg).
intros owns Q;exists owns;auto. }
clear - en op main BodyCell Ms Dispatch Fetch Call Byte Fr Gap Lo Hand.
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->Ylk s z bs tx msg fence first ev rec addr).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YAG main sys en z op _ _ ret(YGT op Byte)(YGS op Byte)(proj1 Ms)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(watch_frame s y z _ _ _ _ _ _ _ _ Fin(BodyCell h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YAF main sys en z op _ _ exn(YGT op Byte)(YGS op Byte)(proj1 Ms)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exact(watch_frame s y z _ _ _ _ _ _ _ _ Fin(BodyCell h y _ Visit Eq Eval eq_refl)). }
destruct(YaD YF Yz s)as(kk&W).
destruct(YgS s t(n2w op)kk(proj1 Ms)Fetch Call W)as(z&j&WorkDispatch& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Action z _ Run Logic.I)as(Reg&_&_&Keep).
split;[exact(Yvk s z(set_locals(locals s)z)_ _ _ _ _ eq_refl Reg)|exact Keep].
- destruct(Action z _ Run eq_refl)as(Reg&Lz&_&Az);pose proof(YI _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yh5 caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YoS entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
split.
+refine(Yvk s u t _ _ _ _ _ End _).
refine(YqH s z u _ _ _ _ _ Reg _).
destruct(Yup entry u ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Body)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
intros owns O;exists owns;split;[|auto].
pose proof O as(hp&_&_&_&Hp&Al&Max&_).
refine(YtW z u _ _ _ _ _ owns hp hp O _).
constructor;[exact Hp|unfold Yn;rewrite Keys by(apply in_or_app;left;cbn;tauto);exact Hp|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;apply in_or_app;left;cbn;tauto|apply Keys;apply in_or_app;left;cbn;tauto|exact Dom|exact Be|].
intros loc EndA;apply Words;change(w2n hp<=scratchStart)in Max;lia.
+rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 addr Hand);exact Az.
Qed.
End QbmC.
Module QbmD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qbdd Qlt QbWB QcC QLn Q3h QC9 Qbkl QblH Qb8T QbWa Qfk QbiY QbWZ Qbbt QeD Qy7 QbRx Qnf QbYc QbWP QbiF QbiL Qbfw Qbk7 Qbie QbgW Qbis Qbig Qbip Qbdi Qbik Qbh4 Qbbp Qbii Qbh2 QbbF Qbh7 QC8 QbWV QbmA QbmC QcM Qat QZ QT Qaw QZy Qd3 Qgi QlQ Qd5 Qan Qcq QaF Qaa FrameIterationWork QbU QaG Qah QyX QaE Qn2 QfJ QsP QQ Qbd Qwk Qac Qai QJ Qab QY QN QG Qay QdS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Import Parameters SourceSemantics.
Lemma Ygur(x t:S)j pl bs msg(R:S->word 8->Prop)(test:N->Prop):let s:=dec_clock x in ~cache_step x t pl bs msg ->YrY s t j R -> (forall en u op,Yl en=Yl s ->clock en<=clock s ->reached YR s Yz en ->R en op ->test(w2n op) ->eval en Yar=Some(ValWord(w2w op)) ->evaluate(Yz,en)=(None,u) ->cache_step en u pl bs msg) ->YrY s t j(fun en op=>R en op/\~test(w2n op)).
Proof.
intros s Bad[Finish|(pc&op&u&Pc&Fetch&Site&Call&End&Other)]Step;[now left|right].
set(en:=Ybg(YaX s)pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Test;apply Bad;change(cache_step x(Yl t)pl bs msg);rewrite End.
exact(Step en u op eq_refl(N.le_refl _)Site Other Test Fetch Call).
Qed.
Theorem Ygus input ctxt s0 k sys s t op lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in((op=49 \/op=63 \/op=59) \/ (op=60/\Yem s)) ->reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YD bs)+64<=w2n log ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->cache_step s t pl bs msg.
Proof.
intros D start main builder Kind Root Site U P Time Floor Before After KeyGap(((B&Xs) &Chain) &_) (Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf) (ws&item&items&Work&_&Placed&Loc&Prefix&_&Rows)Fetch Call.
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
pose proof(proj1 Se)as Ee.
unfold YE in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfN input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
assert(Both:Qd5.xinv ev rec tail l t/\Yd9 s t ev rec/\Yaz t ws item).
{ destruct Kind as[Kind|(-> &Copy)].
- destruct(Ygbe input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak D Kind Root Site U P Time Floor Order N Lo J Ix L Buf Fetch Call)as(((Xt&_&Obs) &_) &_).
destruct(YgKF input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak ws item kb D Kind Root Site U P Time Floor Order N Lo J Ix L Fetch Call Work(conj Placed Prefix))as(_&Ct).
exact(conj Xt(conj Obs(proj1 Ct))).
- destruct(YgDW input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak D Copy Buf Root Site U P Time Floor Order N Lo J Ix L Fetch Call)as(((Xt&_&Obs) &_) &_).
destruct(YgKY input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak ws item kb D Copy Buf Root Site U P Time Floor Order N Lo J Ix L Fetch Call Work(conj Placed Prefix))as(_&Ct).
exact(conj Xt(conj Obs(proj1 Ct))). }
destruct Both as(Xt&Obs&Late).
exists hp,ws,item,item;split;[exact Hp|split;[exact(proj1 Prefix)|split;[exact Loc|split;[intros Z Away _;exact Away|exact Late]]]].
Qed.
Theorem Ygut input ctxt s0 k sys lower(x t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb j:let s:=dec_clock x in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YD bs)+64<=w2n log ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbX start x ->Yfh bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yli x ->~cache_step x t pl bs msg ->YrY s t j YgoK ->YrY s t j Ygoa.
Proof.
intros s D start main Sys At U P Time Floor Before After Key Sep Bank Live Layout Fuel Bad Pending.
assert(Step:forall en u op,Yl en=Yl s ->clock en<=clock s ->reached YR s Yz en -> ((op=49 \/op=63 \/op=59) \/op=60) ->eval en Yar=Some(ValWord(n2w op)) ->evaluate(Yz,en)=(None,u) ->cache_step en u pl bs msg).
{ intros en u op Eq Clock Site Kind Fetch Call.
assert(Cut:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(Ygus input ctxt s0 k sys en u op lower bs pl rows n bo arr tx log buf address msg fence first lo kb D _ Sys(reached_trans _ _ _ _ _ _ At Site)U P Time Floor Before After Key(YAR start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq(YtZ start x en Eq Cut Bank)Sep) (YpD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live) (YjF start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)Fetch Call).
destruct Kind as[K|K];[now left|right;exact(conj K(proj1(Yry x en Fuel Eq)))]. }
refine(Ygur x t j pl bs msg YgoW(fun v=>v=60)Bad _ _).
- refine(Ygur x t j pl bs msg YgoK(fun v=>v=49 \/v=63 \/v=59)Bad Pending _).
intros en u op Eq Clock Site _ Kind;exact(Step en u(w2n op)Eq Clock Site(or_introl Kind)).
- intros en u op Eq Clock Site _ Kind;exact(Step en u(w2n op)Eq Clock Site(or_intror Kind)).
Qed.
Theorem Yguu input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in Yem s ->reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock sys ->w2n log+YP<=w2n tx ->Yb6 s tx ->FLOOKUP(globals s)Yeo=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->eval s Yar=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) ->cache_step s t pl bs msg.
Proof.
intros D start main builder Copy Root Site U P Cut After Fields Key Kpl PL Layout(((B&Xs) &Chain) &_) (Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf)Fetch Call.
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
pose proof(proj1 Se)as Ee.
unfold YE in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Qaw.Yab guestAst _ s0 D)as Base.
assert(Align:Yh4 s ev rec).
{ split;[exact Live|].
specialize(Copy ev Ev);unfold Yzc in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybs s ev 32)A). }
assert(Watch:forall i,i=72 \/i=80 ->YdL s t ev rec/\Yfk s t bs tx msg fence first/\Yj t rec i=Yj s rec i).
{ intros i Choice;destruct(YA9 ev rec i Fr Gap Choice)as(Unt&Hand).
set(a:=(rec+n2w i)%w).
assert(OffR:w2n a=w2n rec+i)by(apply Yo;pose proof(w2n_lt ev);lia).
assert(Slot:saved_slot ev rec a)by(split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]).
assert(Clear:YUx ev rec a).
{ refine(conj Slot(conj Unt(conj(proj1 Slot)_))).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
split;intro Q;apply(f_equal w2n)in Q;rewrite Yo in Q by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(Ygl0 input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb a D M Base Root Site Cut U P After Fr Gap Lo Align Fields Key Kpl PL Layout Fetch Call Clear Hand(YK2 s ev rec a _ Slot(conj Live eq_refl))). }
destruct(Watch 72(or_introl eq_refl))as((Xt&Obs) &_).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&_).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
destruct(proj1(proj1(proj2 X)))as(tab&keys&nodes&ord&max&size&stride&Name&_).
assert(O:Yep s ev(ev+n2w 88)%w)by(left;exists tab;split;[exact Name|now left]).
destruct(YFq s root stack ev rec tail l hp N X Hp Hi _ O ltac:(rewrite Off by lia;lia))as(Cls&Hand&Unt&Rx&Cell).
assert(Skip:(ev+n2w 88)%w<>(ev+n2w 32)%w/\(ev+n2w 88)%w<>(ev+n2w 40)%w).
{ split;intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia. }
destruct(Yguq input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb _ D M Base Root Site Cut U P After Fr Gap Lo(proj1 Live)Fields Key Kpl PL Layout Fetch Call(conj Cls(conj Unt(conj Rx Skip)))Hand Cell)as((ws&item&Old&Late) &_).
destruct Layout as(w&z&_&_&_&_&Loc& (Cache&_) &_).
destruct(live_cache_unique s ws item w z Old Cache)as(-> & ->).
exists hp,ws,item,item;split;[exact Hp|split;[exact Old|split;[exact Loc|split;[intros Z Away _;exact Away|exact Late]]]].
Qed.
Theorem Yguv input ctxt s0 k sys lower(x t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb j:let s:=dec_clock x in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yb6 s tx ->FLOOKUP(globals s)Yeo=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbX start x ->Yfh bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->Yli x ->~cache_step x t pl bs msg ->YrY s t j Ygoa ->YrY s t j Ygod.
Proof.
intros s D start main Sys At U P Time Before After Fields Key Kpl PL Layout Sep Bank Live Fuel Bad Pending.
refine(Ygur x t j pl bs msg Ygoa(fun v=>v=93)Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Cut:lower<=clock sys).
{ destruct(evaluate(main,sys))as[o fin]eqn:R0;cbn in Time;pose proof(evaluate_clock _ _ _ _ R0);lia. }
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(Yguu input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D(proj1(Yry x en Fuel Eq))Sys(reached_trans _ _ _ _ _ _ At Site)U P Cut After _ _ Kpl PL(YjF start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout) (YAR start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq(YtZ start x en Eq Le Bank)Sep) (YpD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live)Fetch Call).
- change(Yb6(Yl en)tx);rewrite Eq;exact Fields.
- rewrite(f_equal globals Eq:globals en=globals s);exact Key.
Qed.
Theorem Yguw input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yb6 s tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->eval s Yar=Some(ValWord(n2w 71)) ->evaluate(Yz,s)=(None,t) ->YeW bs tx msg fence first s ->cache_step s t pl bs msg.
Proof.
intros D start main builder Root Site U P Time Floor Fields Before After(ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&LiveRows) (((B&Xs) &Chain) &_) (Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &_)Fetch Call Saved.
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
unfold YE in E,Ev;rewrite Ev in E;injection E as Ec;subst c.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfN input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(proj1 Saved ev Ev)as PlaceEv.
destruct PlaceEv as(cm&target&Ptr&Tgt&TK&Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right].
change(w2n hp<=scratchStart)in Hi;lia. }
assert(W:forall a,(YUx ev rec a \/YeN ev rec a) ->Ye3 ev rec a ->cellP s ev rec a(memory s a) ->YfV s t tx msg/\YdL s t ev rec/\Yfk s t bs tx msg fence first/\memory t a=memory s a).
{ intros a Clear Hand Cell;destruct TK as[Sep|Resident].
- split.
+refine(proj2(proj1(YgV8 input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak D Root Site U P Time Floor Order N _ Lo J Ix L Fetch Call _(or_introl eq_refl)))).
exists cm,target;exact(conj Ptr(conj Tgt(conj Sep Place))).
+exact(Ygl3 input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak a D Root Site U P Time Floor Order N Lim Ptr Tgt Sep Lo J Ix L Fetch Call Clear Hand Cell).
- exact(Ygl7 input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak a D Root Site U P Time Floor Order N Lim Ptr Tgt Resident Fields Lo J Ix L Fetch Call Clear Hand Cell). }
destruct(YkJ s ev rec 112 Fr Gap(proj1 X)eq_refl)as(Cls0&Hand0&Unt0&Rx0&Cell0).
assert(Clear0:YeN ev rec(ev+n2w 112)%w).
{ refine(conj Cls0(conj Unt0(conj Rx0 _))).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
split;intro Q;apply(f_equal w2n)in Q;rewrite !Yo in Q by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(W _(or_intror Clear0)Hand0 Cell0)as(_& ((Xt&_) &Obs) &_).
pose proof(proj1(Ygqh input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak first(n2w 0)address lo L0 ws item kb D Root Site U P Time Floor Order Before After N Lim Ptr Tgt TK Fields Lo J Ix L Work Prefix LiveRows Fetch Call))as Ct.
exists hp,ws,item,item;split;[exact Hp|split;[exact(proj1 Prefix)|split;[exact Loc|split;[intros Z Away _;exact Away|exact(proj1 Ct)]]]].
Qed.
Theorem Ygux input ctxt s0 k sys lower(x t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo kb j:let s:=dec_clock x in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yb6 x tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbX start x ->Yfh bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->YeW bs tx msg fence first x ->~cache_step x t pl bs msg ->YrY s t j Ygod ->YrY s t j saved_self_left.
Proof.
intros s D start main Sys At U P Time Floor Fields Before After Layout Sep Bank Live Read Bad Pending.
refine(Ygur x t j pl bs msg Ygod(fun v=>v=71)Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(Yguw input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D Sys(reached_trans _ _ _ _ _ _ At Site)U P Time Floor _ Before After(YjF start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout) (YAR start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq(YtZ start x en Eq Le Bank)Sep) (YpD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live)Fetch Call(Yn6 bs tx msg fence first x en Eq Read)).
change(Yb6(Yl en)tx);rewrite Eq;exact Fields.
Qed.
Theorem Yguy input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yr6 msg tx s ->YfW s bs pl rows n bo arr tx log buf address msg fence first lo ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yfh bs pl rows n bo arr tx log builder msg fence first t ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->eval s Yar=Some(ValWord(n2w 255)) ->evaluate(Yz,s)=(None,t) ->YeW bs tx msg fence first s ->cache_step s t pl bs msg.
Proof.
intros D start main builder Root Site U P Time Floor Before After Orders Good Layout Post(((B&Xs) &Chain) &_) (Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf)Fetch Call Saved.
pose proof(proj1(proj1 Good))as Res.
pose proof Saved as(Loc&Marks&_).
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
pose proof(proj1 Se)as Ee.
unfold YE in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfN input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(Ygnr input ctxt s0 k main sys s t start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower D Root U P Ms Site Fetch(conj N(conj J(conj(conj St L)Ix))) (Loc ev Ev)Order Floor Time Layout Orders Marks(Res ev Ev)Call)as(Pres&Et&Ct&Keep).
destruct(Ygnd input ctxt s0 k main sys s t start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower D Root U P Ms Site Fetch(conj N(conj J(conj(conj St L)Ix))) (Loc ev Ev)Order Floor Time Layout Orders Marks(Res ev Ev)Call)as((Msg&Mark) &_&Slot&High).
destruct Post as(_& (et&rt&atab&ktab&_&_&_&Stt&Tables&_&Links) &_).
pose proof Stt as(Epost&Cpost&_).
unfold YE in Et,Epost;rewrite Et in Epost;injection Epost as Eq;subst et.
rewrite Ct in Cpost;injection Cpost as Eq;subst rt.
pose proof(Ygsq s bs pl rows n bo arr tx log buf address msg fence first lo kb input ctxt s0 k sys t lower root stack ev rec tail l aa ak D Root Site U P Time Floor Before After Orders Marks Good Layout(conj N(conj J(conj(conj St L)Ix))) (Loc ev Ev)Order Fetch Call)as Step.
destruct(Y9A s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Good Ev)as(ws&item&items&Placed&Gap0&Common&Prefix).
pose proof(proj2(Step ws item items Placed Gap0 Common Prefix))as PostCache.
destruct Layout as(w&row&_&_&_&_&Position&Original&_).
destruct(live_cache_unique s ws item w row(proj1 Prefix)(proj1 Original))as(-> & ->).
exists hp,ws,item,item;refine(conj Hp(conj(proj1 Original)(conj Position(conj _(proj1 PostCache))))).
intros F Away _;exact Away.
Qed.
Theorem Yguz input ctxt s0 k sys lower(x t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb j:let s:=dec_clock x in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->YeW bs tx msg fence first s ->Yr6 msg tx s ->YfW s bs pl rows n bo arr tx log buf address msg fence first lo ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yfh bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock t) ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo s ->YbX start s ->Yfh bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s -> ~cache_step x t pl bs msg ->YrY s t j saved_log_left ->YrY s t j Ygor.
Proof.
intros s D start main Sys At U P Time Floor Ready Orders Good Before After Layout Post Sep Bank Live Bad[Finish|(pc&op&u&Pc&Fetch&Site&Call&End&Other)];[now left|right].
set(en:=Ybg(YaX s)pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Hit.
unfold w2w in Fetch;rewrite Hit in Fetch.
apply Bad;change(cache_step x(Yl t)pl bs msg);rewrite End.
refine(Yguy input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D Sys(reached_trans _ _ _ _ _ _ At Site)U P Time Floor Before After(Y8a msg tx s en eq_refl Orders) (Ywm bs pl rows n bo arr tx log buf address msg fence first lo s en eq_refl Good) (YjF start s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout) (YpD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock t)u(eq_sym End)Post) (YAR start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(YtZ start s en eq_refl(N.le_refl _)Bank)Sep) (YpD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en eq_refl Live)Fetch Call(Yn6 bs tx msg fence first s en eq_refl Ready)).
Qed.
End QbmD.
Module QbmE.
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
Import Qbm7 QbWa QbWY QbSw QbWZ Qt4 QZ Qge Qc1 Qaa Qam QbR QaG Qab QN Qjy Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma Ygv0(start x ep:S)bs pl rows n bo arr tx log buf address msg fence first lo:YBB bs pl rows n bo arr tx log buf address msg fence first lo start x ->YfW(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo ->eval ep YlE=Some(ValWord(n2w 0)) ->YkO x ep ->exists child rec parent prev kind message rest,YaI x child rec((parent,prev)::rest) /\Yjd x rec parent prev kind message/\ kind<>n2w 0/\w2n child+280<=w2n prev/\FLOOKUP(globals ep)(strlit "cur_cont")=Some(ValWord rec) /\ Yj ep rec 16=panSem.Word kind/\ YgCh x child parent bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros((_&_&Sep) & (child&rec&tail&root&stack&Ex&N&Ch&Launch&Pk&ActiveBuf&fp&Fm&Buf) &_)Good Test Protection.
pose proof Protection as(Hi&Keys&_).
pose proof Ex as((Act&Cur& (ew&Empty) &Pl) &_& (ev1&rec1&Act1&Cur1&Fr1&Rlo&Rhi&_)).
unfold YE in Act,Act1;rewrite Act in Act1;injection Act1 as<-;rewrite Cur in Cur1;injection Cur1 as<-.
assert(Cs:FLOOKUP(globals ep)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Keys by(cbn;tauto);exact Cur).
assert(Top:w2n rec+104<=scratchEnd)by(destruct Fr1 as(_&End&_);lia).
assert(R:forall i,i<=104 ->Yj ep rec i=Yj x rec i).
{ intros i L;unfold Yj;apply Hi;change(w2n Yy)with scratchStart.
assert(S:scratchEnd<dimword 64)by(vm_compute;reflexivity);rewrite Yo by lia;lia. }
assert(Nz:Yj x rec 16<>panSem.Word(n2w 0)).
{ unfold YlE in Test;cbn[eval]in Test.
destruct(eval ep(Ybb(strlit "cur_cont")16))as[[[tag]| | ]|]eqn:L;try discriminate Test.
pose proof(Ym0 _ _ _ _(YdJ ep _ rec 16 Cs)L)as E.
change(Yj ep rec 16=panSem.Word tag)in E;rewrite R in E by lia.
intro Z;rewrite Z in E;injection E as<-;discriminate Test. }
destruct(Yg6h x root stack child rec tail N Ch Pk Nz)as(parent&prev&kind&message&rest& -> &Link&Nk&Fc&Ord&Gap&Fp&Gp&Bank).
pose proof(Ywm bs pl rows n bo arr tx log buf address msg fence first lo(dec_clock x)x eq_refl Good)as((_&Active) &_).
assert(Chain:YaI x child rec((parent,prev)::rest))by exact(conj Act(conj Cur Ch)).
exists child,rec,parent,prev,kind,message,rest.
refine(conj Chain(conj Link(conj Nk(conj Gap(conj Cs(conj _ _)))))).
- rewrite R by lia;exact(proj1(proj2(proj2 Link))).
- exact(YgKv x bs pl rows n bo arr tx log buf address msg fence first lo child parent(Active child Act)(Sep child rec _ Chain parent prev(or_introl eq_refl))).
Qed.
End QbmE.
Module QbmF.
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
Import Qbm7 QbmE QoD QbWa QbSw QbWZ Qzw Qb3 Qt4 QC8 QbWV QbbP QZ Qge Ql3 Qc1 QbR QaE QQ Qab QN QcC.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Local Abbreviation G:=(Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Layout:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Theorem Ygv1(x mid ep en:S):mapped x ->G x ->Layout x ->YBB bs pl rows n bo arr tx log buf address msg fence first lo start x ->YfW(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->Yl mid=Yl(dec_clock x) ->evaluate(epilogue_call,mid)=(None,ep) ->eval ep YlE=Some(ValWord(n2w 0)) ->Yl en=Yl ep ->mapped en/\G en/\Layout en/\YkO x en/\Ycc x en bs tx msg fence first/\ (exists ws item,Yaz x ws item/\Yaz en ws item) /\ exists child rec parent prev kind message rest,YaI x child rec((parent,prev)::rest) /\Yjd x rec parent prev kind message/\ kind<>n2w 0/\w2n child+280<=w2n prev/\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\ Yj en rec 16=panSem.Word kind/\ YgCh x child parent bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros M Gx Cx Boundary Good Fit Before After Low Addr X Epi Test Same.
change(Yl mid=Yl x)in X.
assert(Mid:mapped mid)by(change(mapped(Yl mid));rewrite X;exact M).
assert(L:YhG bs pl rows n bo arr tx log buf address msg fence first lo x).
{ destruct(Ywm bs pl rows n bo arr tx log buf address msg fence first lo(dec_clock x)x eq_refl Good)as((_&Active) &_).
destruct Boundary as(_& (ev&rec&_&_&_& ((Ev&_) &_) &_) &_).
destruct(Active ev Ev)as(prior&R&Fl&_);exists prior;exact(conj R Fl). }
destruct(Yf17 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address mid ep Mid(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid X Gx) (YyH bs pl rows n bo arr tx log buf address msg fence first lo x mid X L)Fit Before After Low Addr Epi)as((Ge&Pres) &High&Replay&Words&Pass).
pose proof(YgVT start mid ep bs pl rows n bo arr tx log buf address msg fence first lo kb Mid Low Before After Addr Epi High Pass Pres(YjF start x mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After X Cx))as(Ce&ws&item&Old&New&Loc).
pose proof(Yps x mid ep(Ynk x mid X)High)as H.
split;[change(mapped(Yl en));rewrite Same;exact(YI _ _ _ _ Epi Mid)|].
split;[exact(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)|].
split;[exact(YjF start ep en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Same Ce)|].
split;[exact(Yps x ep en H(Ynk ep en Same))|].
split;[exact(Yfa x ep en bs tx msg fence first(Yfa x mid ep bs tx msg fence first(Ya3 x mid bs tx msg fence first X)Pres) (Ya3 ep en bs tx msg fence first Same))|].
split.
{ exists ws,item;split.
- change(Yaz(Yl x)ws item);rewrite<-X;exact Old.
- change(Yaz(Yl en)ws item);rewrite Same;exact New. }
destruct(Ygv0 start x ep bs pl rows n bo arr tx log buf address msg fence first lo Boundary Good Test H)as(c&r&p&prev&kind&m&rest&Chain&Link&Nk&Ahead&Cur&Tag&Rows).
exists c,r,p,prev,kind,m,rest;refine(conj Chain(conj Link(conj Nk(conj Ahead(conj _(conj _ Rows)))))).
- now rewrite(f_equal(@globals 64 _)Same:globals en=globals ep).
- change(Yj(Yl en)r 16=panSem.Word kind);rewrite Same;exact Tag.
Qed.
End Cleanup.
End QbmF.
Module QbmG.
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
Import Qbm7 QbWa QbWZ Qzw Qt4 QC8 QZ Qfb Qcw Qr6 Qc1 Qaa QbR QaG QbRh QP5 QbF QJ Qab QN Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Local Abbreviation G:=(Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Layout:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation Good:=(fun x:S=>YfW x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Boundary:=(YBB bs pl rows n bo arr tx log buf address msg fence first lo start).
Local Abbreviation body:=(Qcw.finish_body).
Lemma Ygv2 x en child rec tail parent prev kind message:Boundary x ->YkO x en ->YaI x child rec tail ->Yjd x rec parent prev kind message ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) /\ Yjd en rec parent prev kind message.
Proof.
intros(_& (ev&r&fs&root&stack&Live&Nest&_) &_) (High&Keys&_) (Ev&Cur&_) (A&B&C&D).
pose proof(proj1 Live)as(Act&Rc&_);unfold YE in Act.
rewrite Ev in Act;injection Act as<-;rewrite Cur in Rc;injection Rc as<-.
destruct(YaM _ _ _ Nest)as(((_&Roof&_) &Gap&_) &_).
pose proof(YcS x child rec Live)as Low.
change scratchEnd with 2965299200 in Roof.
assert(Copy:forall i,i<=96 ->Yj en rec i=Yj x rec i).
{ intros i I;apply High;change(w2n Yy)with scratchStart;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[rewrite Keys by(cbn;tauto);exact Ev|].
unfold Yjd;rewrite High by exact Low;rewrite !Copy by lia;auto.
Qed.
End Cleanup.
End QbmG.
Module QbmH.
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
Import Qb4m Qb99 QoD QbRx Qnf Qzw QbRd Qbfw Qb3 Qt4 Qb8i QcM QZ Qge Ql3 QaE Qn2 QQ Qab QaQ QN QbmG QbR0 QbQy QaC Qat.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section Entry.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Theorem Ygv3(pre x ep en:S):mapped x ->G x ->G en ->YhG bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->Yl x=Yl pre ->clock x<=clock pre ->YfY start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre ->YbX start pre ->Yfh bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock pre) ->YeW bs tx msg fence first pre ->evaluate(epilogue_call,x)=(None,ep) ->eval ep YlE=Some(ValWord(n2w 0)) ->Yl en=Yl ep -> (Yg7s bs pl rows n bo arr tx log buf msg fence first en/\ forall rec parent,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->memory en rec=panSem.Word parent ->packet_live en en parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)) \/exists ptr,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord ptr) /\Yj en ptr 16=panSem.Word(n2w 2).
Proof.
intros M Gx Gen Lx Fit Before After Low Addr X Cut Sep Buffer Joint Ready Epi Test Same.
destruct(Yf17 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x ep M Gx Lx Fit Before After Low Addr Epi)as((Ge&Pres) &High&Replay&Words&Pass).
pose proof(Yps x ep en High(Ynk ep en Same))as Hentry.
destruct(Yn6 bs tx msg fence first pre x X Ready)as(_&_&Fields&_).
pose proof(YtZ start pre x X Cut Buffer)as Bank.
destruct(YAR start start pre x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)X Bank Sep)as(Head&_&All).
assert(Saved:Yg7v bs pl rows n bo arr tx log buf msg fence first x address(w2n packet+96)).
{ split;[exact(YpD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock pre)x X Joint)|].
intros child rec parent prev kind message rest Chain Link Kind.
destruct(Fields rec parent(ex_intro _ child(ex_intro _ rec(ex_intro _((parent,prev)::rest) (conj Chain(or_introl eq_refl))))))as((L&O&R) &_).
refine(conj L(conj O(conj R _)));intros Bad;exfalso.
exact(Bad(All child rec _ Chain parent prev(or_introl eq_refl))). }
pose proof(YAO x ep en bs tx msg Replay(YzK ep en bs tx msg Same))as Ext.
pose proof(Yqa en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop(proj1(proj1 Gen)))as Rt.
pose proof(Yfa x ep en bs tx msg fence first Pres(Ya3 ep en bs tx msg fence first Same))as Reservations.
pose proof(Yf0L x ep en bs tx msg fence first log Same Words)as ReservedWords.
assert(Seed:Yg7t bs tx log msg fence first x).
{ intros owns RT b len O S.
exact(Yf1g x bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)owns b len Lx RT O S). }
destruct(Yg7y bs pl rows n bo arr tx log buf msg fence first start x ep en Bank Head Test Same Hentry Reservations Ext Rt(proj1(proj1(proj2 Gen)))ReservedWords(YerH x ep en log Same Pass)Seed(Yg7w bs pl rows n bo arr tx log buf msg fence first x address(w2n packet+96)Lx Saved))as[(Entry&Back)|(ptr&Cur&Tag)];[|right;exists ptr;auto].
left;split;[exact Entry|].
intros rec parent Cur Word.
destruct(Back rec parent Cur Word)as((child&prev&rest&Chain) &Preserved).
assert(Reg:YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first log YP).
{ left;left;right;right;right;left;right;split;reflexivity. }
exact(Yg5R x ep en parent bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)M ltac:(lia)Addr Low Reg Before After Epi Same(YerH x ep en log Same Pass)Preserved(All child rec _ Chain parent prev(or_introl eq_refl))).
Qed.
End Entry.
End QbmH.
Module QbmI.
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
Import Qb4m Qb99 QoD QbRx Qnf QbR0 Qzw QbRd Qbge Qbfw Qb3 Qt4 Qb8i QcM Qat Qge Ql3 QaE Qn2 QQ Qab QaQ QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section Entry.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Theorem Ygv4(pre x ep en:S):mapped x ->G x ->G en ->YhG bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->Yl x=Yl pre ->clock x<=clock pre ->YfY start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre ->YbX start pre ->Yfh bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock pre) ->YeW bs tx msg fence first pre ->evaluate(epilogue_call,x)=(None,ep) ->eval ep YlE=Some(ValWord(n2w 0)) ->Yl en=Yl ep ->YDw bs pl rows n bo arr tx log buf msg fence first en.
Proof.
intros M Gx Gen Lx Fit Before After Low Addr X Cut Sep Buffer Joint Ready Epi Test Same.
destruct(Yf17 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x ep M Gx Lx Fit Before After Low Addr Epi)as((Ge&Pres) &High&Replay&Words&Pass).
pose proof(Yps x ep en High(Ynk ep en Same))as Hentry.
destruct(Yn6 bs tx msg fence first pre x X Ready)as(_&_&Fields&_).
pose proof(YtZ start pre x X Cut Buffer)as Bank.
destruct(YAR start start pre x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)X Bank Sep)as(Head&_&All).
assert(Saved:YgjV bs pl rows n bo arr tx log buf msg fence first x).
{ split;[exact(YpD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock pre)x X Joint)|].
intros child rec parent prev kind message rest Chain Link.
destruct(Fields rec parent(ex_intro _ child(ex_intro _ rec(ex_intro _((parent,prev)::rest) (conj Chain(or_introl eq_refl))))))as((L&O&R) &_).
refine(conj L(conj O(conj R _)));intros b len Seg;left.
exact(packet_journal x parent bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)b len(All child rec _ Chain parent prev(or_introl eq_refl))(or_introl Seg)). }
pose proof(YAO x ep en bs tx msg Replay(YzK ep en bs tx msg Same))as Ext.
pose proof(Yqa en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop(proj1(proj1 Gen)))as Rt.
pose proof(Yfa x ep en bs tx msg fence first Pres(Ya3 ep en bs tx msg fence first Same))as Reservations.
pose proof(Yf0L x ep en bs tx msg fence first log Same Words)as ReservedWords.
assert(Seed:Yg7t bs tx log msg fence first x).
{ intros owns RT b len O S.
exact(Yf1g x bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)owns b len Lx RT O S). }
exact(YgjW bs pl rows n bo arr tx log buf msg fence first start x ep en Bank Head Test Same Hentry Reservations Ext Rt(proj1(proj1(proj2 Gen)))ReservedWords(YerH x ep en log Same Pass)Seed Saved).
Qed.
End Entry.
End QbmI.
Module QbmJ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import Qbbd Q9c Qat QZ QA9 QT8 Q7x QC0 Qye Qao Qaki Qql Qbm QUA QQ QUk Qzs Qi0 Quz QSB QbEC QN QKH Qae QR9 Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Result.
Context(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Lemma Ygv5(s t:S)ev rec:mapped s ->YH ev ->Yer s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yj s ev 216=Word(n2w 0) ->evaluate(Ypv,s)=(None,t) ->forall a,w2n a+8<=w2n bs ->memory t a=memory s a.
Proof.
intros M Fr Ix Zero Run.
destruct(YfRC s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix(or_introl Zero)Run)as(hp&top&Ptr&Hst&Al&Span&BG&TG).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
destruct(YBT s _ _ _ _ _ _ _ _ _ _ _ _(proj2 Ix))as(h&o&f&w&L).
pose proof(proj1 L)as Layout;pose proof Layout as(H&_&Max&BT&TF&FM&MF&FH&_).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
intros a Early.
assert(Bound:w2n a+8<=w2n hp)by lia.
destruct Ix as((Ev&Cur& (empty&Empty) &Pl) &Ix).
pose proof Fr as(Low&Roof&_);change(w2n ev+280<=2965299200)in Roof.
destruct(Ydeg s t M Run)as(len&Len&Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
assert(Sep:forall j,List.In j[144;152;216] ->a<>(ev+n2w j)%w).
{ intros j J;apply YqX;[exact Fr|destruct J as[<-|[<-|[<-|[]]]];lia|change(w2n Yy)with scratchStart in Span;lia]. }
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(YcMw s t ev empty(proj1 M)Len Ev Empty Run)as(_&Keep);exact(Keep a Sep).
- pose proof(YUs s ev 216(n2w 0)M Fr Ev ltac:(cbn;auto)Zero)as Cap.
assert(Grow:w2n(n2w 0:word 64)<w2n len).
{ change(0<w2n len);assert(w2n len<>0)by(intro E;apply NZ;rewrite<-(n2w_w2n len),E;reflexivity);lia. }
destruct(Yddx s t ev hp len(n2w 0) (proj1 M)Ev Ptr ltac:(lia)Low ltac:(change(dimword 64)with 18446744073709551616;lia)Len Cap Grow Fit Run)as(_&_&_&_&_&Keep).
exact(Keep a(or_introl Bound)Sep).
Qed.
Theorem Ygv6(s t:S)p ev rec r: (p=YA1 \/p=YuQ) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YlW s ev rec ->Yer s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yj s ev 216=Word(n2w 0) ->evaluate(p,s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->forall a,w2n a+8<=w2n bs ->memory t a=memory s a.
Proof.
intros Q M Fr Low Gap Bank Ix Zero Run Flow.
pose proof(YgVw s t p ev rec r _ _ _ _ _ _ _ _ _ _ _ _ Q M Fr Ix Zero Run Flow)as High.
assert(Shape:p=Seq Ypv(Yz6 p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(Yqs Ypv(Yz6 p)s t r ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (proj1 M)Run Flow)as(u&SetData&Push).
pose proof(YI _ _ _ _ SetData M)as Mu.
destruct(Yder s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix(or_introl Zero)SetData)as(Iu&Vu).
assert(Flow':YaZ r)by(destruct Flow as[->|(exn& ->)];[exact Logic.I|reflexivity]).
destruct(Yt1(Yz6 p)u t ev rec 1 r(Ydea p Q)Mu Fr(proj1 Iu)Push Flow')as((Et&Ct&_) &Keys&Keep).
intros a Early;rewrite(Keep a).
- exact(Ygv5 s u ev rec M Fr Ix Zero SetData a Early).
- destruct(proj1(proj1(proj2 Iu)))as(h&o&f&w&_&_&Max&BT&TF&FM&MF&FH&_).
change(w2n h<=scratchStart)in Max;lia.
Qed.
End Result.
End QbmJ.
Module QbmK.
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
Import Qmq QcC QFe Qjn Qi5 Qb1 QHU QT QU Qxm Qao QQ Quz QbDq QaA QN Qar Qap.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Ygv7 {F}(s t:state 64 F)child bound account storage ws item kb bs pl rows n bo arr tx log builder msg fence first:mapped s ->Ya s(strlit "child")child ->YH child ->Yfp s bound child account storage ->Ybi s child msg ->evaluate(Yir,s)=(None,t) ->YbQ s ws item kb bs pl rows n bo arr tx log builder msg fence first ->forall b len a,Yop ws item b len ->YA b len a ->memory t a=memory s a.
Proof.
intros M Ch Fr Access Links Call C b len a Seg Within.
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(YXs s t _ _ _ child _ Fn Arg Call)as(ret&last&Body& ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:Ya en(strlit "child")child)by(unfold Ya,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Entry:YbQ en ws item kb bs pl rows n bo arr tx log builder msg fence first).
{ exact(YcT s en ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl C). }
pose proof(YiU s en bound child account storage eq_refl Access)as Ra.
pose(O:=Ynh ws item bs pl rows n bo arr tx log builder fence first).
pose proof(YFS en ws item kb bs pl rows n bo arr tx log builder msg fence first Entry)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(YaD YF(Yh guestFn_rollback_child_access)en)as(k&Debit).
destruct(YfQJ en last bs tx msg fence first O child bound account storage ret k M Name Fr Ra Links Tables BsR TxR MsgR Body Debit)as(_&Own&Keep&_).
exact(Keep b len a(or_intror Seg)Within).
Qed.
End QbmK.
Module QbmL.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qkx Qbm7 Qzw Qt4 Q9c Qbiu QbOW Q95 Qat Qb1 QZ QA9 QVa QU QC0 Qye Ql8 Qaa Qao QfI QbR QaG QbI Qql Qn2 QQ Qzs Quz QaA QXV QeK QN Qap Q84 QPw Qu5 QUV QR9 Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Ygv8(start x en u:S)child rec parent prev rest bs pl rows n bo arr tx log buf address msg fence first lo:YBB bs pl rows n bo arr tx log buf address msg fence first lo start x ->YaI x child rec((parent,prev)::rest) ->YkO x en ->memory u=memory en ->YH parent ->YlW u parent prev.
Proof.
intros Bx Chain H Mem Fr.
pose proof(YfDl start x child rec parent prev rest(proj1(proj1(proj1(proj1 Bx))))Chain)as Bk.
destruct(proj1(YcNQ x parent prev rest)(proj1(proj1(Bool.andb_true_iff _ _)Bk)))as((base&sp&cap&B&_&K&_&_&Side) &Room).
apply(YAb x u parent prev).
- intros i J;unfold Yj;rewrite Mem;apply(proj1 H).
destruct Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
change(w2n Yy)with scratchStart.
rewrite Yo by(change(dimword 64)with 18446744073709551616;cbn in J;lia);lia.
- split;[exact Room|].
intros b c H1 H2;rewrite B in H1;rewrite K in H2;injection H1 as<-;injection H2 as<-;exact Side.
Qed.
Theorem Ygv9(s u t:state 64 HostMemory.HostMemory)child parent previous r bs pl rows n bo arr tx log buf msg fence first:let builder:=BuilderKeyBuffer buf in Yfh bs pl rows n bo arr tx log builder msg fence first s ->YE s child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybi s parent msg ->mapped u ->Ya u(strlit "child")child ->Yer u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yad u parent ->YlW u parent previous ->Yj u parent 216=Word(n2w 0) -> (memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->evaluate(Yke,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->exists a c,evaluate(Yir,u)=(None,a) /\evaluate(YoL,a)=(None,c) /\ evaluate(YA1,c)=(r,t) /\mapped c/\YlW c parent previous/\ Yer c parent previous bs pl rows n bo arr tx log builder msg fence first/\ Yj c parent 216=Word(n2w 0).
Proof.
intros builder Joint Ch Fr Low Gap Parent M Name Active Buf Bank Zero View Run Flow.
assert(Valid:Yy8 u parent bs pl rows n bo arr tx log builder msg fence first)by(now left).
pose proof View as View';injection View' as Mem Dom Be.
rewrite failed_message_code in Run.
destruct(Yqs Yir _ _ _ _ ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (proj1 M)Run Flow)as(a&Roll&After).
destruct(YaD YF Yir u)as(k&W).
destruct(Yf5w s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first Joint Ch Fr Low Gap Parent M Name Active Buf Valid View Roll W)as(_&Ja&Ia&Va&High&_).
pose proof(YI _ _ _ _ Roll M)as Ma.
destruct(Yqs YWw _ _ _ _ ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (proj1 Ma)After Flow)as(b&Merge&Next).
destruct(Yqs Yqy _ _ _ _ ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma))Next Flow)as(c&Refund&End).
assert(Account:evaluate(YoL,a)=(None,c)).
{ unfold YoL;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
pose proof(Ydec a c parent previous None _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr Ia Account)as Ic.
pose proof(Yf5e a c None parent _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr(proj1(proj1 Ia))Va Account)as Vc.
pose proof(YI _ _ _ _ Account Ma)as Mc.
pose proof(proj1(proj1 Ia))as Act.
assert(FC:Yj c parent 216=Word(n2w 0)).
{ pose proof Fr as(Pf&Roof&_).
change(w2n parent+280<=2965299200)in Roof.
assert(Keep:forall i,i=144 \/i=216 ->Yj c parent i=Yj u parent i).
{ intros i I;unfold Yj;rewrite(YNn a c parent None(proj1 Ma)Act Account).
- rewrite High;[now rewrite Mem|rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros j J Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct I as[->| ->];destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
rewrite(Keep 216 ltac:(tauto));exact Zero. }
assert(Word:forall q,scratchStart<=w2n q ->YBX parent q ->memory c q=memory u q).
{ intros q H Away;rewrite(YNn a c parent None(proj1 Ma)Act Account q Away).
rewrite High by exact H;now rewrite Mem. }
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Bc:YlW c parent previous).
{ apply(YAb u c parent previous);[|exact Bank].
intros i J;unfold Yj;apply Word.
- rewrite Yo by(change(dimword 64)with 18446744073709551616;cbn in J;lia);lia.
- intros j H Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct J as[<-|[<-|[<-|[]]]];destruct H as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
exists a,c;exact(conj Roll(conj Account(conj End(conj Mc(conj Bc(conj Ic FC)))))).
Qed.
Theorem YgvA(head u v:state 64 HostMemory.HostMemory)child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:let builder:=BuilderKeyBuffer buf in mapped u ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->Yer u parent previous bs pl rows n bo arr tx log builder msg fence first ->YlW u parent previous ->Yj u parent 216=Word(n2w 0) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u ->Ycx u bs tx msg fence first[(parent,previous)] ->YcC u parent previous ->YJV u parent bs pl rows n bo arr tx log builder msg fence first ->Yvf u parent fence ->evaluate(YlQ,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->exists c,evaluate(Ydl,u)=(None,c) /\evaluate(YuQ,c)=(o,v) /\ mapped c/\YlW c parent previous/\ Yer c parent previous bs pl rows n bo arr tx log builder msg fence first/\ Yj c parent 216=Word(n2w 0).
Proof.
intros builder Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu Logs Fu Arm Ok.
pose proof(Y9e u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu)as Sites.
unfold YlQ in Arm.
destruct(Yqs Ydl YuQ _ _ _ ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (proj1 Mu)Arm Ok)as(c&Succ&Tail).
destruct(YfyU head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(_&Ic&Fields).
assert(ZeroC:Yj c parent 216=Word(n2w 0))by(rewrite Fields by(unfold YBe;cbn;tauto);exact Zero).
assert(Bc:YlW c parent previous).
{ apply(YAb u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold YBe;cbn in Hit|- *;tauto. }
exists c;exact(conj Succ(conj Tail(conj(YI _ _ _ _ Succ Mu)(conj Bc(conj Ic ZeroC))))).
Qed.
End QbmL.
Module QbmM.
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
Import QcC Qbm7 QbmJ QbmK Qfk Qzw QbRd Qt4 QbmL Qbiy QC8 QbWW Q95 QbbW QbW Qat Qi5 Qb1 QZ QU QC0 Qye Qc1 QfI QbR QaG QbI Qql QaE QUA QQ QK4 QP5 Qzs Qi0 Quz QXV Qab QrL Qbv QeK QN Qar QSd Qds QdY Qae QcI.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Theorem YgvB(start head x s u v:S)child rec parent previous kind message rest p o cell dir floor packet stop kb:let builder:=BuilderKeyBuffer buf in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in YBB bs pl rows n bo arr tx log buf address msg fence first lo start x ->YaI x child rec((parent,previous)::rest) ->YkO x s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->G s ->Yg7s bs pl rows n bo arr tx log buf msg fence first s ->YE s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Yjd s rec parent previous kind message ->w2n child+280<=w2n previous ->w2n bs<=w2n fence ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yl u=Yl(YfL s parent previous) ->Ya u(strlit "child")child -> (p=Yke \/p=YlQ) ->evaluate(p,u)=(o,v) -> (o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ya u(strlit "out_start")(Y8(memory s)rec 72) ->Ya u(strlit "out_size")(Y8(memory s)rec 80) -> (o=None ->YxJ v scratchStart(w2n previous)) /\ forall ws item,Yaz s ws item ->forall base len q,Yop ws item base len ->YA base len q ->w2n q+8<=w2n bs ->memory v q=memory s q.
Proof.
intros builder G Bx Chain Prot Before After M Gs(Joint&c&r&par&prev&kind0&m&Stack&Link&Kind&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&C&Pk&Logs&Floor&_)Act Cur(Pa&Pr&Ki&Ms)Ahead Fence Pl Bo Frame Ch Which Arm Flow Layout Off Size.
pose proof Stack as(Ev&Rc&_);unfold YE in Ev,Act;rewrite Act in Ev;injection Ev as<-.
rewrite Cur in Rc;injection Rc as<-.
pose proof Link as(P0&P8&_);rewrite Pa in P0;injection P0 as<-;rewrite Pr in P8;injection P8 as<-.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs _ _)Frame).
assert(Code:code u=code s)by exact(f_equal(@code _ _)Frame).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(Mem:memory u=memory s)by exact(f_equal(@memory _ _)Frame).
assert(Byte:be u=be s)by exact(f_equal(@be _ _)Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k(Yaf true::Yi7) ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfL s parent previous)).
unfold YfL;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yi7,YmO in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply YvS;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:Yer u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(YRH s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia)Saved(proj1 Joint))). }
assert(Bu:Yad u parent).
{ apply(Yjm s u parent);[rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfL s parent previous));unfold YfL;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yj;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:Ycx u bs tx msg fence first[(parent,previous)]).
{ eapply YfGM;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p0 r0[E|[]];injection E as<- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:YcC u parent previous).
{ apply(Yoi s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h&H&B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:Yvf u parent fence)by(unfold Yvf,Yj;rewrite Mem;exact Floor).
pose proof(Ygv8 start x s u child rec parent previous rest bs pl rows n bo arr tx log buf address msg fence first lo Bx Chain Prot Mem Fr)as Bank.
assert(Zero:Yj u parent 216=Word(n2w 0))by(unfold Yj;rewrite Mem;exact(proj1 SO)).
pose proof(YgKk start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After s u parent previous Frame Layout)as Lu.
split.
{ intro E;subst o.
pose proof(Y9e u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu(YVC s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu)as Sites.
exact(Ygp5 head s u v child parent previous rec p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Joint Act Fr Low Gap Parent Mu Ch Iu Bu SO View Pl Bo Gu Above Sites Off Size Which Arm Ahead Buf). }
intros ws item Cache base len q Region Within Bound.
destruct Which as[->| ->].
- destruct(Ygv9 s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow)as(a&c&Roll&Account&Tail&Mc&Bc&Ic&FC).
rewrite(Ygv6 bs pl rows n bo arr tx log builder msg fence first c v YA1 parent previous o(or_introl eq_refl)Mc Fr Low Gap Bc Ic FC Tail Flow q Bound).
pose proof(YI _ _ _ _ Roll Mu)as Ma.
assert(Ac:YE a parent).
{ unfold YE;rewrite<-(Y9I a c None _(proj1 Ma)Account);exact(proj1(proj1 Ic)). }
rewrite(YNn a c parent None(proj1 Ma)Ac Account q).
2:{ intros i I;apply YqX;[exact Fr|destruct I as[<-|[<-|[<-|[<-|[]]]]];lia|].
destruct(proj1(proj1(proj1 Joint)))as(hp&_&_&_&_&_&Max&BT&TF&FM&MF&FH&_).
change(w2n hp<=scratchStart)in Max;lia. }
destruct Joint as(_& (ev&rec0&aa&ak&Fc&_&_& (Ev&_) &_& (limit&Rows) &Links) &_).
unfold YE in Ev,Act;rewrite Act in Ev;injection Ev as<-.
assert(Ru:Yfp u limit child aa ak).
{ destruct Rows as(A&B&Wa&Wb&Ra&Rb&Sep).
unfold Yfp;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb(conj(Yid s u limit aa Mem Dom Byte Ra)(conj(Yid s u limit ak Mem Dom Byte Rb)Sep)))))). }
destruct Lu as(w&row&_&_&_&_&_&Prefix&_).
assert(Cu0:Yaz u ws item).
{ destruct Cache as(h&H&Alg&Max&Floor0&Ready).
exists h;split;[unfold Yn;rewrite Keys by(right;now left);exact H|].
refine(conj Alg(conj Max(conj Floor0 _))).
refine(YiR s u h h ws item Ready(N.le_refl _)_ Dom Byte _).
- rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfL s parent previous)).
unfold YfL;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros;rewrite Mem;reflexivity. }
destruct(live_cache_unique u ws item w row Cu0(proj1 Prefix))as(-> & ->).
rewrite<-Mem.
exact(Ygv7 u a child limit aa ak ws item kb bs pl rows n bo arr tx log builder msg fence first Mu Ch Fc Ru(Yoq s u child msg Mem Links)Roll Prefix base len q Region Within).
- destruct(YgvA head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu(YVC s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Arm Flow)as(c&Succ&Tail&Mc&Bc&Ic&FC).
rewrite(Ygv6 bs pl rows n bo arr tx log builder msg fence first c v YuQ parent previous o(or_intror eq_refl)Mc Fr Low Gap Bc Ic FC Tail Flow q Bound).
rewrite<-Mem.
destruct(YBT u _ _ _ _ _ _ _ _ _ _ _ _(proj2 Iu))as(hp&old&fresh&warm&L).
apply(YgVe u c child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu(YVC s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu hp old fresh warm(conj(proj1 L)(proj2 Iu))Succ).
left;right;lia.
Qed.
End Return.
End QbmM.
Module QbmN.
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
Import QA9 Qag QU Qcl Qr6 Qye Ql8 Qaa Qao Qcd Qbz QaG QKU QQ Qzs Quz QJ QN QBl QSd Qco QcE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Dispatch.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(base:S)(parent prev cell:word 64).
Context(Gap:w2n prev+104<=w2n parent)(Limit:w2n cell+8<=scratchStart).
Let Good:=fun s:S=>memory s cell=memory base cell.
Lemma YgvC(s t:S):YH parent ->mapped s ->(w2n parent)+32<dimword 64 ->YxJ s scratchStart(w2n prev) ->evaluate(Ys8,s)=(None,t) ->Good s ->Good t.
Proof.
intros Fr M End Range Run Gi.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
pose proof(Yddk s t scratchStart(w2n prev)(proj1 M)ltac:(lia)Range Run)as K.
unfold Good in*;rewrite K by(now left);exact Gi.
Qed.
Local Example release_writes_checked:Yqk Yjx=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YgvD(s t:S)r:mapped s ->YH parent ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->evaluate(Yjx,s)=(r,t) ->Good s ->Good t.
Proof.
intros M Fe Ev Run Gi.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n parent)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Off:forall i,i<=232 ->w2n(parent+n2w i)%w=w2n parent+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n parent ->memory t a=memory s a).
{ intros a A.
assert(Safe:Yfs Yjx s a).
{ destruct Yax7 as(Calls&Glob&Body).
apply(YCR _ _ _ _ _ _(proj1 M)Ev(YzP _ _ Glob)(Yw9 _ _ Calls)Body).
intros i[<-|[]]E;apply A;rewrite E,Off by lia;lia. }
exact(YhB Yjx s a(proj1 M)Safe(Yjx,s)(reached_root _ _)release_writes_checked r t Run). }
unfold Good in*;rewrite HK by lia;exact Gi.
Qed.
Lemma YgvE root(start s t:S)kind r:mapped s ->Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached root start Yef s ->YH parent ->(w2n parent)+32<dimword 64 -> (forall p u o,(p=Yke \/p=YlQ) ->reached root start p s ->evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u/\(o=None ->YxJ u scratchStart(w2n prev))) ->evaluate(Yjz,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Good t.
Proof.
intros M K NC At Fr End Arms Run Flow.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity. }
unfold Yjz in Run;apply(Yawy _ _ _ _ _ _ G)in Run.
pose proof(YbNZ _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in*end.
assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u/\ (o=None ->YxJ u scratchStart(w2n prev))).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn& ->)];discriminate Pick];pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm;[apply(Arms Yke u o(or_introl eq_refl)Arm Pick OK)|apply(Arms YlQ u o(or_intror eq_refl)Arm Pick OK)]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
- injection Run as<- <-;exact(proj1(Transfer u(Some q)Pick Flow)).
- destruct(Transfer u None Pick(or_introl eq_refl))as(Gu&Imp).
destruct Flow as[->|(exn& ->)].
+exact(YgvC u t Fr(YI _ _ _ _ Pick M)End(Imp eq_refl)Run Gu).
+exfalso;exact(Yni Ys8 ltac:(unfold Ym5;cbn[List.In];tauto)u t exn(eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M))Run).
Qed.
Theorem YgvF root(start s t:S)kind r:mapped s ->Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached root start Yef s ->YH parent ->YE s parent ->(w2n parent)+32<dimword 64 -> (forall p u o,(p=Yke \/p=YlQ) ->reached root start p s ->evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u/\(o=None ->YxJ u scratchStart(w2n prev))) -> ((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->evaluate(Yef,s)=(Some r,t) ->Good t.
Proof.
intros M K NC At Fr Act End Arms Flow Run.
pose proof(fun u o=>YgvE root start s u kind o M K NC At Fr End Arms)as Keep.
change(evaluate(Seq Yjz Yjx,s)=(Some r,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Yjz,s))as[[q|]u]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv& ->)|(exn& ->)].
+exfalso;exact(YiI Yjz eq_refl _ _ _ Prefix).
+exact(Keep t _ Prefix(or_intror(ex_intro _ exn eq_refl))).
- pose proof(YI _ _ _ _ Prefix M)as Mu.
assert(Ev:YE u parent).
{ unfold YE;rewrite(Yap _ _(proj1 active_writer_table)(Yjz,s)(proj1 M)dispatch_before_release_check None u Prefix);exact Act. }
exact(YgvD u t _ Mu Fr Ev Run(Keep u None Prefix(or_introl eq_refl))).
Qed.
End Dispatch.
End QbmN.
Module QbmO.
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
Import extra.
Import HostMemory.
Import QhU QcC Qfk QC8 QbmA QZ Qag Qaa FrameIterationWork QQ Qcv Qgg QN Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition Y9x(x y:S)ws tab:Prop:=Yj y ws 32<>Yj x ws 32 \/exists i,List.In i[0;8;32;40;48;80] /\Yj y tab i<>Yj x tab i.
Lemma descriptor_same(x y:S)ws item next:Yaz x ws item ->Yaz y ws next -> ~Y9x x y ws(Yq item) ->item=next.
Proof.
intros(top&_&_&_&_&K& (_&P) &_&_&B' &W' &S' &T') (stop&_&_&_&_&Key& (_&Slot) &_&_&B&W&St&T)No.
assert(Same:Yq next=Yq item).
{ assert(E:Yj y ws 32=Yj x ws 32)by(apply NNPP;intro N;apply No;now left).
rewrite P,Slot in E;now injection E. }
assert(Keep:forall i,List.In i[0;8;32;40;48;80] ->YPF y(Yq item)i=YPF x(Yq item)i).
{ intros i I;unfold YPF;f_equal;apply NNPP;intro N;apply No;right;exists i;auto. }
pose proof(Yrl x top item(conj B'(conj W'(conj S'(YKF _ _ _ _ _ _ T')))))as X.
pose proof(Yrl y stop next(conj B(conj W(conj St(YKF _ _ _ _ _ _ T)))))as Y.
rewrite Same in Y;unfold YC0 in Y;repeat rewrite Keep in Y by(cbn;tauto).
exact(eq_trans(eq_sym X)Y).
Qed.
Definition YgvG(x y:S)(pl bs:word 64):Prop:=exists ws item,Yaz x ws item/\w2n pl+64<=w2n ws/\ w2n ws+40<=w2n(Yq item) /\w2n(Yq item)+88<=w2n bs/\ Y9x x y ws(Yq item).
Lemma YgvH(start x y en z:S)bs pl rows n bo arr tx log buf address msg fence first lo kb:mapped x ->evaluate(YR,dec_clock x)=(None,y) ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start y bs pl rows n bo arr tx log buf address msg fence first lo kb -> (exists w q,Yaz x w q/\Yaz en w q) -> (forall a,w2n a+8<=w2n bs ->memory y a=memory z a) -> ~cache_step x y pl bs msg ->YgvG en z pl bs.
Proof.
intros M Run(ws&item&_&_&PW&Placed&Loc& (Cache&_) &_) (w&next&_&_&_&_&_& (New&_) &_) (w0&q&Before&Entry)Tail Fail.
pose proof Cache as(hp&Ptr&_&_&_&K& (_&At) &_&Base&_).
pose proof New as(_&_&_&_&_&Kw&_).
pose proof(Yap _ _(proj1 ws_pointer_after_init) (YR,dec_clock x) (proj1 M)eq_refl _ _ Run)as Eq.
change(FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws"))in Eq.
rewrite Eq,K in Kw;injection Kw as<-.
destruct Placed as(_&_&_&tab&_&_&_&_&Id&End&_).
unfold Yj in At;rewrite Id in At;injection At as ->.
destruct(live_cache_unique x ws item w0 q Cache Before)as(-> & ->).
exists ws,item;refine(conj Entry(conj PW(conj Base(conj End _)))).
apply NNPP;intro No.
assert(Changed:Y9x en y ws(Yq item)).
{ apply NNPP;intro Same;apply Fail.
pose proof(descriptor_same en y ws item next Entry New Same)as E;subst next.
exists hp,ws,item,item;refine(conj Ptr(conj Cache(conj Loc(conj _ New)))).
intros X Away _;exact Away. }
apply No.
assert(Keep:forall b i,w2n b+i+8<=w2n bs ->Yj y b i=Yj z b i).
{ intros b i Bound;unfold Yj;apply Tail;rewrite Yo by(pose proof(w2n_lt bs);lia);lia. }
destruct Changed as[Slot|(i&I&Diff)].
- left;rewrite<-Keep by lia;exact Slot.
- right;exists i;split;[exact I|];rewrite<-Keep by(cbn in I;lia);exact Diff.
Qed.
End QbmO.
Module QbmP.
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
Import QcC Qbm7 QbmM QbmN Qzw QbRd Qt4 QC8 QbmO Qat QZ Qcw Qc1 Qaa QbR QaG QaE QQ QbRh QN Qar Qau.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Theorem YgvI(start head x s t:S)child rec parent previous kind message rest result cell dir floor packet stop kb:let builder:=BuilderKeyBuffer buf in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in YBB bs pl rows n bo arr tx log buf address msg fence first lo start x ->YaI x child rec((parent,previous)::rest) ->YkO x s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->G s ->Yg7s bs pl rows n bo arr tx log buf msg fence first s ->YE s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Yjd s rec parent previous kind message ->w2n child+280<=w2n previous ->w2n bs<=w2n fence ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->kind<>n2w 2 -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(Qcw.finish_body,s)=(Some result,t) -> ~YgvG s t pl bs.
Proof.
intros builder G Bx Chain Prot Before After M Gs Entry Act Cur Link Ahead Fence Pl Bo Layout Kind Flow Run(ws&item&Cache&Early&Base&EndTab&Damage).
pose proof Entry as(Joint&c&r&par&prev&kind0&m&Stack&Lk&_&Above&Saved&Fr&Low&Gap&_).
pose proof Stack as(Ev0&Rc&_);unfold YE in Ev0;rewrite Act in Ev0;injection Ev0 as<-.
rewrite Cur in Rc;injection Rc as<-.
pose proof Link as(Pa&Pr&_).
pose proof Lk as(P0&P8&_);rewrite Pa in P0;injection P0 as<-;rewrite Pr in P8;injection P8 as<-.
assert(OK:result<>Error)by(destruct Flow as[(v& ->)|(v& ->)];discriminate).
destruct(Yg83 s t child rec parent previous kind message result OK Cur Act Link Kind Run)as(u&last&At&Ev&Rc&Ch&Ki&Ms&Frame&Dispatch&End&Code&Dom&Mark&MemMark&Off&Size&_).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
pose proof Fr as(_&Roof&_);change(w2n parent+280<=2965299200)in Roof.
assert(Limit:w2n bs<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h&o&f&w&_&_&Cap&BT&TF&FM&MF&FH&_).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Keep:forall b len q,Yop ws item b len ->YA b len q ->w2n q+8<=w2n bs ->memory t q=memory s q).
{ intros b len q Region Within Bound.
rewrite<-(f_equal memory End:memory last=memory t).
refine(YgvF s parent previous q Gap ltac:(lia)Qcw.finish_body s u last kind result Mu Ki Kind At Fr Ev ltac:(change(dimword 64)with 18446744073709551616;lia)_ Flow Dispatch).
intros p v o Which Site Arm Good.
destruct(YgvB bs pl rows n bo arr tx log buf address msg fence first lo start head x s u v child rec parent previous kind message rest p o cell dir floor packet stop kb Bx Chain Prot Before After M Gs Entry Act Cur Link Ahead Fence Pl Bo Frame Ch Which Arm Good Layout Off Size)as(Range&Words).
exact(conj(Words ws item Cache b len q Region Within Bound)Range). }
destruct Damage as[Bad|(i&I&Bad)];apply Bad;unfold Yj.
- refine(Keep ws 40 _(or_introl(conj eq_refl eq_refl))_ _);unfold YA;rewrite Yo by(pose proof(w2n_lt bs);lia);lia.
- refine(Keep(Yq item)88 _(or_intror(or_introl(conj eq_refl eq_refl)))_ _);unfold YA;cbn in I;rewrite Yo by(pose proof(w2n_lt bs);lia);lia.
Qed.
End Return.
End QbmP.
Module QbmQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaC Qbgh QbXK QbXJ Qbgi Qbgj Q3W Qb4m QoD Qzw QbbP Qat QZ QT QU QPZ Q71 QDL QW7 Qjk Qcw Qao QaG QrP Qxr QaE QQ QJ Qab Qcv QaL QN Qar Qau Qae.
Open Scope N_scope.
Import alignment.
Local Opaque evaluate Yi.
Import Parameters.
Lemma YgvJ {F}(x y:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo: @YhG F bs pl rows n bo arr tx log buf address msg fence first lo x ->YJK x y log ->forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a.
Proof.
intros(prior&Rx&Floor)Pass a Low High.
pose(builder:=BuilderKeyBuffer buf).
pose(owns:=YS bs pl rows n bo arr tx log builder fence first).
pose proof Rx as(rn&L&State).
pose proof State as(_&_&_&_&Rt&_).
pose proof State as(_&_&_&_& (h&old&fresh&warm&Lay) &_&Ext&Cv).
pose proof(proj1(Ext h old fresh warm Lay))as(Each&_).
set(early:=n2w 88:word 64).
set(span:=w2n bs+80-88).
assert(E:YS bs pl rows n bo arr tx log builder fence first early span)by(left;left;right;right;right;right;right;split;reflexivity).
assert(Clear:forall top r,Yn x top ->Ybj x top r ->Ygm prior(Yq r) ->forall c k,YV r c k ->YU early span c k).
{ intros top r P Ready Registered c k Seg.
destruct(Cv _ Registered)as(q&I&A).
destruct(Each q(in_or_app _ _ _(or_introl I)))as(Q&Away).
assert(q=r)by exact(Ya8 x h top q r Q Ready A);subst q.
exact(Away _ _ _ _ E Seg). }
refine(proj1(YgVS x y bs pl rows n bo arr tx log address builder msg fence first prior owns early span Rx Rt E Pass Clear)a _).
unfold YA,early,span;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
Section Handler.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@YhG F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Theorem YgvK(s en z h last t:state 64 F)child err empty:mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YH child ->YE s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->Yl en=Yl s ->evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->Yl h=Yl z ->Ya h(strlit "err")err ->evaluate(Yf1B,h)=(None,last) ->Yl t=Yl last ->w2n bs<=scratchStart ->forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a.
Proof.
intros M Gs Ls Fit Before After Low Ord Fr Act Empty Pre Run Caught Err Handler End.
destruct(Ygjs s en z h child err M Act Pre Run Caught)as(NZ&Fee).
pose proof(Ygju head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h child M Fr Fee Gs)as Gh.
pose proof(Ygjv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s h child Fr Fee Gs Ls Before After)as Lh.
assert(Mh:mapped h).
{ change(mapped(Yl h));rewrite Caught;apply(YI _ _ _ _ Run).
change(mapped(Yl en));rewrite Pre;exact M. }
rewrite deposit_exception_shape in Handler.
destruct(YMR _ _ _ _ Handler)as(u&Restore&Tail).
destruct(Ygjt h u Mh Restore)as(e&w&E&W&T).
destruct(YgMW head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address h u e w Mh Gh Lh Fit Before After Low Ord E W T)as((Gu&Pres) &High&Replay&Records&Pass).
pose proof(YI _ _ _ _ Restore Mh)as Mu.
pose proof(proj1 Fee)as Keys;pose proof(proj1(proj2 High))as K.
assert(Au:YE u child)by(unfold YE;rewrite K by(cbn;tauto);now rewrite Keys).
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord empty))by(rewrite K by(cbn;tauto);now rewrite Keys).
assert(Erru:Ya u(strlit "err")err)by(unfold Ya;rewrite(Ymr _ Y1b eq_refl _ _ _ Restore Logic.I);exact Err).
destruct(Ygjq u last child err empty Mu Fr Au Erru Eu Tail)as(G0&Flag&Keep).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&B&_).
assert(Change:YOA u t child).
{ refine(conj(eq_trans(f_equal(@globals _ _)End)G0)(conj(eq_trans(f_equal(@memaddrs _ _)End)D) (conj(eq_trans(f_equal(@be _ _)End)B)_))).
intros a A;rewrite(f_equal(@memory _ _)End:memory t=memory last);exact(Keep a A). }
intros Bound a L H.
rewrite(Ygjr u t child Fr Change a ltac:(lia)).
rewrite(YgvJ h u bs pl rows n bo arr tx log buf address msg fence first _ Lh Pass a L H).
exact(Ygjr s h child Fr Fee a ltac:(lia)).
Qed.
Theorem YgvL(s en mid:state 64 F)child message empty:code s=Yi ->mapped en ->G en ->Live en ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YH child ->YE en child ->FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->reached finish_body s YcA en ->Ya en(strlit "kind")(n2w 2) ->Ya en(strlit "child")child ->Ya en(strlit "msg")message ->evaluate(YcA,en)=(None,mid) ->w2n bs<=scratchStart ->returned_deposit s en mid child message \/ (forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory mid a=memory en a).
Proof.
intros Code Me Ge Le Fit Before After Low Ord Fr A E Path K Ch Ms Pre Bound.
destruct(classic(Yj en child 160=panSem.Word(n2w 0)))as[Zero|Fail].
2:{ right;destruct(YgMZ head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address en mid child Me Ge Le Fit Before After Low Ord K Ch Fail Pre)as(_&_&_&_&Pass).
exact(YgvJ en mid bs pl rows n bo arr tx log buf address msg fence first _ Le Pass). }
destruct(Ygk1 _ _ _ _ _ _ Path Code K Ch Ms Zero Pre)as(d&done&Site&C&M&Same& [(rv&Run&End)|(err&h&last&Run&_&Err&H&Handler&End)]).
- left;split;[exact Zero|exists d,done,rv;exact(conj Site(conj C(conj M(conj Same(conj Run End))))) ].
- right;exact(YgvK en d done h last mid child err empty Me Ge Le Fit Before After Low Ord Fr A E Same Run H Err Handler End Bound).
Qed.
End Handler.
End QbmQ.
Module QbmR.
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
Import QbmN QZ QsH Qag QU QXn Qcl Qr6 Qye Qao QaG QKU QQ Quz Qab QN QcE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Dispatch.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(base:S)(parent prev q:word 64).
Context(Gap:w2n prev+104<=w2n parent)(Limit:w2n q+8<=scratchStart).
Let Good:=fun s:S=>memory s q=memory base q.
Lemma YgvM(s t:S)child empty o:Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->Yj s child 160<>panSem.Word(n2w 0) -> (forall x u,Yl x=Yl s ->Ya x(strlit "child")child ->evaluate(Yke,x)=(o,u) ->Good u) ->evaluate(Yjz,s)=(o,t) -> (o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good t.
Proof.
intros Kind Child Empty Flag Arm Body GoodFlow.
set(x:=set_var(strlit "empty")(ValWord empty)s).
assert(G:eval s YUY=Some(ValWord(n2w 1)))by(unfold YUY;cbn[eval];rewrite Kind;reflexivity).
let other:=eval cbv delta[Yjz Yef]iota beta zeta in(match Yjz with If _ _ b=>b|_=>panLang.Skip end)in change(evaluate(If YUY YbNo other,s)=(o,t))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite G in Body.
change(evaluate(YbNo,s)=(o,t))in Body;rewrite(proj1 create_choice_shape)in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body.
change(eval s(Var Global(strlit "evm_empty")))with(FLOOKUP(globals s)(strlit "evm_empty"))in Body;rewrite Empty in Body.
assert(Sh:bool_decide(One=shape_of(ValWord empty))=true)by(apply bool_decide_spec;reflexivity);rewrite Sh in Body.
change(set_locals(locals s|+ (strlit "empty",ValWord empty))s)with x in Body.
destruct(evaluate(YbNp,x))as[r v]eqn:Choice;injection Body as<- <-.
assert(Cx:Ya x(strlit "child")child)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Child).
set(test:=Cmp NotEqual(YlK 160)(panLang.Const(n2w 0)):exp 64).
rewrite(proj2 create_choice_shape),evaluate_eqn in Choice;cbn[evaluate_body]in Choice;fold test in Choice.
assert(Read:exists err,eval x(YlK 160)=Some(ValWord err)).
{ unfold test in Choice;cbn[eval]in Choice;destruct(eval x(YlK 160))as[[[w]| | ]|]eqn:R;try(eexists;reflexivity);injection Choice as<- <-;destruct GoodFlow as[Bad|[val Bad]];discriminate Bad. }
destruct Read as(err&E).
pose proof(Ym0 _ _ _ _(QU.Ybh x _ _(n2w 160)Cx)E)as Cell.
assert(NZ:err<>n2w 0)by(intro Z;subst err;exact(Flag Cell)).
assert(T:eval x test=Some(ValWord(n2w 1)))by(unfold test;cbn[eval];rewrite E;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity).
rewrite T in Choice.
exact(Arm x v eq_refl Cx Choice).
Qed.
Theorem YgvN(s t:S)child empty r:mapped s ->Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->Yj s child 160<>panSem.Word(n2w 0) ->YH parent ->YE s parent -> (forall x u o,Yl x=Yl s ->Ya x(strlit "child")child ->evaluate(Yke,x)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u) -> ((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->evaluate(Yef,s)=(Some r,t) ->Good t.
Proof.
intros M K Ch Empty Flag Fr Act Arms Flow Run.
assert(Keep:forall u o,evaluate(Yjz,s)=(o,u) -> (o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u).
{ intros u o B F;exact(YgvM s u child empty o K Ch Empty Flag(fun x z E C R=>Arms x z o E C R F)B F). }
change(evaluate(Seq Yjz Yjx,s)=(Some r,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Yjz,s))as[[out|]u]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv& ->)|(exn& ->)].
+exfalso;exact(YiI Yjz eq_refl _ _ _ Prefix).
+exact(Keep t _ Prefix(or_intror(ex_intro _ exn eq_refl))).
- pose proof(YI _ _ _ _ Prefix M)as Mu.
assert(Ev:YE u parent).
{ unfold YE;rewrite(Yap _ _(proj1 active_writer_table)(Yjz,s)(proj1 M)dispatch_before_release_check None u Prefix);exact Act. }
exact(YgvD base parent prev q Gap Limit u t _ Mu Fr Ev Run(Keep u None Prefix(or_introl eq_refl))).
Qed.
End Dispatch.
End QbmR.
Module QbmS.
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
Import QaC Qi5 Qb1 QHU QT QU Qxm Qao QQ Quz QbDq QYh QaA QaL QN Qar Qap.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YgvO {F}(s t:state 64 F)child bound account storage bs pl rows n bo arr tx log builder msg fence first:mapped s ->Ya s(strlit "child")child ->YH child ->Yfp s bound child account storage ->Ybi s child msg ->evaluate(Yir,s)=(None,t) ->Yam s bs pl rows n bo arr tx log builder msg fence first ->forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a.
Proof.
intros M Ch Fr Access Links Call C a L H.
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(YXs s t _ _ _ child _ Fn Arg Call)as(ret&last&Body& ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:Ya en(strlit "child")child)by(unfold Ya,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YiU s en bound child account storage eq_refl Access)as Ra.
pose(O:=YS bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;split;reflexivity).
assert(E:O(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;split;reflexivity).
destruct(YaD YF(Yh guestFn_rollback_child_access)en)as(k&Debit).
destruct(YfQJ en last bs tx msg fence first O child bound account storage ret k M Name Fr Ra Links(YhI s en bs tx msg fence first O eq_refl C)BsR TxR MsgR Body Debit)as(_&Own&Keep&_).
refine(Keep _ _ a E _).
unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End QbmS.
Module QbmT.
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
Import Qbgf Qbgk Qbgj QbmQ QbmJ QbmR QoD Qzw Qbge QbQw Q7c Qt4 QbmL QbmS Q9c Qbiu QXe Qat Qi5 Qb1 QZ QC0 Qcw Qaa QaG QbI Qql QaE Qn2 QQ QK4 QP5 Qi0 Quz Qcp Qab QaQ QN QdY QcI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YgvP(before s z head:S)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address child rec parent prev message result rest:mapped s ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s -> @YhG HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)s ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YlW s parent prev ->YDw bs pl rows n bo arr tx log buf msg fence first s ->Ysr before s child rec parent prev(n2w 2)message rest -> ((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->evaluate(Qcw.finish_body,s)=(Some result,z) -> ~YRD head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result ->forall q,88<=w2n q ->w2n q+8<=w2n bs ->memory z q=memory s q.
Proof.
intros M Gs Ls Fit Before After LowLog Ord Bank(Joint&ev&r&p&pr&k&m&Stack&Link&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&_) (_&_&_&Fc&Rlo&Rhi&Ahead&Fp&Top&A&Cur&EnLink)Flow Run Fail q Lq Bound.
pose proof Cur as R.
pose proof Stack as(Ev0&Cur0& (ew&Empty) &Pl);unfold YE in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&_).
pose proof EnLink as(L0&L8&_).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
destruct(creation_cut s z child rec parent prev message result(proj1 M)Flow Cur A EnLink Run)as(en&mid&Path&Frame&K&Ch&Ms&Pre&Next).
pose proof(YyH bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)s en Frame Ls)as Le.
pose proof(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Frame Gs)as Ge.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Frame;exact M).
pose proof(f_equal(@memory _ _)Frame:memory en=memory s)as Men.
assert(Ae:YE en child)by(change(YE(Yl en)child);rewrite Frame;exact A).
assert(Ee:FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord ew))by(rewrite(f_equal(@globals _ _)Frame:globals en=globals s);exact Empty).
destruct(Ygk3 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s en mid child message ew(proj1 M)Me Ge Le Fit Before After LowLog Ord Fc Ae Ee Path K Ch Ms Pre)as[Normal|(Gm&Protection&Records&Flag&Pres&Replay)].
{ exfalso;apply Fail;exists en,mid;exact(conj Path(conj Frame(conj K(conj Ch(conj Ms(conj Pre(conj Le(conj Ge(conj Normal Next))))))))). }
assert(LimitQ:w2n bs<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h&oa&fa&wa&_&_&Cap&BT&TF&FM&MF&FH&_).
change(w2n h<=scratchStart)in Cap;lia. }
destruct(YgvL head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s en mid child message ew(proj1 M)Me Ge Le Fit Before After LowLog Ord Fc Ae Ee Path K Ch Ms Pre LimitQ)as[Normal|Early].
{ exfalso;apply Fail;exists en,mid;exact(conj Path(conj Frame(conj K(conj Ch(conj Ms(conj Pre(conj Le(conj Ge(conj Normal Next))))))))). }
assert(R8:Yj mid rec 8=panSem.Word prev).
{ rewrite<-L8;unfold Yj;rewrite<-Men;apply(proj1 Protection).
- rewrite Yo by(pose proof(w2n_lt child);lia);lia.
- apply(YMJ child _ Fc);left;rewrite Yo by(pose proof(w2n_lt child);lia);lia. }
destruct(Next R8)as(u&last&At&Ev&Rc&Cu&Ku&Mu&U&Dispatch&End&Mark&Buffer).
pose proof(Ygk4 s en mid child Frame Protection)as Safe.
pose proof Safe as(Keep&Keys).
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)by(intros a H L;exact(Keep a H(YMJ child a Fc(or_intror L)))).
assert(St:Ya6 mid child rec).
{ split;[unfold YE;rewrite Keys by(cbn;tauto);exact A|split;[rewrite Keys by(cbn;tauto);exact R|split]].
- exists ew;rewrite Keys by(cbn;tauto);exact Empty.
- exact(Ygk6 s mid child child Safe Fc(or_introl eq_refl)Pl). }
set(builder:=BuilderKeyBuffer buf)in*.
destruct(YAO s en mid bs tx msg(YzK s en bs tx msg Frame)Replay(YRv s bs pl rows n bo arr tx log builder msg fence first Joint))as(Reads&Cells).
assert(Jm:Yfh bs pl rows n bo arr tx log builder msg fence first mid).
{ pose proof(Yqa mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
refine(Yg5L mid child rec bs pl rows n bo arr tx log builder msg fence first Tables(proj1(proj1(proj2 Gm)))Reads Fc Rlo Rhi St _ _).
- destruct Joint as(_&_& (e&rr&_&_& (E&_) &B)).
unfold YE in E;rewrite A in E;injection E as<-.
exact(recovery_buffer s mid child child Safe Fc(or_introl eq_refl)B).
- destruct Joint as(_& (e&rr&a&b&_&_&_& (E&_) &_&_&Links) &_).
unfold YE in E;rewrite A in E;injection E as<-.
exact(Ygk7 s mid child child Safe Fc(or_introl eq_refl)msg Cells Links). }
pose proof(Ygk7 s mid child parent Safe Fr(or_intror Above)msg Cells Parent)as Pm.
assert(Mid:mapped mid)by(exact(YI _ _ _ _ Pre ltac:(change(mapped(Yl en));rewrite Frame;exact M))).
assert(Um:mapped u)by(change(mapped(Yl u));rewrite U;exact Mid).
assert(Mem:memory u=memory mid)by exact(f_equal(@memory _ _)U).
assert(Slot:forall i,i<=232 ->Yj mid parent i=Yj s parent i).
{ intros i L;unfold Yj;apply Hi;destruct Fr as(H&EndP&_);rewrite Yo by(assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:YV5 mid parent).
{ apply(YdeW s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(YRH mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first St ltac:(lia)Placed(proj1 Jm))as Idx.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h&o&f&w&_&_&Cap&_&_&_&MF&FH&_).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite(f_equal(@globals _ _)U:globals u=globals(YfL mid parent prev)).
unfold YfL;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE,Keys by(cbn;tauto);exact Empty. }
assert(Fu:Yj u child 160<>panSem.Word(n2w 0)).
{ unfold Yj;rewrite Mem;exact Flag. }
rewrite<-(f_equal(@memory _ _)End:memory last=memory z).
refine(YgvN s parent prev q Gap ltac:(lia)u last child ew result Um Ku Cu Eu Fu Fr Ev _ Flow Dispatch).
intros x y o Eq Name Arm Ok.
pose proof(eq_trans Eq U)as X.
assert(Mx:mapped x)by(change(mapped(Yl x));rewrite Eq;exact Um).
assert(MemX:memory x=memory mid)by exact(f_equal(@memory _ _)X).
assert(Ix:Yer x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Bx:Yad x parent).
{ apply(Yjm mid x parent);[rewrite(f_equal(@globals _ _)X:globals x=globals(YfL mid parent prev));unfold YfL;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yj;rewrite MemX;reflexivity|].
exact(recovery_buffer s mid child parent Safe Fr(or_intror Above)Buf). }
assert(Rx:YlW x parent prev).
{ apply(YAb s x parent prev);[|exact Bank].
intros i I;unfold Yj;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Zero:Yj x parent 216=panSem.Word(n2w 0)).
{ unfold Yj;rewrite MemX;exact(eq_trans(Slot 216 ltac:(lia))(proj1 SO)). }
assert(View:(memory x,memaddrs x,be x)=(memory mid,memaddrs mid,be mid)).
{ rewrite MemX,(f_equal(@memaddrs _ _)X:memaddrs x=memaddrs mid),(f_equal(@be _ _)X:be x=be mid);reflexivity. }
destruct(Ygv9 mid x y child parent prev o bs pl rows n bo arr tx log buf msg fence first Jm(proj1 St)Fr Low Gap Pm Mx Name Ix Bx Rx Zero View Arm Ok)as(a&c&Roll&Account&Tail&Mc&Bc&Ic&FC).
rewrite(Ygv6 bs pl rows n bo arr tx log builder msg fence first c y YA1 parent prev o(or_introl eq_refl)Mc Fr Low Gap Bc Ic FC Tail Ok q Bound).
pose proof(YI _ _ _ _ Roll Mx)as Ma.
assert(Ac:YE a parent).
{ unfold YE;rewrite<-(Y9I a c None _(proj1 Ma)Account);exact(proj1(proj1 Ic)). }
rewrite(YNn a c parent None(proj1 Ma)Ac Account q).
2:{ intros i I;apply YqX;[exact Fr|destruct I as[<-|[<-|[<-|[<-|[]]]]];lia|lia]. }
destruct Jm as(_& (ev&rec0&aa&ak&Fch&_&_& (Ev0&_) &_& (limit&Rows) &Links) &_).
unfold YE in Ev0;rewrite(proj1 St)in Ev0;injection Ev0 as<-.
injection View as Mem0 Dom Byte.
assert(Ru:Yfp x limit child aa ak).
{ destruct Rows as(A0&B&Wa&Wb&Ra&Rb&Sep).
unfold Yfp;rewrite MemX;exact(conj A0(conj B(conj Wa(conj Wb(conj(Yid mid x limit aa MemX Dom Byte Ra)(conj(Yid mid x limit ak MemX Dom Byte Rb)Sep)))))). }
rewrite(YgvO x a child limit aa ak bs pl rows n bo arr tx log builder msg fence first Mx Name Fc Ru(Yoq mid x child msg MemX Links)Roll(proj1(proj1(proj2 Ix)))q Lq Bound).
rewrite MemX,Early by assumption;now rewrite Men.
Qed.
End QbmT.
Module QbmU.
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
Import QaC QbNF QbNE QT QU Qan Qt5 Qod Qai QJ Qb0 QY QaL QaQ QN Qar QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Definition Yr1 {F}(x y:state 64 F)(ws bs:word 64):Prop:=forall q,w2n ws<=w2n q ->w2n q+8<=w2n bs ->memory y q=memory x q.
Lemma band_owns {F}(s:state 64 F)ws bs pl rows n bo arr tx log builder msg fence first:88<=w2n ws ->w2n ws+40<=w2n bs ->Yam s bs pl rows n bo arr tx log builder msg fence first ->YZ s bs tx msg fence first(fun b len=>YS bs pl rows n bo arr tx log builder fence first b len \/ (b=ws/\len=40)).
Proof.
intros Low End RM.
destruct RM as(h&os&fs&warm&Ptr&A&Cap&BT&TF&FM&MF&FH&B&T&Old&Fresh&Warm& (Each&Pair) &N&Fit).
exists h,os,fs,warm;do 13(split;[assumption|]).
split;[split;[|exact Pair]|split;[exact N|]].
- intros r I;destruct(Each r I)as(R&Away);split;[exact R|].
intros b len c size[Own|(-> & ->)]Seg;[exact(Away _ _ _ _ Own Seg)|].
pose proof(Away(n2w 88)(w2n bs+80-88)c size ltac:(left;left;right;right;right;right;right;split;reflexivity)Seg)as Clear.
unfold YU in*;change(w2n(n2w 88:word 64))with 88 in Clear;lia.
- intros b len[Own|(-> & ->)];[exact(Fit b len Own)|lia].
Qed.
Theorem YgvQ input ctxt initial k sys s t ret lower ws bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_account)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ya5 start ws ->w2n YG<=w2n bs ->forall key,account_key_phase true s tx key ->Yfm s bs key ->Ya s(strlit "addr")key ->88<=w2n ws ->w2n ws+40<=w2n bs ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Yr1 s t ws bs.
Proof.
intros D start Sys At U P Run Time Work Sponge key Kp Kb Ka Low End RM.
pose proof(QY.reached_trans _ _ _ _ _ _ Sys At)as Visit.
pose(O:=fun b len=>YS bs pl rows n bo arr tx log builder fence first b len \/ (b=ws/\len=40)).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(WsR:O ws 40)by(right;split;reflexivity).
pose proof(band_owns s ws bs pl rows n bo arr tx log builder msg fence first Low End RM)as Tables.
destruct(ProofBatch0089.QbNF.tracked_account ws input ctxt initial k(Yh guestFn_get_account)s s t ret bs pl rows n bo arr tx log builder msg fence first O D Visit(reached_root _ _)RM Tables BsR TxR MsgR Sponge key Kp Kb Ka(Yfun ws input ctxt initial k sys s t ret lower bs pl rows n bo arr tx log builder msg fence first O s D Visit U P Run Time Sys At Work WsR Sponge P88)Run)as(_&_&Keep).
intros q L H;apply Keep;split;[exact L|].
exists(n2w 88),(w2n bs+80-88);split;[exact P88|].
unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End QbmU.
Module QbmV.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QWX Qez QaC Qbjj QoD Qzw Qb8w QbmU Qat QZ QT QU Qd8 QvH QaE QQ Qa9 Qac QJ Qab Qcv Qmk QbLm QjI Qajg QN Qar QCj Qau QG Qay QDl Qbx QaT Qae QbA Qa0 Qfj QcI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YgvR(ws:word 64) {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address ret:let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhG F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in mapped s ->G s ->Live s ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->Yal bs tx ->w2n(YD bs)+64<=w2n log ->FLOOKUP(globals s)sk_key=Some(ValWord(YD bs)) ->evaluate(Yh guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->88<=w2n ws ->Yr1 s t ws bs.
Proof.
intros G Live M Gs(prior& (rn&L&Facts) &Pf)PL After Bo Arr Floor(Lo&Hi)Gap Key Run.
pose proof Facts as(_&_&_&_&R&_).
pose proof R as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&Al&Lim&_&TF&FM&Top&Fit&_&_&_&_&_&Gr&_).
pose proof(w2n_lt hp)as Dim.
destruct(YjL s t(YD bs)ret(proj1 M)Key ltac:(lia)Run)as(Gl&W).
intros Low a Lw End;apply W;lia.
Qed.
Theorem YgvS(ws:word 64) {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address:let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhG F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in mapped s ->G s ->Live s ->w2n log+YP<=w2n tx ->Yal bs tx ->Ya s(strlit "k")(YD bs) ->evaluate(Yd5 24 "k",s)=(None,t) ->88<=w2n ws ->Yr1 s t ws bs.
Proof.
intros G Live M Gs(prior& (rn&L&Facts) &Pf)After Order K Run.
pose proof Facts as(_&_&_&_&R&_).
pose proof R as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&Al&Lim&_&TF&FM&Top&Fit&_&Ts&_&Tx&_).
set(builder:=BuilderKeyBuffer buf).
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(right;right;left;reflexivity).
destruct(Ybo s tx _ _ spec Tx Member)as(pre&item&post&Parts& (Slot&_)).
set(key:=YD bs).
destruct(YlX s t 24 "k" tx(Yq item)key(proj1 M)Ts Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Hen:Yn en hp)by(change(Yn(Yl en)hp);rewrite Entry;exact H).
destruct(YgqD s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm _ Lay(proj2 Slot))as(r&Addr&Ready&Apart).
rewrite<-Addr in T.
pose proof(Yzp s en hp r Entry Ready)as Re.
intros Low a Lw End.
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
apply(YIa en fin hp r key(n2w 1)ret a Re Hen Lim Me T Key V Body).
assert(E:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;split;reflexivity).
exists(n2w 88),(w2n bs+80-88).
refine(conj _(conj _(conj _(conj(proj1(YfH _ r)Apart(n2w 88) (w2n bs+80-88) (or_introl E))_))));unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
Theorem YgvT(ws:word 64) {F}(start head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key ret:let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhG F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in mapped start ->G s ->Live s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Yj s tx 32=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->reached QG.entry_call start(Yh guestFn_jdel)s ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->88<=w2n ws ->Yr1 s t ws bs.
Proof.
intros G Live Ms Gs Ls.
pose proof Ls as(prior& (rn&L&N&C&D&Tg&R&O&E&Cv) &Pf).
intros PL Before After Bo Arr Floor Slot T K At Run.
set(builder:=BuilderKeyBuffer buf).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Own:base log YP)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof(proj2(proj1(proj2 Gs)))as Fields.
pose proof R as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&Al&Lim&_&TF&FM&Top&Fit&_&_&_&_&_&Gr&_&Bounds).
pose proof(Bounds bs 80 ltac:(left;left;left;auto))as(Low&_).
set(spec:=Build_record_table 32 20 24 8).
assert(Member:List.In spec tx_rows)by(cbn;auto 10).
pose proof(Fields spec tab Member Slot)as Gap.
pose proof D as(h0&outer&rws&_&_&Id& (_&Sl&_&_&H0&_&J&Cap& (Tr&LogO&_) &_) &_).
pose proof(Yde s hp h0 H H0)as Eq;subst h0.
pose proof(proj2 Sl)as S0;rewrite Slot in S0;injection S0 as Eq;subst tab.
assert(Bound:w2n tx+72<=w2n address)by congruence.
assert(FitLog:w2n log+YP<=dimword 64)by(pose proof(w2n_lt tx);lia).
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct(YfqN QG.entry_call start s t hp log(Yq outer)key rn ret M H Lim FitLog J Cap T K N At Run)as[Same|(en&fin&rv&next&AtE&Ev&Ft&Te&Ke&Aln&Span&Ge&De&Be&Jf)].
{ intros _ q _ _;now rewrite(f_equal fst Same:memory t=memory s). }
pose proof(path_mapped _ _ _ _ Ms AtE)as Me.
assert(Rs:YaR en next outer).
{ apply(YYT en hp next outer);[|exact(proj1 Span)].
apply(YeM s en hp outer Tr De Be).
intros b len a Seg C0.
pose proof(Yjf s hp outer b len Tr Seg).
pose proof(YJR s hp log outer Tr LogO log YP b len(conj eq_refl eq_refl)Seg).
apply Jf;unfold YA,YU in*;lia. }
destruct(Yf11 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm prior L(Yq outer)Lay E Cv ltac:(left;exists 32;split;[cbn;tauto|exact Slot]))as(r&Addr&Ready&Apart).
assert(r=outer)by(exact(Ya8 s hp hp r outer Ready(proj1 Tr)Addr));subst r.
pose proof(Ywu en fin outer next rv(proj1 Rs)(proj1 Me)Te Ev)as W.
intros Lws a Lw End.
assert(Early:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;split;reflexivity).
change(memory(Yl t)a=memory s a);rewrite Ft;change(memory fin a=memory s a).
transitivity(memory en a).
- apply W;intros(c&k&Hit&Aw).
pose proof(Apart(n2w 88)(w2n bs+80-88)c k(or_introl Early)Hit)as Clear.
unfold YA,YU in*;change(w2n(n2w 88:word 64))with 88 in Clear;lia.
- apply Jf;[left;lia|lia].
Qed.
End QbmV.
Module QbmW.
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
Import Qez QbmV Qbjh Qbjn Qbje Qbjk Qbjf QbjH QoD Qzw QbmU QbjG QZ QT QU QaE QQ Qa9 QJ Qaj QY QN QG Qay Qbx.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation clear:= (Yh guestFn_destroy_storage).
Theorem YgvU(ws:word 64)input ctxt s0 k head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhG HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let Step:=YRW head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in let Write:=fun x y=>Step x y/\Yj y tx 32=Yj x tx 32/\Yr1 x y ws bs in mapped start ->mapped s ->reached QG.entry_call start clear s ->G s ->Live s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Yal bs tx ->evaluate(clear,s)=(Some(panSem.Return ret),t) ->88<=w2n ws ->Step s t/\Yr1 s t ws bs.
Proof.
intros D start G Live Step Write Map M Site Gs Ls PL Before After Output Array Floor Order Body Base.
assert(Buf:forall x y v,mapped x ->G x ->Live x ->FLOOKUP(globals x)sk_key=Some(ValWord(YD bs)) ->evaluate(Yh guestFn_sk_make,x)=(Some(panSem.Return v),y) ->w2n(YD bs)+64<=w2n log ->Write x y).
{ intros x y v Mx Gx Lx Key Run Gap.
destruct(Ygq3 head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address v Mx Gx Lx PL After ltac:(lia)Array ltac:(lia)Order Gap Key Run)as(A&B&_).
exact(conj A(conj B(YgvR ws head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address v Mx Gx Lx PL After ltac:(lia)Array ltac:(lia)Order Gap Key Run Base))). }
assert(Mark:forall x y,mapped x ->G x ->Live x ->Ya x(strlit "k")(YD bs) ->evaluate(Yd5 24 "k",x)=(None,y) ->Write x y).
{ intros x y Mx Gx Lx K Run.
destruct(clear_mark head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address Mx Gx Lx After Order K Run)as(A&B&_).
exact(conj A(conj B(YgvS ws head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address Mx Gx Lx After Order K Run Base))). }
assert(Delete:forall x y v tab key,reached QG.entry_call start(Yh guestFn_jdel)x ->mapped x ->G x ->Live x ->Yj x tx 32=Word tab ->Ya x(strlit "t")tab ->Ya x(strlit "key")key ->evaluate(Yh guestFn_jdel,x)=(Some(panSem.Return v),y) ->Write x y).
{ intros x y v tab key Hit Mx Gx Lx Slot T K Run.
destruct(YgqI start head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key v Map Gx Lx PL Before After Output Array Floor Slot T K Hit Run)as(A&B&_).
exact(conj A(conj B(YgvT ws start head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key v Map Gx Lx PL Before After Output Array Floor Slot T K Hit Run Base))). }
pose proof(proj1(proj1 Gs))as(_&_&_&_&_&_&_&BT&_&_&_&_&Bs&Ts&_).
pose proof Ls as(_& (_&_&_&_& (_&_&_&_&_&_& (_&_&_&_&_&_&J&_) &_) &_) &_).
destruct(Ygq0 input ctxt s0 k s clear s bs tx log D Site(reached_root _ _)Bs Ts J BT)as(Key&Gap).
set(P:=fun x:state 64 HostMemory=>forall y:state 64 HostMemory,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Write s y).
assert(Join:forall x y,Write s x ->Write x y ->Write s y).
{ intros x y(A&I&Wx)(B&K&Wy);exact(conj(YgpS head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s x y A B)(conj(eq_trans K I)(fun a L C=>eq_trans(Wy a L C)(Wx a L C)))). }
assert(Lift:forall x,mapped x ->Write s x ->P x).
{ intros x Mx W y E Dom B;pose proof W as((Gx&Lx&_) &_).
apply(Join x y W);split.
- exact(YgpX head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After ltac:(lia)Array ltac:(lia)x y Mx Gx Lx E Dom B).
- split;[exact(f_equal(fun m=>m(tx+n2w 32)%w)(f_equal fst E))|].
intros a L C;now rewrite(f_equal fst E:memory y=memory x). }
assert(Pt:P t).
{ refine(clear_rule s t bs tx ret P M Order Key Ts _ _ _ _ Body _).
- intros x y E Dom B Px z E' D' B';exact(Px z(eq_trans E' E)(eq_trans D' Dom)(eq_trans B' B)).
- intros x y v Hit Mx Px K Run;pose proof(Px x eq_refl eq_refl eq_refl)as W;pose proof W as((Gx&Lx&_) &_).
exact(Lift y(YI _ _ _ _ Run Mx)(Join x y W(Buf x y v Mx Gx Lx K Run Gap))).
- intros x y Mx Px K Run;pose proof(Px x eq_refl eq_refl eq_refl)as W;pose proof W as((Gx&Lx&_) &_).
exact(Lift y(YI _ _ _ _ Run Mx)(Join x y W(Mark x y Mx Gx Lx K Run))).
- intros x y v tab key Hit Mx Px Sl T K Run;pose proof(Px x eq_refl eq_refl eq_refl)as W;pose proof W as((Gx&Lx&_) &Eq&_).
exact(Lift y(YI _ _ _ _ Run Mx)(Join x y W(Delete x y v tab key(reached_trans _ _ _ _ _ _ Site Hit)Mx Gx Lx(eq_trans Eq Sl)T K Run))).
- exact(Lift s M(conj(YgpR head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s s eq_refl Gs Ls)(conj eq_refl(fun _ _ _=>eq_refl)))). }
destruct(Pt t eq_refl eq_refl eq_refl)as(S&_&W);exact(conj S W).
Qed.
End QbmW.
Module QbmX.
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
Import QbjH QoD Qzw QbmU QbjG Qat QZ QT QHZ QHn QU QaE QQ Qac QJ Qab Qaj QbMW QN.
Open Scope N_scope.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Lemma lookups:FLOOKUP Yi(strlit "jset")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\ FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Section Effects.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@YhG F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.
Let Step:=YRW head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address.
Theorem YgvV(ws:word 64) (s t:state 64 F)key ret:mapped s ->G s ->Live s ->Ya s(strlit "addr")key ->evaluate(commit,s)=(Some(panSem.Return ret),t) -> (forall x y v tab value,reached commit s jset x ->mapped x ->Step s x ->Yj x tx 16=Word tab ->Ya x(strlit "t")tab ->Ya x(strlit "key")key ->Ya x(strlit "value")value ->evaluate(jset,x)=(Some(panSem.Return v),y) ->Step x y/\Yr1 x y ws bs) -> (forall x y v,reached commit s clear_storage x ->mapped x ->Step s x ->evaluate(clear_storage,x)=(Some(panSem.Return v),y) ->Step x y/\Yr1 x y ws bs) ->Step s t/\Yr1 s t ws bs.
Proof.
intros M Gs Ls Addr Run Journal Destroy.
set(P:=fun x:state 64 F=>forall y:state 64 F,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Step s y/\Yr1 s y ws bs).
assert(Lift:forall x,mapped x ->Step s x ->Yr1 s x ws bs ->P x).
{ intros x Mx Sx Wx y E D B;pose proof Sx as(Gx&Lx&_).
split;[|intros a L C;rewrite(f_equal fst E:memory y=memory x);exact(Wx a L C)].
exact(YgpS head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s x y Sx(YgpX head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor x y Mx Gx Lx E D B)). }
assert(Pt:P t).
{ refine(Y18 s t ret P(proj1 M)_ _ Run _).
- intros x y E D B Px z E' D' B';exact(Px z(eq_trans E' E)(eq_trans D' D)(eq_trans B' B)).
- intros f vs p ls rt Check Lookup x y v Site Eval Inv.
pose proof(path_mapped _ _ _ _ M Site)as Mx.
pose proof(Inv x eq_refl eq_refl eq_refl)as(Sx&Wx).
assert(Next:Step x y/\Yr1 x y ws bs ->P(Yl y)).
{ intros(Sy&Wy).
pose proof(YgpS head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s x y Sx Sy)as St.
exact(Lift y(YI _ _ _ _ Eval Mx)St(fun a L C=>eq_trans(Wy a L C)(Wx a L C))). }
apply Next.
change((bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage"))=true)in Check.
apply orb_true_iff in Check as[W|W];apply bool_decide_spec in W;subst f;unfold lookup_code in Lookup.
+rewrite(proj1 lookups)in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
pose proof Sx as(Gx&_);destruct(proj1(proj1 Gx))as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(Yzb s x tx(proj1 M)Site Ts)as(tab&k&value&_&Slot&T&_&V).
exact(Journal x y v tab value Site Mx Sx Slot T(Yyw s x key(proj1 M)Addr Site)V Eval).
+rewrite(proj2 lookups)in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
exact(Destroy x y v Site Mx Sx Eval).
- intros y E D B;split;[|intros a L C;now rewrite(f_equal fst E:memory y=memory s)];exact(YgpX head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor s y M Gs Ls E D B). }
exact(Pt t eq_refl eq_refl eq_refl).
Qed.
End Effects.
End QbmX.
Module QbmY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC QoD Qb8w Qat QZ QT QU QaE QQ Qac QJ Qab Qcv QkQ QjI Qajg QN Qar QCj Qau QG Qae Qfj QcI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YgvW {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first(packet:word 64)address off tab key value ret:let builder:=BuilderKeyBuffer buf in mapped start ->YhG bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->List.In off[16;48;64] ->Yj s tx off=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->reached QG.entry_call start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a.
Proof.
intros builder Ms(prior& (rn&L&N&_&D&_& (hp&old&fresh&warm&Lay) &O&Ext&Cv) &_)Before After Field Slot T K V At Run.
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&_&_&_&_&_&Gr&_).
pose proof D as(_&_&_&_&_&_& (_&_&_&_&_&_&Journal&Cap&_) &_).
assert(Fit:w2n log+YP<=dimword 64)by(pose proof(w2n_lt tx);lia).
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YEt QG.entry_call start s t hp log tab key value ret M H Lim Fit Journal Cap T K V At Run)as(en&fin&rv&next&nj&AtE&Ev&Ft&_&Te&Ke&Ve&Aln&Span&_&Ge&De&Be&Jf).
pose proof(path_mapped _ _ _ _ Ms AtE)as Me.
destruct(Yf11 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm prior L tab Lay Ext Cv ltac:(left;exists off;split;[cbn in Field;cbn;tauto|exact Slot]))as(r&Addr&Ready&Apart).
destruct(O hp rn H N off Field)as(q&Sq&Tr&Far&_).
assert(q=r)by(apply(Ya8 s hp hp q r(proj1 Tr)Ready);congruence).
subst q.
assert(Hen:Yn en next).
{ unfold Yn;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(Rs:YaR en next r).
{ apply(YYT en hp next r);[|exact(proj1 Span)].
apply(YeM s en hp r Tr De Be).
intros b len a Seg C.
pose proof(Yjf s hp r b len Tr Seg).
pose proof(Far log YP b len(conj eq_refl eq_refl)Seg).
apply Jf;unfold YA,YU in*;lia. }
rewrite<-Addr in Te.
intros a Low High.
assert(E:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;split;reflexivity).
change(memory(Yl t)a=memory s a);rewrite Ft;change(memory fin a=memory s a).
transitivity(memory en a).
- apply(YIa en fin next r key value rv a(proj1 Rs)Hen(proj2 Span)Me Te Ke Ve Ev).
exists(n2w 88),(w2n bs+80-88).
refine(conj _(conj _(conj _(conj(proj1(YfH _ r)Apart(n2w 88) (w2n bs+80-88) (or_introl E))_))));unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
- apply Jf;[left;lia|lia].
Qed.
End QbmY.
Module QbmZ.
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
Import QjC QaC Qbw QaD QbNE QbcI QbmU QcQ QT QU QbjM Qaw Qan Qah Qm0 QSt QQ QbO Qt5 Qdc QY6 Qac Qai QbB QJ Qb0 QgS Qab Qfn QhD QnN QY QQ6 QaL QaQ QQX QN Qar Qte QG Qae QyJ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem optional_band input ctxt initial k sys s t ret lower ws bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_account_optional)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ya5 start ws ->w2n YG<=w2n bs ->forall key,Yfr s tx 8 20 key ->Yfr s bs 72 20 key ->Ya s(strlit "addr")key ->88<=w2n ws ->w2n ws+40<=w2n bs ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Yam t bs pl rows n bo arr tx log builder msg fence first/\Yr1 s t ws bs.
Proof.
intros D start Sys At U P Run Time Work Sponge key Kp Kb Ka Low End RM.
pose proof(QY.reached_trans _ _ _ _ _ _ Sys At)as Visit.
pose(O:=fun b len=>YS bs pl rows n bo arr tx log builder fence first b len \/ (b=ws/\len=40)).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(WsR:O ws 40)by(right;split;reflexivity).
pose proof(band_owns s ws bs pl rows n bo arr tx log builder msg fence first Low End RM)as Tables.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(Qah.YQ guestAst _ initial D)).
assert(W:YHt(Yh guestFn_get_account_optional)s(fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first/\YZ u bs tx msg fence first O/\frozen O ws s u)).
{ intros en last v AtW(Rm&Ro&Fz)Read.
pose proof(QY.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct Work as(Front&_&_&nib&Nib&Before).
pose proof(eq_trans(Yj3 input ctxt initial k sys after_block_read en D Sys(QY.reached_trans _ _ _ _ _ _ At AtW))Nib)as NibNow.
pose proof Rm as(q&os&fs&warm' &Hq&Aq&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
pose proof Ro as(q' &oo&ff&ww&Hh&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yn in Hh,Hq;rewrite Hq in Hh;injection Hh as<-.
pose proof(Bounds ws 40 WsR)as Fit.
pose proof(Ya7 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yx6 input ctxt initial k en last lower ws q nib v D Where U P ltac:(lia)Hq Aq ltac:(lia)Front NibNow Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
destruct(QSt.indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' &nb&B&Nb&Prior).
rewrite Bs in B;injection B as<-.
destruct(Yx6 input ctxt initial k en last lower bs q nb v D Where U P ltac:(lia)Hq Aq ltac:(lia)Sponge Nb Prior Read)as(other&Hother&_&_&_&_&_&_&BK).
split;[exact(Y4o en last bs pl rows n bo arr tx log builder msg fence first q next Rm Hq Hn Aln Span BG TG Dom Be BK)|].
split;[exact(Yf3f en last bs tx msg fence first O q next Ro P88 Hq Hn Aln Span BG TG Dom Be BK)|].
intros a T;rewrite(Keep a(proj1 T)(Yfum ws en bs tx msg fence first O q a Ro Hq T));exact(Fz a T). }
destruct(resident_frozen(Yh guestFn_get_account_optional)s s t s ws key ret bs pl rows n bo arr tx log builder msg fence first O(path_mapped _ _ _ _ M Visit) (reached_root _ _)RM Tables(fun a _=>eq_refl)BsR TxR MsgR Kp Kb Ka W Run)as(Post&_&Keep).
split;[exact Post|].
intros q L H;apply Keep;split;[exact L|].
exists(n2w 88),(w2n bs+80-88);split;[exact P88|].
unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
Local Abbreviation final_account:= (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test:= (If Yri YgK panLang.Skip).
Theorem YgvX input ctxt s0 k lower sys s t ws bs pl rows n bo arr tx log builder msg fence first key ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=fun x=>Yam x bs pl rows n bo arr tx log builder msg fence first in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_account)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->88<=w2n ws ->w2n ws+40<=w2n bs ->G s ->Ya5 start ws ->w2n YG<=w2n bs ->Yfr s tx 8 20 key ->Yfr s bs 72 20 key ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yr1 s t ws bs.
Proof.
intros D start G main Map Sys Path U P Low EndWs Tables Work Sponge Phase Block Addr Run Time.
pose proof(QY.reached_trans _ _ _ _ _ _ Sys Path)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as Ms.
assert(Same:forall a b,Yl b=Yl a ->G a ->G b).
{ intros a b E;exact(Ycr a b bs pl rows n bo arr tx log builder msg fence first E). }
assert(Optional:forall en last v,reached(Yh guestFn_get_account)s(Yh guestFn_get_account_optional)en ->Yl en=Yl s -> (forall m,Ya s(strlit "addr")m ->Ya en(strlit "addr")m) ->G en ->evaluate(Yh guestFn_get_account_optional,en)=(Some(panSem.Return v),last) ->G last/\Yr1 en last ws bs).
{ intros en last v At E Ad GE Get.
pose proof(YoG s en tx 8 20 key E Phase)as Tx.
pose proof(YoG s en bs 72 20 key E Block)as Bs.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Get)as Cut.
exact(optional_band input ctxt s0 k sys en last v lower ws bs pl rows n bo arr tx log builder msg fence first D Sys(QY.reached_trans _ _ _ _ _ _ Path At)U P Get ltac:(lia)Work Sponge key Tx Bs(Ad _ Addr)Low EndWs GE). }
pose proof(reached_root(Yh guestFn_get_account)s)as Visit.
rewrite YwG in Visit,Run.
destruct(Yfc _ _ _ _ _ _ _ _ _ _ Visit Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&Read&Get&Post&Tail&Frame&_).
pose proof Lookup as Look0;rewrite(proj1 Ms)in Look0.
destruct(Yd8 _ _ _ _ _ _ _ _ optional_decl_k Look0)as(m0& -> &Lm& ->).
assert(Tm:G mid/\Yr1 s mid ws bs).
{ apply(Optional _ mid value Read eq_refl);[|exact(Same s(set_locals ls(dec_clock s))eq_refl Tables)|exact Get].
intros m Hm;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Hm;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Hm.
rewrite Hm in Args;injection Args as Em;subst m0;unfold Ya;cbn[set_locals locals];exact Lm. }
destruct Tm as(Tm&Kept).
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in*.
assert(Tb:G b)by exact(Same mid b eq_refl Tm).
destruct(YaE empty_test final_account b last ret eq_refl Tail)as(u&Test&End).
intros q L H.
rewrite(f_equal(@memory _ _) (eq_trans Frame(Yj6 _ _ _ _ End)):memory t=memory u).
transitivity(memory b q);[|exact(Kept q L H)].
destruct(Yq3 _ _ _ _ Test)as[(bit&Cond&Nonzero&Empty)| ->];[|reflexivity].
assert(At:reached(Yh guestFn_get_account)s YgK b).
{ refine(reached_child _ _ empty_test b _ _(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _))_).
pose proof(branch_run Yri YgK panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
pose proof Tb as(hp&os&fs&warm&Ptr&A&Hi&BT&TF&FM&MF&FH&_).
pose proof(QY.reached_trans _ _ _ _ _ _ Root At)as Site.
destruct(Ygpd start b u hp Map(Yab _ _ _ D)Site Ptr A Hi ltac:(lia)Empty)as(next&Alloc&Keys).
destruct Alloc as[_ Pt Al Span BG TG Dom By Keep].
exact(Keep q ltac:(lia)).
Qed.
End QbmZ.
Module Qbma.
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
Import QjC QgW QGC Qb8v QbmZ QbmU QT QU Qan Qni Qgy QQ Qai QJ Qb0 QaL QN QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YgvY input ctxt s0 k lower sys s t bs pl rows n bo arr tx log builder msg fence first ws key ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_account)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yam s bs pl rows n bo arr tx log builder msg fence first ->YLl s bs tx msg ->88<=w2n ws ->w2n ws+40<=w2n bs ->Ya5 start ws -> (YcL bs key \/Yci s bs tx msg fence first key) ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yr1 s t ws bs.
Proof.
intros D start main Map Sys Path U P RM Reads Low End Work[Sep|Held]Addr Body Time;assert(SB:w2n YG<=w2n bs)by(pose proof(proj1 Work);lia).
- destruct Reads as(Cache&Idx&_).
assert(Mode:Yec s bs tx key).
{ destruct Sep as[L|H];[exact(YpH s bs pl rows n bo arr tx log builder msg fence first key(conj RM(conj Cache Idx))L)|now left]. }
destruct(Ygl s bs tx key Idx Mode)as(Kp&Kb).
exact(YgvQ input ctxt s0 k sys s t ret lower ws bs pl rows n bo arr tx log builder msg fence first D Sys Path U P Body Time Work SB key Kp Kb Addr Low End RM).
- destruct(YlT s bs tx msg fence first key Held(proj1(proj2 Reads)))as(Tk&Bk).
exact(YgvX input ctxt s0 k lower sys s t ws bs pl rows n bo arr tx log builder msg fence first key ret D Map Sys Path U P Low End RM Work SB Tk Bk Addr Body Time).
Qed.
End Qbma.
Module Qbmb.
Import Qaa Qan Qb8X.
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
Import Qct QLn QbjQ QbjR QbjA QoD Qzw QbUT Qt4 QbmU QbjG QbjT Qat QZ QT QU Qlf QvH QaE Qcm QQ Qac QJ QaW Qab QY QaQ QN Qar QJj Qbs Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Hash.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@YhG F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.
Theorem YgvZ(s t:state 64 F)ptr len key st pad frontier ret:mapped s ->G s ->Live s ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->Yb5 s st pad frontier ->w2n frontier<=w2n pl/\w2n frontier<=w2n YG ->evaluate(Yh guestFn_set_code,s)=(Some(panSem.Return ret),t) ->exists en fin hp,reached(Yh guestFn_set_code)s Yjc en/\ mapped en/\G en/\Live en/\ Ya en(strlit "h")hp/\Ya en(strlit "code_len")len/\ Ya en(strlit "code")ptr/\Ya en(strlit "addr")key/\ (forall a,YcJ hp 32 a ->YA hp 32 a) /\ YgpI s en bs tx msg fence first hp/\YfV s en tx msg/\YrN s en bs tx msg/\ YkO s en/\Yr1 s en pl bs/\ evaluate(Yjc,en)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin.
Proof.
intros M Gs Ls Code Len Addr Scratch Low Run.
pose proof(proj1(proj1 Gs))as(hp&os&fs&ws&H&Al&Cap&BT&TF&FM&MF&FH&_).
destruct(Ygpk s t hp len st pad frontier ret M H Cap Len Scratch Run)as(en&fin&Visit&Hash&Narg&Loc&Top&Span&Gl&D&B&W&Updates&End).
set(next:=Yac hp(n2w 32))in*.
assert(Align:aligned 3 next)by exact(Yl7 _ _).
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a)by(intros a L U;apply W;[lia|now left]).
assert(Ge:G en).
{ refine(YgHY head s en bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp next M Gs PL Before ltac:(lia)Output Array Floor H Top Align ltac:(lia)_ _ _ _ D B _).
5:{ intros a[Lo|[E|(_&_&Sfront&_)]]EndA.
- exact(Band a Lo EndA).
- apply Band;[|exact EndA];pose proof(w2n_lt arr);destruct E as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo by lia;lia.
- apply W;[lia|now left]. }
all:try intros[];rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(Above:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a)by(intros a L;apply Band;lia).
pose proof(Ygpj s en bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)hp next Before After H Align ltac:(lia)Gl D B Above Ls)as Le.
destruct(YgpJ s en bs pl rows n bo arr tx log builder msg fence first hp next(Yqa s bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gs))) (Yqa en bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Ge)))H Top Align Span Gl D B Above)as(P&C&R).
exists en,fin,hp;refine(conj Visit(conj(path_mapped _ _ _ _ M Visit)(conj Ge(conj Le(conj Hash(conj Narg(conj _(conj _(conj _(conj P(conj C(conj R(conj _(conj(fun q L(U:w2n q+8<=w2n bs)=>Band q L ltac:(lia))(conj Updates End))))))))))))))).
- unfold Ya;rewrite Loc by discriminate;exact Code.
- unfold Ya;rewrite Loc by discriminate;exact Addr.
- intros x(j&Jj& ->);unfold YA.
assert(Fit:w2n hp+32<=dimword 64)by(pose proof(w2n_lt Yy);lia).
rewrite(Yov hp 32 j Fit Jj).
apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia.
- split;[intros a High;apply W;[lia|right;lia]|split].
+intros k I;rewrite Gl;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite FLOOKUP_UPDATE;reflexivity.
+split;[exact D|intros low(p&Ptr&Bound)].
exists next;split;[exact Top|rewrite(Yde s hp p H Ptr)in Bound;lia].
Qed.
End Hash.
Section Rule.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@YhG F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.
Let Step:=YRW head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address.
Let Progress:=YgpU head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address.
Local Abbreviation root:=(Yh guestFn_set_code).
Context(ws:word 64).
Let Q:=(fun x y:state 64 F=>Yr1 x y ws bs).
Theorem Ygva(Start:w2n pl<=w2n ws) (s t:state 64 F)ptr len key st pad frontier ret lower:mapped s ->G s ->Live s ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->Yb5 s st pad frontier ->w2n frontier<=w2n pl/\w2n frontier<=w2n YG ->evaluate(root,s)=(Some(panSem.Return ret),t) ->lower<=clock t -> (forall x y v tab desc hash,reached root s(Yh guestFn_jset)x ->mapped x ->Progress s x hash ->(forall a,YcJ hash 32 a ->YA hash 32 a) ->Ya x(strlit "t")tab ->Ya x(strlit "key")hash ->Ya x(strlit "value")desc ->Yj x tx 48=panSem.Word tab ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Step x y/\Q x y) -> (forall b x y v hash,(b=Yh guestFn_get_account \/b=Yh guestFn_modify_state_commit) ->reached root s b x ->mapped x ->Progress s x hash ->Ya x(strlit "addr")key ->evaluate(b,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Step x y/\Q x y) ->Step s t/\Q s t.
Proof.
intros M Gs Ls Code Len Addr Scratch Low Run Time Publish Account.
destruct(YgvZ head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor s t ptr len key st pad frontier ret M Gs Ls Code Len Addr Scratch Low Run)as(en&fin&hp&Visit&Me&Ge&Le&Hash&Narg&Ptr&Key&Words&Own&C&R&High&Preserved&Updates&Back).
pose proof(YgpW head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s en hp Ge Le High Own C R)as Initial.
assert(Ts:FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx)).
{ destruct(proj1(proj1 Ge))as(_&_&_&_&_&_&_&_&_&_&_&_&_&T&_);exact T. }
assert(AfterCall:forall b x y v,reached Yjc en b x ->evaluate(b,x)=(Some(panSem.Return v),y) ->reached root s b x/\mapped x/\lower<=clock y).
{ intros b x y v Hit Body;pose proof(reached_trans _ _ _ _ _ _ Visit Hit)as Site.
pose proof(YaP _ _ _ _ Site)as H;rewrite Run,Body in H;cbn[snd]in H.
exact(conj Site(conj(path_mapped _ _ _ _ M Site)(N.le_trans _ _ _ Time H))). }
pose(I:=fun x=>Progress s x hp/\Q s x).
assert(Next:forall x y,I x ->Step x y/\Q x y ->I y).
{ intros x y(Px&X) (E&Y).
exact(conj(YgpV head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s x y hp Px E)(fun q L U=>eq_trans(Y q L U)(X q L U))). }
assert(Move:forall x y,mapped y ->Yl y=Yl x ->I x ->I y).
{ intros x y My E Px;pose proof Px as(((Gx&Lx&_) &_) &_).
apply(Next x y Px);split.
- exact(YgpR head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y E Gx Lx).
- intros a L W;exact(f_equal(fun z:state 64 F=>memory z a)E). }
assert(Pfin:I fin).
{ refine(Ygpm en I tx ptr len hp Me Move _ _ _ _ fin ret Ts Hash Ptr Narg Updates(conj Initial(fun q(L:w2n ws<=w2n q)U=>Preserved q ltac:(lia)U))).
- intros x(((Gx&_) &_) &_);destruct(proj1(proj1 Gx))as(h&_&_&_&H&A&Cap&_);exists h;auto.
- intros x y p top Mx Frame Keys Keep Px;pose proof Px as(((Gx&Lx&_) &_) &_).
apply(Next x y Px);split.
+exact(YgpT head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor x y p top Mx Gx Lx Frame Keys Keep).
+intros q _ Bound;apply(table_older_words _ _ _ _ Frame).
destruct(proj1(proj1 Gx))as(h&_&_&_&H&_&_&BT&TF&FM&MF&FH&_).
pose proof(table_heap_before _ _ _ _ Frame)as PtrHeap.
rewrite(Yde x h p H PtrHeap);lia.
- intros x y v tab desc Hit T K V Slot Px Body.
destruct(AfterCall _ x y v Hit Body)as(Site&Mx&Ty).
exact(Next x y Px(Publish x y v tab desc hp Site Mx(proj1 Px)Words T K V Slot Body Ty)).
- intros b x y v Which Hit Inh Px Body.
destruct(AfterCall _ x y v Hit Body)as(Site&Mx&Ty).
exact(Next x y Px(Account b x y v hp Which Site Mx(proj1 Px) (Inh key Key)Body Ty)). }
destruct(Move fin t(YI _ _ _ _ Run M)Back Pfin)as((Eff&_) &Last);auto.
Qed.
End Rule.
End Qbmb.
Module Qbmc.
Import QcR QdV Qan.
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
Import Qct QgW QoD Qzw Qbma QbjW QbmU Qbmb Qbj7 QbjG Qat QZ QT QU Qan Qao Qni QaE Qcm QQ Qa9 Qac Qai QJ QaW Qb0 QY QaQ QN Qar QG Qd2.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation root:=(Yh guestFn_set_code).
Theorem Ygvb ws input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhG HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in let Step:=YRW head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in let Progress:=YgpU head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in Ya5 start ws ->88<=w2n ws ->w2n pl<=w2n ws ->w2n ws+40<=w2n bs ->mapped start ->reached QG.entry_call start main sys ->reached main sys root s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->G s ->Live s ->YCz s child rec bs tx msg ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->Yal bs tx -> (YcL bs key \/Yci s bs tx msg fence first key) ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->Yb5 s st pad frontier ->w2n frontier<=w2n pl/\w2n frontier<=w2n YG ->evaluate(root,s)=(Some(panSem.Return ret),t) -> (forall x y v tab desc hash,reached main sys(Yh guestFn_jset)x ->mapped x ->Progress s x hash ->YCz x child rec bs tx msg -> (forall a,YcJ hash 32 a ->YA hash 32 a) ->Ya x(strlit "t")tab ->Ya x(strlit "key")hash ->Ya x(strlit "value")desc ->Yj x tx 48=panSem.Word tab ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Step x y/\Yr1 x y ws bs) -> (forall x y v hash,reached main sys(Yh guestFn_modify_state_commit)x ->mapped x ->Progress s x hash ->YCz x child rec bs tx msg ->Ya x(strlit "addr")key ->evaluate(Yh guestFn_modify_state_commit,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Step x y/\Yr1 x y ws bs) ->Step s t/\Yr1 s t ws bs.
Proof.
intros D start G Live main Step Progress Work Base Prior Fit Map Sys Path U P Time Gs Ls Child PL Before After Output Array Floor Sponge Nibble OriginHead Order Sep Fr Rlo Gap Code Len Addr Scratch Low Body Publish Commit.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Path))as M.
pose proof(YaP _ _ _ _ Path)as End;rewrite Body in End;cbn[snd]in End.
assert(Keep:forall x h,Progress s x h ->YCz x child rec bs tx msg).
{ intros x h((_&_&Safe&_&_&Replay) &_);exact(YgpF s x child rec bs tx msg Fr Safe Replay Child). }
refine(Ygva head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor ws Prior s t ptr len key st pad frontier ret lower M Gs Ls Code Len Addr Scratch Low Body(N.le_trans _ _ _ Time End)_ _).
- intros x y v tab desc h Hit Mx Px.
exact(Publish x y v tab desc h(reached_trans _ _ _ _ _ _ Path Hit)Mx Px(Keep x h Px)).
- intros b x y v h Which Hit Mx Px Key Run Ty.
pose proof(reached_trans _ _ _ _ _ _ Path Hit)as Site.
pose proof(Keep x h Px)as Cx.
destruct Which as[->| ->];[|exact(Commit x y v h Site Mx Px Cx Key Run Ty)].
destruct Cx as(St&Buf&Links&Reads);destruct Px as((Gx&Lx&_&Pass&_) &_).
assert(Ready:YcL bs key \/Yci x bs tx msg fence first key).
{ destruct Sep as[K|K];[now left|right;exact(Ycf s x bs tx msg fence first key Pass K)]. }
split;[exact(proj1(Ygpp input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec key v D Map Sys Site U P Time Gx Lx Reads PL Before After Output Array Floor Sponge Nibble OriginHead Order Ready Key Fr Rlo Gap St Buf Links Run))|].
exact(YgvY input ctxt s0 k lower sys x y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws key v D Map Sys Site U P(Yqa x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop(proj1(proj1 Gx)))Reads Base Fit Work Ready Key Run Ty).
Qed.
End Qbmc.
Module Qbmd.
Import QcR QdV Qan.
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
Import Qbjc QbmW QbmX QgW QbjJ QbjL QoD QbmY Qbj6 Qzw QbmU Qbmc Qbj7 QbjG QbgK QT QU Qan Qao Qni QaE Qcm QQ Qa9 Qai QJ Qb0 QY QN QG Qd2.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation root:=(Yh guestFn_set_code).
Theorem Ygvc ws input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhG HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in let Step:=YRW head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in let Progress:=YgpU head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in Ya5 start ws ->88<=w2n ws ->w2n pl<=w2n ws ->w2n ws+40<=w2n bs ->mapped start ->reached QG.entry_call start main sys ->reached main sys root s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->G s ->Live s ->YCz s child rec bs tx msg ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->Yal bs tx -> (YcL bs key \/Yci s bs tx msg fence first key) ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->Yb5 s st pad frontier ->w2n frontier<=w2n pl/\w2n frontier<=w2n YG ->evaluate(root,s)=(Some(panSem.Return ret),t) ->Step s t/\Yr1 s t ws bs.
Proof.
intros D start G Live main Step Progress Work Base Prior Fit Map Sys Path U P Time Gs Ls Child PL Before After Output Array Floor Sponge Nibble OriginHead Order Sep Fr Rlo Gap Code Len Addr Scratch Low Body.
refine(Ygvb ws input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret D Work Base Prior Fit Map Sys Path U P Time Gs Ls Child PL Before After ltac:(lia)Array ltac:(lia)Sponge Nibble OriginHead Order Sep Fr Rlo Gap Code Len Addr Scratch Low Body _ _).
{ intros x y v tab desc hash Site Mx((Gx&Lx&_) &Hash)_ Q T K V Slot Run _.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as At.
destruct(Ygpc start head s x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab hash desc v Map Ls Gx Lx Hash Q PL Before After Output Array Floor Slot T K V At Run)as(Gy&Regions&Records).
pose proof(Ygpa start head s x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab hash desc v Map Ls Gx Lx Hash Q Before After Slot T K V At Run)as Ly.
destruct(YgpE start x y bs pl rows n bo arr tx log buf msg fence first packet address 48 tab hash desc v Map Lx Before After ltac:(cbn;tauto)Slot T K V At Run)as(Safe&Replay&Preserved).
split;[|intros q L H;exact(YgvW start x y bs pl rows n bo arr tx log buf msg fence first packet address 48 tab hash desc v Map Lx Before After ltac:(cbn;tauto)Slot T K V At Run q ltac:(lia)H)].
exact(conj Gy(conj Ly(conj(YMS x y Safe)(conj Regions(conj Records Replay))))).
}
intros en fin rv hash Site Me((Ge&Le&_&ToEntry&_) &_)Ce Ke Run _.
assert(Keep:forall x,Step en x ->YCz x child rec bs tx msg).
{ intros x(_&_&Safe&_&_&Replay);exact(YgpF en x child rec bs tx msg Fr Safe Replay Ce). }
refine(YgvV head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After ltac:(lia)Array ltac:(lia)ws en fin key rv Me Ge Le Ke Run _ _).
- intros x y v tab value Hit Mx Sx Slot T K V Eval.
pose proof Sx as(Gx&Lx&_&ToJournal&_).
assert(Ready:YcL bs key \/Yci x bs tx msg fence first key).
{ destruct Sep as[K0|K0];[now left|right].
exact(Ycf en x bs tx msg fence first key ToJournal(Ycf s en bs tx msg fence first key ToEntry K0)). }
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Here.
destruct(Ygpy start head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key value v Map Gx Lx Ready PL Before After Output Array Floor Slot T K V(reached_trans _ _ _ _ _ _ Sys Here)Eval)as(Gy&Ly&Regions&Records).
destruct(YgpE start x y bs pl rows n bo arr tx log buf msg fence first packet address 16 tab key value v Map Lx Before After ltac:(cbn;tauto)Slot T K V(reached_trans _ _ _ _ _ _ Sys Here)Eval)as(Safe&Replay&Preserved).
split;[|intros q L H;exact(YgvW start x y bs pl rows n bo arr tx log buf msg fence first packet address 16 tab key value v Map Lx Before After ltac:(cbn;tauto)Slot T K V(reached_trans _ _ _ _ _ _ Sys Here)Eval q ltac:(lia)H)].
exact(conj Gy(conj Ly(conj(YMS x y Safe)(conj Regions(conj Records Replay))))).
- intros x y v Hit Mx Sx Eval;pose proof Sx as(Gx&Lx&_).
exact(YgvU ws input ctxt s0 k head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address v D Map Mx(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Site Hit))Gx Lx PL Before After Output Array Floor Order Eval Base).
Qed.
End Qbmd.
Module Qbme.
Import QcR QdV.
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
Import QgW Qbjq Qbgj QoD Qzw QdU Q7c QbmU Qbmd Qbj7 Qbjp QZ QT Qcw Qan Qao QaE QQ Qa9 Qai QJ Qb0 QY QN QG Qae Qbs Qd2.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Ygvd ws input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhG HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in Ya5 start ws ->88<=w2n ws ->w2n pl<=w2n ws ->w2n ws+40<=w2n bs ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->mapped en ->G en ->Live en ->YCz en child rec bs tx msg ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->Yal bs tx ->YcD bs tx msg fence first en child ->Yj en child 112=panSem.Word message ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->returned_deposit s en mid child message ->Yr1 en mid ws bs.
Proof.
intros D start G Live main Work LowWs Prior FitWs Map Base Sys Path U P Time M Ge Le Child PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg Fr Rlo Gap Ret.
destruct Child as((A&Cur& (ew&Empty) &Stack) &Buf&Links&Reads).
destruct(YgqL head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After ltac:(lia)Array ltac:(lia)s en mid child message M A Fr Ge Le Ret)as(x&y&rv&hp&len&key&At&Heap&Mx&Gx&Lx&Ax&H&Code&Len&Addr&Cell&_&_&Res&Calls&R&Safe&Zero&Body&Back&Dom&Byte).
assert(Sep:Ycv bs tx msg fence first x key).
{ destruct Loc as(pm&addr&Ptr&Field&Held&Where).
rewrite Msg in Ptr;injection Ptr as<-.
assert(E:Yj x message 32=Yj en message 32).
{ destruct Where as[->|Above];[exact(proj1 Calls)|].
unfold Yj;apply(proj1 Safe);[pose proof(proj1 Fr);lia|exact(YMJ _ _ Fr(or_intror Above))]. }
rewrite E,Field in Cell;injection Cell as<-.
destruct Held as[K|K];[now left|right;exact(Ycf en x bs tx msg fence first addr Res K)]. }
pose proof(reached_trans _ _ _ _ _ _ Path At)as Hit.
pose proof(YgqK start x y rv Map Base(reached_trans _ _ _ _ _ _ Sys Hit)Body)as Scratch.
destruct(R Reads)as(Rx&Cells).
assert(Cx:YCz x child rec bs tx msg).
{ split;[split;[exact Ax|split;[rewrite(proj2 Safe)by(cbn;tauto);exact Cur|split]]|split].
- exists ew;rewrite(proj2 Safe)by(cbn;tauto);exact Empty.
- exact(Ygk6 en x child child Safe Fr(or_introl eq_refl)Stack).
- exact(recovery_buffer en x child child Safe Fr(or_introl eq_refl)Buf).
- split;[exact(Ygk7 en x child child Safe Fr(or_introl eq_refl)msg Cells Links)|exact Rx]. }
pose proof(Ygvc ws input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec hp len key Yc2 Yc1 YG rv D Work LowWs Prior FitWs Map Sys Hit U P Time Gx Lx Cx PL Before After Output Array Floor Sponge Nibble OriginHead Order Sep Fr Rlo Gap Code Len Addr Scratch(conj Sponge(N.le_refl _))Body)as(Effect&Wxy).
intros q L Uq;rewrite(f_equal fst Back:memory mid=memory y),(Wxy q L Uq).
apply(table_older_words _ _ _ _ Heap).
destruct(proj1(proj1 Ge))as(h&_&_&_&Ptr&_&_&BT&TF&FM&MF&FH&_).
pose proof(table_heap_before _ _ _ _ Heap)as H0.
unfold Yn in Ptr,H0;rewrite Ptr in H0;injection H0 as<-;lia.
Qed.
End Qbme.
Module Qbmf.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import Qbc9 QbmN Qzw Q9c Qbiu QbOW Q95 QbbW Qat QZ QsH QA9 Qag QU QC0 QXn Qcl Qr6 Qye Ql8 Qaa Qao QfI QaG Qql Qbm QKU QUA QQ QXV Qcp Qab QeK QN QKH Q84 Qbc8 QcE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Ygve(s t:S)ev rec r:mapped s ->YH ev ->Ya6 s ev rec ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YlW s ev rec ->evaluate(YJG,s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->forall q,w2n q+8<=scratchStart ->memory t q=memory s q.
Proof.
intros M Fr(Act&Cur& (empty&Emp) &Stack)Low Gap Bank Run Flow.
destruct(YgXd s t r ev empty(proj1 M)Act Emp Run Flow M)as(x&z&Mx&G&Dx&Bx&Clear&Push&End).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Slots:forall i,List.In i[8;16;232] ->Yj x ev i=Yj s ev i).
{ intros i I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in I,J;rewrite !Yo in Eq by lia;lia. }
pose proof(YAb s x ev rec Slots Bank)as Bk.
assert(Sx:Ya6 x ev rec).
{ split;[unfold YE;now rewrite G|split;[now rewrite G|split;[exists empty;now rewrite G|]]].
destruct Stack as(base&sp&cap&fp&top&L);exists base,sp,cap,fp,top;rewrite !Slots by(cbn;tauto);now rewrite G. }
assert(Flow':YaZ r)by(destruct Flow as[->|(exn& ->)];[exact Logic.I|reflexivity]).
destruct(Yt1 push_address x z ev rec 1 r ltac:(vm_compute;reflexivity)Mx Fr Sx Push Flow')as((Ez&Cz&_) &Keys&Keep).
destruct(evaluate_invariants _ _ _ _ Push)as(D&_&B&_).
assert(W:forall a,w2n a+8<=scratchStart ->memory z a=memory s a).
{ intros a A;rewrite(Keep a A);apply Clear;intros i I Eq;subst a;cbn in I;rewrite Yo in A by lia;lia. }
intros q L;rewrite(f_equal(@memory _ _)End:memory t=memory z);exact(W q L).
Qed.
Theorem Ygvf(head u v:state 64 HostMemory.HostMemory)child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:let builder:=BuilderKeyBuffer buf in mapped u ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->Yer u parent previous bs pl rows n bo arr tx log builder msg fence first ->YlW u parent previous ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u ->Ycx u bs tx msg fence first[(parent,previous)] ->YcC u parent previous ->YJV u parent bs pl rows n bo arr tx log builder msg fence first ->Yvf u parent fence ->evaluate(YAi,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->forall q,w2n q+8<=w2n fence ->w2n q+8<=scratchStart ->memory v q=memory u q.
Proof.
intros builder Mu Fr Low Gap Above Ch Iu Bank Pl Bo Gu Cu Pu Logs Fu Arm Ok.
pose proof(Y9e u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu)as Sites.
rewrite create_success_structure in Arm.
destruct(Yqs Ydl YJG _ _ _ ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (proj1 Mu)Arm Ok)as(c&Succ&Tail).
destruct(YfyU head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(_&Ic&Fields).
assert(Bc:YlW c parent previous).
{ apply(YAb u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold YBe;cbn in Hit|- *;tauto. }
intros q L Cap.
rewrite(Ygve c v parent previous o(YI _ _ _ _ Succ Mu)Fr(proj1 Ic)Low Gap Bc Tail Ok q Cap).
destruct(YBT u _ _ _ _ _ _ _ _ _ _ _ _(proj2 Iu))as(hp&old&fresh&warm&L0).
apply(YgVe u c child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu hp old fresh warm(conj(proj1 L0)(proj2 Iu))Succ).
left;right;lia.
Qed.
Section Dispatch.
Context(base:S)(parent prev q:word 64).
Context(Gap:w2n prev+104<=w2n parent)(Limit:w2n q+8<=scratchStart).
Let Good:=fun s:S=>memory s q=memory base q.
Lemma Ygvg(s t:S)child empty o:Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->Yj s child 160=panSem.Word(n2w 0) -> (forall x u,Yl x=Yl s ->Ya x(strlit "child")child ->Ya x(strlit "empty")empty ->evaluate(YAi,x)=(o,u) ->Good u) ->evaluate(Yjz,s)=(o,t) -> (o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good t.
Proof.
intros Kind Child Empty Flag Arm Body GoodFlow.
set(x:=set_var(strlit "empty")(ValWord empty)s).
assert(G:eval s YUY=Some(ValWord(n2w 1)))by(unfold YUY;cbn[eval];rewrite Kind;reflexivity).
let other:=eval cbv delta[Yjz Yef]iota beta zeta in(match Yjz with If _ _ b=>b|_=>panLang.Skip end)in change(evaluate(If YUY YbNo other,s)=(o,t))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite G in Body.
change(evaluate(YbNo,s)=(o,t))in Body;rewrite(proj1 create_choice_shape)in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body.
change(eval s(Var Global(strlit "evm_empty")))with(FLOOKUP(globals s)(strlit "evm_empty"))in Body;rewrite Empty in Body.
assert(Sh:bool_decide(One=shape_of(ValWord empty))=true)by(apply bool_decide_spec;reflexivity);rewrite Sh in Body.
change(set_locals(locals s|+ (strlit "empty",ValWord empty))s)with x in Body.
destruct(evaluate(YbNp,x))as[r v]eqn:Choice;injection Body as<- <-.
assert(Cx:Ya x(strlit "child")child)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Child).
set(test:=Cmp NotEqual(YlK 160)(panLang.Const(n2w 0)):exp 64).
rewrite(proj2 create_choice_shape),evaluate_eqn in Choice;cbn[evaluate_body]in Choice;fold test in Choice.
assert(Read:exists err,eval x(YlK 160)=Some(ValWord err)).
{ unfold test in Choice;cbn[eval]in Choice;destruct(eval x(YlK 160))as[[[w]| | ]|]eqn:R;try(eexists;reflexivity);injection Choice as<- <-;destruct GoodFlow as[Bad|[val Bad]];discriminate Bad. }
destruct Read as(err&E).
pose proof(Ym0 _ _ _ _(QU.Ybh x _ _(n2w 160)Cx)E)as Cell.
change(Yj s child 160=panSem.Word err)in Cell.
rewrite Flag in Cell;injection Cell as<-.
assert(T:eval x test=Some(ValWord(n2w 0)))by(unfold test;cbn[eval];rewrite E;reflexivity).
rewrite T in Choice;change(evaluate(YAi,x)=(r,v))in Choice.
assert(Ex:Ya x(strlit "empty")empty)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
exact(Arm x v eq_refl Cx Ex Choice).
Qed.
Theorem Ygvh(s t:S)child empty r:mapped s ->Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->Yj s child 160=panSem.Word(n2w 0) ->YH parent ->YE s parent -> (forall x u o,Yl x=Yl s ->Ya x(strlit "child")child ->Ya x(strlit "empty")empty ->evaluate(YAi,x)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u) -> ((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->evaluate(Yef,s)=(Some r,t) ->Good t.
Proof.
intros M K Ch Empty Flag Fr Act Arms Flow Run.
assert(Keep:forall u o,evaluate(Yjz,s)=(o,u) -> (o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u).
{ intros u o B F;exact(Ygvg s u child empty o K Ch Empty Flag(fun x z E C Emp R=>Arms x z o E C Emp R F)B F). }
change(evaluate(Seq Yjz Yjx,s)=(Some r,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Yjz,s))as[[out|]u]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv& ->)|(exn& ->)].
+exfalso;exact(YiI Yjz eq_refl _ _ _ Prefix).
+exact(Keep t _ Prefix(or_intror(ex_intro _ exn eq_refl))).
- pose proof(YI _ _ _ _ Prefix M)as Mu.
assert(Ev:YE u parent).
{ unfold YE;rewrite(Yap _ _(proj1 active_writer_table)(Yjz,s)(proj1 M)dispatch_before_release_check None u Prefix);exact Act. }
exact(YgvD base parent prev q Gap Limit u t _ Mu Fr Ev Run(Keep u None Prefix(or_introl eq_refl))).
Qed.
End Dispatch.
End Qbmf.
Module Qbmg.
Import QcR QdV.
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
Import HostMemory.
Import asm.
Import extra.
Import Qtn QLn Qbj4 Qbgk Qbme Qbjr Q3W QoD Qbmf Qzw Qbge QbQw QdU Q7c Qb3 QJN Qt4 Qbgd Qbgb Q9c Qbiu QXe QbmU Qbj7 QbgK QbgL QbW Qat QZ QT QU Qcw Qr6 Qan Qaa QaG Qql QaE QQ QK4 QP5 Qa9 Qac Qai QJ Qb0 Qab QaS QrL Qbv QY QaQ QN Qds QG Qd2.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Ygvi ws input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhG HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in Ya5 start ws ->88<=w2n ws ->w2n pl<=w2n ws ->w2n ws+40<=w2n bs ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->Yal bs tx ->YcD bs tx msg fence first s child ->Yj s child 112=panSem.Word message ->Yu8 s child rec ->YDw bs pl rows n bo arr tx log buf msg fence first s ->Ysr before s child rec parent prev(n2w 2)message rest ->YRD head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result ->exists mid u last,Yr1 s mid ws bs/\YFz s mid bs tx msg fence first/\ memaddrs mid=memaddrs s/\(forall low,YaK low(globals s) ->YaK low(globals mid)) /\ G mid/\Live mid/\YCz mid child rec bs tx msg/\Yj mid child 160=panSem.Word(n2w 0) /\ mapped mid/\YfV s mid tx msg/\YrN s mid bs tx msg/\ (forall a,w2n rec<=w2n a ->Ygjl child a ->memory mid a=memory s a) /\ (forall name,List.In name[strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->FLOOKUP(globals mid)name=FLOOKUP(globals s)name) /\ reached finish_body s Yef u/\ Ya u(strlit "child")child/\Ya u(strlit "kind")(n2w 2) /\Ya u(strlit "msg")message/\ Yl u=Yl(YfL mid parent prev) /\ evaluate(Yef,u)=(Some result,last) /\Yl last=Yl z/\ Ya u(strlit "child_mark")(Y8(memory s)rec 48) /\ Ya u(strlit "child_mem_mark")(Y8(memory s)rec 56) /\ YJm s u parent prev bs tx msg fence first.
Proof.
intros D start G Live main Work BaseWs Prior FitWs Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg(_&_&sp&_&_&Sp&Low&_) (J&ev&r&p&pr&kind&m&Stack&_) (_&_&_&Fc&Rlo&Rhi&Above&Fp&Top&A&Cur&Link) (en&mid&Site&Frame&_&_&_&Pre&Le&Ge&Ret&Next).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Path))as M.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Frame;exact M).
pose proof(f_equal(@memory _ _)Frame:memory en=memory s)as Mem.
pose proof(f_equal(@globals _ _)Frame:globals en=globals s)as Gl.
pose proof Stack as(Ev&Rc0&_);unfold YE in Ev,A;rewrite A in Ev;injection Ev as<-.
rewrite Cur in Rc0;injection Rc0 as<-.
pose proof(YRv s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first J)as Reads.
assert(Child:YCz s child rec bs tx msg).
{ split;[exact Stack|split;[|split;[|exact Reads]]].
- destruct J as(_&_& (e&rr&_&_& (E&_) &B)).
unfold YE in E;rewrite A in E;injection E as<-;exact B.
- destruct J as(_& (e&rr&a&b&_&_&_& (E&_) &_&_&Links) &_).
unfold YE in E;rewrite A in E;injection E as<-;exact Links. }
pose proof(YgpF s en child rec bs tx msg Fc(YMS s en(Ynk s en Frame)) (YzK s en bs tx msg Frame)Child)as Ce.
assert(Loce:YcD bs tx msg fence first en child)by exact(YfD bs tx msg fence first s en child Frame Loc).
destruct(YgqM input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message sp D Map Base Sys Path Unp P Time Me Ge Le Ce PL Before After Output Array Floor Sponge Nibble OriginHead Order Loce ltac:(unfold Yj;rewrite Mem;exact Msg)Fc Rlo Rhi ltac:(rewrite Gl;exact Sp)Low Ret)as(Kept&Dm&Grow&Gm&Lm&Cm&Zero&Pres&Records&Replay&High&Keys).
assert(Hi:forall a,w2n rec<=w2n a ->(w2n a<w2n child \/w2n child+280<=w2n a) ->memory mid a=memory s a).
{ intros a H L;rewrite<-Mem;exact(High a H(YMJ child a Fc L)). }
destruct Fp as(Lp&Roof&_).
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
assert(R8:Yj mid rec 8=panSem.Word prev).
{ rewrite<-(proj1(proj2 Link));unfold Yj;apply Hi;rewrite Yo by lia;lia. }
destruct(Next R8)as(u&last&At&Ev&Rc&Cu&Ku&Mu&U&Dispatch&End&Mark&Buffer).
pose proof(Ygvd ws input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message D Work BaseWs Prior FitWs Map Base Sys Path Unp P Time Me Ge Le Ce PL Before After Output Array Floor Sponge Nibble OriginHead Order Loce ltac:(unfold Yj;rewrite Mem;exact Msg)Fc Rlo Rhi Ret)as Band.
exists mid,u,last.
split;[intros q L H;rewrite(Band q L H);now rewrite Mem|].
split.
{ refine(YgiT s en mid bs tx msg fence first(Ya3 _ _ _ _ _ _ _ Frame)_ Kept).
intros owns Rt b size Own L a C;now rewrite Mem. }
split;[exact(eq_trans Dm(f_equal(@memaddrs _ _)Frame))|].
split;[rewrite Gl in Grow;exact Grow|].
refine(conj Gm(conj Lm(conj Cm(conj Zero(conj(YI _ _ _ _ Pre Me) (conj(Yhg s en mid tx msg(YgP s en tx msg Frame)Records) (conj(YAO s en mid bs tx msg(YzK s en bs tx msg Frame)Replay) (conj _(conj _(conj At(conj Cu(conj Ku(conj Mu(conj U(conj Dispatch(conj End(conj Mark(conj Buffer _)))))))))))))))))).
{ intros a B Out;rewrite(High a B Out);exact(f_equal(fun z=>z a)Mem). }
{ intros name I;rewrite(Keys name I),Gl;reflexivity. }
assert(Mu0:memory u=memory mid)by exact(f_equal(@memory _ _)U).
refine(conj Ev(conj Rc(conj _(conj _(conj _ _))))).
- intros a([(i&Small& ->)|HighA] &_);rewrite Mu0;apply Hi;try rewrite Yo by lia;lia.
- refine(Yfa s en u _ _ _ _ _(Ya3 _ _ _ _ _ _ _ Frame)_).
refine(Yfa en mid u _ _ _ _ _ Pres _).
exact(Yfa _ _ _ _ _ _ _ _(proj1(YgjM mid parent prev bs tx msg fence first)) (Ya3 _ _ _ _ _ _ _ U)).
- intros i I;unfold Yj;rewrite Mu0,<-Mem;destruct I as[<-|I];[exact(proj1 Records)|].
exact(proj2(Replay(proj1(YzK s en bs tx msg Frame Reads)))i ltac:(cbn in I;lia)).
- intros i I;unfold Yj;rewrite Mu0;apply Hi;rewrite Yo by lia;lia.
Qed.
Theorem Ygvj ws input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhG HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in Ya5 start ws ->88<=w2n ws ->w2n pl<=w2n ws ->w2n ws+40<=w2n bs ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->Yal bs tx ->YcD bs tx msg fence first s child ->Yj s child 112=panSem.Word message ->Yu8 s child rec ->YDw bs pl rows n bo arr tx log buf msg fence first s ->Ysr before s child rec parent prev(n2w 2)message rest ->YRD head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result ->YlW s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence -> ((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->Yr1 s z ws bs.
Proof.
intros D start G Live main Work BaseWs Prior FitWs Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg Exclusion Parked Return Normal Bank Pl Bo Flow.
destruct(Ygvi ws input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest D Work BaseWs Prior FitWs Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg Exclusion Parked Return Normal)as(mid&u&last&Band&LowCells&Domain&Grow&Gm&Lm& (St&Bm&Links&Reads) &Zero&Mid&Records&Replay&High&Keys&At&Cu&Ku&Mu&U&Dispatch&End&Mark&Buffer&Initial).
destruct Parked as(Joint&ev&r&p&pr&tag&m&Stack&Link&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&Chain&Pk&Logs&FloorL&Rlog).
destruct Return as(_&_&_&Fc&Rlo&Rhi&Ahead&Fp&Top&A&R&EnLink).
pose proof Stack as(Ev0&Cur0& (ew&Empty) &Stack0);unfold YE in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&_).
pose proof EnLink as(L0&L8&_).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)by(intros a H L;exact(High a ltac:(lia)(YMJ child a Fc(or_intror L)))).
set(builder:=BuilderKeyBuffer buf)in*.
pose proof(Yqa mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
pose proof(Yg5L mid child rec bs pl rows n bo arr tx log builder msg fence first Tables(proj1(proj1(proj2 Gm)))Reads Fc Rlo Rhi St Bm Links)as Jm.
assert(Um:mapped u)by(change(mapped(Yl u));rewrite U;exact Mid).
assert(Mem:memory u=memory mid)by exact(f_equal(@memory _ _)U).
assert(Slot:forall i,i<=232 ->Yj mid parent i=Yj s parent i).
{ intros i L;unfold Yj;apply Hi;destruct Fr as(H&EndP&_);rewrite Yo by(assert(DimBound:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:YV5 mid parent).
{ apply(YdeW s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(YRH mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first St ltac:(lia)Placed(proj1 Jm))as Idx.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h&o&f&w&_&_&Cap&_&_&_&MF&FH&_).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite(f_equal(@globals _ _)U:globals u=globals(YfL mid parent prev)).
unfold YfL;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE,Keys by(cbn;tauto);exact Empty. }
assert(Fu:Yj u child 160=panSem.Word(n2w 0)).
{ unfold Yj;rewrite Mem;exact Zero. }
intros q Lq Hq.
assert(FitF:w2n bs<=w2n fence).
{ destruct Tables as(h0&_&_&_&_&_&_&BT&TF&_);lia. }
assert(Qlow:w2n q+8<=scratchStart).
{ destruct Tables as(h0&_&_&_&_&_&Cap&BT&TF&FM&MF&FH&_).
change(w2n h0<=scratchStart)in Cap;lia. }
rewrite<-(f_equal(@memory _ _)End:memory last=memory z).
refine(Ygvh s parent prev q Gap Qlow u last child ew result Um Ku Cu Eu Fu Fr(proj1 Initial)_ Flow Dispatch).
intros x y o Eq Name _ Arm Ok.
pose proof(eq_trans Eq U)as X.
assert(Mx:mapped x)by(change(mapped(Yl x));rewrite Eq;exact Um).
assert(MemX:memory x=memory mid)by exact(f_equal(@memory _ _)X).
assert(Ix:Yer x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Rx:YlW x parent prev).
{ apply(YAb s x parent prev);[|exact Bank].
intros i I;unfold Yj;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Dom:memaddrs x=memaddrs mid)by exact(f_equal(@memaddrs _ _)X).
assert(Byte:be x=be mid)by exact(f_equal(@be _ _)X).
assert(Names:forall name,List.In name(Yaf true::Yi7) ->FLOOKUP(globals x)name=FLOOKUP(globals mid)name).
{ intros name InK;rewrite(f_equal(@globals _ _)X:globals x=globals(YfL mid parent prev)).
unfold YfL;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yi7,YmO in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gx:G x).
{ eapply YvS;[exact Mid|exact Dom|exact Byte|intros;apply Names;now right|apply Names;now left|intros;now rewrite MemX|exact Gm]. }
pose proof(YgjT s u x _ _ _ _ _ _ _ Eq Initial)as Ix0.
assert(GrowX:forall low,YaK low(globals s) ->YaK low(globals x)).
{ intros low Bound;destruct(Grow low Bound)as(h&H&B);exists h;rewrite Names by(right;now left);auto. }
destruct(YgpC s x bs tx msg fence first parent prev Fr(eq_trans Dom Domain)GrowX(proj1(proj2(proj2(proj2 Ix0))))Chain Pk Rlog ltac:(intros a H;rewrite MemX;apply Hi;lia)ltac:(intros b len Rel a C W;rewrite MemX;destruct Chain as(owns&Rt&Seg);destruct(Seg parent prev(or_introl eq_refl)b len Rel)as(O&Lb);exact(LowCells owns Rt b len O Lb a C)))as(Cx&Px&Lx).
pose proof Tables as(h&os&fs&warm&_&_&_&_&_&FM&_).
destruct(YfyX x bs pl rows n bo arr tx log builder msg fence first parent prev Fr Px FM ltac:(lia)Lx)as(Own&Fl).
rewrite(Ygvf head x y child parent prev o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Mx Fr Low Gap Above Name Ix Rx Pl Bo Gx Cx Px Own Fl Arm Ok q ltac:(lia)Qlow).
rewrite MemX;exact(Band q Lq Hq).
Qed.
End Qbmg.
Module Qbmh.
Import QcR QdV.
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
Import HostMemory.
Import asm.
Import extra.
Import QLn Qbgk QoD Qbmg Qzw Qbge QdU Qb3 Qt4 Q9c QXe QbmU QcM QZ QT Qcw Qan Qaa QaG QaE QQ Qa9 Qai QJ Qb0 QN QG Qd2 Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Ygvk ws input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhG HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in Ya5 start ws ->88<=w2n ws ->w2n pl<=w2n ws ->w2n ws+40<=w2n bs ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->Yal bs tx ->YbX start before ->YkO before s ->YfV before s tx msg ->Ycc before s bs tx msg fence first ->YcD bs tx msg fence first before child ->Yj before child 112=panSem.Word message ->YDw bs pl rows n bo arr tx log buf msg fence first s ->Ysr before s child rec parent prev(n2w 2)message rest ->YRD head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result ->YlW s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence -> ((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->Yr1 s z ws bs.
Proof.
intros D start G Live main Work BaseWs Prior FitWs Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass Loc Msg Parked Return Normal Room Pl Bo Flow.
pose proof Return as((Ev&Cur&_) &_&_&Fr&_).
destruct Bank as(e&r&tail&root&stack& ((A&C&_) &Ex&_) &_).
unfold YE in A;rewrite Ev in A;injection A as<-.
rewrite Cur in C;injection C as<-.
destruct Protection as(High&Keys&_).
assert(WordKeep:forall i,i<=232 ->Yj s child i=Yj before child i).
{ intros i Small;unfold Yj;apply High.
destruct Fr as(Lo&Hi&_);change(w2n Yy)with scratchStart.
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yo by lia;lia. }
assert(LocS:YcD bs tx msg fence first s child).
{ refine(Yggx bs tx msg fence first before s child _ _(WordKeep 112 ltac:(lia))Loc).
- intros owns R;exists owns;exact(conj(Pass owns R)(fun _ _ I=>I)).
- split;[exact(proj1 Calls)|intros a Bound;apply High].
change(w2n Yy)with scratchStart;pose proof(proj1 Fr);lia. }
refine(Ygvj ws input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest D Work BaseWs Prior FitWs Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order LocS(eq_trans(WordKeep 112 ltac:(lia))Msg)_ Parked Return Normal Room Pl Bo Flow).
destruct Ex as(b&cap&top&B&K&T&H).
exists b,cap,top;rewrite !WordKeep by lia;rewrite Keys by(cbn;tauto);auto.
Qed.
End Qbmh.
Module Qbmi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QnD QhU QcC Qbbk QbOJ QbmA Qag Qgi Qhv QaF Qaa Qao QbR QaG QQ QbF Qbd Qb9 Qcp QN Qar Qa3 QiA Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Lemma Ygvl(s t:S)ev rec tail root stack r p pl bs msg:YaI s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Ya6 t ev rec ->Yd9 s t ev rec ->cache_step s t pl bs msg ->Yyi t r p ->~YYS s t pl bs msg r p.
Proof.
intros C N(Et&Ct&_)Obs Cache(e&top&rest& (E&R&Chain) &Edge)Bad.
destruct(YaM _ _ _ N)as(((_&Roof&_) &Gap&_) &_).
change scratchEnd with 2965299200 in Roof.
pose proof(Yqp s t ev rec _ _(proj2(proj2 C)) (proj1(YqF _ _ _ _ _ N))Obs)as Sp.
assert(High:YpO s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite Yo in A by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold YE in Et;rewrite Et in E;injection E as<-;rewrite Ct in R;injection R as<-.
pose proof(Ymq t ev rec _ Sp _ Chain)as Eq;injection Eq as<-.
destruct Bad as[New|[(q&Act&W)|No]].
- apply New;exists ev,rec,tail;auto.
- unfold YE in Act;rewrite(proj1 C)in Act;injection Act as<-;exact(W High).
- exact(No Cache).
Qed.
Lemma Ygvm(s t:S)ev rec hp ws item pl bs msg(op:word 8):Yaz s ws item ->Yk9 pl bs msg item ->Yn s hp ->Ye5 s op ->eval s Yar=Some(ValWord(w2w op)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya6 s ev rec ->evaluate(Yz,s)=(None,t) ->cache_step s t pl bs msg.
Proof.
intros Live Loc H Price Fetch M Fr Low Gap Exec Run.
exists hp,ws,item,item;split;[exact H|split;[exact Live|split;[exact Loc|split;[intros X Away _;exact Away|]]]].
destruct Live as(h&Ptr&A&Max&Floor&Ready).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(YGE s t ev rec hp op Price Fetch M Fr Low Gap Exec H Max Run)as(_&K&W).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exists hp;split;[unfold Yn;rewrite K by(cbn;tauto);exact H|].
refine(conj A(conj Max(conj Floor _))).
refine(YiR s t hp hp ws item Ready(N.le_refl _)_ D B _).
- exact(Yap _ _(proj1 ws_pointer_after_init) (Yz,s) (proj1 M)eq_refl _ _ Run).
- intros b len a Region Fit;apply W.
pose proof(YlB s hp ws item Floor Ready b len Region);unfold YA in Fit;lia.
Qed.
End Qbmi.
Module Qbmj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qbdd QbWB QcC Q3h QbiY QeD QbRx Qnf QbWP Qbie Qbbk Qbig Qbbp QC8 QbWV QbmA Qbmi QcM Qat QT Qgi Qd5 Qan QaF FrameIterationWork QbU QbR QaG QyX QaE Qn2 QsP Qbd Qh3 Qai QJ Qab QY QN QG Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Definition Ygvn(s t:S)pl bs msg:Prop:=forall r p,Yyi t r p ->~YYS s t pl bs msg r p.
Lemma Ygvo(s t:S)r p:Yl t=Yl s ->Yyi s r p ->Yyi t r p.
Proof.
intros Frame(e&top&tail& (A&B&Ch) &Edge).
exists e,top,tail;split;[|exact Edge].
unfold YaI;rewrite(f_equal globals Frame:globals t=globals s).
exact(conj A(conj B(YhJ s t _ _ _(f_equal(@memory _ _)Frame)Ch))).
Qed.
Lemma Ygvp(x t:S)j pl bs msg r p(R:S->word 8->Prop)(test:N->Prop):let s:=dec_clock x in Yyi t r p ->YYS x t pl bs msg r p ->YrY s t j R -> (forall en u op,Yl en=Yl s ->clock en<=clock s ->reached YR s Yz en ->R en op ->test(w2n op) ->eval en Yar=Some(ValWord(w2w op)) ->evaluate(Yz,en)=(None,u) ->Ygvn en u pl bs msg) ->YrY s t j(fun en op=>R en op/\~test(w2n op)).
Proof.
intros s Edge Bad[Finish|(pc&op&u&Pc&Fetch&Site&Call&End&Other)]Step;[now left|right].
set(en:=Ybg(YaX s)pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Test;apply(Step en u op eq_refl(N.le_refl _)Site Other Test Fetch Call r p(Ygvo t u r p(eq_sym End)Edge)).
destruct Bad as[No|[(ev&Act&Fail)|Fail]].
- left;intro E;exact(No(Ygvo en x r p eq_refl E)).
- right;left;exists ev;split;[exact Act|].
intro Hi;apply Fail;intros q Above;rewrite(f_equal memory End:memory t=memory u);exact(Hi q Above).
- right;right;intro Keep;apply Fail;change(cache_step x(Yl t)pl bs msg);rewrite End;exact Keep.
Qed.
Theorem Ygvq input ctxt s0 k sys s t op lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in((op=49 \/op=63 \/op=59) \/ (op=60/\Yem s)) ->reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YD bs)+64<=w2n log ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->Ygvn s t pl bs msg.
Proof.
intros D start main builder Kind Root Site U P Time Floor Before After KeyGap(((B&Xs) &Chain) &_) (Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf) (ws&item&items&Work&_&Placed&Loc&Prefix&_&Rows)Fetch Call.
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
pose proof(proj1 Se)as Ee.
unfold YE in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfN input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
assert(Both:Qd5.xinv ev rec tail l t/\Yd9 s t ev rec/\Yaz t ws item).
{ destruct Kind as[Kind|(-> &Copy)].
- destruct(Ygbe input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak D Kind Root Site U P Time Floor Order N Lo J Ix L Buf Fetch Call)as(((Xt&_&Obs) &_) &_).
destruct(YgKF input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak ws item kb D Kind Root Site U P Time Floor Order N Lo J Ix L Fetch Call Work(conj Placed Prefix))as(_&Ct).
exact(conj Xt(conj Obs(proj1 Ct))).
- destruct(YgDW input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak D Copy Buf Root Site U P Time Floor Order N Lo J Ix L Fetch Call)as(((Xt&_&Obs) &_) &_).
destruct(YgKY input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak ws item kb D Copy Buf Root Site U P Time Floor Order N Lo J Ix L Fetch Call Work(conj Placed Prefix))as(_&Ct).
exact(conj Xt(conj Obs(proj1 Ct))). }
destruct Both as(Xt&Obs&Late).
intros q v Edge.
refine(Ygvl s t ev rec tail root stack q v pl bs msg(conj Ev(conj Cur Spill))N(proj1(proj1 Xt))Obs _ Edge).
exists hp,ws,item,item;split;[exact Hp|split;[exact(proj1 Prefix)|split;[exact Loc|split;[intros Z Away _;exact Away|exact Late]]]].
Qed.
Theorem Ygvr input ctxt s0 k sys lower(x t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb r p j:let s:=dec_clock x in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YD bs)+64<=w2n log ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbX start x ->Yfh bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yli x ->Yyi t r p ->YYS x t pl bs msg r p ->YrY s t j YgoK ->YrY s t j Ygoa.
Proof.
intros s D start main Sys At U P Time Floor Before After Key Sep Bank Live Layout Fuel Edge Bad Pending.
assert(Step:forall en u op,Yl en=Yl s ->clock en<=clock s ->reached YR s Yz en -> ((op=49 \/op=63 \/op=59) \/op=60) ->eval en Yar=Some(ValWord(n2w op)) ->evaluate(Yz,en)=(None,u) ->Ygvn en u pl bs msg).
{ intros en u op Eq Clock Site Kind Fetch Call.
assert(Cut:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(Ygvq input ctxt s0 k sys en u op lower bs pl rows n bo arr tx log buf address msg fence first lo kb D _ Sys(reached_trans _ _ _ _ _ _ At Site)U P Time Floor Before After Key(YAR start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq(YtZ start x en Eq Cut Bank)Sep) (YpD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live) (YjF start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)Fetch Call).
destruct Kind as[K|K];[now left|right;exact(conj K(proj1(Yry x en Fuel Eq)))]. }
refine(Ygvp x t j pl bs msg r p YgoW(fun v=>v=60)Edge Bad _ _).
- refine(Ygvp x t j pl bs msg r p YgoK(fun v=>v=49 \/v=63 \/v=59)Edge Bad Pending _).
intros en u op Eq Clock Site _ Kind;exact(Step en u(w2n op)Eq Clock Site(or_introl Kind)).
- intros en u op Eq Clock Site _ Kind;exact(Step en u(w2n op)Eq Clock Site(or_intror Kind)).
Qed.
End Qbmj.
Module Qbmk.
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
Import QnD QhU QcC Qbbw Qbc2 Qbbv Qnf QbRv Qbfv QbbO Qbm8 Qbbk Qbbl Qbmj QbmA Qbm9 QZ QT Qag Qhv QaF Qaa FrameIterationWork QbU QfI QbR QaG QfE QQ QbF Qab Q3U QN Qar Qa3 QiA Qae Qru.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Ygvs(start s t:S)ev rec bs pl rows n bo arr tx log buf address msg fence first lo r0 p:YfY start bs pl rows n bo arr tx log buf address msg fence first lo t ->YE s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YwK ev rec s t ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->Yyi t r0 p ->YKe t p msg ->Yyi s r0 p/\YKe s p msg.
Proof.
intros(((B&Xs) &_) & (owns&Rt&_) &_)A C((((Et&Ct&_) &_) &Obs) &Ptr&Extra&Dom&Be&Glob&Low)W(e0&rt&tl& (E0&R0&Sp) &Edge)Loss.
destruct B as(e&r&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(Ev&Cur&_).
unfold YE in Ev,Et;rewrite Et in Ev;injection Ev as<-.
rewrite Ct in Cur;injection Cur as<-.
destruct(Xs ev rec tail(conj Et(conj Ct Spill)))as((l&X) &_).
pose proof(proj1(proj2(proj1(proj2 X))))as Full.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
destruct Rt as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&_).
change(w2n hp<=scratchStart)in Hi.
assert(Key:FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr"))by(apply Glob;now left).
assert(Chain:YaI s ev rec tail).
{ exact(conj A(conj C(Yqp t s ev rec _ _ Spill(proj1(YqF _ _ _ _ _ N))(fun a H=>eq_sym(Obs a H))))). }
assert(Prev:Yzu s tail).
{ refine(Yf88 t s root stack ev rec tail hp N Full Hp(eq_sym Dom)_ _ _).
- intros low(h&PH&Bound);exists h;rewrite<-Key;auto.
- intros a Above;symmetry;apply Obs;split;[now right|].
intro Eq;rewrite Eq,Yo in Above by(pose proof(w2n_lt ev);lia);lia.
- intros p1 r1 a _ _ Bound;symmetry;apply Low;lia. }
unfold YE in E0;rewrite Et in E0;injection E0 as<-;rewrite Ct in R0;injection R0 as<-.
pose proof(Ymq t ev rec _ Spill _ Sp)as Eq;injection Eq as<-.
split;[exists ev,rec,tail;auto|].
destruct(YgWF root stack ev rec tail r0 p N Edge)as(prev&I&Fit&Bound&Pos).
destruct(Ymt _ _ _ _ _ N p prev I)as(Above0&Fp).
assert(High:YpO s t ev).
{ intros q H;apply Obs;split;[now right|].
intro Eq1;rewrite Eq1,Yo in H by(pose proof(w2n_lt ev);lia);lia. }
pose proof(Prev p prev I)as Pk.
destruct Loss as[(ws&item&b&len&c&j&Cache&Alloc&Rest)|(l0&Slot&Tiny)].
- left;exists ws,item,b,len,c,j;split;[|exact(conj(Y3U s t ev p prev High Fp Above0 Pk b len Alloc)Rest)].
destruct Cache as(h&H&Aligned&Cap&Floor&Ready).
unfold Yn in Hp,H;rewrite Hp in H;injection H as<-.
exists hp;split;[unfold Yn;rewrite<-Key;exact Hp|].
refine(conj Aligned(conj Cap(conj Floor _))).
refine(YiR t s hp hp ws item Ready(N.le_refl _) (eq_sym W) (eq_sym Dom) (eq_sym Be)_).
intros base bytes q Region Within;symmetry;apply Low.
pose proof(YlB t hp ws item Floor Ready base bytes Region);unfold YA in Within;lia.
- destruct Pk as(tab&k&n1&o&cap&size&stride&Tab&_& (A1&B1&D&E&F) & (v&data&count&max&V&_&_&Room&_) &Lower&Above&_).
specialize(Above v V).
pose proof Fp as(_&Roof&_);change(w2n p+280<=2965299200)in Roof.
assert(Keep:forall q i,w2n prev<=w2n q ->w2n q+i<=w2n p+280 ->Yj t q i=Yj s q i).
{ intros q i H End;unfold Yj;apply High;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite Keep in Slot by lia;rewrite V in Slot;injection Slot as<-.
rewrite Keep in Tiny by lia;right;exists v;auto.
Qed.
Lemma Ygvt(start x y:S)bs pl rows n bo arr tx log buf address msg fence first lo r0 p:mapped x ->YVL x y ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo y ->Yyi y r0 p ->YKe y p msg ->YyT x y(fun _ _ t _=>Yyi t r0 p/\YKe t p msg).
Proof.
intros M Launch Post Edge Loss.
destruct(YgXC x y M Launch)as(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&En&Hr&_&Suffix).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj En(conj Hr(conj _ Suffix))))))))).
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite En;exact M).
destruct Suffix as[(v&_&Fin)|(exn&z&u&_&Z&Err&Catch&Fin)].
- split;[exact(Ygvo y t r0 p(eq_sym Fin)Edge)|].
change(YKe(Yl t)p msg);rewrite<-Fin;exact Loss.
- pose proof(YI _ _ _ _ Hr Mh)as Mt.
destruct(YgWt start t y z u exn bs pl rows n bo arr tx log buf address msg fence first lo Mt Z Err Catch Fin Post)as(ev&rec&A&C&W).
refine(Ygvs start t y ev rec bs pl rows n bo arr tx log buf address msg fence first lo r0 p Post A C W _ Edge Loss).
rewrite(f_equal globals Fin:globals y=globals u),<-(f_equal globals Z:globals z=globals t).
assert(Mz:mapped z)by(change(mapped(Yl z));rewrite Z;exact Mt).
exact(Yap _ _(proj1 ws_pointer_after_init) (YwF,z)(proj1 Mz)eq_refl _ _ Catch).
Qed.
Lemma Ygvu(start a y:S)bs pl rows n bo arr tx log buf address msg fence first lo r0 p:mapped a ->YVL(dec_clock a)y ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo y ->Yv6 start a bs tx msg fence first ->YVK bs tx msg fence first a ->YxN a msg ->Yyi y r0 p ->YKe y p msg ->YyT(dec_clock a)y(fun _ h t _=>Yyi t r0 p/\YKe t p msg/\YYS h t pl bs msg r0 p/\ FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws")).
Proof.
intros M Launch Post Res Saved Clear Edge Loss.
destruct(Ygvt start(dec_clock a)y bs pl rows n bo arr tx log buf address msg fence first lo r0 p M Launch Post Edge Loss)as(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&En&Hr& (Park&Damage) &Suffix).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj En(conj Hr(conj(conj Park(conj Damage(conj _ _)))Suffix))))))))).
- destruct(Yguo start a t r0 p bs pl tx msg fence first Res Saved Clear Damage)as[No|[(ev&Act&Fail)|Fail]].
+left;intro E;exact(No(Ygvo h a r0 p(eq_sym En)E)).
+right;left;exists ev;split.
*unfold YE;rewrite(f_equal globals En:globals h=globals a);exact Act.
*intro Hi;apply Fail;intros q Above;rewrite<-(f_equal memory En:memory h=memory a);exact(Hi q Above).
+right;right;intro Keep;apply Fail;change(cache_step(Yl h)t pl bs msg)in Keep;rewrite En in Keep;exact Keep.
- assert(Mh:mapped h)by(change(mapped(Yl h));rewrite En;exact M).
exact(Yap _ _(proj1 ws_pointer_after_init) (Yh(Yax(w2n b)),h) (proj1 Mh) (proj1(Yaj _ _(proj1 ws_pointer_after_init)Yz(Ybg(YaX(dec_clock a))pc)_ _(proj1 M)eq_refl Path))_ _ Hr).
Qed.
End Qbmk.
Module Qbml.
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
Import QhU QbY3 Qbbw Qnf Qbm8 Qbbk Qbmj Qbmk QgB Qag Qcw Qge Ql3 QaF FrameIterationWork QQ Qac QJ Qab QY QN Qaz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma child_catch_as_handler(h u:S):evaluate(YxA,h)=(None,u) ->exists z v exn,Yl z=Yl h/\FLOOKUP(locals z)(strlit "err")=Some exn/\ evaluate(YwF,z)=(None,v) /\Yl v=Yl u.
Proof.
intros Run.
destruct(YbM _ _ h u None Run Logic.I)as(vs&p&ls&rt&rv&last&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval h)[Var Local(strlit "err2")]=Some vs)in Args.
pose proof Args as Original.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals h)(strlit "err2"))as[ex|];[injection Args as<-|discriminate Args].
set(z:=set_locals(FUPDATE(locals h)(strlit "err",ex))h).
assert(Arg:FLOOKUP(locals z)(strlit "err")=Some ex).
{ unfold z;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|No];[reflexivity|contradiction No;reflexivity]. }
exists z,(set_locals(locals z)last),ex;split;[reflexivity|split;[exact Arg|split;[|reflexivity]]].
assert(V:extra.OPT_MMAP(eval z)[Var Local(strlit "err")]=Some[ex])by(cbn[extra.OPT_MMAP eval];rewrite Arg;reflexivity).
unfold YwF;rewrite evaluate_eqn;cbn[evaluate_body];rewrite V.
change(code z)with(code h);change(clock z)with(clock h).
unfold YxA in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite Original,Look in Run;rewrite Look.
destruct(clock h=?0);[discriminate Run|].
rewrite fix_clock_evaluate in Run|-*.
change(set_locals ls(dec_clock z))with(set_locals ls(dec_clock h)).
rewrite Body in Run|-*.
destruct(negb _);[discriminate Run|reflexivity].
Qed.
Definition Ygvv(x y:S)r p msg(Q:S->S->Prop):Prop:=exists mid ep en z result,reached YR x Ybq mid/\ Yl mid=Yl x/\evaluate(epilogue_call,mid)=(None,ep) /\ eval ep YlE=Some(ValWord(n2w 0)) /\Yl en=Yl ep/\ reached YR x Qcw.finish_body en/\ evaluate(Qcw.finish_body,en)=(Some result,z) /\ ((exists rv,result=panSem.Return rv/\Yl y=Yl z) \/exists exn,result=Exception(strlit "EvmErr")exn) /\ (forall a,w2n a+8<=scratchStart ->memory y a=memory z a) /\ Q en z/\Yyi z r p/\YKe z p msg.
Lemma Ygvw(start x y:S)bs pl rows n bo arr tx log buf address msg fence first lo r p:mapped x ->YgOm x y ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo y ->Yyi y r p ->YKe y p msg ->Ygvv x y r p msg(fun _ _=>True).
Proof.
intros M(mid&fin&ep&en&z&At&X&Done&End&Go&Y&Epi&Test&Arm&Eval&Same&Visit&Exit)Post Edge Damage.
assert(Fy:Yl y=Yl fin)by(rewrite Y;reflexivity).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Arm Visit))as Hit.
exists mid,ep,en,z.
destruct Exit as[(rv&Return&Frame)|(exn&Throw&h&u&Hz&Catch&U)].
- pose proof(eq_trans Fy Frame)as F.
exists(panSem.Return rv);do 5(split;[assumption|]);refine(conj Hit(conj Return(conj(or_introl(ex_intro _ rv(conj eq_refl F)))_))).
split;[intros a _;rewrite(f_equal memory F:memory y=memory z);reflexivity|].
split;[exact Logic.I|].
split;[exact(Ygvo y z r p(eq_sym F)Edge)|].
change(YKe(Yl z)p msg);rewrite<-F;exact Damage.
- exists(Exception(strlit "EvmErr")exn);do 5(split;[assumption|]);refine(conj Hit(conj Throw(conj(or_intror(ex_intro _ exn eq_refl))_))).
destruct(child_catch_as_handler h u Catch)as(q&v&err&Q&Arg&Call&V).
pose proof(eq_trans Q Hz)as Z.
pose proof(eq_trans(eq_trans Fy U)(eq_sym V))as F.
pose proof(YI _ _ _ _ Throw(path_mapped _ _ _ _ M Hit))as Mz.
destruct(YgWt start z y q v err bs pl rows n bo arr tx log buf address msg fence first lo Mz Z Arg Call F Post)as(ev&rec&A&C&W).
split;[exact(proj2(proj2(proj2(proj2(proj2(proj2 W))))))|].
split;[exact Logic.I|].
refine(Ygvs start z y ev rec bs pl rows n bo arr tx log buf address msg fence first lo r p Post A C W _ Edge Damage).
rewrite(f_equal globals F:globals y=globals v),<-(f_equal globals Z:globals q=globals z).
assert(Mq:mapped q)by(change(mapped(Yl q));rewrite Z;exact Mz).
exact(Yap _ _(proj1 ws_pointer_after_init) (YwF,q)(proj1 Mq)eq_refl _ _ Call).
Qed.
End Qbml.
Module Qbmm.
Import QcR QdV.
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
Import QLn Qbm7 QbmF QbmH QbmI QbY3 Qbbq Qbgk QbmP Qbjw QbmT QbmG Qbbw QoD QbWa Qfk QbWZ Qbmh Qnf Qzw Qbge Qbfw Qt4 QbmL QXe QC8 QbmA Qbml QbmO QZ QgB QT Qcw Qge Qan Ql3 QaF Qaa FrameIterationWork QaJ QaE QQ Qa9 Qac Qai QJ Qab QY QN QG Qd2 Qaz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma child_catch_as_handler(h u:S):evaluate(YxA,h)=(None,u) ->exists z v exn,Yl z=Yl h/\FLOOKUP(locals z)(strlit "err")=Some exn/\ evaluate(YwF,z)=(None,v) /\Yl v=Yl u.
Proof.
intros Run.
destruct(YbM _ _ h u None Run Logic.I)as(vs&p&ls&rt&rv&last&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval h)[Var Local(strlit "err2")]=Some vs)in Args.
pose proof Args as Original.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals h)(strlit "err2"))as[ex|];[injection Args as<-|discriminate Args].
set(z:=set_locals(FUPDATE(locals h)(strlit "err",ex))h).
assert(Arg:FLOOKUP(locals z)(strlit "err")=Some ex).
{ unfold z;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|No];[reflexivity|contradiction No;reflexivity]. }
exists z,(set_locals(locals z)last),ex;split;[reflexivity|split;[exact Arg|split;[|reflexivity]]].
assert(V:extra.OPT_MMAP(eval z)[Var Local(strlit "err")]=Some[ex])by(cbn[extra.OPT_MMAP eval];rewrite Arg;reflexivity).
unfold YwF;rewrite evaluate_eqn;cbn[evaluate_body];rewrite V.
change(code z)with(code h);change(clock z)with(clock h).
unfold YxA in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite Original,Look in Run;rewrite Look.
destruct(clock h=?0);[discriminate Run|].
rewrite fix_clock_evaluate in Run|-*.
change(set_locals ls(dec_clock z))with(set_locals ls(dec_clock h)).
rewrite Body in Run|-*.
destruct(negb _);[discriminate Run|reflexivity].
Qed.
Import lemmas.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Definition Ygvx(x y:S) (Q:S->S->Prop):Prop:=exists mid ep en z result,reached YR x Ybq mid/\ Yl mid=Yl x/\evaluate(epilogue_call,mid)=(None,ep) /\ eval ep YlE=Some(ValWord(n2w 0)) /\Yl en=Yl ep/\ reached YR x Qcw.finish_body en/\ evaluate(Qcw.finish_body,en)=(Some result,z) /\ ((exists rv,result=panSem.Return rv/\Yl y=Yl z) \/exists exn,result=Exception(strlit "EvmErr")exn) /\ (forall a,w2n a+8<=scratchStart ->memory y a=memory z a) /\ Q en z.
Lemma Ygvy(start x y:S)bs pl rows n bo arr tx log buf address msg fence first lo:mapped x ->YgOm x y ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo y ->Ygvx x y(fun _ _=>True).
Proof.
intros M(mid&fin&ep&en&z&At&X&Done&End&Go&Y&Epi&Test&Arm&Eval&Same&Visit&Exit)Post.
assert(Fy:Yl y=Yl fin)by(rewrite Y;reflexivity).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Arm Visit))as Hit.
exists mid,ep,en,z.
destruct Exit as[(rv&Return&Frame)|(exn&Throw&h&u&Hz&Catch&U)].
- pose proof(eq_trans Fy Frame)as F.
exists(panSem.Return rv);do 5(split;[assumption|]);refine(conj Hit(conj Return(conj(or_introl(ex_intro _ rv(conj eq_refl F)))_))).
split;[intros a _;rewrite(f_equal memory F:memory y=memory z);reflexivity|].
exact Logic.I.
- exists(Exception(strlit "EvmErr")exn);do 5(split;[assumption|]);refine(conj Hit(conj Throw(conj(or_intror(ex_intro _ exn eq_refl))_))).
destruct(child_catch_as_handler h u Catch)as(q&v&err&Q&Arg&Call&V).
pose proof(eq_trans Q Hz)as Z.
pose proof(eq_trans(eq_trans Fy U)(eq_sym V))as F.
pose proof(YI _ _ _ _ Throw(path_mapped _ _ _ _ M Hit))as Mz.
destruct(YgWt start z y q v err bs pl rows n bo arr tx log buf address msg fence first lo Mz Z Arg Call F Post)as(ev&rec&A&C&W).
split;[exact(proj2(proj2(proj2(proj2(proj2(proj2 W))))))|].
exact Logic.I.
Qed.
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Local Abbreviation G:=(Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Layout:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation Good:=(fun x:S=>YfW x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Boundary:=(YBB bs pl rows n bo arr tx log buf address msg fence first lo start).
Local Abbreviation body:=(Qcw.finish_body).
Theorem Ygvz x y:mapped x ->G x ->Layout x ->Layout y ->Good x ->Boundary x ->YeW bs tx msg fence first x ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->w2n bs<=w2n fence ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->evaluate(YR,dec_clock x)=(None,y) ->~cache_step x y pl bs msg ->Ygvx(dec_clock x)y(fun _ _=>True) ->Ygvx(dec_clock x)y(fun en z=>YgvG en z pl bs/\ exists ptr,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord ptr) /\Yj en ptr 16=panSem.Word(n2w 2)).
Proof.
intros Mx Gx Cx Cy GoodX Bx Ready Fit Before After Low Addr Fence Pl Bo Iter NoCache(mid&ep&en&z&result&At&X&Epi&Test&Same&Hit&Run&Exit&Tail&_).
exists mid,ep,en,z,result;do 9(split;[assumption|]);pose proof(Ywm bs pl rows n bo arr tx log buf address msg fence first lo x(dec_clock x)eq_refl GoodX)as Old.
destruct(Ygv1 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb x mid ep en Mx Gx Cx Bx Old Fit Before After Low Addr X Epi Test Same)as(Me&Ge&Ce&H&R&Cache&Rows).
assert(Write:YgvG en z pl bs).
{ refine(YgvH start x y en z bs pl rows n bo arr tx log buf address msg fence first lo kb Mx Iter Cx Cy Cache _ NoCache).
intros q End;apply Tail.
destruct(proj1(proj1(proj1(proj2(proj2 Bx)))))as(hp&_&_&_&_&_&Cap&BT&TF&FM&MF&FH&_).
change(w2n hp<=scratchStart)in Cap;lia. }
split;[exact Write|].
destruct Rows as(child&rec&parent&prev&kind&message&rest&Chain&Link&Nk&Ahead&Cur&Tag&JointRows).
destruct(classic(kind=n2w 2))as[->|Kind];[exists rec;auto|].
destruct(Ygv2 start bs pl rows n bo arr tx log buf msg fence first packet address x en child rec _ parent prev kind message Bx H Chain Link)as(Act&LinkEn).
exfalso;refine(YgvI bs pl rows n bo arr tx log buf address msg fence first lo start head x en z child rec parent prev kind message rest result cell dir floor packet stop kb Bx Chain H Before After Me Ge _ Act Cur LinkEn Ahead Fence Pl Bo Ce Kind _ Run Write).
2:{ destruct Exit as[(rv&T&_)|E];[left;now exists rv|now right]. }
assert(L:YhG bs pl rows n bo arr tx log buf address msg fence first lo mid).
{ apply(YyH bs pl rows n bo arr tx log buf address msg fence first lo(dec_clock x)mid X).
destruct Old as((_&Active) &_).
destruct(Active child(proj1 Chain))as(prior&Reg&Fl&_);exists prior;exact(conj Reg Fl). }
pose proof(Yay _ _ _ _ At)as Cut;change(clock mid<=clock x-1)in Cut.
destruct Bx as(Sep&Bank&Joint).
destruct(Ygv3 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x mid ep en(path_mapped _(dec_clock x)_ _ Mx At) (Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid X Gx)Ge L Fit Before After Low Addr X ltac:(lia)Sep Bank Joint Ready Epi Test Same)as[(Entry&Live)|(ptr&Rc&Two)].
- exact Entry.
- rewrite Cur in Rc;injection Rc as<-;rewrite Tag in Two;exfalso;apply Kind;now injection Two.
Qed.
End Cleanup.
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Local Abbreviation G:=(Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Layout:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation Good:=(fun x:S=>YfW x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Boundary:=(YBB bs pl rows n bo arr tx log buf address msg fence first lo start).
Local Abbreviation body:=(Qcw.finish_body).
Definition Ygw0 x en z:Prop:=YgvG en z pl bs/\ exists child rec parent prev message result rest,Ysr x en child rec parent prev(n2w 2)message rest/\ YDw bs pl rows n bo arr tx log buf msg fence first en/\ evaluate(body,en)=(Some result,z) /\ YRD head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address en z child rec parent prev message result.
Theorem Ygw1 x y:mapped x ->G x ->Layout x ->Layout y ->Good x ->Boundary x ->YeW bs tx msg fence first x ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->w2n bs<=w2n fence ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->evaluate(YR,dec_clock x)=(None,y) ->~cache_step x y pl bs msg ->Ygvx(dec_clock x)y(fun _ _=>True) ->Ygvx(dec_clock x)y(Ygw0 x).
Proof.
intros Mx Gx Cx Cy GoodX Bx Ready Fit Before After Low Addr Fence Pl Bo Iter NoCache Lost.
destruct(Ygvz start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb x y Mx Gx Cx Cy GoodX Bx Ready Fit Before After Low Addr Fence Pl Bo Iter NoCache Lost)as(mid&ep&en&z&result&At&X&Epi&Test&Same&Hit&Run&Exit&Tail& (Write&ptr&Rc&Two)).
exists mid,ep,en,z,result;do 9(split;[assumption|]);pose proof(Ywm bs pl rows n bo arr tx log buf address msg fence first lo x(dec_clock x)eq_refl GoodX)as Old.
destruct(Ygv1 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb x mid ep en Mx Gx Cx Bx Old Fit Before After Low Addr X Epi Test Same)as(Me&Ge&Ce&H&R&Cache&Rows).
split;[exact Write|].
destruct(Y0n start x ep en(proj1(proj2 Bx))Test Same H)as(child&rec&parent&prev&kind&message&rest&Target).
pose proof Target as(Chain&Link&Nk&Fc&Rlo&Rhi&Ahead&Fr&Gap&Act&Cur&Lk).
rewrite Cur in Rc;injection Rc as<-;rewrite(proj1(proj2(proj2 Lk)))in Two;injection Two as ->.
assert(Flow:(exists rv,result=panSem.Return rv) \/exists ex,result=Exception(strlit "EvmErr")ex).
{ destruct Exit as[(rv&T&_)|E];[left;now exists rv|now right]. }
pose proof(Ygv8 start x en en child rec parent prev rest bs pl rows n bo arr tx log buf address msg fence first lo Bx Chain H eq_refl Fr)as Bank0.
assert(L:YhG bs pl rows n bo arr tx log buf address msg fence first lo mid).
{ apply(YyH bs pl rows n bo arr tx log buf address msg fence first lo(dec_clock x)mid X).
destruct Old as((_&Active) &_).
destruct(Active child(proj1 Chain))as(prior&Reg&Fl&_);exists prior;exact(conj Reg Fl). }
pose proof(Yay _ _ _ _ At)as Cut;change(clock mid<=clock x-1)in Cut.
destruct Bx as(Sep&Bank&Joint).
pose proof(Ygv4 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x mid ep en(path_mapped _(dec_clock x)_ _ Mx At) (Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid X Gx)Ge L Fit Before After Low Addr X ltac:(lia)Sep Bank Joint Ready Epi Test Same)as Entry.
exists child,rec,parent,prev,message,result,rest;refine(conj Target(conj Entry(conj Run _))).
apply NNPP;intro Fail.
assert(Le:YhG bs pl rows n bo arr tx log buf address msg fence first lo en).
{ destruct Ce as(w&t&ls&_&_&_&_&_&_&prior& (rn&State) &Floor).
exists prior;split;[now exists rn,ls|exact Floor]. }
pose proof(YgvP x en z head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address child rec parent prev message result rest Me Ge Le Fit Before After Low Addr Bank0 Entry Target Flow Run Fail)as Keep.
destruct Write as(ws&item& (hp&_&_&_&Base&_) &Early&Tab&EndTab&Bad).
unfold sourceBase in Base.
destruct Bad as[Change|(i&I&Change)];apply Change;unfold Yj;apply Keep;try(cbn in I);rewrite Yo by(pose proof(w2n_lt bs);lia);lia.
Qed.
End Cleanup.
Theorem Ygw2 input ctxt s0 k lower sys head pre t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let lo:=w2n packet+96 in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YR(dec_clock pre) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->Yal bs tx ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre ->storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb ->YBB bs pl rows n bo arr tx log buf address msg fence first lo start pre ->YeW bs tx msg fence first pre ->YfW pre bs pl rows n bo arr tx log buf address msg fence first lo -> ~Ygvx(dec_clock pre)t(Ygw0 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address pre).
Proof.
intros D start main lo M0 Base Sys SysIter U P Time PL Before After Output Array Height SP Nib OriginHead StorageOrder Fit Low Addr Pl Bo G Layout Bx Ready GoodX(mid&ep&en&z&result&At&X&Epi&Test&Same&Hit&Run&Exit&Tail&Q).
destruct Q as(Write&child&rec&parent&prev&message&ret&rest&Target&Entry&Finish&Normal).
rewrite Run in Finish;injection Finish as<-.
pose proof Target as(Chain&Link&Nk&Fc&Rlo&Rhi&Ahead&Fr&Gap&Act&Cur&Lk).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Sys)SysIter)as Mp.
pose proof(Ywm bs pl rows n bo arr tx log buf address msg fence first lo pre(dec_clock pre)eq_refl GoodX)as Old.
destruct(Ygv1 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb pre mid ep en Mp G Layout Bx Old Fit Before After Low Addr X Epi Test Same)as(Me&Ge&Ce&H&R&Cache&Rows).
pose proof(Ygv8 start pre en en child rec parent prev rest bs pl rows n bo arr tx log buf address msg fence first lo Bx Chain H eq_refl Fr)as Bank0.
assert(Flow:(exists rv,result=panSem.Return rv) \/exists ex,result=Exception(strlit "EvmErr")ex).
{ destruct Exit as[(rv&T&_)|E];[left;now exists rv|now right]. }
destruct Layout as(w&t0&items&Work0&_&_&_&_&_&prior& (rn&Data) &Base0).
assert(L:YhG bs pl rows n bo arr tx log buf address msg fence first lo pre).
{ exists prior;split;[now exists rn,items|exact Base0]. }
pose proof(YgqQ bs pl rows n bo arr tx log buf msg fence first address lo mid ep(path_mapped _ _ _ _ Mp At) (YyH bs pl rows n bo arr tx log buf address msg fence first lo pre mid X L)Before After Low Addr Epi)as Restore.
pose proof(Yhg pre mid en tx msg(YgP pre mid tx msg X) (Yhg mid ep en tx msg Restore(YgP ep en tx msg Same)))as Calls.
assert(Matched:Yj pre child 112=panSem.Word message).
{ apply NNPP;intro Bad;apply(YgWV pre(proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto. }
destruct Write as(ws&item&C&Early&Tab&EndTab&Bad).
destruct Ce as(w1&t1&ls&Work&_&_&_&Pref&_).
destruct(live_cache_unique en ws item w1 t1 C(proj1 Pref))as(-> & ->).
assert(BaseWs:88<=w2n ws).
{ destruct C as(_&_&_&_&Bound&_);unfold sourceBase in Bound;lia. }
pose proof(Ygvk ws input ctxt s0 k lower sys head pre en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest D Work BaseWs ltac:(lia)ltac:(lia)M0 Base Sys(reached_trans _ _ _ _ _ _ SysIter Hit)U P Time PL Before After Output Array Height SP Nib OriginHead StorageOrder(proj1(proj2 Bx))H Calls R(proj1 Ready child(proj1 Chain))Matched Entry Target Normal Bank0 Pl Bo Flow)as Keep.
destruct Bad as[Change|(i&I&Change)];apply Change;unfold Yj;apply Keep;try(cbn in I);rewrite Yo by(pose proof(w2n_lt bs);lia);lia.
Qed.
End Qbmm.
Module Qbmn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QyS QbVj QhU QcC Qbaz QbiT Qbbk Qbbp QbOJ QC8 QbmA Qbmi Qag QlQ Qfb QaF FrameIterationWork QbU QQ QbF Qbd Qb9 QJ Qab Qaj Q3U QY QN Qar QgC QG Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Lemma Ygw3(s t:S)hp ws item pl bs msg:w2n pl<=w2n msg ->w2n pl<=w2n ws ->Yaz s ws item ->Yk9 pl bs msg item ->Yn s hp ->Yn t hp ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->cache_step s t pl bs msg.
Proof.
intros PM PW Cache Loc Ptr Top W D B Words.
exists hp,ws,item,item;split;[exact Ptr|split;[exact Cache|split;[exact Loc|split;[intros X Away _;exact Away|]]]].
destruct Cache as(h&H&Al&Max&Low&Ready).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
exists hp;refine(conj Top(conj Al(conj Max(conj Low _)))).
refine(YiR s t hp hp ws item Ready(N.le_refl _)W D B _).
intros base bytes a Region Fit.
pose proof(YlB s hp ws item Low Ready base bytes Region).
change(w2n Yy)with scratchStart in Max.
unfold YA in Fit;apply Words;[|lia].
destruct Region as[(-> &_)|I];[lia|destruct(Loc base bytes I);lia].
Qed.
Lemma Ygw4(s t:S)hp ws item pl bs msg:w2n pl<=w2n msg ->w2n pl<=w2n ws ->Yaz s ws item ->Yk9 pl bs msg item ->Yn s hp ->Yn t hp ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n pl<=w2n a ->w2n a+8<=scratchStart ->memory t a=memory s a) ->cache_step s t pl bs msg.
Proof.
intros PM PW Cache Loc H Top W D B Keep.
refine(Ygw3 s t hp ws item pl bs msg PM PW Cache Loc H Top W D B _).
destruct Cache as(h&Ptr&_&Max&_).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
change(w2n hp<=scratchStart)in Max;intros a L R;apply Keep;lia.
Qed.
Theorem Ygw5 input ctxt s0 k(x t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb r p j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->mapped x ->reached QG.entry_call start YR(dec_clock x) ->Yh6 start pl ->w2n pl+64<=w2n bs ->Yv6 start x bs tx msg fence first ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yyi t r p ->YYS x t pl bs msg r p ->YrY(dec_clock x)t j Ygo7 ->YrY(dec_clock x)t j Ygo9.
Proof.
intros D start M Mx At Digits PL(((ev&rec&tail&root&stack&Live&Nest&Spill&_) &_) &Chain) (ws&item&_&_&PW&_&Loc& (Cache&_) &_)Edge Bad[Finish|(pc&op&u&Pc&Fetch&Site&Call&End&Other)];[now left|right].
set(en:=Ybg(YaX(dec_clock x))pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Ar.
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(Chain ev rec tail(conj Ev(conj Cur Spill)))as(_& (_&_&_&_&_&_&_&BT&TF&FM&_) &_).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcS x ev rec Live)as Low.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Hit.
destruct(YgUh op Ar)as(Check&Price).
pose proof(YUT input ctxt s0 k en u ev rec(w2w op)D Hit Price Fetch Mx Fr Gap Live Call)as Bank.
assert(Bt:YdL x t ev rec).
{ refine(Ysc x u t ev rec _ Bank).
change(Yx(Yl t)=Yx(Yl u));now rewrite End. }
refine(Ygvl x t ev rec tail root stack r p pl bs msg(conj Ev(conj Cur Spill))Nest(proj1(proj1 Bt))(proj2 Bt)_ Edge Bad).
change(cache_step x(Yl t)pl bs msg);rewrite End.
assert(Placed:Ycp en)by(exists ev,rec;exact(conj Fr(conj Low(conj Gap(proj1 Live))))).
destruct(YgJR input ctxt s0 k en u op pl D M Hit Ar Fetch Call Digits Placed)as(_&Keys&_&_&Mem).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
pose proof Cache as(hp&H&_).
refine(Ygw4 en u hp ws item pl bs msg ltac:(lia)ltac:(lia)Cache Loc H _ _ Dom Be Mem).
- unfold Yn;rewrite Keys by(cbn;tauto);exact H.
- exact(Yap _ _(proj1 ws_pointer_after_init) (Yz,en) (proj1 Mx)eq_refl _ _ Call).
Qed.
End Qbmn.
Module Qbmo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbSc QbVj QhU Qbaz QbiT QbiU QbiX Qfk QbiY QgG QeD Qnf QbRt Qbbp QC8 QbWV Qbmn QbmA Qbmi QcM Qag Qaw QZy QlQ Qfb Qan QaF Qcn FrameIterationWork QbU QaG QaE QwR Qm8 QQ QWk QmL QbF Qbd Qir QaA Qb9 QCI Qlk QJ Qab Q3U QY QN QgC QG Qap Qae Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem Ygw6 input ctxt s0 clock0(x t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock clock0 s0 in let s:=dec_clock x in reached QG.entry_call start YR s ->mapped x ->Yv6 start x bs tx msg fence first ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->evaluate(YR,s)=(None,t) ->source_work YF YR s=Some k -> ~cache_step x t pl bs msg ->YrY s t k Ygo7.
Proof.
intros D start s At M(((ev&rec&tail&root&stack&Live&Nest&Spill&_) &_) &_) (ws&item&_&_&_&_&Loc& (Cache&_) &_)Run Work Bad.
pose proof(proj1 Live)as(Ev&Cur&_).
pose proof Cache as(hp&H&A&Max&_).
destruct(classic(YbE s t k))as[Finish|Go];[now left|right].
destruct(YlL s t k(proj1 M)Run Work)as[Finish|(pc&u&op&j&Pc&Fetch&Call&Grade&End&Cost)];[contradiction|].
set(en:=Ybg(YaX s)pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj(Yka YR s s t k pc(proj1 M)(reached_root _ _)Run Work Go Pc) (conj Call(conj End _))))).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcS x ev rec Live)as Low.
assert(Fail:~Ye5 en op).
{ intro Price;apply Bad.
change(cache_step x(Yl t)pl bs msg);rewrite End.
exact(Ygvm en u ev rec hp ws item pl bs msg op Cache Loc H Price Fetch M Fr Low Gap(proj1 Live)Call). }
split.
- destruct(YqV(w2n op))eqn:C;[|exact(YgBE op C)].
exfalso;exact(Fail(or_introl(YfKQ op C))).
- split;[intro E;exact(Fail(or_intror(or_introl E)))|].
split;[intro E;exact(Fail(or_intror(or_intror E)))|].
assert(No:~(w2n op=53 \/exists c,w2n op=YGu c)).
{ intro Test;apply Fail;left;right;right;right;destruct Test as[Hit|Hit];[now left|right;now left]. }
exact(conj(fun E=>No(or_introl E))(conj(fun E=>No(or_intror(ex_intro _ false E)))(fun E=>No(or_intror(ex_intro _ true E))))).
Qed.
Theorem Ygw7 input ctxt s0 k(x t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->mapped x ->reached QG.entry_call start YR(dec_clock x) ->Yh6 start pl ->w2n pl+64<=w2n bs ->Yv6 start x bs tx msg fence first ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb -> ~cache_step x t pl bs msg ->YrY(dec_clock x)t j Ygo7 ->YrY(dec_clock x)t j Ygo9.
Proof.
intros D start M Mx At Digits PL(((ev&rec&tail&root&stack&Live&Nest&Spill&_) &_) &Chain) (ws&item&_&_&PW&_&Loc& (Cache&_) &_)Bad[Finish|(pc&op&u&Pc&Fetch&Site&Call&End&Other)];[now left|right].
set(en:=Ybg(YaX(dec_clock x))pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Ar.
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(Chain ev rec tail(conj Ev(conj Cur Spill)))as(_& (_&_&_&_&_&_&_&BT&TF&FM&_) &_).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcS x ev rec Live)as Low.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Hit.
destruct(YgUh op Ar)as(Check&Price).
apply Bad.
change(cache_step x(Yl t)pl bs msg);rewrite End.
assert(Placed:Ycp en)by(exists ev,rec;exact(conj Fr(conj Low(conj Gap(proj1 Live))))).
destruct(YgJR input ctxt s0 k en u op pl D M Hit Ar Fetch Call Digits Placed)as(_&Keys&_&_&Mem).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
pose proof Cache as(hp&H&_).
refine(Ygw4 en u hp ws item pl bs msg ltac:(lia)ltac:(lia)Cache Loc H _ _ Dom Be Mem).
- unfold Yn;rewrite Keys by(cbn;tauto);exact H.
- exact(Yap _ _(proj1 ws_pointer_after_init) (Yz,en) (proj1 Mx)eq_refl _ _ Call).
Qed.
Theorem Ygw8 input ctxt s0 k(x t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped x ->reached QG.entry_call start YR(dec_clock x) ->FLOOKUP(globals x)Yeo=Some(ValWord kb) ->Y7 x ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n pl+64<=w2n bs ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbX start x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb -> ~cache_step x t pl bs msg ->YrY(dec_clock x)t j Ygo9 ->YrY(dec_clock x)t j YgoI.
Proof.
intros D start M At Key Arena Before After PL((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &_) &_) &Pre&_)BufHead Layout Bad[Finish|(pc&op&u&Pc&Fetch&Site&Call&End&Other)];[now left|right].
set(en:=Ybg(YaX(dec_clock x))pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj(conj Other _)_)))))).
all:pose proof(proj1 Live)as(Ev&Cur&_);destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_);pose proof(YcS x ev rec Live)as Low;pose proof(reached_trans _ _ _ _ _ _ At Site)as Hit;change(eval en Yar=Some(ValWord(n2w(w2n op))))in Fetch;intro Test.
all:apply Bad;change(cache_step x(Yl t)pl bs msg);rewrite End.
- destruct(YgoB input ctxt s0 k en u ev rec(w2n op)bs pl rows n bo arr tx log buf address msg fence first lo kb D Hit Test Fetch M Fr Gap Live(owned_packet_frame x en _ _ _ _ _ eq_refl Pre) (YjF start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)Key Call)as(ws&item&Cache&Late).
destruct Layout as(w&q&_&_&_&_&Loc& (Old&_) &_).
destruct(live_cache_unique en ws item w q Cache Old)as(-> & ->).
pose proof Cache as(h&H&_).
exists h,ws,item,item;split;[exact H|split;[exact Cache|split;[exact Loc|split;[intros X Away _;exact Away|exact Late]]]].
- destruct BufHead as(e&a0&tl&rt&st&L&_&_&_&_&Buf&_).
pose proof(proj1(proj1 L))as E;unfold YE in E,Ev;rewrite Ev in E;injection E as Eq;subst e.
destruct Pre as(_& (_&_&_&_&_&_&_&BT&TF&FM&_) &_).
destruct Layout as(ws&item&_&_&PW&_&Loc& (Cache&_) &_).
pose proof Cache as(hp&H&_).
pose proof Hit as HitSite;clear Hit.
assert(Facts:YdL en u ev rec/\ (forall key,List.In key[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals u)key=FLOOKUP(globals en)key) /\ forall a,w2n a+8<=scratchStart ->memory u a=memory en a).
{ destruct Test as[Hit|(rev&Hit)];rewrite Hit in Fetch.
- exact(conj(YfLC en u ev rec Fetch M Fr Gap Live Buf Arena Call) (proj2(YfLc en u ev rec Fetch M Fr Low Gap(proj1 Live)Buf Arena Call))).
- exact(conj(YfN9 input ctxt s0 k en u rev ev rec D HitSite Fetch M Fr Gap Live Buf Arena Call) (proj2(YfN7 input ctxt s0 k en u rev ev rec D HitSite Fetch M Fr Low Gap Live Buf Arena Call))). }
destruct Facts as(Bank&Keys&Keep).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
refine(Ygw4 en u hp ws item pl bs msg ltac:(lia)ltac:(lia)Cache Loc H _ _ Dom Be _).
+unfold Yn;rewrite Keys by(cbn;tauto);exact H.
+exact(Yap _ _(proj1 ws_pointer_after_init) (Yz,en) (proj1 M)eq_refl _ _ Call).
+intros a _;apply Keep.
Qed.
Theorem Ygw9 input ctxt s0 k(x t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->mapped x ->reached QG.entry_call start YR(dec_clock x) ->Y7 x ->Yli x ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbX start x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb -> ~cache_step x t pl bs msg ->YrY(dec_clock x)t j YgoI ->YrY(dec_clock x)t j YgoK.
Proof.
intros D start M Mx At Arena Meter Sponge PL((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &_) &_) &Pre&_)BufHead(ws&item&_&_&PW&_&Loc& (Cache&_) &_)Bad[Finish|(pc&op&u&Pc&Fetch&Site&Call&End&Other)];[now left|right].
set(en:=Ybg(YaX(dec_clock x))pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
destruct(classic(Ym8 en(w2n op)))as[Test|No].
2:{ destruct(YgDa en(w2n op)No(YgoL _ _ Other))as[In|(_&Fail)];[exact In|].
exfalso;exact(proj2(proj2(Yry x en Meter eq_refl))_ Fail). }
exfalso.
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcS x ev rec Live)as Low.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Hit.
destruct BufHead as(e&r0&tl&rt&st&L&_&_&_&_&Buf&_).
pose proof(proj1(proj1 L))as E;unfold YE in E,Ev;rewrite Ev in E;injection E as Eq;subst e.
change(eval en Yar=Some(ValWord(n2w(w2n op))))in Fetch.
destruct Pre as(_& (_&_&_&_&_&_&_&BT&TF&FM&_) &_).
pose proof Cache as(hp&H&_&Max&_).
pose proof(YT4 start en M(Yab guestAst _ s0 D)Hit)as KR.
destruct(YgDX input ctxt s0 k en u(w2n op)ev rec hp D Hit Test KR Mx Arena Live Buf Fetch Fr Low Gap H Max Call)as(_&Keys&Keep).
apply Bad.
change(cache_step x(Yl t)pl bs msg);rewrite End.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
refine(Ygw3 en u hp ws item pl bs msg ltac:(lia)ltac:(lia)Cache Loc H _ _ Dom Be _).
- unfold Yn;rewrite Keys by(cbn;tauto);exact H.
- exact(Yap _ _(proj1 ws_pointer_after_init) (Yz,en) (proj1 Mx)eq_refl _ _ Call).
- intros a A Bound;apply Keep;lia.
Qed.
End Qbmo.
Module Qbmp.
Import QcR QdV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QhU QbTm QcC Qbhi QbkJ QbkL Qbkd Qbkf QbZn QbSq QbSt QbWa QbTn QbWY Qfk QbWZ Qbbt QeD Qy7 QbRx Qnf QbWm Qzw QbhK Qbfw QbkB QbkM Qt4 QbOa Qbip Qbik Qbbp Qbim Qbio QbmD Qpu QbaU QbZf QbNy QC8 QbWV QbmA Qr2 QcM Qat QT Qag QZy Qd5 Qan Qy9 QbQy Qnn Qet Qcq QaF Qaa FrameIterationWork QbR QaG QbI QaE Qn2 QQ QbF Qac Qai QJ Qeq Qab QeK QY QN QG Qay Qae Qd2 Qas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import SourceSemantics Parameters.
Import Ast.
Import Parameters.
Import SourceSemantics.
Theorem YgwA input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 HostMemory=>Yj7 x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yem s ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybc start pl ->(exists p,reached main sys p head) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n(YD bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yar=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->G s ->FLOOKUP(globals s)Yeo=Some(ValWord kb) ->YeW bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->cache_step s t pl bs msg.
Proof.
intros D start G builder Live main M Base U P Sys Site Time(((Bank&Xs) &Chain) &_)Copy(Ix& (child&r&a&b&Fr&Lo&Gap&St&L) &_)Sponge Nib HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Target Layout.
destruct Bank as(ev&rec&tail&root&stack&Exec&N&Spill&_).
pose proof(proj1 Exec)as(Ev&Cur&_).
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
pose proof Layout as(ws&cache&items&Work&PW&Placed&Loc&Prefix&Sep&Rows).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YE in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
assert(Align:Yh4 s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold Yzc in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybs s ev 32)A). }
destruct(YFH s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Target ev E))as(cm&target&Ptr&Cell&SlotSafe&Account).
destruct(Ygqp input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b ws kb cache items cm target D M Base Sys Site Time U P Sponge Nib HeadPath(or_intror Early)PL KeyGap After O BA Low Fr Gap Align L Key(or_introl SlotSafe)Ptr Cell Account Work PW Placed Loc Prefix Sep Rows Before Fetch Call)as(_&_&RowsT&Pt&next&Ct&GapT&LocT&Carry).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&_).
pose proof(layout_head_cache start s bs pl rows n bo arr tx log buf address msg fence first lo kb Key Layout)as CacheHead.
destruct(YgDj input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower D M Base Sys Site Fr Gap Align L Time U P CacheHead Fetch Call)as((Xt&Obs) &_).
exists hp,ws,cache,next;exact(conj Hp(conj(proj1 Prefix)(conj Loc(conj(Carry hp Hp)(proj1 Ct))))).
Qed.
Theorem YgwB input ctxt s0 k lower sys head x t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb j:let s:=dec_clock x in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 HostMemory=>Yj7 x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YR s ->lower<=clock(snd(evaluate(main,sys))) ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbX start x ->Yli x ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybc start pl ->(exists p,reached main sys p head) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n(YD bs)+64<=w2n log ->w2n kb+128<=w2n pl ->G x ->FLOOKUP(globals s)Yeo=Some(ValWord kb) ->YeW bs tx msg fence first x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb -> ~cache_step x t pl bs msg ->YrY s t j saved_self_left ->YrY s t j Ygoi.
Proof.
intros s D start G builder Live main M Base U P Sys At Time Sep Bank Fuel Joint SP Nib HeadPath PL B After O BA Low KeyGap Early Before Key Ready Layout Bad Pending.
refine(Ygur x t j pl bs msg saved_self_left(fun v=>v=84)Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(YgwA input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb D M Base U P Sys(reached_trans _ _ _ _ _ _ At Site)Time(YAR start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq(YtZ start x en Eq Le Bank)Sep) (proj1(Yry x en Fuel Eq)) (YpD bs pl rows n bo arr tx log builder msg fence first s en Eq Joint)SP Nib HeadPath PL B After O BA Low KeyGap Early Fetch Call(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en Eq Before)_(Yn6 bs tx msg fence first x en Eq Ready) (YjF start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After Eq Layout)).
rewrite(f_equal globals Eq:globals en=globals s);exact Key.
Qed.
Theorem YgwC input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 HostMemory=>Yj7 x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YaI s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yem s ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->(exists p,reached main sys p head) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n(YD bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->G s ->FLOOKUP(globals s)Yeo=Some(ValWord kb) ->Ygg s tx ->Yb1 s bs tx ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->Yy7 s ev msg bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfW s bs pl rows n bo arr tx log buf address msg fence first lo ->cache_step s t pl bs msg.
Proof.
intros D start G builder Live main M Base U P Sys Site Time Chain N X C Copy(Ix& (child&r&a&b&Fr&Lo&Gap&St&L) &_)Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout((Res&Pack) &Clear&Capacity).
pose proof Layout as(ws&cache&initial&Work&PW&Placed&Loc&Prefix&Sep0&Rows0).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YE in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
assert(Align:Yh4 s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold Yzc in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybs s ev 32)A). }
destruct(YgSz s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix)Target)as(cm&target&Ptr&Cell&SlotSafe&Lookup).
destruct Target as(pm&addr&Ep&Ec&K0&_).
rewrite Ptr in Ep;injection Ep as<-;rewrite Cell in Ec;injection Ec as<-.
destruct(YkJ s ev rec 112 Fr Gap(proj1 X)eq_refl)as(_&_&_&Lev&_).
assert(Off112:YL3 ev(ev+n2w 112)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
cbn[List.In]in I;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YMC s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(Pack ev E))as(L0&Live0&Safe).
destruct(Yfyy s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial L0 Rows0 Live0)as(items&Rows&Both).
assert(Sep:Yhe bs pl bo tx log msg fence items cache).
{ intros base len c width J Seg;apply(Sep0 base len c width);[|exact Seg].
destruct J as[J|[J|[J|[J|[J|[J|[J|(row&Hit&S)]]]]]]];try tauto.
do 7 right;exists row;exact(conj(proj1(Both row Hit))S). }
pose proof(Ygr9 s bs tx msg fence first ev rec tail C(Res ev E))as RX.
destruct(Ygrh input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target(YcK s ev)items ws cache(ev+n2w 112)%w D M Base Sys Site Time U P Sponge Nib OriginHead Early PL KeyGap After O BA Low Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0 Work PW Placed Loc Prefix Sep Rows Before Fetch Call RX(fun q I=>Safe q(proj2(Both q I)))Off112 ltac:(lia)Lev)as(Stt&_).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Limit&_).
destruct(Ygrj input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target ws cache initial(ev+n2w 112)%w D M Base Sys Site Time U P Sponge Nib OriginHead HeadPath Early PL KeyGap After O BA Low Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0 Work PW Placed Loc Prefix Sep0 Rows0 Before Fetch Call Off112 ltac:(lia)Lev)as(_&_&_&_&_&next&Ct&_&_&Carry).
exists hp,ws,cache,next;exact(conj Hp(conj(proj1 Prefix)(conj Loc(conj(Carry hp Hp)(proj1 Ct))))).
Qed.
Theorem YgwD input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 HostMemory=>Yj7 x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YaI s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yem s ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->(exists p,reached main sys p head) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n(YD bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->G s ->FLOOKUP(globals s)Yeo=Some(ValWord kb) ->Ygg s tx ->Yb1 s bs tx ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->Ygmb s ev bs tx msg fence first ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfW s bs pl rows n bo arr tx log buf address msg fence first lo ->cache_step s t pl bs msg.
Proof.
intros D start G builder Live main M Base U P Sys Site Time Chain N X C Copy(Ix& (child&r&a&b&Fr&Lo&Gap&St&L) &_)Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout((Res&Pack) &Clear&Capacity).
pose proof Layout as(ws&cache&initial&Work&PW&Placed&Loc&Prefix&Sep0&Rows0).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YE in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
assert(Align:Yh4 s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold Yzc in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybs s ev 32)A). }
pose proof Target as(pm0&addr0&P0&C0&K0&Linit).
destruct(YFH s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (ex_intro _ pm0(ex_intro _ addr0(conj P0(conj C0(conj(or_intror K0)Linit))))))as(cm&target&Ptr&Cell&SlotSafe&Account).
rewrite Ptr in P0;injection P0 as<-;rewrite Cell in C0;injection C0 as<-.
destruct(YkJ s ev rec 112 Fr Gap(proj1 X)eq_refl)as(_&_&_&Lev&_).
assert(Off112:YL3 ev(ev+n2w 112)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
cbn[List.In]in I;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YMC s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(Pack ev E))as(L0&Live0&Safe).
destruct(Yfyy s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial L0 Rows0 Live0)as(items&Rows&Both).
assert(Sep:Yhe bs pl bo tx log msg fence items cache).
{ intros base len c width J Seg;apply(Sep0 base len c width);[|exact Seg].
destruct J as[J|[J|[J|[J|[J|[J|[J|(row&Hit&S)]]]]]]];try tauto.
do 7 right;exists row;exact(conj(proj1(Both row Hit))S). }
pose proof(Ygr9 s bs tx msg fence first ev rec tail C(Res ev E))as RX.
destruct(Ygr5 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target(YcK s ev)items ws cache(ev+n2w 112)%w D M Base Sys Site Time U P Sponge Nib OriginHead Early PL KeyGap After O BA Low Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0 Work PW Placed Loc Prefix Sep Rows Before Fetch Call RX(fun q I=>Safe q(proj2(Both q I)))Off112 ltac:(lia)Lev)as(Stt&_).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Limit&_).
destruct(Ygr7 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target ws cache initial(ev+n2w 112)%w D M Base Sys Site Time U P Sponge Nib HeadPath Early PL KeyGap After O BA Low Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0 Work PW Placed Loc Prefix Sep0 Rows0 Before Fetch Call Off112 ltac:(lia)Lev)as(_&_&_&_&_&next&Ct&_&_&Carry).
exists hp,ws,cache,next;exact(conj Hp(conj(proj1 Prefix)(conj Loc(conj(Carry hp Hp)(proj1 Ct))))).
Qed.
Theorem YgwE input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 HostMemory=>Yj7 x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YaI s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yem s ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->(exists p,reached main sys p head) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n(YD bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->G s ->FLOOKUP(globals s)Yeo=Some(ValWord kb) ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->YeW bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfW s bs pl rows n bo arr tx log buf address msg fence first lo ->cache_step s t pl bs msg.
Proof.
intros D start G builder Live main M Base U P Sys Site Time Chain N X C Copy Joint Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Older Above Packet Saved.
pose proof(proj1(proj1 X))as(E&_).
pose proof(proj2(proj2(proj1(proj1 Joint))))as Reads.
destruct(proj1 Saved ev E)as(pm&addr&Ptr&Cell& [K|K] &Place).
- refine(YgwC input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l D M Base U P Sys Site Time Chain N X C Copy Joint Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key(proj1(proj2 Saved))Reads Older Above Packet _).
exists pm,addr;auto.
- refine(YgwD input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l D M Base U P Sys Site Time Chain N X C Copy Joint Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key(proj1(proj2 Saved))Reads Older Above Packet _).
exists pm,addr;auto.
Qed.
Theorem YgwF input ctxt s0 k lower sys head x t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb j:let s:=dec_clock x in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 HostMemory=>Yj7 x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YR s ->lower<=clock(snd(evaluate(main,sys))) ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbX start x ->Yli x ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->(exists p,reached main sys p head) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n(YD bs)+64<=w2n log ->w2n kb+128<=w2n pl ->G x ->FLOOKUP(globals s)Yeo=Some(ValWord kb) ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->YfW x bs pl rows n bo arr tx log buf address msg fence first lo ->YeW bs tx msg fence first x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb -> ~cache_step x t pl bs msg ->YrY s t j Ygoi ->YrY s t j Ygol.
Proof.
intros s D start G builder Live main M Base U P Sys At Time Sep Bank Fuel Joint SP Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Before Key Older Above Stop Good Ready Layout Bad Pending.
refine(Ygur x t j pl bs msg Ygoi(fun v=>v=85)Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
destruct(YAR start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq(YtZ start x en Eq Le Bank)Sep)as(((H&Xs) &C) &_).
destruct H as(ev&rec&tail&root&stack&Exec&N&Spill&_).
pose proof(proj1 Exec)as(Ev&Cur&_).
pose proof(conj Ev(conj Cur Spill))as Chain.
destruct(Xs ev rec tail Chain)as((l&X) &_).
refine(YgwE input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l D M Base U P Sys(reached_trans _ _ _ _ _ _ At Site)Time Chain N X(C ev rec tail Chain) (proj1(Yry x en Fuel Eq)) (YpD bs pl rows n bo arr tx log builder msg fence first s en Eq Joint)SP Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en Eq Before)_ Older Above Stop(Yn6 bs tx msg fence first x en Eq Ready) (YjF start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After Eq Layout) (Ywm bs pl rows n bo arr tx log buf address msg fence first lo x en Eq Good)).
rewrite(f_equal globals Eq:globals en=globals s);exact Key.
Qed.
Theorem YgwG(start x t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo kb j:let s:=dec_clock x in mapped start ->reached QG.entry_call start YR s ->Y7 x ->YfW x bs pl rows n bo arr tx log buf address msg fence first lo ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbX start x ->Yli x -> ~cache_step x t pl bs msg ->YrY s t j Ygol ->YrY s t j saved_log_left.
Proof.
intros s M At Ax Good La Before After Sep Bank Fuel Bad Pending.
refine(Ygur x t j pl bs msg Ygol(fun v=>160<=v<=164)Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
pose proof(Ywm bs pl rows n bo arr tx log buf address msg fence first lo x en Eq Good)as Head.
pose proof(YjF start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq La)as Layout.
assert(Arena:Y7 en)by(change(Y7(Yl en));rewrite Eq;exact Ax).
pose proof(proj1(Yry x en Fuel Eq))as Copy.
assert(Ready:YgGT en bs pl rows n bo arr tx log buf address msg fence first lo).
{ destruct(classic(YgGT en bs pl rows n bo arr tx log buf address msg fence first lo))as[Yes|No];[exact Yes|].
exfalso;apply(YgKy en bs pl rows n bo arr tx log buf address msg fence first lo(proj1 Head)(proj1(proj2 Head))).
refine(YgKu start en bs pl rows n bo arr tx log buf address msg fence first lo kb Layout _ No).
intro Scr;apply No;exact(YgGU en bs pl rows n bo arr tx log buf address msg fence first lo Scr). }
pose proof(reached_trans _ _ _ _ _ _ At Site)as R.
pose proof(path_mapped _ _ _ _ M R)as Men.
pose proof(YtZ start x en Eq Le Bank)as Bn.
destruct(YAR start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq Bn Sep)as(((B&Xs) &_) & (P&Rt&_) &_).
destruct B as(ev&rec&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
assert(Buf:Yad en ev).
{ destruct Bn as(e&rr&tl&rt&st&L' &_&_&_&_&Buf&_).
pose proof(proj1(proj1 L'))as E;unfold YE in E,Ev.
rewrite Ev in E;injection E as<-;exact Buf. }
destruct(Yvr en ev Buf Arena(Copy ev Ev))as(H32&H64&Gas&Align&_).
pose proof(Ybs en ev 16)as H16.
pose proof(ex_intro _ _(conj H32 Align):YdH en ev)as Al.
destruct(YgCM start en u root stack ev rec tail l(w2n op)_ _ M R Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as((St&Obs) &_).
destruct Layout as(ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&Rows).
destruct Prefix as(Cache&Apart&KeyBuf&hp&old&fresh&warm&Lay&Sep0).
pose proof X as(_& (Act&_) &_&L88).
pose proof(YgGQ en ev rec l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm ws item Act L88 Ev(proj1 Ready)Cache Lay)as Storage.
destruct(Y7R start en u root stack ev rec tail l(w2n op)_ _ hp _ Storage M R Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as(_&Bs&Ts&Keep&_&stop&Ptr&A&Bounds).
destruct(evaluate_invariants _ _ _ _ Call)as(D&_&Be&_).
exists hp,ws,item,item;split;[exact(proj1 Lay)|split;[exact Cache|split;[exact Loc|split;[intros F Away _;exact Away|]]]].
destruct Cache as(h&H&_&_&Low&C).
pose proof(proj1 Lay)as H0;unfold Yn in H,H0;rewrite H0 in H;injection H as<-.
exists stop;split;[exact Ptr|split;[exact A|split;[exact(proj2 Bounds)|split;[exact Low|]]]].
refine(YiR en u hp stop ws item C(proj1 Bounds)_ D Be _).
- exact(Yap _ _(proj1 ws_pointer_after_init) (Yz,en)(proj1 Men)eq_refl _ _ Call).
- intros base len a Region Fit;apply Keep;right;exists base,len;auto.
Qed.
End Qbmp.
Module Qbmq.
Import Qm0.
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
Import Qbm7 QbY3 QbWa QbWZ QeD QbRx Qnf Qzw Qbfw QbbO Qbit QbmD Qbmm Qbmo Qbmp QC8 QbWV QbmA Qat QT Qaw QZy Qcw Qan Qcn FrameIterationWork Qa5 Qcs QaE Qn2 Qbr QaR QQ QaI Qa9 Qb8 Qac Qai QaA QJ QY QN QgC QG Qap Qay Qd2 Qas.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Local Abbreviation G:=(Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Layout:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation Good:=(fun x:S=>YfW x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Boundary:=(YBB bs pl rows n bo arr tx log buf address msg fence first lo start).
Local Abbreviation body:=(Qcw.finish_body).
Local Abbreviation Valid:=(fun x:S=>Layout x/\G x/\Good x/\Boundary x/\ YeW bs tx msg fence first x/\Y7 x/\Yli x/\FLOOKUP(globals x)Yeo=Some(ValWord kb)).
Lemma YgwH input ctxt s0 k sys lower(a b:S)j:let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n(YD bs)+64<=w2n log ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->reached QG.entry_call start driver head ->mapped head ->mapped start ->Yh6 start pl ->w2n pl+64<=w2n bs ->w2n YG<=w2n pl ->w2n kb+128<=w2n pl ->Ybc start pl ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Yal bs tx ->lo<=w2n stop ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n tx+72<=w2n address ->Qbr.driver_prefix head a ->Yan Yaq a=true ->evaluate(YR,dec_clock a)=(None,b) ->source_work YF YR(dec_clock a)=Some j ->Valid a ->Yfh bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock b) -> ~cache_step a b pl bs msg ->YbE(dec_clock a)b j \/YVL(dec_clock a)b.
Proof.
intros main Sys Path Unpaired Pairs TimeSys KeyGap D Start Seen Mh Mstart Digits PL SP Kpl Nib OutOrder BA Limit OrderK Len Fit Before After Addr P O I W Va Post Writer.
apply Ygow.
pose proof Va as(La&Ga&GoodA& (Sep&Bank&Joint) &Ready&Arena&Fuel&Key).
pose proof(proj1(proj2(proj2 Ready)))as Read.
pose proof(proj2(proj1(proj2 Ga)))as Fields.
pose proof(proj1 Sep)as ReservedHead.
destruct(Ye8 a O)as(w&Enter&Pos&Cl).
pose proof(reached_trans _ _ _ _ _ _ Seen(Yck head a P))as Loop.
assert(AtA:reached QG.entry_call start YR(dec_clock a))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Enter Pos Cl)).
pose proof(path_mapped _ _ _ _ Mh(Yck head a P))as Ma.
rewrite Start in AtA,ReservedHead,La,Sep,Bank,Mstart,Digits,Sys,Unpaired,Pairs,Nib.
pose proof(reached_trans _ _ _ _ _ _ Path(Yck head a P))as Sub.
pose proof(reached_child _ _ _ _ _ _ Sub(while_body_run _ _ _ w Enter Pos Cl))as MainIter.
refine(Yguz input ctxt s0 k sys lower a b bs pl rows n bo arr tx log buf address msg fence first lo kb j D Sys MainIter Unpaired Pairs TimeSys ltac:(lia) (Yn6 bs tx msg fence first a(dec_clock a)eq_refl Ready) (proj1(proj2 Ga)) (Ywm bs pl rows n bo arr tx log buf address msg fence first lo a(dec_clock a)eq_refl GoodA)Before After(YjF _ a(dec_clock a)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl La)Post(YXf(set_clock k s0)bs pl rows n bo arr tx log buf address msg fence first lo a Sep) (YtZ _ a(dec_clock a)eq_refl ltac:(change(clock a-1<=clock a);lia)Bank)Joint Writer _).
refine(YgwG(set_clock k s0)a b bs pl rows n bo arr tx log buf address msg fence first lo kb j Mstart AtA Arena GoodA La Before After Sep Bank Fuel Writer _).
refine(YgwF input ctxt s0 k lower sys head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb j D Mstart(Yab guestAst _ s0 D)Unpaired Pairs Sys MainIter TimeSys Sep Bank Fuel Joint SP Nib(Yj3 input ctxt s0 k sys driver head D Sys Path) (ex_intro _ driver Path)PL Before After OutOrder BA Limit KeyGap Kpl Ga Key Addr ltac:(lia)Len GoodA Ready La Writer _).
refine(YgwB input ctxt s0 k lower sys head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb j D Mstart(Yab guestAst _ s0 D)Unpaired Pairs Sys MainIter TimeSys Sep Bank Fuel Joint SP Nib(ex_intro _ driver Path)PL Before After ltac:(lia)BA ltac:(lia)KeyGap Kpl Ga Key Ready La Writer _).
refine(Ygux input ctxt s0 k sys lower a b bs pl rows n bo arr tx log buf address msg fence first lo kb j D Sys MainIter Unpaired Pairs TimeSys ltac:(lia)Fields Before After La Sep Bank Joint Ready Writer _).
refine(Yguv input ctxt s0 k sys lower a b bs pl rows n bo arr tx log buf address msg fence first lo kb j D Sys MainIter Unpaired Pairs TimeSys Before After Fields Key Kpl PL La Sep Bank Joint Fuel Writer _).
refine(Ygut input ctxt s0 k sys lower a b bs pl rows n bo arr tx log buf address msg fence first lo kb j D Sys(reached_child _ _ _ _ _ _ Sub(while_body_run _ _ _ w Enter Pos Cl))Unpaired Pairs TimeSys ltac:(lia)Before After KeyGap Sep Bank Joint La Fuel Writer _).
refine(Ygw9 input ctxt s0 k a b bs pl rows n bo arr tx log buf address msg fence first lo kb j D Mstart Ma AtA Arena Fuel SP PL Sep Bank La Writer _).
refine(Ygw8 input ctxt s0 k a b bs pl rows n bo arr tx log buf address msg fence first lo kb j D Ma AtA Key Arena Before After PL Sep Bank La Writer _).
refine(Ygw7 input ctxt s0 k a b bs pl rows n bo arr tx log buf address msg fence first lo kb j D Mstart Ma AtA Digits PL ReservedHead La Writer _).
exact(Ygw6 input ctxt s0 k a b bs pl rows n bo arr tx log buf address msg fence first lo kb j D AtA(path_mapped _ _ _ _ Mh(Yck head a P))ReservedHead La I W Writer).
Qed.
Lemma YgwI input ctxt s0 k sys lower(a b:S):let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n(YD bs)+64<=w2n log ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->reached QG.entry_call start driver head ->mapped head ->mapped start ->Yh6 start pl ->w2n pl+64<=w2n bs ->w2n YG<=w2n pl ->w2n kb+128<=w2n pl ->Ybc start pl ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Yal bs tx ->lo<=w2n stop ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n tx+72<=w2n address ->Qbr.driver_prefix head a ->Yan Yaq a=true ->evaluate(YR,dec_clock a)=(None,b) ->Yan Yaq b=true ->Valid a ->Layout b ->Boundary b ->88<=w2n log ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence -> ~cache_step a b pl bs msg ->YVL(dec_clock a)b.
Proof.
intros main Sys Path Unpaired Pairs TimeSys KeyGap D Start Seen Mh Mstart Digits PL SP Kpl Nib OutOrder BA Limit OrderK Len Fit Before After Addr P O I N Va Lb PostB Low Pl Bo NoCache.
destruct(YaD YF YR(dec_clock a))as(j&W).
destruct(YgwH input ctxt s0 k sys lower a b j Sys Path Unpaired Pairs TimeSys KeyGap D Start Seen Mh Mstart Digits PL SP Kpl Nib OutOrder BA Limit OrderK Len Fit Before After Addr P O I W Va(proj2(proj2 PostB))NoCache)as[Finish|Launch];[|exact Launch].
pose proof Va as(La&Ga&GoodA& (Sep&Bank&Joint) &Ready&Arena&Fuel&Key).
destruct(Ye8 a O)as(w&Enter&Pos&Cl).
pose proof(path_mapped _ _ _ _ Mh(Yck head a P))as Ma.
pose proof(reached_trans _ _ _ _ _ _ Path(Yck head a P))as Sub.
pose proof(reached_child _ _ _ _ _ _ Sub(while_body_run _ _ _ w Enter Pos Cl))as MainIter.
exfalso;pose proof(QbY3.continuing_cleanup(dec_clock a)b j Ma I N Finish)as Clean.
assert(Fence:w2n bs<=w2n fence).
{ destruct(proj1(proj1 Ga))as(_&_&_&_&_&_&_&BT&TF&_);lia. }
subst start.
apply(Ygw2 input ctxt s0 k lower sys head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb D Mstart(Yab guestAst _ s0 D)Sys MainIter Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib(Yj3 input ctxt s0 k sys driver head D Sys Path)OrderK Fit Low Addr Pl Bo Ga La(conj Sep(conj Bank Joint))Ready GoodA).
refine(Ygw1(set_clock k s0)head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb a b Ma Ga(proj1 Va)Lb GoodA(proj1(proj2(proj2(proj2 Va))))Ready Fit Before After Low Addr Fence Pl Bo I NoCache _).
exact(Ygvy(set_clock k s0) (dec_clock a)b bs pl rows n bo arr tx log buf address msg fence first lo Ma Clean(proj1 PostB)).
Qed.
End Cleanup.
End Qbmq.
Module QyE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaC QZQ QcC Qjn QbOJ Qat Q70 QbS Qa9 QaQ Qar Qau Qay Qae Qa7 Qcx.
Open Scope N_scope.
Import alignment.
Import Parameters.
  Definition YdI(msg:word 64)item p k:=YV item p k/\w2n msg+176<=w2n p.
Lemma YgwJ {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet stop ws item h:let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in let owns:=Yai base packet stop in sourceBase<=w2n ws ->w2n ws+40<=w2n bs ->Yal bs tx ->Yn s h ->YbY s h ws item ->Yk9 pl bs msg item ->YZ s bs tx msg fence first owns ->YZ s bs tx msg fence first(YdI msg item) ->YbQ s ws item(YD bs)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first.
Proof.
intros base owns Low End(L&U)H Ready Loc Base High.
destruct(Yrg s bs tx msg fence first _ _ Base High)as(hp&os&fs&ws0&Ptr&Al&Max&Bt&Tf&Fm&Mf&Fh&Bs&Ts&Bl&Tx&Warm&Gr&ND&Bounds).
assert(hp=h)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst hp.
assert(Band:forall b k,Yop ws item b k -> (88<=w2n b/\w2n b+k<=w2n bs) \/YdI msg item b k).
{ intros b k[(-> & ->)|J];[left;unfold sourceBase in Low;lia|].
destruct(Loc b k J)as[(_&E)|After];[|right;exact(conj J After)].
destruct Ready as(_&_&_&_&Start&_&Wide&Live).
pose proof(YhH s h _ _ _ _ Live Start Wide b k J);left;lia. }
assert(Key:YfYS ws item bs).
{ intros b k I;specialize(Band b k I);unfold YdI,YU in*;lia. }
refine(conj(ex_intro _ h(conj H(conj Al(conj Max(conj Low Ready)))))(conj Key(conj _ _))).
- intros b k J;specialize(Key b k J);unfold YU in*;lia.
- exists h,os,fs,ws0;split.
+do 13(split;[assumption|]);split;[|split;[exact ND|intros b k J;exact(Bounds b k(or_introl(or_introl J)))]].
split;[|exact(proj2 Gr)];intros q I;split;[exact(proj1(proj1 Gr q I))|].
intros b k p len J;exact(proj2(proj1 Gr q I)b k p len(or_introl(or_introl J))).
+intros q I b k p len J S.
destruct(Band b k J)as[(B&E)|A];[|exact(proj2(proj1 Gr q I)b k p len(or_intror A)S)].
assert(Q:owns(n2w 88)(w2n bs+80-88))by(left;left;left;do 5 right;auto).
pose proof(proj2(proj1 Gr q I)_ _ p len(or_introl Q)S)as Apart.
unfold YU in*;change(w2n(n2w 88:word 64))with 88 in Apart;lia.
Qed.
End QyE.
Module Qbmr.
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
Import extra.
Import HostMemory.
Import QhU QcC Qfk QC8 QbmA QZ Qag FrameIterationWork QQ Qcv Qgg QN Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbmO Qcx Qa5 Qbr QaR Qab Qae QaQ QbS Qar.
Definition YgwK(s:S) (packet:word 64):Prop:=forall ws item,Yaz s ws item ->forall b len,YV item b len ->YU b len packet 96.
Lemma YgwL(s:S)bs packet ws item:YbY s bs ws item ->w2n bs<=w2n packet ->YgwK s packet.
Proof.
intros C Bound w next(hp&_&_&_&Low&K& (_&Slot) &_&_&B&W&St&T).
pose proof C as(Key& (_&At) &_&_&B' &W' &S' &T').
rewrite K in Key;injection Key as<-.
rewrite Slot in At;injection At as Same.
pose proof(Yrl s bs item(conj B'(conj W'(conj S'(YKF _ _ _ _ _ _ T')))))as X.
pose proof(Yrl s hp next(conj B(conj W(conj St(YKF _ _ _ _ _ _ T)))))as Y.
rewrite Same in Y;rewrite X in Y;subst next.
intros b len Seg;left;pose proof(YlB s bs _ item Low C b len(or_intror Seg));lia.
Qed.
Lemma YgwM(s t:S)bs tx msg fence first owns packet stop pl:YZ s bs tx msg fence first(Yai owns packet stop) ->w2n packet+96<=w2n stop ->YgwK s packet ->cache_step s t pl bs msg ->YgwK t packet.
Proof.
intros(h&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds)Size Old(hp&ws&item&next&Ptr&C&Loc&Carry&New)w q Live b len Seg.
destruct(live_cache_unique t ws next w q New Live)as(-> & ->).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
specialize(Bounds packet(w2n stop-w2n packet)(or_intror(conj eq_refl eq_refl))).
assert(A:Yau(fun c k=>c=packet/\k=96)item).
{ intros c k d j(-> & ->)Sg;specialize(Old ws item C d j Sg);unfold YU in*;lia. }
destruct(Carry _ A ltac:(intros c k(-> & ->);lia)packet 96 b len(conj eq_refl eq_refl)Seg);unfold YU;auto.
Qed.
Lemma YgwN(start head:S)bs pl rows n bo arr tx log buf address msg fence first owns packet stop lower:YgwK head packet ->w2n packet+96<=w2n stop -> (forall x,Qbr.driver_prefix head x ->Yan Yaq x=true ->lower<clock x ->mapped x/\YZ x bs tx msg fence first(Yai owns packet stop) /\ exists kb,storage_layout start x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb) -> (forall x y,Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<clock y ->YgwK x packet ->YgvG x y pl bs ->~cache_step x y pl bs msg ->YgwK y packet) ->forall x,Qbr.driver_prefix head x ->Yan Yaq x=true ->lower<clock x ->YgwK x packet.
Proof.
intros Seed Size Ready Write x Pr;induction Pr as[|a b P IH On Step];intros Again Lt.
- exact Seed.
- pose proof(evaluate_clock _ _ _ _ Step)as Time;change(clock b<=clock a-1)in Time.
specialize(IH On ltac:(lia)).
destruct(Ready a P On ltac:(lia))as(M&Tables&kb&A).
destruct(classic(cache_step a b pl bs msg))as[Keep|Fail].
+exact(YgwM a b bs tx msg fence first owns packet stop pl Tables Size IH Keep).
+apply(Write a b P On Step Again Lt IH);[|exact Fail].
destruct(Ready b(prefix_next _ _ _ P On Step)Again Lt)as(_&_&kb' &B).
destruct A as(ws&item&L&W&PW&Placed&Loc&C&Rest).
destruct B as(w&next&_&_&_&_&_& (New&_) &_).
pose proof(proj1 C)as Cache.
pose proof Cache as(hp&Ptr&_&_&_&K& (_&At) &_&Base&_).
pose proof New as(_&_&_&_&_&Kw&_).
pose proof(Yap _ _(proj1 ws_pointer_after_init) (YR,dec_clock a) (proj1 M)eq_refl _ _ Step)as Eq.
change(FLOOKUP(globals b)(strlit "ws")=FLOOKUP(globals a)(strlit "ws"))in Eq.
rewrite Eq,K in Kw;injection Kw as<-.
destruct Placed as(_&_&_&tab&_&_&_&_&Id&End&_).
unfold Yj in At;rewrite Id in At;injection At as ->.
exists ws,item;refine(conj Cache(conj PW(conj Base(conj End _)))).
apply NNPP;intro Same;apply Fail.
pose proof(descriptor_same a b ws item next Cache New Same)as E;subst next.
exists hp,ws,item,item;refine(conj Ptr(conj Cache(conj Loc(conj _ New)))).
intros X Away _;exact Away.
Qed.
End Qbmr.
Module Qbms.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjC QxN Qjr QbVo QbNF QbYV QYy QbW9 QbYu QC8 Qat QT QU QbZ QbI3 Qan Qah QSv QRR QaE Qgy QtX QQ QbO Qa9 Qac Qai QJ Qb0 Qeq QgS Qab QY QaL QN QG Qay Qak.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem YgwO input ctxt s0 k sys ex ef v lower ws row kb bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->Ya5 start ws ->Yo1 ex ws row kb bs pl rows n bo arr tx log builder msg fence first ->Yam ex bs pl rows n bo arr tx log builder msg fence first ->Yf5 ex tx(YD bs) ->Yb1 ex bs tx ->Yal bs tx ->Ya ex(strlit "addr")target ->Yec ex bs tx target ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->Yo1 ef ws row kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys Visit U P Time Sponge Work Prefix RM C Idx Order Addr Mode Run.
pose proof(QY.reached_trans _ _ _ _ _ _ Sys Visit)as At.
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
assert(Get:reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_account)en).
{ eapply QY.reached_trans;[exact Visit|rewrite Sh;exact In]. }
assert(CacheZ:Yo1 z ws row kb bs pl rows n bo arr tx log builder msg fence first).
{ pose proof(Yp8 ex en ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Prefix)as Cen.
split.
- exact(YgJX input ctxt s0 k sys en z v1 lower ws row kb bs pl rows n bo arr tx log builder msg fence first D Sys Get U P Body ltac:(lia)Work Sponge target Kp Kb Kaddr(proj2 Cen)(proj1 Cen)).
- exact(Yfup input ctxt s0 k sys en z v1 lower ws row kb bs pl rows n bo arr tx log builder msg fence first D Sys Get U P Body ltac:(lia)Work Sponge target Kp Kb Kaddr(proj2 Cen)). }
destruct(Y7y input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(YjB ex en _ _ eq_refl C)Idxen Order Kaddr Key Body)as(RMz&Cz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
assert(RM1:Yam u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycr z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:Yf5 u1 tx(YD bs))by exact(YjB z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(Yp8 last1 ef ws row kb bs pl rows n bo arr tx log builder msg fence first Ft1).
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
pose proof(YgKD en2 z2 ws row kb bs pl rows n bo arr tx log builder msg fence first v2(Yp8 z en2 ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl CacheZ)C2(proj1 Order)(proj2 Order)Me2 Sk Body2)as Cache2.
apply(Yp8 last2 last1 ws row kb bs pl rows n bo arr tx log builder msg fence first Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
assert(Final:Yl last2=Yl u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _<-;reflexivity. }
exact(Yp8 u2 last2 ws row kb bs pl rows n bo arr tx log builder msg fence first Final(Yp8 z2 u2 ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache2)).
Qed.
Theorem YgwP address lo kb input ctxt s0 k sys ex ef v lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)buf msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YaB ex ev rec ->Yam ex bs pl rows n bo arr tx log builder msg fence first ->Yf5 ex tx(YD bs) ->Yb1 ex bs tx ->Yal bs tx ->Ya ex(strlit "addr")target ->Yec ex bs tx target ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->storage_layout start ex bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start ef bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start builder Sys Visit U P Time Sponge Gap After Stack RM C Idx Order Addr Mode Run(ws&row&items&Work&PW&Placed&Loc&Cache&Sep&Rows).
destruct(YgRC input ctxt s0 k sys ex ef v lower ev rec bs pl rows n bo arr tx log builder msg fence first target D Sys Visit U P Time Sponge Gap After Stack RM C Idx Order Addr Mode Run)as(_&_&R&_).
destruct(YgwO input ctxt s0 k sys ex ef v lower ws row kb bs pl rows n bo arr tx log builder msg fence first target D Sys Visit U P Time Sponge Work(conj Placed Cache)RM C Idx Order Addr Mode Run)as(Pt&Ct).
exists ws,row,items;exact(conj Work(conj PW(conj Pt(conj Loc(conj Ct(conj Sep(R _ _ _ _ _ Rows))))))).
Qed.
End Qbms.
Module Qbmt.
Import Qfk.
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
Import HostMemory.
Import asm.
Import Ast HostMemory.
Import extra.
Import alignment.
Import lemmas.
Import SourceSemantics Parameters.
Import QaC QcC QFe Qjn Qbl2 Qhb Qyx Q0e Qbk4 Qbmr QbmU QbYf QbYu Qbms QbOJ QFt QbNy QC8 QFh Qat QT QU QbZ QvH Qan Qvk QaE Qgy Qm4 QtX QlE Qey Qa9 Qai Qog QJ Qb0 Qeq Qab Qbi QaL QN Qar Qau QG Qay Qae Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YsV {F}(start s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb:=exists ws item L,Ya5 start ws/\w2n pl+64<=w2n ws/\ Ych s ws bs/\(Yk9 pl bs msg item/\forall b len,YV item b len ->w2n b+len<=lo-96 \/lo<=w2n b) /\ YbQ s ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ Yhe bs pl bo tx log msg fence L item/\ YbK s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L.
Lemma YVT {F}(start s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb:YsV start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros(ws&item&L&Work&PW&Placed& (Loc&_) &Rest).
exists ws,item,L;exact(conj Work(conj PW(conj Placed(conj Loc Rest)))).
Qed.
Section ScanStorageLayoutPrefix.
Lemma YgwQ {F}(start x y:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yl y=Yl x ->YsV start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YsV start y bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros Before After Eq(ws&item&L&Work&PW&Placed&Loc&C&Sep&Rows).
exists ws,item,L;refine(conj Work(conj PW(conj(YoJ x y ws bs Eq Placed)(conj Loc(conj _(conj Sep _)))))).
- exact(YcT x y ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Eq C).
- exact(YcW x y bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L Before After Eq Rows).
Qed.
End ScanStorageLayoutPrefix.
Section ScanFreshStorage.
Lemma YgwR {F}(start x y:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->fresh_step x y ->YsV start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YsV start y bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros Before After(hp&stop&Frame&Keys&Hi) (ws&item&items&Work&PW&Placed&Loc&Cache&Gap&Rows).
exists ws,item,items;refine(conj Work(conj PW(conj _(conj Loc(conj _(conj Gap _)))))).
- destruct Frame as[H Ptr Al Bounds _ _ D B Keep].
pose proof Cache as(_&_&_&top&_&_&_& (Ht&_&_&BT&TF&FM&MF&FH&_) &_).
unfold Yn in H,Ht;rewrite H in Ht;injection Ht as<-.
apply(Yhn x y ws bs item kb pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Cache Placed).
intros q _ Bound;apply Keep;lia.
- destruct Frame as[H Ptr Al Bounds _ _ D B Keep].
exact(Ygqd x y ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp stop Cache H Ptr Al Bounds Keys D B Keep).
- refine(Yxr x y hp stop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rows Frame _ Before After).
intros k[<-|[<-|[<-|[]]]];apply Keys;discriminate.
Qed.
End ScanFreshStorage.
Section ScanSetupStorage.
Lemma YgwS(start s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo kb:YsV start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->setup_data s bs pl rows n bo arr tx log buf address msg fence first lo t -> (forall ws,88<=w2n ws ->w2n ws+40<=w2n bs ->Yr1 s t ws bs) ->YsV start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros(ws&item&items&Work&PW&Placed&Loc&Cache&Gap&Rows) (R&C)Band.
exists ws,item,items;refine(conj Work(conj PW(conj _(conj Loc(conj(C ws item kb Cache)(conj Gap(R items Rows))))))).
destruct(Ylq s ws bs item(proj1 Cache)Placed)as(Low&Top).
apply(Yhn s t ws bs item kb pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Cache Placed).
intros q Bound;apply(Band ws Low Top q);lia.
Qed.
End ScanSetupStorage.
Section ScanSetupLookupStorage.
Theorem YgwT address lo kb input ctxt s0 k sys ex ef v lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)buf msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YaB ex ev rec ->Yam ex bs pl rows n bo arr tx log builder msg fence first ->Yf5 ex tx(YD bs) ->Yb1 ex bs tx ->Yal bs tx ->Ya ex(strlit "addr")target ->Yec ex bs tx target ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->YsV start ex bs pl rows n bo arr tx log buf address msg fence first lo kb ->YsV start ef bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start builder Sys Visit U P Time Sponge Gap After Stack RM C Idx Order Addr Mode Run(ws&row&items&Work&PW&Placed&Loc&Cache&Sep&Rows).
destruct(YgRC input ctxt s0 k sys ex ef v lower ev rec bs pl rows n bo arr tx log builder msg fence first target D Sys Visit U P Time Sponge Gap After Stack RM C Idx Order Addr Mode Run)as(_&_&R&_).
destruct(YgwO input ctxt s0 k sys ex ef v lower ws row kb bs pl rows n bo arr tx log builder msg fence first target D Sys Visit U P Time Sponge Work(conj Placed Cache)RM C Idx Order Addr Mode Run)as(Pt&Ct).
exists ws,row,items;exact(conj Work(conj PW(conj Pt(conj Loc(conj Ct(conj Sep(R _ _ _ _ _ Rows))))))).
Qed.
End ScanSetupLookupStorage.
Section ScanWorldStorage.
Lemma YgwU {F}(start x z:state 64 F)hp stop bs pl rows n bo arr tx log buf address msg fence first lo kb:let builder:=BuilderKeyBuffer buf in Yn x hp ->Yn z stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->memaddrs z=memaddrs x ->be z=be x -> (forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ws";strlit "bs";strlit "ts"] ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (forall ws item,Yaz x ws item ->forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a) ->YsV start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YsV start z bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros builder P T Al Span D B0 Keys Before After Keep(ws&item&items&Work&PW&Placed&Loc&Cache&Gap&Rows).
pose proof(Keep ws item(proj1 Cache))as Mem.
destruct(Ylq x ws bs item(proj1 Cache)Placed)as(Wlo&Floor).
pose proof Cache as(_&_&_&p&old&fresh&warm&Lay&_).
pose proof(Yde x hp p P(proj1 Lay))as E;subst p.
pose proof Lay as(_&_&_&BT&TF&FM&Top&FH&_).
assert(Bs:FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals x)(strlit "bs"))by(apply Keys;cbn;tauto).
assert(Ts:FLOOKUP(globals z)(strlit "ts")=FLOOKUP(globals x)(strlit "ts"))by(apply Keys;cbn;tauto).
exists ws,item,items;refine(conj Work(conj PW(conj _(conj Loc(conj _(conj Gap _)))))).
- apply(Yhn x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros q Low End;apply Mem;lia.
- pose proof Cache as((h&H&_&_&Base&Ready) &Clear&Buf&_).
pose proof(Yde x hp h P H)as E;subst h.
split.
+exists stop;refine(conj T(conj Al(conj(proj2 Span)(conj Base _)))).
refine(YiR x z hp stop ws item Ready(proj1 Span) (Keys(strlit "ws")ltac:(cbn;tauto))D B0 _).
intros b len a R C.
destruct(YlB x hp ws item Base Ready b len R)as(_&_&End).
unfold YA in C.
apply Mem;[|lia].
destruct R as[(-> &_)|Seg];[lia|].
destruct Ready as(_&_&_&Fit&Re).
pose proof(YtS x hp item Re b len Seg);lia.
+refine(conj Clear(conj Buf _)).
destruct Cache as(_&_&_&q&o&f&w&L&Sep).
pose proof(Yde x hp q P(proj1 L))as E;subst q.
exists stop,o,f,w;split;[|exact Sep].
refine(YrP x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop o f w L T Al Span Bs Ts D B0 _).
intros a A;apply Mem;[pose proof(YJf x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A);lia|exact(YtT x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A)].
- pose proof Rows as(prior& (rn&_&_&_&_&_&_&Ext&_) &_).
refine(YgsY x z bs pl rows n bo arr tx first log _ address builder msg fence first lo hp old fresh warm items Rows Lay After D B0 _ Bs Ts _(ex_intro _ stop(conj T(conj Al Span)))).
+intros k I;apply Keys;cbn in I|-*;tauto.
+pose proof(proj1(Ext hp old fresh warm Lay))as Gr.
intros a[[B|[Tx|[M|(r&b&len&I&Seg&Cell)]]]|J];apply Mem;try solve[unfold YA in*;lia].
all:destruct(proj1(proj1 Gr r I))as(Base&Width&Wide&Rep);destruct(YcF x hp _ _ _ _ Rep Base Wide b len Seg)as(Lb&_&End);assert(Early:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;split;reflexivity);pose proof(proj2(proj1 Gr r I)_ _ _ _ Early Seg)as Away;unfold YA in Cell;unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away;lia.
Qed.
End ScanWorldStorage.
Lemma YgwV(start s:S)bs pl rows n bo arr tx log buf address msg fence first packet kb:storage_layout start s bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb ->YgwK s packet ->YsV start s bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb.
Proof.
intros(ws&item&L&Work&PW&Placed&Loc&C&Rest)Clear.
exists ws,item,L;refine(conj Work(conj PW(conj Placed(conj(conj Loc _) (conj C Rest))))).
intros b len Seg;destruct(Clear ws item(proj1 C)b len Seg);lia.
Qed.
Lemma YgwW(start s:S)bs pl rows n bo arr tx log buf address msg fence first packet kb:YsV start s bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb ->YgwK s packet.
Proof.
intros(ws&item&L&Work&PW&Placed& (Loc&Gap) &C&Rest)w q Live b len Seg.
destruct(live_cache_unique s ws item w q(proj1 C)Live)as(-> & ->).
unfold YU;destruct(Gap b len Seg);lia.
Qed.
End Qbmt.
Module Qbmu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh3 BBCopy QnS Qe4 QeD QT QkL Qd5 QaF Qa5 QbR QbI Qcs QQ QaI QbF Qbd Qai Qcj QJ Qab QeK QY QN QG Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Import QbTl Qn2 Qat Qe5 Qjv.
  Lemma YgwX start head x y lower cut bs pl rows n bo arr tx log buf address msg fence first lo:lower<=cut ->cut<=clock y ->YZ0 head x y ->YAZ start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->Yq6 head cut ->Yve start head x lower bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Le Time(pre&next&Prefix&On&_&_&Frame&_&_&Strict)Prior Credit.
exists cut,pre;exact(conj Le(conj Prefix(conj On(conj(N.le_lt_trans _ _ _ Time Strict)(conj Frame(conj Prior Credit)))))).
Qed.
Lemma Y7P start head x lower bs pl rows n bo arr tx log buf address msg fence first lo:Yve start head x lower bs pl rows n bo arr tx log buf address msg fence first lo ->Yfh bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first x/\ Yem x/\(forall op,~YgAa x op).
Proof.
intros(cut&pre&_&Prefix&On&Cut&Eq&Pre&Meter).
destruct(Pre pre Prefix On Cut)as(_&_&Joint).
pose proof(Meter pre Prefix On Cut)as Bound.
split;[exact(YpD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock pre)x Eq Joint)|].
change(Yl x=Yl pre)in Eq.
destruct(Yry pre x Bound Eq)as(Copy&_&Safe);exact(conj Copy Safe).
Qed.
Theorem YgwY start sys head a lower bs pl rows n bo arr tx log buf address msg fence first lo:let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz a ->lower<=clock(snd(evaluate(main,sys))) ->Yve start head a lower bs pl rows n bo arr tx log buf address msg fence first lo ->Y7 a/\Yem a/\ exists root stack ev rec tail l,nested_frames root stack((ev,rec)::tail) /\xinv ev rec tail l a/\ Ycx a bs tx msg fence first((ev,rec)::tail) /\Yad a ev/\YaI a ev rec tail.
Proof.
intros main M Base U P Sys Path At Time(cut&pre&Le&Prefix&On&Strict&Frame&Before&Past).
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Root.
destruct(Before pre Prefix On ltac:(lia))as(((Full&C) &_) & (ev&rec&tail&root&stack&X&N&Spill&_&_&Buffer&_) &_).
pose proof(proj1 X)as(Ev&Cur&_).
assert(Cs:YaI pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Cs)as((l&Xs) &_).
destruct(YjV pre a pre root stack ev rec tail l bs tx msg fence first N Frame(conj Xs(conj(C ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa&Ca&_).
pose proof(reached_trans _ _ _ _ _ _ Root(Yck head pre Prefix))as Visit.
pose proof(Yma start pre Yb7 lower M Base U P eq_refl Visit ltac:(lia))as Arena.
assert(Buf:Yad a ev)by(change(Yad(Yl a)ev);rewrite Frame;exact Buffer).
assert(Aa:Y7 a)by(change(Y7(Yl a));rewrite Frame;exact Arena).
pose proof(proj1(Yry pre a(Past pre Prefix On ltac:(lia))Frame))as Span.
split;[exact Aa|split;[exact Span|]].
exists root,stack,ev,rec,tail,l;refine(conj N(conj Xa(conj Ca(conj Buf _)))).
exact(conj(proj1(proj1(proj1 Xa)))(conj(proj1(proj2(proj1(proj1 Xa)))) (YhJ pre a ev rec _(f_equal memory Frame)Spill))).
Qed.
End Qbmu.
Module Qbmv.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QbJ QhK.
Local Opaque evaluate Yi guestAst.
Import QZ Qag Qo0 QdD QbAl QbAo QzL QCd Qab QbAp Qjz.
Theorem YgwZ {F}(s t:state 64 F)ev msg r:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yj s ev 112=panSem.Word msg ->YiO s msg ->evaluate(prologue,s)=(r,t) ->r<>Some Error ->FLOOKUP(globals t)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n").
Proof.
intros C E Ptr Q Run Good.
destruct(Yd88 s t ev msg r C E Ptr Q Good Run)as[(_&Same)|(mid&last&Prefix&_&Same&Dispatch&End)].
{ now rewrite(f_equal snd Same:globals t=globals s). }
rewrite(f_equal snd End:globals t=globals last),<-(f_equal snd Same:globals mid=globals s).
exact(Yap _ _(proj1 dispatch_journal_check)(Yk5,mid) (eq_trans(evaluate_code_invariant _ _ _ _ Prefix)C)(proj2 dispatch_journal_check)r last Dispatch).
Qed.
Theorem Ygwa {F}(s t:state 64 F)ev msg ret:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yj s ev 112=panSem.Word msg ->YiO s msg ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n").
Proof.
intros C Ev Ptr NoTransfer Run.
destruct(YVb _ _ _ C Run)as(en&z&before&last&Entry&Code&Inside&Path&Tail&End).
set(J:=fun u:state 64 F=>FLOOKUP(globals u)(strlit "journal_n")).
assert(Same:forall u v,Yl u=Yl v ->J u=J v)by(intros u v E;exact(f_equal J E)).
assert(Body:forall r,evaluate(prologue,en)=(r,z) ->r<>Some Error ->J z=J s).
{ intros r B Good;rewrite<-(Same _ _ Entry);apply(YgwZ en z ev msg r Code);try assumption.
- rewrite(f_equal globals Entry:globals en=globals s);exact Ev.
- unfold Yj;rewrite(f_equal memory Entry:memory en=memory s);exact Ptr.
- change(YiO(Yl en)msg);rewrite Entry;exact NoTransfer. }
assert(Cb:code before=Yi).
{ rewrite<-(evaluate_code_invariant _ _ _ _ Tail),<-(f_equal code End:code t=code last),(evaluate_code_invariant _ _ _ _ Run);exact C. }
change(J t=J s);rewrite(Same _ _ End).
unfold J at 1;rewrite(Yap _ _(proj1 catch_journal_checked)(Y6u,before)Cb(proj2(proj2 catch_journal_checked))_ _ Tail).
change(J before=J s).
destruct Path as[(v&B&_&S)|(err&handler&B&_&S&Ch&H)].
- rewrite(Same _ _ S);apply(Body _ B);discriminate.
- unfold J at 1;rewrite(Yap _ _(proj1 catch_journal_checked)(Y2w,handler)Ch(proj1(proj2 catch_journal_checked))_ _ H).
change(J handler=J s);rewrite(Same _ _ S);apply(Body _ B);discriminate.
Qed.
End Qbmv.
Module Qbmw.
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
Import QbdZ Q4j Qbdm QZ QT Qag Qa2 QbZ QQT Qcq Qc1 Qaa QbL Qao QbR QaG Q2m QuB Qm4 QQ QbF QgE QpT Qac Qab Qaj Qjm Qk6 QN Qld QTU Qas Qbmv.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition stable:= [strlit "journal";strlit "journal_cap";strlit "ws";strlit "bs";strlit "ts"].
Local Example stable_keys:forallb(fun key=>forallb(Qag.entry_ok key YeWe)(functions guestAst) &&keeps_key key YeWe Ybm)stable=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ygwb(s t:S)ev rec tail root stack:YaI s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->mapped s ->Y7 s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Ypu s ev rec ->message_site s t ev rec ->evaluate(Ybm,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->forall key,List.In key(journal_key::stable) ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros Chain Nest Ms Ga Fr0 Gap0((Ev&Old&Emp0&_) &_)Between(site&last&msg&fp' &sp' &R&Launch&Cm&Valid&S0&Fp' &Low&High&SpRec&G&Addr&Stor&Outer&Up&Older&Qt&Args&Zero&Mark&Keys&Len)Run key[<-|Other].
2:{ pose proof(proj1(forallb_forall _ _)stable_keys key Other)as Check;apply andb_true_iff in Check as[Closed Checked].
exact(Yap _ _ Closed(Ybm,s)(proj1 Ms)Checked _ _ Run). }
destruct Ga as(hp&fp&sp& (Hp&Fp&Sp) &Order).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in S0;injection S0 as<-.
destruct(Ygc6 Ybm s site last msg _(proj1 Ms)Cm R Launch)as(en&opened&frame&ready&endcall&rv&LocalOpen&M&K&Data&Open&After&AF&Scalars&Resumed&Last&Slots).
pose proof(path_mapped _ _ _ _ Ms R)as Msite.
assert(Gen:globals en=globals s|+ (strlit "scratch_ptr",ValWord msg))by(rewrite<-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:YaH en hp fp msg)by(unfold YaH;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:YbA hp fp msg).
{ destruct Order as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 msg=true)by(apply YKR;rewrite(proj2 Ms)in Valid;exact Valid).
unfold YbA;repeat split;assumption||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
pose proof Order as(_&Limit&Floor&_).
pose proof P as(_&Fe&Se).
pose proof(path_mapped _ _ _ _ Ms LocalOpen)as Me.
pose proof(YHr en opened ev msg fp msg _ frame Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybs en msg 120)Open)as CodeRoom.
assert(Em:empty_word en)by(unfold empty_word;rewrite Gen;destruct Emp0 as(w&W);exists w;rewrite FLOOKUP_UPDATE;exact W).
assert(Prev:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gen,FLOOKUP_UPDATE;exact Old).
assert(Cont:Yq0 en)by(exists rec;exact Prev).
assert(Before:w2n msg<=w2n ev)by lia.
destruct(Y7x en opened ev fp msg frame(proj1 Me)Ee Fe Se Floor Low Before Fr0 Open)as(child& -> &Fr&End&_).
pose proof(YI _ _ _ _ Open Me)as Mo.
pose proof(YHW en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YVx en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybs en msg 120)CodeRoom Open Post)as(cc&cr& [= <-] &Act&Cur&Bottom&Gap&_&_).
assert(Mr:mapped ready)by(change(mapped(Yl ready));rewrite AF;exact Mo).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Room2:w2n cr+104<dimword 64)by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
destruct(Ygc7 Ybm s ready endcall cr rv After Mr CurR Scalars Resumed)as(entry&final&out&LocalStart&Men&Ge&Saved&OffArg&Sz&Marks&Keep&Body&Fin).
assert(Gentry:globals entry=globals opened)by(rewrite Ge;exact(f_equal globals AF)).
destruct(Y5h en opened ev rec(n2w 1)msg _(proj1 Me)Ee Prev K M Open)as(c&r& [= <-] &_&Cr& (Parent&OldRec&Tag&_)).
rewrite Cur in Cr;injection Cr as<-.
destruct(YVa en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybs en msg 120)CodeRoom(Ybs en msg 40)(Ybs en msg 48)Open)as(ch&Preserve& [= <-] &_&Cut&Msg&_).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[exact(f_equal(fun m=>m a)(f_equal memory AF:memory ready=memory opened))|].
intros(off&Off& ->);rewrite Yo in A by lia;lia. }
assert(HighCell:forall a,w2n msg<=w2n a ->memory entry a=memory site a).
{ intros a A;rewrite(Above a ltac:(lia)),(Preserve Em a A),(f_equal fst Data:memory en=memory site);reflexivity. }
assert(Final:Yx t=Yx final).
{ transitivity(Yx last);[exact(f_equal(@Yx _)Outer)|rewrite Last;exact Fin]. }
assert(Ev':YE entry child)by(unfold YE;rewrite Gentry;exact Act).
assert(Ptr:Yj entry child 112=panSem.Word msg).
{ unfold Yj;rewrite Above;[exact Msg|rewrite Yo by lia;lia]. }
pose proof(YdD2 site entry msg(w2n msg)Room(N.le_refl _)(YA3 site entry Msite Men)HighCell Qt)as Q.
pose proof(Ygwa entry final child msg out(proj1 Men)Ev' Ptr Q Body)as Count.
assert(Check:call_global_check(strlit "journal_n")(preserves_key(strlit "journal_n")10)(Yh guestFn_frame_open)=true)by(vm_compute;reflexivity).
unfold journal_key;rewrite(f_equal snd Final:globals t=globals final),Count,Gentry, (YbP _ _(YbL _ 10)_ Check en opened _(proj1 Me)Open),Gen,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qbmw.
Module Qbmx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qyx QLm QC8 Qat QaE QN QKH.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi guestAst.
Import panLang.
Section Transport.
Context {F:Type}.
Local Abbreviation S:=(state 64 F).
Lemma Ygwc(s t:S):refund_path s t ->forall q,w2n q+8<=scratchStart ->memory t q=memory s q.
Proof.
intro Path;induction Path as[x y(_&_&_&Keep)|stmt x y ev rec fuel r Check M Fr St Run Flow|stmt x y r Run Keys Low|x y z A IH B J].
- exact Keep.
- exact(proj2(proj2(Yt1 stmt x y ev rec fuel r Check M Fr St Run Flow))).
- exact Low.
- intros q Bound;exact(eq_trans(J q Bound)(IH q Bound)).
Qed.
Lemma Y0a start(s t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->refund_path s t ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros Before After Path(ws&item&L&Work&PW&Placed&Loc&Prefix&Gap&Rows).
exists ws,item,L;refine(conj Work(conj PW(conj _(conj Loc(conj _(conj Gap _)))))).
- apply(Yhn s t ws bs item kb pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Prefix Placed).
pose proof Prefix as(_&_&_&hp&_&_&_& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
change(w2n hp<=scratchStart)in Max.
intros q _ Bound;apply(Ygwc s t Path);lia.
- exact(YH4 s t ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Path Prefix).
- exact(YH5 s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path Rows).
Qed.
End Transport.
End Qbmx.
Module Qbmy.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN QJ Qof QUp QaP Qhi Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import Qhl Qj0.
Import SourceSemantics.
Import QBb QaI Qab Qao Qfp.
Local Opaque guestAst.
Import FrameIterationWork Qfx Qab.
Import QaT.
Import alignment.
Import QTO Qf1.
Import lemmas.
Import asm.
Import panLang.
Import QbJ.
Local Opaque guestAst Yi evaluate.
Import QaN Qab QqB Qbb.
Import QaT QiN.
Definition warm_mark_args:list(exp 64):=[YgT 168;Var Local(strlit "addr");Const(n2w 1)].
Definition warm_mark:=Call(Some(None,None))(strlit "htab_set")warm_mark_args.
End Qbmy.
Module Qbmz.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN QJ QQ QU Qof QUp QaP Qhi Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import Qhl Qj0 Qad Qae.
Import SourceSemantics.
Import QBb QaI Qab Qao Qfp.
Local Opaque guestAst.
Import FrameIterationWork Qfx Qab.
Import QaT QaK Qae.
Import alignment.
Import QTO Qf1.
Import lemmas.
Import asm.
Import panLang.
Import QbJ Qc2.
Local Opaque guestAst Yi evaluate.
Import QaN Qab Qbl Qad Qae QqB Qbb QaK.
Import QaT QaD QiN Qc2.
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
Import QT QU QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QhS Qad QN QT Qa6 Qao Qbb Qgv QaK Qab QCU.
Import Parameters.
Import Qa7.
Import alignment.
Import Qau QXi Qha.
Import Qoq Qbmy Qaot Qar QaL QD2.
Lemma Ygwd {F}(s t:state 64 F)hp r:Yl t=Yl s ->Ybj s hp r ->Ybj t hp r.
Proof.
intros Frame(Base&Width&Wide&Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yl6 s t hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)Width eq_refl(f_equal(@memaddrs 64 F)Frame)(f_equal(@be 64 F)Frame)).
intros b n a _ _;exact(f_equal(fun z=>memory z a)Frame).
Qed.
  Theorem Ygwe {F}(s t:state 64 F)child hp r key ret base bytes:let a:=table_arrays_at r in mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yao s child 168(Yq r) ->Ya s(strlit "addr")key ->Ybj s hp r ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->YoF base bytes(Yq r)(array_keys a)(array_nodes a)(array_order a)(Yc9 a)(Qau.table_stride r) ->forall cell,YA base bytes cell ->memory t cell=memory s cell.
Proof.
intros a M Ev(D&Slot)K Ready Hp Lim Run LowBase Len Top Apart cell Own.
change(evaluate(Seq warm_mark(panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaE warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Ydi s mid None _ _ Write)as(pc&l&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[YgT 168;Var Local(strlit "addr");Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(Ye1 s child 168 _ Ev D Slot)in Read.
cbn[eval]in Read;unfold Ya in K;rewrite K in Read;injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(setter_entry:=st)in*end.
change(memory(Yl t)cell=memory s cell);rewrite EndFrame,Inner;change(memory fin cell=memory setter_entry cell).
assert(Ready':Ybj setter_entry hp r)by exact(Ygwd s setter_entry hp r eq_refl Ready).
assert(Hp':Yn setter_entry hp)by exact Hp.
assert(M':mapped setter_entry)by exact M.
refine(Ydu3 setter_entry fin hp r key(n2w 1)rv Ready' Hp' Lim M' eq_refl eq_refl eq_refl SetCall base bytes cell LowBase _ Top Apart Own).
destruct(Yblg base bytes cell hp LowBase Len Top Own)as(out&P1&P2&P3);exists out;auto.
Qed.
    End Qbmz.
Module Qbn0.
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
Import Qyx QbmU QbYf QC8 QFh Qat QZ QT QU Qcq Qao QaG Qmf QQ Qbn Qcv Qls QN Qar Qau Qbmz.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import extra.
Import alignment.
Lemma Ygwf(start s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo kb:storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->setup_data s bs pl rows n bo arr tx log buf address msg fence first lo t -> (forall ws,88<=w2n ws ->w2n ws+40<=w2n bs ->Yr1 s t ws bs) ->storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros(ws&item&items&Work&PW&Placed&Loc&Cache&Gap&Rows) (R&C)Band.
exists ws,item,items;refine(conj Work(conj PW(conj _(conj Loc(conj(C ws item kb Cache)(conj Gap(R items Rows))))))).
destruct(Ylq s ws bs item(proj1 Cache)Placed)as(Low&Top).
apply(Yhn s t ws bs item kb pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Cache Placed).
intros q Bound;apply(Band ws Low Top q);lia.
Qed.
Lemma Ygwg {F}(y z:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first addr v ws:mapped y ->YE y ev ->YH ev ->Ykx y bs pl rows n bo arr tx log builder msg fence first ev ->Ya y(strlit "addr")addr ->evaluate(Yh guestFn_warm_address,y)=(Some(panSem.Return v),z) ->88<=w2n ws ->w2n ws+40<=w2n bs ->Yr1 y z ws bs.
Proof.
intros Mx Act Fr(a&b&RM& (fl&Rows) &Links)Key Run Low End.
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(Hp&Al&Lim&_).
pose proof(YyA y bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yj y ev 168=Word(Yq a))by(rewrite TA;apply Ybs).
assert(S152:Yj y msg 152=Word(Yq a))by(rewrite TA,(proj1 Links);apply Ybs).
pose proof Lay as(_&_&_&BT&TF&FM&MF&FH&_&_&_&_&Warm&Gr&_).
inversion Warm as[|spec peer specs peers Pair Rest];subst warm.
pose proof Pair as((_&Slot) &_).
change(Yj y msg 152=Word(Yq peer))in Slot.
assert(I:List.In peer((old++fresh)++(peer::peers))).
{ apply in_or_app;right;now left. }
rewrite S152 in Slot;injection Slot as Eq.
pose proof(Ya8 y hp hp a peer(proj1 Row)(proj1(proj1 Gr _ I))Eq)as Id.
subst peer.
assert(Away:Yau(fun c len=>c=(n2w 88:word 64) /\len=w2n bs+80-88)a).
{ intros c len d n0(-> & ->)Seg;refine(proj2(proj1 Gr _ I)_ _ _ _ _ Seg).
left;left;right;right;right;right;right;split;reflexivity. }
intros q L U.
refine(Ygwe y z ev hp a addr v(n2w 88)(w2n bs+80-88)Mx Act(conj(Ycm y ev 168 Mx Fr ltac:(lia)eq_refl)S168)Key(proj1 Row)Hp Lim Run ltac:(now change(w2n(n2w 88:word 64))with 88)ltac:(lia)ltac:(change(w2n(n2w 88:word 64))with 88;lia) (proj1(YfH _ _)Away _ _(conj eq_refl eq_refl))q _).
unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End Qbn0.
Module Qbn1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import panLang.
Import asm.
Import Ast HostMemory.
Import SourceSemantics.
Import extra.
Import Parameters SourceSemantics.
Import SourceSemantics Parameters.
Import QhU QZY QC9 Qyx Q7r QbdD QGb QYz Qbmx QLm QbNG Qbmt QbYf QbYg QTq Qbn0 QqN Qat Qzr QT Qag QU QbFB QkW QfX QbZ QiP Qan QaF Qao Qbp QfE QbI Qah QzK QaE QaU QfJ QbF8 QsJ Qmf QyO QQ Qa9 Qe8 Qir Qac Qai QaA Qb9 Qcp Qaq QJ QaW Qab Qaj QrL QlC QgM QY QN QG Qap Qay Qak Qas Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section ScanRefundStorage.
Lemma Ygwh start(s t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->refund_path s t ->YsV start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YsV start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros Before After Path(ws&item&L&Work&PW&Placed&Loc&Prefix&Gap&Rows).
exists ws,item,L;refine(conj Work(conj PW(conj _(conj Loc(conj _(conj Gap _)))))).
- apply(Yhn s t ws bs item kb pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Prefix Placed).
pose proof Prefix as(_&_&_&hp&_&_&_& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
change(w2n hp<=scratchStart)in Max.
intros q _ Bound;apply(Ygwc s t Path);lia.
- exact(YH4 s t ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Path Prefix).
- exact(YH5 s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path Rows).
Qed.
End ScanRefundStorage.
Section ScanSetupWriterStorage.
Section Writers.
Context(start:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Layout:=(fun x:S=>YsV start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Lemma Ygwi(x t:S)ev rec addr site args p ls rt r:panSem.code start=Yi ->reached QG.entry_call start site x ->YN site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->YeN ev rec addr ->Yad x ev ->Y7 x ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yah r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ykx x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev ->cellP x ev rec addr(memory x addr) ->Layout x ->Layout t.
Proof.
intros Cs Root Here M Fe Gap Clear Bf Ba Enter Body Fl Before After Linked Cell LayoutX.
assert(Seed:Yw8 x bs pl rows n bo arr tx log buf address msg fence first lo ev rec addr x).
{ split;[split;[intros owns T;exists owns;auto|exact Cell]|split;auto]. }
destruct(YYP start x t x ev rec bs pl rows n bo arr tx log buf address msg fence first lo addr site args p ls rt r Cs Root Here M Fe Gap Clear Bf Ba Enter Body Fl Before After Linked Seed)as(_&_&Data).
apply(YgwS start x t bs pl rows n bo arr tx log buf address msg fence first lo kb LayoutX Data).
pose proof(proj1 Cell)as Sx.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydb,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydb u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yk2 _(YkB 4)Ydb ltac:(vm_compute;reflexivity)u t _(proj1 M)Body). }
destruct(Ysz start u Cs Hit)as(amount&Arg&Small).
destruct(Yqm u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&_&_&Keys&Hz&Low).
pose proof LayoutX as(_&_&_&_&_&_&_& (_&_&_&hp&_&_&_& (_&_&Max&BT&TF&FM&MF&FH&_) &_) &_).
intros ws _ _ q _ Bound;apply Low;change(w2n hp<=scratchStart)in Max;lia.
Qed.
Lemma Ygwj(x z:S)ev rec a args p ls rt r:mapped x ->YH ev ->w2n rec+104<=w2n ev ->YeN ev rec a ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ykx x bs pl rows n bo arr tx log builder msg fence first ev ->Yad x ev ->Y7 x ->cellP x ev rec a(memory x a) ->QJ.entry_call x(strlit "warm_address")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YGe(set_locals ls(dec_clock x))ev ->Layout x ->Layout z.
Proof.
intros M Fr Gap Clear Before After Root Bf Ga Cell Enter Body Fl Key LayoutX.
assert(Seed:Yvl x bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x).
{ split;[split;[split;[intros owns T;exists owns;auto|exact Cell]|split;[split;auto|exact Root]]|auto]. }
destruct(Y6q x bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt r M Fr Gap Clear Before After Seed Enter Body Fl Key)as((_&Data&_) &_).
apply(YgwS start x z bs pl rows n bo arr tx log buf address msg fence first lo kb LayoutX Data).
destruct Key as(addr&Arg&Rel).
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Y4D en z ex(proj1 M)Body). }
intros ws Low Top.
exact(Ygwg en z ev bs pl rows n bo arr tx log builder msg fence first addr rv ws M(proj1(proj1(proj1 Cell)))Fr(YPH x en _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Root)Arg Body Low Top).
Qed.
End Writers.
End ScanSetupWriterStorage.
Section ScanRecordStorage.
Lemma Ygwk address lo kb buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n rec+104<=w2n ev ->YaB x ev rec ->YeT x bs pl rows n bo arr tx log builder msg fence first ->YN site(strlit "ext_code_of")args ->reached(Ydz(Yh f0))h site x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YF1 bs tx(set_locals ls(dec_clock x)) ->record_words x z rec/\ (YsV start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YsV start z bs pl rows n bo arr tx log buf address msg fence first lo kb).
Proof.
intros D start builder main Sys Handler U P Time Sponge Order Before KeyGap After Gap St Handles Here At Enter Run Key.
split;[exact(YgXx input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first D Sys Handler U P Time Sponge Order Gap St Handles Here At Enter Run Key)|].
destruct Key as(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgZ YgO _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(proj1(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Handles eq_refl eq_refl eq_refl))as Idx.
destruct Idx as(RM&C&Idx).
pose proof(YaP _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
intro L.
exact(YgwT address lo kb input ctxt s0 k sys en z v lower ev rec bs pl rows n bo arr tx log buf msg fence first target D Sys Path U P ltac:(lia)Sponge KeyGap After(Yey x en ev rec eq_refl St)RM C Idx Order Addr Mode Run(YgwQ start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl L)).
Qed.
End ScanRecordStorage.
Section ScanFundsRecordStorage.
Lemma Ygwl address lo kb buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->YaB x ev rec ->YeT x bs pl rows n bo arr tx log builder msg fence first ->YN site(strlit "ext_code_of")args ->reached(before_mark Yb4(Yh f0))h site x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YF1 bs tx(set_locals ls(dec_clock x)) ->record_words x z rec/\ (YsV start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YsV start z bs pl rows n bo arr tx log buf address msg fence first lo kb).
Proof.
intros D start builder main Sys Handler U P Time Sponge Order Before KeyGap After Fr Gap St Handles Here At Enter Run Key.
split;[exact(proj1(YgaR input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first D Sys Handler U P Time Sponge Order Fr Gap St Handles Here At Enter Run Key))|].
destruct Key as(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgZ Yb4 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(proj1(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Handles eq_refl eq_refl eq_refl))as Idx.
destruct Idx as(RM&C&Idx).
pose proof(YaP _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
intro L.
exact(YgwT address lo kb input ctxt s0 k sys en z v lower ev rec bs pl rows n bo arr tx log buf msg fence first target D Sys Path U P ltac:(lia)Sponge KeyGap After(Yey x en ev rec eq_refl St)RM C Idx Order Addr Mode Run(YgwQ start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl L)).
Qed.
End ScanFundsRecordStorage.
Section ScanLaunchStorage.
Lemma Ygwm(start s u:S)op bs pl rows n bo arr tx log buf address msg fence first lo kb:let Q:=fun x=>YsV start x bs pl rows n bo arr tx log buf address msg fence first lo kb in mapped s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> ((op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250)) ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,u) -> (forall h t r,reached Yz s(Yh(Yax op))h ->Yl h=Yl s ->evaluate(Yh(Yax op),h)=(r,t) ->Yah r ->(forall v,r=Some(panSem.Return v) ->Yl u=Yl t) ->Q t/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycp t)) ->Q u.
Proof.
intros Q M Before After K Fetch Call Step.
destruct(YaD YF Yz s)as(j&W).
pose proof(Yix _ s s u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:code(YaY s(n2w op))=Yi)by exact(proj1 M).
destruct(YgS s u _ j(proj1 M)Fetch Call W)as(z&jj&J& [(rv&Run& -> &_)|(exn&hh&Run&Handler&HH&_)]).
- assert(Body:exists h t value,reached Yz s(Yh(Yax op))h/\ Yl h=Yl s/\evaluate(Yh(Yax op),h)=(Some(panSem.Return value),t) /\Yl z=Yl t).
{ destruct K as[C|A];[exact(YfXi _ s _ z op rv C Cen Hop DL Run)|exact(YfXQ _ s _ z op rv A Cen Hop DL Run)]. }
destruct Body as(h&t&v&At&En&Hr&Fin).
exact(YgwQ start t(set_locals(locals s)z)bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Fin(proj1(Step h t _ At En Hr I(fun _ _=>Fin)))).
- assert(Body:exists h t,reached Yz s(Yh(Yax op))h/\ Yl h=Yl s/\evaluate(Yh(Yax op),h)=(Some(Exception(strlit "EvmErr")exn),t) /\Yl z=Yl t).
{ destruct K as[C|A];[exact(YfXj _ s _ z op exn C Cen Hop DL Run)|exact(YfXR _ s _ z op exn A Cen Hop DL Run)]. }
destruct Body as(h&t&At&En&Hr&Fin).
destruct(Step h t _ At En Hr eq_refl ltac:(intros;discriminate))as(Layout&Stack).
destruct(Stack exn eq_refl)as(ev&rec&Fr&Lo&Gap&St).
pose proof(YI _(YaY s(n2w op))_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yh5 caught u exn(proj1 Mz)eq_refl Handler)as(err&ls&last&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YgwQ start t entry bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Fin Layout)as(ws&item&items&Work&PW&Placed&Loc&Cache&Sep&Rows).
destruct(YiC t entry ev rec(f_equal(@Yx _)Fin)St)as(Ev&Cur&Empty&_).
destruct(Yup entry last ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Exec)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D&_&B&_).
apply(YgwQ start last u bs pl rows n bo arr tx log buf address msg fence first lo kb Before After End).
exists ws,item,items;refine(conj Work(conj PW(conj _(conj Loc(conj _(conj Sep _)))))).
+apply(Yhn entry last ws bs item kb pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Cache Placed).
pose proof Cache as(_&_&_&hp&old&fresh&warm& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
intros q _ Bound;apply Words;change(w2n Yy)with scratchStart in Max;lia.
+refine(YyK ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first entry last _ _ D B _ Cache).
*intros key J0;apply Keys;apply in_or_app;now left.
*exact(Yap _ _(proj1 ws_pointer_after_init) (Yh guestFn_frame_exception,entry)(proj1 Mz)eq_refl _ _ Exec).
*intros q Bound;apply Words;lia.
+apply(Yfut bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items Before After entry last(Yh guestFn_frame_exception)_ Rows Exec).
*intros key In;apply Keys;apply in_or_app;now left.
*intros key In;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap key allow _((Yh guestFn_frame_exception),entry)(proj1 Mz)_ _ _ Exec);destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
*intros q Bound;apply Words;lia.
Qed.
End ScanLaunchStorage.
End Qbn1.
Module Qbn2.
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
Import list.
Import extra.
Import Parameters.
Import Qbq QhU QoF QxO Qag Qav QbGt QaxP Qbo QQ Qaq QJ QaS QaxO Qj3 QN QG Qlq QuT Qas.
Open Scope N_scope.
Local Example header_kept:keeps_key header_key(sallow header_key)YE7=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Theorem Ygwn {F}(s t u:state 64 F)p:mapped s ->Y7 s ->evaluate(YSt,s)=(None,t) ->reached YE7 t p u ->YfXu p=true ->exists hdr,FLOOKUP(globals u)header_key=Some(ValWord hdr) /\YaK(w2n hdr+96)(globals u).
Proof.
intros M A Run At Mark;destruct(YfcJ s t M A Run)as(key&hp&K&H&Fit).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1 M))as Ct.
destruct evm_startup_checks as(_&Obs&Closed&Safe&Pure&Marks&Writes).
exists key;split.
- rewrite(proj2(Yaj _ _(YHy header_key 96(or_intror(or_intror(or_introl eq_refl))))_ _ _ _ Ct header_kept At));exact K.
- refine(YnV YE7 t(w2n key+96)Ct _ YfXu(proj2 ws_key_marks)Marks Writes _ p u At Mark).
+intros q y args Visit Here;pose proof(YaS _ _(proj1(proj2(proj2 mpt_scratch_checks)))_ _ _ _ Ct Pure Visit)as No.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No.
+exists hp;exact(conj H Fit).
Qed.
Lemma Ygwo {F} xs(e u:state 64 F)p:forallb(fun a=>excludes_site YfXu Y3y a&&arena_check YzW a)xs=true ->mapped e ->Y7 e ->YfXu p=true ->reached(YRz xs)e p u ->exists key,FLOOKUP(globals u)header_key=Some(ValWord key) /\YaK(w2n key+96)(globals u).
Proof.
revert e;induction xs as[|a rest IH];intros e Check M A Mark Path.
- destruct(YfXw YSt YE7 e u p(proj1 M)eq_refl Mark Path)as(t&Run&R).
exact(Ygwn e t u p M A Run R Mark).
- cbn[forallb]in Check;apply andb_true_iff in Check as[H Rest];apply andb_true_iff in H as[No Good].
destruct(YfXw a(YRz rest)e u p(proj1 M)No Mark Path)as(mid&Run&R).
exact(IH mid Rest(YI _ _ _ _ Run M)(YvQ YzW YJD _ Good e mid None M A Run Logic.I)Mark R).
Qed.
Theorem Ygwp {F}(start u:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->YfXu p=true ->reached QG.entry_call start p u ->exists key,FLOOKUP(globals u)header_key=Some(ValWord key) /\YaK(w2n key+96)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya4 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
set(en:=set_locals FEMPTY(dec_clock start));change(reached(Seq Ygu(YRz Y94))en p u)in Tail.
destruct(YfXw Ygu _ en u p(proj1 M)eq_refl Mark Tail)as(mid&Mem&Rest).
exact(Ygwo Y94 mid u p ltac:(vm_compute;reflexivity)(YI _ _ _ _ Mem M)(YyQ en mid M Base Mem)Mark Rest).
Qed.
End Qbn2.
Module Qbn3.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QhU QtD QoF QT Qag QbG8 Qav Qan Qcg QbH Qke QbGA QQ Qfa Qfm Qut QaZ Qaf Qaq QJ QaS QlJ QN Qlq QuT Qgj Qae.
Open Scope N_scope.
Import panLang.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import alignment.
Local Definition before_ripe:=fst(split_sequence 6 YE8).
Local Definition from_ripe:=snd(split_sequence 6 YE8).
Local Definition after_blake:=snd(split_sequence 2 from_ripe).
Local Definition ripe_mark(p:prog 64):bool:=match p with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "ripemd160_init")|_=>false end.
Local Example late_checks:forallb(YaG YfXu YRo)(functions guestAst)=true/\ init_spine YfXu YRo 6 YE8=true/\ init_spine YfXu YRo 2 from_ripe=true/\ forallb(YaG ripe_mark writer_family)(functions guestAst)=true/\ forallb(fun gc=>keeps_key(fst gc)(sallow(fst gc))after_blake)YYn=true/\ excludes_site YmN YmT after_blake=true/\ check_marks[]after_blake=true/\Yg2 after_blake=true/\ forallb(fun gc=>keeps_key(fst gc)(sallow(fst gc))(fst(split_sequence 9 Yp4)) && (snd gc<=?w2n YG))YYn=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Local Lemma join_none {F} p q(s u t:state 64 F):evaluate(p,s)=(None,u) ->evaluate(q,u)=(None,t) ->evaluate(Seq p q,s)=(None,t).
Proof. intros A B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,A;exact B. Qed.
Theorem Ygwq {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase -> (forall key span,In(key,span)YYn ->FLOOKUP(globals s)key=Some(ValWord(n2w 0))) ->YfXu p=true ->reached Yp4 s p u ->exists hp,Yn u hp/\YHS u(w2n hp).
Proof.
intros M Base Zero Mark Path.
destruct late_checks as(Closed&First&Next&Ripe&Keeps&NoInit&Marks&Pure&Old).
change(reached(Yh guestFn_main)s p u)in Path;rewrite main_scratch_prefix in Path.
destruct(YfXw Ygu _ s u p(proj1 M)eq_refl Mark Path)as(a&Mem&T1).
pose proof(YI _ _ _ _ Mem M)as Ma.
destruct(YfXw Yne _ a u p(proj1 Ma)eq_refl Mark T1)as(b&Sha&T2).
pose proof(YI _ _ _ _ Sha Ma)as Mb.
destruct(YfXw YnI _ b u p(proj1 Mb)eq_refl Mark T2)as(c&Sponge&T3).
pose proof(Ybwq s a b c M Base Mem Sha Sponge)as Floor.
pose proof(proj1(YI _ _ _ _ Sponge Mb))as Cc.
destruct(Ybd1 _ _ _ _ _ _ _ Closed Cc First Mark T3)as(d&Before&T4).
change(evaluate(before_ripe,c)=(None,d))in Before.
pose proof(YcRV 6 YE8 c d Before)as ToD.
pose proof(YJ _ _ Cc _ _ ToD)as CodeD.
destruct permanent_sponge_checks as(NoMem&Early&Mk&Wr).
assert(Heap:YaK(w2n YG)(globals d)).
{ refine(YnV YE8 c(w2n YG)Cc _ ripe_mark Ripe Mk Wr Floor from_ripe d ToD eq_refl).
intros q y args Visit Here;pose proof(YaS _ _ NoMem _ _ _ _ Cc Early Visit)as Ex.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Ex. }
destruct Heap as(hd&Ptr&Low&High).
assert(Members:forall key span,In(key,span)YYn ->In(key,span)statT).
{ unfold YYn,statT;cbn[In];tauto. }
assert(Initial:YHS d(w2n hd)).
{ intros key span v I G.
pose proof(proj1(forallb_forall _ _)Old(key,span)I)as Check.
cbn[fst snd]in Check;apply andb_true_iff in Check as(K&Size);apply N.leb_le in Size.
assert(Run:evaluate(fst(split_sequence 9 Yp4),s)=(None,d))by exact(join_none _ _ _ _ _ Mem(join_none _ _ _ _ _ Sha(join_none _ _ _ _ _ Sponge Before))).
rewrite(Yap _ _(YHy _ _(Members _ _ I)) (fst(split_sequence 9 Yp4),s) (proj1 M)K _ _ Run)in G;cbn[snd]in G;rewrite(Zero _ _ I)in G.
injection G as<-;change(w2n(n2w 0:word 64))with 0;lia. }
destruct(Ybd1 _ _ _ _ _ _ _ Closed CodeD Next Mark T4)as(e&Both&Tail).
change(evaluate(Seq Yfa5(Seq Yfa6 panLang.Skip),d)=(None,e))in Both.
destruct(Ya1 _ _ _ _ Both)as(mid&R&Rest).
destruct(Ya1 _ _ _ _ Rest)as(last&B&Stop).
rewrite evaluate_eqn in Stop;injection Stop as<-.
destruct(Yfa9 d mid last hd CodeD Ptr High Initial R B)as(he&Pe& (_&Max) &Rooms).
pose proof(YJ from_ripe d CodeD _ _(YcRV 2 from_ripe d last Both))as Ce.
assert(End:YaK(w2n he)(globals u)).
{ refine(YnV after_blake last(w2n he)Ce _ YfXu(proj2 ws_key_marks)Marks Pure _ p u Tail Mark).
- intros q y args Visit Here;pose proof(YaS _ _ NoMem _ _ _ _ Ce NoInit Visit)as Ex.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Ex.
- exists he;split;[exact Pe|split;[apply N.le_refl|exact Max]]. }
destruct End as(hp&Q&Le&_);exists hp;split;[exact Q|].
intros key span v I G.
rewrite(proj2(Yaj _ _(YHy _ _(Members _ _ I))after_blake last p u Ce(proj1(forallb_forall _ _)Keeps(key,span)I)Tail))in G.
exact(N.le_trans _ _ _(Rooms key span v I G)Le).
Qed.
End Qbn3.
Module Qbn4.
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
Import list.
Import extra.
Import Parameters.
Import SourceSemantics.
Import QhU Qbn2 Qbn3 QT Qag Qtb QbG8 Qaw Qah QbGt Qa8 Qbo Qlh Qrl QaY Qcm QbGA QcS QQ Qac Qaf QAp QJ Qgu QbG QbN QN QG QuT Qdk Qae Qak Qaz QaoA.
Open Scope N_scope.
Local Opaque evaluate.
Theorem Ygwr input ctxt s0 k u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0) (Yl8(strlit "ws")40)u ->exists hp,Yn u hp/\YHS u(w2n hp).
Proof.
intros D Path;set(s:=set_clock k s0)in*.
assert(M:mapped s)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Base:base_addr s=n2w sourceBase)by exact(Yab _ _ _ D).
destruct(Ya4 _ _ _ _ Path)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(Zero:forall key span,List.In(key,span)YYn ->FLOOKUP(globals entry)key=Some(ValWord(n2w 0))).
{ intros key span I.
assert(Member:List.In(key,span)statT)by(unfold YYn in I;unfold statT;cbn[List.In]in*;tauto).
pose proof(proj1(forallb_forall _ _)precompile_rooms_declared_zero(key,span)Member)as Check.
exact(Ybeg key(n2w 0)guestAst _ _ false(fun Bad=>False_rect _(Bool.diff_false_true Bad))D(proj1(proj1(andb_true_iff _ _)Check))). }
destruct(Ygwq entry u(Yl8(strlit "ws")40)M Base Zero eq_refl Tail)as(q&Hq&Room).
exists q;auto.
Qed.
Example workspace_world_checks:YdsG YfXu=true/\ keeps_key(strlit "u256_ws")(sallow(strlit "u256_ws"))(Yh guestFn_state_init)=true/\ root_keeps(Yh guestFn_state_init)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ygws input ctxt s0 k st:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YeB st ->exists ws digits hdr,FLOOKUP(globals st)(strlit "ws")=Some(ValWord ws) /\ FLOOKUP(globals st)(strlit "u256_ws")=Some(ValWord digits) /\w2n digits+640<=w2n ws/\ FLOOKUP(globals st)header_key=Some(ValWord hdr) /\w2n hdr+96<=w2n ws/\ YHS st(w2n ws).
Proof.
intros D start Site.
assert(M:mapped start).
{ split.
- change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D).
- change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D). }
destruct(YkQ _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(Ne:YeB<>discard "state_init" YFD)by(vm_compute;discriminate);exfalso;apply Ne;exact Bad. }
destruct(YbM _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
pose proof(YJ _ _(proj1 M)_ _ P)as C.
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)], (Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(At:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;split;[exact Args|split;[exact Look|]].
exact(Ykw _ _ _ _ Returned). }
destruct(YdsD(set_locals ls(dec_clock pre))last v(path_mapped _ _ _ _ M At) (YbL0 input ctxt s0 k D _ At)Run)as(hp&ws&bs&item&Ptr&Bound&Low&Named&Older&Incoming&Own).
assert(Alloc:reached QG.entry_call start(Yl8(strlit "ws")40)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[exact At|apply seq_left_run]. }
destruct workspace_world_checks as(Check&Digit&Stat).
destruct(YdsI start _ YfXu(Yl8(strlit "ws")40)M(Yab _ _ _ D) (YG6 _ _ D)Check eq_refl Alloc)as(dg&_&GD&base&H&DigitBound&_).
destruct(Ygwp start _(Yl8(strlit "ws")40)M(Yab _ _ _ D)eq_refl Alloc)as(hdr&GH&base2&H2&Bound2&_).
destruct(Ygwr input ctxt s0 k _ D Alloc)as(base3&H3&Rooms).
unfold Yn in Incoming,H3;rewrite Incoming in H,H2,H3;injection H as<-;injection H2 as<-;injection H3 as<-.
pose proof(proj1(path_mapped _ _ _ _ M At))as Code.
assert(Keep:forall key span,List.In(key,span)statT ->FLOOKUP(globals last)key=FLOOKUP(globals(set_locals ls(dec_clock pre)))key).
{ intros key span Member.
unfold root_keeps in Stat;rewrite forallb_forall in Stat.
exact(Yap _ _(YHy _ _ Member) (Yh guestFn_state_init,set_locals ls(dec_clock pre))Code(Stat _ Member)_ _ Run). }
exists ws,dg,hdr;change(globals(set_locals(locals pre)last))with(globals last).
refine(conj(proj1 Own)(conj _(conj DigitBound(conj _(conj Bound2 _))))).
- rewrite(Yap _ _ YeON(Yh guestFn_state_init,set_locals ls(dec_clock pre))Code Digit _ _ Run);exact GD.
- rewrite(Keep header_key 96 ltac:(right;right;left;reflexivity));exact GH.
- intros key span value I G;apply(Rooms key span value I).
rewrite<-Keep with(span:=span);[exact G|unfold statT;cbn[List.In]in I|-*;tauto].
Qed.
End Qbn4.
Module Qbn5.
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
Import QhU Qbn4 QbGH QbGX QbGS QbBc QT QbGK Qag Qtb QbG8 Qan Qao Qbz QaV QaG QbGt QMl QbGD Qbg Qrl QbGR QbGQ QbGs QbGY QbGa QbGk QbGl QbGv QbG7 QbG3 Qgp QZB QIe Qj6 QbGL QbFy Qaf Qaq QJ QbGb QbGe QLF QMC QY QN QbGE QG QuT Qae Qco QvG.
Open Scope N_scope.
Local Opaque evaluate.
Local Lemma remaining_cases name:List.In name Yfae ->name=Yfat \/List.In name Yfay \/name=YZR \/name=YYI \/name=pR \/name=mR.
Proof.
unfold Yfae,Yfat,Yfay,YZR,YYI,pR,mR.
cbn[List.map List.In];intuition congruence.
Qed.
  Theorem Ygwt input ctxt s0 k f s head child bs hp a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh f)s -> (f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) ->reached(Yh f)s(Yh guestFn_frame_start)head ->YE head child ->YH child ->w2n YG<=w2n bs ->FLOOKUP(globals head)(strlit "ws")=Some(ValWord bs) ->Yn head hp ->w2n hp<=scratchStart ->w2n bs<=w2n a ->w2n a+8<=w2n hp ->YfZf head a.
Proof.
intros D start Site Kind Reach ActiveHead Fr Front Name Ptr High Above Bound.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0085.QbGD.quiet_after_init as(Closed&Init&Static&Delegate&K).
assert(Bad:Yft Yd7 ProofBatch0085.QbGD.YfaD ProofBatch0085.QbGD.YfaE(Yh f)=false)by(destruct Kind as[->| ->];assumption).
destruct(Yfz _ _ _ Closed _ _ _ _ C Init Bad Site)as(q&st&Q&InitAt&Path).
pose proof(Yc3 Yd7 _ _ _ _ C InitAt Q)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(Ygws input ctxt s0 k st D InitAt)as(base&ws&hdr&Bs&Dig&Fit&Header&Limit&Rooms).
pose proof(YJ _ _ C _ _ InitAt)as Cs.
pose proof(reached_trans _ _ _ _ _ _ Path Reach)as ToHead.
pose proof(reached_trans _ _ _ _ _ _ Site Reach)as Root.
rewrite(proj2(Yaj _ _(proj1 ws_pointer_after_init)_ _ _ _ Cs(proj2 ws_pointer_after_init)ToHead))in Name.
rewrite Bs in Name;injection Name as<-.
assert(HeadRooms:YHS head(w2n a)).
{ refine(Yfa0 _ _ _ head _ _ Cs K ToHead Rooms _);lia. }
refine(YfcP head hp a(YJ _ _ C _ _ Root) (ex_intro _ hp(conj Ptr(conj(N.le_refl _)High)))_).
intros site u args ls rt p name actual als art Visit Here Dispatch entry At Called Family Enter handler Code Same Floor.
assert(G:globals entry=globals head)by exact(f_equal snd Same).
assert(A:YE entry child)by(unfold YE;rewrite G;exact ActiveHead).
assert(Below:w2n a<w2n child)by(destruct Fr as(L&_);lia).
assert(HR:YHS handler(w2n a))by(unfold YHS;change(globals handler)with(globals entry);rewrite G;exact HeadRooms).
assert(Caller:reached QG.entry_call start p entry).
{ eapply reached_trans;[exact Site|];eapply reached_trans;[exact Reach|].
exact(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _ Visit(call_child site u _ args _ ls rt Here Dispatch))At). }
assert(Mark:YNB p=true).
{ destruct p;cbn[YN]in Called;try contradiction;destruct Called as[->_];exact Family. }
destruct(YeOG input ctxt s0 k p entry D Caller Mark)as(M&_&Gsha).
destruct(decide(name=strlit "pre_sha256"))as[->|Different].
{ assert(B:Qgp.bodyof(strlit "pre_sha256")=Yh guestFn_pre_sha256)by(vm_compute;reflexivity).
rewrite B in Enter,Floor|- *.
refine(YfZn entry actual als art child _(w2n hp)M Gsha Enter A Fr Below ltac:(lia)_ Floor).
all:lia. }
destruct(decide(name=strlit "pre_ripemd160"))as[->|OtherName].
{ assert(Actual:reached QG.entry_call start(Yh guestFn_frame_start)head).
{ exact(reached_trans _ _ _ _ _ _ Site Reach). }
destruct(YeRG input ctxt s0 k _ head D Actual)as(h&x&pad&RG).
destruct(Yfa1 head _ h x pad HeadRooms RG)as(H&X&Ppad).
assert(Ge:YEZ entry h x pad)by(unfold YEZ;rewrite G;exact RG).
assert(B:Qgp.bodyof(strlit "pre_ripemd160")=Yh guestFn_pre_ripemd160)by(vm_compute;reflexivity).
rewrite B in Enter,Floor|- *.
refine(YfZy entry actual als art child _(w2n hp)h x pad Code Ge Enter A Fr Below H X Ppad _ Floor).
lia. }
destruct(decide(name=strlit "pre_blake2f"))as[->|NoBlake].
{ assert(Full:Yfs(Qgp.bodyof b2R)handler a).
{ refine(YfaY entry actual als art child a Code Enter A Fr Below ltac:(lia)HR _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(YhB _ handler _ Code Full(Qgp.bodyof b2R,handler) (reached_root _ _)(checked_callee entry _ _ _ _ _(proj1 M)Enter)res final Eval). }
destruct(Yfaf name Family NoBlake OtherName Different)as[ClosedCase|Remaining].
2: {
assert(FrontA:w2n YG<=w2n a)by lia.
assert(Ws:FLOOKUP(globals head)(strlit "u256_ws")=Some(ValWord ws)).
{ rewrite(proj2(Yaj _ _ YeON _ _ _ _ Cs(proj2(proj2(proj2 ws_order_checks)))ToHead));exact Dig. }
assert(W:FLOOKUP(globals entry)(strlit "u256_ws")=Some(ValWord ws))by(rewrite G;exact Ws).
assert(Alloc:forall y sh xs tail' z,reached(Qgp.bodyof name)handler(DecCall y sh(strlit "alloc")xs tail')z ->exists ptr,Yn z ptr/\w2n a+8<=w2n ptr<=scratchStart).
{ intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
destruct(remaining_cases name Remaining)as[->|[InBn|[->|[->|[->| ->]]]]].
- exact(Yfas Yfaw kzg_in entry actual als art child a(proj1 kzg_check)Yfax M Gsha FrontA Enter A Fr Below Alloc).
- pose proof(YfbG entry name actual als art child a InBn(proj1 M)Enter A Fr Below Alloc)as Full.
intros res final Eval _;exact(YhB _ handler _ Code Full(Qgp.bodyof name,handler) (reached_root _ _)(checked_callee entry _ _ _ _ _(proj1 M)Enter)res final Eval).
- exact(YfbS entry actual als art child a ws M W ltac:(lia)ltac:(lia)Enter A Fr Below Alloc).
- destruct(YeOK input ctxt s0 k p entry D Caller Mark)as(_&Layout).
exact(Yfbe entry actual als art child a ws Layout FrontA M W ltac:(lia)ltac:(lia)Enter A Fr Below Alloc).
- refine(Yfbw entry actual als art child a(proj1 M)Enter A Fr Below Alloc _).
intros sub z VisitZ;apply(YfEk input ctxt s0 k p entry D Caller Mark sub z).
exact(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root p entry) (call_child p entry _ actual _ als art Called Enter))VisitZ).
- assert(MemberH:List.In(header_key,96)statT)by(right;right;left;reflexivity).
unfold root_keeps in K;rewrite forallb_forall in K.
assert(Hh:FLOOKUP(globals head)header_key=Some(ValWord hdr)).
{ rewrite(proj2(Yaj _ _(YHy _ _ MemberH)_ _ _ _ Cs(K _ MemberH)ToHead));exact Header. }
refine(YfcH entry actual als art child a(proj1 M)Enter A Fr Below Alloc _).
intros key span v[Eq|[]]V;injection Eq as<- <-.
change(FLOOKUP(globals handler)header_key=Some(ValWord v))in V.
assert(HG:globals handler=globals head)by exact(f_equal snd Same);rewrite HG in V.
rewrite Hh in V;injection V as<-;unfold Ylt;lia. }
assert(Full:Yfs(Qgp.bodyof name)handler a).
{ refine(Yfad entry name actual als art child a ClosedCase Family Code Enter A Fr Below _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(YhB _ handler _ Code Full(Qgp.bodyof name,handler) (reached_root _ _)(checked_callee entry _ _ _ _ _(proj1 M)Enter)res final Eval).
Qed.
End Qbn5.
Module Qbn6.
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
Import QhU Qbdn Qbn5 QZ QT Qag Qan Qaa QfE Qah QbK QQ Qac QbFy Qaf QJ Qbv QY QN QG Qld Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Ygwu input ctxt s0 k op h en t ev rec tail root stack ws hp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0) (Yh(Yax op))h -> (op=244 \/op=250) ->reached(Yh(Yax op))h Ybm en ->YgcC en t ev rec tail root stack ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->w2n YG<=w2n ws ->Yn en hp ->w2n hp<=scratchStart ->forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory en a.
Proof.
intros D Site Op Path(entry&last&child&cr&cm&out&At&Run&Back&Active&Cur&Fr&Lo&Gap&_&_&Ptr&Q&_&_&_&_&_&_&_&_&_&_&Keys&Low)World Front Heap Hi a Above Below.
rewrite(f_equal fst Back:memory t=memory last),<-(Low a ltac:(lia)).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Reach.
pose proof(reached_trans _ _ _ _ _ _ Site Reach)as Root.
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YeQ input ctxt s0 k _ _ _(strlit "evm_empty")D Root(or_introl eq_refl))as Empty.
assert(Kind:Yax op=guestFn_op_staticcall \/Yax op=guestFn_op_delegatecall)by(destruct Op as[->| ->];[right|left];reflexivity).
assert(Hp:Yn entry hp)by(unfold Yn;rewrite Keys;[exact Heap|left;reflexivity]).
assert(Name:FLOOKUP(globals entry)(strlit "ws")=Some(ValWord ws)).
{ rewrite(proj2(Yaj _ _(proj1 ws_pointer_after_init)Ybm en _ _(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Site Path))eq_refl At));exact World. }
pose proof(Ygwt input ctxt s0 k(Yax op)h entry child ws hp a D Site Kind Reach Active Fr Front Name Hp Hi Above Below)as Keep.
assert(Link:Y8(memory entry)child 112=cm).
{ unfold Y8;unfold Yj in Ptr;rewrite Ptr;reflexivity. }
refine(YfZh entry last child cr out a(path_mapped _ _ _ _ M Root)Empty Active Cur Fr Gap _ _ Keep Run).
2:{ now rewrite Link. }
destruct Fr as(Base&Fit&_);change(w2n child+280<=2965299200)in Fit.
split.
- intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite Yo in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;subst a;rewrite Yo in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qbn6.
Module Qbn7.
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
Import Ast.
Import alignment.
Import Qbdn QbdZ QC9 Qb8T QQ7 Qbmu QbTl Qfk QbdA QbYh Qbbt Q4j QbWm Q7r QbcD QQx Q1q QbYw Qbd5 Q0e QbdC Qbmw Qbda Qbfw QGb QYz QbYn QLm QbYe QbYd Qbmt Qbn1 QbYf QbYg QTq QQh Qbeg Qbdk QbYk QbYt Qbn6 Qat QZ QT QkW Q0t QDS Qfb QbZ Qan QaF Qao Qcd Qbj QbR QaG QfE QbI Qah QGa Q6L QyX QaE QbK QaU Qn2 QfJ QbDy Qbm Qqf QdI Qmf QaN QQ QbO QaI QjG Qa9 QfH Qe8 Qac Qh3 Qai Qb9 Qqr Qaq QJ QaW Qab Qaj QlC QY QN QG Qay Qld Qae QCE Qak QBB QbS6 Qas Qad Qa6.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section ScanQuietStorage.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yw8 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvl s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvM s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkL bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma Ygwv start h pre f0 r ev rec kb: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached QG.entry_call start(Yh f0)h ->Yl h=Yl s ->evaluate(Ydz(Yh f0),h)=(r,pre) ->YaZ r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped start ->Yad s ev ->Y7 s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->QbZ.YaB s ev rec ->YsV start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ykx s bs pl rows n bo arr tx log builder msg fence first ev ->YgRP s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->YgbZ bs pl rows n bo arr tx log buf msg fence first h f0 ev ->let Layout:=fun x=>YsV start x bs pl rows n bo arr tx log buf address msg fence first lo kb in(forall site args x p ls rt v z,YaB x ev rec ->YeT x bs pl rows n bo arr tx log builder msg fence first ->YN site(strlit "ext_code_of")args ->reached(Ydz(Yh f0))h site x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YF1 bs tx(set_locals ls(dec_clock x)) ->record_words x z rec/\(Layout x ->Layout z)) ->Tables s ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\Layout pre.
Proof.
intros Kind Hit H Run Flow Before After M0 Buffer Arena M Fr Gap Stack LayoutS Init Safe Price Layout Lookup Seed.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact M).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YH5 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(YH4 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x z,Ypk x z ev ->(Links ev x/\Tables x/\Ymi s x ev msg) ->(Links ev z/\Tables z/\Ymi s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(YqY s x z ev msg Saved(YR1 x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yyh _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YzE x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
destruct(YkJ s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:YeN ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.Ydy in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(Extra:=fun x=>Layout x/\Links ev x/\Tables x/\Ymi s x ev msg).
assert(Shift:forall x z,Ypk x z ev ->Extra x ->Extra z).
{ intros x z D0(Lx&T);exact(conj(Ygwh start x z bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory x z(proj1 D0))Lx)(Move x z D0 T)). }
enough(Result:((Ylk s pre bs tx msg fence first ev rec a/\Extra pre) /\Yad pre ev/\Y7 pre) /\record_words s pre rec).
{ destruct Result as(((W&Lp&Rest) &Bg) &R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
refine(record_step s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here x p ls rt v z Visit(((WaX&Lx0&Other) &BgX) &Rx)Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->Layout z -> ((Ylk s z bs tx msg fence first ev rec a/\Extra z) /\Yad z ev/\Y7 z) /\record_words s z rec).
{ intros((W&T) &Bg)R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(YgZ YgO _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ exact(Ygwi start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2 Lx)CellX Lx0). }
2:{ exact(Yq7 s x z rec Rx(Y57 start x z site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(YYP start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y5W _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(YqY s x z ev msg Saved(conj Low High))).
- exact(proj2(YGx start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of").
{ apply YmZ in Name;cbn in Name;intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeV f=true)by(destruct Fns as[->|[->| ->]];vm_compute;reflexivity).
exact(YjZ(p,set_locals ls(dec_clock x))(proj1 Mx)(Ysq x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',YN q(strlit "ext_code_of")args' ->reached(Ydz(Yh f0))h q y ->Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec/\(Layout y ->Layout z')).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(YF1 bs tx(set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(Ygbb s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev Kind Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa&St&_) &_& (Ix&_) &_) &_).
exact(Lookup q args' y p' ls' rt' val' z' St Ix Here' Path Enter' Body' Key). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[YN]in Here';try contradiction;destruct Here' as[->_];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _(fun _ _=>Miss))));discriminate. }
destruct Fns as[->|[->| ->]].
+assert(Key:YGe(set_locals ls(dec_clock x))ev).
{ apply NNPP;intro Cold.
assert(Handler:exists opcode,(opcode=244 \/opcode=250) /\YgC opcode=f0).
{ destruct Kind as[->| ->];[exists 250;split;[now right|reflexivity]|exists 244;split;[now left|reflexivity]]. }
destruct Handler as(opcode&Op&Fn0).
assert(Site:site=delegated_warm/\args=[Var Local(strlit "code_address")]).
{ rewrite<-Fn0 in Visit.
refine(YgR1 opcode h x site args Op Mh Visit Here _).
destruct(wmark(Yhs opcode)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(Y8D x ev ls Fr(proj2(proj2 I0))).
exact(YgQU opcode h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YK4 bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init)site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj(fun _=>Cold)_)));discriminate. }
destruct I0 as((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga).
destruct(Y6q s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz&Dz&Lz) &Bg).
pose proof Key as(addr&Arg&_).
destruct(YgR7 x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low&High&TableZ).
apply Join.
3:{ exact(Ygwj start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After Lx Bf Ga CellX Enter Body Good Key Lx0). }
2:{ exact(Yq7 s x z rec Rx(YS6 x z ev rec(proj1(proj2 Wa))Gap High)). }
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(YqY s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as Floor;change(scratchStart<=w2n ev)in Floor;lia.
+pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjn,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Path:reached(Ydz(Yh f0))h Yjn en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(Ylz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
enough(Z:Live ev rec a z/\record_words s z rec/\Layout z)by exact(Join(proj1 Z)(proj1(proj2 Z))(proj2(proj2 Z))).
refine(Y31 en z val(fun y=>Live ev rec a y/\record_words s y rec/\Layout y)Mx Body _(fun u I=>proj2(proj2(proj1 I)))_ _).
*intros u y E D B(Lu&Ru&Su);split;[exact(Data0 u y Fr Gap Cls Before After E D B Lu)|].
split.
2:{ refine(Ygwh start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory u y _)Su).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
intros i I;unfold Yj;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
*intros u y Fresh(Lu&Ru&Su);split.
-- exact(YgXu s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- split;[|exact(YgwR start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Fresh Su)].
destruct Fresh as(_&_&_&_&Hi).
exact(Yq7 s u y rec Ru(YS6 u y ev rec(proj1(proj2(proj1(proj1 Lu))))Gap Hi)).
*intros b ls0 ty val0 y Ent Run0.
destruct(Ext Yjn en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly&Kp&Pass).
exact(conj Ly(conj(Yq7 s x y rec Rx Kp)(Pass(YgwQ start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Lx0)))).
+destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz&Kp&Pass).
exact(Join Lz(Yq7 s x z rec Rx Kp)(Pass Lx0)).
- split.
2:{ intros i _;unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H) (conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split;[exact(YgwQ start s h bs pl rows n bo arr tx log buf address msg fence first lo kb Before After H LayoutS)|].
split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yyh _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun k _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YC1 s h H));split;auto|].
exact(YPH s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End ScanQuietStorage.
Section ScanQuietStoragePrefix.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(YkL bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma Ygww input ctxt s0 k sys lower h pre f0 r ev rec kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->Yal bs tx -> (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->Yl h=Yl s ->evaluate(Ydz(Yh f0),h)=(r,pre) ->YaZ r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad s ev ->Y7 s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->QbZ.YaB s ev rec ->YsV start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ykx s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\ YsV start pre bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main Sys Hit U P Time Sponge KeyGap Order Kind H Exec Flow Before After Buf Arena Mx Fr Gap St Layout Init Seed.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YPx s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order(YVT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout))as Safe.
pose proof(Ygba s bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h f0 ev rec lower D Sys Hit U P Time Sponge Order Kind H Arena Fr St Init(proj1 Seed))as Pricing.
refine(Ygwv s bs pl rows n bo arr tx log buf address msg fence first lo start h pre f0 r ev rec kb Kind(reached_trans _ _ _ _ _ _ Sys Hit)H Exec Flow Before After M Buf Arena Mx Fr Gap St Layout Init Safe Pricing _ Seed).
intros site args x p ls rt v z.
exact(Ygwk address lo kb buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first D Sys Hit U P Time Sponge Order Before KeyGap After Gap).
Qed.
End Loss.
End ScanQuietStoragePrefix.
Section ScanQuietStorageExit.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(YkL bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma Ygwx input ctxt s0 k sys lower h t f0 r ev rec kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->Yal bs tx -> (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->Yl h=Yl s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad s ev ->Y7 s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->QbZ.YaB s ev rec ->YsV start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ykx s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->let Layout:=fun x=>YsV start x bs pl rows n bo arr tx log buf address msg fence first lo kb in(forall pre en mid,evaluate(Ydz(Yh f0),h)=(None,pre) ->Yx pre=Yx en ->reached(Yh f0)h Ybm en ->Ymy en ->evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Live ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->(exists v,r=Some(panSem.Return v)) ->Yl t=Yl mid ->Layout mid) ->Layout t/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycp t).
Proof.
intros D start main Sys Hit U P Time Sponge KeyGap Order Kind H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Layout Push.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Mx).
pose proof(YcS s ev rec St)as Lo.
pose proof(Ygww s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h)as PrefixRule.
assert(Prefix:forall pre result,evaluate(Ydz(Yh f0),h)=(result,pre) ->YaZ result ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\Layout pre).
{ intros pre result Run Fl;exact(PrefixRule pre f0 result ev rec kb D Sys Hit U P Time Sponge KeyGap Order Kind H Run Fl Before After Buf Arena Mx Fr Gap St LayoutS Init Seed). }
assert(Reject:forall pre,Live ev rec(ev+n2w 112)%w pre ->Layout pre ->YsJ pre t ev ->Layout t/\Ycp t).
{ intros pre((Watch&_) &_)L Tail.
destruct(YkJ s ev rec 112 Fr Gap St eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Cls:YeN ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply Ydy in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Away:forall i,List.In i Ykb ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply Ydy in Eq;cbn[Ykb List.In]in I;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(Tail s bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_& (Stack&_) &_) &Path).
split;[exact(Ygwh start pre t bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Path L)|].
exists ev,rec;auto. }
assert(Args:exists op,(op=244 \/op=250) /\fst(Ylj(Yh f0))=fst(Ylj(Ypn op)))by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct Args as(op&Op&Args).
assert(Cut:prefix_target YgO[] (Yh f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ylj(Yh f0)))QGa.after_started))by(destruct Kind as[->| ->];reflexivity).
pose proof(YaP _ _ _ _ Hit)as T;rewrite Exec in T;cbn[snd]in T.
destruct r as[[| | | |value|tag exn|evt]|];try contradiction.
- split;[|intros;discriminate].
destruct(YfQX op _ h t value Op Args Cut Mh Exec)as(pre&en&mid&flag&post&fin&Run&Data&R&E&Q&One&Fp&Mp&Tail&Exit).
destruct(Prefix pre None Run I)as(LiveP&Record&L).
destruct(classic(flag=ValWord(n2w 1)))as[Yes|No].
{ apply(YgwQ start mid t bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(One Yes)).
subst flag;exact(Push pre en mid Run Data R Q E LiveP Record L(ex_intro _ _ eq_refl) (One eq_refl)). }
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit R))as ReachG.
destruct(YeQ input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty&Empty).
assert(A:YE en ev)by(unfold YE;rewrite<-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveP))))))).
pose proof(YgQN en mid ev empty flag(proj1(path_mapped _ _ _ _ Mh R))A Empty E No)as Depth.
exact(proj1(Reject pre LiveP L(YgQT h pre en mid post fin t f0 ev flag value Mh Run Data R Depth Fp Mp Tail Exit))).
- change(tag=strlit "EvmErr")in Flow;subst tag.
enough(Ok:Layout t/\Ycp t)by exact(conj(proj1 Ok)(fun _ _=>proj2 Ok)).
destruct(YfQY op _ h t exn Op Args Cut Mh Exec)as[Early|(pre&en&mid&Run&Data&R&Q&E&F)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP&_&L);exact(Reject t LiveP L(Y0c t ev)). }
destruct(Prefix pre None Run I)as(LiveP&Record&L).
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit R))as ReachG.
destruct(YeQ input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty&Empty).
assert(A:YE en ev)by(unfold YE;rewrite<-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveP))))))).
pose proof(Ya7 _ _ _ _ _ _ _ _ R Exec E)as Le.
pose proof(evaluate_clock _ _ _ _ E)as Le'.
pose proof(Ywj input ctxt s0 k lower en D U P ReachG ltac:(lia))as Ga.
exact(Reject pre LiveP L(YgQZ h pre en mid t f0 ev exn Mh Run Data R A(ex_intro _ empty Empty)Ga E F)).
Qed.
End Loss.
End ScanQuietStorageExit.
Section ScanQuietStoragePush.
Theorem Ygwy op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yve start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->(op=244 \/op=250) ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->Yr6 msg tx s ->YeW bs tx msg fence first s ->YsV start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n YG<=w2n pl -> (exists stop,Yn t stop/\aligned 3 stop/\w2n stop<=w2n Yy) ->YsV start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_&Fields) (_&Marks&_)Layout SP(stop&Hstop&Al&Lim).
destruct(YgwY start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf&Chain).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof Joint as Joint0;destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YE in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(YfN input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Site))as Ms.
refine(Ygwm start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb Ms Before After ltac:(tauto)Fetch Call _).
intros h y r Hit Eq Run Flow End.
assert(Kind:Yax op=guestFn_op_staticcall \/Yax op=guestFn_op_delegatecall)by(destruct Op as[->| ->];[right|left];reflexivity).
refine(Ygwx s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h y(Yax op)r ev rec kb D Root(reached_trans _ _ _ _ _ _ Site Hit)U P Time Floor KeyGap Order Kind Eq Run Flow Before After Buf Arena Ms Fr Sep(proj1 X)Layout(ex_intro _ aa(ex_intro _ ak L)) (conj Ix(conj Fields Marks))_).
intros pre en mid Prefix Data Reach Args Launch Live Record LayoutPre(value&Result)ReturnFrame.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as LocalHit.
pose proof(reached_trans _ _ _ _ _ _ Root LocalHit)as GlobalHit.
assert(Ok:YD2 s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(YgaO input ctxt s0 k sys s s op lower bs pl rows n bo arr tx log buf address msg fence first lo D Root Site U P Time Floor Order Arena Joint0).
apply(YgaL s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys s op lower kb D Root Site U P Time Floor KeyGap After Order(YVT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)).
apply(YgRJ s bs pl rows n bo arr tx log buf address msg fence first lo start s op Ms Before After).
exact(YgR3 s bs pl rows n bo arr tx log buf address msg fence first lo start s op ev root stack rec tail l kb Before After M Buf Arena Ms eq_refl N X(YVT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout) (ex_intro _ aa(ex_intro _ ak L))h(Yax op)pre None Kind eq_refl GlobalHit Hit Eq Prefix I Missing). }
destruct Live as(((Pres&Stack&_&Slot) & (_&a&b&New) & (IxPre&OrderPre&Mark) &Msg&High) &_).
pose proof(Ygby s pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo N X Hp Hi Ok High Record Slot)as Up.
pose proof(reached_trans _ _ _ _ _ _ GlobalHit Reach)as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.
pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ LocalHit Reach))as Le.
rewrite Launch in Le;cbn[snd]in Le.
pose proof(evaluate_clock _ _ _ _ Launch)as Le'.
pose proof(Ywj input ctxt s0 k lower en D U P Here ltac:(lia))as Aen.
pose proof(Yey pre en ev rec(eq_sym Data)Stack)as St.
assert(Log:Ypu en ev rec).
{ unfold Ypu,Yj;rewrite<-(f_equal fst Data:memory pre=memory en).
exact(YT8 _ _ _ _ Up(YQo _ _ _(proj1(proj1(proj2 X))))). }
pose proof(YgbY en mid ev rec(proj1 Men)Aen Fr Sep St Log Args Launch)as Push.
assert(Cs:YaI en ev rec tail).
{ exact(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St))) (YhJ pre en ev rec _(eq_sym(f_equal fst Data)) (Y8V s pre ev rec tail root stack Chain N Up)))). }
pose proof(YgcD en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push)as Entry.
pose proof(Ygwb en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push Launch)as Keys.
pose proof LayoutPre as(w&q&items&_&PW&_&_&Cache&_).
pose proof(proj1 Cache)as(top&Htop&_&HighTop&_).
assert(He:Yn en top)by(unfold Yn;rewrite<-(f_equal snd Data:globals pre=globals en);exact Htop).
assert(Hz:Yn mid stop).
{ change(Yn(Yl mid)stop);rewrite<-ReturnFrame,<-(End value Result);exact Hstop. }
pose proof(Ygeb en mid ev rec tail root stack top stop Men He HighTop Hz Entry)as Growth.
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0&_&B0&_).
destruct(evaluate_invariants _ _ _ _ Launch)as(D1&_&B1&_).
refine(YgwU start pre mid top stop bs pl rows n bo arr tx log buf address msg fence first lo kb Htop Hz Al(conj Growth Lim)_ _ _ Before After _ LayoutPre).
- rewrite D1,D0,(proj2 Men);symmetry;exact(proj2(path_mapped _ _ _ _ M GlobalHit)).
- rewrite B1,B0;exact(reached_byte_order _ _ _ _ Reach).
- intros key I0;rewrite(f_equal snd Data:globals pre=globals en);exact(Keys key I0).
- intros ws item Live a0 Above Below.
destruct(live_cache_unique pre w q ws item(proj1 Cache)Live)as(-> & ->).
destruct Live as(_&_&_&_&_&World&_).
rewrite(f_equal snd Data:globals pre=globals en)in World.
rewrite(f_equal fst Data:memory pre=memory en).
exact(Ygwu input ctxt s0 k op h en mid ev rec tail root stack w top D GlobalHit Op Reach Entry World ltac:(lia)He HighTop a0 Above Below).
Qed.
End ScanQuietStoragePush.
End Qbn7.
Module Qbn8.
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
Import QjC QbZG QgW QbmZ QbmU QT QU Qan Qni Qgy QQ Qai QJ Qb0 Qeq QaL QN QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Ygwz input ctxt s0 k lower sys s t bs pl rows n bo arr tx log builder msg fence first ws key ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_account)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Yb1 s bs tx ->88<=w2n ws ->w2n ws+40<=w2n bs ->Ya5 start ws -> (YcL bs key \/Yci s bs tx msg fence first key) ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yr1 s t ws bs.
Proof.
intros D start main Map Sys Path U P RM Reads Low End Work[Sep|Held]Addr Body Time;assert(SB:w2n YG<=w2n bs)by(pose proof(proj1 Work);lia).
- pose proof Reads as Idx.
assert(Mode:Yec s bs tx key).
{ destruct Sep as[L|H];[exact(QbZG.transfer_low_key s bs pl rows n bo arr tx log builder msg fence first key RM Idx L)|now left]. }
destruct(Ygl s bs tx key Idx Mode)as(Kp&Kb).
exact(YgvQ input ctxt s0 k sys s t ret lower ws bs pl rows n bo arr tx log builder msg fence first D Sys Path U P Body Time Work SB key Kp Kb Addr Low End RM).
- destruct(YlT s bs tx msg fence first key Held Reads)as(Tk&Bk).
exact(YgvX input ctxt s0 k lower sys s t ws bs pl rows n bo arr tx log builder msg fence first key ret D Map Sys Path U P Low End RM Work SB Tk Bk Addr Body Time).
Qed.
End Qbn8.
Module Qbn9.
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
Import QjC QaC Qbf Qjr QbNE Qbkl QbYT QA3 Qbi2 QdU Qb3 QbmU QC8 Qbn8 Qih QcQ Qat QT QU Qan Qaa Qah QaE Qgy Qm0 QSt QQ QbO Qa9 QbF Qt5 Qod QY6 Qac Qai Qaq QJ QaW Qb0 Qab QY QQ6 QaL QaQ QQX QN Qar SiteTracker QG Qae QyJ Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem Ygx0 input ctxt initial k sys s t ret lower ws bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_account_optional)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ya5 start ws ->w2n YG<=w2n bs ->forall key,account_key_phase true s tx key ->Yfm s bs key ->Ya s(strlit "addr")key ->88<=w2n ws ->w2n ws+40<=w2n bs ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Yam t bs pl rows n bo arr tx log builder msg fence first/\Yr1 s t ws bs.
Proof.
intros D start Sys At U P Run Time Work Sponge key Kp Kb Ka Low End RM.
pose proof(QY.reached_trans _ _ _ _ _ _ Sys At)as Visit.
pose(O:=fun b len=>YS bs pl rows n bo arr tx log builder fence first b len \/ (b=ws/\len=40)).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(WsR:O ws 40)by(right;split;reflexivity).
pose proof(band_owns s ws bs pl rows n bo arr tx log builder msg fence first Low End RM)as Tables.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(Qah.YQ guestAst _ initial D)).
assert(W:YHt(Yh guestFn_get_account_optional)s(fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first/\YZ u bs tx msg fence first O/\frozen O ws s u)).
{ intros en last v AtW(Rm&Ro&Fz)Read.
pose proof(QY.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct Work as(Front&_&_&nib&Nib&Before).
pose proof(eq_trans(Yj3 input ctxt initial k sys after_block_read en D Sys(QY.reached_trans _ _ _ _ _ _ At AtW))Nib)as NibNow.
pose proof Rm as(q&os&fs&warm' &Hq&Aq&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
pose proof Ro as(q' &oo&ff&ww&Hh&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yn in Hh,Hq;rewrite Hq in Hh;injection Hh as<-.
pose proof(Bounds ws 40 WsR)as Fit.
pose proof(Ya7 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yx6 input ctxt initial k en last lower ws q nib v D Where U P ltac:(lia)Hq Aq ltac:(lia)Front NibNow Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
destruct(QSt.indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' &nb&B&Nb&Prior).
rewrite Bs in B;injection B as<-.
destruct(Yx6 input ctxt initial k en last lower bs q nb v D Where U P ltac:(lia)Hq Aq ltac:(lia)Sponge Nb Prior Read)as(other&Hother&_&_&_&_&_&_&BK).
split;[exact(Y4o en last bs pl rows n bo arr tx log builder msg fence first q next Rm Hq Hn Aln Span BG TG Dom Be BK)|].
split;[exact(Yf3f en last bs tx msg fence first O q next Ro P88 Hq Hn Aln Span BG TG Dom Be BK)|].
intros a T;rewrite(Keep a(proj1 T)(Yfum ws en bs tx msg fence first O q a Ro Hq T));exact(Fz a T). }
destruct(Yful ws(Yh guestFn_get_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O(path_mapped _ _ _ _ M Visit) (reached_root _ _)RM Tables(fun a _=>eq_refl)BsR TxR MsgR Kp Kb Ka W Run)as(Post&_&Keep).
split;[exact Post|].
intros q L H;apply Keep;split;[exact L|].
exists(n2w 88),(w2n bs+80-88);split;[exact P88|].
unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem Ygx1 ws input ctxt s0 k sys(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower kb bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let C:=fun y:S=>Yn4 o y bs pl rows n bo arr tx log buf address msg fence first lo kb in reached QG.entry_call start main sys ->reached main sys opcode h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped h ->Ycj o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->Yl h=Yl o ->YcD bs tx msg fence first o ev ->Yal bs tx ->lreach opcode h site x ->YN site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->88<=w2n ws ->w2n ws+40<=w2n bs ->Ya5 start ws ->Yr1 x z ws bs.
Proof.
intros D start main builder C Sys Hit U P Time Sponge Before After Layout M B Eq Loc Order At Here En Run Bound Low End Work.
pose proof(YeS _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Into.
destruct(YgnC input ctxt s0 k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z D(reached_trans _ _ _ _ _ _ Sys Hit)U P M Eq B Loc Sponge Order At Here En Run Bound)as(key&Key&Ix&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(reached_trans _ _ _ _ _ _ Hit Into)as Path.
pose proof(YiT x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
assert(A:Ya y(strlit "addr")key)by reflexivity.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
exact(Ygwz input ctxt s0 k lower sys y z bs pl rows n bo arr tx log builder msg fence first ws key v D M0 Sys Path U P(proj1 I) (proj2(proj2 I))Low End Work(YgU x y bs tx msg fence first key(Ya3 x y _ _ _ _ _ eq_refl)Key)A Run Bound).
Qed.
Theorem Ygx2 ws input ctxt s0 k sys(en z o:S)ret lower kb bs pl rows n bo arr tx log buf address msg fence first lo target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let C:=fun x:S=>Yn4 o x bs pl rows n bo arr tx log buf address msg fence first lo kb in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_is_account_alive)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yd2 en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")target ->(w2n Yy<=w2n target/\w2n target+20<=dimword 64) ->88<=w2n ws ->w2n ws+40<=w2n bs ->Ya5 start ws ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->Yr1 en z ws bs.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Layout Ix Addr Mode Low End Work Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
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
pose proof(YaP _ _ _ _ At)as T;rewrite B in T;cbn[snd]in T.
pose proof(YiT en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(Ygl x bs tx target(proj2(proj2 I))(or_introl Mode))as(Kp&Kb).
pose proof(proj2(Ygx0 input ctxt s0 k sys x y _ lower ws bs pl rows n bo arr tx log builder msg fence first D Sys At U P B ltac:(lia)Work Sponge target Kp Kb eq_refl Low End(proj1 I)))as Keep.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YI _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdA _(Yb2 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
intros q Lq Hq;refine(eq_trans(f_equal(fun mem=>mem q) (f_equal fst Data:memory last=memory u))_).
exact(Keep q Lq Hq).
Qed.
Theorem Ygx3 ws input ctxt s0 k sys(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower kb bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let C:=fun y:S=>Yn4 o y bs pl rows n bo arr tx log buf address msg fence first lo kb in reached QG.entry_call start main sys ->reached main sys opcode h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped h ->Ycj o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->lreach opcode h site x ->YN site(strlit "is_account_alive")args ->QJ.entry_call x(strlit "is_account_alive")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->88<=w2n ws ->w2n ws+40<=w2n bs ->Ya5 start ws ->Yr1 x z ws bs.
Proof.
intros D start main builder C Sys Hit U P Time Sponge Before After Layout M B At Here En Run Low End Work.
pose proof(YeS _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Into.
destruct(YU2 h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Sponge At Here)as(Ix&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct(YaM _ _ _(proj1 B))as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(Ygx2 ws input ctxt s0 k sys y z o v lower kb bs pl rows n bo arr tx log buf address msg fence first lo(ev+n2w 240)%w D Sys(reached_trans _ _ _ _ _ _ Hit Into)U P Time Sponge Before After Layout(YiT x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)eq_refl(conj Hi Fit)Low End Work Run).
Qed.
End Qbn9.
Module QbnA.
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
Import QdE QhU Qbn4 QbGH QbGX QbBc QT QbGK Qag Qtb Qch QbG8 Qan Qao Qbz QaV QaG QbGt QaP QbGw QMl QbGD Qbg Qrl QaU QbGR QbGQ QbGs QbGa QbGl QbFz QbG7 QbG3 Qgp QZB Q8F Qgk QLO QdD Qj6 QbGL Qaf Qaq QsM QJ QbGe QLF QMC QY QN QbGE QG QuT Qae Qco QvG.
Open Scope N_scope.
Local Opaque evaluate.
  Theorem Ygx4 input ctxt s0 k s head child bs hp a r t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start prologue s ->reached prologue s YhM head ->YE head child ->YH child ->w2n YG<=w2n bs ->FLOOKUP(globals head)(strlit "ws")=Some(ValWord bs) ->Yn head hp ->w2n hp<=scratchStart ->w2n bs<=w2n a ->w2n a+8<=w2n hp ->evaluate(YhM,head)=(r,t) ->Yah r ->memory t a=memory head a.
Proof.
intros D start Site Reach ActiveHead Fr Front Name Ptr High Above Bound Run Flow.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0085.QbGD.quiet_after_init as(_&_&_&_&K).
destruct ProofBatch0087.QsM.journal_entry_checks as(_&_&_&Closed&Init).
destruct(Yfz _ _ _ Closed _ _ _ _ C Init QdE.prologue_requires_initialization Site)as(q&st&Q&InitAt&Path).
pose proof(Yc3 Yd7 _ _ _ _ C InitAt Q)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(Ygws input ctxt s0 k st D InitAt)as(base&ws&hdr&Bs&Dig&Fit&Header&Limit&Rooms).
pose proof(YJ _ _ C _ _ InitAt)as Cs.
pose proof(reached_trans _ _ _ _ _ _ Path Reach)as ToHead.
pose proof(reached_trans _ _ _ _ _ _ Site Reach)as Root.
rewrite(proj2(Yaj _ _(proj1 ws_pointer_after_init)_ _ _ _ Cs(proj2 ws_pointer_after_init)ToHead))in Name.
rewrite Bs in Name;injection Name as<-.
assert(HeadRooms:YHS head(w2n a)).
{ refine(Yfa0 _ _ _ head _ _ Cs K ToHead Rooms _);lia. }
pose proof(YJ _ _ C _ _ Root)as Code.
refine(YfDv head t r(Yi6 a(memory head a))Code _ Run Flow _);[|reflexivity].
intros p entry name actual bd als art _ At Called Family Enter addr Eq.
change(addr=a)in Eq;subst addr.
pose proof(YfZi head entry p name actual Code At Called Family)as Origin;subst entry.
pose proof(Qch.entry_body head name actual bd als art Code Enter)as ->.
assert(Alias:Qch.bodyof name=Qgp.bodyof name)by(unfold Qch.bodyof,Qgp.bodyof;reflexivity).
rewrite Alias in Enter|- *.
set(handler:=set_locals als(dec_clock head)).
assert(Floor:forall z y sh xs tail,reached(Qgp.bodyof name)handler(DecCall y sh(strlit "alloc")xs tail)z ->exists hp',Yn z hp' /\ w2n hp<=w2n hp'<=scratchStart).
{ intros z y sh xs tail Visit.
refine(YeOI handler z name(w2n hp)y sh xs tail Family Code _ Visit).
exists hp;exact(conj Ptr(conj(N.le_refl _)High)). }
assert(Below:w2n a<w2n child)by(destruct Fr as(L&_);lia).
assert(HR:YHS handler(w2n a))by exact HeadRooms.
assert(Caller:reached QG.entry_call start p head)by exact(reached_trans _ _ _ _ _ _ Root At).
pose proof ActiveHead as A.
assert(Mark:YNB p=true).
{ destruct p;cbn[YN]in Called;try contradiction;destruct Called as[->_];exact Family. }
destruct(YeOG input ctxt s0 k p head D Caller Mark)as(M&_&Gsha).
destruct(decide(name=strlit "pre_sha256"))as[->|Different].
{ assert(B:Qgp.bodyof(strlit "pre_sha256")=Yh guestFn_pre_sha256)by(vm_compute;reflexivity).
rewrite B in Enter,Floor|- *.
refine(YfZn head actual als art child _(w2n hp)M Gsha Enter A Fr Below ltac:(lia)_ Floor).
all:lia. }
destruct(decide(name=strlit "pre_ripemd160"))as[->|OtherName].
{ assert(Actual:reached QG.entry_call start(YhM)head).
{ exact(reached_trans _ _ _ _ _ _ Site Reach). }
destruct(YeRG input ctxt s0 k _ head D Actual)as(h&x&pad&RG).
destruct(Yfa1 head _ h x pad HeadRooms RG)as(H&X&Ppad).
assert(Ge:YEZ head h x pad)by exact RG.
assert(B:Qgp.bodyof(strlit "pre_ripemd160")=Yh guestFn_pre_ripemd160)by(vm_compute;reflexivity).
rewrite B in Enter,Floor|- *.
refine(YfZy head actual als art child _(w2n hp)h x pad Code Ge Enter A Fr Below H X Ppad _ Floor).
lia. }
destruct(decide(name=strlit "pre_blake2f"))as[->|NoBlake].
{ assert(Full:Yfs(Qgp.bodyof b2R)handler a).
{ refine(YfaY head actual als art child a Code Enter A Fr Below ltac:(lia)HR _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(YhB _ handler _ Code Full(Qgp.bodyof b2R,handler) (reached_root _ _)(checked_callee head _ _ _ _ _(proj1 M)Enter)res final Eval). }
destruct(Yfaf name Family NoBlake OtherName Different)as[ClosedCase|Remaining].
2: {
assert(FrontA:w2n YG<=w2n a)by lia.
assert(Ws:FLOOKUP(globals head)(strlit "u256_ws")=Some(ValWord ws)).
{ rewrite(proj2(Yaj _ _ YeON _ _ _ _ Cs(proj2(proj2(proj2 ws_order_checks)))ToHead));exact Dig. }
assert(W:FLOOKUP(globals head)(strlit "u256_ws")=Some(ValWord ws))by exact Ws.
assert(Alloc:forall y sh xs tail' z,reached(Qgp.bodyof name)handler(DecCall y sh(strlit "alloc")xs tail')z ->exists ptr,Yn z ptr/\w2n a+8<=w2n ptr<=scratchStart).
{ intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
destruct(ProofBatch0086.QbGw.remaining_cases name Remaining)as[->|[InBn|[->|[->|[->| ->]]]]].
- exact(Yfas Yfaw kzg_in head actual als art child a(proj1 kzg_check)Yfax M Gsha FrontA Enter A Fr Below Alloc).
- pose proof(YfbG head name actual als art child a InBn(proj1 M)Enter A Fr Below Alloc)as Full.
intros res final Eval _;exact(YhB _ handler _ Code Full(Qgp.bodyof name,handler) (reached_root _ _)(checked_callee head _ _ _ _ _(proj1 M)Enter)res final Eval).
- exact(YfbS head actual als art child a ws M W ltac:(lia)ltac:(lia)Enter A Fr Below Alloc).
- destruct(YeOK input ctxt s0 k p head D Caller Mark)as(_&Layout).
exact(Yfbe head actual als art child a ws Layout FrontA M W ltac:(lia)ltac:(lia)Enter A Fr Below Alloc).
- refine(Yfbw head actual als art child a(proj1 M)Enter A Fr Below Alloc _).
intros sub z VisitZ;apply(YfEk input ctxt s0 k p head D Caller Mark sub z).
exact(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root p head) (call_child p head _ actual _ als art Called Enter))VisitZ).
- assert(MemberH:List.In(header_key,96)statT)by(right;right;left;reflexivity).
unfold root_keeps in K;rewrite forallb_forall in K.
assert(Hh:FLOOKUP(globals head)header_key=Some(ValWord hdr)).
{ rewrite(proj2(Yaj _ _(YHy _ _ MemberH)_ _ _ _ Cs(K _ MemberH)ToHead));exact Header. }
refine(YfcH head actual als art child a(proj1 M)Enter A Fr Below Alloc _).
intros key span v[Eq|[]]V;injection Eq as<- <-.
change(FLOOKUP(globals handler)header_key=Some(ValWord v))in V.
assert(HG:globals handler=globals head)by reflexivity;rewrite HG in V.
rewrite Hh in V;injection V as<-;unfold Ylt;lia. }
assert(Full:Yfs(Qgp.bodyof name)handler a).
{ refine(Yfad head name actual als art child a ClosedCase Family Code Enter A Fr Below _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(YhB _ handler _ Code Full(Qgp.bodyof name,handler) (reached_root _ _)(checked_callee head _ _ _ _ _(proj1 M)Enter)res final Eval).
Qed.
End QbnA.
Module QbnB.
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
Import QhU QDI Qbez QFp QbmU QbnA Qat Qag Qch QcK Qan Qao QaG Qah QQ Qgk QdD Qaf Qaq QJ QbD QY QN Qdm QG Qkp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybw x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YnX pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yyf pre bs pl rows n bo arr tx log builder msg fence first).
Lemma paid_dispatch_band input ctxt s0 k(p:S)child ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start prologue p ->YE p child ->YH child ->sourceBase<=w2n bs ->w2n YG<=w2n ws ->FLOOKUP(globals p)(strlit "ws")=Some(ValWord ws) ->forall site args,YN site(strlit "run_precompile")args ->YcQ prologue p(fun x=>Ready x/\Yr1 pre x ws bs)site(strlit "run_precompile")args.
Proof.
intros D start Root Ev Fr Low Front Name site args Here x b ls rt r y At(Init&Band)Enter Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YJ _ _(proj1 M)_ _ Root)as Cp.
pose proof(YJ _ _ Cp _ _ At)as C.
assert(A:YE x child).
{ unfold YE;rewrite(proj2(Yaj _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=YhM)by(rewrite(Qch.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(YbI _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Hit.
pose proof(proj1(proj1 Init))as(hp&old&fresh&warm&Ptr&Al&Lim&BT&TF&FM&Top&FH&Bs&_).
split.
- exact(Ygf9 pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child D Root Ev Fr Low site args Here x YhM ls rt r y At Init Enter Run Flow).
- assert(World:FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws)).
{ rewrite(proj2(Yaj _ _(proj1 ws_pointer_after_init)prologue p YhM en Cp eq_refl Visit));exact Name. }
intros a Above Below.
exact(eq_trans(Ygx4 input ctxt s0 k p en child ws hp a r y D Root Visit A Fr Front World Ptr Lim Above ltac:(lia)Run Flow)(Band a Above Below)).
Qed.
End Prologue.
End QbnB.
Module QbnC.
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
Import QDI QbXG Qbeu QFp QbmU Qat QT Qjd Qaa Qao QaG QQ QJ QN Qdm QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybw x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YnX pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yyf pre bs pl rows n bo arr tx log builder msg fence first).
Lemma Ygx5 input ctxt s0 k(x y:S)child floor rv ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)x ->YH child ->YE x child ->scratchStart<=w2n floor ->Yhu x child floor ->Ready x ->Yr1 pre x ws bs ->evaluate(Yh guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->Ready y/\Yr1 pre y ws bs.
Proof.
intros D start M Reach Fr Ev Lo Fresh Init Prior Run.
pose proof(proj1(proj1 Init))as(hp&old&fresh&warm&Ptr&Al&Lim&BT&TF&FM&Top&FH&_).
split;[exact(Ygf1 pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k x y child floor rv D M Reach Fr Ev Lo Fresh Init Run)|].
intros a Above Below.
rewrite<-(Prior a Above Below).
assert(Low:w2n a+8<=w2n hp)by lia.
refine(Y06 input ctxt s0 k x y child hp rv a D M Reach Fr Ev Ptr Lim Low _ Run).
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
End QbnC.
Module QbnD.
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
Import QDI QbnC QFp Qbew QbmU Qat QfK QT Qag Qch QcK Qjd Qao Qjt QaG Qah QaU QQ Qac QdH QjS Qzi QdD QbBw Qaf Qaq QJ QbD Qaj Q0I QY QN Qdm QG Qkp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybw x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YnX pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yyf pre bs pl rows n bo arr tx log builder msg fence first).
Variable ws:word 64.
Local Abbreviation Both:=(fun x:S=>Ready x/\Yr1 pre x ws bs).
Lemma Ygx6(x y:S):Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Both x ->Both y.
Proof.
intros E D B(Init&Old);split.
- exact(Ygf5 pre bs pl rows n bo arr tx log builder msg fence first x y E D B Init).
- intros a L U;rewrite(f_equal fst E:memory y=memory x);exact(Old a L U).
Qed.
Lemma paid_prologue_band input ctxt s0 k(p z:S)child floor lower r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start prologue p ->YE p child ->YH child ->scratchStart<=w2n floor ->Yhu p child floor -> (forall w,w2n floor<w2n w ->Yxs p w) ->Both p ->evaluate(prologue,p)=(r,z) ->Yah r ->lower<=clock z -> (forall site s args body ls rt,reached prologue p site s ->YN site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yah outcome ->Both t) -> (forall site args,YN site(strlit "run_precompile")args ->YcQ prologue p Both site(strlit "run_precompile")args) ->Both z.
Proof.
intros D start Root Ev Fr Lo Fresh Protect Init Run Flow Time Move Precompile.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof Ygf4 as Check.
refine(Yu9 prologue p Both Ygx6 YHj _ Mp _ Check p r z(reached_root _ _)Init Run _).
2:{ destruct r;[exact Flow|contradiction]. }
intros site f args Name Here.
destruct(Y5F f Name)as[->|[->| ->]].
- intros x b ls rt v y At _ Enter Body Good;exact(Move site x args b ls rt At Here Enter v y Body Good).
- exact(Precompile site args Here).
- intros x b ls rt v y At Prev Enter Body Good.
assert(F:Yhu x child floor).
{ apply(Yuq p x child floor Fr Fresh).
intros w Later.
refine(YYL input ctxt s0 k p x site w lower D Root _ _ At(ex_intro _ args Here)).
- rewrite Run;exact Time.
- intros q u a bd ls0 rt0 rr t R Call Entry E Fl _;exact(Protect w Later q u a bd ls0 rt0 R Call Entry rr t E Fl). }
pose proof(YJ _ _(proj1 Mp)_ _ At)as C.
assert(A:YE x child).
{ unfold YE;rewrite(proj2(Yaj _ _(proj1 closed_active_frame)_ _ _ _(proj1 Mp)(proj1 prologue_keeps_active)At));exact Ev. }
destruct(YcN x y(strlit "emit_transfer_log")args b ls rt v C ltac:(vm_compute;reflexivity)Enter Body Good)as(rv& ->).
assert(B:b=Yh guestFn_emit_transfer_log)by(rewrite(Qch.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(YbI _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
exact(Ygx5 pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k(set_locals ls(dec_clock x))y child floor rv ws D M(reached_trans _ _ _ _ _ _ Root Visit)Fr A Lo F(YQB pre bs pl rows n bo arr tx log builder msg fence first x(set_locals ls(dec_clock x))eq_refl(proj1 Prev)) (proj2 Prev)Body).
Qed.
End Prologue.
End QbnD.
Module QbnE.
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
Import QDI QFp Qbev QbmU Qat QT Qag QfX Qd3 Qhj Qcl Qaa QbL Qao QaG QbK QaU QQ QdD QJ Qab QN Qdm QbAl Qlw QzL Qf0 Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybw x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YnX pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yyf pre bs pl rows n bo arr tx log builder msg fence first).
Variable ws:word 64.
Local Abbreviation Both:=(fun x:S=>Ready x/\Yr1 pre x ws bs).
Lemma Ygx7(x y:S):Yl y=Yl x ->Both x ->Both y.
Proof.
intros E(R&W);split.
- exact(YQB pre bs pl rows n bo arr tx log builder msg fence first x y E R).
- intros a L U;rewrite(f_equal memory E:memory y=memory x);exact(W a L U).
Qed.
Lemma Ygx8(x y:S)ev rec:Both x ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->memaddrs y=memaddrs x ->be y=be x -> (forall k,List.In k Yd8K ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) -> (forall a,Ye3 ev rec a ->memory y a=memory x a) ->Both y.
Proof.
intros(R&Old)Fr Lo Gap Dom Byte Keys Keep.
pose proof(proj1(proj1 R))as(hp&old&fresh&warm&Ptr&Al&Lim&BT&TF&FM&MF&FH&_).
split;[exact(Ygf2 pre bs pl rows n bo arr tx log builder msg fence first x y ev rec R Fr Lo Gap Dom Byte Keys Keep)|].
intros a L Bound;rewrite<-(Old a L Bound).
apply Keep;destruct Fr as(_&Top&_);change(w2n ev+280<=2965299200)in Top.
change(w2n Yy)with scratchStart in Lim;split.
+intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite Yo in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
+intro Eq;subst a;rewrite Yo in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma Ygx9(s t:S)ev rec ret:mapped s ->empty_word s ->YE s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev -> (forall en z r,reached(Yh guestFn_frame_start)s prologue en ->Yl en=Yl s ->evaluate(prologue,en)=(r,z) ->Yah r ->Both z) ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Both t.
Proof.
intros M Empty Ev Cur Fr Lo Gap Keep Run.
destruct(YVb _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Site&Path&Tail&End).
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yap _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yap _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Cur. }
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\Both before).
{ destruct Path as[(v&B&_&S0)|(v&handler&B&Err&S0&Ch&Catch)].
- split;[rewrite(f_equal globals S0:globals before=globals z);exact(proj2(Bind _ B))|].
exact(Ygx7 z before S0(Keep en z _ Site Entry B Logic.I)).
- destruct(Yh5 handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact S0.
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YI _ _ _ _ B Men)).
assert(Em:empty_word st).
{ change(empty_word(Yl st));rewrite Hst;change(Yil z(strlit "evm_empty")).
refine(YtF _ en z _ _ _ B);change(empty_word(Yl en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez&Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(exception_table_frame st u ev rec err rv Mst Em V R Fr Gap Loc Hand)as(Keys&Safe).
destruct(YMp st u ev rec rv(proj1 Mst)V R Hand)as(_&Cu&_).
split;[rewrite(f_equal globals Res:globals before=globals u);exact Cu|].
apply(Ygx7 u before Res).
destruct(evaluate_invariants _ _ _ _ Hand)as(D&_&Byte&_).
exact(Ygx8 st u ev rec(Ygx7 z st Hst(Keep en z _ Site Entry B eq_refl))Fr Lo Gap D Byte Keys Safe). }
destruct Pre as(R&Prev).
apply(Ygx7 last t End).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&Byte&_).
destruct(YK6 _ _ _ _ R Tail)as(G&W).
refine(Ygx8 before last ev rec Prev Fr Lo Gap D Byte _ _).
- intros;now rewrite G.
- intros a Away;destruct W as[->|(_&Safe)];[reflexivity|exact(Safe a(proj2 Away))].
Qed.
End Prologue.
End QbnE.
Module QbnF.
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
Import Qem QcC Qbdn Qfk QbmO Qbn6 QZ QT Qan Qaa QdG QfE QJ Qv6 Qgg QN Qau QG Qld.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YgxA(s t:S)ws item:Yaz s ws item ->Yaz t ws item -> ~Y9x s t ws(Yq item).
Proof.
destruct item as[tab size lanes[ks ns ord half]].
intros(hp&_&_&_&_&_& (_&Ptr) &_&_&_&_&_&Old) (stop&_&_&_&_&_& (_&Slot) &_&_&_&_&_&New).
destruct(YKF _ _ _ _ _ _ Old)as(_&_&_&_&_&pos&next&live&slots&Lay&Head&_).
destruct(YKF _ _ _ _ _ _ New)as(_&_&_&_&_&pos' &next' &live' &slots' &Lay' &Head' &_).
change(YdT s tab ks ns ord pos size(8*lanes)(2*half))in Lay.
change(YdT t tab ks ns ord pos' size(8*lanes)(2*half))in Lay'.
destruct Lay as(_&_&_&_&_& (_&Len) & (_&Str) & (_&Keys) & (_&Nodes) &_& (_&Order)).
destruct Lay' as(_&_&_&_&_& (_&Len') & (_&Str') & (_&Keys') & (_&Nodes') &_& (_&Order')).
change(Ydt s tab(YsG slots)next(2*half)(8*lanes))in Head.
change(Ydt t tab(YsG slots')next'(2*half)(8*lanes))in Head'.
pose proof(proj2(Head 80(n2w(2*half))ltac:(auto)))as Cap.
pose proof(proj2(Head' 80(n2w(2*half))ltac:(auto)))as Cap'.
intros[Diff|(i&I&Diff)].
- apply Diff;exact(eq_trans Slot(eq_sym Ptr)).
- apply Diff;cbn[Yq];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];congruence.
Qed.
Lemma YgxB input ctxt s0 k op h en t ev rec tail root stack ws item(s:S)pl bs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0) (Yh(Yax op))h -> (op=244 \/op=250) ->reached(Yh(Yax op))h Ybm en ->YgcC en t ev rec tail root stack ->w2n YG<=w2n ws ->Yaz s ws item ->Yaz en ws item ->~YgvG s t pl bs.
Proof.
intros D Site Op Path Entry Front Old Live(w&q&Other&_&Base&_&Change).
destruct(live_cache_unique s ws item w q Old Other)as(-> & ->).
pose proof Live as(hp&Ptr&_&Hi&Low&Ready).
pose proof(YlB en hp ws item Low Ready(Yq item)88(or_intror(or_introl(conj eq_refl eq_refl))))as(_&_&Fit).
change(w2n hp<=scratchStart)in Hi.
pose proof(Ygwu input ctxt s0 k op h en t ev rec tail root stack ws hp D Site Op Path Entry(proj1 Ready)Front Ptr Hi)as Keep.
apply(YgxA s en ws item Old Live).
assert(Cell:forall b i,w2n ws<=w2n b ->w2n b+i+8<=w2n hp ->Yj t b i=Yj en b i).
{ intros b i Lo End;unfold Yj;apply Keep;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct Change as[Slot|(i&I&Diff)].
- left;rewrite<-Cell by lia;exact Slot.
- right;exists i;split;[exact I|];rewrite<-Cell by(cbn in I;lia);exact Diff.
Qed.
End QbnF.
Module QbnG.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QaC QZ QT QT4 Qb0c QaE QQ Qac QbC QJ Qab Qmk QrW Qb0T QaL QG2 QUZ Qar Qau QaT Qae Qa0.
Open Scope N_scope.
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation table_set:=(Yh guestFn_htab_set).
Local Abbreviation journal_del:=(Yh guestFn_jdel).
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.
Local Definition storage_outer_row:=Build_record_table 32 20 24 8.
Local Lemma YgxC(bs a:word 64):88<=w2n a/\w2n a+8<=w2n bs ->YA(n2w 88) (w2n bs+80-88)a.
Proof. unfold YA;change(w2n(n2w 88:word 64))with 88;lia. Qed.
Theorem YgxD {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret a:mapped en ->Yam s bs pl rows n bo arr tx log builder msg fence first ->reached clear_storage en table_set s ->evaluate(table_set,s)=(Some(panSem.Return ret),t) ->88<=w2n a/\w2n a+8<=w2n bs ->memory t a=memory s a.
Proof.
intros Map Layout Visit Run Cell.
pose proof Layout as(h&past&fresh&warm&Ptr&Al&Fit&Bs&Tx&Fence&Msg&First&Block&Ts&BlockRows&TxRows&WarmRows&Group&Distinct&Bounds).
destruct(Y2X en s tx(proj1 Map)Visit Ts)as(tab&key&_&Field&T&K&V).
destruct(YzN s bs pl rows n bo arr tx log builder msg fence first storage_mark_row tab Layout ltac:(unfold storage_mark_row;cbn[tx_rows List.In];tauto)Field)as(hp&row&Hp&Hi&Address&_&Ready&Apart).
unfold Yn in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-;subst tab.
assert(Own:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;unfold Ybz;right;right;right;right;right;auto).
assert(Low:88<=w2n(n2w 88:word 64))by(exact(proj1(Bounds _ _ Own))).
exact(Yk7 s t h row key(n2w 1)ret Ready Ptr Hi(path_mapped _ _ _ _ Map Visit)T K V Run(n2w 88)(w2n bs+80-88)a Low ltac:(unfold YA in*;lia)ltac:(change(w2n(n2w 88:word 64))with 88;lia)((proj1(YfH _ _))Apart _ _ Own) (YgxC bs a Cell)).
Qed.
Theorem YgxE {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret a:mapped en ->Yam s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->Yj s tx 32=Yj en tx 32 ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->reached clear_storage en journal_del s ->evaluate(journal_del,s)=(Some(panSem.Return ret),t) ->88<=w2n a/\w2n a+8<=w2n bs ->memory t a=memory s a.
Proof.
intros Map Layout Ts Outer Before After Log Cap Visit Run Cell.
pose proof Layout as(h&past&fresh&warm&Ptr&Al&Fit&Bs&Tx&Fence&Msg&First&_).
destruct(YZf en s tx(proj1 Map)Visit Ts)as(tab&key&_&Slot&T&K).
destruct(YeaU clear_storage en s t bs pl rows n bo arr tx log builder msg fence first tab key ret Map Layout Before After Log Cap T K Visit Run)as[Early|(inside&last&v&Seen&Eval&End&Live&Table&Key&Fields&Keep&hp&stop&Heap&Stop&Align&Span&BsG&TxG&Domain&Byte&Writes)].
- exact(f_equal(fun data=>fst data a)Early).
- unfold Yn in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
assert(AtField:Yj inside tx 32=Word tab)by(rewrite Fields by lia;now rewrite Outer,Slot).
destruct(YzN inside bs pl rows n bo arr tx log builder msg fence first storage_outer_row tab Live ltac:(unfold storage_outer_row;cbn[tx_rows List.In];tauto)AtField)as(next&row&Next&Hi&Address&_&Ready&Apart).
subst tab.
assert(Own:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;unfold Ybz;right;right;right;right;right;auto).
assert(Disjoint:Yau(fun b len=>b=n2w 88/\len=w2n bs+80-88)row).
{ intros b len b' len' [-> ->]Segment;exact(Apart _ _ _ _ Own Segment). }
change(memory(Yl t)a=memory s a);rewrite End.
change(memory last a=memory s a).
rewrite(Ywu inside last row next v Ready(proj1(path_mapped _ _ _ _ Map Seen))Table Eval a(Yd34 row(n2w 88) (w2n bs+80-88)a Disjoint(YgxC bs a Cell))).
apply Writes;[left;lia|lia].
Qed.
End QbnG.
Module QbnH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaC QhH Qbf QbnG QZ QT QbMT QbMI QbMM Qb0c QU Qav Qd8 QajC QaE QQ Qa9 QdX QfH QQJ Qac QdH QE4 Qaf Qaq QacZ QJ QbMN Qeq Qab Qaj Qcv QaL QUZ QbMO QN Qau Qay QbMU Qbx QaT QxZ Qae Qa7 QdS Qak QkR Qa0 QEJ QcI.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation table_set:= (Yh guestFn_htab_set).
Local Abbreviation Yu4:= (Yh guestFn_sk_make).
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Local Definition storage_clear_summarized_call f:=mark_call f||key_call f||bool_decide(f=strlit "jdel").
Local Definition clear_site(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>storage_clear_summarized_call f|_=>false end.
Local Definition clear_names:=Eval vm_compute in call_closure 5000[](QdX.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_names.
Local Definition prefix_callee f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.
Local Example storage_clear_prefix_checked:forallb(YaG clear_site in_clear)(functions guestAst)=true/\ reached_prefix_check clear_site in_clear prefix_leaf prefix_callee clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example clear_prefix_decls:FLOOKUP Yi(strlit "htab_set")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\ FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yu4,One)) /\ YeV(strlit "htab_set")=true/\YeV(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi arithmetic_reader arithmetic_read_only.
Local Definition storage_mark_row:=Build_record_table 24 52 56 32.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Theorem YgxF {F}(en caller:state 64 F)site f args bs pl rows n bo arr tx log builder msg fence first:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en ->Yb1 en bs tx ->Yb6 en tx ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) -> (forall spec,List.In spec tx_rows ->Ygq en tx spec) ->reached clear_storage en site caller ->YN site f args ->storage_clear_summarized_call f=true ->R caller/\Yb1 caller bs tx/\Yb6 caller tx/\ (forall spec,List.In spec tx_rows ->Ygq caller tx spec) /\ (forall off,off+8<=72 ->Yj caller tx off=Yj en tx off) /\ (forall a,scratchStart<=w2n a ->memory caller a=memory en a) /\ (forall a,(88<=w2n a/\w2n a+8<=w2n bs) ->memory caller a=memory en a).
Proof.
intros R Map Ready Reads Floor Order Key Linked At Call Marker.
set(P:=fun s=>R s/\Yb1 s bs tx/\Yb6 s tx/\ (forall spec,List.In spec tx_rows ->Ygq s tx spec) /\ (forall off,off+8<=72 ->Yj s tx off=Yj en tx off) /\ (forall a,scratchStart<=w2n a ->memory s a=memory en a) /\ (forall a,(88<=w2n a/\w2n a+8<=w2n bs) ->memory s a=memory en a)).
assert(MemberMark:List.In storage_mark_row tx_rows)by(right;right;left;reflexivity).
assert(Fit:w2n(YD bs)+52<=dimword 64).
{ pose proof(proj2 Order);pose proof(w2n_lt tx);lia. }
assert(Same:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Data Dom Byte(Tables&Indexes&Ordered&Links&Cells&Scratch&EarlyCells);split.
- exact(Yzr s t bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YFt s t bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+assert(Keep:forall off,Yj t tx off=Yj s tx off)by(intro off;exact(f_equal(fun m=>m(tx+n2w off)%w)(f_equal fst Data))).
split;[apply(Yh7 s t tx Ordered);intros spec _;apply Keep|].
split.
*intros spec Member;exact(YCm s t tx spec Data Dom Byte(Links spec Member)).
*split.
{ intros off FitOff;rewrite Keep;exact(Cells off FitOff). }
split.
{ intros a High;rewrite(f_equal fst Data:memory t=memory s);exact(Scratch a High). }
intros a Cell;rewrite(f_equal fst Data:memory t=memory s);exact(EarlyCells a Cell). }
assert(Mark:clear_site site=true).
{ destruct site;cbn[YN]in Call;try contradiction;destruct Call as[-> ->];exact Marker. }
destruct storage_clear_prefix_checked as(Closed&Prefix).
refine(YdaT clear_storage en P Same Map clear_site in_clear prefix_leaf prefix_callee clear_storage en site caller _ _ Closed Prefix(reached_root _ _)(conj Ready(conj Reads(conj Floor(conj Linked(conj(fun _ _=>eq_refl)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))))))At Mark).
- intros p Good s r t Visit Live Run Flow.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Same s t(YdA _(@Yb2 F 10)p Good s t r(YJ _ _(proj1 Map)_ _ Visit)Run)Dom Byte Live).
- intros p name xs Good Here s body ls rt r t Visit Live Enter Run Flow.
unfold prefix_callee in Good;repeat rewrite orb_true_iff in Good;destruct Good as[[Read|Write]|Make].
all:pose proof(YJ _ _(proj1 Map)_ _ Visit)as Code.
all:pose proof Enter as(vs&Operands&Lookup&Tick).
+rewrite Code in Lookup.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Same s t(@Yb2 F 10 name Read vs body ls rt Lookup(set_locals ls(dec_clock s))t r Code Run)Dom Byte Live).
+unfold mark_call in Write;apply bool_decide_spec in Write;subst name.
destruct(YcN s t(strlit "htab_set")xs body ls rt r Code(proj1(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret& ->).
pose proof(Yak s _ _ _ _ _ _ _ _ Code(proj1 clear_prefix_decls)Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in*.
assert(Entered:reached clear_storage en table_set z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
destruct(Same s z eq_refl eq_refl eq_refl Live)as(Tables&Indexes&Ordered&Links&Cells&Scratch&EarlyCells).
assert(Operand:Ya z(strlit "key")(YD bs)).
{ exact(YfsN en s p xs(YD bs)ls rt(proj1 Map)Key Fit Visit Here Enter). }
assert(Rows:forall hp row,Yj z tx 24=Word(Yq row) ->Ybj z hp row ->YaR z hp row).
{ intros hp row Slot ReadyRow.
destruct(Links storage_mark_row MemberMark)as(h&current&H&Current&L).
change(Yj z tx 24=Word(Yq current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Ya8 z h hp current row(proj1 L)ReadyRow(eq_sym Address))).
subst current;exact(conj ReadyRow(proj2 L)). }
assert(Supported:forall hp row key,Yn z hp ->Yj z tx 24=Word(Yq row) ->Ybj z hp row ->Ya z(strlit "key")key ->YaR z hp row/\ YK8(Yq row)(array_order(table_arrays_at row)) (Yc9(table_arrays_at row))key hp(Yav row)).
{ intros hp row key Heap Slot Row KeyRead;split;[exact(Rows hp row Slot Row)|].
assert(Eq:key=YD bs)by(unfold Ya in Operand,KeyRead;rewrite Operand in KeyRead;now injection KeyRead);subst key.
destruct(YzN z bs pl rows n bo arr tx log builder msg fence first storage_mark_row(Yq row)Tables MemberMark Slot)as(h&actual&Hp&_&Address&Binding&Actual&_).
unfold Yn in Heap,Hp;rewrite Heap in Hp;injection Hp as<-.
assert(SameRow:actual=row)by(exact(Ya8 z hp hp actual row Actual Row Address)).
subst actual;left;left.
apply(YdaH z bs tx storage_mark_row row Ordered MemberMark(proj2 Order)Slot).
rewrite(proj1(proj2 Binding));reflexivity. }
destruct(YfsE en z t bs pl rows n bo arr tx log builder msg fence first ret Map Tables Indexes Entered Supported Run)as(Next&ReadNext).
pose proof Tables as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&_&_&_&Ts&_).
destruct(Y2X en z tx(proj1 Map)Entered Ts)as(tab&key&_&Field&T&K&V).
destruct(YzN z bs pl rows n bo arr tx log builder msg fence first storage_mark_row tab Tables MemberMark Field)as(h&row&Hp&_&Address&_&ReadyRow&_).
unfold Yn in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-;subst tab.
destruct(Supported hp row key Ptr Field ReadyRow K)as(Selected&Query).
destruct(YfsQ z t bs pl rows n bo arr tx log builder msg fence first hp storage_mark_row row key(n2w 1)ret Tables MemberMark Field Selected Ptr Align Hi Query(path_mapped _ _ _ _ Map Entered)T K V Run)as(_&RecordCell&RowFrame).
split;[exact Next|split;[exact ReadNext|split]].
{ apply(Yh7 z t tx Ordered);intros spec MemberSpec.
exact(RecordCell(record_offset spec)(transaction_field_fits spec MemberSpec)). }
split.
*intros spec MemberSpec;exact(RowFrame spec MemberSpec(or_intror(Links spec MemberSpec))).
*split.
{ intros off FitOff;rewrite RecordCell by exact FitOff;exact(Cells off FitOff). }
split.
{ intros a High.
rewrite(Yfs6 en z t bs pl rows n bo arr tx log builder msg fence first ret a Map Tables Entered Run High).
exact(Scratch a High). }
intros a Cell.
rewrite(YgxD en z t bs pl rows n bo arr tx log builder msg fence first ret a Map Tables Entered Run Cell).
exact(EarlyCells a Cell).
+unfold key_call in Make;apply bool_decide_spec in Make;subst name.
destruct(YcN s t(strlit "sk_make")xs body ls rt r Code(proj2(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret& ->).
pose proof(Yak s _ _ _ _ _ _ _ _ Code(proj1(proj2 clear_prefix_decls))Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in*.
assert(Entered:reached clear_storage en Yu4 z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
destruct(Same s z eq_refl eq_refl eq_refl Live)as(Tables&Indexes&Ordered&Links&Cells&Scratch&EarlyCells).
assert(Installed:FLOOKUP(globals z)sk_key=Some(ValWord(YD bs))).
{ rewrite(Ynz en z clear_storage Yu4(or_intror(or_introl eq_refl))(proj1 Map)Entered).
- exact Key.
- cbn[sk_key transfer_table_bindings List.map List.In];tauto. }
destruct(YfsF z t bs pl rows n bo arr tx log builder msg fence first ret Code Installed Order Tables Indexes Run)as(Next&ReadNext).
destruct(YjL z t(YD bs)ret Code Installed Fit Run)as(Names&Words).
pose proof Tables as(hp&old&fresh&warm&Ptr&_&Hi&_&TxFence&Fence&Msg&First&_).
assert(Stop:Yn t hp)by(unfold Yn;now rewrite Names).
assert(Buffer:YS bs pl rows n bo arr tx log builder fence first(YD bs)64)by(left;apply active_key_region).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
assert(Writes:forall a,w2n a+8<=w2n hp -> (w2n a+8<=w2n(YD bs) \/w2n(YD bs)+64<=w2n a) ->memory t a=memory z a)by(intros a _ Bounds;apply Words;lia).
destruct(YVw z t bs pl rows n bo arr tx log builder msg fence first hp hp(YD bs)64 Tables Ptr Stop(N.le_refl _)Buffer(proj2 Order)Domain Byte Writes)as(Keep&RowFrame).
split;[exact Next|split;[exact ReadNext|split]].
{ apply(Yh7 z t tx Ordered);intros spec MemberSpec.
exact(Keep(record_offset spec)(transaction_field_fits spec MemberSpec)). }
split.
*intros spec MemberSpec;exact(RowFrame spec MemberSpec(Links spec MemberSpec)).
*split.
{ intros off FitOff;rewrite Keep by exact FitOff;exact(Cells off FitOff). }
split.
{ intros a High;rewrite Words;[exact(Scratch a High)|right].
change(w2n hp<=scratchStart)in Hi;pose proof(proj2 Order);lia. }
intros a Cell;rewrite Words;[exact(EarlyCells a Cell)|left].
pose proof(proj1 Order);lia.
Qed.
Local Abbreviation journal_del:=(Yh guestFn_jdel).
Theorem YgxG {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en ->Yb1 en bs tx ->Yb6 en tx -> (forall spec,List.In spec tx_rows ->Ygq en tx spec) ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->R t/\Yb1 t bs tx/\Yb6 t tx/\ (forall spec,List.In spec tx_rows ->Ygq t tx spec) /\ (forall a,scratchStart<=w2n a ->memory t a=memory en a) /\ (forall a,(88<=w2n a/\w2n a+8<=w2n bs) ->memory t a=memory en a).
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Run.
set(P:=fun st=>R st/\Yb1 st bs tx/\Yb6 st tx/\ (forall spec,List.In spec tx_rows ->Ygq st tx spec)).
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked);split.
- exact(Yzr u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YFt u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+split.
*apply(Yh7 u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
*intros spec Member;exact(YCm u v tx spec Data Dom Byte(Linked spec Member)). }
destruct(Yfsb en t ret(proj1 Map)Run)as[Early|(caller&z&last&value&At&Seen&Entry&Eval&Exit)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
destruct(Same en t Early Domain Byte(conj Ready(conj Reads(conj Floor Links))))as(Live&Indexes&Ordered&Linked).
exact(conj Live(conj Indexes(conj Ordered(conj Linked(conj(fun a _=>f_equal(fun d=>fst d a)Early)(fun a _=>f_equal(fun d=>fst d a)Early)))))).
- destruct(YgxF en caller(YJq)(strlit "jdel")Y8J bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At ltac:(split;reflexivity)ltac:(vm_compute;reflexivity))as(Tables&Indexes&Ordered&Linked&Whole&Scratch&EarlyCells).
destruct(Same caller z(f_equal(@Yx F)Entry)(f_equal(@memaddrs 64 F)Entry) (f_equal(@be 64 F)Entry)(conj Tables(conj Indexes(conj Ordered Linked))))as(TablesZ&IndexesZ&OrderedZ&LinkedZ).
assert(Outer:Yj z tx 32=Yj en tx 32).
{ change(Yj(Yl z)tx 32=Yj en tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)). }
pose proof Ready as(hp&old&fresh&warm&Ptr&Align&Hi&BsTx&TxFence&Fence&Msg&First&Bs&Ts&_).
pose proof(Ynz en z clear_storage journal_del(or_intror(or_introl eq_refl))(proj1 Map)Seen)as Binding.
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))by(rewrite Binding;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w YbN)))by(rewrite Binding;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
destruct(Same last t(f_equal(@Yx F)Exit)(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit) (YfsW en z last bs pl rows n bo arr tx log builder msg fence first value Map TablesZ IndexesZ OrderedZ LinkedZ Ts Outer Before After J C Seen Eval))as(Live&IndexesLast&OrderedLast&LinkedLast).
split;[exact Live|split;[exact IndexesLast|split;[exact OrderedLast|split;[exact LinkedLast|]]]].
split.
+intros a High;change(memory(Yl t)a=memory en a);rewrite Exit.
change(memory last a=memory en a).
rewrite(Yfs7 en z last bs pl rows n bo arr tx log builder msg fence first value a Map TablesZ Ts Outer Before After J C Seen Eval High).
change(memory(Yl z)a=memory en a);rewrite Entry;exact(Scratch a High).
+intros a Cell;change(memory(Yl t)a=memory en a);rewrite Exit.
change(memory last a=memory en a).
rewrite(YgxE en z last bs pl rows n bo arr tx log builder msg fence first value a Map TablesZ Ts Outer Before After J C Seen Eval Cell).
change(memory(Yl z)a=memory en a);rewrite Entry;exact(EarlyCells a Cell).
Qed.
End QbnH.
Module QbnI.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaC QZ QT QHZ QaE QQ QQJ Qac QbC QJ Qeq Qab QkQ Q1c QaL QUZ Qar QCj Qau QaT Qae Qa0.
Open Scope N_scope.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.
Theorem YgxH {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R s ->Yb1 s bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->reached commit en jset s ->evaluate(jset,s)=(Some(panSem.Return ret),t) ->forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a.
Proof.
intros R Map Tables Reads Before After Log Cap Visit Run.
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Limit&BsTx&TxFence&Fence&Msg&First&Block&Ts&_).
destruct(Yzb en s tx(proj1 Map)Visit Ts)as(tab&key&value&_&Field&T&K&V).
destruct(YEt jset s s t hp log tab key value ret(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K V(reached_root _ _)Run)as(z&last&rv&stop&count&At&Eval&End&_&Tab&Key&Value&Align&Span&_&Names&Domain&Byte&Write).
assert(Stop:Yn z stop)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Layout:R z/\Yb1 z bs tx).
{ apply(YfsS s z bs pl rows n bo arr tx log builder msg fence first hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:YS bs pl rows n bo arr tx log builder fence first log YP).
{ left;left;unfold Ybz;right;right;right;left;right;split;reflexivity. }
destruct(YVw s z bs pl rows n bo arr tx log builder msg fence first hp stop log YP Tables Ptr Stop(proj1 Span)Own After Domain Byte(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells&RowFrame).
assert(Slot:Yj z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).
destruct(YzN z bs pl rows n bo arr tx log builder msg fence first account_row tab(proj1 Layout)Member Slot)as(h&row&Hp&Hi&Address&RowBinding&Ready&Apart).
unfold Yn in Stop,Hp;rewrite Stop in Hp;injection Hp as<-;subst tab.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
intros a Low High.
assert(E:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;split;reflexivity).
change(memory(Yl t)a=memory s a);rewrite End;change(memory last a=memory s a).
transitivity(memory z a).
- apply(YIa z last stop row key value rv a Ready Stop Hi MapZ Tab Key Value Eval).
exists(n2w 88),(w2n bs+80-88).
refine(conj _(conj _(conj _(conj(proj1(YfH _ row)Apart(n2w 88) (w2n bs+80-88)E)_))));unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
- apply Write;[left;lia|lia].
Qed.
End QbnI.
Module Q1d.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbf QbZL QgW QbfH QZL Qb3 QbnH QbnI QFw QZ QT QHn QbLc QbMQ QD4 QU QaE QQ Qa9 Qac QE4 QJ Qeq Qab Qaj QeP QbMW QaL QN8 QN Qau Qay Qbx QaT Qae QdS QkR Qa0 QEJ Ql9 Qbkv.
Open Scope N_scope.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:FLOOKUP Yi(strlit "jset")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\ FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi arithmetic_reader.
Theorem YgxI {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret ca:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en ->Yb1 en bs tx ->Yb6 en tx -> (forall spec,List.In spec tx_rows ->Ygq en tx spec) ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->Ya en(strlit "addr")ca ->(YoB tx ca \/Yh9 en bs tx msg fence first ca) ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->R t/\Yb1 t bs tx/\Yb6 t tx/\ (forall spec,List.In spec tx_rows ->Ygq t tx spec) /\ Ycc en t bs tx msg fence first/\ (forall a,scratchStart<=w2n a ->memory t a=memory en a) /\ (forall a,(88<=w2n a/\w2n a+8<=w2n bs) ->memory t a=memory en a).
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Addr CK Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st/\Yb1 st bs tx/\Yb6 st tx/\ (forall spec,List.In spec tx_rows ->Ygq st tx spec) /\ Ycc en st bs tx msg fence first/\ (forall a,scratchStart<=w2n a ->memory st a=memory en a) /\ (forall a,(88<=w2n a/\w2n a+8<=w2n bs) ->memory st a=memory en a)).
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked&Pass&Scratch&Message);split.
- exact(Yzr u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YFt u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+split.
*apply(Yh7 u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
*split.
{ intros spec Member;exact(YCm u v tx spec Data Dom Byte(Linked spec Member)). }
split.
{ intros X H;exact(proj1(proj2(Yuh u v bs tx msg fence first Data Dom Byte)X(Pass X H))). }
split.
{ intros a High;rewrite(f_equal fst Data:memory v=memory u);exact(Scratch a High). }
intros a Cell;rewrite(f_equal fst Data:memory v=memory u);exact(Message a Cell). }
assert(Writers:Yx5 commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same(Yl u)u eq_refl eq_refl eq_refl Inv)as(Tables&Indexes&Ordered&Linked&Pass&Scratch&Message).
pose proof(Ynz en u commit body(or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbN)))by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
assert(Step:R v/\Yb1 v bs tx/\Yb6 v tx/\ (forall spec,List.In spec tx_rows ->Ygq v tx spec) /\ Ycc u v bs tx msg fence first).
{ destruct CK as[Bounds|CK].
- assert(Supported:(forall before z hp row key,reached commit en jset before ->Ya before(strlit "key")key ->reached jset before(Yh guestFn_htab_set)z ->Yn z hp ->Yj z tx 16=Word(Yq row) ->Ybj z hp row ->Ya z(strlit "key")key ->Yav row=20 ->w2n tx+72<=w2n(Yq row) ->YOB z hp row key)).
{ intros from z hp row k At ArgKey _ _ _ _ _ Width Lower.
pose proof(Yyw en from ca(proj1 Map)Addr At)as Exact.
change(FLOOKUP(locals from)(strlit "key")=Some(ValWord ca))in Exact.
assert(Eq:k=ca)by(unfold Ya in ArgKey;rewrite Exact in ArgKey;now injection ArgKey).
subst k;left;rewrite Width.
destruct Bounds as[Low|High].
- left;left;lia.
- right;exact High. }
destruct(YfsT en u v bs pl rows n bo arr tx log builder msg fence first value Map Tables Indexes Ordered Linked Before After J C Visit(fun z hp row key=>Supported u z hp row key Visit)Eval)as(New&Ix&Ord&Lk&_).
refine(conj New(conj Ix(conj Ord(conj Lk _)))).
intros X H;exact(proj1(YgSH en u v bs pl rows n bo arr tx log builder msg fence first value Map Tables Indexes Ordered Linked Before After J C Visit(fun z hp row key=>Supported u z hp row key Visit)Eval X H)).
- destruct(YgsK en u v bs pl rows n bo arr tx log builder msg fence first value ca Map Tables Indexes Ordered Linked Before After J C Visit Addr(YoM en u _ _ _ _ _ _ Pass CK)Eval)as(New&Ix&Ord&Lk&Rs&_).
exact(conj New(conj Ix(conj Ord(conj Lk Rs)))). }
destruct Step as(New&NewIndexes&NewOrder&NewLinks&Own).
pose proof(YgxH en u v bs pl rows n bo arr tx log builder msg fence first value Map Tables Indexes Before After J C Visit Eval)as Early.
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split.
{ intros X H;exact(Own X(Pass X H)). }
split.
{ intros a High.
rewrite(Yfq7 en u v bs pl rows n bo arr tx log builder msg fence first value a Map Tables Before After J C Visit Eval High);exact(Scratch a High). }
intros a Cell;rewrite(Early a(proj1 Cell)(proj2 Cell));exact(Message a Cell).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YD bs)))by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(YgxG u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)as(New&NewIndexes&NewOrder&NewLinks&Keep&KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split.
{ intros X H;exact(proj1(proj2(YgSL u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)X(Pass X H))). }
split.
{ intros a High;rewrite Keep by exact High;exact(Scratch a High). }
intros a Cell;rewrite(KeepMessage a Cell);exact(Message a Cell). }
exact(Y18 en t ret P Code Same Writers Run(conj Ready(conj Reads(conj Floor(conj Links(conj(fun _ H=>H)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))))))).
Qed.
Theorem YgxJ {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret ca:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en ->Yb1 en bs tx ->Yb6 en tx -> (forall spec,List.In spec tx_rows ->Ygq en tx spec) ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->Ya en(strlit "addr")ca ->(YoB tx ca \/Yci en bs tx msg fence first ca) ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->R t/\Yb1 t bs tx/\Yb6 t tx/\ (forall spec,List.In spec tx_rows ->Ygq t tx spec) /\ Ycc en t bs tx msg fence first/\ (forall a,scratchStart<=w2n a ->memory t a=memory en a) /\ (forall a,(88<=w2n a/\w2n a+8<=w2n bs) ->memory t a=memory en a).
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Addr CK Run.
refine(YgxI en t bs pl rows n bo arr tx log builder msg fence first ret ca Map Ready Reads Floor Links Order Key Before After Log Cap Addr _ Run).
destruct CK as[K|(Al&_&O)];[now left|right;exact(conj Al O)].
Qed.
End Q1d.
Module QbnJ.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QgW QUl Qbfi Qbfj QE2 Qb3 QbmU Qbn8 QT QD4 QU QcK QvH Qan Qah Qvg Qni QaE QQ QbO Qa9 QfH QbMi Qac Qai QdH Qaf QJ Qb0 QY QN Qar Qdm QG Qay Qbx Qbs Qak QbMY Q2A.
Open Scope N_scope.
Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).
Local Example get_declaration:FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\YeV get=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Theorem YgxK ws sys input ctxt initial k en fin value lower bs pl rows n bo arr tx log builder msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in let R:=fun s=>Ybw s bs pl rows n bo arr tx log builder msg fence first in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys move en ->88<=w2n ws ->w2n ws+40<=w2n bs ->Ya5 start ws ->R en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->w2n YG<=w2n bs ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient -> (YcL bs sender \/Yci en bs tx msg fence first sender) -> (YcL bs recipient \/Yci en bs tx msg fence first recipient) ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)) -> (forall z t v key,reached move en(Yh guestFn_modify_state_commit)z ->R z ->Ya z(strlit "addr")key -> (YoB tx key \/Yci z bs tx msg fence first key) ->evaluate(Yh guestFn_modify_state_commit,z)=(Some(panSem.Return v),t) ->Yr1 z t ws bs) ->R fin/\Ycc en fin bs tx msg fence first/\Yr1 en fin ws bs.
Proof.
intros D start R main Sys Path Floor End Work Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Commit.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Root.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>R x/\Ycc en x bs tx msg fence first/\Yr1 en x ws bs).
assert(Range:forall addr,YcL bs addr ->YoB tx addr).
{ pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&Al&Max&BsTx&_).
intros addr[Older|Upper];[left;lia|right;exact Upper]. }
apply(YftP en fin P value M(conj Live(conj(fun _ V=>V)(fun _ _ _=>eq_refl))));[| | | | |exact Whole].
- intros x y Same Domain Byte(Tables&Own&Word);split.
+exact(Yeg x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+split;[intros X V;exact(proj1(YgPE x y bs tx msg fence first Same Domain Byte X(Own X V)))|].
intros a L U;rewrite(f_equal fst Same:memory y=memory x);exact(Word a L U).
- intros x((Tables&_) &_);destruct Tables as(hp&old&fresh&warm&Ptr&Al&Max&_);exists hp;auto.
- intros x y hp top Mx My((Tables&Idx&Fields&Links) &Own&Word)Frame Upper _ _;split.
+exact(Ysn x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Fields Links Frame).
+split;[intros X V;exact(proj1(Yxq x y bs tx msg fence first hp top Frame X(Own X V)))|].
intros a L U;destruct Tables as(h&_&_&_&Ptr&_&_&BT&TF&FM&Top&Limit&_).
pose proof(Yde x hp h(table_heap_before _ _ _ _ Frame)Ptr)as Eq;subst h.
rewrite(table_older_words _ _ _ _ Frame a);[exact(Word a L U)|lia].
- intros site args Here x body ls rt r y At(Tables&Own&Word)Enter Run Flow.
pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(YcN x y get args body ls rt r C(proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs&_&Lookup&_);pose proof(Yak x _ _ _ _ _ _ _ _ C(proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in*.
pose proof(YbI _ _ _ _ _ _ _ _ _ At Here Enter)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Root Seen)as Visit.
pose proof(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ Seen Whole Run))as Time.
pose proof(Yeg x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tz.
assert(Oz:Ycc en z bs tx msg fence first).
{ intros X V;exact(Ya3 x z _ _ _ _ _ eq_refl X(Own X V)). }
assert(Case:exists key,Ya z(strlit "addr")key/\ (YcL bs key \/Yci z bs tx msg fence first key)).
{ destruct(YPS en z sender recipient(proj1 M)Seen Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(Ycf en z _ _ _ _ _ _ Oz K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(Ycf en z _ _ _ _ _ _ Oz K)]. }
destruct Case as(key&Addr&Safe).
assert(Out:R y/\Ycc z y bs tx msg fence first/\ forall a,YA msg 176 a ->memory y a=memory z a).
{ destruct Safe as[K|K].
- exact(YXe input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v D Visit Releases Saved Tz Addr K Sponge Run Time).
- exact(Y0W input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v D Visit Releases Saved Tz Addr K Sponge Run Time). }
destruct Out as(New&Keep&Words).
split;[exact New|split;[exact(Yfa en z y _ _ _ _ _ Oz Keep)|]].
pose proof(Ygwz input ctxt initial k lower sys z y bs pl rows n bo arr tx log builder msg fence first ws key v D Map Sys(reached_trans _ _ _ _ _ _ Path Seen)Releases Saved(proj1 Tz)(proj1(proj2 Tz))Floor End Work Safe Addr Run Time)as Band.
intros a L U;exact(eq_trans(Band a L U)(Word a L U)).
- intros u last rv Seen(Ready&Own&Word)Run.
assert(Lift:forall key,YcL bs key \/Yci en bs tx msg fence first key ->YoB tx key \/Yci u bs tx msg fence first key).
{ intros key[K|K];[left;exact(Range key K)|right;exact(Ycf en u _ _ _ _ _ _ Own K)]. }
destruct(Yggh en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready Sender Recipient(Lift _ SenderRange) (Lift _ RecipientRange)Order Buffer Before After Log Cap Seen Run)as(New&Keep&Upper&Words).
split;[exact New|split;[exact(Yfa en u last _ _ _ _ _ Own Keep)|]].
intros a L U;refine(eq_trans _(Word a L U)).
destruct(QbMY.YL7 en u sender recipient(proj1 M)Sender Recipient Seen)as[From|To].
+exact(Commit u last rv sender Seen Ready From(Lift _ SenderRange)Run a L U).
+exact(Commit u last rv recipient Seen Ready To(Lift _ RecipientRange)Run a L U).
Qed.
End QbnJ.
Module QbnK.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QgW Qb3 QbmU Q1d QbnJ QT QU Qan Qah Qni QaE QQ Qa9 Qac Qai QJ Qb0 QY Qdm QG Qay Qbx QEJ.
Open Scope N_scope.
Local Abbreviation move:= (Yh guestFn_move_ether).
Import Parameters.
Theorem YgxL ws sys input ctxt initial k en fin value lower bs pl rows n bo arr tx log builder msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in let R:=fun s=>Ybw s bs pl rows n bo arr tx log builder msg fence first in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys move en ->88<=w2n ws ->w2n ws+40<=w2n bs ->Ya5 start ws ->R en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->w2n YG<=w2n bs ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient -> (YcL bs sender \/Yci en bs tx msg fence first sender) -> (YcL bs recipient \/Yci en bs tx msg fence first recipient) ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->R fin/\Ycc en fin bs tx msg fence first/\Yr1 en fin ws bs.
Proof.
intros D start R main Sys Path Floor End Work Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap.
refine(YgxK ws sys input ctxt initial k en fin value lower bs pl rows n bo arr tx log builder msg fence first sender recipient D Sys Path Floor End Work Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap _).
intros z t v key Entered(Layout&Indexes&Ord&Links)Addr Kind Run.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Root.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
pose proof(Ynz en z move(Yh guestFn_modify_state_commit) (or_intror(or_intror eq_refl))(proj1 M)Entered)as Bind.
assert(B:FLOOKUP(globals z)sk_key=Some(ValWord(YD bs)))by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w YbN)))by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
destruct(YgxJ z t bs pl rows n bo arr tx log builder msg fence first v key(path_mapped _ _ _ _ M Entered)Layout Indexes Ord Links Order B Before After J C Addr Kind Run)as(_&_&_&_&_&_&Early).
intros a L U;apply Early;lia.
Qed.
End QbnK.
Module QbnL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QCN QdE QgW QKx Qb3 QbmU QbnK QFw Qgf QeB QZ QT Qag Qaw QcK Qao Qbj QaV QaG Qah Qa8 Qni QaE Qxn Qce Qbg QaU QQ QbO Qa9 Qac Qai Qbn Qdh QdH QdD Qzj Qaf Qaq QsM QJ Qb0 QY QN Qdm QG Qay Qbx.
Open Scope N_scope.
Local Abbreviation move:= (Yh guestFn_move_ether).
Import Parameters.
Local Opaque evaluate Yi guestAst.
Import extra.
  Theorem transfer_switch_band ws sys input ctxt s0 k lower en r fin ev msg bs pl rows n bo arr tx log builder anchor fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys prologue en ->88<=w2n ws ->w2n ws+40<=w2n bs ->Ya5 start ws ->evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->YE en ev ->YH ev ->Yj en ev 112=panSem.Word msg ->Ybw en bs pl rows n bo arr tx log builder anchor fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Yj en msg 16=panSem.Word sender ->Yj en msg 32=panSem.Word recipient -> (YcL bs sender \/Yci en bs tx anchor fence first sender) -> (YcL bs recipient \/Yci en bs tx anchor fence first recipient) ->forall site s args body ls rt,reached prologue en site s ->YN site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yah outcome ->Yr1 en t ws bs.
Proof.
intros D start U P Sys ProSite Low Top Work Whole Cut Ev Fr Msg Live Journal From To SR RR.
pose proof(reached_trans _ _ _ _ _ _ Sys ProSite)as Pro.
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
destruct(YGr input ctxt s0 k st D Init)as(buf&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(Yz5 start st M(Yab _ _ _ D)Init)as(buf' &log' &stop& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YD block))by(apply YlJ;lia).
assert(Order:Yal block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YD block)))by(rewrite(proj2(Yaj _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yaj _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)))by(rewrite(proj2(Yaj _ _ CK _ _ _ _ C CapStable Path));exact Cap).
intros site s args body ls rt Visit Here Enter outcome t Run Flow.
pose proof(path_mapped _ _ _ _ M Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(ProofBatch0090.QKx.loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(Y33 en s site args body ls rt ev msg sender recipient Me Visit Here Ev(Ycm en ev 112 Me Fr ltac:(lia)eq_refl)Msg Ds From Dr To Enter)as(-> &Same&Sender&Recipient).
destruct(YcN s t(strlit "move_ether")args move ls rt outcome(proj1 Ms)ltac:(vm_compute;reflexivity)Enter Run Flow)as[v ->].
set(m:=set_locals ls(dec_clock s))in*.
pose proof(YbI _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(reached_trans _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs s=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(Yeg en m block pl rows n bo arr tx j builder anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit)Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
assert(Time:lower<=clock t)by exact(N.le_trans _ _ _ Cut(Ya7 _ _ _ _ _ _ _ _ Move Whole Run)).
pose proof(Yuh en m block tx anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit))as Pre.
assert(Preserve:Ycc en m block tx anchor fence first)by(intros X V;exact(proj1(proj2 Pre X V))).
assert(Lift:forall key,YcL block key \/Yci en block tx anchor fence first key ->YcL block key \/Yci m block tx anchor fence first key).
{ intros key[K|K];[now left|right;exact(Ycf en m _ _ _ _ _ _ Preserve K)]. }
destruct(YgxL ws sys input ctxt s0 k m t v lower block pl rows n bo arr tx j builder anchor fence first sender recipient D Sys(reached_trans _ _ _ _ _ _ ProSite Move)Low Top Work Initial U P Run Time Sponge Sender Recipient(Lift _ SR) (Lift _ RR)Order ltac:(rewrite G;exact Buf)Before BeforeTx ltac:(rewrite G;exact Log)ltac:(rewrite G;exact Cap0))as(_&_&Band).
intros a L U0;rewrite(Band a L U0);exact(f_equal(fun mem=>mem a)(f_equal fst Same)).
Qed.
End QbnL.
Module QbnM.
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
Import QDI QA3 QMx QFp QGQ Qb3 QbmU QbnL Qat QZ QT Qao QaG Qah QaU QQ Qac Qai QdD Qaq QJ Qb0 Qab Qaj Qps QY QN Qdm QG Qld.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybw x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YnX pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yyf pre bs pl rows n bo arr tx log builder msg fence first).
Lemma YgxM ws sys input ctxt s0 k lower(en entry p:S)child cm:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ybm en ->88<=w2n ws ->w2n ws+40<=w2n bs ->Ya5 start ws ->Yx en=Yx pre ->memaddrs entry=memaddrs pre ->be entry=be pre ->reached Ybm en(Yh guestFn_frame_start)entry -> (forall key,List.In key Yy1 ->FLOOKUP(globals entry)key=FLOOKUP(globals en)key) -> (forall a,w2n a<scratchStart ->memory entry a=memory en a) ->transfer_arguments en entry cm ->YZ4 pre en bs tx msg fence first ->Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->YE entry child ->YH child ->Yj entry child 112=panSem.Word cm ->reached(Yh guestFn_frame_start)entry prologue p ->Yl p=Yl entry ->lower<=clock(snd(evaluate(prologue,p))) ->forall site s args body ls rt,reached prologue p site s ->YN site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yah outcome ->Yr1 p t ws bs.
Proof.
intros D start U P Sys Main Floor Top Work Data Dom Byte At Keys Low Args Rows T J Ev Fr Ptr Pro E Time.
pose proof(reached_trans _ _ _ _ _ _ Sys Main)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(Ygi4 pre en entry cm _ _ _ _ _ _ _ _ _ _ _ _(path_mapped _ _ _ _ M Root)Data Dom Byte At Keys Low Args Rows T J)as(H&Te&Je&sender&recipient&From&To&A&C).
pose proof(YQB pre bs pl rows n bo arr tx log builder msg fence first entry p E(conj Te H))as Seed.
destruct Seed as(Tp&R&K&Links).
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At Pro))as Visit.
destruct(evaluate(prologue,p))as[r last]eqn:Whole;cbn[snd]in Time.
intros site s args body ls rt Reach Here Enter outcome t Run Good.
assert(Cells:forall q i,Yj p q i=Yj entry q i)by(intros;unfold Yj;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
exact(transfer_switch_band ws sys input ctxt s0 k lower p r last child cm bs pl rows n bo arr tx log builder msg fence first sender recipient D U P Sys(reached_trans _ _ _ _ _ _ Main(reached_trans _ _ _ _ _ _ At Pro))Floor Top Work Whole Time ltac:(unfold YE;rewrite G;exact Ev)Fr(eq_trans(Cells _ _)Ptr)Tp ltac:(rewrite G;exact Je) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgU entry p _ _ _ _ _ sender(Ya3 entry p _ _ _ _ _ E)A) (YgU entry p _ _ _ _ _ recipient(Ya3 entry p _ _ _ _ _ E)C)site s args body ls rt Reach Here Enter outcome t Run Good).
Qed.
End Prologue.
End QbnM.
Module QbnN.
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
Import QaC QcC Qbl2 QFh Qat QvH QaE Qm4 QlE Qey Qog Qbi QN Qar Qae Qad Qbkl.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import ListNotations.
Lemma YgxN {F}(origin x z:state 64 F)hp stop bs pl rows n bo arr tx log buf address msg fence first lo kb:let builder:=BuilderKeyBuffer buf in Yn x hp ->Yn z stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->memaddrs z=memaddrs x ->be z=be x -> (forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ws";strlit "bs";strlit "ts"] ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (forall ws item,Yaz origin ws item ->Yaz x ws item ->forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a) ->Yn4 origin x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yn4 origin z bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros builder P T Al Span D B0 Keys Before After Keep Old ws item items Placed Gap Seed Prefix.
destruct(Old ws item items Placed Gap Seed Prefix)as(Rows&Cache).
pose proof(Keep ws item(proj1 Prefix)(proj1 Cache))as Mem.
destruct(Ylq origin ws bs item(proj1 Prefix)Placed)as(Wlo&Floor).
pose proof Cache as(_&_&_&p&old&fresh&warm&Lay&_).
pose proof(Yde x hp p P(proj1 Lay))as E;subst p.
pose proof Lay as(_&_&_&BT&TF&FM&Top&FH&_).
assert(Bs:FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals x)(strlit "bs"))by(apply Keys;cbn;tauto).
assert(Ts:FLOOKUP(globals z)(strlit "ts")=FLOOKUP(globals x)(strlit "ts"))by(apply Keys;cbn;tauto).
split.
2:{ pose proof Cache as((h&H&_&_&Base&Ready) &Clear&Buf&_).
pose proof(Yde x hp h P H)as E;subst h.
split.
+exists stop;refine(conj T(conj Al(conj(proj2 Span)(conj Base _)))).
refine(YiR x z hp stop ws item Ready(proj1 Span) (Keys(strlit "ws")ltac:(cbn;tauto))D B0 _).
intros b len a R C.
destruct(YlB x hp ws item Base Ready b len R)as(_&_&End).
unfold YA in C.
apply Mem;[|lia].
destruct R as[(-> &_)|Seg];[lia|].
destruct Ready as(_&_&_&Fit&Re).
pose proof(YtS x hp item Re b len Seg);lia.
+refine(conj Clear(conj Buf _)).
destruct Cache as(_&_&_&q&o&f&w&L&Sep).
pose proof(Yde x hp q P(proj1 L))as E;subst q.
exists stop,o,f,w;split;[|exact Sep].
refine(YrP x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop o f w L T Al Span Bs Ts D B0 _).
intros a A;apply Mem;[pose proof(YJf x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A);lia|exact(YtT x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A)].
}
- pose proof Rows as(prior& (rn&_&_&_&_&_&_&Ext&_) &_).
refine(YgsY x z bs pl rows n bo arr tx first log _ address builder msg fence first lo hp old fresh warm items Rows Lay After D B0 _ Bs Ts _(ex_intro _ stop(conj T(conj Al Span)))).
+intros k I;apply Keys;cbn in I|-*;tauto.
+pose proof(proj1(Ext hp old fresh warm Lay))as Gr.
intros a[[B|[Tx|[M|(r&b&len&I&Seg&Cell)]]]|J];apply Mem;try solve[unfold YA in*;lia].
all:destruct(proj1(proj1 Gr r I))as(Base&Width&Wide&Rep);destruct(YcF x hp _ _ _ _ Rep Base Wide b len Seg)as(Lb&_&End);assert(Early:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;split;reflexivity);pose proof(proj2(proj1 Gr r I)_ _ _ _ Early Seg)as Away;unfold YA in Cell;unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away;lia.
Qed.
End QbnN.
Module QxH.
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
Import QDI QbWi QT Qag QQ QJ QN Qdm Qac Qat Qbes Qao Qab QG QaG QFp QbXE QbXG Qjd Qbs Qaa QbnN Qbkl QR6 Qm4 QaE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(origin:S)(buf address:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybw x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YnX pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yyf pre bs pl rows n bo arr tx log builder msg fence first).
Import ListNotations.
Local Abbreviation Step:=(fun x:S=>Yn4 origin x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Definition Yro:=[journal_key;strlit "journal";strlit "journal_cap";strlit "ws";strlit "bs";strlit "ts"].
Example storage_global_check:forallb(fun k=>forallb(Qag.entry_ok k YeXJ)(functions guestAst) &&keeps_key k YeXJ(Yh guestFn_emit_transfer_log) &&keeps_key k YeXJ(Yh guestFn_run_precompile))Yro=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YgxO input ctxt s0 k(x y:S)child floor rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)x ->YH child ->YE x child ->scratchStart<=w2n floor ->Yhu x child floor ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ready x ->Step x ->evaluate(Yh guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->Step y.
Proof.
intros D start M Reach Fr Ev Lo Fresh Before After Init Old Run.
pose proof(proj1(proj1 Init))as(hp&old&fresh&warm&Ptr&Al&Lim&_).
pose proof(path_mapped _ _ _ _ M Reach)as Mx.
destruct(YgMP x y _ hp rv(or_introl eq_refl)Mx Ptr Al Lim Run)as(top&Stop&Align&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YgxN origin x y hp top bs pl rows n bo arr tx log buf address msg fence first lo kb Ptr Stop Align Span Dom Byte _ Before After _ Old).
- intros key I0.
pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check.
apply andb_true_iff in Check as[Pair _];apply andb_true_iff in Pair as[C B].
exact(Yap _ _ C(Yh guestFn_emit_transfer_log,x)(proj1 Mx)B _ _ Run).
- intros ws item _ _ a _ Low.
refine(Y06 input ctxt s0 k x y child hp rv a D M Reach Fr Ev Ptr Lim Low _ Run).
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
End QxH.
Module QHo.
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
Import Qbdn QbdZ QMx Q4j QMf Qbg6 QdU Qbdm QbdV Qbdk QZ QT Qa2 QbZ Qjd Qcq Qc1 Qaa QbL Qao Qjt Qbj QbR QaG QaP QuB QQ QbF Qjq QgE Qx2 QpT Qac Qh3 QJ Qab Qaj Qps Qjm Qk6 QN Qa3 Qxp Qld Qae Qbs Qas Qbg8 QxH Qag.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YgxP(s t:S) (rec:word 64):Prop:=exists entry final child cr msg out,reached Ybm s(Yh guestFn_frame_start)entry/\ evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\ Yx t=Yx final/\ YE entry child/\FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) /\ YH child/\scratchStart<=w2n cr/\w2n cr+104<=w2n child/\ w2n child+280<=w2n msg/\w2n msg+176<=w2n rec/\ Yj entry child 112=panSem.Word msg/\Yzn entry child cr msg/\ transfer_arguments s entry msg/\ (forall key,List.In key Yy1 ->FLOOKUP(globals entry)key=FLOOKUP(globals s)key) /\ (forall a,w2n a<scratchStart ->memory entry a=memory s a) /\ (forall key,List.In key Yro ->FLOOKUP(globals entry)key=FLOOKUP(globals s)key).
Theorem YgxQ(s t:S)ev rec tail root stack:YaI s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->mapped s ->Y7 s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Ypu s ev rec ->YgbW false s t ev rec ->YA8 s ->YgxP s t rec.
Proof.
intros Chain Nest Ms Ga Fr0 Gap0((Ev&Old&Emp0&_) &_)Between(site&last&msg&fp' &sp' &R&Launch&Cm&Valid&S0&Fp' &Low&High&SpRec&G&Addr&Stor&Outer&Up&Older&Qt&Args&Zero&Mark&Keys&Len)Rows.
destruct Ga as(hp&fp&sp& (Hp&Fp&Sp) &Order).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in S0;injection S0 as<-.
destruct(Ygc6 Ybm s site last msg _(proj1 Ms)Cm R Launch)as(en&opened&frame&ready&endcall&rv&LocalOpen&M&K&Data&Open&After&AF&Scalars&Resumed&Last&Slots).
pose proof(path_mapped _ _ _ _ Ms R)as Msite.
assert(Gen:globals en=globals s|+ (strlit "scratch_ptr",ValWord msg))by(rewrite<-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:YaH en hp fp msg)by(unfold YaH;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:YbA hp fp msg).
{ destruct Order as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 msg=true)by(apply YKR;rewrite(proj2 Ms)in Valid;exact Valid).
unfold YbA;repeat split;assumption||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
pose proof Order as(_&Limit&Floor&_).
pose proof P as(_&Fe&Se).
pose proof(path_mapped _ _ _ _ Ms LocalOpen)as Me.
pose proof(YHr en opened ev msg fp msg _ frame Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybs en msg 120)Open)as CodeRoom.
assert(Em:empty_word en)by(unfold empty_word;rewrite Gen;destruct Emp0 as(w&W);exists w;rewrite FLOOKUP_UPDATE;exact W).
assert(Prev:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gen,FLOOKUP_UPDATE;exact Old).
assert(Cont:Yq0 en)by(exists rec;exact Prev).
assert(Before:w2n msg<=w2n ev)by lia.
destruct(Y7x en opened ev fp msg frame(proj1 Me)Ee Fe Se Floor Low Before Fr0 Open)as(child& -> &Fr&End&_).
pose proof(YI _ _ _ _ Open Me)as Mo.
pose proof(YHW en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YVx en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybs en msg 120)CodeRoom Open Post)as(cc&cr& [= <-] &Act&Cur&Bottom&Gap&_&_).
assert(Mr:mapped ready)by(change(mapped(Yl ready));rewrite AF;exact Mo).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Room2:w2n cr+104<dimword 64)by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
destruct(Ygc7 Ybm s ready endcall cr rv After Mr CurR Scalars Resumed)as(entry&final&out&LocalStart&Men&Ge&Saved&OffArg&Sz&Marks&Keep&Body&Fin).
assert(Gentry:globals entry=globals opened)by(rewrite Ge;exact(f_equal globals AF)).
destruct(Y5h en opened ev rec(n2w 1)msg _(proj1 Me)Ee Prev K M Open)as(c&r& [= <-] &_&Cr& (Parent&OldRec&Tag&_)).
rewrite Cur in Cr;injection Cr as<-.
destruct(YVa en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybs en msg 120)CodeRoom(Ybs en msg 40)(Ybs en msg 48)Open)as(ch&Preserve& [= <-] &_&Cut&Msg&_).
destruct(YWT en opened ev(n2w 1)msg hp fp msg _ Me Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ee Cont K M Open)as(Ho&Heap&_).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[exact(f_equal(fun m=>m a)(f_equal memory AF:memory ready=memory opened))|].
intros(off&Off& ->);rewrite Yo in A by lia;lia. }
assert(HighCell:forall a,w2n msg<=w2n a ->memory entry a=memory site a).
{ intros a A;rewrite(Above a ltac:(lia)),(Preserve Em a A),(f_equal fst Data:memory en=memory site);reflexivity. }
assert(Fields:forall i,i<176 ->Yj entry msg i=Yj site msg i).
{ intros i I;apply HighCell;rewrite Yo by lia;lia. }
assert(Final:Yx t=Yx final).
{ transitivity(Yx last);[exact(f_equal(@Yx _)Outer)|rewrite Last;exact Fin]. }
assert(Ev':YE entry child)by(unfold YE;rewrite Gentry;exact Act).
assert(Cur':FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Gentry;exact Cur).
assert(Ptr:Yj entry child 112=panSem.Word msg).
{ unfold Yj;rewrite Above;[exact Msg|rewrite Yo by lia;lia]. }
assert(OlderEntry:forall a,w2n a<scratchStart ->memory entry a=memory s a).
{ intros a H;rewrite(Keep a),(f_equal memory AF:memory ready=memory opened),(Heap a H),(f_equal fst Data:memory en=memory site);[exact(Older a H)|].
intros(i&I& ->);rewrite Yo in H by lia;lia. }
pose proof(Ygc8 en opened entry s msg(proj1 Me)Gen Gentry _ Open)as Registered.
assert(Q:Yzn entry child cr msg).
{
- split.
+apply NNPP;intro Miss.
refine(Yghq s entry site msg hp _ _(fun i I=>Fields i ltac:(lia))Args Miss Rows).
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
rewrite Gentry,(YbP _ _(YbL _ 10)_ Check en opened _(proj1 Me)Open),Gen,FLOOKUP_UPDATE;reflexivity.
+split.
2:{ destruct(YfR5 en opened ev(n2w 1)msg fp msg(ValWord child)Me Ee Cont K M Fe Se ltac:(destruct Ord as(_&_&O3&_);exact O3)Low ltac:(destruct Ord as(_&_&_&_&O5&_);exact O5)Open)as(c3&r3&R3&_&Cur3&_&_&Fo).
injection R3 as<-;rewrite Cur in Cur3;injection Cur3 as<-.
apply(Yuq opened entry child _ Fr Fo);intros cell Later;apply Above.
rewrite Yo in Later by lia;lia. }
destruct(YbV4 en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybs en msg 120)CodeRoom Open)as(ch&cr0&base& [= <-] &_&C0& (fp0&sp0&F0&S0&Ord0&Limit0) &_).
rewrite Cur in C0;injection C0 as<-.
rewrite Gentry;exists fp0,sp0;auto. }
exists entry,final,child,cr,msg,out.
refine(conj LocalStart(conj Body(conj Final(conj Ev'(conj Cur'(conj Fr(conj Bottom(conj Gap(conj Cut _))))))))).
split;[lia|];split;[exact Ptr|];split;[exact Q|];split.
- intros a b A B;rewrite !Fields by lia;exact(Args a b A B).
- refine(conj Registered(conj OlderEntry _)).
intros key I0.
assert(Check:forallb(fun k=>forallb(Qag.entry_ok k Yd1c)(functions guestAst) &&Qag.keeps_key k Yd1c(Yh guestFn_frame_open))Yro=true)by(vm_compute;reflexivity).
pose proof(proj1(forallb_forall _ _)Check key I0)as Pass;apply andb_true_iff in Pass as[Cl B].
rewrite Gentry,(Yap _ _ Cl(Yh guestFn_frame_open,en) (proj1 Me)B _ _ Open).
cbn[snd];rewrite Gen,FLOOKUP_UPDATE.
destruct I0 as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];reflexivity.
Qed.
Lemma YgxR(pre en mid:S)ev rec tail root stack:mapped en ->Y7 en ->Yx en=Yx pre ->YH ev ->w2n rec+104<=w2n ev ->YaB pre ev rec ->YaI pre ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Ypu pre ev rec ->YA8 en ->evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->YgxP en mid rec.
Proof.
intros M Arena Data Fr Sep Stack Chain Nest Log Rows Gen.
pose proof(Yey pre en ev rec Data Stack)as St.
assert(L:Ypu en ev rec).
{ unfold Ypu,Yj;rewrite(f_equal fst Data:memory en=memory pre);exact Log. }
assert(C:YaI en ev rec tail).
{ exact(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St))) (YhJ pre en ev rec _(f_equal fst Data) (proj2(proj2 Chain))))). }
exact(YgxQ en mid ev rec tail root stack C Nest M Arena Fr Sep St L(YgbX false en mid ev rec(proj1 M)Arena Fr Sep St L Logic.I Gen)Rows).
Qed.
End QHo.
Module QbnO.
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
Import QDI QFp Qbev Qat QT Qag QfX Qhj Qcl Qaa QbL Qao QaG QbK QaU QQ QdD QJ Qab QN QbAl Qlw QzL QhU QZY QbNG Qbkl Qbkm QrL QaE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(origin:S) (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:S=>Yn4 origin x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Lemma paid_start_frame(x y:S):Yl y=Yl x ->Step x ->Step y.
Proof. exact(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y). Qed.
Lemma YgxS(s t:S)ev rec ret:mapped s ->empty_word s ->YE s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev -> (forall en z r,reached(Yh guestFn_frame_start)s prologue en ->Yl en=Yl s ->evaluate(prologue,en)=(r,z) ->Yah r ->Step z) ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Step t.
Proof.
intros M Empty Ev Cur Fr Lo Gap Keep Run.
destruct(YVb _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Site&Path&Tail&End).
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yap _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yap _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Cur. }
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\Step before).
{ destruct Path as[(v&B&_&S0)|(v&handler&B&Err&S0&Ch&Catch)].
- split;[rewrite(f_equal globals S0:globals before=globals z);exact(proj2(Bind _ B))|].
exact(paid_start_frame z before S0(Keep en z _ Site Entry B Logic.I)).
- destruct(Yh5 handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact S0.
assert(Mst:mapped st)by(change(mapped(Yl st));rewrite Hst;exact(YI _ _ _ _ B Men)).
assert(Em:empty_word st).
{ change(empty_word(Yl st));rewrite Hst;change(Yil z(strlit "evm_empty")).
refine(YtF _ en z _ _ _ B);change(empty_word(Yl en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez&Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(Yup st u ev rec err rv Mst Em V Fr R Lo Gap Loc Hand)as(Keys&Words).
destruct(YMp st u ev rec rv(proj1 Mst)V R Hand)as(_&Cu&_).
split;[rewrite(f_equal globals Res:globals before=globals u);exact Cu|].
apply(paid_start_frame u before Res).
destruct(evaluate_invariants _ _ _ _ Hand)as(D&_&Byte&_).
intros ws item labels Placed Clear Seed Pfx.
destruct(paid_start_frame z st Hst(Keep en z _ Site Entry B eq_refl)ws item labels Placed Clear Seed Pfx)as(Rows&Cache).
split.
+apply(Yfut bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo labels Before After st u(Yh guestFn_frame_exception)_ Rows Hand).
*intros key I0;apply Keys;apply in_or_app;now left.
*intros key I0;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap key allow _((Yh guestFn_frame_exception),st)(proj1 Mst)_ _ _ Hand);destruct I0 as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
*intros q Bound;apply Words;lia.
+refine(YyK ws item kb bs pl rows n bo arr tx log builder msg fence first st u _ _ D Byte _ Cache).
*intros key I0;apply Keys;apply in_or_app;now left.
*exact(Yap _ _(proj1 ws_pointer_after_init) (Yh guestFn_frame_exception,st)(proj1 Mst)eq_refl _ _ Hand).
*intros q Bound;apply Words;lia. }
destruct Pre as(R&Prev).
apply(paid_start_frame last t End).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&Byte&_).
destruct(YK6 _ _ _ _ R Tail)as(G&W).
apply(Y98 origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After before last);[|exact Prev].
refine(conj G(conj D(conj Byte _))).
intros a Bound;destruct W as[->|(_&Safe)];[reflexivity|apply Safe].
intro E;subst a;rewrite Yo in Bound by(pose proof(w2n_lt ev);lia);lia.
Qed.
End Prologue.
End QbnO.
Module QbnP.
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
Import QDI QbnC QFp Qbew Qat QfK QT Qag Qch QcK Qjd Qao Qjt QaG Qah QaU QQ Qac QdH QjS Qzi QdD QbBw Qaf Qaq QJ QbD Qaj Q0I QY QN Qdm QG Qkp QxH Qbeu Qbkl Qbkm QaE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(origin:S)(buf address:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybw x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YnX pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yyf pre bs pl rows n bo arr tx log builder msg fence first).
Import ListNotations.
Local Abbreviation Step:=(fun x:S=>Yn4 origin x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Local Abbreviation Both:=(fun x:S=>Ready x/\Step x).
Lemma YgxT(x y:S):Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Both x ->Both y.
Proof.
intros E D B(Init&Old);split.
- exact(Ygf5 pre bs pl rows n bo arr tx log builder msg fence first x y E D B Init).
- apply(Y98 origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y);[|exact Old].
exact(conj(f_equal snd E)(conj D(conj B(fun a _=>f_equal(fun p=>fst p a)E)))).
Qed.
Lemma YgxU input ctxt s0 k(p z:S)child floor lower r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start prologue p ->YE p child ->YH child ->scratchStart<=w2n floor ->Yhu p child floor -> (forall w,w2n floor<w2n w ->Yxs p w) ->Both p ->evaluate(prologue,p)=(r,z) ->Yah r ->lower<=clock z -> (forall site s args body ls rt,reached prologue p site s ->YN site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yah outcome ->Both t) -> (forall site args,YN site(strlit "run_precompile")args ->YcQ prologue p Both site(strlit "run_precompile")args) ->Both z.
Proof.
intros D start Root Ev Fr Lo Fresh Protect Init Run Flow Time Move Precompile.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof Ygf4 as Check.
refine(Yu9 prologue p Both YgxT YHj _ Mp _ Check p r z(reached_root _ _)Init Run _).
2:{ destruct r;[exact Flow|contradiction]. }
intros site f args Name Here.
destruct(Y5F f Name)as[->|[->| ->]].
- intros x b ls rt v y At _ Enter Body Good;exact(Move site x args b ls rt At Here Enter v y Body Good).
- exact(Precompile site args Here).
- intros x b ls rt v y At Prev Enter Body Good.
assert(F:Yhu x child floor).
{ apply(Yuq p x child floor Fr Fresh).
intros w Later.
refine(YYL input ctxt s0 k p x site w lower D Root _ _ At(ex_intro _ args Here)).
- rewrite Run;exact Time.
- intros q u a bd ls0 rt0 rr t R Call Entry E Fl _;exact(Protect w Later q u a bd ls0 rt0 R Call Entry rr t E Fl). }
pose proof(YJ _ _(proj1 Mp)_ _ At)as C.
assert(A:YE x child).
{ unfold YE;rewrite(proj2(Yaj _ _(proj1 closed_active_frame)_ _ _ _(proj1 Mp)(proj1 prologue_keeps_active)At));exact Ev. }
destruct(YcN x y(strlit "emit_transfer_log")args b ls rt v C ltac:(vm_compute;reflexivity)Enter Body Good)as(rv& ->).
assert(B:b=Yh guestFn_emit_transfer_log)by(rewrite(Qch.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(YbI _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
pose proof(YQB pre bs pl rows n bo arr tx log builder msg fence first x(set_locals ls(dec_clock x))eq_refl(proj1 Prev))as TablesX.
split.
+exact(Ygf1 pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k(set_locals ls(dec_clock x))y child floor rv D M(reached_trans _ _ _ _ _ _ Root Visit)Fr A Lo F TablesX Body).
+exact(YgxO pre bs pl rows n bo arr tx log origin buf address lo kb msg fence first input ctxt s0 k(set_locals ls(dec_clock x))y child floor rv D M(reached_trans _ _ _ _ _ _ Root Visit)Fr A Lo F Before After TablesX(proj2(YgxT x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Prev))Body).
Qed.
End Prologue.
End QbnP.
Module QbnQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QCN QdE QgW QKx Qb3 QbnK QFw Qgf QeB QZ QT Qag Qaw QcK Qao Qbj QaV QaG Qah Qa8 Qni QaE Qxn Qce Qbg QaU QQ QbO Qa9 Qac Qai Qbn Qdh QdH QdD Qzj Qaf Qaq QsM QJ QY QN Qdm QG Qay Qbx Qat Qbl5 Qbkm QC8 Qbkl.
Open Scope N_scope.
Local Abbreviation move:= (Yh guestFn_move_ether).
Import Parameters.
Local Opaque evaluate Yi guestAst.
Import extra.
  Theorem YgxV origin buf address lo kb sys input ctxt s0 k lower en r fin ev msg bs pl rows n bo arr tx log anchor fence first sender recipient:let builder:=BuilderKeyBuffer buf in let Step:=fun y=>Yn4 origin y bs pl rows n bo arr tx log buf address anchor fence first lo kb in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys prologue en ->storage_layout start origin bs pl rows n bo arr tx log buf address anchor fence first lo kb ->Step en ->evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->YE en ev ->YH ev ->Yj en ev 112=panSem.Word msg ->Ybw en bs pl rows n bo arr tx log builder anchor fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Yj en msg 16=panSem.Word sender ->Yj en msg 32=panSem.Word recipient -> (YcL bs sender \/Yci en bs tx anchor fence first sender) -> (YcL bs recipient \/Yci en bs tx anchor fence first recipient) ->forall site s args body ls rt,reached prologue en site s ->YN site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yah outcome ->Step t.
Proof.
intros builder Step D start U P Sys ProSite Layout Old Whole Cut Ev Fr Msg Live Journal From To SR RR.
pose proof(reached_trans _ _ _ _ _ _ Sys ProSite)as Pro.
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
intros site s args body ls rt Visit Here Enter outcome t Run Flow.
pose proof(path_mapped _ _ _ _ M Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(ProofBatch0090.QKx.loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(Y33 en s site args body ls rt ev msg sender recipient Me Visit Here Ev(Ycm en ev 112 Me Fr ltac:(lia)eq_refl)Msg Ds From Dr To Enter)as(-> &Same&Sender&Recipient).
destruct(YcN s t(strlit "move_ether")args move ls rt outcome(proj1 Ms)ltac:(vm_compute;reflexivity)Enter Run Flow)as[v ->].
set(m:=set_locals ls(dec_clock s))in*.
pose proof(YbI _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(reached_trans _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs s=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(Yeg en m block pl rows n bo arr tx j builder anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit)Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
assert(Time:lower<=clock t)by exact(N.le_trans _ _ _ Cut(Ya7 _ _ _ _ _ _ _ _ Move Whole Run)).
pose proof(Yuh en m block tx anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit))as Pre.
assert(Preserve:Ycc en m block tx anchor fence first)by(intros X V;exact(proj1(proj2 Pre X V))).
assert(Lift:forall key,YcL block key \/Yci en block tx anchor fence first key ->YcL block key \/Yci m block tx anchor fence first key).
{ intros key[K|K];[now left|right;exact(Ycf en m _ _ _ _ _ _ Preserve K)]. }
refine(Ygsc input ctxt s0 k sys origin m t v lower buf address lo kb block pl rows n bo arr tx j anchor fence first sender recipient D Sys(reached_trans _ _ _ _ _ _ ProSite Move)Layout AfterKey _ Initial U P Run Time Sponge Sender Recipient(Lift _ SR) (Lift _ RR)Order ltac:(rewrite G;exact Buf)Before BeforeTx ltac:(rewrite G;exact Log)ltac:(rewrite G;exact Cap0)).
apply(Y98 origin block pl rows n bo arr tx j buf address anchor fence first lo kb Before BeforeTx en m);[|exact Old].
exact(conj G(conj Dom(conj(reached_byte_order _ _ _ _ Visit)(fun a _=>f_equal(fun d=>fst d a)Same)))).
Qed.
End QbnQ.
Module QbnR.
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
Import QDI QA3 QMx QFp QGQ Qb3 QZ QT Qao QaG Qah QaU QQ Qac Qai QdD Qaq QJ Qab Qaj Qps QY QN Qdm QG Qld QbnQ QC8 Qbkl Qat.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(origin:S)(buf address:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybw x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YnX pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yyf pre bs pl rows n bo arr tx log builder msg fence first).
Import ListNotations.
Local Abbreviation Step:=(fun x:S=>Yn4 origin x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Lemma YgxW sys input ctxt s0 k lower(en entry p:S)child cm:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ybm en ->storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step p ->Yx en=Yx pre ->memaddrs entry=memaddrs pre ->be entry=be pre ->reached Ybm en(Yh guestFn_frame_start)entry -> (forall key,List.In key Yy1 ->FLOOKUP(globals entry)key=FLOOKUP(globals en)key) -> (forall a,w2n a<scratchStart ->memory entry a=memory en a) ->transfer_arguments en entry cm ->YZ4 pre en bs tx msg fence first ->Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->YE entry child ->YH child ->Yj entry child 112=panSem.Word cm ->reached(Yh guestFn_frame_start)entry prologue p ->Yl p=Yl entry ->lower<=clock(snd(evaluate(prologue,p))) ->forall site s args body ls rt,reached prologue p site s ->YN site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yah outcome ->Step t.
Proof.
intros D start U P Sys Main Layout Old Data Dom Byte At Keys Low Args Rows T J Ev Fr Ptr Pro E Time.
pose proof(reached_trans _ _ _ _ _ _ Sys Main)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(Ygi4 pre en entry cm _ _ _ _ _ _ _ _ _ _ _ _(path_mapped _ _ _ _ M Root)Data Dom Byte At Keys Low Args Rows T J)as(H&Te&Je&sender&recipient&From&To&A&C).
pose proof(YQB pre bs pl rows n bo arr tx log builder msg fence first entry p E(conj Te H))as Seed.
destruct Seed as(Tp&R&K&Links).
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At Pro))as Visit.
destruct(evaluate(prologue,p))as[r last]eqn:Whole;cbn[snd]in Time.
intros site s args body ls rt Reach Here Enter outcome t Run Good.
assert(Cells:forall q i,Yj p q i=Yj entry q i)by(intros;unfold Yj;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
exact(YgxV origin buf address lo kb sys input ctxt s0 k lower p r last child cm bs pl rows n bo arr tx log msg fence first sender recipient D U P Sys(reached_trans _ _ _ _ _ _ Main(reached_trans _ _ _ _ _ _ At Pro))Layout Old Whole Time ltac:(unfold YE;rewrite G;exact Ev)Fr(eq_trans(Cells _ _)Ptr)Tp ltac:(rewrite G;exact Je) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgU entry p _ _ _ _ _ sender(Ya3 entry p _ _ _ _ _ E)A) (YgU entry p _ _ _ _ _ recipient(Ya3 entry p _ _ _ _ _ E)C)site s args body ls rt Reach Here Enter outcome t Run Good).
Qed.
End Prologue.
End QbnR.
Module QbnS.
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
Import QDI QbWi QT Qag QQ QJ QN Qdm Qah Qat Qbes Qao QdD Qab Qaq QY QG QaG QFp Qjd Qbs Qbeu QjS Qkp Qjt Qaf QcK Qch QbD Qbex QU5 Qgk Qci Qcg Qaw QgF QbnA QxH Qbez QbnN Qbkl QC8 Qfk QaE Qan.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(origin:S)(buf address:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybw x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YnX pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yyf pre bs pl rows n bo arr tx log builder msg fence first).
Import ListNotations.
Local Abbreviation Step:=(fun x:S=>Yn4 origin x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Lemma YgxX input ctxt s0 k(p:S)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start prologue p ->YE p child ->YH child ->sourceBase<=w2n bs ->w2n YG<=w2n pl ->storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->forall site args,YN site(strlit "run_precompile")args ->YcQ prologue p(fun u=>Ready u/\Step u)site(strlit "run_precompile")args.
Proof.
intros D start Root Ev Fr Low Front Layout Before After site args Here x b ls rt r y At(Init&Old)Enter Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YJ _ _(proj1 M)_ _ Root)as Cp.
pose proof(YJ _ _ Cp _ _ At)as C.
assert(A:YE x child).
{ unfold YE;rewrite(proj2(Yaj _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=YhM)by(rewrite(Qch.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(YbI _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Hit.
pose proof(proj1(proj1 Init))as(hp&old&fresh&warm&Ptr&Al&Lim&BT&TF&FM&Top&FH&Bs&_).
destruct(YZV x y(strlit "run_precompile")args YhM ls rt r(w2n hp)C(or_intror(or_introl eq_refl))Enter(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim)))Run Flow)as(stop&End&Span).
assert(Range:YgD en)by(exists hp;split;[exact Ptr|split;[lia|auto]]).
pose proof(Yab _ _ _ D)as Base.
assert(Pure:Yg2 YhM=true)by(vm_compute;reflexivity).
destruct(YwY QG.entry_call start 0(proj1 M)Base(Ywd start M Base) (YhM,en)Hit Pure _ _ Run(Y1d r Flow)(N.le_0_l _)Range)as(other&Ptr' &_&_&Align).
rewrite End in Ptr';injection Ptr' as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split.
- exact(Ygf9 pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child D Root Ev Fr Low site args Here x YhM ls rt r y At Init Enter Run Flow).
- refine(YgxN origin x y hp stop bs pl rows n bo arr tx log buf address msg fence first lo kb Ptr End Align Span Dom Byte _ Before After _ Old).
+intros key I0.
pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check.
apply andb_true_iff in Check as[Pair B];apply andb_true_iff in Pair as[Cl _].
exact(Yap _ _ Cl(YhM,en)C B _ _ Run).
+intros ws item Orig Current a Above Below.
destruct Layout as(w&q&rows0&_&PW&_&_&Cache&_).
destruct(live_cache_unique origin ws item w q Orig(proj1 Cache))as(-> & ->).
destruct Current as(_&_&_&_&_&World&_).
exact(Ygx4 input ctxt s0 k p en child ws hp a r y D Root Visit A Fr ltac:(lia)World Ptr Lim Above Below Run Flow).
Qed.
End Prologue.
End QbnS.
Module QbnT.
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
Import QDI QbnB QbnD QFp QbnE QbnF QbgF QGQ Qbg9 QbnM Qbg8 QbmO QT Qjd Qan Qaa Qbj QaG Qah QbK QQ Qac Qai QJ QaW Qab Qaj QY QN Qdm QG Qld QHo QbnO QbnP QbnR QbnS QbnN QC8 Qbkl Qbkm Qat QaE Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(origin:S)(buf address:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybw x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YnX pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yyf pre bs pl rows n bo arr tx log builder msg fence first).
Import ListNotations.
Local Abbreviation Step:=(fun x:S=>Yn4 origin x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Lemma YgxY sys input ctxt s0 k lower(en t:S)rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ybm en ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n pl ->storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step pre ->Yx en=Yx pre ->memaddrs en=memaddrs pre ->be en=be pre ->lower<=clock(snd(evaluate(Ybm,en))) ->sourceBase<=w2n bs ->Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->YZ4 pre en bs tx msg fence first ->YgxP en t rec ->memaddrs t=memaddrs en ->be t=be en ->Step t.
Proof.
intros D start U P Sys Main Before After Front Layout Prior Data Dom Byte Time Low T J Rows(entry&final&child&cr&cm&out&At&Run&End&Ev&Cur&Fr&Lo&Gap&_&_&Ptr&Mode&Args&Keys&Older&Globals)Dt Bt.
pose proof(reached_trans _ _ _ _ _ _ Sys Main)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mi.
pose proof(reached_trans _ _ _ _ _ _ Root At)as R.
pose proof(YeQ input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
assert(Di:memaddrs entry=memaddrs en)by(now rewrite(proj2 Mi),(proj2 Me)).
pose proof(reached_byte_order _ _ _ _ At)as Bi.
destruct(evaluate_invariants _ _ _ _ Run)as(Df&_&Bf&_).
apply(Y98 origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After final t).
{ refine(conj(f_equal snd End)(conj(eq_trans Dt(eq_sym(eq_trans Df Di)))(conj(eq_trans Bt(eq_sym(eq_trans Bf Bi)))_))).
intros;now rewrite(f_equal fst End:memory t=memory final). }
refine(YgxS origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After entry final child cr out Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ At))as TimeE.
pose proof(N.le_trans _ _ _ TimeE(YaP _ _ _ _ Pro))as TimeP.
destruct(Ygi6 pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k lower en entry p child cm D U P Root Data(eq_trans Di Dom) (eq_trans Bi Byte)At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as(Seed&Move).
assert(A:YE p child)by(change(YE(Yl p)child);now rewrite E).
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yo;pose proof(w2n_lt child);lia).
assert(Initial:Step p).
{ apply(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After entry p E).
pose proof(proj1 T)as(hp&old&fresh&warm&Ptr0&Al&Lim&_).
assert(H:Yn entry hp).
{ unfold Yn;rewrite Keys by(left;reflexivity).
rewrite(f_equal snd Data:globals en=globals pre);exact Ptr0. }
refine(YgxN origin pre entry hp hp bs pl rows n bo arr tx log buf address msg fence first lo kb Ptr0 H Al(conj(N.le_refl _)Lim) (eq_trans Di Dom) (eq_trans Bi Byte)_ Before After _ Prior).
- intros key I0;rewrite(Globals key I0),(f_equal snd Data:globals en=globals pre);reflexivity.
- intros ws item _ _ a _ Bound;change(w2n hp<=scratchStart)in Lim.
rewrite Older by lia;now rewrite(f_equal fst Data:memory en=memory pre). }
pose proof(YgxW pre bs pl rows n bo arr tx log origin buf address lo kb msg fence first sys input ctxt s0 k lower en entry p child cm D U P Sys Main Layout Initial Data(eq_trans Di Dom) (eq_trans Bi Byte)At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as Frame.
rewrite Body in TimeP;cbn[snd]in TimeP.
refine(proj2(YgxU pre bs pl rows n bo arr tx log origin buf address lo kb msg fence first Before After input ctxt s0 k p z child(cr+n2w 103)%w lower r D Visit A Fr ltac:(lia)_ _(conj Seed Initial)Body Flow TimeP _(YgxX pre bs pl rows n bo arr tx log origin buf address lo kb msg fence first input ctxt s0 k p child D Visit A Fr Low Front Layout Before After))).
- change(Yhu(Yl p)child(cr+n2w 103)%w);rewrite E;exact(proj2(proj2 Mode)).
- intros w High.
exact(Y11 input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
- intros site x args body ls rt Seen Here Enter v y Call Good.
split;[exact(Move site x args body ls rt Seen Here Enter v y Call Good)|].
exact(Frame site x args body ls rt Seen Here Enter v y Call Good).
Qed.
End Prologue.
End QbnT.
Module QbnU.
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
Import QhU QcC QDI Qfk QbnB QbnD QFp QbnE QbnF QbgF QGQ Qbg9 QbnM Qbg8 QbmU QbmO Qat QZ QT Qag Qjd Qan Qaa Qbj QaG Qah QbK QQ Qac Qai QJ QaW Qb0 Qab Qaj QY QN Qdm QG Qld.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybw x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>YnX pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yyf pre bs pl rows n bo arr tx log builder msg fence first).
Lemma YgxZ ws sys input ctxt s0 k lower(en t:S)ev rec tail root stack:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ybm en ->88<=w2n ws ->w2n ws+40<=w2n bs ->Ya5 start ws ->w2n YG<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->Yx en=Yx pre ->memaddrs en=memaddrs pre ->be en=be pre ->lower<=clock(snd(evaluate(Ybm,en))) ->sourceBase<=w2n bs ->Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->YZ4 pre en bs tx msg fence first ->Yghr en t ev rec tail root stack ->memaddrs t=memaddrs en ->be t=be en ->Ready t/\Yr1 pre t ws bs.
Proof.
intros D start U P Sys Main Floor Top Work Front World Data Dom Byte Time Low T J Rows(entry&final&child&cr&cm&out&At&Run&End&Ev&Cur&Fr&Lo&Gap&_&_&Ptr&Mode&Args&_&_&_&_&_&_&_&_&_&Keys&Older)Dt Bt.
pose proof(reached_trans _ _ _ _ _ _ Sys Main)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mi.
pose proof(reached_trans _ _ _ _ _ _ Root At)as R.
pose proof(YeQ input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
assert(Di:memaddrs entry=memaddrs en)by(now rewrite(proj2 Mi),(proj2 Me)).
pose proof(reached_byte_order _ _ _ _ At)as Bi.
destruct(evaluate_invariants _ _ _ _ Run)as(Df&_&Bf&_).
apply(Ygx6 pre bs pl rows n bo arr tx log builder msg fence first ws final t End(eq_trans Dt(eq_sym(eq_trans Df Di)))(eq_trans Bt(eq_sym(eq_trans Bf Bi)))).
refine(Ygx9 pre bs pl rows n bo arr tx log builder msg fence first ws entry final child cr out Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ At))as TimeE.
pose proof(N.le_trans _ _ _ TimeE(YaP _ _ _ _ Pro))as TimeP.
destruct(Ygi6 pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k lower en entry p child cm D U P Root Data(eq_trans Di Dom) (eq_trans Bi Byte)At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as(Seed&Move).
assert(A:YE p child)by(change(YE(Yl p)child);now rewrite E).
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yo;pose proof(w2n_lt child);lia).
assert(Name:FLOOKUP(globals p)(strlit "ws")=Some(ValWord ws)).
{ rewrite(f_equal globals E:globals p=globals entry).
rewrite(proj2(Yaj _ _(proj1 ws_pointer_after_init)Ybm en _ _(proj1 Me)eq_refl At));exact World. }
assert(Initial:Yr1 pre p ws bs).
{ intros a L U0;rewrite(f_equal memory E:memory p=memory entry).
rewrite Older by(pose proof(proj1 T)as(hp&old&fresh&warm&Ptr0&Al&Lim&BT&TF&FM&MF&FH&_);change(w2n hp<=scratchStart)in Lim;lia).
now rewrite(f_equal fst Data:memory en=memory pre). }
pose proof(YgxM pre bs pl rows n bo arr tx log builder msg fence first ws sys input ctxt s0 k lower en entry p child cm D U P Sys Main Floor Top Work Data(eq_trans Di Dom) (eq_trans Bi Byte)At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as Frame.
rewrite Body in TimeP;cbn[snd]in TimeP.
refine(paid_prologue_band pre bs pl rows n bo arr tx log builder msg fence first ws input ctxt s0 k p z child(cr+n2w 103)%w lower r D Visit A Fr ltac:(lia)_ _(conj Seed Initial)Body Flow TimeP _(paid_dispatch_band pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child ws D Visit A Fr Low Front Name)).
- change(Yhu(Yl p)child(cr+n2w 103)%w);rewrite E;exact(proj2(proj2 Mode)).
- intros w High.
exact(Y11 input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
- intros site x args body ls rt Seen Here Enter v y Call Good.
split;[exact(Move site x args body ls rt Seen Here Enter v y Call Good)|].
intros a L U0;rewrite(Frame site x args body ls rt Seen Here Enter v y Call Good a L U0);exact(Initial a L U0).
Qed.
End Prologue.
Lemma Ygxa(s pre t:S)ws item pl bs:Yaz s ws item ->Yaz pre ws item ->Yr1 pre t ws bs ->~YgvG s t pl bs.
Proof.
intros Old Live Keep(w&q&Other&_&Base&Fit&Change).
destruct(live_cache_unique s ws item w q Old Other)as(-> & ->).
apply(YgxA s pre ws item Old Live).
assert(Cell:forall b i,w2n ws<=w2n b ->w2n b+i+8<=w2n bs ->Yj t b i=Yj pre b i).
{ intros b i Lo End;unfold Yj;apply Keep;rewrite Yo by(pose proof(w2n_lt bs);lia);lia. }
destruct Change as[Slot|(i&I&Diff)].
- left;rewrite<-Cell by lia;exact Slot.
- right;exists i;split;[exact I|];rewrite<-Cell by(cbn in I;lia);exact Diff.
Qed.
End QbnU.
Module QbnV.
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
Import Ast.
Import QjC QX4 QcC Qbdn QC9 QgW Qbkl Qbn9 Qwd QbeU QbeW Qhb Qb8T QQ7 Qbmu QbTl Qfk QbWZ Qbbt Q4j Qbdx Qyx Q5O QbnT QGC Qbdv QbWm QHo Q7r QbcD QUX QbdD QQx Q1q Qbdu Qbd5 Q0e Qbfy Qbg6 Qbfw QbnU QGQ Qbg8 QbgB QbgA QdU QGb QYz QbYn QLm QbYe QbmZ Qbmt Qbn1 QNU QbmU QbYf QbYg QTq QQh Qbdk QbYk Qr2 QFh Qat Qzr QZ QT QU QkW Q0t QDS Qfb QbZ Qan QaF Qaa Qao Qcd Qbj QbR Qbp QaG QfE QbI Qah Q6L QyX QaE Qgy QaU Qn2 QfJ Qbm Qqf QdI Qmf QaN QQ QaI Qa9 QfH QYh Qac Qai Qb9 Qaq QJ QaW Qab Qaj QY QN QG Qay Qld QCE Qak QbS6 Qas Qad Qa6.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section ScanPaidAccountStorage.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem Ygxb input ctxt s0 k sys h op ev rec a lower kb:let f0:=Yax op in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YsV start s bs pl rows n bo arr tx log buf address msg fence first lo kb -> (op=241 \/op=242) ->mapped h ->YE h ev ->Yl h=Yl s ->Y7 s ->Ykx s bs pl rows n bo arr tx log builder msg fence first ev ->YkL bs pl rows n bo arr tx log buf msg fence first s ->YcD bs tx msg fence first s ev ->YH ev ->w2n rec+104<=w2n ev ->YeN ev rec a ->cellP s ev rec a(memory s a) ->forall site f args x p ls rt val z,(f=strlit "get_account" \/f=strlit "is_account_alive") ->YN site f args ->reached(before_mark Yb4(Yh f0))h site x ->Live ev rec a x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) -> (f=strlit "get_account" ->sender_site site=true) ->YsV start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YsV start z bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Op Mh Ev E Ga Root Tables Loc Fr Gap Clear Cell site f args x p ls rt val z Names Here At LiveX Enter Run Sender LayoutX.
pose proof(proj1(Yghy s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec a lower kb D Sys Handler U P Time Floor Order Before After(YVT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)Op Mh Ev E Ga Root Tables Loc Fr Gap Clear Cell site f args x p ls rt val z Names Here At LiveX Enter Run Sender))as((_& ((Rz&Cz) &_) &_) &_).
destruct LayoutX as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Ylq x ws bs item(proj1 Cx)Placed)as(Low&End).
pose proof Layout as(w&q&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof LiveX as((_& ((_&C) &_) &_) &_).
destruct(live_cache_unique x ws item w q(proj1 Cx)(proj1(C w q kb Cache)))as(-> & ->).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cz ws item kb Cache)(conj Gap0(Rz rows0 Alive))))))).
apply(Yhn x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
enough(Band:Yr1 x z ws bs)by(intros q0 Lo Hi;apply Band;lia).
destruct Names as[->| ->].
- destruct(Yghw bs tx msg fence first op h x ev site args p ls rt Op Mh Fr Ev At(Sender eq_refl)Here Enter(Y1z s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc(proj2(proj2(proj2(proj1 LiveX)))) (proj1(proj1(proj1 LiveX)))))as(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgZ Yb4 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(Ylz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
pose proof(YaP _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
destruct Le as((_&_& (Ix&_) &_) &_).
destruct Mode as[Mode|(Al&Wide&owns&R&Own)].
+assert(KeyArg:Yec en bs tx target).
{ destruct Mode as[Lo|Hi];[exact(YpH en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(Ygl en bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp&Kb).
exact(YgvQ input ctxt s0 k sys en z val lower ws bs pl rows n bo arr tx log builder msg fence first D Sys Path U P Run(N.le_trans _ _ _ Time T)Work Floor target Kp Kb Addr Low End(proj1(proj1 Ix))).
+assert(Held:Yci en bs tx msg fence first target).
{ exact(conj Al(conj Wide(ex_intro _ owns(conj(YhI x en bs tx msg fence first owns eq_refl R)Own)))). }
destruct(YlT en bs tx msg fence first target Held(proj2(proj2(proj1 Ix))))as(Kp&Kb).
exact(YgvX input ctxt s0 k lower sys en z ws bs pl rows n bo arr tx log builder msg fence first target val D M0 Sys Path U P Low End(proj1(proj1 Ix))Work Floor Kp Kb Addr Run(N.le_trans _ _ _ Time T)).
- assert(Addr:Ya(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w).
{ exact(YYb op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YK4 bs pl rows n bo arr tx log buf msg fence first s h ev rec E Ga(proj1 Cell)Root)site x args p ls rt At Here Enter). }
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgZ Yb4 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_is_account_alive)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(Ylz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
assert(KeyArg:w2n Yy<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=dimword 64).
{
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}
destruct Le as((_&_& (Ix&_) &_) &_).
exact(Ygx2 ws input ctxt s0 k sys en z s val lower kb bs pl rows n bo arr tx log buf address msg fence first lo(ev+n2w 240)%w D Sys Path U P Time Floor Before After(YVT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout) (proj1 Ix)Addr KeyArg Low End Work Run).
Qed.
End Loss.
End ScanPaidAccountStorage.
Section ScanPaidStorage.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yw8 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvl s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvM s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkL bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma Ygxc input ctxt s0 k sys lower h pre op r ev rec kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let f0:=Yax op in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n(YD bs)+64<=w2n log -> (op=241 \/op=242) ->Yl h=Yl s ->evaluate(before_mark Yb4(Yh f0),h)=(r,pre) ->YaZ r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad s ev ->Y7 s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->YsV start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ykx s bs pl rows n bo arr tx log builder msg fence first ev ->YgRP s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->Tables s ->YcD bs tx msg fence first s ev ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\ YsV start pre bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order KeyGap Op H Run Flow Before After Buffer Arena Fr Gap Stack Layout Init Safe Seed Target.
pose proof(reached_trans _ _ _ _ _ _ Sys Handler)as Hit.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
pose proof(YgaQ s bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h op ev rec lower D Sys Handler U P Time Floor Order Op Mh H Arena Init(proj1 Seed)Fr Stack)as Price.
pose proof(fun site args x p ls rt v z=>Ygwl address lo kb buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first D Sys Handler U P Time Floor Order Before KeyGap After Fr Gap)as Lookup.
pose proof Layout as LayoutS.
set(LayoutAt:=fun x=>YsV start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
assert(M:mapped s)by(change(mapped(Yl s));rewrite<-H;exact Mh).
assert(Ev:YE h ev)by(change(YE(Yl h)ev);rewrite H;exact(proj1(proj1 Stack))).
pose proof(Yghy s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec(ev+n2w 112)%w lower kb D Sys Handler U P Time Floor Order Before After(YVT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)Op Mh Ev H Arena Init Seed Target Fr Gap)as Accounts.
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YH5 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(YH4 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,Ypk x z ev ->(Links ev x/\Tables x/\Ymi s x ev msg) ->(Links ev z/\Tables z/\Ymi s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(YqY s x z ev msg Saved(YR1 x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yyh _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YzE x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
destruct(YkJ s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:YeN ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.Ydy in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(Extra:=fun x=>LayoutAt x/\Links ev x/\Tables x/\Ymi s x ev msg).
assert(Shift:forall x z,Ypk x z ev ->Extra x ->Extra z).
{ intros x z D0(Lx&T);exact(conj(Ygwh start x z bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory x z(proj1 D0))Lx)(Move x z D0 T)). }
enough(Result:((Ylk s pre bs tx msg fence first ev rec a/\Extra pre) /\Yad pre ev/\Y7 pre) /\record_words s pre rec).
{ destruct Result as(((W&Lp&Rest) &Bg) &R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
refine(YgXO s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here Sender x p ls rt v z Visit(((WaX&Lx0&Other) &BgX) &Rx)Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->LayoutAt z -> ((Ylk s z bs tx msg fence first ev rec a/\Extra z) /\Yad z ev/\Y7 z) /\record_words s z rec).
{ intros((W&T) &Bg)R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(YgZ Yb4 _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ exact(Ygwi start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2 Lx)CellX Lx0). }
2:{ exact(Yq7 s x z rec Rx(Y57 start x z site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(YYP start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y5W _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(YqY s x z ev msg Saved(conj Low High))).
- exact(proj2(YGx start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/f=strlit "get_account" \/f=strlit "is_account_alive").
{ clear - Name Ne;destruct Name as[Name|Name];[apply YmZ in Name;cbn in Name|];intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeV f=true)by(destruct Fns as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity).
exact(YjZ(p,set_locals ls(dec_clock x))(proj1 Mx)(Ysq x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',YN q(strlit "ext_code_of")args' ->reached(before_mark Yb4(Yh f0))h q y ->Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec/\(LayoutAt y ->LayoutAt z')).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(YF1 bs tx(set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa&St&_) &_& (Ix&_) &_) &_).
exact(Lookup q args' y p' ls' rt' val' z' St Ix Here' Path Enter' Body' Key). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[YN]in Here';try contradiction;destruct Here' as[->_];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _(fun _ _=>Miss))));discriminate. }
destruct(classic(f=strlit "get_account" \/f=strlit "is_account_alive"))as[Account|OtherName].
{ destruct(Accounts Cls Cell site f args x p ls rt val z Account Here Visit I0 Enter Body Sender)as(Lz&W&Len).
apply Join;[exact Lz|exact(Yq7 s x z rec Rx W)|].
exact(Ygxb s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec a lower kb D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap Cls Cell site f args x p ls rt val z Account Here Visit I0 Enter Body Sender Lx0). }
assert(Small:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of")by tauto.
destruct Small as[->|[->| ->]].
+assert(Key:YGe(set_locals ls(dec_clock x))ev).
{ apply NNPP;intro Cold.
assert(Site:site=delegated_warm/\args=[Var Local(strlit "code_address")]).
{ refine(YgRB op h x site args Op Mh Visit Here _).
destruct(wmark(Yhs op)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(Y8D x ev ls Fr(proj2(proj2 I0))).
exact(YgRA op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YK4 bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init)site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj(fun _=>Cold)_)));discriminate. }
destruct I0 as((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga).
destruct(Y6q s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz&Dz&Lz) &Bg).
pose proof Key as(addr&Arg&_).
destruct(YgR7 x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low&High&TableZ).
apply Join.
3:{ exact(Ygwj start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After Lx Bf Ga CellX Enter Body Good Key Lx0). }
2:{ exact(Yq7 s x z rec Rx(YS6 x z ev rec(proj1(proj2 Wa))Gap High)). }
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(YqY s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as EvFloor;change(scratchStart<=w2n ev)in EvFloor;lia.
+pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(Yjn,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Path:reached(before_mark Yb4(Yh f0))h Yjn en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(Ylz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
enough(Z:Live ev rec a z/\record_words s z rec/\LayoutAt z)by exact(Join(proj1 Z)(proj1(proj2 Z))(proj2(proj2 Z))).
refine(Y31 en z val(fun y=>Live ev rec a y/\record_words s y rec/\LayoutAt y)Mx Body _(fun u I=>proj2(proj2(proj1 I)))_ _).
*intros u y E Dom B(Lu&Ru&Su);split;[exact(Data0 u y Fr Gap Cls Before After E Dom B Lu)|].
split.
2:{ refine(Ygwh start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory u y _)Su).
refine(conj(f_equal snd E)(conj Dom(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
intros i I;unfold Yj;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
*intros u y Fresh(Lu&Ru&Su);split.
-- exact(YgXu s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- split;[|exact(YgwR start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Fresh Su)].
destruct Fresh as(_&_&_&_&Hi).
exact(Yq7 s u y rec Ru(YS6 u y ev rec(proj1(proj2(proj1(proj1 Lu))))Gap Hi)).
*intros b ls0 ty val0 y Ent Run0.
destruct(Ext Yjn en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly&Kp&Pass).
exact(conj Ly(conj(Yq7 s x y rec Rx Kp)(Pass(YgwQ start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Lx0)))).
+destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz&Kp&Pass).
exact(Join Lz(Yq7 s x z rec Rx Kp)(Pass Lx0)).
- split.
2:{ intros i _;unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H) (conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split;[exact(YgwQ start s h bs pl rows n bo arr tx log buf address msg fence first lo kb Before After H LayoutS)|].
split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yyh _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun key0 _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YC1 s h H));split;auto|].
exact(YPH s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End ScanPaidStorage.
Section ScanPaidStorageExit.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(YkL bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma Ygxd input ctxt s0 k sys lower h t op r ev rec kb:let f0:=Yax op in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->Yal bs tx -> (op=241 \/op=242) ->Yl h=Yl s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad s ev ->Y7 s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->QbZ.YaB s ev rec ->YsV start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ykx s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YcD bs tx msg fence first s ev ->let Layout:=fun x=>YsV start x bs pl rows n bo arr tx log buf address msg fence first lo kb in(forall pre u en mid val,evaluate(before_mark Yb4(Yh f0),h)=(None,pre) -> (exists target,caller_path Yb4 target u(Yh f0)h) ->Yx pre=Yx u ->r=Some(panSem.Return val) ->reached(Yh f0)h Ybm en ->YE en ev ->Yx en=Yx u ->evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Yl t=Yl mid ->YFr u en ->Live ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->Layout mid) ->Layout t/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycp t).
Proof.
intros f0 D start main Sys Hit U P Time Sponge KeyGap Order Op H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Target Layout Push.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Mx).
pose proof(YcS s ev rec St)as Lo.
pose proof(YPx s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order(YVT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ LayoutS))as Safe.
assert(Prefix:forall pre result,evaluate(before_mark Yb4(Yh f0),h)=(result,pre) ->YaZ result ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\Layout pre).
{ intros pre result Run Fl;exact(Ygxc s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h pre op result ev rec kb D Sys Hit U P Time Sponge Order KeyGap Op H Run Fl Before After Buf Arena Fr Gap St LayoutS Init Safe Seed Target). }
assert(Reject:forall pre,Live ev rec(ev+n2w 112)%w pre ->Layout pre ->YsJ pre t ev ->Layout t/\Ycp t).
{ intros pre((Watch&_) &_)L Tail.
destruct(YkJ s ev rec 112 Fr Gap St eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Cls:YeN ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply Ydy in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Away:forall i,List.In i Ykb ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply Ydy in Eq;cbn[Ykb List.In]in I;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(Tail s bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_& (Stack&_) &_) &Path).
split;[exact(Ygwh start pre t bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Path L)|].
exists ev,rec;auto. }
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Flow]. }
destruct(Ygdr h t f0 r ev(fun _=>True)Kind Shape Exec(fun _ _=>Logic.I))as[(ex&Early&_)|(target&pre&u&last&Cut&Run&Data&Path&At&Bind&Exit&_)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP&_&L).
destruct(Reject t LiveP L(Y0c t ev))as(R&S0);auto. }
destruct(Prefix pre None Run I)as(LiveP&Record&L).
destruct(classic(YsJ pre t ev))as[Tail|No].
{ destruct(Reject pre LiveP L Tail)as(R&S0);auto. }
assert(Arenas:forall en,reached(Yh f0)h Ybm en ->Y7 en).
{ intros en Here.
pose proof(reached_trans _ _ _ _ _ _ Hit Here)as A.
refine(Ywj input ctxt s0 k lower en D U P(reached_trans _ _ _ _ _ _ Sys A)_).
pose proof(YaP _ _ _ _ A)as T.
destruct(evaluate(Ybm,en))as[res z]eqn:E;cbn[snd]in T;pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(Yge6 f0 h t r ev Kind Mh Shape Arenas(ex_intro _ target(ex_intro _ pre(ex_intro _ u(ex_intro _ last(conj Cut(conj Run(conj Data(conj Path(conj At(conj Bind(conj Exit(or_intror No)))))))))))))as(p0&u0&R0&Path0&Data0& (en&mid&val&Eq&Reach&Act&E&Call&Back&Args) &_).
rewrite Run in R0;injection R0 as<-.
split;[|rewrite Eq;intros;discriminate].
exact(YgwQ start mid t bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Back(Push pre u0 en mid val Run Path0 Data0 Eq Reach Act E Call Back Args LiveP Record L)).
Qed.
End Loss.
End ScanPaidStorageExit.
Section ScanPaidStoragePush.
Theorem Ygxe op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yve start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->(op=241 \/op=242) ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->Yr6 msg tx s ->YeW bs tx msg fence first s ->YsV start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfW s bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n pl ->YsV start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_&Fields) (Target0&Marks&_)Layout Good SP.
destruct(YgwY start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf&Chain).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof Joint as Joint0;destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YE in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(YfN input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Site))as Ms.
refine(Ygwm start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb Ms Before After ltac:(tauto)Fetch Call _).
intros h y r LocalHit H Run Fl End.
pose proof(reached_trans _ _ _ _ _ _ Site LocalHit)as Hit.
assert(Kind:Yax op=guestFn_op_call \/Yax op=guestFn_op_callcode)by(destruct Op as[->| ->];[left|right];reflexivity).
pose proof(ex_intro _ aa(ex_intro _ ak L):Ykx s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):YkL bs pl rows n bo arr tx log buf msg fence first s)as Seed.
pose proof(Target0 ev E)as Target.
refine(Ygxd s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h y op r ev rec kb D Root Hit U P Time Floor KeyGap Order Op H Run Fl Before After Buf Arena Ms Fr Sep(proj1 X)Layout Init Seed Target _).
intros pre u en mid value Exec(target&PaidPath)Eq Ret Reach Act Data Gen Out Addresses Live Keep LayoutPre.
pose proof(reached_trans _ _ _ _ _ _ Root Hit)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Mh.
assert(Eh:YE h ev)by(change(YE(Yl h)ev);rewrite H;exact E).
assert(Flow:YaZ(@None(result 64)))by exact Logic.I.
pose proof(YPx s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Root Hit U P Time Floor KeyGap After Order(YVT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout))as Safe.
assert(Ok:YD2 s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(YgcX s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Root Hit U P Time Floor Order Before After(YVT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)).
apply(Yghx s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb h op ev D Root Hit U P Time Floor Order Before After(YVT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)Op Mh Eh H Arena Init Seed Target).
apply(YgcU s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Root Hit U P Time Floor Order Before After(YVT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)).
apply(YgcS s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev lower D Root Hit U P Time Floor Order Op Mh H Arena Init Ix).
apply(YgXw s bs pl rows n bo arr tx log buf address msg fence first lo h op ev Op H Arena Init Mh Before After Safe).
refine(YgRR s bs pl rows n bo arr tx log buf address msg fence first lo start h pre _ None ev root stack rec tail l kb Kind Origin H Exec Flow Before After M Buf Arena Ms N X(YVT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)Init Safe Seed _).
intros(_&_&GoodPre);exact(Missing GoodPre). }
destruct Live as(((Pres&Stack&_&Slot) & (_&a&b&New) & (IxPre&OrderPre&MarkPre) &Msg&High) &_).
pose proof(Ygby s pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo N X Hp Hi Ok High Keep Slot)as Up.
pose proof(reached_trans _ _ _ _ _ _ Hit Reach)as AtEn.
pose proof(reached_trans _ _ _ _ _ _ Root AtEn)as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ AtEn))as Clock.
assert(Aen:Y7 en).
{ refine(Ywj input ctxt s0 k lower en D U P Here _).
pose proof Clock as Low;rewrite Gen in Low;cbn[snd]in Low;pose proof(evaluate_clock _ _ _ _ Gen);lia. }
assert(Same:Yx en=Yx pre)by exact(eq_trans Data(eq_sym Eq)).
pose proof(Yey pre en ev rec Same Stack)as St.
pose proof(YT8 _ _ _ _ Up(YQo _ _ _(proj1(proj1(proj2 X)))))as Log.
assert(PreChain:YaI pre ev rec tail).
{ exact(conj(proj1(proj1 Stack))(conj(proj1(proj2(proj1 Stack))) (Y8V s pre ev rec tail root stack Chain N Up))). }
destruct LayoutPre as(ws&item&labels&Work&PW&Placed&Loc&Prefix&Gap0&Regions).
destruct(Y6i pre bs pl rows n bo arr tx log buf address msg fence first lo labels Regions(proj1 IxPre)OrderPre MarkPre)as(Tables&Journal).
pose proof(Y1z s h pre ev bs pl rows n bo arr tx log buf msg fence first Fr H Seed Target(conj Msg High)Pres)as Input.
assert(Rows:YA8 en).
{ refine(Y5j _ _ _ _ _ _ Exec Reach Eq Same Addresses _).
exact(YZ3 h pre u ev(Yax op)target bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Kind Mh Fr Eh PaidPath Tables Journal Input). }
pose proof(Yght pre en mid ev rec tail root stack Men Aen Same Fr Sep Stack PreChain N Log Rows Gen)as Entry.
pose proof(evaluate_invariants _ _ _ _ Exec)as(Dp&_&Bp&_).
pose proof(evaluate_invariants _ _ _ _ Gen)as(Dt&_&Bt&_).
assert(De:memaddrs en=memaddrs pre)by(now rewrite Dp,(proj2 Men),(proj2 Mh)).
assert(Be:be en=be pre)by(rewrite Bp;exact(reached_byte_order _ _ _ _ Reach)).
pose proof(YVB h pre u en ev(Yax op)target bs tx msg fence first Kind Mh Fr Eh PaidPath Eq Addresses Input)as Keys.
pose proof(proj1 Prefix)as PreCache.
destruct(Ylq pre ws bs item PreCache Placed)as(Bottom&Ceiling).
pose proof(YpV pre en ws item PreCache Same De Be)as(hp1&_&_&_&BaseWs&Name&_).
assert(BaseLow:sourceBase<=w2n bs)by lia.
destruct(YgxZ pre bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws sys input ctxt s0 k lower en mid ev rec tail root stack D U P Root AtEn Bottom Ceiling Work(proj1 Work)Name Same De Be Clock BaseLow Tables Journal Keys Entry Dt Bt)as(Ready&Band).
assert(PlacedMid:Ych mid ws bs).
{ apply(Yhn pre mid ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
intros q Low Top;apply Band;lia. }
assert(Initial:Yn4 s pre bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ intros w q list0 P0 G0 F0 C0;exact(conj(proj1(proj2 Ok)list0 F0)(proj2(proj2 Ok)w q kb C0)). }
pose proof(YgxR pre en mid ev rec tail root stack Men Aen Same Fr Sep Stack PreChain N Log Rows Gen)as Opened.
pose proof(YgxY pre bs pl rows n bo arr tx log s buf address lo kb msg fence first sys input ctxt s0 k lower en mid rec D U P Root AtEn Before After SP(YVT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)Initial Same De Be Clock BaseLow Tables Journal Keys Opened Dt Bt)as Last.
destruct(Y9A s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb(YVT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)Good E)as(w&q&list0&P0&G0&F0&C0).
destruct(Last w q list0 P0 G0 F0 C0)as(RowsMid&CacheMid).
destruct(live_cache_unique pre ws item w q PreCache(proj1(proj2(Initial w q list0 P0 G0 F0 C0))))as(-> & ->).
exists ws,item,list0;exact(conj Work(conj PW(conj PlacedMid(conj Loc(conj CacheMid(conj(proj1 G0)RowsMid)))))).
Qed.
End ScanPaidStoragePush.
End QbnV.
Module QbnW.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjC QC9 QBJ QgW QGC Q7r QbcD QQx Qbfz Qbfy QdU QbmZ QbmU QbYf QTq QC8 Qat QZ QT QU QkW Qan Qao Qah QaE Qgy Q4F QQ Qa9 QYh Qac Qai Qaq QJ QaW Qb0 Qab QY QN QG Qak.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Loss.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yw8 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvl s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvM s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkL bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem create_account_band ws input ctxt s0 k sys h ev rec lower kb a:let f0:=guestFn_op_create in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped h ->Yl h=Yl s ->YkL bs pl rows n bo arr tx log buf msg fence first s ->YcD bs tx msg fence first s ev ->YH ev ->w2n rec+104<=w2n ev ->YeN ev rec a ->forall site args x p ls rt val z,YN site(strlit "get_account")args ->reached(creation_prefix false)h site x ->Live ev rec a x ->Yj x ev 112=Yj s ev 112 ->QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->88<=w2n ws ->w2n ws+40<=w2n bs ->Ya5 start ws ->Yr1 x z ws bs.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Mh E Tables Loc Fr Gap Clear site args x p ls rt val z Here At LiveX Keep Enter Run Low End Work.
assert(Key:exists addr,Ya(set_locals ls(dec_clock x))(strlit "addr")addr/\Ycv bs tx msg fence first x addr).
{ pose proof(proj2(proj1(proj1 LiveX)))as Cell.
refine(YghI h x ev bs tx msg fence first site args p ls rt Mh(proj1(proj1(proj1 Cell)))At Here Enter _ _).
2:{ unfold Yj;rewrite(f_equal memory E:memory h=memory s);exact Keep. }
exact(Y1z s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc(proj2(proj2(proj2(proj1 LiveX)))) (proj1(proj1(proj1 LiveX)))). }
destruct Key as(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgZ Yjy _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YN]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(Ylz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
pose proof(YaP _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
destruct Le as((_&_& (Ix&_) &_) &_).
destruct Mode as[Mode|(Al&Wide&owns&R&Own)].
+assert(KeyArg:Yec en bs tx target).
{ destruct Mode as[Lo|Hi];[exact(YpH en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(Ygl en bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp&Kb).
exact(YgvQ input ctxt s0 k sys en z val lower ws bs pl rows n bo arr tx log builder msg fence first D Sys Path U P Run(N.le_trans _ _ _ Time T)Work Floor target Kp Kb Addr Low End(proj1(proj1 Ix))).
+assert(Held:Yci en bs tx msg fence first target).
{ exact(conj Al(conj Wide(ex_intro _ owns(conj(YhI x en bs tx msg fence first owns eq_refl R)Own)))). }
destruct(YlT en bs tx msg fence first target Held(proj2(proj2(proj1 Ix))))as(Kp&Kb).
exact(YgvX input ctxt s0 k lower sys en z ws bs pl rows n bo arr tx log builder msg fence first target val D M0 Sys Path U P Low End(proj1(proj1 Ix))Work Floor Kp Kb Addr Run(N.le_trans _ _ _ Time T)).
Qed.
End Loss.
End QbnW.
Module QbnX.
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
Import Ast.
Import QbdG QC9 QbdM QbnW QbdL Qbc7 QBJ QZZ Qbl2 QbeO QbdF QTd Qb8T Qbmu QbTl Qfk QbWZ Qbbt Q4j Qyx QbWm Q7r QQx Qbcw Qbcs QbgH Qbfz Qbfw QdU QGb QYz QbYn QLm Q8M Qbmt Qbn1 QbYf QbYg QTq QQh QC8 QbdV Qbdk QFh QRU Qat QZ QT Qag QkL QkW Qaw Qd3 QbZ Qd5 QvH Qan QaF QbL Qao QbR QaG QfE QbI Qah QyX QaE QaU Qn2 QfJ QbEz Qcm Q4F Qbm Qqf QdI Qmf QaN QQ QaI Qa9 QbF QfH Qac Qai Qb9 Qcp Qaq QJ Qab Qaj QY QlJ QN QG Qay Qae Qas Qad Qa6.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prefix.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Context(ev rec watch:word 64)(Level:w2n rec<=w2n watch).
Local Abbreviation Live:=(fun x=>Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch x/\record_words s x rec).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Floor:w2n YG<=w2n bs) (Before:w2n bs+80<=w2n log)(After:w2n log+YP<=w2n tx).
Context(start:S)(kb:word 64).
Hypothesis Layout:storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Local Abbreviation Has:=(fun x=>YsV start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Lemma Ygxf x z hp top:fresh_output x z hp top ->Has x ->Has z.
Proof.
intros Out(ws&item&labels&Work&PW&Placed&Loc&Cache&Gap0&Rows).
destruct(fresh_layout x z hp top bs pl rows n bo arr tx log buf msg fence first address lo labels ws item kb Out Floor(proj1 Work)Before After Rows Cache)as(NewRows&NewCache).
exists ws,item,labels;refine(conj Work(conj PW(conj _(conj Loc(conj NewCache(conj Gap0 NewRows)))))).
apply(Yhn x z ws bs item kb pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Cache Placed).
pose proof Cache as(_&_&_&q&_&_&_& (H&_&_&BT&TF&FM&MF&FH&_) &_).
pose proof(Yde x hp q(fresh_old _ _ _ _ Out)H)as Eq;subst q.
pose proof(proj1 Work);intros a L U;apply(fresh_low _ _ _ _ Out);lia.
Qed.
Theorem Ygxg h early second:mapped h ->YgaW s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second ->Y5X(creation_cut early second)h(fun x=> ((Ylk s x bs tx msg fence first ev rec watch/\ Has x/\YvM s bs pl rows n bo arr tx log buf address msg fence first lo ev x/\ YkL bs pl rows n bo arr tx log buf msg fence first x/\Ymi s x ev msg) /\ Yad x ev/\Y7 x) /\record_words s x rec).
Proof.
intros M Steps;apply(YgZk _ h _ M).
intros k size f args x hp en b ls rt val z Fill Visit(((W&Lx&Rest) &Bg) &Rx)H Max Room Mem Gl D B Key Enter Run.
assert(I:Live x)by exact(conj(conj(conj W Rest)Bg)Rx).
assert(Out:fresh_output x z hp(Yac hp size)).
{ refine(Steps k size f args x hp en b ls rt val z Fill(YgZZ early second _ _ _ _ Visit)I H Max(Room _)Mem Gl D B Key Enter Run).
destruct I as((_&_&q&fp&sp& (Q&_) &_&Bound&_) &_).
pose proof(Yde x hp q H Q)as ->;exact Bound. }
destruct(YgaV s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch Level Fr Gap Floor Before After start kb Layout x z hp _ Out I)as(((Wz&RestZ) &BgZ) &Rz).
exact(conj(conj(conj Wz(conj(Ygxf _ _ _ _ Out Lx)RestZ))BgZ)Rz).
Qed.
End Prefix.
Section ScanCreateStoragePrefix.
Section Loss.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yw8 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvl s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvM s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkL bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem Ygxh input ctxt s0 k sys d lower h pre early second r ev rec kb watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Yz d ->reached Yz d(Yh(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->Yl h=Yl s ->evaluate(Qbcs.creation_cut early second,h)=(r,pre) ->YaZ r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad s ev ->Y7 s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->YeN ev rec watch ->Ye3 ev rec watch ->cellP s ev rec watch(memory s watch) ->YsV start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ykx s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YcD bs tx msg fence first s ev ->Live ev rec watch pre/\record_words s pre rec/\ YsV start pre bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main Sys Dispatch Handler U P Time Floor Order H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell Layout Init Seed Target.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Md.
pose proof(path_mapped _ _ _ _ Md Handler)as Mh.
pose proof(reached_trans _ _ _ _ _ _ Dispatch Handler)as Handler0.
pose proof(reached_trans _ _ _ _ _ _ At Handler)as Hit.
assert(M:mapped s)by(change(mapped(Yl s));rewrite<-H;exact Mh).
assert(Out:YgaW s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second).
{ refine(Ygaa s h bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch second Mh _ Floor Ygaz Ygb1).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yab _ _ _ D);reflexivity. }
pose proof(YHM start d Yz M0 Base ltac:(vm_compute;reflexivity)At)as Scratch.
destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs&Cp).
pose proof(proj2(Yaj _ _ Cs Yz d _ h(proj1 Md)eq_refl Handler))as A.
pose proof(proj2(Yaj _ _ Cp Yz d _ h(proj1 Md)eq_refl Handler))as B.
unfold Yb5;rewrite A,B;exact Scratch.
}
pose proof(Ygxg s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch(proj1(proj2(proj2 Cls)))Fr Gap Floor Before After start kb(YVT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)h early second Mh Out)as Pair.
set(LayoutAt:=fun x=>YsV start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YH5 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(YH4 x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,Ypk x z ev ->(Links ev x/\Tables x/\Ymi s x ev msg) ->(Links ev z/\Tables z/\Ymi s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(YqY s x z ev msg Saved(YR1 x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yyh _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YzE x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
set(a:=watch)in*.
set(Extra:=fun x=>LayoutAt x/\Links ev x/\Tables x/\Ymi s x ev msg).
assert(Shift:forall x z,Ypk x z ev ->Extra x ->Extra z).
{ intros x z D0(Lx&T);exact(conj(Ygwh start x z bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory x z(proj1 D0))Lx)(Move x z D0 T)). }
enough(Result:((Ylk s pre bs tx msg fence first ev rec a/\Extra pre) /\Yad pre ev/\Y7 pre) /\record_words s pre rec).
{ destruct Result as(((W&Lp&Rest) &Bg) &R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
refine(YgZa s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h early second Mh _ Pair h r pre(reached_root _ _)_ Run Flow).
2:{
split.
2:{ intros i _;unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H) (conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split;[exact(YgwQ start s h bs pl rows n bo arr tx log buf address msg fence first lo kb Before After H Layout)|].
split.
2:{ split.
2:{ split;[unfold Yj|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yyh _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun key0 _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YC1 s h H));split;auto|].
exact(YPH s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
}
intros site f args Name Here x p ls rt v z Visit(((WaX&Lx0&Other) &BgX) &Rx)Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->LayoutAt z -> ((Ylk s z bs tx msg fence first ev rec a/\Extra z) /\Yad z ev/\Y7 z) /\record_words s z rec).
{ intros((W&T) &Bg)R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
assert(Lift:exists q,reached(creation_prefix second)h q x/\YN q f args).
{ destruct early;[exact(YgZ YNb _ _ _ _ _ _ _ _(reached_root _ _)Visit Here)|exists site;auto]. }
clear Visit Here;destruct Lift as(site0&Visit&Here);clear site;rename site0 into site.
destruct Name as[Ex|OtherName].
2:{ destruct OtherName as[-> ->].
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeV(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(YjZ(p,set_locals ls(dec_clock x))(proj1 Mx)(Ysq x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(Ygdh s bs pl rows n bo arr tx log buf address msg fence first lo start h x ev rec site args(proj1 M0)Hit Mh H Before After Buffer Arena Fr Gap Stack Init Seed Visit Here)as Keep.
destruct(YghJ s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h ev rec lower kb a D Sys Handler0 U P Time Floor Order Before After(YVT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)Mh H Seed Target Fr Gap Cls site args x p ls rt val z Here Visit I0 Keep Enter Body)as(Lz&W&_).
apply Join;[exact Lz|exact(Yq7 s x z rec Rx W)|].
destruct Lx0 as(ws&item&items&Work&PW&Placed&Loc&Cx&_).
destruct(Ylq x ws bs item(proj1 Cx)Placed)as(Low&End).
pose proof Layout as(w&q&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof I0 as((_& ((_&CC) &_) &_) &_).
pose proof Lz as((_& ((Rz&Cz) &_) &_) &_).
destruct(live_cache_unique x ws item w q(proj1 Cx)(proj1(CC w q kb Cache)))as(-> & ->).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj Loc(conj(Cz ws item kb Cache)(conj Gap0(Rz rows0 Alive))))))).
apply(Yhn x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
pose proof(create_account_band s bs pl rows n bo arr tx log buf address msg fence first lo ws input ctxt s0 k sys h ev rec lower kb a D Sys Handler0 U P Time Floor Order Before After(YVT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)Mh H Seed Target Fr Gap Cls site args x p ls rt val z Here Visit I0 Keep Enter Body Low End Work)as Band.
intros q0 Low0 High0;apply Band;lia. }
subst f.
{ destruct(YgZ Yjy _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ exact(Ygwi start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2 Lx)CellX Lx0). }
2:{ exact(Yq7 s x z rec Rx(Y57 start x z site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(YYP start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y5W _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(YqY s x z ev msg Saved(conj Low High))).
- exact(proj2(YGx start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
Qed.
End Loss.
End ScanCreateStoragePrefix.
Section ScanCreateStorageSetup.
Section Setup.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yw8 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvl s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvM s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkL bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem Ygxi input ctxt s0 k sys d lower h pre second r ev rec kb tail root stack l hp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Yz d ->reached Yz d(Yh(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->Yl h=Yl s ->evaluate(creation_prefix second,h)=(r,pre) ->YaZ r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad s ev ->Y7 s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->YaI s ev rec tail ->Yn s hp ->w2n hp<=scratchStart ->YsV start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ykx s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YeW bs tx msg fence first s ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\YBJ s pre ev rec/\ YeW bs tx msg fence first pre/\ YsV start pre bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main Sys Dispatch LocalHit U P Time Sponge Order H Exec Flow Before After Buf Arena Fr Gap St Nest Xs Chain Hp Hi LayoutTick Init Seed Old.
pose proof(proj1 Old ev(proj1 Chain))as Target.
destruct Init as(a0&b0&Linked).
pose proof(ex_intro _ a0(ex_intro _ b0 Linked):Ykx s bs pl rows n bo arr tx log builder msg fence first ev)as Init.
assert(Every:forall rec' watch,w2n rec'+104<=w2n ev ->YeN ev rec' watch ->Ye3 ev rec' watch ->cellP s ev rec' watch(memory s watch) ->Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ev rec' watch pre/\ QGb.record_words s pre rec' /\YsV start pre bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ intros rec' watch Gap' Cls Hand Cell.
exact(Ygxh s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys d lower h pre false second r ev rec' kb watch D Sys Dispatch LocalHit U P Time Sponge Order H Exec Flow Before After Buf Arena Fr Gap' (proj1 Cell)Cls Hand Cell LayoutTick Init Seed Target). }
destruct(YkJ s ev rec 112 Fr Gap(proj1 Xs)eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Cls:YeN ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply Qa6.Ydy in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
pose proof(Every rec _ Gap Cls Hand Cell)as(LivePre&Keep&LayoutPre).
pose proof LivePre as(((Pres&Stack&_&Slot) & (Data&a&b&New) & (IxPre&OrderPre&Marks) &Msg&High) &_).
assert(Ok:YD2 s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ split;[|exact Data].
intros rec' watch _ Gap' Cls' Hand' Cell';exact(proj1(proj1(proj1(Every rec' watch Gap' Cls' Hand' Cell')))). }
pose proof(Ygby s pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo Nest Xs Hp Hi Ok High Keep Slot)as Up.
assert(Handles:forall i,List.In i[32;152;160] ->Yj pre msg i=Yj s msg i).
{ intros i[<-|I];[exact Msg|].
refine(YXd s pre ev msg(proj2(proj2 Linked)) (proj2(proj2 New))_ i ltac:(cbn in I;lia)).
intros j J;exact(proj2(proj2(proj2 Up))j ltac:(cbn;lia)). }
refine(conj LivePre(conj Keep(conj Up(conj _ LayoutPre)))).
refine(YghA s pre ev rec tail root stack bs tx msg fence first Chain Nest(proj1(proj2(proj1(proj2 Xs)))) (proj1 Stack)_(Y4g _ _ _ _ _ _ _ Pres)Handles(fun i I=>Keep i ltac:(lia))Slot(fun _=>Marks)Old).
intros q([(i&Small& ->)|Above] &Ne);[|exact(High q Above)].
apply Keep;lia.
Qed.
End Setup.
End ScanCreateStorageSetup.
Section ScanCreateStorageDispatch.
Definition Ygxj(start s t:S)op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=let Q:=fun x=>YsV start x bs pl rows n bo arr tx log buf address msg fence first lo kb in forall second h y r ev rec pre u ls rt mid o,let en:=set_locals ls(dec_clock u)in Yh(Yax op)=creation_body second ->reached Yz s(creation_body second)h ->Yl h=Yl s ->evaluate(creation_body second,h)=(r,y) ->Yah r -> (forall v,r=Some(panSem.Return v) ->Yl t=Yl y) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YaB s ev rec ->YcD bs tx msg fence first s ev ->Ypu s ev rec -> (exists tail root stack,YaI s ev rec tail/\nested_frames root stack((ev,rec)::tail)) -> (forall prior,evaluate(creation_cut true second,h)=(None,prior) ->Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w prior) ->evaluate(creation_prefix second,h)=(None,pre) ->Yl pre=Yl en ->caller_path Yjy(YDi second)u(creation_body second)h ->QJ.entry_call u(strlit "generic_create")(creation_args second)YbT ls rt ->reached(creation_body second)h YbT en ->Y21 u en mid y r ->Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->YBJ s pre ev rec ->YeW bs tx msg fence first pre ->Q pre ->evaluate(YbT,en)=(o,mid) -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YgiH en mid ev bs tx msg fence first o ->Q y/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycp y).
Theorem Ygxk op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yve start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->(op=240 \/op=245) ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->Yr6 msg tx s ->YeW bs tx msg fence first s ->YsV start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfW s bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n pl ->Ygxj start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->YsV start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_&Fields)Old Layout Good SP Next.
pose proof Old as(Target0&Marks&_).
destruct(YgwY start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf&Chain).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof Joint as Joint0;destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YE in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(YfN input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Site))as Ms.
refine(Ygwm start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb Ms Before After ltac:(tauto)Fetch Call _).
intros h y r LocalHit H Run Fl End.
assert(K:exists second,Yh(Yax op)=creation_body second)by(destruct Op as[->| ->];[exists false|exists true];reflexivity).
destruct K as(second&K);rewrite K in LocalHit,Run.
pose proof(ex_intro _ aa(ex_intro _ ak L):Ykx s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):YkL bs pl rows n bo arr tx log buf msg fence first s)as Seed.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Ms).
pose proof(Ygxi s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys s lower h)as Setup.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Fl]. }
destruct(YRe h y second r Mh Shape Run)as[(ex&Early)|(pre&u&ls&rt&mid&Exec&Data&Path0&Enter&At0&Out)].
{ destruct(Setup y second _ ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Early eq_refl Before After Buf Arena Fr Sep(proj1 X)N X Chain Hp Hi Layout Init Seed Old)as((((_&St&_) &_) &_) &_&_&_&Y).
split;[exact Y|intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St))))]. }
destruct(Setup pre second None ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Exec Logic.I Before After Buf Arena Fr Sep(proj1 X)N X Chain Hp Hi Layout Init Seed Old)as(Live&Keep&Up&Read&LP).
pose proof(proj1(proj2(proj1(proj1 Live))))as St.
pose proof(proj1 St)as(Ev&_&Emp&_).
set(en:=set_locals ls(dec_clock u))in*.
destruct(YAr _ _ _ _ _ Path0)as(z&Ze&Eq).
change(evaluate(creation_prefix second,h)=(None,z))in Ze;rewrite Exec in Ze;injection Ze as<-.
change(Yl pre=Yl en)in Eq.
pose proof(path_mapped _ _ _ _ Mh At0)as Me.
pose proof(Yn6 bs tx msg fence first pre en(eq_sym Eq)Read)as Le.
assert(A:YE en ev)by(unfold YE;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:empty_word en)by(unfold empty_word;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(YbT,en)=(o,mid) /\ ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\ (forall ex,o=Some(Exception(strlit "EvmErr")ex) ->Yl y=Yl mid))as(o&Body&Flow&Throw).
{ destruct(YgXa en mid o Me Flow Body)as[(Back&ex&Fail)|Sender].
- pose proof(eq_trans(Throw ex Fail)(eq_trans Back(eq_sym Eq)))as Y.
split;[exact(YgwQ start pre y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Y LP)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(YiC pre y ev rec(f_equal(@Yx _)Y)(proj1 St))))).
- assert(Early:forall prior,evaluate(creation_cut true second,h)=(None,prior) ->Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w prior).
{ intros prior Cut.
destruct(YkJ s ev rec 112 Fr Sep(proj1 X)eq_refl)as(Slot&Hand&Unt&Lev&Cell).
assert(Cls:YeN ev rec(ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qa6.Ydy in Equal;change(dimword 64)with 18446744073709551616 in*;lia. }
exact(proj1(Ygxh s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys s lower h prior true second None ev rec kb(ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Cut Logic.I Before After Buf Arena Fr Sep(proj1 X)Cls Hand Cell Layout Init Seed(Target0 ev E))). }
refine(Next second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep(proj1 X) (Target0 ev E) (YQo _ _ _(proj1(proj1(proj2 X)))) (ex_intro _ tail(ex_intro _ root(ex_intro _ stack(conj Chain N))))Early Exec Eq Path0 Enter At0 Out Live Keep Up Read LP Body Flow _).
change(w2n hp<=scratchStart)in Hi.
exact(YgiI en mid ev msg bs tx fence first o Me Fr A B(proj1 Le ev A)ltac:(lia)Flow Sender). }
destruct Out as[(ex& -> &Body&Back)|(v&w&Body&_)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.
End ScanCreateStorageDispatch.
End QbnX.
Module QbnY.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaD QbfA Qbbv QAB QLm Qa2 Qsp QbZ Qao QaM QbDu QQ QfH Quz QN QbDz.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example collision_shape:nonce_tail true=Seq(Yvj 184 "create_gas")(Seq Yqy YJ0).
Proof. reflexivity. Qed.
Local Example credit_safe:evm_free YeV Yqy=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ygxl(s t:S)ev rec r:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec -> ((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->evaluate(nonce_tail true,s)=(r,t) ->refund_path s t.
Proof.
intros M Fr Gap St Flow Run;rewrite collision_shape in Run.
assert(Split:exists u v,evaluate(Yvj 184 "create_gas",s)=(None,u) /\ evaluate(Yqy,u)=(None,v) /\evaluate(YJ0,v)=(r,t)).
{ destruct Flow as[(v& ->)|(ex& ->)].
- destruct(YaE(Yvj 184 "create_gas")_ _ _ _ eq_refl Run)as(u&A&Rest).
destruct(YaE Yqy _ _ _ _ eq_refl Rest)as(w&B&C);exists u,w;auto.
- destruct(YGH(Yvj 184 "create_gas")_ s t ex(proj1 M)eq_refl Run)as(u&A&Rest).
destruct(YGH _ _ u t ex(proj1(YI _ _ _ _ A M))credit_safe Rest)as(w&B&C);exists u,w;auto. }
destruct Split as(u&v&A&B&C).
pose proof(YI _ _ _ _ A M)as Mu.
pose proof(YgfX s u ev rec Fr Gap St A)as X.
pose proof(YgWp ev rec Fr Gap u v Mu(proj1(proj1 X))B)as Y.
refine(refund_trans s u t _(refund_trans u v t _ _)).
- refine(refund_scratch _ s u _ A _(proj2(proj2(proj2(proj2(proj2(proj2 X))))))).
intros;rewrite(proj2(Ybl _ _ _ _ A));reflexivity.
- refine(refund_scratch _ u v _ B _(proj2(proj2(proj2(proj2(proj2(proj2 Y))))))).
intros k _;exact(YbP k _(YbL k 3)(Yqy)ltac:(vm_compute;reflexivity)u v None(proj1 Mu)B).
- refine(refund_stack _ v t ev rec 2 r reject_push_effect(YI _ _ _ _ B Mu)Fr(proj1(proj1(proj1 Y)))C _).
destruct Flow as[(val& ->)|(ex& ->)];[exact I|reflexivity].
Qed.
End QbnY.
Module QbnZ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QeR QbcB QY8 Qbcv QZZ Qbbv QLm QfK QkL QbZ Qao QGa Qbm QQ Qfd Qab QN.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Ygxm(s t:S)ev rec r:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec -> ((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->evaluate(after_sender,s)=(r,t) -> (YwK ev rec s t/\refund_path s t) \/YgXn s t r.
Proof.
intros M Fr Gap St Flow Run.
destruct(YgXo _ _ _ M Flow Run)as[(u&last&Eq&Rej&Exit)|Warm];[left|now right].
assert(Mu:mapped u)by(unfold mapped;rewrite(f_equal code Eq:code u=code s), (f_equal(@memaddrs 64 _)Eq:memaddrs u=memaddrs s);exact M).
pose proof(YKZ ev rec s u Eq St)as A.
assert(Check:Yel(effect_function YcP 1)YfXf=true)by(vm_compute;reflexivity).
assert(Fl:YaZ r)by(destruct Flow as[(v& ->)|(v& ->)];[exact I|reflexivity]).
pose proof(YgWm ev rec Fr Gap _ u last 1 _ Check Mu(proj1(proj1 A))Rej Fl)as B.
split.
- exact(Yxp ev rec s u t A(Yxp ev rec u last t B(YKZ ev rec last t Exit(proj1(proj1 B))))).
- exact(refund_trans s u t(YC1 s u Eq) (refund_trans u last t(refund_stack _ u last ev rec 1 _ Check Mu Fr(proj1(proj1(proj1 A)))Rej Fl) (YC1 last t Exit))).
Qed.
Lemma Ygxn(u en mid t post last:S)ev rec r:mapped en ->YH ev ->w2n rec+104<=w2n ev ->YaZ r ->Y21 u en mid t r ->Yl mid=Yl last ->YwK ev rec post last ->refund_path post last ->YaB t ev rec/\refund_path post t.
Proof.
intros M Fr Gap Flow Out E A Path.
split;[exact(proj1(proj1(YgZi u en mid t post last ev rec r M Fr Gap Flow Out E A)))|].
refine(refund_trans post last t Path _).
destruct Out as[(ex&_&Run&Exit)|(val&w&Run&Tail&Exit)].
- exact(YC1 last t(eq_trans Exit E)).
- set(v:=set_var(strlit "started")val(set_locals(locals u)mid))in*.
pose proof(YKZ ev rec last v E(proj1(proj1 A)))as B.
assert(Mv:mapped v)by exact(YI _ _ _ _ Run M).
exact(refund_trans last v t(YC1 last v E) (refund_trans v w t(refund_stack _ v w ev rec 1 _ started_tail_checked Mv Fr(proj1(proj1(proj1 B)))Tail Flow) (YC1 w t Exit))).
Qed.
End QbnZ.
Module Qbna.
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
Import Qbf QC9 QbaH Q7r QbcD QbmZ QbmU QC8 Qat QT QU Qan Qao Qah QaE QQ Qa9 Qac Qai QJ QaW Qb0 Qaj QY QnA QaQ QN QG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Theorem Ygxo ws input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let C:=Yfy o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_is_account_alive)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->YeN ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yal bs tx ->Ya en(strlit "addr")target ->aligned 3 target ->let Held:=fun st:state 64 HostMemory.HostMemory=>exists owns,YZ st bs tx msg fence first owns/\owns target 24 in 88<=w2n ws ->w2n ws+40<=w2n bs ->Ya5 start ws ->Held en ->C en ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->Yr1 en z ws bs.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held Low End Work(owns&R&Own)Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)by(intros x y;exact(Ylz o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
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
pose proof(Move en x eq_refl eq_refl eq_refl Live)as Lx.
pose proof Lx as((_&_& ((Ix&_) &_) &_) &_).
pose proof(proj2(proj2 Ix))as Read.
assert(Rx:YZ x bs tx msg fence first owns)by(exact(Yjg en x _ _ _ _ _ _ R eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))).
destruct(YWf x bs tx msg fence first target(ex_intro _ owns(conj Rx Own))Al Read)as(Tk&Bk).
pose proof(YaP _ _ _ _ At)as T;rewrite B in T;cbn[snd]in T.
pose proof(proj2(optional_band input ctxt s0 k sys x y _ lower ws bs pl rows n bo arr tx log builder msg fence first D Sys At U P B(N.le_trans _ _ _ Time T)Work Sponge target Tk Bk eq_refl Low End(proj1 Ix)))as Keep.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YI _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdA _(Yb2 12)_ Check u last _(proj1 My)Rest)as Data.
intros q Lo Hi;transitivity(memory y q);[exact(f_equal(fun m=>m q)(f_equal fst Data))|exact(Keep q Lo Hi)].
Qed.
End Qbna.
Module Qbnb.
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
Import alignment.
Import QjC QC9 QbcE Qbdr QbcB QbcU QHE QY8 QbcA QVL QgW QJb Qbbv Qfk Qbbt Qyx QGC Q7r QbcD QbgN QdU QGb QLm QbcS Qbna QbmZ Qbmt Qbn1 QbmU QFh Qat QZ QT QU QkL Qfb QbZ Qan Qao Qah Q6L QaE Qgy QaY QQ Qa9 Qi0 QYh Qac Qai QJ QaW Qab Qaj Qbv Qae0 QY QnA QaQ QN QG Qa6.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section ScanCreationSenderStorage.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem Ygxp input ctxt s0 k sys lower kb ev rec pre en x ls z val target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let a:=(ev+n2w 112)%w in let g:=set_locals ls(dec_clock x)in reached QG.entry_call start main sys ->reached main sys YbT en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YsV start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yl pre=Yl en ->Live ev rec a pre ->YJE en x ev ->reached YbT en(Yh guestFn_get_account)g ->Ya g(strlit "addr")target ->Ycv bs tx msg fence first en target ->evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->YsV start pre bs pl rows n bo arr tx log buf address msg fence first lo kb ->let post:=set_var(strlit "sender")val(set_locals(locals x)z)in YsV start post bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main a g Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run LayoutX post.
pose proof(proj1(YgiW s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec pre en x ls z val target D Sys Site U P Time Floor Order Before After(YVT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)Fr Gap Stack E L ClearStep Visit Addr Mode Run))as((_& ((Rz&Cz) &_) &_) &_).
destruct(YkJ s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Clear:YeN ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.Ydy in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Frame:YJE pre x ev).
{ destruct ClearStep as(G&Dom&Byte&Words).
unfold YJE;rewrite(f_equal globals E:globals pre=globals en),(f_equal(@memaddrs 64 _)E:memaddrs pre=memaddrs en), (f_equal(@be 64 _)E:be pre=be en),(f_equal memory E:memory pre=memory en);auto. }
destruct(YgcM s bs pl rows n bo arr tx log buf address msg fence first lo ev rec pre x Fr Gap Before After Frame L)as(Lx&Wx).
pose proof(Ylz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g Fr Gap Clear Before After eq_refl eq_refl eq_refl Lx)as Le.
destruct LayoutX as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Ylq pre ws bs item(proj1 Cx)Placed)as(Low&End).
pose proof Layout as(w&q&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof L as((_& ((_&C) &_) &_) &_).
destruct(live_cache_unique pre ws item w q(proj1 Cx)(proj1(C w q kb Cache)))as(-> & ->).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cz ws item kb Cache)(conj Gap0(Rz rows0 Alive))))))).
apply(Yhn pre post ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(YaP _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
destruct Le as((_&_& (Ix&_) &_) &_).
assert(High:w2n bs<=scratchStart).
{ destruct(proj1(proj1 Ix))as(hp&_&_&_&_&_&Hi&BT&TF&FM&MF&FH&_).
change(w2n hp<=scratchStart)in Hi;lia. }
enough(Band:Yr1 g z ws bs).
{ intros q0 Low0 High0;change(memory z q0=memory pre q0).
rewrite(Band q0 ltac:(lia)High0).
apply(proj2(proj2(proj2 Frame)));intros i I;apply YqX;[exact Fr|cbn in I;lia|lia]. }
destruct Mode as[Mode|Mode].
+assert(KeyArg:Yec g bs tx target).
{ destruct Mode as[Lo|Hi];[exact(YpH g bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(Ygl g bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp&Kb).
exact(YgvQ input ctxt s0 k sys g z val lower ws bs pl rows n bo arr tx log builder msg fence first D Sys Path U P Run(N.le_trans _ _ _ Time T)Work Floor target Kp Kb Addr Low End(proj1(proj1 Ix))).
+assert(Key:Yci g bs tx msg fence first target).
{ refine(Ycf en g _ _ _ _ _ _ _ Mode).
intros owns R.
refine(Yjg en g _ _ _ _ _ _ R(proj1(proj2 ClearStep)) (proj1(proj2(proj2 ClearStep)))_ _).
- intros key _;rewrite<-(proj1 ClearStep);reflexivity.
- intros q B;apply(proj2(proj2(proj2 ClearStep)));intros i I;apply YqX;[exact Fr|cbn in I;lia|lia]. }
destruct(YlT g bs tx msg fence first target Key(proj2(proj2(proj1 Ix))))as(Kp&Kb).
exact(YgvX input ctxt s0 k lower sys g z ws bs pl rows n bo arr tx log builder msg fence first target val D M0 Sys Path U P Low End(proj1(proj1 Ix))Work Floor Kp Kb Addr Run(N.le_trans _ _ _ Time T)).
Qed.
End Loss.
End ScanCreationSenderStorage.
Section ScanCreationWarmStorage.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem Ygxq(start x t:S)ev rec ca kb:let a:=(ev+n2w 112)%w in mapped x ->YH ev ->w2n rec+104<=w2n ev ->YeN ev rec a ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya x(strlit "contract_address")ca ->YxS x(Y8(memory x)ev 168)ca ->Live ev rec a x ->evaluate(Yuy,x)=(None,t) ->YsV start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YsV start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros a M Fr Gap Cls Before After Key Safe((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga)Write Layout.
destruct(YkJ x ev rec 112 Fr Gap(proj1(proj2 Wa))eq_refl)as(_&_&_&_&Cell).
unfold Yuy in Write;rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write.
destruct(extra.OPT_MMAP _ _)as[ws|]eqn:Args in Write;[|discriminate Write].
destruct(lookup_code _ _ _)as[[p[l sh]]|]eqn:Look in Write;[|discriminate Write].
destruct(clock x=?0)eqn:Clk in Write;[discriminate Write|apply N.eqb_neq in Clk].
rewrite fix_clock_evaluate in Write.
assert(Enter:QJ.entry_call x(strlit "warm_address")YoW p l sh)by(exists ws;auto).
destruct(evaluate(p,_))as[[res|]z]eqn:Body in Write;[destruct res as[| | | |val|tag ex|evt]|];try discriminate Write.
destruct(negb _)in Write;[discriminate Write|].
injection Write as<-.
assert(Arg:Ya(set_locals l(dec_clock x))(strlit "addr")ca).
{ cbn[YoW extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-;reflexivity|discriminate Look]. }
exact(YgwQ start z(set_locals(locals x)z)bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl(Ygwj start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a YoW p l sh _ M Fr Gap Cls Before After Lx Bf Ga Cell Enter Body I(ex_intro _ ca(conj Arg Safe))Layout)).
Qed.
Definition Ygxr(start:S)kb(post last:S)ev rec ca o:Prop:=exists u w final,reached after_sender post Yhq u/\Yl u=Yl post/\ evaluate(Yuy,u)=(None,w) /\reached after_sender post YgXy w/\ Ya w(strlit "contract_address")ca/\Live ev rec(ev+n2w 112)%w w/\ YsV start w bs pl rows n bo arr tx log buf address msg fence first lo kb/\ record_words post w rec/\(forall q,scratchStart<=w2n q ->memory w q=memory post q) /\ (exists owns,YZ w bs tx msg fence first owns/\owns ca 24) /\ evaluate(YgXy,w)=(o,final) /\Yl last=Yl final.
Theorem Ygxs(start:S)kb(post last:S)ev rec ca o:mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya post(strlit "contract_address")ca ->YxS post(Y8(memory post)ev 168)ca ->Live ev rec(ev+n2w 112)%w post -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) -> (exists owns,YZ post bs tx msg fence first owns/\owns ca 24) ->YsV start post bs pl rows n bo arr tx log buf address msg fence first lo kb ->YgXn post last o ->Ygxr start kb post last ev rec ca o.
Proof.
intros M Fr Gap St Before After Key Safe L Flow Own Layout Warm.
destruct(YgY2 s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o M Fr Gap St Before After Key Safe L Flow Own Warm)as(u&w&final&At&Eq&Call&Site&Kw&Lw&Rest).
exists u,w,final;refine(conj At(conj Eq(conj Call(conj Site(conj Kw(conj Lw(conj _ Rest))))))).
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(YkJ s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:YeN ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa6.Ydy in E;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(KeyU:Ya u(strlit "contract_address")ca)by(unfold Ya in Kw;rewrite(Yh8 _ _ _ _ Call)in Kw;exact Kw).
assert(SafeU:YxS u(Y8(memory u)ev 168)ca).
{ change(YxS(Yl u)(Y8(memory(Yl u))ev 168)ca);rewrite Eq;exact Safe. }
pose proof(Ylz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ post u Fr Gap Cls Before After(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)L)as Lu.
exact(Ygxq start u w ev rec ca kb Mu Fr Gap Cls Before After KeyU SafeU Lu Call(YgwQ start post u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)).
Qed.
End Loss.
End ScanCreationWarmStorage.
Section ScanCreationAliveStorage.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition Ygxt(start:S)kb(post last:S)ev rec ca o:Prop:=exists v final,reached after_sender post YUQ v/\Ya v(strlit "contract_address")ca/\ Live ev rec(ev+n2w 112)%w v/\ YsV start v bs pl rows n bo arr tx log buf address msg fence first lo kb/\ (forall q,w2n rec<=w2n q ->memory v q=memory post q) /\ (exists owns,YZ v bs tx msg fence first owns/\owns ca 24) /\ evaluate(YUQ,v)=(o,final) /\Yl last=Yl final.
Theorem Ygxu input ctxt s0 k sys lower kb post last ev rec ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys after_sender post ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YsV start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->aligned 3 ca -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->Ygxr s bs pl rows n bo arr tx log buf address msg fence first lo start kb post last ev rec ca o ->Ygxt start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow(u&w&fin&_&_&_&At&Key&L&LayoutX&_&High& (owns&R&Own) &Run&Exit).
destruct(YgY4 w fin o ca(path_mapped _ _ _ _ M At)Key Flow Run)as(ls&z&val&final&Visit&Addr&Read&Tail&Arg&Eval&End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "alive")val(set_locals(locals w)z)).
destruct(YkJ s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:YeN ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa6.Ydy in E;change(dimword 64)with 18446744073709551616 in*;lia. }
pose proof(Ylz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(YgYP input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls(YVT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)Order Addr Al(ex_intro _ owns(conj(YhI w en bs tx msg fence first owns eq_refl R)Own))Le Read)as((more&Rz&Oz) &Lz&Keep).
exists v,final;refine(conj(reached_trans _ _ _ _ _ _ At Tail)(conj Arg(conj _(conj _(conj _(conj _(conj Eval(eq_trans Exit End)))))))).
- exact(Ylz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ z v Fr Gap Cls Before After eq_refl eq_refl eq_refl Lz).
- destruct LayoutX as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Ylq w ws bs item(proj1 Cx)Placed)as(Low&Top).
pose proof Layout as(w0&q&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof L as((_& ((_&C) &_) &_) &_).
destruct(live_cache_unique w ws item w0 q(proj1 Cx)(proj1(C w0 q kb Cache)))as(-> & ->).
assert(Band:Yr1 en z ws bs).
{ exact(Ygxo ws input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls(YVT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)Order Addr Al Low Top Work(ex_intro _ owns(conj(YhI w en bs tx msg fence first owns eq_refl R)Own))Le Read). }
change(YsV start v bs pl rows n bo arr tx log buf address msg fence first lo kb).
pose proof(Ylz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ z v Fr Gap Cls Before After eq_refl eq_refl eq_refl Lz)as((_& ((Rv&Cv) &_) &_) &_).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cv ws item kb Cache)(conj Gap0(Rv rows0 Alive))))))).
apply(Yhn w v ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
intros q0 Low0 High0;exact(Band q0 ltac:(lia)High0).
- intros q Q;exact(eq_trans(Keep q Q)(High q(N.le_trans _ _ _(YcS s ev rec St)Q))).
- exists more;exact(conj(YhI z v bs tx msg fence first more eq_refl Rz)Oz).
Qed.
End Loss.
End ScanCreationAliveStorage.
Section ScanCreationDeployStorage.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma Ygxv x z ev:YH ev ->gas_step x z ev ->refund_path x z.
Proof.
intros Fr(G&D&B&W).
refine(refund_memory x z(conj G(conj D(conj B _)))).
intros a A;apply W;intros i I;apply YqX;[exact Fr|cbn in I;lia|lia].
Qed.
Definition Ygxw(start:S)kb(post last:S)ev rec ca o:Prop:=exists v final,reached after_sender post YG7 v/\Ya v(strlit "contract_address")ca/\ Live ev rec(ev+n2w 112)%w v/\YsV start v bs pl rows n bo arr tx log buf address msg fence first lo kb/\ (forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj v ev i=Yj post ev i) /\ (exists owns,YZ v bs tx msg fence first owns/\owns ca 24) /\ evaluate(YG7,v)=(o,final) /\Yl last=Yl final.
Theorem Ygxx start kb post last ev rec ca o:mapped post ->YH ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->Ygxt s bs pl rows n bo arr tx log buf address msg fence first lo start kb post last ev rec ca o -> (exists v,Live ev rec(ev+n2w 112)%w v/\YsV start v bs pl rows n bo arr tx log buf address msg fence first lo kb/\(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj v ev i=Yj post ev i) /\YwK ev rec v last/\refund_path v last) \/Ygxw start kb post last ev rec ca o.
Proof.
intros M Fr Gap Before After F(v&final&At&Key&L&Lv&High& (owns&R&Own) &Run&Exit).
pose proof(proj1(proj2(proj1(proj1 L))))as St.
assert(Self:gas_step v v ev)by(repeat split;intros;reflexivity).
destruct(YgYf ev v v final o(path_mapped _ _ _ _ M At)(proj1(proj1 St)) (reached_root _ _)Self(fun _ _=>eq_refl)F Run)as[(G&D&B&W)|(u&stop&Site&Move&Loc&Tail&End)].
- left;exists v.
destruct(YSx post v v ev rec Fr Gap High Self)as(Rec&Fields).
refine(conj L(conj Lv(conj Rec(conj Fields _)))).
assert(Back:YwK ev rec v final).
{ refine(YgWn ev rec Fr Gap v final G D B _ St).
intros a Away;apply W;intros i I;apply Away;cbn[Ykb List.In]in*;tauto. }
split;[|exact(refund_trans v final last(Ygxv v final ev Fr(conj G(conj D(conj B W))))(YC1 final last Exit))].
exact(Yxp ev rec v final last Back(YKZ ev rec final last Exit(proj1(proj1 Back)))).
- right;exists u,stop.
destruct(YgYT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec v u Fr Gap Before After Move L)as(Lu&_&Hold).
destruct(YSx post v u ev rec Fr Gap High Move)as(Rec&Fields).
pose proof(Ygwh start v u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(Ygxv v u ev Fr Move)Lv)as StoredU.
refine(conj(reached_trans _ _ _ _ _ _ At Site)(conj _(conj Lu(conj StoredU(conj Rec(conj Fields(conj _(conj Tail(eq_trans Exit End))))))))).
+unfold Ya;rewrite Loc by(left;reflexivity);exact Key.
+exists owns;exact(conj(Hold owns R)Own).
Qed.
End Loss.
End ScanCreationDeployStorage.
End Qbnb.
Module Qbnc.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaC Qjn QC9 Qbcd Qfk Q7r Qbcl QbmU QC8 Qbck QFh Qat QT QU Qan Qao QaE Qm0 QQ Qai QJ QaW QnN QY QaL QN Qar QkG QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Theorem Ygxy ws item input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let C:=Yfy o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_ws_storage_root_of)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->YeN ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->YbQ o ws item kb bs pl rows n bo arr tx log builder msg fence first ->C en ->evaluate(Yh guestFn_ws_storage_root_of,en)=(Some(panSem.Return ret),z) ->Yr1 en z ws bs.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Source(((Regions&Cell) & ((Rows&Cache) &Links) &Tables&Target) &Buf&Ga)Run.
destruct Layout as(w&q&items&Work&_&Placed&_&Original&_).
destruct(live_cache_unique o ws item w q(proj1 Source)(proj1 Original))as(-> & ->).
pose proof(Ylq o ws bs item(proj1 Original)Placed)as(_&Bound).
assert(Floor:w2n ws<=w2n bs)by lia.
destruct Work as(Front&_&_&nib&Nib&Below).
pose proof(eq_trans(Yj3 input ctxt s0 k sys _ en D Sys Visit)Nib)as Now.
pose proof(YaP _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
destruct(Yfo en ev rec(proj1 Cell))as(sp&Sp&Low&Cap).
pose proof(proj1(proj1(proj1 Tables)))as(hp&_&_&_&H&Al&Lim&Bt&Tf&Fm&Mf&Fh&_).
destruct(YgZJ input ctxt s0 k en z lower ws hp nib sp rec ret D(reached_trans _ _ _ _ _ _ Sys Visit)U P ltac:(lia)H Al ltac:(lia)Front Now Below Run Low Cap Sp)as(stop&Out).
intros q L T;apply(window_low _ _ _ _ _ _ Out);[exact L|lia].
Qed.
Theorem Ygxz ws(s t:state 64 HostMemory.HostMemory)key ret bs pl rows n bo arr tx log builder msg fence first:mapped s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Yfr s bs 72 20 key ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->88<=w2n ws ->w2n ws+40<=w2n bs ->Yr1 s t ws bs.
Proof.
intros M RM Q A Run Low End.
pose(O:=fun b len=>YS bs pl rows n bo arr tx log builder fence first b len \/ (b=ws/\len=40)).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(WsR:O ws 40)by(right;split;reflexivity).
pose proof(band_owns s ws bs pl rows n bo arr tx log builder msg fence first Low End RM)as Tables.
pose proof(proj2(YgYy s t key ret bs pl rows n bo arr tx log builder msg fence first M RM Q A Run O Tables BsR TxR MsgR)ws)as Keep.
intros q L H;apply Keep;split;[exact L|].
exists(n2w 88),(w2n bs+80-88);split;[exact P88|].
unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End Qbnc.
Module Qbnd.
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
Import Parameters.
Import SourceSemantics.
Import extra.
Import Qbf5 QC9 QbcU QHE QY8 QbaH Qbci Qbcb Qbnc Qfk Qbbt QAB Qyx Q7r QbcD QdU QbcZ QbmZ Qbcm Qbnb Qbmt Qbn1 QbmU Qbcp QFh Qat QZ QT QU QkL QbZ Qan Qao Qah QaE QQ Qa9 QYh Qac Qai QJ QaW Qab Qaj Qfn QY QaQ QN QG Qa6.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section ScanDeployAccountStorage.
Definition Ygy0:=match Yh guestFn_account_deployable with|DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Local Lemma deploy_entry:Yh guestFn_account_deployable=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]Ygy0.
Proof. reflexivity. Qed.
Theorem Ygy1 input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let C:=Yfy o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_account_deployable)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->YeN ev rec a ->YsV start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yal bs tx ->Ya en(strlit "addr")target ->aligned 3 target ->let Held:=fun st:state 64 HostMemory.HostMemory=>exists owns,YZ st bs tx msg fence first owns/\owns target 24 in YsV start en bs pl rows n bo arr tx log buf address msg fence first lo kb ->Held en ->C en ->evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->exists x last,reached(Yh guestFn_account_deployable)en Ygy0 x/\Ya x(strlit "addr")target/\ Held x/\C x/\YsV start x bs pl rows n bo arr tx log buf address msg fence first lo kb/\(forall q,w2n rec<=w2n q ->memory x q=memory en q) /\ evaluate(Ygy0,x)=(Some(panSem.Return ret),last) /\Yl z=Yl last.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held Stored(owns&R&Own)Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)by(intros x y;exact(Ylz o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
rewrite deploy_entry in Visit,Run|-*.
destruct(Yfc _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 M),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in*end.
pose proof(Move en e eq_refl eq_refl eq_refl Live)as Le.
destruct(YgYr input ctxt s0 k sys e mid value lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target D Sys(reached_trans _ _ _ _ _ _ Visit ReadSite)U P Time Sponge Before After Fr Fit Clear(YVT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)Order eq_refl Al(ex_intro _ owns(conj(YhI en e bs tx msg fence first owns eq_refl R)Own))Le Get)as((more&Rm&Om) &Lm&High).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
exists x,last;refine(conj Post(conj _(conj _(conj _(conj _(conj High(conj Tail Frame))))))).
- unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr.
- exists more;exact(conj(YhI mid x bs tx msg fence first more eq_refl Rm)Om).
- exact(Move mid x eq_refl eq_refl eq_refl Lm).
- destruct Stored as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Ylq en ws bs item(proj1 Cx)Placed)as(Low&Top).
pose proof Layout as(w0&q&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof Live as((_& ((_&Src) &_) &_) &_).
destruct(live_cache_unique en ws item w0 q(proj1 Cx)(proj1(Src w0 q kb Cache)))as(-> & ->).
pose proof(Move mid x eq_refl eq_refl eq_refl Lm)as((_& ((Rv&Cv) &_) &_) &_).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cv ws item kb Cache)(conj Gap0(Rv rows0 Alive))))))).
apply(Yhn en x ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
pose proof Le as((_&_& ((Ix&_) &_) &_) &_).
destruct(YWf e bs tx msg fence first target(ex_intro _ owns(conj(YhI en e bs tx msg fence first owns eq_refl R)Own))Al(proj2(proj2 Ix)))as(Tk&Bk).
pose proof(reached_trans _ _ _ _ _ _ Visit ReadSite)as At.
pose proof(YaP _ _ _ _ At)as T;rewrite Get in T;cbn[snd]in T.
pose proof(YgvX input ctxt s0 k lower sys e mid ws bs pl rows n bo arr tx log builder msg fence first target value D M0 Sys At U P Low Top(proj1 Ix)Work Sponge Tk Bk eq_refl Get(N.le_trans _ _ _ Time T))as Band.
intros q0 Low0 High0;exact(Band q0 ltac:(lia)High0).
Qed.
End ScanDeployAccountStorage.
Section ScanDeployChecksStorage.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition Ygy2(start:S)kb(post last:S)ev rec ca o:Prop:=exists x exit z v final,reached after_sender post Ygy0 x/\Ya x(strlit "addr")ca/\ Live ev rec(ev+n2w 112)%w x/\YsV start x bs pl rows n bo arr tx log buf address msg fence first lo kb/\ (forall q,w2n rec<=w2n q<w2n ev ->memory x q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj x ev i=Yj post ev i) /\ (exists owns,YZ x bs tx msg fence first owns/\owns ca 24) /\ evaluate(Ygy0,x)=(Some(panSem.Return v),exit) /\ Yl z=Yl exit/\reached after_sender post gc_t2 z/\ Ya z(strlit "contract_address")ca/\FLOOKUP(locals z)(strlit "deployable")=Some v/\ evaluate(gc_t2,z)=(o,final) /\Yl last=Yl final.
Theorem Ygy3 input ctxt s0 k sys lower kb post last ev rec ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys after_sender post ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YsV start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->aligned 3 ca -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->Ygxw s bs pl rows n bo arr tx log buf address msg fence first lo start kb post last ev rec ca o ->Ygy2 start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow(w&fin&At&Key&L&Stored&Rec&Fields& (owns&R&Own) &Run&Exit).
destruct(YgYu w fin o ca(path_mapped _ _ _ _ M At)Key Flow Run)as(ls&z&val&final&Visit&Addr&Read&Tail&Arg&Eval&End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "deployable")val(set_locals(locals w)z)).
destruct(YkJ s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:YeN ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa6.Ydy in E;change(dimword 64)with 18446744073709551616 in*;lia. }
pose proof(Ylz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(Ygy1 input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al(YgwQ start w en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Stored) (ex_intro _ owns(conj(YhI w en bs tx msg fence first owns eq_refl R)Own))Le Read)as(x&exit&SiteX&KeyX&Held&Lx&StoredX&Keep&Rest&Done).
assert(Self:gas_step x x ev)by(repeat split;intros;reflexivity).
destruct(YSx w x x ev rec Fr Gap Keep Self)as(Rx&Fx).
exists x,exit,v,val,final.
refine(conj _(conj KeyX(conj Lx(conj StoredX(conj _(conj _(conj Held(conj Rest(conj Done(conj _(conj Arg(conj _(conj Eval(eq_trans Exit End)))))))))))))).
- exact(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit SiteX)).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
- exact(reached_trans _ _ _ _ _ _ At Tail).
- unfold v;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Loss.
End ScanDeployChecksStorage.
Section ScanCollisionStorage.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition Ygy4(start:S)kb(post last:S)ev rec ca o:Prop:=exists z v final,reached after_sender post gc_t2 z/\Ya z(strlit "contract_address")ca/\ FLOOKUP(locals z)(strlit "deployable")=Some v/\ Live ev rec(ev+n2w 112)%w z/\YsV start z bs pl rows n bo arr tx log buf address msg fence first lo kb/\ (forall q,w2n rec<=w2n q<w2n ev ->memory z q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj z ev i=Yj post ev i) /\ (exists owns,YZ z bs tx msg fence first owns/\owns ca 24) /\ evaluate(gc_t2,z)=(o,final) /\Yl last=Yl final.
Theorem Ygy5 input ctxt s0 k sys lower kb post last ev rec ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys after_sender post ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YsV start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->aligned 3 ca ->Ygy2 s bs pl rows n bo arr tx log buf address msg fence first lo start kb post last ev rec ca o ->Ygy4 start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Before After Layout M Fr Gap St Al(x&exit&z&v&final&At&Key&L&Stored&Rec&Fields& (owns&R&Own) &Run&Ez&To&LocalKey&Val&Tail&End).
destruct(YkJ s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:YeN ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa6.Ydy in E;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct Stored as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Ylq x ws bs item(proj1 Cx)Placed)as(Low&Top).
pose proof Layout as(w0&q0&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof L as((_& ((_&Src) &_) &_) &_).
destruct(live_cache_unique x ws item w0 q0(proj1 Cx)(proj1(Src w0 q0 kb Cache)))as(-> & ->).
set(C:=Live ev rec(ev+n2w 112)%w).
set(Hold:=fun u:S=>YZ u bs tx msg fence first owns).
set(Ok:=fun u:S=>C u/\Hold u/\Yr1 x u ws bs/\forall q,w2n rec<=w2n q ->memory u q=memory x q).
assert(Move:forall a b:S,Yl b=Yl a ->Ok a ->Ok b).
{ intros a b E(I&H&Band&Keep).
refine(conj(Ylz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ a b Fr Gap Cls Before After(f_equal(@Yx HostMemory.HostMemory)E)(f_equal(@memaddrs 64 HostMemory.HostMemory)E)(f_equal(@be 64 HostMemory.HostMemory)E)I) (conj(YhI a b _ _ _ _ _ _ E H)(conj _ _))).
{ intros q LB HB;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Band q LB HB)). }
intros q Q;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Keep q Q)). }
assert(Initial:Ok x)by exact(conj L(conj R(conj(fun _ _ _=>eq_refl)(fun _ _=>eq_refl)))).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Result:Ok exit).
{ destruct(YgZS _ _ _ _ _ _(reached_root _ _) (proj1 Mx)Key Run)as[Same|(m&y&a&b&r&q&Mark&Em&Km&Write&Root&Ea&Read&Eb)].
- exact(Move x exit Same Initial).
- destruct(Move x m Em Initial)as(Lm&Rm&Bm&High).
pose proof Lm as((_&_& ((Ix&_) &_) &_) &_).
destruct(YWf m bs tx msg fence first ca(ex_intro _ owns(conj Rm Own))Al(proj2(proj2 Ix)))as(_&Kb).
destruct(deploy_mark m y r s ev rec _ bs pl rows n bo arr tx log buf address msg fence first lo ca(path_mapped _ _ _ _ Mx Mark)Before After Fr Gap Cls Km Kb Lm Write)as(Res&Hy&Ly).
pose proof(Ygxz ws m y ca r bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ Mx Mark)(proj1 Ix)Kb Km Write Low Top)as By.
assert(Oy:Ok y)by exact(conj Ly(conj(Res owns Rm)(conj(fun c l h=>eq_trans(By c l h)(Bm c l h))(fun c Q=>eq_trans(Hy c Q)(High c Q))))).
destruct(Move y a Ea Oy)as(La&Ra&Ba&Ha).
destruct(root_paid input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Root))U P Time Floor Before After Fr Gap Cls(YVT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)La Read)as(Held&Hb&Lb).
pose proof(Ygxy ws item input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Root))U P Time Floor Before After Fr Gap Cls(YVT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)Cache La Read)as Bb.
exact(Move b exit Eb(conj Lb(conj(Held owns Ra)(conj(fun c l h=>eq_trans(Bb c l h)(Ba c l h))(fun c Q=>eq_trans(Hb c Q)(Ha c Q)))))). }
destruct(Move exit z Ez Result)as(Lz&Rz&Bz&Keep).
assert(Self:gas_step z z ev)by(repeat split;intros;reflexivity).
destruct(YSx x z z ev rec Fr Gap Keep Self)as(Rx&Fx).
exists z,v,final;refine(conj To(conj LocalKey(conj Val(conj Lz(conj _(conj _(conj _(conj(ex_intro _ owns(conj Rz Own))(conj Tail End))))))))).
- pose proof Lz as((_& ((R1&C1) &_) &_) &_).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(C1 ws item kb Cache)(conj Gap0(R1 rows0 Alive))))))).
apply(Yhn x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
intros q Low0 High0;exact(Bz q ltac:(lia)High0).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
Qed.
End Loss.
End ScanCollisionStorage.
Section ScanCreationNonceStorage.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition Ygy6(start:S)kb(post last:S)ev rec ca o:Prop:=exists hit en fin rv after stop addr,reached after_sender post(Yh guestFn_increment_nonce)en/\ Ya en(strlit "addr")addr/\Ycv bs tx msg fence first en addr/\ Live ev rec(ev+n2w 112)%w en/\YsV start en bs pl rows n bo arr tx log buf address msg fence first lo kb/\ (forall q,w2n rec<=w2n q<w2n ev ->memory en q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj en ev i=Yj post ev i) /\ (exists owns,YZ en bs tx msg fence first owns/\owns ca 24) /\ evaluate(Yh guestFn_increment_nonce,en)=(Some(panSem.Return rv),fin) /\ Yl after=Yl fin/\Ya after(strlit "contract_address")ca/\ Ya after(strlit "sender_address")addr/\ reached after_sender post(nonce_tail hit)after/\evaluate(nonce_tail hit,after)=(o,stop) /\ Yl last=Yl stop.
Theorem Ygy7 start kb(x z last:S)ls rt val addr ev rec ca o:code x=Yi ->QJ.entry_call x(strlit "get_account")sender_args(Yh guestFn_get_account)ls rt ->Ya(set_locals ls(dec_clock x))(strlit "addr")addr ->Ycv bs tx msg fence first s addr ->let post:=set_var(strlit "sender")val(set_locals(locals x)z)in mapped post ->YH ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->Ygy4 s bs pl rows n bo arr tx log buf address msg fence first lo start kb post last ev rec ca o ->Ygy6 start kb post last ev rec ca o.
Proof.
intros C Ent A Key post M Fr Gap Before After F(p&v&final&At&CA&Val&L&Stored&Rec&Fields& (owns&R&Own) &Run&End).
pose proof(YgfP x z p ls rt val addr C Ent A(proj1 M)At)as Sender.
pose proof(path_mapped _ _ _ _ M At)as Mp.
pose proof(proj1(proj2(proj1(proj1 L))))as St.
destruct(nonce_route p final ev o Mp(proj1(proj1 St))F Run)as(hit&u&stop&To&Step&Loc&Arm&Exit).
assert(K:Ya u(strlit "sender_address")addr)by(unfold Ya;rewrite Loc by(right;reflexivity);exact Sender).
destruct(YgfS u stop hit addr o(path_mapped _ _ _ _ Mp To)K F Arm)as(en&fin&rv&after&Site&Init&Arg&Body&Out&Names&Next&Tail).
assert(G:gas_step p en ev).
{ destruct Step as(G&D&B&W).
refine(conj(eq_trans(f_equal(@globals 64 HostMemory.HostMemory)Init)G) (conj(eq_trans(f_equal(@memaddrs 64 HostMemory.HostMemory)Init)D) (conj(eq_trans(f_equal(@be 64 HostMemory.HostMemory)Init)B)_))).
intros q I;exact(eq_trans(f_equal(fun st:S=>memory st q)Init)(W q I)). }
destruct(YgYT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec p en Fr Gap Before After G L)as(Le&_&Hold).
destruct(YSx p p en ev rec Fr Gap(fun _ _=>eq_refl)G)as(Re&Fe).
pose proof(reached_trans _ _ _ _ _ _ At To)as Here.
pose proof(Ygwh start p en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(Ygxv p en ev Fr G)Stored)as Storage.
exists hit,en,fin,rv,after,stop,addr.
split;[exact(reached_trans _ _ _ _ _ _ Here Site)|].
refine(conj Arg(conj(Ymg bs tx msg fence first s en addr(proj1(proj1(proj1 Le)))Key)(conj Le(conj Storage(conj _(conj _(conj(ex_intro _ owns(conj(Hold owns R)Own)) (conj Body(conj Out(conj _(conj _(conj(reached_trans _ _ _ _ _ _ Here Next)(conj Tail(eq_trans End Exit)))))))))))))).
- intros i I;exact(eq_trans(Re i I)(Rec i I)).
- intros i I;exact(eq_trans(Fe i I)(Fields i I)).
- unfold Ya;rewrite Names,Loc by(left;reflexivity);exact CA.
- unfold Ya;rewrite Names;exact K.
Qed.
End Loss.
End ScanCreationNonceStorage.
End Qbnd.
Module Qbne.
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
Import Ast.
Import alignment.
Import QjC Qlt Qjn QLn QDI QbfA QbnY QC9 QY8 Qbcu QbdQ QZZ QbdS QgW Qbl1 QbfN QbnZ QbdU Qbkl Qbkm QA3 QTd QbcY Qhb Qfk Qbbt Q4j QAB Qbf8 QPE Qyx QGC Q7r QbcD QbgN QbgO QdU Qb3 QbcZ QbmZ QbgM QbnX Qbnb Qbnd Qbmt Qbn1 QbmU QbNy Q1d Qr2 QFh Qat QZ QT QD4 QU Qaw Qhv QbZ QvH Qan Qvk QaF Qaa QbL Qao QbR QaG QfE Qah QyM QaE Qgy QaU QbEz Qcm Qbm QQ Qa9 QbF QYh Qac Qai Qb9 QJ QaW Qab Qaj QY QaQ QN QkG Qdm QG Qay QiA Qae Qa6.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section ScanNonceReadStorage.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem Ygy8 input ctxt s0 k sys lower kb ev rec(x t:S)rv addr ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let a:=(ev+n2w 112)%w in let nonce:=Yh guestFn_increment_nonce in reached QG.entry_call start main sys ->reached main sys nonce x ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YsV start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YsV start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->mapped x ->Ya x(strlit "addr")addr ->Ycv bs tx msg fence first x addr ->Live ev rec a x ->(exists owns,YZ x bs tx msg fence first owns/\owns ca 24) ->evaluate(nonce,x)=(Some(panSem.Return rv),t) ->exists u last v,reached nonce x(Yh guestFn_modify_state_commit)u/\Ya u(strlit "addr")addr/\ Ycv bs tx msg fence first u addr/\Live ev rec a u/\YsV start u bs pl rows n bo arr tx log buf address msg fence first lo kb/\(exists owns,YZ u bs tx msg fence first owns/\owns ca 24) /\ (forall q,w2n rec<=w2n q ->memory u q=memory x q) /\ evaluate(Yh guestFn_modify_state_commit,u)=(Some(panSem.Return v),last) /\Yl t=Yl last.
Proof.
intros D start main a nonce Sys Site U P Time Floor Order Before After Layout Stored Fr Gap Stack M Arg Mode L(owns&R&Own)Run.
destruct(YkJ s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Clear:YeN ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.Ydy in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Read:forall g z val,reached nonce x(Yh guestFn_get_account)g ->Yl g=Yl x ->Ya g(strlit "addr")addr ->evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->Live ev rec a z/\Yfk g z bs tx msg fence first/\ forall q,w2n rec<=w2n q ->memory z q=memory g q).
{ intros g z val Visit E Addr Get.
pose proof(Ylz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g Fr Gap Clear Before After(f_equal(@Yx _)E) (f_equal(@memaddrs 64 _)E) (f_equal(@be 64 _)E)L)as Le.
destruct Mode as[Mode|Mode].
2:{ pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(Ycf x g bs tx msg fence first addr(Ya3 x g _ _ _ _ _ E)Mode)as Key.
destruct(YgYr input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr D Sys Path U P Time Floor Before After Fr Gap Clear(YVT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)Order Addr(proj1 Key) (proj2(proj2 Key))Le Get)as(_&Lz&High).
refine(conj Lz(conj _ High)).
destruct Le as(((Reg&St&_) & (_&aa&ak&Linked) & (Ix&Fields&_) &_) &_).
destruct(YlT g bs tx msg fence first addr Key(proj2(proj2(proj1 Ix))))as(Tk&Bk).
destruct(Yfo g ev rec St)as(sp&Sp&Low&Cap).
destruct(YgiV input ctxt s0 k sys g z addr val ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak D Sys Path U P Time Floor Order Ix Addr Tk Bk Fields Fr Linked Sp ltac:(lia)Get)as(_&_&_&_&Preserve&_).
intros own Init;exists own;exact(conj(Preserve own Init)(fun _ _ H=>H)). }
assert(KeyArg:Yec g bs tx addr).
{ destruct Mode as[Low|Hi];[|now left].
destruct Le as((_&_& (Ix&_) &_) &_).
exact(YpH g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Low). }
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
split.
- exact(YgRS input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr D Sys Path U P Time Floor Before After Fr Gap Clear(YVT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)Order Addr KeyArg Le Get).
- pose proof(YaP _ _ _ _ Path)as End;rewrite Get in End;cbn[snd]in End.
destruct Le as(((Reg&St&_) &_& (Ix&_) &_) &_).
pose proof(proj1 Ix)as(RM&Code&Reads).
destruct(Ygl g bs tx addr Reads KeyArg)as(Kp&Kb).
exact(Y84 input ctxt s0 k g z val lower ev rec bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Path)U P Get ltac:(lia)St RM Floor addr Kp Kb Addr). }
unshelve epose proof(YgfW x t rv addr M Arg _ Run)as Case.
2:destruct Case as(g&z&val&u&last&v&hp&top&Visit&E&Addr&Get&At&Key&Out&Edit&End).
{ intros g z val Visit E Addr Get.
pose proof(proj1(Read g z val Visit E Addr Get))as((_&_& ((Iy&_) &_) &_) &_).
destruct(proj1 Iy)as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Read g z val Visit E Addr Get)as(Mid&Preserve&High).
destruct(YgYq s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a Lev Fr Gap Floor Before After start kb(YVT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)z u hp top Out Mid)as(Keep&Finish).
destruct(Preserve owns(YhI x g bs tx msg fence first owns E R))as(more&Rz&Ext).
assert(KeyU:Ycv bs tx msg fence first u addr).
{ apply(YgU z u _ _ _ _ _ addr Keep).
apply(Ymg bs tx msg fence first g z addr Preserve).
exact(YgU x g _ _ _ _ _ addr(Ya3 x g _ _ _ _ _ E)Mode). }
assert(Ready:YsV start u bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ destruct Stored as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Ylq x ws bs item(proj1 Cx)Placed)as(Low&Top).
pose proof Layout as(w0&q&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof L as((_& ((_&Src) &_) &_) &_).
pose proof Finish as((_& ((R1&C1) &_) &_) &_).
destruct(live_cache_unique x ws item w0 q(proj1 Cx)(proj1(Src w0 q kb Cache)))as(-> & ->).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(C1 ws item kb Cache)(conj Gap0(R1 rows0 Alive))))))).
apply(Yhn x u ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
pose proof Mid as((_&_& ((Iy&_) &_) &_) &_).
destruct(proj1 Iy)as(ptr&old&fresh&warm&Ptr&Align&Lim&BT&TF&FM&MF&FH&_).
pose proof(fresh_old _ _ _ _ Out)as Ptr0.
unfold Yn in Ptr,Ptr0;rewrite Ptr in Ptr0;injection Ptr0 as<-.
intros q0 Low0 High0.
rewrite(fresh_low _ _ _ _ Out q0 ltac:(pose proof(proj1 Work);lia)ltac:(lia)).
rewrite<-(f_equal memory E:memory g=memory x).
pose proof(Ylz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g Fr Gap Clear Before After(f_equal(@Yx _)E) (f_equal(@memaddrs 64 _)E) (f_equal(@be 64 _)E)L)as Le.
pose proof Le as((_&_& (Ix&_) &_) &_).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(YaP _ _ _ _ Path)as T;rewrite Get in T;cbn[snd]in T.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
enough(Band:Yr1 g z ws bs)by exact(Band q0 ltac:(lia)High0).
destruct Mode as[Mode|Mode].
+assert(KeyArg:Yec g bs tx addr).
{ destruct Mode as[Lo|Hi];[exact(YpH g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Lo)|now left]. }
destruct(Ygl g bs tx addr(proj2(proj2(proj1 Ix)))KeyArg)as(Kp&Kb).
exact(YgvQ input ctxt s0 k sys g z val lower ws bs pl rows n bo arr tx log builder msg fence first D Sys Path U P Get(N.le_trans _ _ _ Time T)Work Floor addr Kp Kb Addr Low Top(proj1(proj1 Ix))).
+pose proof(Ycf x g bs tx msg fence first addr(Ya3 x g _ _ _ _ _ E)Mode)as Held.
destruct(YlT g bs tx msg fence first addr Held(proj2(proj2(proj1 Ix))))as(Kp&Kb).
exact(YgvX input ctxt s0 k lower sys g z ws bs pl rows n bo arr tx log builder msg fence first addr val D M0 Sys Path U P Low Top(proj1(proj1 Ix))Work Floor Kp Kb Addr Get(N.le_trans _ _ _ Time T)). }
exists u,last,v.
refine(conj At(conj Key(conj KeyU(conj Finish(conj Ready(conj(ex_intro _ more(conj(Keep more Rz)(Ext ca 24 Own))) (conj _(conj Edit End)))))))).
destruct(Yfo s ev rec Stack)as(sp&_&Low&Cap).
intros q Bound;rewrite(fresh_high _ _ _ _ Out q ltac:(lia)),(High q Bound).
exact(f_equal(fun st:S=>memory st q)E).
Qed.
End Loss.
End ScanNonceReadStorage.
Section ScanNonceCommitStorage.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem Ygy9 input ctxt s0 k d kb ev rec(u t:S)v addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d(Yh guestFn_modify_state_commit)u ->mapped start ->w2n(YD bs)+64<=w2n log ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YsV start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YsV start u bs pl rows n bo arr tx log buf address msg fence first lo kb ->YH ev ->w2n rec+104<=w2n ev ->mapped u ->Ya u(strlit "addr")addr ->Ycv bs tx msg fence first u addr ->Live ev rec(ev+n2w 112)%w u ->evaluate(Yh guestFn_modify_state_commit,u)=(Some(panSem.Return v),t) ->YsV start t bs pl rows n bo arr tx log buf address msg fence first lo kb/\ Yn4 s t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start Site Path M0 High Order Before After Layout Stored Fr Gap M Arg Key LiveU Run.
destruct LiveU as(((_&Stack&_) & ((Rows&Cache) &_) & ((Ix&_) &Fields&Links) &_) &_).
destruct Layout as(ws&item&L&Work&PW&Placed&LL&Cx&Sep&Seed).
destruct Stored as(w&q&items&_&_&Pu&_&Cu&_).
destruct(live_cache_unique u ws item w q(proj1(Cache ws item kb Cx))(proj1 Cu))as(-> & ->).
pose proof(Rows L Seed)as At.
destruct(Y6i u bs pl rows n bo arr tx log buf address msg fence first lo L At Ix Fields Links)as((RM&Index&Floor&All) &J).
pose proof At as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
pose proof Dir as(_&_&_&_&_&_&_&Cap&_).
pose proof RM as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YkZ input ctxt s0 k d _ u D Site Path)as(base&BG&K).
rewrite B in BG;injection BG as<-.
assert(Kind:YoB tx addr \/Yci u bs tx msg fence first addr).
{ destruct Key as[[Older|Upper]|Made];[left;left;lia|left;right;exact Upper|now right]. }
destruct(YgxJ u t bs pl rows n bo arr tx log builder msg fence first v addr M RM Index Floor All Order K Before After J Cap Arg Kind Run)as(_&_&_&_&_&_&Band).
assert(Step:forall w q labels,Ych s w bs ->QbNy.Yhe bs pl bo tx log msg fence labels q ->Qvk.YbK s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo labels ->YbQ s w q kb bs pl rows n bo arr tx log builder msg fence first ->Qvk.YbK t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo labels/\ YbQ t w q kb bs pl rows n bo arr tx log builder msg fence first).
{ intros w q labels Pl Gap0 Rs Cs.
destruct(Ylq s w bs q(proj1 Cs)Pl)as(Low&Top).
exact(commit_layout bs pl rows n bo arr tx log buf address msg fence first lo start u t v addr labels w q kb M0(reached_trans _ _ _ _ _ _ Site Path)Low Top Gap0 Order High After(conj RM(conj Index(conj Floor All)))K(Rows labels Rs)(Cache w q kb Cs)Arg Key Run). }
split;[|intros w q labels Pl G;exact(Step w q labels Pl(proj1 G))].
destruct(Step ws item L Placed Sep Seed Cx)as(Rt&Ct).
exists ws,item,L;refine(conj Work(conj PW(conj _(conj LL(conj Ct(conj Sep Rt)))))).
apply(Yhn u t ws bs item kb pl rows n bo arr tx log builder msg fence first Cu Pu).
destruct(Ylq s ws bs item(proj1 Cx)Placed)as(Low&Top).
intros a L1 H1;apply Band;lia.
Qed.
End Loss.
End ScanNonceCommitStorage.
Section ScanNonceStorageExit.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YgyA(start:S)kb(post last:S)ev rec ca o(hit:bool):Prop:=exists u after stop addr,Live ev rec(ev+n2w 112)%w u/\(forall q,w2n rec<=w2n q<w2n ev ->memory u q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj u ev i=Yj post ev i) /\ (exists owns,YZ after bs tx msg fence first owns/\owns ca 24) /\ Ybw after bs pl rows n bo arr tx log builder msg fence first/\ YaB after ev rec/\ YsV start after bs pl rows n bo arr tx log buf address msg fence first lo kb/\ Yn4 s after bs pl rows n bo arr tx log buf address msg fence first lo kb/\ (forall q,w2n rec<=w2n q ->memory after q=memory u q) /\ YnX u after bs tx msg fence first/\ Ya after(strlit "contract_address")ca/\Ya after(strlit "sender_address")addr/\ Ycv bs tx msg fence first after addr/\ reached after_sender post(nonce_tail hit)after/\evaluate(nonce_tail hit,after)=(o,stop) /\ Yl last=Yl stop.
Theorem YgyB input ctxt s0 k sys lower kb ev rec(post last d:S)ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Yz d ->reached Yz d after_sender post ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YsV start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped start ->w2n(YD bs)+64<=w2n log ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Ygy6 s bs pl rows n bo arr tx log buf address msg fence first lo start kb post last ev rec ca o ->exists hit,YgyA start kb post last ev rec ca o hit.
Proof.
intros D start main Sys Dispatch Body U P Time Floor Order Before After Layout M0 KeyGap Mp Fr Gap Stack(hit&en&fin&rv&after&stop&addr&Site&Arg&Key&L&Stored&Rec&Fields&R&Run&Out&CA&Sender&Next&Tail&End).
pose proof(path_mapped _ _ _ _ Mp Site)as M.
pose proof(reached_trans _ _ _ _ _ _ Body Site)as Path.
destruct(Ygy8 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec en fin rv addr ca D Sys(reached_trans _ _ _ _ _ _ Dispatch Path)U P Time Floor Order Before After Layout Stored Fr Gap Stack M Arg Key L R Run)as(u&t&v&At&A&KeyU&Lu&StoredU& (owns&Ru&Own) &Hi&Edit&Finish).
destruct(Ygy9 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr D(reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At)M0 KeyGap Order Before After Layout StoredU Fr Gap(path_mapped _ _ _ _ M At)A KeyU Lu Edit)as(StoredT&Step).
destruct(YgiY s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr D(reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At)Order Before After(YVT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)Fr Gap(path_mapped _ _ _ _ M At)A KeyU Lu Edit)as(Tables&St& (Keep&Msg&Marks) &High).
pose proof(eq_trans Out Finish)as E.
pose proof(f_equal(@Yx _)E:Yx after=Yx t)as Data.
pose proof(Yfa u t after bs tx msg fence first Keep(Ya3 t after _ _ _ _ _ E))as Pres.
exists hit,u,after,stop,addr.
split;[exact Lu|];split.
- intros i I;exact(eq_trans(Hi i(proj1 I)) (Rec i I)).
- split.
+intros i I;refine(eq_trans(Hi _ _) (Fields i I)).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
+split;[exists owns;exact(conj(Pres owns Ru)Own)|].
split;[exact(Yeg t after _ _ _ _ _ _ _ _ _ _ _ _ Data(f_equal memaddrs E)(f_equal be E)Tables)|].
split;[exact(Yey t after ev rec Data St)|].
split;[exact(YgwQ start t after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E StoredT)|].
split.
{ refine(Y98 s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After t after _ Step).
change(QPE.YlP(Yl t)(Yl after));rewrite E;repeat split;intros;reflexivity. }
split.
*destruct(Yfo s ev rec Stack)as(sp&_&Low&Cap).
intros q Bound;rewrite(f_equal memory E:memory after=memory t);apply High;lia.
*split.
-- refine(conj Pres(conj _(proj2(YgP t after tx msg E)Marks))).
intros i I;exact(eq_trans(f_equal(fun st:S=>Yj st msg i)E)(Msg i I)).
-- exact(conj CA(conj Sender(conj(YgU u after bs tx msg fence first addr Pres KeyU)(conj Next(conj Tail End))))).
Qed.
End Loss.
End ScanNonceStorageExit.
Section ScanCreationStorageWarm.
Definition YgyC(start s t:S)op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=let Q:=fun x=>YsV start x bs pl rows n bo arr tx log buf address msg fence first lo kb in forall second h y r ev rec after stop o ca sender,Yh(Yax op)=creation_body second ->reached Yz s(creation_body second)h ->Yl h=Yl s ->evaluate(creation_body second,h)=(r,y) ->Yah r -> (forall v,r=Some(panSem.Return v) ->Yl t=Yl y) ->Ygg2 y r stop o ->reached(creation_body second)h(nonce_tail false)after ->evaluate(nonce_tail false,after)=(o,stop) -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YaB after ev rec ->Ybw after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Ya after(strlit "sender_address")sender ->Ycv bs tx msg fence first after sender ->Ya after(strlit "contract_address")ca ->Yci after bs tx msg fence first ca ->Ypu after ev rec ->Yj after ev 216=panSem.Word(n2w 0) -> (exists tail root stack,YaI after ev rec tail/\nested_frames root stack((ev,rec)::tail)) ->Q after ->Yn4 s after bs pl rows n bo arr tx log buf address msg fence first lo kb ->Q y/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycp y).
Theorem YgyD op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YsV start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n(YD bs)+64<=w2n log ->YgyC start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ygxj start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap Next. unfold Ygxj.
intros second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep Stack Target Logs(tail&root&stack&Chain&Nest)Early Exec Eq Path0 Enter At0 Out Live Keep Up Read LP Body Flow(x&ls' &rt' &z&val&last&addr&Caller&Xsite&Clear&Xentry&Visit&A&Key&Got&Post&Tail&Exit).
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Site LocalHit)At0)as At.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Me.
pose proof(path_mapped _ _ _ _ Me Post)as Mp.
pose proof(Ygxp s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got LP)as Fresh.
destruct(YgiW s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After(YVT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got)as(LivePost&Record&Fields&Zero&Preserve&Transfer).
destruct(Ygxm _ _ ev rec o Mp Fr Sep(proj1(proj2(proj1(proj1 LivePost))))Flow Tail)as[(Refund&Steps)|Warm].
- assert(F:YaZ r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(Ygxn u en mid y _ last ev rec r Me Fr Sep F Out Exit Refund Steps)as(St&Back).
split;[exact(Ygwh start _ y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Back Fresh)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St)))).
- pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Site LocalHit)))as Mh.
destruct(YgZg h u x z second ls rt val Mh Path0 Enter Caller)as(prior&ca&Cut&Hp&Room&Limit&LocalKey).
pose proof(Early prior Cut)as BeforeAlloc.
destruct(proj2(proj2 BeforeAlloc))as(q&fp&sp& (Q&_) &_&Bound&_&_&_&Align&_).
pose proof(Yde prior ca q Hp Q)as Equal;subst q.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yab _ _ _ D);reflexivity. }
pose proof(YHM start _ Yz M Base ltac:(vm_compute;reflexivity) (reached_trans _ _ _ _ _ _ Sys Site))as Scratch.
pose proof(proj1(proj1(proj2(proj2(proj1 BeforeAlloc)))))as PriorHandle.
destruct BeforeAlloc as((_& (_&aa&ak&Link) & ((_&Handle&_) &_) &_) &_).
assert(ScratchH:Yb5 h Yc2 Yc1 YG).
{ unfold Yb5;rewrite(f_equal globals H:globals h=globals s);exact Scratch. }
pose proof(proj1(proj1(proj2(proj2(proj1 Live)))))as PreHandle.
destruct(YgbF h u prior pre ca second bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Mh ScratchH Path0 Cut Exec Hp(Room Bound)Floor PriorHandle PreHandle)as(owns&R&Own).
destruct(Preserve owns R)as(more&Rp&Ext).
destruct(YgbJ h u prior pre ca second bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev aa ak Mh ScratchH Path0 Cut Exec Hp(Room Bound)Fr Floor Link Handle)as(Allocated&Safe).
pose proof(Ygxu s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ At Post)U P Time Floor Order Before After Layout Mp Fr Sep Stack Align Flow(Ygxs s bs pl rows n bo arr tx log buf address msg fence first lo start kb _ last ev rec ca o Mp Fr Sep Stack Before After LocalKey(Transfer ca Safe)LivePost Flow(ex_intro _ more(conj Rp(Ext ca 24 Own)))Fresh Warm))as Alive.
destruct(Ygxx s bs pl rows n bo arr tx log buf address msg fence first lo start kb _ last ev rec ca o Mp Fr Sep Before After Flow Alive)as[(v&Lv&Sv&Rec&Handles&Reject&Path)|Deploy].
{ assert(F:YaZ r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(Ygxn u en mid y v last ev rec r Me Fr Sep F Out Exit Reject Path)as(St&Back).
split;[exact(Ygwh start _ y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Back Sv)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St)))). }
assert(OriginKey:Ycv bs tx msg fence first s addr).
{ destruct Target as(pm0&addr0&P0&A0&K0&Loc).
destruct Key as(_&pm&Ptr&MsgAt).
pose proof Live as(((_&_&_&Slot) &_&_&Msg&High) &_).
unfold Yj in P0,A0,Slot,Ptr,MsgAt.
rewrite<-(f_equal memory Eq:memory pre=memory en)in Ptr,MsgAt.
rewrite Slot,P0 in Ptr;injection Ptr as<-.
assert(F:Yj pre pm0 32=Yj s pm0 32)by(destruct Loc as[->|Top];[exact Msg|apply High;exact Top]).
unfold Yj in F;rewrite F,A0 in MsgAt;now injection MsgAt as<-. }
pose proof(Ygy3 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ At Post)U P Time Floor Order Before After Layout Mp Fr Sep Stack Align Flow Deploy)as Checks.
pose proof(Ygy5 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ At Post)U P Time Floor Before After Layout Mp Fr Sep Stack Align Checks)as Collision.
pose proof(Ygy7 s bs pl rows n bo arr tx log buf address msg fence first lo start kb x z last ls' rt' val addr ev rec ca o(proj1(path_mapped _ _ _ _ Me Xsite))Xentry A OriginKey Mp Fr Sep Before After Flow Collision)as Nonce.
destruct(YgyB s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec _ last s ca o D Sys Site(reached_trans _ _ _ _ _ _ LocalHit(reached_trans _ _ _ _ _ _ At0 Post))U P Time Floor Order Before After Layout M KeyGap Mp Fr Sep Stack Nonce)as(hit&entry&after&stop&sender&LiveU&Band&Slots&Held&Tables&St&Stored&Step&High&Heap&CA&Sender&KeyA&NextA&RunA&Final).
destruct hit.
{ pose proof(path_mapped _ _ _ _ Mp NextA)as Ma.
pose proof(YgfY after stop ev rec o Ma Fr Sep St Flow RunA)as Rf.
pose proof(Ygxl after stop ev rec o Ma Fr Sep St Flow RunA)as Pf.
assert(F:YaZ r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(Ygxn u en mid y after stop ev rec r Me Fr Sep F Out(eq_trans Exit Final)Rf Pf)as(Sy&Back).
split;[exact(Ygwh start _ y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Back Stored)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 Sy)))). }
pose proof(Early prior Cut)as((_&_& (((RM&_) &_) &_) &_) &_).
pose proof(YgTc prior after bs tx msg fence first ca pl rows n bo arr log(BuilderKeyBuffer buf)RM Hp Align Held)as Owner.
assert(Hi:forall i,i<=216 ->Yj after ev i=Yj entry ev i).
{ intros i Small;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Next second h y r ev rec after stop o ca sender K LocalHit H Run Fl End(Ygg4 _ _ _ _ _ _ _ Out Body(eq_trans Exit Final)) (reached_trans _ _ _ _ _ _ At0(reached_trans _ _ _ _ _ _ Post NextA))RunA Flow Fr Lo Sep St Tables Sender KeyA CA Owner _ _ _ Stored Step).
+intros l L;rewrite Hi,Slots,(Fields 88(or_intror eq_refl))in L by lia;exact(YT8 _ _ _ _ Up Logs l L).
+rewrite Hi,Slots by lia;rewrite Zero.
refine(YgbL _ _ _(proj1 Me)_ _ Caller).
*unfold YE;rewrite<-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 Live)))))).
*unfold empty_word;rewrite<-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj2(proj2(proj1(proj1(proj2(proj1(proj1 Live)))))))).
+exists tail,root,stack;split;[|exact Nest].
pose proof(proj1 St)as(Act&Cur&_);refine(conj Act(conj Cur _)).
refine(Yqp s after ev rec _ _(proj2(proj2 Chain)) (proj1(YqF _ _ _ _ _ Nest))_).
intros q0([(i&Small& ->)|Above] &_).
*assert(B:w2n rec<=w2n(rec+n2w i)%w<w2n ev)by(rewrite Yo by(pose proof(w2n_lt ev);lia);lia).
rewrite High by lia;rewrite Band,Record by lia;apply Keep;lia.
*rewrite High by lia.
destruct LiveU as((_&_&_&_&Hu) &_);exact(Hu q0 Above).
Qed.
End ScanCreationStorageWarm.
End Qbne.
