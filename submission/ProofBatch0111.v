From Candidate Require Import ProofBatch0094 ProofBatch0097 ProofBatch0096 ProofBatch0108 ProofBatch0089 ProofBatch0054 ProofBatch0000 ProofBatch0084 ProofBatch0066 ProofBatch0009 ProofBatch0023 ProofBatch0014 ProofBatch0005 ProofBatch0041 ProofBatch0058 ProofBatch0057 ProofBatch0110 ProofBatch0109 ProofBatch0037 ProofBatch0103 ProofBatch0035 ProofBatch0001 ProofBatch0055 ProofBatch0042 ProofBatch0047 ProofBatch0065 ProofBatch0015 ProofBatch0079 ProofBatch0093 ProofBatch0067 ProofBatch0080 ProofBatch0083 ProofBatch0056 ProofBatch0051 ProofBatch0098 ProofBatch0091 ProofBatch0043 ProofBatch0086 ProofBatch0076 ProofBatch0013 ProofBatch0099 ProofBatch0062 ProofBatch0102 ProofBatch0088 ProofBatch0016 ProofBatch0082 ProofBatch0100 ProofBatch0095 ProofBatch0004 ProofBatch0073 ProofBatch0022 ProofBatch0027 ProofBatch0036 ProofBatch0033 ProofBatch0007 ProofBatch0077 ProofBatch0092 ProofBatch0075 ProofBatch0044 ProofBatch0107 ProofBatch0090 ProofBatch0071 ProofBatch0003 ProofBatch0019 ProofBatch0078 ProofBatch0105 ProofBatch0106 ProofBatch0053 ProofBatch0026 ProofBatch0063 ProofBatch0070 ProofBatch0069 ProofBatch0024 ProofBatch0049 ProofBatch0061 ProofBatch0045 ProofBatch0104 ProofBatch0101 ProofBatch0031 ProofBatch0074 ProofBatch0018 ProofBatch0039 ProofBatch0072 ProofBatch0059 ProofBatch0006 ProofBatch0034 ProofBatch0038 ProofBatch0060 ProofBatch0046 ProofBatch0068 ProofBatch0012 ProofBatch0032 ProofBatch0011 ProofBatch0025 ProofBatch0028 ProofBatch0052 ProofBatch0030 ProofBatch0029 ProofBatch0050 ProofBatch0040 ProofBatch0087 ProofBatch0008 ProofBatch0020 ProofBatch0085.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.semantics.ffi Require ffi.

Module Qcvl.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QDj QaVk QZi QUL QaeS QWp QarQ QKJ QbpS Qvg Q8y Qas QT QU Qke Qb8 Qap QaD Qa0 QQ Qab QJ Qac Qag QbA Q9n QaR QN Qa7.
Import Qcbz QK8 QaVr QbpT.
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

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Variable sel:word 64->N->Prop.
Theorem creation_warm_packet(start x t:S)ev rec ca kb:
let a:=(ev+n2w 112)%w in
mapped x ->YG ev ->w2n rec+104<=w2n ev ->Yel ev rec a ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Ya x(strlit "contract_address")ca ->
Ywu x(Y8(memory x)ev 168)ca ->
Live ev rec a x ->evaluate(Ys4,x)=(None,t) ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Ykz x t bs tx msg fence first sel.
Proof.
intros a M Fr Gap Cls Before After Key Safe((Wa & (Da & Lx) & Tx & Saved) & Bf & Ga)Write Layout.
destruct(YjR x ev rec 112 Fr Gap(proj1(proj2 Wa))eq_refl)as(_ & _ & _ & _ & Cell).
unfold Ys4 in Write;rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write.
destruct(extra.OPT_MMAP _ _)as[ws|]eqn:Args in Write;[|discriminate Write].
destruct(lookup_code _ _ _)as[[p[l sh]]|]eqn:Look in Write;[|discriminate Write].
destruct(clock x=?0)eqn:Clk in Write;[discriminate Write|apply N.eqb_neq in Clk].
rewrite fix_clock_evaluate in Write.
assert(Enter:QJ.entry_call x(strlit "warm_address")Ynr p l sh)by(exists ws;auto).
destruct(evaluate(p,_))as[[res|]z]eqn:Body in Write;[destruct res as[| | | |val|tag ex|evt]|];try discriminate Write.
destruct(negb _)in Write;[discriminate Write|].
injection Write as <-.
assert(Arg:Ya(set_locals l(dec_clock x))(strlit "addr")ca).
{ cbn[Ynr extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-;reflexivity|discriminate Look]. }
exact(Y1E x z(set_locals(locals x)z)_ _ _ _ _ sel eq_refl
(YeEv sel x z ev rec Ynr p l sh _ bs pl rows n bo arr tx log buf msg fence first
M Fr Ga(proj1(proj2 Wa))Lx Enter Body I(ex_intro _ ca(conj Arg Safe)))).
Qed.
Definition Ygzb(start:S)kb(post last:S)ev rec ca o:Prop:=
exists u w final,
reached after_sender post Ygs u /\Yl u=Yl post /\
evaluate(Ys4,u)=(None,w) /\reached after_sender post Y9J w /\
Ya w(strlit "contract_address")ca /\Live ev rec(ev+n2w 112)%w w /\
(storage_layout start w bs pl rows n bo arr tx log buf address msg fence first lo kb /\Ykz s w bs tx msg fence first sel) /\
record_words post w rec /\(forall q,scratchStart<=w2n q ->memory w q=memory post q) /\
(exists owns,YZ w bs tx msg fence first owns /\owns ca 24) /\
evaluate(Y9J,w)=(o,final) /\Yl last=Yl final.

Theorem Ykrx(start:S)kb(post last:S)ev rec ca o:
mapped post ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Ya post(strlit "contract_address")ca ->Ywu post(Y8(memory post)ev 168)ca ->
Live ev rec(ev+n2w 112)%w post ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
(exists owns,YZ post bs tx msg fence first owns /\owns ca 24) ->
storage_layout start post bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Ykz s post bs tx msg fence first sel ->
YaqI post last o ->Ygzb start kb post last ev rec ca o.
Proof.
intros M Fr Gap St Before After Key Safe L Flow Own Layout Held Warm.
destruct(Ybi3 s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o
M Fr Gap St Before After Key Safe L Flow Own Warm)as(u & w & final & At & Eq & Call & Site & Kw & Lw & Rest).
exists u,w,final;refine(conj At(conj Eq(conj Call(conj Site(conj Kw(conj Lw(conj _ Rest))))))).
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(YjR s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:Yel ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa7.Ydg in E;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(KeyU:Ya u(strlit "contract_address")ca)by(unfold Ya in Kw;rewrite(Yhv _ _ _ _ Call)in Kw;exact Kw).
assert(SafeU:Ywu u(Y8(memory u)ev 168)ca).
{ change(Ywu(Yl u)(Y8(memory(Yl u))ev 168)ca);rewrite Eq;exact Safe. }
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ post u
Fr Gap Cls Before After(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)L)as Lu.
pose proof(YiR start post u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)as Lu0.
split.
- exact(Ydp2 s bs pl rows n bo arr tx log buf address msg fence first lo start u w ev rec ca kb Mu Fr Gap Cls Before After KeyU SafeU Lu Call Lu0).
- exact(YhT s u w _ _ _ _ _ sel(Y1E s post u _ _ _ _ _ sel Eq Held)
(creation_warm_packet start u w ev rec ca kb Mu Fr Gap Cls Before After KeyU SafeU Lu Call Lu0)).
Qed.
End Loss.
End Qcvl.

Module Qcvm.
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
Import Qbe QaV9 Qa5C Qaj QaW Qcn Qag QmP.
Import QDj QaKI QZi QbpT Qf3 QaeS QvN QWp QarQ Qcav Qcjz Qamx Qvg QDP Qas QT QU Qfq Qb8 Qan Qap QaD QQ Qa6 QOR Qab Qai QJ Qac Qaa QaR QN QG Qa7.
Import QbYG Qcvl QaVr QK8 QaKi QaEJ QPW.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.
Theorem Yjp8 sel ws input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=YeQ o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_is_account_alive)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YG ev ->w2n rec+104<=w2n ev ->Yel ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yah bs tx ->Ya en(strlit "addr")target ->aligned 3 target ->
let Held:=fun st:state 64 HostMemory.HostMemory=>exists owns,YZ st bs tx msg fence first owns /\owns target 24 in
88<=w2n ws ->w2n ws+40<=w2n bs ->Yba start ws ->Held en ->
C en ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->Ykz en z bs tx msg fence first sel.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held Low End Work(owns & R & Own)Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)
by(intros x y;exact(Ykp o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[exact Visit|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
pose proof(Move en x eq_refl eq_refl eq_refl Live)as Lx.
pose proof Lx as((_ & _ & ((Ix & _) & _) & _) & _).
pose proof(proj2(proj2 Ix))as Read.
assert(Rx:YZ x bs tx msg fence first owns)
by(exact(Yiz en x _ _ _ _ _ _ R eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))).
destruct(YST x bs tx msg fence first target(ex_intro _ owns(conj Rx Own))Al Read)as(Tk & Bk).
pose proof(YaN _ _ _ _ At)as T;rewrite B in T;cbn[snd]in T.
pose proof(proj2(YdC6 sel input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys At)U P B ltac:(lia)Sponge target(or_intror(conj Tk Bk))eq_refl(proj1 Ix)))as Keep.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YP _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydf _(YbP 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
refine(Y1E en last _ _ _ _ _ _ sel _ _);[reflexivity|].
refine(YhT en y last _ _ _ _ _ sel(YhT en x y _ _ _ _ _ sel(YnN en x _ _ _ _ _ sel eq_refl)Keep) (Yad3 y last _ _ _ _ _ sel(refund_memory y last _))).
refine(conj(f_equal snd Data)(conj Dom(conj Byte _)));intros;exact(f_equal(fun mem=>mem _) (f_equal fst Data:memory last=memory u)).
Qed.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Variable sel:word 64->N->Prop.
Definition Ygyx(start:S)kb(post last:S)ev rec ca o:Prop:=
exists v final,
reached after_sender post YRv v /\Ya v(strlit "contract_address")ca /\
Live ev rec(ev+n2w 112)%w v /\
(storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb /\Ykz s v bs tx msg fence first sel) /\
(forall q,w2n rec<=w2n q ->memory v q=memory post q) /\
(exists owns,YZ v bs tx msg fence first owns /\owns ca 24) /\
evaluate(YRv,v)=(o,final) /\Yl last=Yl final.

Theorem Ykq2 input ctxt s0 k sys lower kb post last ev rec ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys after_sender post ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->aligned 3 ca ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
Ygzb s bs pl rows n bo arr tx log buf address msg fence first lo sel start kb post last ev rec ca o ->
Ygyx start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow
(u & w & fin & _ & _ & _ & At & Key & L & (LayoutX & Res) & _ & High & (owns & R & Own) & Run & Exit).
destruct(Ycz5 w fin o ca(path_mapped _ _ _ _ M At)Key Flow Run)
as(ls & z & val & final & Visit & Addr & Read & Tail & Arg & Eval & End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "alive")val(set_locals(locals w)z)).
destruct(YjR s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:Yel ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa7.Ydg in E;change(dimword 64)with 18446744073709551616 in *;lia. }
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en
Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(Ycy8 input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al
(ex_intro _ owns(conj(YgR w en bs tx msg fence first owns eq_refl R)Own))Le Read)
as((more & Rz & Oz) & Lz & Keep).
exists v,final;refine(conj(Yn _ _ _ _ _ _ At Tail)(conj Arg(conj _(conj _(conj _(conj _(conj Eval(eq_trans Exit End)))))))).
- exact(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ z v
Fr Gap Cls Before After eq_refl eq_refl eq_refl Lz).
- destruct LayoutX as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(YkR w ws bs item(proj1 Cx)Placed)as(Low & Top).
pose proof Layout as(w0 & q & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof L as((_ & ((_ & C) & _) & _) & _).
destruct(live_cache_unique w ws item w0 q(proj1 Cx)(proj1(C w0 q kb Cache)))as(-> & ->).
assert(Band:Yqz en z ws bs).
{ exact(Yc5V ws input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al Low Top Work
(ex_intro _ owns(conj(YgR w en bs tx msg fence first owns eq_refl R)Own))Le Read). }
split.
2:{ refine(Y1E s z v _ _ _ _ _ sel eq_refl(YhT s en z _ _ _ _ _ sel
(Y1E s w en _ _ _ _ _ sel eq_refl Res)_)).
exact(Yjp8 sel ws input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al Low Top Work
(ex_intro _ owns(conj(YgR w en bs tx msg fence first owns eq_refl R)Own))Le Read). }
change(storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb).
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ z v
Fr Gap Cls Before After eq_refl eq_refl eq_refl Lz)as((_ & ((Rv & Cv) & _) & _) & _).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cv ws item kb Cache)(conj Gap0(Rv rows0 Alive))))))).
apply(YgX w v ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
intros q0 Low0 High0;exact(Band q0 ltac:(lia)High0).
- intros q Q;exact(eq_trans(Keep q Q)(High q(N.le_trans _ _ _(Ycz s ev rec St)Q))).
- exists more;exact(conj(YgR z v bs tx msg fence first more eq_refl Rz)Oz).
Qed.
End Loss.
End Qcvm.

Module Qcvn.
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
Import Qa5x QPY QZi Qbum QRK QaXW QWp QaEJ QPW Qvg Qas QY QU Qap QWz QaD QQ QgR Qab QJ Qac Qaa QaR QN.
Import Qcvm QbeP QaKi QK8.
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

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Variable sel:word 64->N->Prop.
Definition YgyG(start:S)kb(post last:S)ev rec ca o:Prop:=
exists v final,
reached after_sender post YFg v /\Ya v(strlit "contract_address")ca /\
Live ev rec(ev+n2w 112)%w v /\(storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb /\Ykz s v bs tx msg fence first sel) /\
(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj v ev i=Yj post ev i) /\
(exists owns,YZ v bs tx msg fence first owns /\owns ca 24) /\
evaluate(YFg,v)=(o,final) /\Yl last=Yl final.

Theorem Ykrf start kb post last ev rec ca o:
mapped post ->YG ev ->w2n rec+104<=w2n ev ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
Ygyx s bs pl rows n bo arr tx log buf address msg fence first lo sel start kb post last ev rec ca o ->
(exists v,Live ev rec(ev+n2w 112)%w v /\(storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb /\Ykz s v bs tx msg fence first sel) /\(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj v ev i=Yj post ev i) /\Yvh ev rec v last /\refund_path v last) \/
YgyG start kb post last ev rec ca o.
Proof.
intros M Fr Gap Before After F(v & final & At & Key & L & Lv & High & (owns & R & Own) & Run & Exit).
pose proof(proj1(proj2(proj1(proj1 L))))as St.
assert(Self:gas_step v v ev)by(repeat split;intros;reflexivity).
destruct(Ybr3 ev v v final o(path_mapped _ _ _ _ M At)(proj1(proj1 St))
(reached_root _ _)Self(fun _ _=>eq_refl)F Run)as[(G & D & B & W)|(u & stop & Site & Move & Loc & Tail & End)].
- left;exists v.
destruct(YPc post v v ev rec Fr Gap High Self)as(Rec & Fields).
refine(conj L(conj Lv(conj Rec(conj Fields _)))).
assert(Back:Yvh ev rec v final).
{ refine(YaQW ev rec Fr Gap v final G D B _ St).
intros a Away;apply W;intros i I;apply Away;cbn[Yjf List.In]in *;tauto. }
split;[|exact(refund_trans v final last(Yaf0 v final ev Fr(conj G(conj D(conj B W))))(YAR final last Exit))].
exact(YvY ev rec v final last Back(YIL ev rec final last Exit(proj1(proj1 Back)))).
- right;exists u,stop.
destruct(YafZ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec v u Fr Gap Before After Move L)as(Lu & _ & Hold).
destruct(YPc post v u ev rec Fr Gap High Move)as(Rec & Fields).
pose proof(YWA start v u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(Yaf0 v u ev Fr Move) (proj1 Lv))as StoredU.
pose proof(YhT s v u _ _ _ _ _ sel(proj2 Lv)(Yad3 v u _ _ _ _ _ sel(Yaf0 v u ev Fr Move)))as Held.
refine(conj(Yn _ _ _ _ _ _ At Site)(conj _(conj Lu(conj(conj StoredU Held)(conj Rec(conj Fields(conj _(conj Tail(eq_trans Exit End))))))))).
+ unfold Ya;rewrite Loc by(left;reflexivity);exact Key.
+ exists owns;exact(conj(Hold owns R)Own).
Qed.
End Loss.
End Qcvn.

Module QbG9.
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
Import QaV9 Qf3 QvN Qa9H Qa5C QDP Qaj QaW Qag Qe4.
Import QDj Qa5x QPY QZi QbeP QbG8 QbX2 QaeS QWp QarQ Qvg Q8y Qas QY QT QU Qke Qb8 Qan Qap QaD QQ Qa6 QOR Qab Qai QJ Qac Qaa QaR QN QG Qa7.
Import Qcvn QbTG QaVr QK8.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.
Definition deploy_checks:=match Yh guestFn_account_deployable with
|DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Local Lemma deploy_entry:Yh guestFn_account_deployable=
DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.

Theorem Yiqg sel input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=YeQ o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_account_deployable)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YG ev ->w2n rec+104<=w2n ev ->Yel ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yah bs tx ->Ya en(strlit "addr")target ->aligned 3 target ->
let Held:=fun st:state 64 HostMemory.HostMemory=>exists owns,YZ st bs tx msg fence first owns /\owns target 24 in
storage_layout start en bs pl rows n bo arr tx log buf address msg fence first lo kb ->Held en ->
C en ->evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->
exists x last,reached(Yh guestFn_account_deployable)en deploy_checks x /\Ya x(strlit "addr")target /\
Held x /\C x /\(storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb /\Ykz en x bs tx msg fence first sel) /\(forall q,w2n rec<=w2n q ->memory x q=memory en q) /\
evaluate(deploy_checks,x)=(Some(panSem.Return ret),last) /\Yl z=Yl last.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held Stored(owns & R & Own)Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(Yn _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)
by(intros x y;exact(Ykp o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
rewrite deploy_entry in Visit,Run|-*.
destruct(YeE _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & ReadSite & Get & Post & Tail & Frame & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 M),Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in * end.
pose proof(Move en e eq_refl eq_refl eq_refl Live)as Le.
destruct(Y8T input ctxt s0 k sys e mid value lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target
D Sys(Yn _ _ _ _ _ _ Visit ReadSite)U P Time Sponge Before After Fr Fit Clear Layout Order eq_refl Al
(ex_intro _ owns(conj(YgR en e bs tx msg fence first owns eq_refl R)Own))Le Get)
as((more & Rm & Om) & Lm & High).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
exists x,last;refine(conj Post(conj _(conj _(conj _(conj _(conj High(conj Tail Frame))))))).
- unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr.
- exists more;exact(conj(YgR mid x bs tx msg fence first more eq_refl Rm)Om).
- exact(Move mid x eq_refl eq_refl eq_refl Lm).
- destruct Stored as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(YkR en ws bs item(proj1 Cx)Placed)as(Low & Top).
pose proof Le as((_ & _ & ((Ix & _) & _) & _) & _).
destruct(YST e bs tx msg fence first target
(ex_intro _ owns(conj(YgR en e bs tx msg fence first owns eq_refl R)Own))Al(proj2(proj2 Ix)))as(Tk & Bk).
pose proof(Yn _ _ _ _ _ _ Visit ReadSite)as At.
pose proof(YaN _ _ _ _ At)as T;rewrite Get in T;cbn[snd]in T.
split.
2:{ exact(Y1E en mid x _ _ _ _ _ sel eq_refl(YhT en e mid _ _ _ _ _ sel
(YnN en e _ _ _ _ _ sel eq_refl)
(YcVP sel input ctxt s0 k lower sys e mid ws bs pl rows n bo arr tx log builder msg fence first target value
D M0 Sys At U P Low Top(proj1 Ix)Work Sponge Tk Bk eq_refl Get(N.le_trans _ _ _ Time T)))). }
pose proof Layout as(w0 & q & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof Live as((_ & ((_ & Src) & _) & _) & _).
destruct(live_cache_unique en ws item w0 q(proj1 Cx)(proj1(Src w0 q kb Cache)))as(-> & ->).
pose proof(Move mid x eq_refl eq_refl eq_refl Lm)as((_ & ((Rv & Cv) & _) & _) & _).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cv ws item kb Cache)(conj Gap0(Rv rows0 Alive))))))).
apply(YgX en x ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
pose proof(Yak1 input ctxt s0 k lower sys e mid ws bs pl rows n bo arr tx log builder msg fence first target value
D M0 Sys At U P Low Top(proj1 Ix)Work Sponge Tk Bk eq_refl Get(N.le_trans _ _ _ Time T))as Band.
intros q0 Low0 High0;exact(Band q0 ltac:(lia)High0).
Qed.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Variable sel:word 64->N->Prop.
Definition YgyC(start:S)kb(post last:S)ev rec ca o:Prop:=
exists x exit z v final,
reached after_sender post deploy_checks x /\Ya x(strlit "addr")ca /\
Live ev rec(ev+n2w 112)%w x /\(storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb /\Ykz s x bs tx msg fence first sel) /\
(forall q,w2n rec<=w2n q<w2n ev ->memory x q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj x ev i=Yj post ev i) /\
(exists owns,YZ x bs tx msg fence first owns /\owns ca 24) /\
evaluate(deploy_checks,x)=(Some(panSem.Return v),exit) /\
Yl z=Yl exit /\reached after_sender post gc_t2 z /\
Ya z(strlit "contract_address")ca /\FLOOKUP(locals z)(strlit "deployable")=Some v /\
evaluate(gc_t2,z)=(o,final) /\Yl last=Yl final.

Theorem Ykq8 input ctxt s0 k sys lower kb post last ev rec ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys after_sender post ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->aligned 3 ca ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
YgyG s bs pl rows n bo arr tx log buf address msg fence first lo sel start kb post last ev rec ca o ->
YgyC start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow
(w & fin & At & Key & L & (Stored & Res) & Rec & Fields & (owns & R & Own) & Run & Exit).
destruct(YbO1 w fin o ca(path_mapped _ _ _ _ M At)Key Flow Run)
as(ls & z & val & final & Visit & Addr & Read & Tail & Arg & Eval & End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "deployable")val(set_locals(locals w)z)).
destruct(YjR s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:Yel ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa7.Ydg in E;change(dimword 64)with 18446744073709551616 in *;lia. }
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en
Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(Yiqg sel input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al
(Q8y.YiR start w en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Stored)
(ex_intro _ owns(conj(YgR w en bs tx msg fence first owns eq_refl R)Own))Le Read)
as(x & exit & SiteX & KeyX & Held & Lx & (Sx & Rx0) & Keep & Rest & Done).
pose proof(conj Sx(YhT s en x _ _ _ _ _ sel
(Y1E s w en _ _ _ _ _ sel eq_refl Res)Rx0))as StoredX.
assert(Self:gas_step x x ev)by(repeat split;intros;reflexivity).
destruct(YPc w x x ev rec Fr Gap Keep Self)as(Rx & Fx).
exists x,exit,v,val,final.
refine(conj _(conj KeyX(conj Lx(conj StoredX(conj _(conj _(conj Held(conj Rest(conj Done(conj _(conj Arg(conj _(conj Eval(eq_trans Exit End)))))))))))))).
- exact(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Visit SiteX)).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
- exact(Yn _ _ _ _ _ _ At Tail).
- unfold v;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Loss.
End QbG9.

Module Qcko.
Import alignment.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaA QjB QbjM QbjN Qbdu Qlj QaW Qnu QaG QkW.
Import QDj Qa5x QPY QZi QaV9 Qbxa QbX3 Qf3 QaeS QvN QWp QarQ QbX4 Qamx Qvg Qbdv QDP Qas QY QT QU Qke Qb8 Qan Qap QaD QQ QOR Qab Qai QJ Qac Qag Qaa QaR QN QG Qa7.
Import Qh5 QbG9 QK8 QaVr Qb9 QbYp Qaq Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import SourceSemantics Parameters.
Theorem YkUz sel ws item input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let C:=YeQ o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_ws_storage_root_of)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YG ev ->w2n rec+104<=w2n ev ->Yel ev rec a ->
storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YbB o ws item kb bs pl rows n bo arr tx log builder msg fence first ->
C en ->evaluate(Yh guestFn_ws_storage_root_of,en)=(Some(panSem.Return ret),z) ->
Yb1 en z bs tx msg fence first ->Ykz en z bs tx msg fence first sel.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Source
(((Regions & Cell) & ((Rows & Cache) & Links) & Tables & Target) & Buf & Ga)Run.
destruct Layout as(w & q & items & Work & _ & Placed & _ & Original & _).
destruct(live_cache_unique o ws item w q(proj1 Source)(proj1 Original))as(-> & ->).
pose proof(YkR o ws bs item(proj1 Original)Placed)as(_ & Bound).
assert(Floor:w2n ws<=w2n bs)by lia.
destruct Work as(Front & _ & _ & nib & Nib & Below).
pose proof(eq_trans(YjS input ctxt s0 k sys _ en D Sys Visit)Nib)as Now.
pose proof(YaN _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
destruct(YeK en ev rec(proj1 Cell))as(sp & Sp & Low & Cap).
pose proof(proj1(proj1(proj1 Tables)))as(hp & _ & _ & _ & H & Al & Lim & Bt & Tf & Fm & Mf & Fh & _).
destruct(Ya8T input ctxt s0 k en z lower ws hp nib sp rec ret D(Yn _ _ _ _ _ _ Sys Visit)
U P ltac:(lia)H Al ltac:(lia)Front Now Below Run Low Cap Sp)as(stop & Out).
intros Pass X RX;split;[exact(Pass X RX)|].
intros ptr len q Part _ High Cell0.
destruct RX as(h & _ & _ & _ & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound0).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(Bound0 ptr len Part)as(_ & _ & Top).
apply(window_low _ _ _ _ _ _ Out);unfold YA in Cell0;lia.
Qed.
Theorem Yiqq sel(s t:state 64 HostMemory.HostMemory)key ret bs pl rows n bo arr tx log builder msg fence first:
mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->
YeR s bs 72 20 key ->Ya s(strlit "addr")key ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
Ykz s t bs tx msg fence first sel.
Proof.
intros M RM Q A Run X RX.
pose(O:=fun b len=>YR bs pl rows n bo arr tx log builder fence first b len \/ X b len).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
pose proof(YhY s bs tx msg fence first _ X RM RX)as Tables.
destruct(Ya3I s t key ret bs pl rows n bo arr tx log builder msg fence first M RM Q A Run O Tables BsR TxR MsgR)as(Post & Keep).
split;[exact(Yd4 t bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len q I _ High Cell;apply(Keep msg);split;[unfold YA in Cell;lia|exists ptr,len;exact(conj(or_intror I)Cell)].
Qed.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Variable sel:word 64->N->Prop.
Definition YgyF(start:S)kb(post last:S)ev rec ca o:Prop:=
exists z v final,
reached after_sender post gc_t2 z /\Ya z(strlit "contract_address")ca /\
FLOOKUP(locals z)(strlit "deployable")=Some v /\
Live ev rec(ev+n2w 112)%w z /\(storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb /\Ykz s z bs tx msg fence first sel) /\
(forall q,w2n rec<=w2n q<w2n ev ->memory z q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj z ev i=Yj post ev i) /\
(exists owns,YZ z bs tx msg fence first owns /\owns ca 24) /\
evaluate(gc_t2,z)=(o,final) /\Yl last=Yl final.

Theorem Ykrb input ctxt s0 k sys lower kb post last ev rec ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys after_sender post ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped post ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->aligned 3 ca ->
YgyC s bs pl rows n bo arr tx log buf address msg fence first lo sel start kb post last ev rec ca o ->
YgyF start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Before After Layout M Fr Gap St Al
(x & exit & z & v & final & At & Key & L & (Stored & Res0) & Rec & Fields & (owns & R & Own) & Run & Ez & To & LocalKey & Val & Tail & End).
destruct(YjR s ev rec 112 Fr Gap St eq_refl)as(K & _ & Unt & Lev & _).
assert(Cls:Yel ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa7.Ydg in E;change(dimword 64)with 18446744073709551616 in *;lia. }
destruct Stored as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(YkR x ws bs item(proj1 Cx)Placed)as(Low & Top).
pose proof Layout as(w0 & q0 & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof L as((_ & ((_ & Src) & _) & _) & _).
destruct(live_cache_unique x ws item w0 q0(proj1 Cx)(proj1(Src w0 q0 kb Cache)))as(-> & ->).
set(C:=Live ev rec(ev+n2w 112)%w).
set(Hold:=fun u:S=>YZ u bs tx msg fence first owns).
set(Ok:=fun u:S=>C u /\Hold u /\Ykz s u bs tx msg fence first sel /\Yqz x u ws bs /\forall q,w2n rec<=w2n q ->memory u q=memory x q).
assert(Move:forall a b:S,Yl b=Yl a ->Ok a ->Ok b).
{ intros a b E(I & H & Px & Band & Keep).
refine(conj(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ a b Fr Gap Cls Before After
(f_equal(@Yx HostMemory.HostMemory)E)(f_equal(@memaddrs 64 HostMemory.HostMemory)E)(f_equal(@be 64 HostMemory.HostMemory)E)I)
(conj(YgR a b _ _ _ _ _ _ E H)(conj(Y1E s a b _ _ _ _ _ sel E Px)(conj _ _)))).
{ intros q LB HB;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Band q LB HB)). }
intros q Q;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Keep q Q)). }
assert(Initial:Ok x)by exact(conj L(conj R(conj Res0(conj(fun _ _ _=>eq_refl)(fun _ _=>eq_refl))))).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Result:Ok exit).
{ destruct(YamE _ _ _ _ _ _(reached_root _ _) (proj1 Mx)Key Run)
as[Same|(m & y & a & b & r & q & Mark & Em & Km & Write & Root & Ea & Read & Eb)].
- exact(Move x exit Same Initial).
- destruct(Move x m Em Initial)as(Lm & Rm & Pm & Bm & High).
pose proof Lm as((_ & _ & ((Ix & _) & _) & _) & _).
destruct(YST m bs tx msg fence first ca(ex_intro _ owns(conj Rm Own))Al(proj2(proj2 Ix)))as(_ & Kb).
destruct(deploy_mark m y r s ev rec _ bs pl rows n bo arr tx log buf address msg fence first lo ca
(path_mapped _ _ _ _ Mx Mark)Before After Fr Gap Cls Km Kb Lm Write)as(Res & Hy & Ly).
pose proof(Yck0 ws m y ca r bs pl rows n bo arr tx log builder msg fence first
(path_mapped _ _ _ _ Mx Mark)(proj1 Ix)Kb Km Write Low Top)as By.
pose proof(YhT s m y _ _ _ _ _ sel Pm
(Yiqq sel m y ca r bs pl rows n bo arr tx log builder msg fence first
(path_mapped _ _ _ _ Mx Mark)(proj1 Ix)Kb Km Write))as Py.
assert(Oy:Ok y)by exact(conj Ly(conj(Res owns Rm)(conj Py(conj(fun c l h=>eq_trans(By c l h)(Bm c l h))(fun c Q=>eq_trans(Hy c Q)(High c Q)))))).
destruct(Move y a Ea Oy)as(La & Ra & Pa & Ba & Ha).
destruct(root_paid input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Root))U P Time Floor Before After Fr Gap Cls Layout La Read)
as(Held & Hb & Lb).
pose proof(Yc65 ws item input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Root))U P Time Floor Before After Fr Gap Cls Layout Cache La Read)as Bb.
pose proof(YhT s a b _ _ _ _ _ sel Pa
(YkUz sel ws item input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo
D Sys(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ At Root))U P Time Floor Before After Fr Gap Cls Layout Cache La Read Held))as Pb.
exact(Move b exit Eb(conj Lb(conj(Held owns Ra)(conj Pb(conj(fun c l h=>eq_trans(Bb c l h)(Ba c l h))(fun c Q=>eq_trans(Hb c Q)(Ha c Q))))))). }
destruct(Move exit z Ez Result)as(Lz & Rz & Pz & Bz & Keep).
assert(Self:gas_step z z ev)by(repeat split;intros;reflexivity).
destruct(YPc x z z ev rec Fr Gap Keep Self)as(Rx & Fx).
exists z,v,final;refine(conj To(conj LocalKey(conj Val(conj Lz(conj _(conj _(conj _(conj(ex_intro _ owns(conj Rz Own))(conj Tail End))))))))).
- split;[|exact Pz]. pose proof Lz as((_ & ((R1 & C1) & _) & _) & _).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(C1 ws item kb Cache)(conj Gap0(R1 rows0 Alive))))))).
apply(YgX x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
intros q Low0 High0;exact(Bz q ltac:(lia)High0).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
Qed.
End Loss.
End Qcko.

Module QcJN.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 Qkh QDj QhC QE0 QPl QbJ7 Qf3 QaeS QazK QvN QJ3 QWp QarQ QeD Qb9 Qa9H Qa5C QbrB Qamx Qvg QDP Qas QT QU Qb8 Qan Qap Qaj QaD Qhk QQ Qa6 QOR Qai QJ QaW Qac Qag Qaa QaR QN QkW QG Qad Qa7.
Import QbeR QbTG QK8 Qaq.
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

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem Yj1z sel input ctxt s0 k sys lower kb ev rec(x t:S)rv addr ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let a:=(ev+n2w 112)%w in let nonce:=Yh guestFn_increment_nonce in
reached QG.entry_call start main sys ->reached main sys nonce x ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
mapped x ->Ya x(strlit "addr")addr ->Ycv bs tx msg fence first x addr ->
Live ev rec a x ->(exists owns,YZ x bs tx msg fence first owns /\owns ca 24) ->
evaluate(nonce,x)=(Some(panSem.Return rv),t) ->
exists u last v,
reached nonce x(Yh guestFn_modify_state_commit)u /\Ya u(strlit "addr")addr /\
Ycv bs tx msg fence first u addr /\Live ev rec a u /\Ykz x u bs tx msg fence first sel /\storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb /\(exists owns,YZ u bs tx msg fence first owns /\owns ca 24) /\
(forall q,w2n rec<=w2n q ->memory u q=memory x q) /\
evaluate(Yh guestFn_modify_state_commit,u)=(Some(panSem.Return v),last) /\Yl t=Yl last.
Proof.
intros D start main a nonce Sys Site U P Time Floor Order Before After Layout Stored Fr Gap Stack M Arg Mode L(owns & R & Own)Run.
destruct(YjR s ev rec 112 Fr Gap Stack eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Clear:Yel ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }

assert(Read:forall g z val,reached nonce x(Yh guestFn_get_account)g ->
Yl g=Yl x ->Ya g(strlit "addr")addr ->
evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->
Live ev rec a z /\YeG g z bs tx msg fence first /\
forall q,w2n rec<=w2n q ->memory z q=memory g q).
{ intros g z val Visit E Addr Get.
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After(f_equal(@Yx _)E) (f_equal(@memaddrs 64 _)E) (f_equal(@be 64 _)E)L)as Le.
destruct Mode as[Mode|Mode].
2:{ pose proof(Yn _ _ _ _ _ _ Site Visit)as Path.
pose proof(Yb2 x g bs tx msg fence first addr(Ya1 x g _ _ _ _ _ E)Mode)as Key.
destruct(Y8T input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr(proj1 Key) (proj2(proj2 Key))Le Get)as(_ & Lz & High).
refine(conj Lz(conj _ High)).
destruct Le as(((Reg & St & _) & (_ & aa & ak & Linked) & (Ix & Fields & _) & _) & _).
destruct(YkJ g bs tx msg fence first addr Key(proj2(proj2(proj1 Ix))))as(Tk & Bk).
destruct(YeK g ev rec St)as(sp & Sp & Low & Cap).
destruct(YaDJ input ctxt s0 k sys g z addr val ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak
D Sys Path U P Time Floor Order Ix Addr Tk Bk Fields Fr Linked Sp ltac:(lia)Get)as(_ & _ & _ & _ & Preserve & _).
intros own Init;exists own;exact(conj(Preserve own Init)(fun _ _ H=>H)). }
assert(KeyArg:YdQ g bs tx addr).
{ destruct Mode as[Low|Hi];[|now left].
destruct Le as((_ & _ & (Ix & _) & _) & _).
exact(Yog g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Low). }
pose proof(Yn _ _ _ _ _ _ Site Visit)as Path.
split.
- exact(Yasl input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr
D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Get).
- pose proof(YaN _ _ _ _ Path)as End;rewrite Get in End;cbn[snd]in End.
destruct Le as(((Reg & St & _) & _ & (Ix & _) & _) & _).
pose proof(proj1 Ix)as(RM & Code & Reads).
destruct(YfL g bs tx addr Reads KeyArg)as(Kp & Kb).

exact(Y4R input ctxt s0 k g z val lower ev rec bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys Path)U P Get ltac:(lia)St RM Floor addr Kp Kb Addr). }
unshelve epose proof(Yb4t x t rv addr M Arg _ Run)as Case.
2: destruct Case
as(g & z & val & u & last & v & hp & top & Visit & E & Addr & Get & At & Key & Out & Edit & End).
{ intros g z val Visit E Addr Get.
pose proof(proj1(Read g z val Visit E Addr Get))as((_ & _ & ((Iy & _) & _) & _) & _).
destruct(proj1 Iy)as(ptr & old & fresh & warm & Ptr & Align & Lim & _).
exists ptr;auto. }
destruct(Read g z val Visit E Addr Get)as(Mid & Preserve & High).
destruct(Ybe8 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a
Lev Fr Gap Floor Before After start kb Layout z u hp top Out Mid)as(Keep & Finish).
destruct(Preserve owns(YgR x g bs tx msg fence first owns E R))as(more & Rz & Ext).
assert(KeyU:Ycv bs tx msg fence first u addr).
{ apply(YgF z u _ _ _ _ _ addr Keep).
apply(Yk7 bs tx msg fence first g z addr Preserve).
exact(YgF x g _ _ _ _ _ addr(Ya1 x g _ _ _ _ _ E)Mode). }
assert(HeldU:Ykz x u bs tx msg fence first sel).
{ refine(YhT x g u _ _ _ _ _ sel(YnN x g _ _ _ _ _ sel E)_).
refine(YhT g z u _ _ _ _ _ sel _ _).
2:{ intros X RX;split;[exact(Keep X RX)|].
intros ptr len q Part _ HighQ CellQ.
destruct RX as(h & _ & _ & _ & H & _ & _ & BT & TF & FM & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
pose proof(fresh_old _ _ _ _ Out)as Ptr0.
unfold Yo in H,Ptr0;rewrite H in Ptr0;injection Ptr0 as <-.
destruct(Fit ptr len Part)as(_ & _ & Bound).
apply(fresh_low _ _ _ _ Out);unfold YA in CellQ;lia. }
pose proof Stored as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(YkR x ws bs item(proj1 Cx)Placed)as(Low & Top).
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After(f_equal(@Yx _)E) (f_equal(@memaddrs 64 _)E) (f_equal(@be 64 _)E)L)as Le.
pose proof Le as((_ & _ & (Ix & _) & _) & _).
pose proof(Yn _ _ _ _ _ _ Site Visit)as Path.
pose proof(YaN _ _ _ _ Path)as T;rewrite Get in T;cbn[snd]in T.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct Mode as[Mode|Mode].
+ assert(KeyArg:YdQ g bs tx addr).
{ destruct Mode as[Lo|Hi];[exact(Yog g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Lo)|now left]. }
destruct(YfL g bs tx addr(proj2(proj2(proj1 Ix)))KeyArg)as(Kp & Kb).
exact(YaWC sel input ctxt s0 k g z val lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Sys Path)U P Get(N.le_trans _ _ _ Time T) (proj1(proj1 Ix))Floor addr Kp Kb Addr).
+ pose proof(Yb2 x g bs tx msg fence first addr(Ya1 x g _ _ _ _ _ E)Mode)as Held.
destruct(YkJ g bs tx msg fence first addr Held(proj2(proj2(proj1 Ix))))as(Kp & Kb).
exact(YcVP sel input ctxt s0 k lower sys g z ws bs pl rows n bo arr tx log builder msg fence first addr val
D M0 Sys Path U P Low Top(proj1(proj1 Ix))Work Floor Kp Kb Addr Get(N.le_trans _ _ _ Time T)). }
assert(Ready:storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ destruct Stored as(ws & item & items & Work & PW & Placed & LL & Cx & _).
destruct(YkR x ws bs item(proj1 Cx)Placed)as(Low & Top).
pose proof Layout as(w0 & q & rows0 & _ & _ & _ & _ & Cache & Gap0 & Alive).
pose proof L as((_ & ((_ & Src) & _) & _) & _).
pose proof Finish as((_ & ((R1 & C1) & _) & _) & _).
destruct(live_cache_unique x ws item w0 q(proj1 Cx)(proj1(Src w0 q kb Cache)))as(-> & ->).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(C1 ws item kb Cache)(conj Gap0(R1 rows0 Alive))))))).
apply(YgX x u ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
pose proof Mid as((_ & _ & ((Iy & _) & _) & _) & _).
destruct(proj1 Iy)as(ptr & old & fresh & warm & Ptr & Align & Lim & BT & TF & FM & MF & FH & _).
pose proof(fresh_old _ _ _ _ Out)as Ptr0.
unfold Yo in Ptr,Ptr0;rewrite Ptr in Ptr0;injection Ptr0 as <-.
intros q0 Low0 High0.
rewrite(fresh_low _ _ _ _ Out q0 ltac:(pose proof(proj1 Work);lia)ltac:(lia)).
rewrite <-(f_equal memory E:memory g=memory x).
pose proof(Ykp s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g
Fr Gap Clear Before After(f_equal(@Yx _)E) (f_equal(@memaddrs 64 _)E) (f_equal(@be 64 _)E)L)as Le.
pose proof Le as((_ & _ & (Ix & _) & _) & _).
pose proof(Yn _ _ _ _ _ _ Site Visit)as Path.
pose proof(YaN _ _ _ _ Path)as T;rewrite Get in T;cbn[snd]in T.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
enough(Band:Yqz g z ws bs)by exact(Band q0 ltac:(lia)High0).
destruct Mode as[Mode|Mode].
+ assert(KeyArg:YdQ g bs tx addr).
{ destruct Mode as[Lo|Hi];[exact(Yog g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Lo)|now left]. }
destruct(YfL g bs tx addr(proj2(proj2(proj1 Ix)))KeyArg)as(Kp & Kb).
exact(YaVI input ctxt s0 k sys g z val lower ws bs pl rows n bo arr tx log builder msg fence first
D Sys Path U P Get(N.le_trans _ _ _ Time T)Work Floor addr Kp Kb Addr Low Top(proj1(proj1 Ix))).
+ pose proof(Yb2 x g bs tx msg fence first addr(Ya1 x g _ _ _ _ _ E)Mode)as Held.
destruct(YkJ g bs tx msg fence first addr Held(proj2(proj2(proj1 Ix))))as(Kp & Kb).
exact(Yak1 input ctxt s0 k lower sys g z ws bs pl rows n bo arr tx log builder msg fence first addr val
D M0 Sys Path U P Low Top(proj1(proj1 Ix))Work Floor Kp Kb Addr Get(N.le_trans _ _ _ Time T)). }
exists u,last,v.
refine(conj At(conj Key(conj KeyU(conj Finish(conj HeldU(conj Ready(conj(ex_intro _ more(conj(Keep more Rz)(Ext ca 24 Own))) (conj _(conj Edit End))))))))).
destruct(YeK s ev rec Stack)as(sp & _ & Low & Cap).
intros q Bound;rewrite(fresh_high _ _ _ _ Out q ltac:(lia)),(High q Bound).
exact(f_equal(fun st:S=>memory st q)E).
Qed.
End Loss.
End QcJN.

Module Qckp.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjB QhC Qau2 Qaht Qh0 Qf3 QvN QWp QeD Q8u Qvg QYe Quw QDP Qas QT QBZ QU Qp7 QaK Qap QGB QaD QQ Qa6 QJ Qaa QN QG Qaz.
Import Qbif Qbnt QAs.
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

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Theorem YggJ input ctxt s0 k d kb ev rec(u t:S)v addr:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yz d ->
reached Yz d(Yh guestFn_modify_state_commit)u ->
mapped start ->w2n(YE bs)+64<=w2n log ->Yah bs tx ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YG ev ->w2n rec+104<=w2n ev ->mapped u ->Ya u(strlit "addr")addr ->Ycv bs tx msg fence first u addr ->
Live ev rec(ev+n2w 112)%w u ->
evaluate(Yh guestFn_modify_state_commit,u)=(Some(panSem.Return v),t) ->
Yrk u t bs tx msg fence first.
Proof.
intros D start Site Path M0 High Order Before After Layout Stored Fr Gap M Arg Key LiveU Run.
destruct LiveU as(((_ & Stack & _) & ((Rows & Cache) & _) & ((Ix & _) & Fields & Links) & _) & _).
destruct Layout as(ws & item & L & Work & PW & Placed & LL & Cx & Sep & Seed).
destruct Stored as(w & q & items & _ & _ & Pu & _ & Cu & _).
destruct(live_cache_unique u ws item w q(proj1(Cache ws item kb Cx))(proj1 Cu))as(-> & ->).
pose proof(Rows L Seed)as At.
destruct(Y16 u bs pl rows n bo arr tx log buf address msg fence first lo L At Ix Fields Links)
as((RM & Index & Floor & All) & J).
pose proof At as(prior & (rn & _ & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _) & _).
pose proof Dir as(_ & _ & _ & _ & _ & _ & _ & Cap & _).
pose proof RM as(h & old & fresh & warm & Ptr & _ & Limit & Positive & Tx & Fence & Fits & Bound & B & T & _).
destruct(Ylm input ctxt s0 k d _ u D Site Path)as(base & BG & K).
rewrite B in BG;injection BG as <-.
assert(Kind:Yol tx addr \/Yb4 u bs tx msg fence first addr).
{ destruct Key as[[Older|Upper]|Made];[left;left;lia|left;right;exact Upper|now right]. }
destruct Kind as[SepKey|Created].
- exact(proj2(YbEH u t bs pl rows n bo arr tx log builder msg fence first v addr
M RM Index Floor All Order K Before After J Cap Arg SepKey Run)).
- exact(proj2(Ydph u t bs pl rows n bo arr tx log builder msg fence first v addr
M RM Index Floor All Order K Before After J Cap Arg Created Run)).
Qed.
End Loss.
End Qckp.

Module Qc3x.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbrA Qbun Qa5x QPY QbeP QaEJ.
Import QGw QIQ QZi QbrM Qaht QazL QE0 QFO Qcbq Qcbr QPb QWp QbKf QeD Qb9 Qvg Q8y Qas QY QT QU Qb8 Qan QaK QZ Qap QaD QQ Qa6 Qab Qai QJ Qac Qag Qaa QaR QN QkW QdY QG Qaz.
Import Qcko QK8 QaKi QaVr QcJN Qckp.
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

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Variable sel:word 64->N->Prop.
Definition YgyQ(start:S)kb(post last:S)ev rec ca o:Prop:=
exists hit en fin rv after stop addr,
reached after_sender post(Yh guestFn_increment_nonce)en /\
Ya en(strlit "addr")addr /\Ycv bs tx msg fence first en addr /\
Live ev rec(ev+n2w 112)%w en /\Ykz s en bs tx msg fence first sel /\storage_layout start en bs pl rows n bo arr tx log buf address msg fence first lo kb /\
(forall q,w2n rec<=w2n q<w2n ev ->memory en q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj en ev i=Yj post ev i) /\
(exists owns,YZ en bs tx msg fence first owns /\owns ca 24) /\
evaluate(Yh guestFn_increment_nonce,en)=(Some(panSem.Return rv),fin) /\
Yl after=Yl fin /\Ya after(strlit "contract_address")ca /\
Ya after(strlit "sender_address")addr /\
reached after_sender post(nonce_tail hit)after /\evaluate(nonce_tail hit,after)=(o,stop) /\
Yl last=Yl stop.

Theorem Ykrp start kb(x z last:S)ls rt val addr ev rec ca o:
code x=Yi ->
QJ.entry_call x(strlit "get_account")sender_args(Yh guestFn_get_account)ls rt ->
Ya(set_locals ls(dec_clock x))(strlit "addr")addr ->Ycv bs tx msg fence first s addr ->
let post:=set_var(strlit "sender")val(set_locals(locals x)z)in
mapped post ->YG ev ->w2n rec+104<=w2n ev ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->
YgyF s bs pl rows n bo arr tx log buf address msg fence first lo sel start kb post last ev rec ca o ->
YgyQ start kb post last ev rec ca o.
Proof.
intros C Ent A Key post M Fr Gap Before After F
(p & v & final & At & CA & Val & L & (Stored & Res) & Rec & Fields & (owns & R & Own) & Run & End).
pose proof(Ybpo x z p ls rt val addr C Ent A(proj1 M)At)as Sender.
pose proof(path_mapped _ _ _ _ M At)as Mp.
pose proof(proj1(proj2(proj1(proj1 L))))as St.
destruct(nonce_route p final ev o Mp(proj1(proj1 St))F Run)as(hit & u & stop & To & Step & Loc & Arm & Exit).
assert(K:Ya u(strlit "sender_address")addr)by(unfold Ya;rewrite Loc by(right;reflexivity);exact Sender).
destruct(YawX u stop hit addr o(path_mapped _ _ _ _ Mp To)K F Arm)
as(en & fin & rv & after & Site & Init & Arg & Body & Out & Names & Next & Tail).
assert(G:gas_step p en ev).
{ destruct Step as(G & D & B & W).
refine(conj(eq_trans(f_equal(@globals 64 HostMemory.HostMemory)Init)G)
(conj(eq_trans(f_equal(@memaddrs 64 HostMemory.HostMemory)Init)D)
(conj(eq_trans(f_equal(@be 64 HostMemory.HostMemory)Init)B)_))).
intros q I;exact(eq_trans(f_equal(fun st:S=>memory st q)Init)(W q I)). }
destruct(YafZ s bs pl rows n bo arr tx log buf address msg fence first lo ev rec p en Fr Gap Before After G L)as(Le & _ & Hold).
destruct(YPc p p en ev rec Fr Gap(fun _ _=>eq_refl)G)as(Re & Fe).
pose proof(Yn _ _ _ _ _ _ At To)as Here.
pose proof(YWA start p en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(Yaf0 p en ev Fr G)Stored)as Storage.
pose proof(YhT s p en _ _ _ _ _ sel Res
(Yad3 p en _ _ _ _ _ sel(Yaf0 p en ev Fr G)))as ResE.
exists hit,en,fin,rv,after,stop,addr.
split;[exact(Yn _ _ _ _ _ _ Here Site)|].
refine(conj Arg(conj(Yk7 bs tx msg fence first s en addr(proj1(proj1(proj1 Le)))Key)(conj Le(conj ResE(conj Storage(conj _(conj _(conj(ex_intro _ owns(conj(Hold owns R)Own))
(conj Body(conj Out(conj _(conj _(conj(Yn _ _ _ _ _ _ Here Next)(conj Tail(eq_trans End Exit))))))))))))))).
- intros i I;exact(eq_trans(Re i I)(Rec i I)).
- intros i I;exact(eq_trans(Fe i I)(Fields i I)).
- unfold Ya;rewrite Names,Loc by(left;reflexivity);exact CA.
- unfold Ya;rewrite Names;exact K.
Qed.
End Loss.

Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Variable sel:word 64->N->Prop.
Definition Yj1y(start:S)kb(post last:S)ev rec ca o(hit:bool):Prop:=
exists u after stop addr,
Live ev rec(ev+n2w 112)%w u /\(forall q,w2n rec<=w2n q<w2n ev ->memory u q=memory post q) /\
(forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj u ev i=Yj post ev i) /\
(exists owns,YZ after bs tx msg fence first owns /\owns ca 24) /\
Ybu after bs pl rows n bo arr tx log builder msg fence first /\
Yaw after ev rec /\Ykz s after bs tx msg fence first sel /\
storage_layout start after bs pl rows n bo arr tx log buf address msg fence first lo kb /\
YmK s after bs pl rows n bo arr tx log buf address msg fence first lo kb /\
(forall q,w2n rec<=w2n q ->memory after q=memory u q) /\
YmC u after bs tx msg fence first /\
Ya after(strlit "contract_address")ca /\Ya after(strlit "sender_address")addr /\
Ycv bs tx msg fence first after addr /\
reached after_sender post(nonce_tail hit)after /\evaluate(nonce_tail hit,after)=(o,stop) /\
Yl last=Yl stop.

Theorem Ykrr input ctxt s0 k sys lower kb ev rec(post last d:S)ca o:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys Yz d ->
reached Yz d after_sender post ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
mapped start ->w2n(YE bs)+64<=w2n log ->mapped post ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
YgyQ s bs pl rows n bo arr tx log buf address msg fence first lo sel start kb post last ev rec ca o ->
exists hit,Yj1y start kb post last ev rec ca o hit.
Proof.
intros D start main Sys Dispatch Body U P Time Floor Order Before After Layout M0 KeyGap Mp Fr Gap Stack
(hit & en & fin & rv & after & stop & addr & Site & Arg & Key & L & Res & Stored & Rec & Fields & R & Run & Out & CA & Sender & Next & Tail & End).
pose proof(path_mapped _ _ _ _ Mp Site)as M.
pose proof(Yn _ _ _ _ _ _ Body Site)as Path.
destruct(Yj1z s bs pl rows n bo arr tx log buf address msg fence first lo sel input ctxt s0 k sys lower kb ev rec en fin rv addr ca
D Sys(Yn _ _ _ _ _ _ Dispatch Path)U P Time Floor Order Before After Layout Stored Fr Gap Stack M Arg Key L R Run)
as(u & t & v & At & A & KeyU & Lu & Ry & StoredU & (owns & Ru & Own) & Hi & Edit & Finish).
pose proof(YggJ s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D(Yn _ _ _ _ _ _ Sys Dispatch) (Yn _ _ _ _ _ _ Path At)M0 KeyGap Order Before After Layout StoredU
Fr Gap(path_mapped _ _ _ _ M At)A KeyU Lu Edit)as Rel.
destruct(Ydbd s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D(Yn _ _ _ _ _ _ Sys Dispatch) (Yn _ _ _ _ _ _ Path At)M0 KeyGap Order Before After Layout StoredU
Fr Gap(path_mapped _ _ _ _ M At)A KeyU Lu Edit)as(StoredT & Step).
destruct(Ybw0 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr
D(Yn _ _ _ _ _ _ Sys Dispatch) (Yn _ _ _ _ _ _ Path At)Order Before After Layout
Fr Gap(path_mapped _ _ _ _ M At)A KeyU Lu Edit)as(Tables & St & (Keep & Msg & Marks) & High).
pose proof(eq_trans Out Finish)as E.
pose proof(f_equal(@Yx _)E:Yx after=Yx t)as Data.
pose proof(YeA u t after bs tx msg fence first Keep
(Ya1 t after _ _ _ _ _ E))as Pres.
exists hit,u,after,stop,addr.
split;[exact Lu|];split.
- intros i I;exact(eq_trans(Hi i(proj1 I)) (Rec i I)).
- split.
+ intros i I;refine(eq_trans(Hi _ _) (Fields i I)).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+ split;[exists owns;exact(conj(Pres owns Ru)Own)|].
split;[exact(Yeb t after _ _ _ _ _ _ _ _ _ _ _ _ Data(f_equal memaddrs E)(f_equal be E)Tables)|].
split;[exact(Yei t after ev rec Data St)|].
split.
{ refine(Y1E s t after _ _ _ _ _ sel E
(YhT s u t _ _ _ _ _ sel(YhT s en u _ _ _ _ _ sel Res Ry)_)).
intros X RX;destruct(Rel X RX)as(Rt & Fix0);split;[exact Rt|intros ptr len q Part _ H Cell;exact(Fix0 ptr len Part H q Cell)]. }
split;[exact(YiR start t after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E StoredT)|].
split.
{ refine(Y5P s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After t after _ Step).
change(QPb.Yk5(Yl t)(Yl after));rewrite E;repeat split;intros;reflexivity. }
split.
* destruct(YeK s ev rec Stack)as(sp & _ & Low & Cap).
intros q Bound;rewrite(f_equal memory E:memory after=memory t);apply High;lia.
* split.
-- refine(conj Pres(conj _(proj2(Ygl t after tx msg E)Marks))).
intros i I;exact(eq_trans(f_equal(fun st:S=>Yj st msg i)E)(Msg i I)).
-- exact(conj CA(conj Sender(conj(YgF u after bs tx msg fence first addr Pres KeyU)(conj Next(conj Tail End))))).
Qed.

End Loss.
End Qc3x.

Module QdAE.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import alignment.
Import QaUD QbGX Qbun Qa5y Qbrw QbDv Qbrx QhC Qbum QbeP QblI QbrM QbGY QbKv Qbry QbpT Qbxa Qaht QFO QbKw QbjQ QaEJ QY QU Qau Qia Qqa QZ QawO QbY Qa6 QdY Qjp.
Import QcJM QcJL Qc3w Qc3x Qcvl Qcvm Qcvn QbG9 Qcko QaKi.
Import QDj Qqx QaJh QLy Q0F QbTE QbYE Qbxb QauF Qbxc Q1H QaeS QiF QWp QSD QaE6 Q4v QKJ Qvg Q8y QaIQ QVK Qas QT Qke Qb8 Qan QaK QbF Qap QaE Qgx QuH QaD QaV Qpb QUu Qkl QaM QQ QaQ Qbp Qab Qai QcO Qcf QJ Qac Qag Qaa QN QG Qaz Qa7.
Import QeD.
Import Q5W QbS Qcc.
Import QaDT QaSC.
Import Qcvj QbnD QK8 Qaxv Qbr.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YijU sel op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n(YE bs)+64<=w2n log ->Yelu start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YelW sel start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap Next. unfold YelW.
intros second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep Stack Target Logs(tail & root & stack & Chain & Nest)Early Exec Eq Path0 Enter At0 Out
Live Keep Up Read LP Body Flow
(x & ls' & rt' & z & val & last & addr & Caller & Xsite & Clear & Xentry & Visit & A & Key & Got & Post & Tail & Exit)Initial.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Site LocalHit)At0)as At.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Me.
pose proof(path_mapped _ _ _ _ Me Post)as Mp.
pose proof(Yjqd s bs pl rows n bo arr tx log buf address msg fence first lo
sel input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout
Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got LP)as SenderStep.
pose proof(Ycj9 s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout
Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got LP)as Fresh.
destruct(YaDu s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout
Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got)as(LivePost & Record & Fields & Zero & Preserve & Transfer).
pose proof(YhT s pre _ _ _ _ _ _ sel(proj2 Initial)SenderStep)as Wpost.
assert(Write:forall ev0 rec0 q,YeQ s bs pl rows n bo arr tx log buf address msg fence first lo ev0 rec0(ev0+n2w 112)%w q ->
Ykz s q bs tx msg fence first sel ->
YarL s q bs pl rows n bo arr tx log buf address msg fence first lo kb sel).
{ intros ev0 rec0 q((_ & ((Data & _) & _)) & _)Res;split;[|exact Res].
intros ws item labels _ _ Rows Cache;exact(conj(proj1 Data labels Rows)(proj2 Data ws item kb Cache)). }
destruct(YcUI _ _ ev rec o Mp Fr Sep(proj1(proj2(proj1(proj1 LivePost))))Flow Tail)as[(Refund & Steps)|Warm].
- assert(F:YaU r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(YaAx u en mid y _ last ev rec r Me Fr Sep F Out Exit Refund Steps)as(St & Back).
split;[exact(Yc4U s _ y bs pl rows n bo arr tx log buf address msg fence first lo kb sel Before After(Write ev rec _ LivePost Wpost)Back)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St)))).
- pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Site LocalHit)))as Mh.
destruct(YaT9 h u x z second ls rt val Mh Path0 Enter Caller)as(prior & ca & Cut & Hp & Room & Limit & LocalKey).
pose proof(Early prior Cut)as BeforeAlloc.
destruct(proj2(proj2 BeforeAlloc))as(q & fp & sp & (Q & _) & _ & Bound & _ & _ & _ & Align & _).
pose proof(Yc7 prior ca q Hp Q)as Equal;subst q.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yad _ _ _ D);reflexivity. }
pose proof(YGm start _ Yz M Base ltac:(vm_compute;reflexivity)
(Yn _ _ _ _ _ _ Sys Site))as Scratch.
pose proof(proj1(proj1(proj2(proj2(proj1 BeforeAlloc)))))as PriorHandle.
destruct BeforeAlloc as((_ & (_ & aa & ak & Link) & ((_ & Handle & _) & _) & _) & _).
assert(ScratchH:YbY h Yc3 Yc2 YF).
{ unfold YbY;rewrite(f_equal globals H:globals h=globals s);exact Scratch. }
pose proof(proj1(proj1(proj2(proj2(proj1 Live)))))as PreHandle.
destruct(YaZc h u prior pre ca second bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
Mh ScratchH Path0 Cut Exec Hp(Room Bound)Floor PriorHandle PreHandle)as(owns & R & Own).
destruct(Preserve owns R)as(more & Rp & Ext).
destruct(YaUo h u prior pre ca second bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev aa ak
Mh ScratchH Path0 Cut Exec Hp(Room Bound)Fr Floor Link Handle)as(Allocated & Safe).
pose proof(Ykq2 s bs pl rows n bo arr tx log buf address msg fence first lo sel input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys(Yn _ _ _ _ _ _ At Post)U P Time Floor Order Before After
Layout Mp Fr Sep Stack Align Flow
(Ykrx s bs pl rows n bo arr tx log buf address msg fence first lo sel start kb _ last ev rec ca o Mp Fr Sep Stack
Before After LocalKey(Transfer ca Safe)LivePost Flow(ex_intro _ more(conj Rp(Ext ca 24 Own)))Fresh Wpost Warm))as Alive.
destruct(Ykrf s bs pl rows n bo arr tx log buf address msg fence first lo sel start kb _ last ev rec ca o
Mp Fr Sep Before After Flow Alive)as[(v & Lv & Sv & Rec & Handles & Reject & Path)|Deploy].
{ assert(F:YaU r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(YaAx u en mid y v last ev rec r Me Fr Sep F Out Exit Reject Path)as(St & Back).
split;[exact(Yc4U s _ y bs pl rows n bo arr tx log buf address msg fence first lo kb sel Before After(Write ev rec _ Lv(proj2 Sv))Back)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St)))). }
assert(OriginKey:Ycv bs tx msg fence first s addr).
{ destruct Target as(pm0 & addr0 & P0 & A0 & K0 & Loc).
destruct Key as(_ & pm & Ptr & MsgAt).
pose proof Live as(((_ & _ & _ & Slot) & _ & _ & Msg & High) & _).
unfold Yj in P0,A0,Slot,Ptr,MsgAt.
rewrite <-(f_equal memory Eq:memory pre=memory en)in Ptr,MsgAt.
rewrite Slot,P0 in Ptr;injection Ptr as <-.
assert(F:Yj pre pm0 32=Yj s pm0 32)by(destruct Loc as[->|Top];[exact Msg|apply High;exact Top]).
unfold Yj in F;rewrite F,A0 in MsgAt;now injection MsgAt as <-. }
pose proof(Ykq8 s bs pl rows n bo arr tx log buf address msg fence first lo sel input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys(Yn _ _ _ _ _ _ At Post)U P Time Floor Order Before After
Layout Mp Fr Sep Stack Align Flow Deploy)as Checks.
pose proof(Ykrb s bs pl rows n bo arr tx log buf address msg fence first lo sel input ctxt s0 k sys lower kb _ last ev rec ca o
D Sys(Yn _ _ _ _ _ _ At Post)U P Time Floor Before After
Layout Mp Fr Sep Stack Align Checks)as Collision.
pose proof(Ykrp s bs pl rows n bo arr tx log buf address msg fence first lo sel start kb x z last ls' rt' val addr ev rec ca o
(proj1(path_mapped _ _ _ _ Me Xsite))Xentry A OriginKey Mp Fr Sep Before After Flow Collision)as Nonce.
destruct(Ykrr s bs pl rows n bo arr tx log buf address msg fence first lo sel input ctxt s0 k sys lower kb ev rec _ last s ca o
D Sys Site(Yn _ _ _ _ _ _ LocalHit(Yn _ _ _ _ _ _ At0 Post))
U P Time Floor Order Before After Layout M KeyGap Mp Fr Sep Stack Nonce)
as(hit & entry & after & stop & sender & LiveU & Band & Slots & Held & Tables & St & Wafter & Stored & Step & High & Heap & CA & Sender & KeyA & NextA & RunA & Final).
destruct hit.
{ pose proof(path_mapped _ _ _ _ Mp NextA)as Ma.
pose proof(Ya24 after stop ev rec o Ma Fr Sep St Flow RunA)as Rf.
pose proof(YcLK after stop ev rec o Ma Fr Sep St Flow RunA)as Pf.
assert(F:YaU r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(YaAx u en mid y after stop ev rec r Me Fr Sep F Out(eq_trans Exit Final)Rf Pf)as(Sy & Back).
split;[exact(Yc4U s _ y bs pl rows n bo arr tx log buf address msg fence first lo kb sel Before After(conj Step Wafter)Back)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 Sy)))). }
pose proof(Early prior Cut)as((_ & _ & (((RM & _) & _) & _) & _) & _).
pose proof(YaUi prior after bs tx msg fence first ca pl rows n bo arr log(BuilderKeyBuffer buf)RM Hp Align Held)as Owner.
assert(Hi:forall i,i<=216 ->Yj after ev i=Yj entry ev i).
{ intros i Small;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
enough(Ok:(YmK s y bs pl rows n bo arr tx log buf address msg fence first lo kb /\
QAs.Yrk after y bs tx msg fence first) /\
(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Yce y)).
{ destruct Ok as((Last & Rel) & Err);split;[split;[exact Last|]|exact Err].
refine(YhT s after y _ _ _ _ _ sel Wafter _).
intros X RX;destruct(Rel X RX)as(Ry & Words);split;[exact Ry|intros ptr len q Part _ H0 Cell;exact(Words ptr len Part H0 q Cell)]. }
refine(Next second h y r ev rec after stop o ca sender K LocalHit H Run Fl End
(Ya3p _ _ _ _ _ _ _ Out Body(eq_trans Exit Final))
(Yn _ _ _ _ _ _ At0(Yn _ _ _ _ _ _ Post NextA))RunA Flow Fr Lo Sep St Tables Sender KeyA CA Owner _ _ _ Stored Step).
+ intros l L;rewrite Hi,Slots,(Fields 88(or_intror eq_refl))in L by lia;exact(YQE _ _ _ _ Up Logs l L).
+ rewrite Hi,Slots by lia;rewrite Zero.
refine(YaUv _ _ _(proj1 Me)_ _ Caller).
* unfold YD;rewrite <-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 Live)))))).
* unfold Ybd;rewrite <-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj2(proj2(proj1(proj1(proj2(proj1(proj1 Live)))))))).
+ exists tail,root,stack;split;[|exact Nest].
pose proof(proj1 St)as(Act & Cur & _);refine(conj Act(conj Cur _)).
refine(Yo4 s after ev rec _ _(proj2(proj2 Chain)) (proj1(Ypi _ _ _ _ _ Nest))_).
intros q0([(i & Small & ->)|Above] & _).
* assert(B:w2n rec<=w2n(rec+n2w i)%w<w2n ev)by(rewrite Yq by(pose proof(w2n_lt ev);lia);lia).
rewrite High by lia;rewrite Band,Record by lia;apply Keep;lia.
* rewrite High by lia.
destruct LiveU as((_ & _ & _ & _ & Hu) & _);exact(Hu q0 Above).
Qed.
End QdAE.

Module Qc3y.
Import Qcs Qdj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaKh Qb36 Qcj0 Q1H QhR Qc2w QcI7 Qcbm Qbul QaGf Qpx Qtj Q4v Qvg QdA QT Qau QR6 Qan Qa1 Qbj Qc6 QaD QbE Qa5 QQ QaQ Qcy Qai QaH QJ Qlg Qaa QN QG Qay Qaz QdZ Qaw.
Import Qas QnJ QbG5 Qc2x.
Import Qab Qc2y Qc2K Qa6 Qdi.
Import QdyS Qc2S Qr2.
Import Qdzk Qa8B Qqx QiF.
Import Qb3V QTj Qcc Qax2.
Import Qc24 Qdzx Qckg Qdzz QdzU Qxg QdzV QbYu QcJD.
Import QdAb QdAu.
Import QdAv QcJK Qa8r Qa8A Qku.
Import Qa8C.
Import Qc3o QbnD QdAx QdAz QaDT QauF Qpb Q8y Qac Qca QaK QaE QcL Qae Qad.
Import ListNotations.
Import QdAC QaIM.
Import QcJL QdAE QcJM Qcvk.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Switch.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Head:=(Yfk start bs pl rows n bo arr tx log buf address msg fence first lo).

Definition Yd0J(x:S):Prop:=
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x /\
YzF bs pl rows n bo arr tx log buf address msg fence first lo start x /\
Yek bs tx msg fence first x /\Y7 x /\Yln x /\
Yfj x bs pl rows n bo arr tx log buf address msg fence first lo /\
exists kb,w2n kb+128<=w2n pl /\FLOOKUP(globals x)Yd2=Some(ValWord kb) /\
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb.

Local Abbreviation RH:=(Ys1(F:=HostMemory.HostMemory)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).

Lemma Ygu3 cut input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->mapped head ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->
lower<=clock(snd(evaluate(main,sys))) ->
w2n YF<=w2n pl ->Ya9 start pl ->FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n(YE bs)+64<=w2n log ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->
Yah bs tx ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
lower<=cut ->YZz start pl ->
YAb start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->Yq7 head cut ->
(exists depth,Yys 1 head=Some depth) ->
(forall x,QbE.driver_prefix head x ->Yal Yap x=true ->cut<clock x ->Yd0J x) ->
Ydgs start head cut bs pl rows n bo arr tx log buf address msg fence first lo YaiB /\
YaMB bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first YaiB head cut.
Proof.
intros D Start main M Mh U P Sys Path Time SP Nib OriginHead PL B After O BA Low KeyGap Older Above Stop Order Fit LogLow Pl Bo Le Input Earlier Past(depth & Meter)Prior.
assert(Move:Ygu1 head cut Yd0J).
{ intros a b Pr On Run Next Lt Va Vb Old.
destruct(YaQ YI YU(dec_clock a))as(j & W).
apply NNPP;intro Bad;apply Bad.
assert(Case:YbRi YaiB(dec_clock a)b j).
{ destruct Va as(Ga & (Sep & Bank & Joint) & Ready & Arena & Fuel & Good & kb & Early & Key & Layout).
pose proof(YjT3 bs pl rows n bo arr tx log buf address msg fence first lo start head a b j Mh B After Pr Sep Ready Good Run W Old Bad)as Pending.
destruct(YeF a On)as(w & Enter & Pos & Cl).
pose proof(Yn _ _ _ _ _ _ Path(Ycf head a Pr))as Sub.
pose proof(reached_child _ _ _ _ _ _ Sub(while_body_run _ _ _ w Enter Pos Cl))as MainIter.
rewrite Start in M,U,P,Sys,Nib,OriginHead,Sep,Bank,Layout.
exact(YjTo input ctxt s0 k lower sys head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb j
D M(Yad guestAst _ s0 D)U P Sys MainIter Time Sep Bank Fuel Joint SP Nib OriginHead(ex_intro _ driver Path)PL B After O BA Low KeyGap Early Ga Key Older Above Stop Ready Layout Old Bad Arena Good Run W
(proj2(proj2(proj1(proj2 Vb))))Pending). }
pose proof(path_mapped _ _ _ _ Mh(Ycf head a Pr))as Ma.
destruct(Yfcp(dec_clock a)b j Ma Run W Case)as[Finish|Launch].
- destruct Va as(Ga & Boundary & Ready & Arena & Fuel & ((_ & Active) & _) & _).
pose proof(proj1(proj2 Vb))as Target.
destruct(YeF a On)as(w & Enter & Pos & Cl).
pose proof(Yn _ _ _ _ _ _ Path(Ycf head a Pr))as Sub.
pose proof(reached_child _ _ _ _ _ _ Sub(while_body_run _ _ _ w Enter Pos Cl))as MainIter.
rewrite Start in M,U,P,Sys,Nib,OriginHead,Boundary,Target.
refine(YiLh input ctxt s0 k lower sys head a bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address b j
D M(Yad guestAst _ s0 D)Sys MainIter U P Time PL B After O BA Low SP Nib OriginHead Order Fit LogLow Older Pl Bo
Ga _ Boundary Ready _ Old Target Run Next Finish).
+ destruct Boundary as(_ & (ev & rec & tail & root & stack & ((E & _) & _) & _) & _).
destruct(Active ev E)as(prior & R & Fl & _);exists prior;exact(conj R Fl).
+ destruct Boundary as(_ & _ & Joint).
destruct(proj1(proj1(proj1 Joint)))as(h & o & f & w0 & _ & _ & Cap & _ & _ & _ & MF & FH & _).
change(w2n h<=scratchStart)in Cap;lia.
- destruct Va as(Ga & (Sep & Bank & Joint) & Ready & Arena & Fuel & Good & kb & Early & Key & Layout).
exact(proj1(Ygu5 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
lower input ctxt s0 k sys a b kb D Start M Sys Path U P Time PL B After SP KeyGap Order Pr On Sep Bank Joint
Ga Ready Good Layout Arena Fuel Old Launch)). }
assert(AtCut:forall x y j,QbE.driver_prefix head x ->Yal Yap x=true ->
evaluate(YU,dec_clock x)=(None,y) ->Yal Yap y=true ->
clock y=cut ->source_work YI YU(dec_clock x)=Some j ->
YbRi YaiB(dec_clock x)y j ->Head y /\YbL start y /\RH y).
{ intros x y j Pr On Run Next End W Case.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(YeF x On)as(w & G & Pos & Tick).
assert(Lt:cut<clock x)by lia.
pose proof(Ygvc head cut Yd0J depth Meter Prior Move x Pr On Lt)as Old.
pose proof(Prior x Pr On Lt)as Hist.
destruct Hist as(Gx & Boundary & Ready & Arena & Fuel & Logs & kb & _ & _ & Layout).
enough(All:YuN start y bs tx msg fence first /\ (forall e c older,YaK y e c older ->YYQ y older bs pl rows n bo arr tx log buf address msg fence first lo) /\YbL start y /\RH y).
{ destruct All as(Sep & PostTail & Both);split;[exact(conj Sep(conj(YeWD y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj2 Both))PostTail))|exact Both]. }
destruct(classic(YbM(dec_clock x)y j))as[Finish|Other].
2:{
pose proof(path_mapped _ _ _ _ Mh(Ycf head x Pr))as Mx.
destruct(Yfcp(dec_clock x)y j Mx Run W Case)as[Finish|Launch];[contradiction|].
pose proof(Ygu5 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
lower input ctxt s0 k sys x y kb D Start M Sys Path U P Time PL B After SP KeyGap Order Pr On
(proj1 Boundary) (proj1(proj2 Boundary)) (proj2(proj2 Boundary))Gx Ready Logs Layout Arena Fuel Old Launch)as History.
assert(Writes:forall ev rec tail,YaK x ev rec tail ->
YdDa bs pl rows n bo arr tx log buf address msg fence first lo x y ev rec tail).
{ intros ev rec tail Chain.
refine(Yjqt bs pl rows n bo arr tx log buf address msg fence first lo start x y kb ev rec tail
Mx B After(proj1 Boundary)Chain Layout Logs Launch _).
intros pc b u en Site Fetch Call Same Kind.
pose proof(reached_child _ _ _ _ _ _(Ycf head x Pr)(while_body_run _ _ _ w G Pos Tick))as Iter.
assert(Fund:Yut start head en lower bs pl rows n bo arr tx log buf address msg fence first lo).
{ exists cut,x;exact(conj Le(conj Pr(conj On(conj Lt(conj eq_refl(conj Earlier Past)))))). }
rewrite Start in M,U,P,Sys,Layout,Fund.
destruct(classic(w2n b=240 \/w2n b=245))as[Create|NotCreate].
{ pose proof(Yn _ _ _ _ _ _ Iter Site)as Hit.
pose proof(Yn _ _ _ _ _ _ Path Hit)as Sub.
pose proof(YoT _ _ _ _ _ _ _ _ _ _ _ _(dec_clock x)en eq_refl(proj2(proj2 Boundary)))as J.
pose proof(YiR _ x en bs pl rows n bo arr tx log buf address msg fence first lo kb B After eq_refl Layout)as Ly.
pose proof(Yvi bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Logs)as Hlog.
assert(Floor:w2n YF<=w2n bs)by lia.
refine(YijT _(w2n b)input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M(Yad guestAst _ s0 D)U P Sys Path Hit Time Fund Floor KeyGap Create Fetch Call After B J
(Y56 msg tx x en eq_refl(proj1(proj2 Gx))) (YmY bs tx msg fence first x en eq_refl Ready)
Ly Hlog SP _).
refine(YijU _(w2n b)input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M U P Sys Sub Time Floor Order B After Ly KeyGap _).
refine(YjpQ(w2n b)input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M U P Sys Sub Time Floor Order B After Ly KeyGap _).
refine(YfJ6 input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D U P Sys Sub Time Floor SP B After Ly Hlog _).
destruct(proj1(proj2 J))as(e & cr & aa & ak & Fr & Lo0 & Gap & Stack & _).
exists e,cr;exact(conj Fr(conj Lo0(conj Gap Stack))). }
destruct(classic(w2n b=244 \/w2n b=250))as[Quiet|Paid].
2:{ exact(Yj2Z _(w2n b)input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M(Yad guestAst _ s0 D)U P Sys Path(Yn _ _ _ _ _ _ Iter Site)Time Fund ltac:(lia)KeyGap ltac:(tauto)Fetch Call After B
(YoT _ _ _ _ _ _ _ _ _ _ _ _(dec_clock x)en eq_refl(proj2(proj2 Boundary)))
(Y56 msg tx x en eq_refl(proj1(proj2 Gx))) (YmY bs tx msg fence first x en eq_refl Ready)
(YiR _ x en bs pl rows n bo arr tx log buf address msg fence first lo kb B After eq_refl Layout)
(Yvi bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Logs)SP). }
refine(Ykm0 _(w2n b)input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M(Yad guestAst _ s0 D)U P Sys Path(Yn _ _ _ _ _ _ Iter Site)Time Fund ltac:(lia)KeyGap Quiet Fetch Call After B
(YoT _ _ _ _ _ _ _ _ _ _ _ _(dec_clock x)en eq_refl(proj2(proj2 Boundary)))
(Y56 msg tx x en eq_refl(proj1(proj2 Gx))) (YmY bs tx msg fence first x en eq_refl Ready)
(YiR _ x en bs pl rows n bo arr tx log buf address msg fence first lo kb B After eq_refl Layout)SP _).
pose proof(Ycf head y(prefix_next head x y Pr On Run))as Loop.
destruct(YlZ(set_clock k s0)y Ycc lower M(Yad guestAst _ s0 D)U P eq_refl
(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Path Loop))ltac:(lia))
as(h & fp & sp & (Hp & _) & _ & Hi & _ & _ & _ & Al & _).
exists h;split;[change(Yo(Yl u)h);rewrite <-Same;exact Hp|exact(conj Al Hi)]. }
pose proof(YhGM start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
lower input ctxt s0 k sys x y kb D Start M Sys Path U P Time PL B After SP KeyGap Order Pr On
(proj1 Boundary) (proj1(proj2 Boundary)) (proj2(proj2 Boundary))Gx Ready Logs Layout Arena Fuel Run Launch)as(Origin & BankFn).
pose proof(Yjpj start x y lower M ltac:(rewrite Start;exact(Yad _ _ _ D))U P ltac:(lia)
(proj1(proj1(proj1(proj1 Boundary))))ltac:(lia)
(fun e r fs C=>let facts:=proj2 History e r fs C in conj(proj1 facts) (proj2(proj1(proj2 facts))))Origin)as PlacedBank.
pose proof Arena as(hp & fp & sp & (Hp & _) & _).
destruct(launch_step bs pl rows n bo arr tx log buf address msg fence first lo start x y hp
Mx Hp(proj1(proj1 Boundary))Launch History PlacedBank
(fun ev A Diff c r H Cr=>YgH7 y c r(YP _ _ _ _ Run Mx)
(proj2(Origin ev A Diff r Cr)c H))Writes)as(Sep & Tail).
pose proof(Yjpk start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
input ctxt s0 k lower sys cut x y kb D Start M Mh U P Sys Path Time SP Nib PL B After O BA Low KeyGap Older Above Stop Order
Fit LogLow Pl Bo Le Input Earlier Past Pr On Lt Gx Ready Layout Logs(proj1(proj1 Sep))Launch)as Placed.
pose proof(BankFn PlacedBank Placed)as Bank.
split;[exact Sep|split;[exact Tail|split;[exact Bank|]]].
refine(Yjpl start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
input ctxt s0 k lower sys cut x y kb j D Start M Mh U P Sys Path Time SP Nib PL B After O BA Low KeyGap Older Above Stop Order
Fit LogLow Pl Bo Le Input Earlier Past Pr On Lt Gx Ready Layout Logs Sep Bank Run W Case _).
contradiction. }

assert(Small:w2n msg+176<=scratchStart).
{ destruct Boundary as(_ & _ & Joint).
destruct(proj1(proj1(proj1 Joint)))as(h & o & f & w0 & _ & _ & Cap & _ & _ & _ & MF & FH & _).
change(w2n h<=scratchStart)in Cap;lia. }
pose proof(Yn _ _ _ _ _ _ Path(Ycf head x Pr))as Sub.
pose proof(reached_child _ _ _ _ _ _ Sub(while_body_run _ _ _ w G Pos Tick))as MainIter.
pose proof(path_mapped _ _ _ _ Mh(Ycf head x Pr))as Mx.
rewrite Start in M,U,P,Sys,Nib,OriginHead,Boundary |- *.
assert(Live:YgG bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x).
{ destruct Logs as((_ & Active) & _).
destruct Boundary as(_ & (ev & rec & tail & root & stack & ((E & _) & _) & _) & _).
destruct(Active ev E)as(prior & R & Fl & _);exists prior;exact(conj R Fl). }
pose proof(YiLl input ctxt s0 k lower sys head x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address y j
D M(Yad guestAst _ s0 D)Sys MainIter U P Time PL B After O BA Low SP Nib OriginHead Order Fit LogLow Older Pl Bo
Gx Live Boundary Ready Small Old Run Next Finish)as Payload.
pose proof(YiLk input ctxt s0 k lower sys head x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address y j
D M(Yad guestAst _ s0 D)Sys MainIter U P Time PL B After O BA Low SP Nib OriginHead Order Fit LogLow Older Pl Bo
Gx Live Boundary Ready Small Old Payload Run Next Finish)as Partition.
assert(Full:Yt4(set_clock k s0)y).
{ refine(YkLZ(set_clock k s0)head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y lower j
M(Yad guestAst _ s0 D)U P ltac:(lia)Mx Gx Live Fit Small B After LogLow Older
(proj1(proj2 Boundary)) (proj1(proj1(proj1 Boundary)))Partition _ Run Next Finish).
exact(YbGM input ctxt s0 k lower sys head x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address
D M(Yad guestAst _ s0 D)Sys MainIter U P Time PL B After O BA Low SP Nib OriginHead Order Fit LogLow Older Pl Bo
Gx Live Boundary Ready). }
split.
- exact(YiLw input ctxt s0 k lower sys head x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address y j
D M(Yad guestAst _ s0 D)Sys MainIter U P Time PL B After O BA Low SP Nib OriginHead Order Fit LogLow Older Pl Bo
Gx Live Boundary Ready Small Full Run Next Finish).
- split.
+ exact(finish_tail input ctxt s0 k lower sys head x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address y j
D M(Yad guestAst _ s0 D)Sys MainIter U P Time PL B After O BA Low SP Nib OriginHead Order Fit LogLow Older Pl Bo
Gx Live Boundary Ready Small Full Run Next Finish).
+ exact(YiLq input ctxt s0 k lower sys head x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address y j
D M(Yad guestAst _ s0 D)Sys MainIter U P Time PL B After O BA Low SP Nib OriginHead Order Fit LogLow Older Pl Bo
Gx Live Boundary Ready(proj1 Full)Small Run Next Finish). }
split.
2:{ refine(YiEv bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first start sys head cut YaiB(proj1 M)Mh Sys Path _).
intros x y j Pr On Run Next End W Case;exact(proj2(proj2(AtCut x y j Pr On Run Next End W Case))). }
intros x y j Pr On Run Next End Gas Sep Bank W Cases.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(YeF x On)as(w & G & Pos & Tick).
assert(Lt:cut<clock x)by lia.
pose proof(Ygvc head cut Yd0J depth Meter Prior Move x Pr On Lt)as Old.
enough(Case:YbRi YaiB(dec_clock x)y j).
{ destruct(AtCut x y j Pr On Run Next End W Case)as(H & K & _);exact(conj H K). }
destruct Cases as[Done|(NC & pc & b & Pc & Fetch & NE & NS & [Byte|[_ Conflict]])].
- now left.
- right;split;[exact NC|exists pc,b;tauto].
- exfalso;exact(YjTZ(dec_clock x)(Yaw7 x(dec_clock x)eq_refl Old)Conflict).
Qed.
End Switch.
End Qc3y.

Module QcJO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import QcZA QcZE QG Qb2 QaQ Qai Qac QJ Qaf Qaa QN QT Qbh.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).

Import QZd QaE QY Qcj Qafz Qazm QbQ QaR.

Theorem Yfui input ctxt s0 k b sys fin rv lower bs tx msg fence first owns head:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaW b ->reached YaW b body sys ->Yl sys=Yl b ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->
reached body sys driver head ->YZ head bs tx msg fence first owns ->
(forall ev,YD head ev ->Yab head ev) ->
(forall ev,YD head ev ->Yj head ev 112=panSem.Word msg) ->
YI3 head bs tx msg /\(forall ev,YD head ev ->Ybf head ev msg).
Proof.
intros D start Beacon System Frame U P Exec Cut At Group Buf Slot.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Time:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Exec);lia).
destruct(Yfuq input ctxt s0 k b sys lower D Beacon System Frame Time U P)
as(bo & arr & pl & rows & n & bs1 & _ & _ & Run).
destruct(Run fin rv Exec Cut)
as(after & last & ev & m & before & returned & out & tx1 & log & builder & f & tab & _ & Site & Child & Branch & Inc).
destruct Branch as(launch & en & mid & r & h & done_ & ret & target & Path & _ & _ & _ & _ & _ & _ & _ & _ & Head & _ & _ & _ & _ & Ix & (rec & acc & store & Fr & Low & Gap & Stack & Linked) & _ & _ & _ & Ptr & _).
assert(h=head)by exact(YVj sys h head(YN _ _ C _ _(Yn _ _ _ _ _ _ Beacon System))
(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ Path Head))At);subst h.
pose proof(proj1 Stack)as Active.
rewrite(Slot ev Active)in Ptr;injection Ptr as <-.
pose proof Group as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
pose proof Linked as((hp' & old' & fresh' & warm' & _ & _ & _ & _ & _ & _ & _ & _ & Bs' & Ts' & _) & _ & Links).
rewrite Bs in Bs';injection Bs' as <-;rewrite Ts in Ts';injection Ts' as <-.
split.
- apply(YPm head bs pl rows n bo arr tx log builder msg f tab).
split;[exact Ix|split].
+ exists ev,rec,acc,store;exact(conj Fr(conj Low(conj Gap(conj Stack Linked)))).
+ exists ev,rec;exact(conj Fr(conj Gap(conj Stack(Buf ev Active)))).
- intros c E;unfold YD in E,Active;rewrite Active in E;now injection E as <-.
Qed.
End QcJO.

Module Qbur.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbXi Qb7 Qsw QaA QbC QcP QDw QagH Qas QeG Qcl QbNQ QjD Q9k QaFA QU5 Qai QaB QbR QaW QbJ Qft QY QaQ QU QZ QkV Qae QaE Qaa Qac QN QT Qaf QJ QQ QG.
Import Qrk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).

Import QayP QaE2 QaFg QaGa Qava QaHr QaKB QaMi QaNU QaPU QaDs QaOE QaCi QaQu QaWc QaYV Qa28 Qa4r QaFR QaF9 Qa5G Qa9N Qbcl Qbcm Qbdy QbeK Qbgp Qbik QbnB QbzV QbYs QaZ9 Qa65 Qa5q QaVb Qa5E Qa5F Qa66.

 

Import Qaq Qjn QfU QaO6.
 
Import QbzW Qbph QaNT Qbpi Qa20 QbNQ QaM Qci QhL QaB QSK QaQ Qcl QZ Qap.
 
Lemma YkeW {F}(post launch:state 64 F)rec:
code post=Yi ->FLOOKUP(globals post)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+24<dimword 64 ->
caller_path(Ylj "frame_start")Ycq launch prepared post ->
forall a,w2n a<scratchStart ->memory launch a=memory post a.
Proof.
intros C Cur Low Room Path.
destruct(YfW _ _ _ _ _ Path)as(z & Prefix & Data);destruct(YSD _ _ _ C Cur Prefix)as(_ & Keep).
assert(ML:memory launch=memory z)by(exact(eq_sym(f_equal fst Data))).
assert(Addr:w2n(rec+n2w 24)%w=w2n rec+24)by(apply Yq;lia).
intros a A;rewrite ML;apply Keep;intro Bad;apply(f_equal w2n)in Bad;lia.
Qed.
 


Import QaaO Q7u Q4B Qv2 QQH QaD QaDs Qbl.
Lemma Ydb0 input ctxt s0 k out sys lower bs pl rows n bo arr cell tx buf floor log:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->lower<=clock sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Y6h sys bo arr pl rows n bs cell ->system_builder_geometry sys bs tx arr buf floor ->
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->w2n bs+80<=w2n log.
Proof.
intros D start Out Site Time U P Prior Geo J.
pose proof(YaC9 _ _ _ _ _ _ _ _ Prior)as((Bs & _) & _).
destruct(YheZ input ctxt s0 k sys lower bs tx D(Yn _ _ _ _ _ _ Out Site)Time U P Bs(system_builder_storage_key _ _ _ _ _ _ Geo))
as(log' & bo' & B80 & _ & _ & G).
destruct(G _ sys(reached_root _ _))as(J' & _).
rewrite J in J';injection J' as ->;exact B80.
Qed.
End Qbur.

Module Q2S.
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
Import QG QJ Qax Qbi QQ Qpq Qan Qjr QbY QcS Qjv Ql9 QBb Qtm QD9 QaZ Qbz QU QN QT Qat Qae QbL Qav Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa0 Qdq QiM Qdj QbR Qqz QaS Qf1 Qao QbO Qaj Qau Qaf Qaa Qag Qbt QaN.
Import Qsf QDT QcL Qai Qad ProtectedGlobal.
Import QCG Qby Qcs Qdl Qah Qbk Q4S Qam QgF Qlb Qct QcI Qdg Qd8.
Definition YiGK(p:prog 64):=match p with DecCall _ _ f _(DecCall _ _ g _ _)=>bool_decide(f=strlit "get_account" /\g=strlit "get_code")|_=>false end.
Local Abbreviation ext := (Yh guestFn_ext_code_of).
Local Abbreviation sys_body := (Yh guestFn_process_unchecked_system_transaction).
Definition YblJ(p:prog 64):=match p with Seq(panLang.Call _ f[]) (DecCall _ _ g _ _)=>bool_decide(f=strlit "state_fresh_tx" /\g=strlit "ext_code_of")|_=>false end.
Example system_after_record:
forallb(cut_entry Yid YblJ Yvo)(functions guestAst)=true /\
Ye0 Yid YblJ Yvo QG.entry_call=true /\
Ye0 Yid YblJ Yvo sys_body=false /\
forallb(YaE YblJ Qct.writer_family)(functions guestAst)=true /\
excludes_site YblJ Qct.writer_family YtI=true /\
forallb(YaE YblJ YMV)(functions guestAst)=true /\excludes_site YblJ YMV YpV=true /\
YblJ Yaq=false /\YblJ(Seq YpV YrY)=false /\YblJ sys_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import QcG QaDk Qaa.
Example ext_floor_checks:forallb(YaE YiGK Qct.writer_family)(functions guestAst)=true /\YBT sys_body=true.
Proof. vm_compute;split;reflexivity. Qed.
End Q2S.

Module QcJP.
Import Base Classical.
Import words.
Import panSem.
Import Parameters.
Import QjX Qc1 QhW Qmu Qbn Qad Qai Qd4 QG QQ QN QT Qaf QJ.
Import Qas QfG Qaq.
Open Scope N_scope.
Local Opaque evaluate.

Theorem YiSc {F}(start s t:state 64 F)lower bs pl rows n bo arr:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start Qc1.fresh_tx_call s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock s ->YGz s bs pl rows n bo arr ->
evaluate(Qc1.fresh_tx_call,s)=(None,t) ->
forall a,YgB pl bo a ->memory t a=memory s a.
Proof.
intros M B At U P Time I Run.
destruct(YtK start s t lower M B At U P Time Run)as(base & H & _ & _ & _ & _ & Keep).
destruct I as(hp & log & buf & items & r & H' & _ & _ & _ & _ & _ & _ & _ & _ & Ranges & _).
unfold Yo in H,H';rewrite H in H';injection H' as <-.
assert(Pl:YB9 bs pl rows n log bo arr buf pl 64)by(right;left;auto).
assert(Bo:YB9 bs pl rows n log bo arr buf bo 72)by(right;right;right;left;left;right;left;auto).
pose proof(Ranges _ _ Pl)as PFit;pose proof(Ranges _ _ Bo)as BFit;pose proof(w2n_lt base).
eapply(YclG s t bs pl rows n log bo arr buf(buf+n2w 64)%w);try lia.
intros b len a Region[Low High];destruct(Ranges _ _ Region)as(L & _ & E);apply Keep;lia.
Qed.
End QcJP.

Module QcJQ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qn0 Qm8 QAp Qb7 Qem QbX Qas Qaby QI8 Qir Qc1 QuF Qe4 Qbdb Qbdc Qa0 Qan QbR QG QN QT QJ Qaf QQ Qab Qaa QaB Qai QU Qaz Qac Qaj Qau QqA Qa6 Qba Qcp.
Import Qrk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body := (Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body := (Yh guestFn_ext_code_of).
Local Abbreviation YxX := (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]YkT).

Import QbSs QcJP QfG Qb2 Qbn Qb5 Qaq Qae.
Import Qad.
Theorem YlsI input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaW b ->Ya b(strlit "pl")pl ->
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbO sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists ready last hp,reached body sys YkT ready /\evaluate(YkT,ready)=(Some(panSem.Return rv),last) /\
Yl fin=Yl last /\clock fin=clock last /\
Yo ready hp /\w2n hp<=w2n Yy /\forall a,YgB pl bo a ->w2n a+8<=w2n hp /\memory ready a=memory sys a.
Proof.
intros D start Beacon Local Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out Site)as At.
destruct(Ye16 start sys fin true lower bo arr pl rows n bs cell rv
M Base U P Cut At Run S CellFit)as(mid & tx & log & buf & directory & floor & Mid & Fresh & Rest & Time &
Prior & ArrFloor & Early & Al & BufFit & Group & Catalog & BufferName).
change(evaluate(YxX,mid)=(Some(panSem.Return rv),fin))in Rest.
change(reached body sys YxX mid)in Mid.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At Mid))as Mm.
destruct(returning_ext_target mid fin rv(proj1 Mm)Rest)as(target & Target).
assert(Origin:Ya sys(strlit "target")target).
{ unfold Ya in *;rewrite(Yhv _ _ _ _ Fresh)in Target;exact Target. }
destruct(Y7Y input ctxt s0 k sys target D At Origin)as(owner & Bs & Near).
pose proof(proj1(proj1 S))as Stored.
rewrite Stored in Bs;injection Bs as <-.
destruct(Y4T start sys target M Base At Origin)
as(prev & nib & Ordered & Nib & Nlo & Sp & _).
assert(Lo:sourceBase<=w2n target)
by(assert(sourceBase<=w2n YF)by(vm_compute;discriminate);lia).
destruct(YeE _ _ _ _ _ _ _ _ _ _ Mid Rest)
as(vs & pc & ls & rt & ev & post & last & Args & Look & Visit & Call & Next & Tail & Frame & Clock).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Target;rewrite Target in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext_body,Comb[One;One])))
by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mm),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(ent:=st)in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(ready:=st)in * end.
assert(Addr:Ya ent(strlit "addr")target)by reflexivity.
assert(PostTime:lower<=clock post).
{ pose proof(evaluate_clock _ _ _ _ Tail)as Le;change(clock last<=clock post)in Le;lia. }
assert(FreshSite:reached QG.entry_call start Qc1.fresh_tx_call sys).
{ pose proof At as FreshRoot;change(reached QG.entry_call start(YRh true)sys)in FreshRoot.
rewrite checked_transaction_fresh_prefix in FreshRoot;eapply reached_child;[exact FreshRoot|apply seq_left_run]. }
assert(TimeSys:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
assert(Bound:w2n bs<=floor).
{ pose proof(proj1(proj2 S))as(idx & hp & key & j & owner & tab & _ & _ & _ & _ & _ & StartLog & LogEnd & BoEnd & _).
pose proof Prior as(_ & _ & _ & h & dir & parts & records & zones & keybuf & top & _ & _ & _ & _ & _ & KeyEarly & _).
destruct(YoV input ctxt s0 k out body sys D Out Site)as(owner' & B & Sk).
rewrite Stored in B;injection B as <-.
pose proof(YuZ input ctxt s0 k out body sys _ _ D Out Site Stored Sk);lia. }
pose proof Prior as(_ & _ & _ & h0 & dir & parts & records & zones & keybuf & top & _ & _ & _ & _ & _ & KeyEarly & _).
pose proof(YGX bs pl rows n bo arr tx log buf cell directory floor mid ent eq_refl(conj Group Catalog))as EntryCat.
destruct(Yb5h bs pl rows n bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ltac:(lia)
input ctxt s0 k out ent post target lower ev D Out(Yn _ _ _ _ _ _ Site Visit)EntryCat
Bound ltac:(lia)Lo ltac:(lia)Addr U P Call PostTime)as(PostTables & _).
destruct PostTables as(h & os & fs & Hp & _ & High & _ & _ & _ & _ & _ & _ & _ & _ & Ranges).
exists ready,last,h;split;[exact Next|split;[exact Tail|split;[exact Frame|split;[exact Clock|split;[exact Hp|split;[exact High|]]]]]].
intros a Field;split.
{ pose proof(proj1 S)as(_ & _ & PE & _);pose proof(proj1(proj2 S))as(ix & hp & key & j & owner & tab & _ & _ & _ & _ & _ & _ & _ & BE & _).
pose proof(w2n_lt bs);pose proof(w2n_lt arr).
destruct(YAc bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a ltac:(lia)ltac:(lia)Field)as(base & len & R & [LowCell HighCell]).
destruct(Ranges _ _(or_introl R))as(_ & _ & E);lia. }
change(memory post a=memory sys a).
transitivity(memory mid a).
- exact(YfV1 input ctxt s0 k b out sys ent post lower bs pl rows n bo arr tx log buf cell directory floor target ev
D Beacon Local Out Site Visit Origin Addr S(proj1 EntryCat)(proj2 EntryCat)CellFit BufFit ltac:(lia)Bound Lo ltac:(lia)U P Call PostTime a Field).
- exact(YiSc start sys mid lower bs pl rows n bo arr M Base FreshSite U P TimeSys(proj1(proj2(proj2 S)))Fresh a Field).
Qed.
End QcJQ.

Module QbYI.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbep Qm8 Qb7 Qem QrB QbX Qas QaA QCt QbM Qa6 QqA QbR Qba QRY QMu QQg QRl QbH Qir Qdy QaZ Qbl QNI QG QN QT QJ Qaf QQ Qab Qaa Qaj QaB Qai QU Qaz Qac Qad Qau Qan Qsw QaI QY QalC Qdm Qbz QaWI.
Import Qrk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body := (Yh guestFn_process_unchecked_system_transaction).

Example system_constructor_catalog_globals:
forallb(fun k=>tail_key_check k 6 YFr YkT)
[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false]=true.
Proof. vm_compute;reflexivity. Qed.

Import QcJQ QfG Qb2.
Theorem YlsK input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaW b ->Ya b(strlit "pl")pl ->
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbO sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists wrapper last msg,reached body sys Yg0 wrapper /\
evaluate(Yg0,wrapper)=(Some(panSem.Return rv),last) /\Yl fin=Yl last /\clock fin=clock last /\
Ya wrapper(strlit "m")msg /\forall a,YgB pl bo a ->
w2n a+8<=w2n msg /\memory wrapper a=memory sys a.
Proof.
intros D start Beacon Local Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Ms.
destruct(YlsI input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv
D Beacon Local Out Site U P Cut Run S CellFit)as(ready & extlast & h & Ready & Ext & Exit & Cl & Ptr & High & Cells).
destruct(YafW YFr YkT Yg0 ready extlast rv
returning_system_constructor_path Ext)as(wrapper & last & Route & Wrap & Frames & Times).
destruct(Y05 sys ready wrapper h Ms(path_mapped _ _ _ _ Ms Ready)Ptr High Ready Route)
as(msg & Name & Low & _ & Keep).
exists wrapper,last,msg;split;[exact(Yn _ _ _ _ _ _ Ready(Yd3 _ _ _ _ _ Route))|split;[exact Wrap|]].
split;[now rewrite Exit|split;[lia|split;[exact Name|]]].
intros a Field;destruct(Cells a Field)as(Fit & Eq);split;[lia|now rewrite Keep by lia].
Qed.
End QbYI.

Module Qckq.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaeL QcP QbC Qabs QZp Qb7 Qem QaA QbX Qas Qo8 QLi QmN QCy Qa6 Qwf QbJ Qdy Qbt QaQ Qi9 QeM QcQ Qe4 Qbd Qan QbR Qai QaB Qac QU QN QT QJ Qaf QQ QG Qab Qaa Qaj Qau QY Qbo QZ QbD QaW Qsw QaI.
Import Qrk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body := (Yh guestFn_process_unchecked_system_transaction).

Import QbYI QfG Qb2 QaBj QalP Ql8.
Theorem YlsJ input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaW b ->Ya b(strlit "pl")pl ->
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbO sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists process mid frame msg before last packet,reached body sys Ycl process /\
evaluate(Ycl,process)=(Some(panSem.Return(ValWord frame)),mid) /\
reached body sys YeX before /\Ya before(strlit "out")packet /\
evaluate(YeX,before)=(Some(panSem.Return rv),last) /\
Yl fin=Yl last /\clock fin=clock last /\Ya process(strlit "msg")msg /\
forall a,YgB pl bo a ->w2n a+8<=w2n msg /\memory process a=memory sys a /\memory before a=memory mid a.
Proof.
intros D start Beacon PlLocal Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out Site)as At.
destruct(YlsK input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv D Beacon PlLocal Out Site U P Cut Run S CellFit)
as(call & end_ & msg & CallSite & Wrap & Frame & Clock & Msg & Cells).
pose proof(Yn _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
assert(Time:lower<=clock call)by(pose proof(evaluate_clock _ _ _ _ Wrap);lia).
destruct(YJC start call msg lower M Base Full U P Time Msg)as(ptr & Lo & Region & Field).
rewrite <-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in CallSite,Wrap.
destruct(YeE _ _ _ _ _ _ _ _ _ _ CallSite Wrap)
as(vs & pc & ls & rt & val & returned & last & Args & Lookup & E & R & Post & Tail & Exit & Cl).
assert(EvalArgs:extra.OPT_MMAP(eval call)[Var Local(strlit "m")]=Some[ValWord msg])
by(cbn[extra.OPT_MMAP eval];unfold Ya in Msg;rewrite Msg;reflexivity).
rewrite EvalArgs in Args;injection Args as <-.
pose proof(Yox _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap EvalArgs Lookup R)as Shape.
unfold lookup_code in Lookup;rewrite(proj1 Mw),output_wrapper_decl in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
destruct(Ye4 val Shape)as(packet & ->).
lazymatch type of R with evaluate(_,?st)=_=>set(wrapper:=st)in * end.
assert(Message:Ya wrapper(strlit "msg")msg)by reflexivity.
destruct(YbK8 wrapper returned msg ptr packet(proj1 Mw)Message Region Field Lo R)
as(process & mid & frame & result & z & stop & Process & Body & ResultAt & PostFrame & OP & Results & Final & Name & Room & Prefix & Fit & _).
rewrite system_tail_shape in Post,Tail.
destruct(YaB panLang.Skip _ _ _ _ eq_refl Tail)as(before & Skip & Remaining).
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Skip))as Next.
rewrite evaluate_eqn in Skip;injection Skip as <-.
eexists process,mid,frame,msg,_,last,packet.
split;[exact(Yn _ _ _ _ _ _ E Process)|split;[exact Body|split;[exact Next|split;[reflexivity|split;[exact Remaining|]]]]].
split;[now rewrite Frame|split;[lia|split;[exact Name|]]].
intros a Cell;destruct(Cells a Cell)as(Low & Eq).
split;[exact Low|split].
- destruct Prefix as[_ _ _ _ _ _ _ _ Keep];rewrite Keep by lia;exact Eq.
- change(memory(Yl returned)a=memory mid a);rewrite Final.
change(memory z a=memory mid a).
assert(Away:forall i,i<96 ->a<>(packet+n2w i)%w).
{ intros off Small Same;subst a;rewrite Yq in Low by(pose proof(w2n_lt stop);lia);lia. }
rewrite(YafY result z packet a(ValWord packet)(YN _ wrapper(proj1 Mw)_ _ ResultAt)OP Away Results).
change(memory(Yl result)a=memory(Yl mid)a);now rewrite PostFrame.
Qed.
End Qckq.

Module Qc3z.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaeL QcP QbC Qabs QZp Qb7 Qem QaA QbX Qas Qo8 QLi QmN QCy Qa6 Qwf QbJ Qdy Qbt QaQ Qi9 QeM QcQ Qe4 Qbd Qan QbR Qai QaB Qac QU QN QT QJ Qaf QQ QG Qab Qaa Qaj Qau QY Qbo QZ QbD QaW Qsw QaI.
Import Qrk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body := (Yh guestFn_process_unchecked_system_transaction).

Import QbYI QfG Qb2 QaBj QalP Ql8.
Import Qckq Qbza.
Theorem YlsL input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv before:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaW b ->Ya b(strlit "pl")pl ->
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
YbO sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys YeX before ->
(forall process mid frame msg,reached body sys Ycl process ->
evaluate(Ycl,process)=(Some(panSem.Return(ValWord frame)),mid) ->
Ya process(strlit "msg")msg ->
forall a,YgB pl bo a ->w2n a+8<=w2n msg ->memory mid a=memory process a) ->
forall a,YgB pl bo a ->memory before a=memory sys a.
Proof.
intros D start Beacon PlLocal Out Site U P Cut Run S CellFit At Process a Field.
destruct(YlsJ input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv
D Beacon PlLocal Out Site U P Cut Run S CellFit)
as(entry & mid & frame & msg & prior & last & packet & Entry & E & Seen & _ & _ & _ & _ & Name & Cells).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
destruct incorporate_once_checks as(Closed & Scopes & Body).
assert(prior=before)by(exact(ProofBatch0070.Qbza.Yd3y YH7 YeX sys prior before Closed Scopes Body eq_refl(proj1(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site)))Seen At));subst prior.
destruct(Cells a Field)as(Fit & In & Returned).
rewrite Returned,(Process entry mid frame msg Entry E Name a Field Fit);exact In.
Qed.
End Qc3z.

Module Qc3A.
Import Base Classical.
Import string.
Import words.
Import lemmas.
Import finite_map alist.
Import extra.
Import asm.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN QT QU QJ QQ QnG Qatr QcE Qbc Qdl QBB QaC Qae Qat QZ Qak Qav QaY QaF QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QBU QbL.
Theorem Yluh {F}(s t:state 64 F)out hp:
mapped s ->Ya s(strlit "out")out ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
w2n out+96<=w2n hp ->w2n hp<=scratchStart ->
evaluate(Yat8,s)=(None,t) ->
forall a,w2n a+8<=w2n hp ->a<>(out+n2w 40)%w ->memory t a=memory s a.
Proof.
intros M Out Heap Before High Run a Earlier Away.
rewrite retention_checked,evaluate_eqn in Run;cbn[evaluate_body eval]in Run.
destruct(eval s Ya8E)as[[[len]| | ]|]eqn:Len;try discriminate Run.
cbn[ValWord]in Run;destruct(negb _)eqn:On in Run.
2:{ rewrite evaluate_eqn in Run;injection Run as <-;reflexivity. }
destruct(Yhj _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & val & z & u & Args & Look & Alloc & Rest & ->).
pose proof(proj1 M)as Code.
rewrite Code in Look.
destruct(YdY _ _ _ _ _ _ _ _ Yet Look)as(bytes & _ & Arg & ->).
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as CZ.
destruct(YdK(set_locals ls(dec_clock s))z bytes val Code Arg Alloc)
as(dst & H & Fits & Bound & -> & Mem & _).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord dst))in H;rewrite Heap in H;injection H as <-.
lazymatch type of Rest with evaluate(_,?st)=_=>set(copy_start:=st)in * end.
destruct(Ya3 _ _ _ _ Rest)as(mid & Copy & Store).
assert(Mcopy:mapped copy_start).
{ unfold copy_start;apply(YP _(set_locals ls(dec_clock s))_ _ Alloc);exact M. }
assert(Dst:eval copy_start Ybj5=Some(ValWord hp)).
{ unfold copy_start;cbn[Ybj5 eval lookup_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Ln:eval copy_start Ya8E=Some(ValWord len)).
{ unfold copy_start;cbn[Ya8E eval lookup_kvar set_var set_locals locals]in Len|-*;rewrite FLOOKUP_UPDATE;exact Len. }
destruct(YfF5 Ybj5 _ Ya8E copy_start mid hp len Mcopy Dst Ln High Copy)
as(Outside & Loc).
assert(OutM:Ya mid(strlit "out")out).
{ unfold Ya;rewrite Loc;unfold copy_start;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out. }
assert(OutAt:eval mid(Yb9i 40)=Some(ValWord(out+n2w 40)%w)).
{ unfold Yb9i;exact(Ybc mid _ _(n2w 40)OutM). }
assert(Value:eval mid Ybj5=Some(ValWord hp)).
{ change(FLOOKUP(locals mid)(strlit "system_ret")=Some(ValWord hp));rewrite Loc;exact Dst. }
destruct(YbE _ _ _ _ _ _ OutAt Value Store)as(_ & _ & Other).
assert(Fit:w2n out+96<=dimword 64).
{ transitivity(w2n hp);[exact Before|pose proof(w2n_lt hp);lia]. }
change(memory u a=memory s a);rewrite Other.
- rewrite Outside;[exact(f_equal(fun m=>m a)Mem)|left;lia].
- congruence.
Qed.
End Qc3A.

Module QdAF.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QN QQ QU QJ Qaf Qao Qcu QcI Qdg Qlb Qax QpR QfC Qd8 QeZ QeM Qbt Qdv Qde QxU QBB QCl QBU QlA QbG Qai QG QY Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QZ Qb1M Qc3A.

Import Qbw Q1t Qbr Qax QaC QjH QaY.
Lemma Ylud {F} (s t:state 64 F)r a:
code s=Yi ->evaluate(YblI,s)=(r,t) ->memory t a=memory s a.
Proof.
intros C Run;refine(YgH YblI s a C _(YblI,s)(reached_root _ _)eq_refl r t Run).
split;intros;exfalso;match goal with H:reached YblI s ?q ?st |- _ =>
pose proof(YaT _ _(proj1 settlement_release_writes)YblI s q st C
(eq_refl:excludes_site YaCt YaY3 YblI=true)H)as Bad;discriminate Bad end.
Qed.
Theorem YlsS {F} (start before finish:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Ybab before ->lower<=clock finish ->
evaluate(Ybab,before)=(None,finish) ->
exists out floor,Ya before(strlit "out")out /\ FLOOKUP(globals before)(strlit "heap_ptr")=Some(ValWord floor) /\w2n out+96<=w2n floor /\
forall a,w2n a+8<=w2n floor ->a<>(out+n2w 40)%w ->memory finish a=memory before a.
Proof.
intros M B Earlier Saved ParentAt Bound Run;pose proof(proj1 M)as C.
rewrite system_copy_pair_shape in Run;destruct(Ya3 _ _ _ _ Run)as(s & Copy & Release).
pose proof(evaluate_clock _ _ _ _ Release)as ReleaseTime.
assert(CopyAt:reached QG.entry_call start Yat8 before).
{ rewrite system_copy_pair_shape in ParentAt;eapply reached_child;[exact ParentAt|apply seq_left_run]. }
destruct(Ygw9 QG.entry_call start C eq_refl eq_refl _ _ ParentAt)as(flag & Check & Trace).
destruct(Trace(YhfT flag Check))as(out & entry & returned & tail & caller & Out & Entry & Return & Time & Code & Global & Conditions & Tail).
pose proof(evaluate_clock _ _ _ _ Copy)as ClockCopy.
pose proof(YcX8 _ _ _ Return)as ClockWrapper.
destruct(YdGE start entry lower M B Earlier Saved Entry ltac:(lia))
as(hp & fp & sp & (Heap & _) & _ & High & _).
pose proof(YCf entry returned(ValWord out) (YN _ _ C _ _ Entry)Return)as(base & Same & Hp & _).
injection Same as Eq;subst base;rewrite Heap in Hp;injection Hp as Eq;subst hp.
assert(Init:YjF(Ykk(w2n out+96))caller).
{ unfold YjF;rewrite Global.
exact(Ye1z entry returned out(YN _ _ C _ _ Entry)Heap High Return). }
assert(TailCopy:reached tail caller Yat8 before).
{ rewrite system_copy_pair_shape in Tail;eapply reached_child;[exact Tail|apply seq_left_run]. }
destruct(YgwM tail caller before Yat8(w2n out+96)Code Conditions Init TailCopy(proj1 output_retention_observer_checked))
as(floor & AtFloor & Lower & Upper).
exists out,floor;split;[exact Out|split;[exact AtFloor|split;[exact Lower|intros a Older Away]]].
rewrite(Ylud s finish None a ltac:(rewrite(evaluate_code_invariant _ _ _ _ Copy);exact(YN _ _ C _ _ CopyAt))Release).
exact(Yluh before s out floor(path_mapped _ _ _ _ M CopyAt)Out AtFloor Lower Upper Copy a Older Away).
Qed.
End QdAF.

Module QbPh.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QN QQ QU QJ Qaf Qao Qcu QcI Qdg Qlb Qax QpR QfC Qd8 QeZ QeM Qbt Qdv Qde QxU QBB QCl QBU QlA QbG Qai QG QY Qab.
Import QcG QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qb1M Qc3A.

Import Qbw Q1t Qbr Qax QaC QjH QaY.
Import QdAF QbM7 Qabe QaX QcE Q21 Qil Qpi QaB QbN QaW Qaa.
Import Qad QZ.
Theorem YhfF {F} (start s t:state 64 F)lower out a ret:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yon s ->Ya s(strlit "out")out ->
(forall hp,Yo s hp ->w2n out+96<=w2n hp ->w2n a+8<=w2n hp) ->(forall hp:word 64,w2n out+96<=w2n hp ->a<>(out+n2w 40)%w) -> lower<=clock t ->
evaluate(Yon,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros M B U P At Out Older Away Time Run.
pose proof Run as Initial;rewrite system_mark_definition in At,Run.
destruct(Yacx _ _ _ _ _ _ _ _ _ At Run)as(mark & last & MarkRead & GuardSeq & Body & Mem).
rewrite Mem;destruct system_guard_sequence as(q & Q);rewrite Q in GuardSeq,Body.
destruct(YaB _ _ _ _ _(eq_refl:falls_through YcDd=true)Body)as(mid & Guard & Done).
pose proof(return_state _ _ _ _ Done)as ->;change(memory mid a=memory s a).
assert(GuardAt:reached QG.entry_call start YcDd(set_var(strlit "system_mark")mark s))
by(eapply reached_child;[exact GuardSeq|apply seq_left_run]).
destruct system_guard_definition as(g & G);rewrite G in GuardAt,Guard.
destruct(YpI _ _ _ _ Guard)as[(w & E & NZ & Take)| ->];[|reflexivity].
pose proof(branch_run g Ydb8 panLang.Skip _ w E)as Edge.
assert(Z:bool_decide(w=n2w 0)=false)by(destruct(bool_decide(w=n2w 0))eqn:D;[apply bool_decide_spec in D;contradiction|reflexivity]).
rewrite Z in Edge.
pose proof(reached_child _ _ _ _ _ _ GuardAt Edge)as LenAt;rewrite system_len_definition in LenAt,Take.
destruct(YxH _ _ _ _ _ _ _ _ LenAt Take)as(v & finish & _ & Pair & Copy & ->).
lazymatch type of Copy with evaluate(_,?before)=_=>set(cut:=before)in * end.
assert(Floor:lower<=clock finish).
{ destruct(QaX.returned_decl _ _ _ _ _ _ _ Run)as(m & end_ & Ev & R & Eq).
rewrite MarkRead in Ev;injection Ev as <-. rewrite Q in R.
rewrite evaluate_eqn in R;cbn[evaluate_body]in R;rewrite fix_clock_evaluate in R.
rewrite <-G in Guard;rewrite Guard in R.
pose proof(return_state _ _ _ _ R)as End;rewrite Eq,End in Time;exact Time. }
destruct(YlsS start cut finish lower M B U P Pair Floor Copy)as(ptr & hp & Name & H & Fit & Kept).
assert(Ptr:Ya cut(strlit "out")out)by(unfold cut,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Out).
unfold Ya in Name,Ptr;rewrite Ptr in Name;injection Name as <-;apply Kept;[exact(Older hp H Fit)|exact(Away hp Fit)].
Qed.
Theorem YbRn {F} (start s t:state 64 F)lower out a ret:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yon s ->Ya s(strlit "out")out ->
w2n a+8<=w2n out -> lower<=clock t ->
evaluate(Yon,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros M B U P At Out Older Time Run.
apply(YhfF start s t lower out a ret M B U P At Out);try assumption.
- intros;lia.
- intros hp Fit Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QbPh.

Module QaPj.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qabe QbPh Qan Qcm QfE QcA Qdw Qao Qcu Qai Qah Qdc QbM QU Qad Qae QG QQ QN QT Qaf QJ Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition YltL :=
Eval vm_compute in call_closure 5000[]
(map strlit["alloc";"memcpy";"scratch_release";"frame_mem_release"]).
Definition Yd01 f :=
existsb(fun name=>bool_decide(name=f))YltL.
Definition YhfE :=
[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false].

Example system_mark_global_checks :
forallb(fun k=>keeps_key k Yd01 Yon &&
forallb(Qah.entry_ok k Yd01)(functions guestAst))
YhfE=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YaLr {F}(start s t:state 64 F)lower out hp ret:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
reached QG.entry_call start Yon s ->
Ya s(strlit "out")out ->Yo s hp ->YsP hp ->
evaluate(Yon,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists top,Yo t top /\aligned 3 top /\w2n hp<=w2n top<=w2n Yy /\
memaddrs t=memaddrs s /\be t=be s /\
(forall k,List.In k YhfE ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
(forall a,w2n a+8<=w2n hp ->a<>(out+n2w 40)%w ->memory t a=memory s a).
Proof.
intros M Base Releases Pairs At Out Ptr Valid Run Cut.
pose proof(YN _ _(proj1 M)_ _ At)as Code.
destruct(Yhk Yon s t(w2n hp)ret Code
eq_refl eq_refl eq_refl(ex_intro _ hp(conj Ptr(conj(N.le_refl _) (proj1(proj2 Valid)))))Run)
as(top & Top & Grow).
destruct(Yvw QG.entry_call start 0(proj1 M)Base(YuT start M Base)
(Yon,s)At eq_refl _ _ Run Logic.I(N.le_0_l _) (ex_intro _ hp(conj Ptr Valid)))
as(ptr & H & _ & _ & Align).
unfold Yo in Top;rewrite Top in H;injection H as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exists top;split;[exact Top|split;[exact Align|split;[exact Grow|split;[exact Dom|split;[exact Byte|split]]]]].
- intros k In.
pose proof((proj1(forallb_forall _ _))system_mark_global_checks k In)as Checks.
apply Bool.andb_true_iff in Checks as(Body & Callees).
exact(Yao _ _ Callees(Yon,s)Code Body _ _ Run).
- intros a Older Away.
refine(YhfF start s t lower out a ret M Base Releases Pairs At Out _ _ Cut Run).
+ intros stop Hstop _;unfold Yo in Hstop,Ptr;rewrite Ptr in Hstop;injection Hstop as <-;exact Older.
+ intros;exact Away.
Qed.
End QaPj.

Module Qc3B.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q67 Qb7 Qck QeC QG Qdm Qb2 Qa8 Qdh Qaby QpX Qpr QI8 Qb4 Qrw Qba Qah QQ Qaj Qaf QJ QN QT Qab Qac Qaa QU Qau Qai Qan Qaz QaD QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qlz Qaqn Qagh QtX.
Import alignment.
Import Qem QbX Qas QeU QhA Qcb QbW Qar Qbx Qa9 QdU QlC QhW Qbn QaT Qd2 QjG Qc4 Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaI Qan Qa4 QaL QjW Qbb QdT QaD Qfy QY QZ Qa6.
Import panLang.
Import QaPj Qabe QfE Qcm Qdw QaS Qaa QJ Qaf Qad QZ.
Example mark_keeps_bo:
keeps_key(strlit "bo")Yd01 Yon=true /\
forallb(Qah.entry_ok(strlit "bo")Yd01)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YhfD {F}(start s t:state 64 F)lower out hp ret bo arr idx bs pl rows n:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->reached QG.entry_call start Yon s ->
Ya s(strlit "out")out ->Yo s hp ->YsP hp ->
w2n out+48<=w2n hp ->w2n arr+128<=w2n out ->w2n bs<=w2n out ->
YazS s pl rows n bs ->YnG s bo(w2n arr+128)[(56,arr);(64,idx)] ->
evaluate(Yon,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
YazS t pl rows n bs /\YnG t bo(w2n arr+128)[(56,arr);(64,idx)].
Proof.
intros M B U P Site Out H Valid Room Earlier BsEnd
(Bs & PlLow & PlEnd & Rlo & Rend & Row & Count) (Bo & BoEnd & _ & Fields)Run Cut.
destruct(YaLr start s t lower out hp ret M B U P Site Out H Valid Run Cut)
as(top & Top & Al & Range & Dom & Byte & Names & Keep).
assert(Word:forall(ptr:word 64)off,w2n ptr+off+8<=w2n out ->
Yj t ptr off=Yj s ptr off).
{ intros ptr off Lo;unfold Yj;apply Keep.
- rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(pose proof(w2n_lt hp);lia);lia. }
split.
- split;[rewrite Names by(now left);exact Bs|];repeat split;try assumption;rewrite Word by lia;assumption.
- split;[rewrite(Yao _ _(proj2 mark_keeps_bo)(Yon,s)(YN _ _(proj1 M)_ _ Site)(proj1 mark_keeps_bo)_ _ Run);exact Bo|].
split;[exact BoEnd|split;[exists top;split;[exact Top|lia]|]].
intros off v I;destruct(Fields off v I)as(Fit & D & Value);split;[exact Fit|split;[now rewrite Dom|]].
change(Yj t bo off=panSem.Word v);rewrite Word by lia;exact Value.
Qed.
End Qc3B.

Module Qcvo.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbf Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import QmF.
Theorem YgyI {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor ceiling hp top msg fence first owns packet bytes:
mapped s ->YEc s bs pl rows n bo arr tx log buf cell dir floor ceiling ->
Yo s hp ->Yo t top ->w2n hp<=w2n top ->YZ s bs tx msg fence first owns ->
owns packet bytes ->w2n msg+176<=w2n packet ->ceiling<=w2n packet ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->
YEc t bs pl rows n bo arr tx log buf cell dir floor ceiling.
Proof.
intros M(h & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Reads)
Ptr Stop Grow Tables Own Packet Ceiling Accounts K Dom Byte Write.
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as <-.
set(reg:=Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in *.
destruct Tables as(hh & os & fs & ws & Hh & Al & Max & Before & TxEnd & Fence & Msg & FF & _ & _ & Bo & Tx & Warm & Gr & ND & Bounds).
change(Yo s hh)in Hh;unfold Yo in Hh;rewrite Ptr in Hh;injection Hh as <-.
assert(Full:forall r,List.In r(os++fs) ->Ybb s hp r /\Yat owns r).
{ intros r I;apply(proj1 Gr);apply in_or_app;now left. }
assert(BoEq:old=os).
{ apply(Yg8 s hp hp bs _ _ _ B Bo);intros r I;[apply(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|apply(proj1(Full r(in_or_app _ _ _(or_introl I))))]. }
assert(TxEq:fresh=fs).
{ apply(Yg8 s hp hp tx _ _ _ T Tx);intros r I;[apply(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|apply(proj1(Full r(in_or_app _ _ _(or_intror I))))]. }
subst os fs.
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,YV r b len ->YA b len a ->memory t a=memory s a).
{ intros r I b len a Seg[L U];destruct(proj1 Group r I)as((Base & W & Wide & Live) & Far).
destruct(Ycu s hp _ _ _ _ Live Base Wide b len Seg)as(_ & _ & End).
pose proof(proj2(Full r I)packet bytes b len Own Seg)as Away;apply Write;[lia|destruct Away;[right|left];lia]. }
assert(Parts:forall b len,Yea s hp dir parts records zones b len ->forall a,YA b len a ->memory t a=memory s a).
{ intros b len Piece a[L U];pose proof Dir as(_ & _ & _ & _ & _ & Cat).
pose proof(Yun s hp dir parts records zones floor Cat Floor b len Piece).
destruct(YmL s hp dir parts records zones Dir b len Piece)as(_ & _ & End);pose proof(proj1 Reads b len Piece);apply Write;[lia|left;lia]. }
assert(Ix:Yay t top index).
{ destruct Ready as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg[L U];pose proof(proj2 Reads index Name(conj Base(conj W(conj Wide Live)))b len Seg);destruct(Yc1 s hp index b len(conj Base(conj W(conj Wide Live)))Seg);apply Write;[lia|left;lia]. }
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split].
- exact(YoN s t hp top dir parts parts records zones Dir M Dom Byte Stop Grow(or_introl eq_refl)Accounts Parts).
- split.
+ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;[lia|left;lia]]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
+ split.
* apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;[lia|left;lia]]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
* split;[exact(Yki s t hp top reg _ Group Grow Dom Byte(fun r b len a I=>RowWords r I b len a))|split].
-- intros r I Case;assert(Pre:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yv r)).
{ destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in *;rewrite <-Slot;symmetry;apply Write;[idtac|left];destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite w2n_add,w2n_n2w;change(dimword 64)with 18446744073709551616 in *;pose proof(w2n_lt hp);change(dimword 64)with 18446744073709551616 in *;repeat rewrite N.mod_small by lia;lia. }
destruct(Strong r I Pre)as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte);exact(RowWords r I).
-- split;[exact Sep|split;[now rewrite K|split;[exact Width|split;[exact Start|split;[exact Ix|split;[exact Apart|split;[exact Scratch|split;[exact Safe|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]]]]]]].
exact(Yacm s t hp top dir parts parts records zones ceiling index Dir Reads Parts Name K Ready Ix).
Qed.
End Qcvo.

Module QdAG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q67 Qb7 Qck QeC QG Qdm Qb2 Qa8 Qdh Qaby QpX Qpr QI8 Qb4 Qrw Qba Qah QQ Qaj Qaf QJ QN QT Qab Qac Qaa QU Qau Qai Qan Qaz QaD QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qlz Qaqn Qagh QtX.
Import alignment.
Import Qem QbX Qas QeU QhA Qcb QbW Qar Qbx Qa9 QdU QlC QhW Qbn QaT Qd2 QjG Qc4 Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaI Qan Qa4 QaL QjW Qbb QdT QaD Qfy QY QZ Qa6.
Import panLang.
Import QaPj Qabe QfE Qcm Qdw QaS Qaa QJ Qaf Qad QZ.
Import QchQ QZN Qc3B Qrk Qb4 QlH Qby QZk.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qcvo QmF QaR Qv9 QYP QaPj QbC QaA.
Import QAh.
Import QaW.
Theorem Ylyt input ctxt s0 k sys fin mark last rv out bs pl rows n bo arr tx log buf cell directory floor oldidx idx msg fence first stop lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->
reached QG.entry_call start body sys ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
reached body sys Yon mark ->evaluate(Yon,mark)=(Some(panSem.Return rv),last) ->
Yl fin=Yl last ->system_builder_geometry sys bs tx arr buf floor ->
YEB sys bo arr oldidx ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
Ya mark(strlit "out")out ->w2n arr+128<=w2n out ->w2n bs<=w2n out ->
YazS mark pl rows n bs ->YnG mark bo(w2n arr+128)[(56,arr);(64,idx)] ->
w2n msg+176<=w2n out ->w2n out+96<=w2n stop ->
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)out stop in
YZ mark bs tx msg fence first owns ->YxM mark bs pl rows n bo arr tx log buf cell directory floor out(w2n stop-w2n out) ->
YbO fin bo arr pl rows n bs cell.
Proof.
intros D start U P Cut Sys Run At Done Frame Geo Journal Bs Log Out Early Block Payload Fields Msg Ext owns Tables Catalog.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Sys At)as Site.
pose proof Tables as(hp & os & fs & ws & H & Al & Max & BH & TH & Fence & MH & First & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(Own:owns out(w2n stop-w2n out))by(right;split;reflexivity).
pose proof(proj2(proj2(Bounds out _ Own)))as RoomEnd. assert(Room:w2n out+48<=w2n hp)by lia.
pose proof Journal as(h0 & key & j & owner & tab & _ & _ & _ & _ & _ & _ & _ & _ & _ & Read).
pose proof(proj1 Read)as B;rewrite Bs in B;injection B as <-.
pose proof Read as(_ & _ & Sponge & _).
assert(Valid:YsP hp).
{ unfold YsP;change(w2n hp<=scratchStart)in Max;assert(sourceBase<=w2n YF)by(vm_compute;discriminate);split;[lia|exact(conj Max Al)]. }
pose proof(Yad _ _ _ D)as Base.
pose proof(YaN _ _ _ _ At)as Time;rewrite Run,Done in Time;cbn[snd]in Time.
assert(CutLast:lower<=clock last)by lia.
destruct(YhfD start mark last lower out hp rv bo arr idx bs pl rows n M Base U P Site Out H Valid Room Early Block Payload Fields Done CutLast)as(Pay & OutF).
destruct(YaLr start mark last lower out hp rv M Base U P Site Out H Valid Done CutLast)as(top & Top & AlTop & Span & Dom & Byte & Names & Write).
assert(Same:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n out \/w2n out+(w2n stop-w2n out)<=w2n a) ->memory last a=memory mark a).
{ intros a Small Away;apply Write;[exact Small|intros ->;rewrite Yq in Away by(pose proof(w2n_lt hp);lia);lia]. }
pose proof(YbxO mark last bs tx msg fence first hp top owns out _ Tables H Top AlTop Span Msg Own
(Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dom Byte Same)as Tlast.
pose proof(Yk7B mark last bs pl rows n bo arr tx log buf cell directory floor hp top msg fence first owns out _(path_mapped _ _ _ _ M Site)
Catalog H Top(proj1 Span)Tables Own Msg(Names _(or_intror(or_intror(or_introl eq_refl))))(Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))Dom Byte Same)as C.
pose proof(Ypw last bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first out stop Tlast)as G.
destruct(YmH input ctxt s0 k sys _ sys D Sys(reached_root _ _))as(b & B & Key).
rewrite Bs in B;injection B as <-.
pose proof(YN _ _(proj1 M)_ _ Sys)as Code.
assert(Mlast:mapped last).
{ destruct(evaluate_invariants _ _ _ _ Done)as(DomLast & _ & _ & _ & _ & _ & CodeLast & _).
pose proof(path_mapped _ _ _ _ M Site)as Mmark;split;[rewrite CodeLast;exact(proj1 Mmark)|rewrite DomLast;exact(proj2 Mmark)]. }
apply(YyQ last fin bo arr pl rows n bs cell Mlast Frame).
refine(YdTf sys last bs pl rows n bo arr tx log buf cell directory floor oldidx idx(w2n top)msg fence first Geo Journal Key Bs Log _ OutF Pay G C).
intros key0 Member;change(FLOOKUP(globals(Yl last))key0=FLOOKUP(globals sys)key0).
rewrite <-Frame;exact(Yluj sys fin rv Code Run key0 Member).
Qed.
End QdAG.

Module Qc3C.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q67 Qb7 Qck QeC QG Qdm Qb2 Qa8 Qdh Qaby QpX Qpr QI8 Qb4 Qrw Qba Qah QQ Qaj Qaf QJ QN QT Qab Qac Qaa QU Qau Qai Qan Qaz QaD QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qlz Qaqn Qagh QtX.
Import alignment.
Import Qem QbX Qas QeU QhA Qcb QbW Qar Qbx Qa9 QdU QlC QhW Qbn QaT Qd2 QjG Qc4 Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaI Qan Qa4 QaL QjW Qbb QdT QaD Qfy QY QZ Qa6.
Import panLang.
Import QaPj Qabe QfE Qcm Qdw QaS Qaa QJ Qaf Qad QZ.
Import QchQ QZN Qc3B Qrk Qb4 QlH Qby QZk.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qcvo QmF QaR Qv9 QYP QaPj QbC QaA.
Import QAh.
Import QaW.
Import QdAG QY.
Theorem Ylys input ctxt s0 k sys fin mark last rv out bs pl rows n bo arr tx log buf cell directory floor oldidx idx msg fence first stop lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->
reached QG.entry_call start body sys ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
reached body sys Yon mark ->evaluate(Yon,mark)=(Some(panSem.Return rv),last) ->
Yl fin=Yl last ->system_builder_geometry sys bs tx arr buf floor ->
YEB sys bo arr oldidx ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
Ya mark(strlit "out")out ->w2n arr+128<=w2n out ->w2n bs<=w2n out ->
YazS mark pl rows n bs ->YnG mark bo(w2n arr+128)[(56,arr);(64,idx)] ->
w2n msg+176<=w2n out ->w2n out+96<=w2n stop ->
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)out stop in
YZ mark bs tx msg fence first owns ->YxM mark bs pl rows n bo arr tx log buf cell directory floor out(w2n stop-w2n out) ->
YbO fin bo arr pl rows n bs cell /\Yj fin bo 64=panSem.Word idx.
Proof.
intros D start U P Cut Sys Run At Done Frame Geo Journal Bs Log Out Early Block Payload Fields Msg Ext owns Tables Catalog.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Sys At)as Site.
pose proof Tables as(hp & os & fs & ws & H & Al & Max & BH & TH & Fence & MH & First & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(Own:owns out(w2n stop-w2n out))by(right;split;reflexivity).
pose proof(proj2(proj2(Bounds out _ Own)))as RoomEnd. assert(Room:w2n out+48<=w2n hp)by lia.
pose proof Journal as(h0 & key & j & owner & tab & _ & _ & _ & _ & _ & _ & _ & _ & _ & Read).
pose proof(proj1 Read)as B;rewrite Bs in B;injection B as <-.
pose proof Read as(_ & _ & Sponge & _).
assert(Valid:YsP hp).
{ unfold YsP;change(w2n hp<=scratchStart)in Max;assert(sourceBase<=w2n YF)by(vm_compute;discriminate);split;[lia|exact(conj Max Al)]. }
pose proof(Yad _ _ _ D)as Base.
pose proof(YaN _ _ _ _ At)as Time;rewrite Run,Done in Time;cbn[snd]in Time.
assert(CutLast:lower<=clock last)by lia.
destruct(YhfD start mark last lower out hp rv bo arr idx bs pl rows n M Base U P Site Out H Valid Room Early Block Payload Fields Done CutLast)as(Pay & OutF).
split.
- exact(Ylyt input ctxt s0 k sys fin mark last rv out bs pl rows n bo arr tx log buf cell directory floor oldidx idx msg fence first stop lower
D U P Cut Sys Run At Done Frame Geo Journal Bs Log Out Early Block Payload Fields Msg Ext Tables Catalog).
- destruct OutF as(_ & _ & _ & ReadFields).
destruct(ReadFields 64 idx(or_intror(or_introl eq_refl)))as(_ & _ & Count).
unfold Yj;rewrite(f_equal(@memory _ _)Frame:memory fin=memory last);exact Count.
Qed.
End Qc3C.

Module Qc3D.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q67 Qb7 Qck QeC QG Qdm Qb2 Qa8 Qdh Qaby QpX Qpr QI8 Qb4 Qrw Qba Qah QQ Qaj Qaf QJ QN QT Qab Qac Qaa QU Qau Qai Qan Qaz QaD QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qlz Qaqn Qagh QtX.
Import alignment.
Import Qem QbX Qas QeU QhA Qcb QbW Qar Qbx Qa9 QdU QlC QhW Qbn QaT Qd2 QjG Qc4 Qeb Qb5 Qmu QjS Qaq QeB.
Import QaI Qan Qa4 QaL QjW Qbb QdT QaD Qfy QY QZ Qa6.
Import Qby.
Import QZk QbGd Qrk.
Import Qrw QgF Qba QJ Qac QbJ QaS Qad Qbl.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QfG QaR.
Theorem YkAm {F}(en mark:state 64 F)bs pl rows n bo arr tx buf floor oldidx msg fence first owns:
code en=Yi ->reached body en Qabe.Yon mark ->
system_builder_geometry en bs tx arr buf floor ->
YZ mark bs tx msg fence first owns ->
YazS en pl rows n bs ->YEB en bo arr oldidx ->
(forall a,YgB pl bo a ->memory mark a=memory en a) ->
YazS mark pl rows n bs /\YnG mark bo(w2n arr+128)[(56,arr);(64,oldidx)].
Proof.
intros C At[Buf Order K End Al High Floor]
(hp & old & fresh & warm & H & A & Limit & BsEnd & TxEnd & Fence & Msg & Top & Bmark & _)
(Bs & P & PE & R & RE & Row & Count) (h & key & j & owner & tab & _ & _ & _ & _ & _ & _ & _ & _ & Out & _)Keep.
split.
- split;[exact Bmark|];repeat split;try assumption;unfold Yj;rewrite Keep by(unfold YgB;cbn[List.In];tauto);assumption.
- destruct Out as(Bo & Bound & _ & Fields).
assert(Bname:FLOOKUP(globals mark)(strlit "bo")=FLOOKUP(globals en)(strlit "bo")).
{ exact(proj2(Yam _ _(proj1 block_output_name_checked)_ _ _ _ C
(eq_refl:keeps_key(strlit "bo")YnH body=true)At)). }
split;[now rewrite Bname|split;[exact Bound|split;[exists hp;split;[exact H|lia]|]]].
intros off v I;destruct(Fields off v I)as(Fit & Dom & Read);split;[exact Fit|split;[now rewrite(YbN _ _ _ _ At)|]].
unfold Yj;rewrite Keep;[exact Read|].
unfold YgB;destruct I as[[= <- <-]|[[= <- <-]|[]]];cbn[List.In];tauto.
Qed.
End Qc3D.

Module QbHa.
Import QjX Qb5 Qaz.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Lemma returning_ext_target {F}(s t:state 64 F)ret:
code s=Yi ->evaluate(Y2q,s)=(Some(panSem.Return ret),t) ->
exists target,Ya s(strlit "target")target.
Proof.
intros C Run;change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")](local_tail Y2q),s)=(Some(panSem.Return ret),t))in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & v & z & u & Args & Look & _).
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "target"))as[arg|]eqn:Arg;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool eqn:Check;[|discriminate Look].
apply andb_true_iff in Check as(_ & Sh);apply bool_decide_spec in Sh;inversion Sh as[|a a' l l' Shape Nil];subst.
destruct(Ye4 arg(eq_sym Shape))as[target ->];exists target;exact Arg.
Qed.
Import QBs.
Import QuF.
Theorem YkRv input ctxt s0 k sys fin ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
exists mid mark after target,evaluate(Qc1.fresh_tx_call,sys)=(None,mid) /\
Ya sys(strlit "target")target /\Yl mark=Yl mid /\Ya mark(strlit "addr")target /\
evaluate(YdR 8 "addr",mark)=(None,after) /\
reached(Yh guestFn_process_unchecked_system_transaction)sys(Ymp(Yh guestFn_get_account_optional))after /\
exists result value,evaluate(Ymp(Yh guestFn_get_account_optional),after)=(Some(panSem.Return value),result) /\YayU sys result fin target ret.
Proof.
intros D start At Run;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(Yad _ _ _ D)as Bs0.
change(evaluate(Seq Qc1.fresh_tx_call Y2q,sys)=(Some(panSem.Return ret),fin))in Run.
destruct(YaB Qc1.fresh_tx_call _ _ _ _ eq_refl Run)as(mid & Fresh & Tail).
assert(R:reached QG.entry_call start Qc1.fresh_tx_call sys)by(eapply reached_child;[exact At|apply seq_left_run]).
pose proof(YP _ _ _ _ Fresh Ms)as Mm.
destruct(returning_ext_target mid fin ret(proj1 Mm)Tail)as(target & Key).
assert(KeyS:Ya sys(strlit "target")target).
{ destruct(YcW sys mid None _ _ Fresh)as(sub & lk & rk & vk & fk & En & Body & Fr & Names).
unfold Ya in Key|-*;rewrite Names in Key;exact Key. }
assert(Fn:FLOOKUP(code mid)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Mm);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")](local_tail Y2q),mid)=(Some(panSem.Return ret),fin))in Tail.
assert(Mid:reached(Yh guestFn_process_unchecked_system_transaction)sys Y2q mid)
by(eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Fresh)]).
destruct(YI4 _ _ _ _ _ _ _ _ _ _ Mid Tail)as(vs & pc & ls & rt & ev & ef & last & Args & Look & SiteEx & Call & Post & Running & Exit).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as <-.
unfold lookup_code in Look;rewrite Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
destruct(Ybrp _ _ _ _ target ev SiteEx(proj1 Mm)eq_refl Call)as(mark & after & result & value & lookup & codefin & cv & Addr & Frame & Mark & AfterAt & After & Site & Code & CodeKey & Ef & Credit & Slice & Memory & Carry).
assert(Done:YbTu sys codefin fin ret).
{ lazymatch type of Running with evaluate(_,?ready)=_=>exists ready,last end;split;[exact Post|split;[exact Ef|split;[exact Running|split;[exact Exit|]]]].
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(vs1 & b1 & ls1 & rt1 & val1 & end1 & last1 & A1 & L1 & E1 & T1 & Close).
cbn[extra.OPT_MMAP eval]in A1;rewrite Key in A1;injection A1 as <-.
unfold lookup_code in L1;rewrite Fn in L1;destruct(_ && _)%bool in L1;[injection L1 as <- <- <-|discriminate L1].
rewrite Call in E1;injection E1 as <- <-;change(evaluate(YkT,set_var(strlit "code")ev(set_locals(locals mid)ef))=(Some(panSem.Return ret),last1))in T1;change(evaluate(YkT,set_var(strlit "code")ev(set_locals(locals mid)ef))=(Some(panSem.Return ret),last))in Running;rewrite Running in T1;injection T1 as <-;now rewrite Close.
}
assert(Cont:YayU sys result fin target ret)by(exists lookup,codefin,cv;split;[exact Site|split;[exact Code|split;[exact CodeKey|split;[exact Done|intros hp;exact(Memory hp Mm)]]]]).
exists mid,mark,after,target;split;[exact Fresh|split;[exact KeyS|split;[exact Frame|split;[exact Addr|split;[exact Mark|split;[exact AfterAt|exists result,value;auto]]]]]].
Qed.
End QbHa.

Module QbKz.
Import Qaz.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import QuF Qui Qwx Qcp QdD.
Import QbHa Q4H QjX Q2S QgF Qqz QZ.
Import QahR Qx0 Qd4 Qtl QbbT QfL.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Theorem YluM input ctxt s0 k sys fin lower bo off ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) ->off+8<=72 ->
exists st last rv target,reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st /\
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) /\lower<=clock last /\Ya st(strlit "addr")target /\
memory st(bo+n2w off)%w=memory sys(bo+n2w off)%w /\(exists owner tab stop,YrV st owner tab stop /\w2n bo+88<=w2n owner /\w2n owner+72<=w2n tab /\YaG(w2n stop)(globals st) /\Yo sys owner /\block_prefix_frame sys st owner) /\exists result,Yl result=Yl last /\YayU sys result fin target ret.
Proof.
intros D start At U P Cut Run Name Small;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YkRv input ctxt s0 k sys fin ret D At Run)
as(mid & mark & after & target & Fresh & Target & Frame & Addr & Mark & AfterAt & result & value & Tail & Cont).
destruct(ProofBatch0049.Qui.YbcQ start sys mid mark after target M(Yad _ _ _ D)At Fresh Frame Addr Mark)
as(owner & hp & src & frontier & Ma & OwnerLo & Span & Span' & Hi & Ts & H & Src & Live & Later).
set(wr:=Build_record_table 16 20 24 32).
destruct(Later wr ltac:(unfold wr;cbn[tx_rows List.tl List.In];tauto)ltac:(reflexivity || (vm_compute;discriminate)))
as(tab & stop & (Field & Fit & ks & ns & ord & half & Lay & Head & Empty & _) & _).
assert(AddrA:Ya after(strlit "addr")target).
{ destruct(YcW mark after None _ _ Mark)as(pc & l & sh & v & m & Ent & Ev & Eq & Names);unfold Ya;rewrite Names;exact Addr. }
destruct(YbPu _ _ after result owner tab target value AfterAt(proj1 Ma)Ts Field Empty AddrA Tail)
as(second & st & last & rv & SecondAddr & Entry & Second & St & Read & Final).
assert(Ts2:FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner))
by(change(FLOOKUP(globals(Yl second))(strlit "ts")=Some(ValWord owner));rewrite Entry;exact Ts).
assert(Hp2:Yo second hp)by(change(Yo(Yl second)hp);rewrite Entry;exact H).
assert(Time:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(Yd24 start sys mid mark after second st target lower owner hp M(Yad _ _ _ D)At Fresh Frame Addr Mark Entry SecondAddr Second Ts2 Hp2 U P Time)as(Old & Keep).
destruct(YdjU _ _ start sys lower system_after_record M(Yad _ _ _ D)U P At Time)as(b & h & G & Hp & BoLo & BoFit & Cap).
rewrite Name in G;injection G as <-;unfold Yo in Old;rewrite Old in Hp;injection Hp as <-.
assert(Sponge:112<=w2n YF)by(vm_compute;discriminate).
destruct(Keep ltac:(lia))as(_ & _ & _ & Words).
assert(Pos:w2n(bo+n2w off)%w=w2n bo+off)by(apply Yq;pose proof(w2n_lt owner);lia).
assert(Word:memory st(bo+n2w off)%w=memory sys(bo+n2w off)%w)by(apply Words;lia).
assert(AddrS:Ya st(strlit "addr")target).
{ destruct(YcW second st None _ _ Second)as(pc & l & sh & v & m & Ent & Ev & Eq & Names);unfold Ya;rewrite Names;exact SecondAddr. }
pose proof(YaN _ _ _ _ St)as End;rewrite Run,Read in End;cbn[snd]in End.
assert(Ms:mapped second)by(change(mapped(Yl second));rewrite Entry;exact Ma).
destruct(Later code_row ltac:(cbn[tx_rows List.tl List.In];tauto)ltac:(change(48<=72);lia))as(ct & limit & Row & Gap & Bound).
assert(TsS:FLOOKUP(globals st)(strlit "ts")=Some(ValWord owner)).
{ rewrite(Yao(strlit "ts")setter_member(proj1(YaMv _(or_introl eq_refl))) (YdR 8 "addr",second) (proj1 Ms)eq_refl _ _ Second);exact Ts2. }
assert(Rs:YzJ st owner ct limit code_row).
{ apply(YcWr second st owner hp src frontier ct limit 20 24 code_row "addr" target);try assumption;try lia.
all:first[change(48<=72);lia|unfold YkQ;lia|change(Yaj(Yl second)owner 8 src);rewrite Entry;exact Src|change(YGA(Yl second)frontier src 20 24);rewrite Entry;exact Live|change(YzJ(Yl second)owner ct limit code_row);rewrite Entry;exact Row]. }
assert(Credit:YaG(w2n limit)(globals st)).
{ apply(YdFF(w2n limit)_(proj1 mark_heap_checks)second st _ Ms ltac:(exists hp;split;[exact Hp2|lia])Second Logic.I). }
exists st,last,rv,target;split;[exact St|split;[exact Read|split;[lia|split;[exact AddrS|split;[exact Word|split]]]]].
- exists owner,ct,limit;split;[exact(conj TsS Rs)|split;[lia|split;[lia|exact(conj Credit(conj Old(Keep ltac:(lia))))]]].
- exists result;auto.
Qed.
End QbKz.

Module QbKA.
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
Import QG QJ Qax Qbi QQ Qpq Qan Qjr QbY QcS Qjv Ql9 QBb Qtm QD9 QaZ Qbz QU QN QT Qat Qae QbL Qav Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qa0 Qdq QiM Qdj QbR Qqz QaS Qf1 Qao QbO Qaj Qau Qaf Qag Qbt QaN.
Import Qsf QDT QcL Qai Qad ProtectedGlobal.
Import QCG Qby Qcs Qdl Qah Qbk Q4S Qam QgF Qlb Qct QcI Qdg Qd8.
Import QcG QaDk Qaa Q2S Qcp.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Definition YcW9(p:prog 64):=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "ws_get_account_optional" \/ f=strlit "memeq" \/ f=strlit "htab_get")
|_=>false end.
Example lookup_workspace_sites:forallb(YaE YcW9 Qct.writer_family)(functions guestAst)=true /\
YcW9 after_block_read=true /\YcW9(Yh guestFn_get_code)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YfcV {F} p0(start sys en:state 64 F)lower bo:
YcW9 p0=true ->
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start sys_body sys ->reached sys_body sys p0 en ->lower<=clock en ->
FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) ->
YjF(Ykk(w2n bo+88))en /\w2n YF<=w2n bo /\
exists key buf,w2n key+64<=w2n bo /\w2n buf+64<=w2n bo /\forall p st,reached p0 en p st ->
FLOOKUP(globals st)sk_key=Some(ValWord key) /\FLOOKUP(globals st)YaD=Some(ValWord buf) /\
YbY st Yc3 Yc2 YF.
Proof.
intros Observe M B U P Root Visit Time Name;pose proof(YN _ _(proj1 M)_ _ Root)as C.
assert(T:lower<=clock sys)by(pose proof(YaH _ _ _ _ Visit);lia).
destruct(YTw _ _ start sys lower system_after_record M B U P Root T)as(b & init & Bo & I & Hp & From).
rewrite(proj2(Yam _ _(proj1 block_output_name_checked)_ _ _ _ C(eq_refl:keeps_key(strlit "bo")YnH sys_body=true)Visit)),Bo in Name;injection Name as Eq;subst b.
destruct(YdjU _ _ start sys lower system_after_record M B U P Root T)as(b & h & G & H & Front & Room & Cap).
rewrite Bo in G;injection G as Eq;subst b.
split;[refine(Yo8 YcW9 sys_body sys en p0(w2n bo+88) (proj1 lookup_workspace_sites)C(proj2 ext_floor_checks)_ Visit Observe);exists h;auto|].
split;[exact Front|].
destruct(YjYq start init bo M B I Hp)as(key & KLow & K).
destruct(YjX4 start init bo M B I Hp)as(buf & NLow & N).
exists key,buf;split;[exact KLow|split;[exact NLow|intros p st At]].
pose proof(Qaa.Yn _ _ _ _ _ _ From(Qaa.Yn _ _ _ _ _ _ Visit At))as Path.
exact(conj(K _ _ Path)(conj(N _ _ Path)(Yc0o start init st Yaq p M B eq_refl I Path))).
Qed.
End QbKA.

Module QaNu.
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
Import Qs8.
Import QaP.
Import QbO.
Import asm.
Import Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa QaC QY.
Import QbJ QbB Qch QaU Qana QbG.
Import Qbt QeM Q4I Qdy Qa8 Qax QcR Qd8 QeZ Qbl.
Import QAc Qbk Qdb QjH QaGr Qfs QaW Qbz Qbd Qbi QaN.
Example receipt_call_dominates_merge:
forallb(cut_entry YNC YH8(fun _=>true))(functions guestAst)=true /\
Ye0 YNC YH8(fun _=>true)QG.entry_call=true /\
Ye0 YNC YH8(fun _=>true)Yaie=false /\
YeS YNC QG.entry_call=[Ydd] /\
incoming_slot YH8(strlit "out")Yex=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque guestAst Yi Yex Yaie Ybe.
Theorem YjDO {F}(start before:state 64 F):
code start=Yi ->reached QG.entry_call start Yaie before ->
exists site ls ret out,
let en:=set_locals ls(dec_clock site)in
let caller:=set_var(strlit "out")(ValWord out)(set_locals(locals site)ret)in
reached QG.entry_call start Ydd site /\
QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybe ls One /\
evaluate(Ybe,en)=(Some(panSem.Return(ValWord out)),ret) /\
reached QG.entry_call start Ybe en /\reached QG.entry_call start Yex caller /\
reached Yex caller Yaie before /\Ya before(strlit "out")out /\clock before<=clock ret.
Proof.
intros C At;destruct receipt_call_dominates_merge as(Closed & Root & Bad & Only & Slot).
destruct(Yft _ _ _ Closed _ _ _ _ C Root Bad At)as(p & site & Tag & Seen & Path).
pose proof(Yc9 _ _ _ _ _ C Seen Tag)as In;rewrite Only in In;destruct In as[<-|[]].
pose proof(YN _ _ C _ _ Seen)as Cs.
destruct system_out_excludes_transaction as(Ex & _ & Mark & _).
destruct(Ya5 _ _ _ _ Path)as[(E & _)|(q & caller & Edge & Tail)];[rewrite <-E in Mark;discriminate Mark|].
unfold Ydd in Edge;inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _ |- _ =>
pose proof(Yeh _ _ Ex _ _ _ _ _ _ Cs H(eq_refl:Yxc(strlit "process_message_call")=true))as No end.
pose proof(YaT _ _ Ex _ _ _ _(Ye5 _ _ _ _ Cs Edge)No Tail);congruence.
- match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof H as(vs & A & L & _)end.
unfold lookup_code in L;rewrite Cs,output_wrapper_decl in L;destruct(_ && _)%bool in L;[injection L as Body Loc Shape;subst|discriminate].
destruct(Ye4 val ltac:(congruence))as(out & ->).
pose proof(Ye5 _ _ _ _ Cs Edge)as Cc.
pose proof(YSE _ _ Ex _ receipt_spine_checked _ _ _ Cc Tail Mark)as Way.
pose proof(YbsG _ _ _ _ _ _ Way Slot)as Name.
match goal with H:QJ.entry_call _ _ _ _ ?ls _,R:evaluate(_,_)=(Some(panSem.Return _),?ret) |- _=>exists site,ls,ret,out end;
cbn zeta;split;[exact Seen|split;[assumption|split;[assumption|split;[eapply reached_child;[exact Seen|eapply bound_run;eassumption]|]]]].
split;[eapply reached_child;eassumption|split;[exact Tail|split;[unfold Ya;rewrite Name;apply YaS|exact(YaH _ _ _ _ Tail)]]].
Qed.
End QaNu.

Module Qcvp.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Q4I Qg7 QfO Qcg QeZ.
Import QY QMl QdC Qana QaP QlA QjZ Qjm.
Import alignment.
Import Qax QAc Qa8 Qfs QaM Qci Qbu Qbe Qag Qbv Qd1 Qao Qbr Qbw QbU.
Import Qab QjH Qti QcG Qd8 Qdg QfC Qlb QcI QaS Qg7.
Import Qch QcR QarF.
Import QOi QiH Qbt Qam.
Import QgF Qak Qgk Qah Qdv Qde.
Import QcN.
Import Qa7 QJa Q1t Qyb.
Import QaNu QDI Qcg QfO Q4I.
Import Qdy QbH QQg Qir QRY Qdb QaZ Qbz QbR Qbk Qct QbOG.
Definition Ybac(p:prog 64):=match p with
|DecCall _ _ f[] (Seq(Store _(Var Global g))_) =>bool_decide(f=strlit "te_new") && bool_decide(g=strlit "vm_system_address")
|_=>false end.
Example system_environment_after_record:
forallb(cut_entry Yid Ybac Yvo)(functions guestAst)=true /\
Ye0 Yid Ybac Yvo QG.entry_call=true /\
Ye0 Yid Ybac Yvo YkT=false /\
forallb(YaE Ybac Qct.writer_family)(functions guestAst)=true /\
excludes_site Ybac Qct.writer_family YtI=true /\
forallb(YaE Ybac YMV)(functions guestAst)=true /\excludes_site Ybac YMV YpV=true /\
Ybac Yaq=false /\Ybac(Seq YpV YrY)=false /\Ybac YkT=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qcvp.

Module QcbA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QLH QjW Qbc.
Import Q5C.
Theorem Yeix {F}(s t:state 64 F)hp owner tab stop buf ret a:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->YrV s owner tab stop ->88<=w2n owner ->
w2n owner+72<=w2n tab ->w2n stop<=w2n hp ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n owner ->
w2n buf+52<=w2n a ->w2n a+8<=w2n owner ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Proof.
intros M Hp Hi R Low Gap Stop Buf Floor AfterKey Older Run;pose proof(YP _ _ _ _ Run M)as Mt.
assert(Dom:memaddrs t=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Run)).
destruct(YMB _(YbP 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en & last & At & Body & Before & Final)].
- exact(f_equal(fun mg=>fst mg a)Data).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
pose proof(YciJ _ _ _ _ _ R Before De)as Re.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(Ye4 val(Yox _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(YcLG entry z owner tab stop buf(ValWord key)Me Re Sk Floor Gap Make)as Rz;
destruct(Yjn entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt owner);lia)Make)as(Gz & Wz)end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(YaB(YdR 40 "k")_ _ _ _ eq_refl Tail)as(mid & Write & End).
assert(Mu:mapped u)by exact(YP _ _ _ _ Make Me).
assert(Hu:Yo u hp)by(change(Yo z hp);unfold Yo;rewrite Gz;change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp));rewrite Ge;exact Hp).
assert(Key:Ya u(strlit "k")key)by(unfold u;apply YaS).
change(YrV u owner tab stop)in Rz;destruct Rz as(Ts & Row).
destruct(ProofBatch0049.Qui.Ybpx u mid owner hp tab stop code_row "k" key Mu Ts Hu Low Gap(conj Stop Hi)ltac:(change(48<=72);lia)Row Key Write)as(Gm & Slot & Live).
assert(Fr:=Ydts u mid code_row "k" owner tab stop key Mu Ts Row Key Write).
pose proof(YP _ _ _ _ Write Mu)as Mm.
pose proof(Ydf _(YbP 8)YIi(proj2 code_insert_suffix)_ _ _(proj1 Mm)End)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
rewrite(f_equal(fun mg=>fst mg a)All:memory t a=memory mid a).
rewrite(Fr a ltac:(left;lia));change(memory z a=memory s a);rewrite Wz by(right;lia).
exact(f_equal(fun mg=>fst mg a)Before).
Qed.
End QcbA.

Module QcbB.
Import Qaz.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8.
Import QuF Qui Qwx Qcp QdD.
Import QbHa Q4H QjX Q2S QgF Qqz QZ.
Import QbKA QbKz Qip QfN QfW QaJd QcT QfT Qbs Qav QcG.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation record_read:=(Yh guestFn_record_pre_state_read).
Local Abbreviation setter:=(Yh guestFn_htab_set).

Import QbbT.


Import Qx0 QfL Qe2.
Import Qmy QaG Qk2 Qtl QlY.
Definition Ye2g {F}(en:state 64 F)bo owner tab:=
exists bs hp r,FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) /\Yaj en bs 72(Yv r) /\
Yo en hp /\w2n hp<=w2n Yy /\Ybb en hp r /\Qar.table_stride r=24 /\
forall base bytes,(base=bo /\bytes=72) \/ (base=owner /\bytes=72) \/ (base=tab /\bytes=88) ->
88<=w2n base /\w2n base+bytes<=w2n hp /\let ar:=table_arrays_at r in
Ynz base bytes(Yv r)(array_keys ar)(array_nodes ar)(array_order ar)(YcT ar)(Qar.table_stride r).
Theorem YkSh {F}(en fin:state 64 F)bo off owner tab stop val:
mapped en ->YrV en owner tab stop ->off+8<=72 ->Ye2g en bo owner tab ->
evaluate(record_read,en)=(Some(panSem.Return val),fin) ->
YrV fin owner tab stop /\memory fin(bo+n2w off)%w=memory en(bo+n2w off)%w.
Proof.
intros M(Ts & Row)Small(bs & hp & r & Bs & Slot & H & Cap & Ready & Stride & Outside)Mark.
destruct(Yoj en fin bs(Yv r)val(proj1 M)Bs Slot Mark)as(u & z & rv & key & Entry & Exit & Addr & T & K & V & Call).
set(regions:=fun(base:word 64)(bytes:N)=>(base=bo /\bytes=72) \/ (base=owner /\bytes=72) \/ (base=tab /\bytes=88)).
assert(Ranges:forall b n,regions b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp).
{ intros b n In;destruct(Outside b n In)as(Lo & Hi & _);unfold regions in In;intuition lia. }
assert(Cells:forall b n a,regions b n ->YA b n a ->memory fin a=memory en a).
{ intros b n a In Cell;destruct(Outside b n In)as(Lo & Hi & Apart).
change(memory(Yl fin)a=memory en a);rewrite Exit;change(memory z a=memory en a).
assert(Ru:Ybb u hp r).
{ destruct Ready as(Low & Width & Wide & Content);split;[exact Low|split;[exact Width|split;[exact Wide|]]].
apply(Ylh en u hp hp(Yv r) (Yas r) (Qar.table_stride r)3(table_arrays_at r)Content(N.le_refl _)Width Stride).
- exact(f_equal(@memaddrs 64 _)Entry).
- exact(f_equal(@be 64 _)Entry).
- intros b0 n0 cell Seg At;change(memory(Yl u)cell=memory en cell);now rewrite Entry. }
assert(Hu:Yo u hp)by(change(Yo(Yl u)hp);now rewrite Entry).
assert(Mu:mapped u)by(change(mapped(Yl u));now rewrite Entry).
rewrite(YjU u z hp r key(n2w 1)rv Ru Hu Cap Mu T K V Call b n a Lo(proj1(proj2(Ranges b n In)))Hi Apart Cell).
change(memory(Yl u)a=memory en a);now rewrite Entry. }
split.
- split.
+ rewrite(Yao(strlit "ts")setter_member(proj1(YaMv _(or_introl eq_refl))) (record_read,en) (proj1 M)eq_refl _ _ Mark);exact Ts.
+ apply(YgHD en fin owner tab stop(Build_record_table 40 52 56 8)hp regions(proj1(evaluate_invariants _ _ _ _ Mark))Row ltac:(change(48<=72);lia));unfold regions;intuition.
- assert(In:regions bo 72)by(unfold regions;auto).
destruct(Ranges _ _ In)as(_ & _ & Hi);apply(Cells bo 72 _ In);unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QcbB.

Module QcbC.
Import Qaz.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8.
Import QuF Qui Qwx Qcp QdD.
Import QbHa Q4H QjX Q2S QgF Qqz QZ.
Import QbKA QbKz Qip QfN QfW QaJd QcT QfT Qbs Qav QcG.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation record_read:=(Yh guestFn_record_pre_state_read).
Local Abbreviation setter:=(Yh guestFn_htab_set).

Import QbbT.


Import Qx0 QfL Qe2 QlY QcbB.
Definition YjvD {F}(en:state 64 F)target bo owner tab:=
exists block bs heap owns,
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) /\Yaj en bs 72 block /\
YHO en heap block 20 24(Yvl owns block 24) /\
(forall base bytes,owns base bytes ->88<=w2n base /\24<=bytes /\w2n base+bytes<=w2n heap) /\
owns bo 72 /\owns owner 72 /\owns tab 88 /\
(forall a,Yct target 20 a ->exists base bytes,owns base bytes /\YA base bytes a) /\
w2n target+20<=dimword 64 /\Yo en heap /\aligned 3 heap /\w2n heap<=w2n Yy /\sourceBase<=w2n block.

Definition YhfX {F}(en:state 64 F)target bo owner tab:=
(exists bs block frontier,FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) /\
Yaj en bs 72 block /\YyJ en frontier block 20 24 YzC /\w2n frontier<=w2n bo) \/
(YjvD en target bo owner tab \/ Ye2g en bo owner tab).

Theorem YgnK input ctxt s0 k sys st last lower bo off target owner tab stop rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start body sys ->reached body sys block_lookup_tail st ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(body,sys))) ->FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) ->
off+8<=72 ->w2n bo+88<=w2n owner ->w2n owner+72<=w2n tab ->YaG(w2n stop)(globals st) ->
YrV st owner tab stop ->Ya st(strlit "addr")target ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->
(forall en,reached block_lookup_tail st record_read en ->Yl en=Yl st ->
Ya en(strlit "addr")target ->YhfX en target bo owner tab) ->
YrV last owner tab stop /\memory last(bo+n2w off)%w=memory st(bo+n2w off)%w.
Proof.
intros D start Sys At U P Time Name Small Old Gap Credit Row Addr Run Physical.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Sys)At)as Ms.
destruct(YoL _ st st last target rv(reached_root _ _) (proj1 Ms)Addr Run)
as[Eq|(en & fin & before & done_ & val & MarkAt & Entry & Key & Mark & Next & _ & ReadAt & Read & Exit)].
- split;[change(YrV(Yl last)owner tab stop)|change(memory(Yl last)(bo+n2w off)%w=memory st(bo+n2w off)%w)];now rewrite Eq.
- assert(Re:YrV en owner tab stop)by(change(YrV(Yl en)owner tab stop);now rewrite Entry).
pose proof(path_mapped _ _ _ _ Ms MarkAt)as Me.
pose proof(proj1(proj2(proj2 Row)))as Fit.
pose proof Credit as Floor0;destruct Floor0 as(h0 & H0 & Size0 & Cap0).
set(a:=(bo+n2w off)%w);assert(Pos:w2n a=w2n bo+off)by(unfold a;apply Yq;pose proof(w2n_lt h0);lia).
assert(Both:YrV fin owner tab stop /\memory fin a=memory en a).
{ destruct(Physical en MarkAt Entry Key)as[(bs & block & frontier & Bs & Slot & Empty & Before)|Live].
- split.
+ apply(YfE9 en fin owner tab stop val Me Re);[|exact Mark].
exists bs,block,frontier;repeat first[exact Bs|exact Slot|exact Empty|split];try lia.
rewrite Yq by(pose proof(w2n_lt h0);lia);lia.
+ destruct(YcPc en fin bs block frontier 20 24 val Me Bs Slot Empty Mark)as(_ & _ & Cells);apply Cells;lia.
- destruct Live as[Live|Reusable];[|exact(YkSh en fin bo off owner tab stop val Me Re Small Reusable Mark)].
destruct Live as(block & bs & heap & owns & Bs & Slot & Table & Range & Bo & Owner & Header & Query & FitK & Heap & Al & CapH & Low).
pose proof(YjZp en fin bs block heap target val owns Me Bs Slot Key Table Range Query FitK Heap Al CapH Low Mark)as(_ & Gl & Cells).
split.
+ destruct Re as(Ts & Empty);split;[rewrite Gl by(left;reflexivity);exact Ts|].
exact(YgHD en fin owner tab stop(Build_record_table 40 52 56 8)heap owns(proj1(evaluate_invariants _ _ _ _ Mark))Empty ltac:(change(48<=72);lia)Owner Header Range Cells).
+ pose proof(Range _ _ Bo)as Span.
apply(Cells bo 72 a Bo);unfold YA;lia. }
destruct Both as(Rf & W).
assert(Ce:YaG(w2n stop)(globals en))by(change(YaG(w2n stop)(globals(Yl en)));now rewrite Entry).
pose proof(YdFF(w2n stop)_(proj2 mark_heap_checks)en fin _ Me Ce Mark Logic.I)as Cf.
assert(Cb:YaG(w2n stop)(globals before))by(change(YaG(w2n stop)(globals(Yl before)));now rewrite Next).
destruct Cb as(hp & H & Bound & Cap).
assert(Rb:YrV before owner tab stop)by(change(YrV(Yl before)owner tab stop);now rewrite Next).
pose proof(Qaa.Yn _ _ _ _ _ _ At ReadAt)as Here.
pose proof(YaN _ _ _ _ Here)as End;rewrite Read in End;cbn[snd]in End.
assert(G:FLOOKUP(globals before)(strlit "bo")=Some(ValWord bo))
by(rewrite(proj2(Yam _ _(proj1 block_output_name_checked)_ _ _ _(proj1(path_mapped _ _ _ _ M Sys)) (eq_refl:keeps_key(strlit "bo")YnH body=true)Here));exact Name).
destruct(YfcV after_block_read start sys before lower bo(proj1(proj2 lookup_workspace_sites))M(Yad _ _ _ D)U P Sys Here ltac:(pose proof(evaluate_clock _ _ _ _ Read);lia)G)
as(_ & Front & buf & nib & Klo & Nlo & Live).
split.
+ change(YrV(Yl last)owner tab stop);rewrite Exit;change(YrV done_ owner tab stop).
exact(Ygbl input ctxt s0 k before done_ hp nib owner tab stop lower rv D
(Qaa.Yn _ _ _ _ _ _ Sys Here)Rb H Cap ltac:(lia)ltac:(lia)
(proj1(proj2(Live _ _(reached_root _ _))))ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)U P Read ltac:(lia)).
+ pose proof(initialized_witness_word input ctxt s0 k before done_ hp nib a lower rv D(Qaa.Yn _ _ _ _ _ _ Sys Here)H Cap ltac:(lia)
(proj1(proj2(Live _ _(reached_root _ _))))ltac:(lia)ltac:(lia)U P Read ltac:(lia))as Witness.
change(memory(Yl last)a=memory st a);rewrite Exit;change(memory done_ a=memory st a).
rewrite(YjH before done_ a rv(YN _ _(proj1 Ms)_ _ ReadAt)Witness Read).
change(memory(Yl before)a=memory st a);rewrite Next;change(memory fin a=memory st a);rewrite W.
change(memory(Yl en)a=memory st a);now rewrite Entry.
Qed.
End QcbC.

Module Qckr.
Import Qaz.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8.
Import QuF Qui Qwx Qcp QdD.
Import QbHa Q4H QjX Q2S QgF Qqz QZ.
Import QbKA QbKz Qip QfN QfW QaJd QcT QfT Qbs Qav QcG.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation record_read:=(Yh guestFn_record_pre_state_read).
Local Abbreviation setter:=(Yh guestFn_htab_set).

Import QcbA QKr.


Import QcbC.
Definition Ylsv {F}(sys:state 64 F)lower bo:=forall st last rv target owner tab stop,
reached body sys block_lookup_tail st ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->
lower<=clock last ->Ya st(strlit "addr")target ->YrV st owner tab stop ->
w2n bo+88<=w2n owner ->w2n owner+72<=w2n tab ->YaG(w2n stop)(globals st) ->
Yo sys owner ->block_prefix_frame sys st owner ->
forall en,reached block_lookup_tail st record_read en ->Yl en=Yl st ->
Ya en(strlit "addr")target ->YhfX en target bo owner tab.
End Qckr.

Module QdAH.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QG QN QT QJ QQ Qab Qae Qad Qcq QbI QdR QaO QaT QafZ Qc1 QQk Qahl Qav QaI Qbs Qn4 QdV Qac QU Qat Qda Qc0 QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdD QfL Qdk.
Import Qaa QcD Qco QaiA Qir Qdy.
Import QahR.
Import Qui QajQ Qcp.
Import Qf0 QaZ Qx0 Qah Qtl.
Import QvR QbG Qai QaN QaCc Qd4 Qbk6 Qwx Qip QbbT QaS Qbk7 Qev QiH Qcs Qan.
Import Qrw QLH QKr Qby.
Import QakN Qaa1.
Import Qaj9.
Import QGp.
Import Qau Qaj Qaf QaW Q16.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import QZ QcqO QfW Qjk QPq Q34 QcF.
Import QjW Q0c Q4r Qaat QaVW QcDk QI8 Qba Qah Qmv.
Import QaU7.
Import QbaL.
Import QLh Qaq.
Theorem YkIX(checked:bool)input ctxt s0 k sys st t key rv lower cap hp bs tab owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(YcyZ checked)sys ->
reached(YcyZ checked)sys block_lookup_tail st ->
Ya sys(strlit "target")key ->Ya st(strlit "addr")key ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),t) ->lower<=clock t ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yxu st cap bs tab owns ->w2n cap+24<=w2n hp ->
Yo st hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
forall base bytes a,owns base bytes ->YA base bytes a ->w2n bs<=w2n a ->memory t a=memory st a.
Proof.
intros D start Root Site Target Key Run Cut U P Rows Room Hp Al Hi Bounds base bytes a Member Cell Above.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)Site)as Ms.
destruct(YoL block_lookup_tail st st t key rv(reached_root _ _) (proj1 Ms)Key Run)as[Frame|(en & fin & before & last & v & At & Frame & KeyE & Mark & Next & _ & After & End & Exit)].
- change(memory(Yl t)a=memory(Yl st)a);rewrite Frame;reflexivity.
- assert(Me:mapped en)by(change(mapped(Yl en));rewrite Frame;exact Ms).
assert(Re:Yxu en cap bs tab owns)by(change(Yxu(Yl en)cap bs tab owns);rewrite Frame;exact Rows).
assert(He:Yo en hp)by(change(Yo(Yl en)hp);rewrite Frame;exact Hp).
pose proof Re as(Bs & Slot & Low & Gap & Fit & _).
assert(Before:exists owner,FLOOKUP(globals sys)(strlit "bs")=Some(ValWord owner) /\w2n key+24<=w2n owner).
{ destruct checked;[exact(Ybcw input ctxt s0 k sys key D Root Target)|exact(Y7Y input ctxt s0 k sys key D Root Target)]. }
destruct Before as(owner & Bo & Older).
pose proof(Yn _ _ _ _ _ _ Site At)as MarkSite.
assert(C:keeps_key(strlit "bs")Ydm(YcyZ checked)=true)by(destruct checked;vm_compute;reflexivity).
rewrite(proj2(Yam _ _(proj1 Qmv.block_pointer_after_init)_ _ _ _(YN _ _(proj1 M)_ _ Root)C MarkSite)),Bo in Bs;injection Bs as <-.
destruct(YgPc en fin hp owner tab key v owns Me(YaNI en cap hp owner tab owns Re ltac:(lia))He Al Hi Bounds KeyE(YdIq en hp tab key ltac:(lia)ltac:(lia))Mark)as(markhp & Hm & Am & Span & Rm).
destruct(Bounds base bytes Member)as(Lo & Min & Top).
pose proof(YjZo en fin cap owner tab hp v owns Me Re ltac:(lia)He Hi Mark base bytes Member Lo Min Top a Cell)as KeepMark.
assert(Rb:Yxu before markhp owner tab owns)by(change(Yxu(Yl before)markhp owner tab owns);rewrite Next;exact Rm).
assert(Hb:Yo before markhp)by(change(Yo(Yl before)markhp);rewrite Next;exact Hm).
pose proof(YaN _ _ _ _ After)as Time;rewrite Run,End in Time;cbn[snd]in Time.
destruct(ltac:(destruct checked;[exact(YfCN input ctxt s0 k sys before last markhp owner tab lower rv D Root(Yn _ _ _ _ _ _ Site After)Hb(proj2 Span) (YbLu _ _ _ _ _ Rb)U P End ltac:(lia))|exact(YgWn input ctxt s0 k sys before last markhp owner tab lower rv D Root(Yn _ _ _ _ _ _ Site After)Hb(proj2 Span) (YbLu _ _ _ _ _ Rb)U P End ltac:(lia))]):exists stop,Yo last stop /\ w2n markhp<=w2n stop<=w2n Yy /\YDP last stop owner tab /\ FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals before)(strlit "ts") /\ forall a,w2n owner<=w2n a ->w2n a+8<=w2n markhp ->memory last a=memory before a)as(stop & H & Lim & L & Ts & Keep).
destruct(evaluate_invariants _ _ _ _ End)as(Dom & _ & Byte & _).
assert(Rl:Yxu last markhp owner tab owns)by(apply(YbUL before last markhp owner tab owns Rb);[rewrite(proj1 L),(proj1 Rb);reflexivity|exact Dom|exact Byte|exact Keep]).
change(memory(Yl t)a=memory(Yl st)a);rewrite Exit,<-Frame.
change(memory last a=memory en a);rewrite Keep by(unfold YA in Cell;lia).
change(memory(Yl before)a=memory en a);rewrite Next;exact KeepMark.
Qed.
End QdAH.

Module QdAI.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QG QN QT QJ QQ Qab Qae Qad Qcq QbI QdR QaO QaT QafZ Qc1 QQk Qahl Qav QaI Qbs Qn4 QdV Qac QU Qat Qda Qc0 QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdD QfL Qdk.
Import Qaf Qaa QcD Qco QaiA Qir Qdy.
Import QahR.
Import Qui QajQ Qcp.
Import Qf0 QaZ Qx0 Qah Qtl.
Import QvR QbG Qai QaN QaCc Qd4 Qbk6 Qwx Qip QbbT QaS Qbk7 Qev QiH Qcs Qan.
Import Qrw QLH QKr Qby.
Import QakN Qaa1.
Import Qaj9.
Import QcF QGp.
Import Qaj Qau QPd QbM8 Qa76 QbWH QbWI.
Import SourceSemantics.
Local Opaque guestAst.
Import Q4H.
Import Qaqu Qa5g Qaat QjW Q0c QLh QZ.
Import Qb8I QaCd QbaL QasI.
Import QdAH Qaq QjX QY.
Theorem YhZX input ctxt s0 k sys wrapper lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_checked_system_transaction)sys ->follows_route YbeW(Yh guestFn_process_checked_system_transaction)sys YXD wrapper ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->lower<=clock wrapper ->
exists lookup codefin cv ready owner addr ct ce cur,
reached QG.entry_call start(Yh guestFn_process_checked_system_transaction)sys /\
reached(Yh guestFn_process_checked_system_transaction)sys(Yh guestFn_get_code)lookup /\
evaluate(Yh guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\
reached(Yh guestFn_process_checked_system_transaction)sys YQe ready /\
follows_route Yafr YQe ready YXD wrapper /\Yl ready=Yl codefin /\
Yo sys owner /\clock wrapper<=clock sys /\
forall bs tab prior,Yxu sys owner bs tab prior ->
(forall b n,prior b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n owner) ->
exists next,Yo lookup next /\w2n cur<=w2n next<=w2n Yy /\
YrV lookup owner ct ce /\YOD lookup owner addr cur ct ce /\
Yxu lookup next bs tab(YdNQ prior owner cur) /\
forall b n a,prior b n ->YA b n a ->w2n bs<=w2n a ->memory lookup a=memory sys a.
Proof.
intros D start Site Path U P Cut.
destruct(YhZW input ctxt s0 k sys wrapper lower D Site Path U P Cut)as(st & fin & rv & lookup & codefin & cv & ready & target & owner & addr & ct & ce & cur & Root & At & Look & Code & Ready & Route & Frame & Run & Time & Ptr & Al & Hi & SysTarget & Target & Base & SysTime & Cr & Ar & FinFrame & Prefix & Carry & Slice & AM).
exists lookup,codefin,cv,ready,owner,addr,ct,ce,cur;do 8(split;[assumption|]).
intros bs tab prior Rows Bounds.
pose proof Rows as(_ & _ & Low & Gap & Fit & _).
assert(Floor:112<=w2n owner)by(assert(112<=w2n YF)by(vm_compute;discriminate);lia).
set(owns:=YdNQ prior owner cur).
pose proof(Yc2f sys st owner owner bs tab owns(Prefix Floor)(N.le_refl _)(Yki2 sys owner cur bs tab prior Rows))as St.
pose proof Ar as(_ & _ & O & T & CE & Limit & _).
assert(Sizes:forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n cur).
{ intros b n[Old|(H & S & _ & E)];[destruct(Bounds b n Old)as(H & S & E)|];repeat split;lia. }
destruct(YkJi true input ctxt s0 k sys st fin target rv lower owner cur bs tab owns D Root At SysTarget Target Run ltac:(lia)U P St ltac:(lia)Ptr Al Hi Sizes)as(h & H & Lim & RowsF & Ts & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Af:YOD fin owner addr cur ct ce)by(apply(YbkQ st fin owner addr cur ct ce Ar Ts Dom Byte);intros;apply Keep;lia).
assert(Cf:YrV fin owner ct ce).
{ apply(YciI st fin owner ct ce Cr Ts Dom);unfold Yj;intros;apply Keep;rewrite Yq by(pose proof(w2n_lt cur);lia);lia. }
destruct(AM h H Lim Af)as(next & Np & More & An).
destruct(Slice h h bs tab H(proj2 Lim)(N.le_refl _)(YbLu _ _ _ _ _ RowsF))as(other & Ho & _ & Bl).
destruct(FinFrame h H(proj2 Lim))as(Dl & El & Ml).
exists next;split;[exact Np|split;[lia|split;[exact(Carry Cf)|split;[exact An|]]]].
split.
- apply(YaNI lookup h next bs tab owns);[|lia].
apply(YbUL fin lookup h bs tab owns RowsF);[rewrite(proj1 Bl),(proj1 RowsF);reflexivity|exact Dl|exact El|intros;apply Ml;lia].
- intros b n a Member Cell Above;destruct(Bounds b n Member)as(Blo & Bsz & Bend).
pose proof(YkIX true input ctxt s0 k sys st fin target rv lower owner cur bs tab owns D Root At SysTarget Target Run ltac:(lia)U P St ltac:(lia)Ptr Al Hi Sizes b n a(or_introl Member)Cell Above)as W.
rewrite Ml by(unfold YA in Cell;lia);rewrite W;destruct(Prefix Floor)as(_ & _ & _ & Words);apply Words;unfold YA in Cell;lia.
Qed.
End QdAI.

Module Qcks.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qalp Qdm Qb2 Qf5.
Import Qej Qdh Qac.
Import QYX QjW Qaat Qrw Qb4 Qaz.
Import Qfy QbhF QdT.
Import QnZ Qaob.
Definition YdI3 {F}(s:state 64 F)bo arr idx:=YHV s bo arr idx /\
forall buf bs,FLOOKUP(globals s)sk_key=Some(ValWord buf) ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
w2n bs<=w2n bo /\w2n buf+64<=w2n bo.
End Qcks.

Module QdAJ.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QG QN QT QJ QQ Qab Qae Qad Qcq QbI QdR QaO QaT QafZ Qc1 QQk Qahl Qav QaI Qbs Qn4 QdV Qac QU Qat Qda Qc0 QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdD QfL Qdk.
Import Qaf Qaa QcD Qco QaiA Qir Qdy.
Import QahR.
Import Qui QajQ Qcp.
Import Qf0 QaZ Qx0 Qah Qtl.
Import QvR QbG Qai QaN QaCc Qd4 Qbk6 Qwx Qip QbbT QaS Qbk7 Qev QiH Qcs Qan.
Import Qrw QLH QKr Qby.
Import QakN Qaa1.
Import Qaj9.
Import QcF QGp.
Import Qaj Qau QPd QbM8 Qa76 QbWH QbWI.
Import SourceSemantics.
Local Opaque guestAst.
Import Q4H QjX.
Import Qa5g QbH QjW Q5C Qaat QPd Qao9 QLH.
Import QbR3 QaCd Qb8I QasI QYX QaaL Qp5.
Import QaXJ QdAI QcbA Qcks QnZ QdT QgG.
Import Qfy Qaob QY Qaq QZ.
Theorem YhZp input ctxt s0 k sys wrapper lower bo arr idx:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_checked_system_transaction)sys ->
follows_route YbeW(Yh guestFn_process_checked_system_transaction)sys YXD wrapper ->
lower<=clock wrapper ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
YdI3 sys bo arr idx ->
exists ready hp,reached(Yh guestFn_process_checked_system_transaction)sys YQe ready /\
follows_route Yafr YQe ready YXD wrapper /\
YdI3 ready bo arr idx /\Yo ready hp /\w2n hp<=w2n Yy.
Proof.
intros D start Root Path Cut U P((base & buf & bs & tab & Hb & K & Low & OutGap & Fields & Rows) & Ordered).
pose proof(Ordered buf bs K(proj1 Rows))as(Below & Away).
destruct(YhZX input ctxt s0 k sys wrapper lower D Root Path U P Cut)as(lookup & fin & cv & ready & owner & addr & ct & ce & cur & _ & Look & Code & Visit & Route & Frame & Base & Time & Input).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YfCd start sys M(Yad _ _ _ D)Root)as(key & actual & Ptr & Gap & Stable).
unfold Yo in Ptr,Hb,Base;rewrite Base in Ptr,Hb;injection Ptr as <-;injection Hb as <-.
pose proof(Stable _ _(reached_root _ _))as Sk;rewrite K in Sk;injection Sk as <-.
set(prior:=YJu buf bo arr)in *.
destruct Fields as(Bo & Ends & (hp0 & Ptr0 & Fit & High) & Cells).
rewrite Base in Ptr0;injection Ptr0 as <-.
assert(Bounds:forall b n,prior b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n owner)by(intros b n[[-> ->]|[[-> ->]|[-> ->]]];repeat split;lia).
destruct(Input bs tab prior Rows Bounds)as(next & Pn & Room & Cr & Ar & Bl & Old).
pose proof Ar as(_ & _ & O & T & CEnd & Limit & _).
assert(Ml:mapped lookup)by exact(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)Look).
pose proof(Stable _ _ Look)as Key.
destruct(Yf98 lookup fin next owner ct ce buf cv Ml Pn(proj2 Room)Cr ltac:(lia)ltac:(lia)ltac:(lia)Key ltac:(lia)Code)as(Post & _).
set(owns:=YdNQ prior owner cur).
assert(Tab:owns ct(w2n ce-w2n ct))by(right;unfold YfvF;repeat split;lia).
pose proof(YjZn lookup fin next owner ct ce buf cv bs tab owns Ml Pn(proj2 Room)Cr ltac:(lia)ltac:(lia)ltac:(lia)Key ltac:(lia)Bl(or_introl(or_introl(conj eq_refl eq_refl)):owns buf 64)Tab Code)as Done.
assert(Hr:Yo ready next)by(change(Yo(Yl ready)next);rewrite Frame;exact Post).
exists ready,next;split;[exact Visit|split;[exact Route|split;[|exact(conj Hr(proj2 Room))]]].
assert(Br:FLOOKUP(globals ready)(strlit "bo")=Some(ValWord bo)).
{ rewrite(proj2(Yam _ _(proj1 Qaob.output_tail_keeps_record)_ _ _ _(YN _ _(proj1 M)_ _ Root) (eq_refl:keeps_key(strlit "bo")YbLq(Yh guestFn_process_checked_system_transaction)=true)Visit));exact Bo. }
assert(RowsR:Yxu ready next bs tab prior).
{ change(Yxu(Yl ready)next bs tab prior);rewrite Frame.
apply(YfvI fin next bs tab owns prior);[intros;now left|exact Done]. }
pose proof(Stable _ _ Visit)as Sk.
split;[|intros buf' bs' K' B';rewrite Sk in K';injection K' as <-;rewrite(proj1 RowsR)in B';injection B' as <-;auto].
exists next,buf,bs,tab;split;[exact Hr|split;[exact Sk|split;[exact Low|split;[exact OutGap|split;[|exact RowsR]]]]].
split;[exact Br|split;[exact Ends|split;[exists next;split;[exact Hr|lia]|]]].
intros off value Member;pose proof(Cells off value Member)as(Sz & Dom & W);split;[exact Sz|split].
- rewrite(proj2(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)Visit)),<-(proj2(path_mapped _ _ _ _ M Root));exact Dom.
- assert(Off:off=56 \/off=64)by(destruct Member as[E|[E|[]]];apply(f_equal fst)in E;cbn in E;auto).
assert(Addr:w2n(bo+n2w off)%w=w2n bo+off)by(apply Yq;pose proof(w2n_lt owner);lia).
change(memory(Yl ready)(bo+n2w off)%w=Word value);rewrite Frame.
change(memory fin(bo+n2w off)%w=Word value).
rewrite(Yeix lookup fin next owner ct ce buf cv(bo+n2w off)%w Ml Pn(proj2 Room)Cr ltac:(lia)ltac:(lia)ltac:(lia)Key ltac:(lia)ltac:(lia)ltac:(lia)Code).
rewrite(Old bo 72(bo+n2w off)%w(or_intror(or_introl(conj eq_refl eq_refl)))ltac:(unfold YA;lia)ltac:(lia));exact W.
Qed.
End QdAJ.

Module QaLW.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QIJ Qa71 Qa6B Qae Qad QaC QaY.
Import QbbU QaGs QaB QZ Qp5 Q0c QLh QU.
Import Qam QaJ8 QaI QbbV QaXJ Qase QasI Qa5g QjW QYX QaaL QG QJ Qaf Qav Qc0 Qab QbaL.
Import Qfy QnZ.
Import QKz.
Import QdT Qaat QY.
Lemma Ylfa {F}(s fin:state 64 F)bo arr idx rv:
code s=Yi ->Ya s(strlit "n")(n2w 8) ->YHV s bo arr idx ->
evaluate(Yh guestFn_alloc,s)=(Some(panSem.Return rv),fin) ->
YHV fin bo arr idx.
Proof.
intros C N(hp & buf & bs & tab & H & Sk & Low & Gap & (B & BoEnd & (base & Q & Fits & Hi) & Fields) & Rows)Run.
unfold Yo in H;rewrite H in Q;injection Q as <-.
destruct(YdK _ _ _ _ C N Run)as(p & Ptr & Grow & Limit & Out & Mem & G).
rewrite H in Ptr;injection Ptr as <-;set(stop:=Yaa hp(n2w 8))in *.
specialize(Grow Hi);destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exists stop,buf,bs,tab;split;[unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity|split;[rewrite G,FLOOKUP_UPDATE;exact Sk|split;[exact Low|split;[exact Gap|split]]]].
- split;[rewrite G,FLOOKUP_UPDATE;exact B|split;[exact BoEnd|split]].
+ exists stop;split;[rewrite G,FLOOKUP_UPDATE;reflexivity|lia].
+ intros off value V;destruct(Fields _ _ V)as(Size & D & W);split;[exact Size|split;[rewrite Dom;exact D|unfold Yj in *;now rewrite Mem]].
- apply(YaNI fin hp stop bs tab _);[|lia].
apply(YbUL s fin hp bs tab _ Rows);[rewrite G,FLOOKUP_UPDATE;reflexivity|exact Dom|exact Byte|intros;now rewrite Mem].
Qed.
End QaLW.

Module QaJX.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qan Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB QfP QaZ Q6N.
Import Qf5 Qb2 Qey.
Import Qdm Qej Qac.
Import Qdh QaaL QPr Qc1 QaN Qai QaW.
Import QLh QaXJ QaCd QasI QYX Qp5 Q4H QbR3 QjW Q0c.
Import QaFz QdAJ Qcks QnZ QaLW QKz.
Theorem YbVQ input ctxt s0 k sys wrapper lower bo arr idx:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_checked_system_transaction)sys ->
follows_route YbeW(Yh guestFn_process_checked_system_transaction)sys YXD wrapper ->
lower<=clock wrapper ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
YdI3 sys bo arr idx ->YHV wrapper bo arr idx.
Proof.
intros D start Root Path Cut U P Tab.
destruct(YhZp input ctxt s0 k sys wrapper lower bo arr idx D Root Path Cut U P Tab)as(ready & hp & At & Route & St & H & Hi).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YN _ _(proj1(path_mapped _ _ _ _ M Root))_ _ At)as C.
destruct Route as(p & mid & [= <-] & Step & q & after & [= <-] & Entry & _ & ->).
change(child_run(Seq Yamp Yaqt)ready Yaqt mid)in Step;inversion Step;subst.
match goal with H:evaluate(Yamp,_)=(None,_) |- _=>apply YbGy in H;subst end.
change(child_run(DecCall(strlit "empty")One(strlit "alloc")[panLang.Const(n2w 8)]YQg)ready YQg wrapper)in Entry.
inversion Entry;subst;match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Tick)end.
all:change(Some[ValWord(n2w 8)]=Some vs)in Args;injection Args as <-.
all:assert(Fn:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity);
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[|discriminate Look].
- injection Look as Bad _ _;discriminate Bad.
- injection Look as BodyEq LocEq RtEq;subst.
lazymatch goal with Run:evaluate(_,?en)=(Some(panSem.Return ?rv),?fin) |- _=>
change(evaluate(Yh guestFn_alloc,en)=(Some(panSem.Return rv),fin))in Run;
assert(Se:YHV en bo arr idx)by(exact(YaDE ready en bo arr idx eq_refl eq_refl eq_refl eq_refl(proj1 St)));
pose proof(Ylfa en fin bo arr idx rv C eq_refl Se Run)as Last;
exact(YaDE fin _ bo arr idx eq_refl eq_refl eq_refl eq_refl Last)end.
Qed.
End QaJX.

Module QdAK.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.
Import Q4I Qg7 QfO Qcg QeZ.
Import QY QMl QdC Qana QaP QlA QjZ Qjm.
Import alignment.
Import Qax QAc Qa8 Qfs QaM Qci Qbe Qag Qbv Qd1 Qao Qbr Qbw QbU.
Import Qab QjH Qti QcG Qd8 Qdg QfC Qlb QcI QaS Qg7.
Import Qch QcR QarF.
Import QOi QiH Qbt Qam.
Import QgF Qak Qgk Qah Qdv Qde.
Import QcN.
Import Qa7 QJa Q1t Qyb.
Import QaNu QDI Qcg QfO Q4I.
Import Qdy QbH QQg Qir QRY Qdb QaZ Qbz QbR Qbk Qct QbOG.
Import QeK Qn4 Qe4 QaW Qcvp Qa5o Qsf Qbs QaB Qe7 Qbu.
Import QbPh QbJ Qabe Qac Qav.
Import QFY Qo8 Qi9 QDg.

Import Qaa.

 
Theorem Ylup {F}(start sys w t:state 64 F)lower(req a msg:word 64)rv:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->w2n a+8<=w2n req ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Yg0 w ->YaG(w2n req)(globals w) ->Ya w(strlit "m")msg ->
evaluate(Yg0,w)=(Some(panSem.Return rv),t) ->lower<=clock t ->
(forall en z out,Yl en=Yl w ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ybe en ->reached QG.entry_call start Ybe en ->evaluate(Ybe,en)=(Some(panSem.Return(ValWord out)),z) ->
lower<=clock z ->w2n req<=w2n out ->
forall p st args pc ls sh v u,top_reached Ybe en p st ->YJ p(strlit "process_message")args ->
QJ.entry_call st(strlit "process_message")args pc ls sh ->evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return v),u) ->memory u a=memory st a) ->
(forall en z out,Yl en=Yl w ->forall u v,reached QG.entry_call start Ybe en ->evaluate(Ybe,en)=(Some(panSem.Return(ValWord out)),z) ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YeX u ->memory u=memory z ->globals u=globals z ->clock u=clock z ->
Ya u(strlit "out")out ->w2n req<=w2n out ->evaluate(Ybk,u)=(None,v) ->lower<=clock v ->
memory v a=memory u a) ->
memory t a=memory w a.
Proof.
intros M B U P Small Sys RootL Name Msg Run Time Wrapper Merge.
pose proof(Yn _ _ _ _ _ _ Sys RootL)as Root.
pose proof(YN _ _(proj1 M)_ _ Root)as C.
change(reached QG.entry_call start Yat7 w)in Root.
change(reached(Yh guestFn_process_unchecked_system_transaction)sys Yat7 w)in RootL.
change(evaluate(Yat7,w)=(Some(panSem.Return rv),t))in Run.
assert(Binding:Yat7=DecCall(strlit "out")One(strlit "process_message_call")[Var Local(strlit "m")]Yapu)by(vm_compute;reflexivity).
pose proof(YJC start w msg lower M B Root U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)Msg)as(ptr & Good & Region & Field).
rewrite Binding in Root,RootL,Run.
destruct(YeE _ _ _ _ _ _ _ _ _ _ RootL Run)as(vs & body & ls & rt & val & z & last & Args & Look & En & Call & Post & Tail & Frame & Clock).
destruct route_callers as(_ & _ & _ & _ & Fn & _).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Arg:Ya(set_locals ls(dec_clock w))(strlit "msg")msg).
{ cbn[extra.OPT_MMAP eval]in Args;rewrite Msg in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- _|discriminate Look];reflexivity. }
set(en:=set_locals ls(dec_clock w))in *.
destruct(YCf en z val C Call)as(out & -> & Heap & Room).
set(u:=set_var(strlit "out")(ValWord out)(set_locals(locals w)z))in *.
rewrite system_tail_shape in Post,Tail.
destruct(YaB panLang.Skip _ _ _ _ eq_refl Tail)as(pre & Skip & Suffix).
rewrite evaluate_eqn in Skip;injection Skip as <-.
assert(Here:reached(Yh guestFn_process_unchecked_system_transaction)sys YeX u)by(eapply reached_child;[exact Post|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
rewrite system_incorporate_shape in Suffix.
destruct(YaB Ybk _ _ _ _ eq_refl Suffix)as(v & Inc & Mark).
assert(AtMark:reached(Yh guestFn_process_unchecked_system_transaction)sys Yon v)by(rewrite system_incorporate_shape in Here;eapply reached_child;[exact Here|eapply seq_right_run;exact Inc]).
pose proof(evaluate_clock _ _ _ _ Mark)as Cm;pose proof(evaluate_clock _ _ _ _ Inc)as Ci.
assert(Tz:lower<=clock z)by(change(clock v<=clock z)in Ci;lia).
destruct Name as(h & H & Rm & Cap).
change(Yo w out)in Heap;unfold Yo in Heap;rewrite H in Heap;injection Heap as ->.
assert(O:Ya u(strlit "out")out)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ov:Ya v(strlit "out")out).
{ destruct(YbI _ _ _ _ _ Inc Logic.I)as(x & q & l & sh & value & end_ & _ & _ & _ & _ & ->);exact O. }
assert(Older:w2n a+8<=w2n out).
{ lia. }
pose proof(YbRn start v last lower out _ rv M B U P(Yn _ _ _ _ _ _ Sys AtMark)Ov Older ltac:(lia)Mark)as Clean.
change(memory t a=memory w a).
rewrite(f_equal(fun s=>memory s a)Frame : memory t a=memory last a),Clean.
rewrite(Merge en z out eq_refl u v(Yn _ _ _ _ _ _ Sys En)Call Here eq_refl eq_refl eq_refl O Rm Inc ltac:(lia)).
apply(Yfdf en z out a msg ptr(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys En))Arg Region Field Good Call Older).
- specialize(Room ltac:(change(w2n out<=w2n Yy)in Cap;change(w2n out<=w2n Yy);exact Cap));change(w2n out+96<=18446744073709551616);unfold scratchStart in Room;lia.
- exact(Wrapper en z out eq_refl En(Yn _ _ _ _ _ _ Sys En)Call Tz Rm).
Qed.
End QdAK.

Module QcJR.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qhi Qac.
Import Qaz.
Import Qar Qb4 QeB Qeb Qfy QaD.
Import QFq.

Import Qbn Qe3 Qck Qfd QaG Qa9 Qef QdR Qas Qdm Qdh Qej QdC QcB Qai QR4 Qmy Qaq Qa4 QaL.
Import alignment.
Import QI9 QFq.


Import Qa76.


Import Qdy.
Import QiW QbJ Qabe QeK Qbt.
Import QDg.
Import Qcvp QRY QQg QbOG.
Import Qaz.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8.
Import QuF Qui Qwx Qcp QdD.
Import QbHa Q4H QjX Q2S QgF Qqz QZ.
Import QbKA QbKz Qip QfN QfW QaJd QcT QfT Qbs QcG.
Import QbbT.
Import Qx0 QfL Qe2.
Import Qmy Qk2 Qtl QlY.
Import QcbB Qbf Qh6.
Import QaF7 QbC QaA.
Import QasI QaJX QnZ Qcks QaG Qe0.
Import Qaob Qrw.
Import QcbA QKr.
Import QcbC.
Import Qam Qn0 Qb7 Qc1 QaB Qav Qc0 Qai.
Import Qckr Qcx.

Import QdAK.
Open Scope N_scope.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).

 
Theorem YfWm input ctxt s0 k sys ready last lower bo(a:word 64)rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start body sys ->reached body sys YkT ready ->
evaluate(YkT,ready)=(Some(panSem.Return rv),last) ->lower<=clock last ->
FLOOKUP(globals ready)(strlit "bo")=Some(ValWord bo) ->w2n a+8<=w2n bo+72 ->
(forall w,reached body sys Yg0 w ->
(forall en z out,Yl en=Yl w ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ybe en ->reached QG.entry_call start Ybe en ->evaluate(Ybe,en)=(Some(panSem.Return(ValWord out)),z) ->
lower<=clock z ->forall req:word 64,w2n a+8<=w2n req ->w2n req<=w2n out ->
forall p st args pc ls sh v u,top_reached Ybe en p st ->YJ p(strlit "process_message")args ->
QJ.entry_call st(strlit "process_message")args pc ls sh ->evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return v),u) ->memory u a=memory st a) /\
(forall en z out,Yl en=Yl w ->forall u v,reached QG.entry_call start Ybe en ->evaluate(Ybe,en)=(Some(panSem.Return(ValWord out)),z) ->
reached body sys YeX u ->memory u=memory z ->globals u=globals z ->clock u=clock z ->
Ya u(strlit "out")out ->forall req:word 64,w2n a+8<=w2n req ->w2n req<=w2n out ->evaluate(Ybk,u)=(None,v) ->lower<=clock v ->
memory v a=memory u a)) ->
memory last a=memory ready a.
Proof.
intros D start Pr Sv Sys R Tail Tlast Name Small Cbs.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D)).
pose proof(Yad _ _ _ D)as B.
pose proof(evaluate_clock _ _ _ _ Tail)as Tready.
pose proof(Yn _ _ _ _ _ _ Sys R)as Root.
destruct(YaTy Ybac YkT start ready lower system_environment_after_record M B Pr Sv Root ltac:(lia))
as(b0 & h & Hb & H & Gap & Hi);rewrite Name in Hb;injection Hb as <-.
destruct(YafW YFr YkT Yg0 ready last rv returning_system_constructor_path Tail)
as(w & finish & Way & Eval & Memory & Time).
destruct(Y05 sys ready w h(path_mapped _ _ _ _ M Sys)(path_mapped _ _ _ _ M Root)H Hi R Way)
as(msg & Msg & Low & Alloc & Earlier).
pose proof(Yn _ _ _ _ _ _ R(Yd3 _ _ _ _ _ Way))as W.
assert(Safe:w2n a+8<=w2n h)by(pose proof(w2n_lt h);lia).
rewrite(f_equal(@memory _ _)Memory:memory last=memory finish).
transitivity(memory w a);[|exact(Earlier a Safe)].
destruct(Cbs w W)as(Pm & Inc).
apply(Ylup start sys w finish lower msg a msg rv M B Pr Sv ltac:(lia)Sys W Alloc Msg Eval ltac:(lia)).
- intros en z out Same Actual Visit Call Cut Older;exact(Pm en z out Same Actual Visit Call Cut msg ltac:(lia)Older).
- intros en z out Same u v Visit Call Here Mem G Cl Out Older Inc0 Cut;exact(Inc en z out Same u v Visit Call Here Mem G Cl Out msg ltac:(lia)Older Inc0 Cut).
Qed.
End QcJR.

Module QaG3.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qan Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB QfP QaZ Q6N.
Import Qf5 Qb2 Qey.
Import Qdm Qej Qac.
Import Qdh QaaL Qp5 QPr Qc1 QaN Qai QaW.
Import QaCd QasI QaFz QmI.
Local Abbreviation checked_body:=(Yh guestFn_process_checked_system_transaction).
Definition YcqX {F} ds p:=forall(s sys:state 64 F),mapped s ->reached p s sysbody sys ->
exists w,follows_route ds p s YQg w /\reached YQg w sysbody sys.
Lemma YiO4 {F}:@YcqX F[]YQg.
Proof. intros s sys M R;exists s;exact(conj(conj eq_refl eq_refl)R). Qed.
Lemma YfZT {F}ds p q:Seq p q<>sysbody ->excludes_site YHq YUQ p=true ->
@YcqX F ds q ->@YcqX F(seq_second::ds)(Seq p q).
Proof.
intros Diff No Next s sys M R;destruct(Yalp s sys p q Diff No M R)as(u & Run & Rest & At).
destruct(Next u sys(path_mapped _ _ _ _ M At)Rest)as(w & Way & Last).
exists w;split;[exists q,u;split;[reflexivity|split;[apply seq_right_run;exact Run|exact Way]]|exact Last].
Qed.
Lemma YfZQ {F}ds name sh f args q:YUQ f=true ->
@YcqX F ds q ->@YcqX F(binding_tail::ds)(DecCall name sh f args q).
Proof.
intros Allowed Next s sys M R;destruct(Ya5 _ _ _ _ R)as[(Bad & _)|(p & u & E & Rest)];[discriminate Bad|];inversion E;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>
pose proof(Yeh YHq YUQ(proj1 header_excludes_system)_ _ _ _ _ _(proj1 M)H Allowed)as No end.
pose proof(YaT _ _(proj1 header_excludes_system)p(set_locals ls(dec_clock s))_ _(proj1 M)No Rest)as Bad;discriminate Bad.
- lazymatch type of Rest with reached ?body ?st _ _=>destruct(Next st sys(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _(reached_root _ s)E))Rest)as(w & Way & Last);
exists w;split;[exists body,st;exact(conj eq_refl(conj E Way))|exact Last]end.
Qed.
Lemma YbVR {F}:@YcqX F YbeW checked_body.
Proof.
apply YfZT;[discriminate|reflexivity|].
apply YfZQ;[reflexivity|].
apply YfZT;[discriminate|reflexivity|].
apply YfZQ;[reflexivity|apply YiO4].
Qed.
Definition Yce7:=match YQg with DecCall _ _ _ _ q=>q|_=>Skip end.
End QaG3.

Module QaH4.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qan Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB QfP QaZ Q6N.
Import Qf5 Qb2 Qey.
Import Qdm Qej Qac.
Import Qdh QaaL Qp5 QPr Qc1 QaN Qai QaW.
Import QaCd QasI QaFz QmI.
Local Abbreviation checked_body:=(Yh guestFn_process_checked_system_transaction).
Import QcE QaC Q28 QaG3.
Definition YbOD {F} ds p:=forall(s t:state 64 F)v,evaluate(p,s)=(Some(panSem.Return v),t) ->
exists w z,follows_route ds p s YQg w /\evaluate(YQg,w)=(Some(panSem.Return v),z) /\
Yl t=Yl z /\clock t=clock z.
Lemma YkR8 {F}:@YbOD F[]YQg.
Proof. intros s t v Run;exists s,t;exact(conj(conj eq_refl eq_refl)(conj Run(conj eq_refl eq_refl))). Qed.
Lemma YkSa {F} p q ds:falls_through p=true ->@YbOD F ds q ->
@YbOD F(seq_second::ds)(Seq p q).
Proof.
intros Fall IH s t v Run;destruct(YaB p q s t v Fall Run)as(u & Pre & Next).
destruct(IH _ _ _ Next)as(w & z & Way & Out & Frame & Credit).
exists w,z;split;[exists q,u;split;[reflexivity|split;[apply seq_right_run;exact Pre|exact Way]]|auto].
Qed.
Lemma YgXr {F} k sh f args q ds:@YbOD F ds q ->
@YbOD F(binding_tail::ds)(DecCall k sh f args q).
Proof.
intros IH s t v Run;destruct(YaZo k sh f args q s t v Run)as(u & last & E & Tail & ->).
destruct(IH _ _ _ Tail)as(w & z & Way & Out & Frame & Credit).
exists w,z;split;[exists q,u;exact(conj eq_refl(conj E Way))|exact(conj Out(conj Frame Credit))].
Qed.
Lemma YdS5 {F} g eid arg q(s t:state 64 F)v:
evaluate(Seq(If g(Raise eid arg)Skip)q,s)=(Some(panSem.Return v),t) ->
evaluate(If g(Raise eid arg)Skip,s)=(None,s) /\ evaluate(q,s)=(Some(panSem.Return v),t).
Proof.
rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _));cbn[evaluate_body].
destruct(eval s g)as[[[w]| |]|];try discriminate;destruct(negb _).
- rewrite evaluate_eqn;cbn[evaluate_body];destruct(FLOOKUP _ _),(eval s arg);try discriminate;destruct(_ && _)%bool;discriminate.
- rewrite(evaluate_eqn Skip);cbn[evaluate_body];auto.
Qed.
Lemma YkR9 {F}g eid arg q ds:@YbOD F ds q ->
@YbOD F(seq_second::ds)(Seq(If g(Raise eid arg)Skip)q).
Proof.
intros IH s t v Run;destruct(YdS5 _ _ _ _ _ _ _ Run)as(G & Tail).
destruct(IH _ _ _ Tail)as(w & z & Way & Body & Fr & Time);exists w,z;split;[exists q,s;split;[reflexivity|split;[apply seq_right_run;exact G|exact Way]]|auto].
Qed.
Lemma Yb9j {F}:@YbOD F YbeW checked_body.
Proof.
apply YkSa;[reflexivity|apply YgXr].
apply YkR9,YgXr,YkR8.
Qed.
End QaH4.

Module QaKJ.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qan Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB QfP QaZ Q6N.
Import Qf5 Qb2 Qey.
Import Qdm Qej Qac.
Import Qdh QaaL Qp5 QPr Qc1 QaN Qai QaW.
Import QaCd QasI QaFz QmI.
Local Abbreviation checked_body:=(Yh guestFn_process_checked_system_transaction).
Import QcE QaC Q28 QaG3.
Import QaH4 Qcks QnZ Qaob QgG Qrw QdT.
Lemma YiPd {F}(start s t:state 64 F)lower v:
mapped start ->reached QG.entry_call start YQg s ->
evaluate(YQg,s)=(Some(panSem.Return v),t) ->lower<=clock t ->exists en,reached YQg s sysbody en /\lower<=clock en.
Proof.
intros M At Run Cut;pose proof(path_mapped _ _ _ _ M At)as Ms.
change YQg with(DecCall(strlit "out")One(strlit "process_unchecked_system_transaction")[Var Local(strlit "target");Var Local(strlit "empty");panLang.Const(n2w 0)]Yce7:prog 64)in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate Run].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:Look;[|discriminate Run].
assert(Fn:FLOOKUP Yi(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
destruct(clock s=?0)eqn:NZ;[discriminate Run|];rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in *.
destruct(evaluate(sysbody,en))as[[r|]z]eqn:Body;[destruct r|];try discriminate Run.
destruct(_ && _)%bool eqn:Shapes;[|discriminate Run].
lazymatch type of Run with context[evaluate(Yce7,?st)]=>set(cont:=st)in * end.
destruct(evaluate(Yce7,cont))as[o last]eqn:Post;injection Run as -> <-.
assert(Active:reached QG.entry_call start sysbody en)by(eapply reached_child;[exact At|apply bound_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|apply N.eqb_neq,NZ]]]).
destruct(YdS5 _ _ _(panLang.Return(Var Local(strlit "out")))cont last v Post)as(_ & Ret).
rewrite evaluate_eqn in Ret;cbn[evaluate_body]in Ret;destruct(eval _ _)in Ret;[|discriminate Ret];destruct(_<=?_)in Ret;[injection Ret as _ <-|discriminate Ret].
change(lower<=clock z)in Cut.
exists en;split;[eapply reached_child;[apply reached_root|apply bound_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|apply N.eqb_neq,NZ]]]|pose proof(evaluate_clock _ _ _ _ Body);lia].
Qed.
Lemma YbVT input ctxt s0 k entry w z v bo arr idx lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start checked_body entry ->follows_route YbeW checked_body entry YQg w ->
evaluate(YQg,w)=(Some(panSem.Return v),z) ->lower<=clock z ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
YHV entry bo arr idx ->YdI3 entry bo arr idx.
Proof.
intros D start Site Way Run Cut U P State;split;[exact State|intros buf bs Key Bs].
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yd3 _ _ _ _ _ Way)as W.
destruct(YiPd start w z lower v M(Yn _ _ _ _ _ _ Site W)Run Cut)as(en & At & Time).
pose proof(Yn _ _ _ _ _ _ W At)as Path.
destruct(YeAL input ctxt s0 k en lower D(Yn _ _ _ _ _ _ Site Path)Time U P)as(key & b & blk & Sk & Bg & Order & Bl & Low).
destruct State as(hp & k0 & bs0 & tab & H & K0 & L & Gap & Fields & Rows).
pose proof(YN _ _(proj1 M)_ _ Site)as C.
rewrite(proj2(Yam _ _(proj1 output_tail_keeps_record)_ _ _ _ C(eq_refl:keeps_key(strlit "bo")YbLq checked_body=true)Path)),(proj1 Fields)in Bg;injection Bg as <-.
destruct initialized_tail_checked as(_ & _ & _ & _ & _ & Keys & _).
rewrite(proj2(Yam _ _ Keys _ _ _ _ C(eq_refl:keeps_key sk_key Ydm checked_body=true)Path)),Key in Sk;injection Sk as <-.
rewrite(proj2(Yam _ _(proj1 Qrw.block_pointer_after_init)_ _ _ _ C(eq_refl:keeps_key(strlit "bs")Ydm checked_body=true)Path)),Bs in Bl;injection Bl as <-;auto.
Qed.
End QaKJ.

Module Qa8D.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qan Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB Qey QfP QaZ Q6N.
Import Qdm Qb2 Qag Qcv Qci.
Import Qej Qdh Qac.

Import QasI QaN.
Local Abbreviation YiO:=(Yh guestFn_process_general_purpose_requests).
Local Abbreviation checked_body:=(Yh guestFn_process_checked_system_transaction).
Definition YkJm(p:prog 64):=match p with
|DecCall _ _ f _ _=>bool_decide(f=strlit "process_unchecked_system_transaction")|_=>false end.
Definition YgTf:=List.hd panLang.Skip(YeS YkJm checked_body).








Lemma Yb8X {F}(u sys:state 64 F):
code u=Yi ->reached YgTf u sysbody sys ->Yl sys=Yl u.
Proof.
intros Cu Path.
assert(Fn:FLOOKUP Yi(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
set(tail:=match YgTf with DecCall _ _ _ _ q=>q|_=>Skip end).
change(reached(DecCall(strlit "out")One(strlit "process_unchecked_system_transaction")
[Var Local(strlit "target");Var Local(strlit "empty");panLang.Const(n2w 0)]tail)u sysbody sys)in Path.
destruct(Ya5 _ _ _ _ Path)as[(Bad & _)|(q & t & Edge & Rest)];[discriminate Bad|];inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & Args & Look & Clock)end.
pose proof(Yai _ _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst q.
pose proof(YaED(set_locals ls(dec_clock u))sys Cu Rest)as <-;reflexivity.
- exfalso;pose proof(YaT _ _(proj1 header_excludes_system)_ _ _ _(Ye5 _ _ _ _ Cu Edge) (eq_refl:excludes_site YHq YUQ tail=true)Rest)as Bad;discriminate Bad.
Qed.
End Qa8D.

Module QaGy.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qan Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB QfP QaZ Q6N.
Import Qf5 Qb2 Qey.
Import Qdm Qej Qac.
Import Qdh QaaL QPr Qc1 QaN Qai QaW.
Import QLh QaXJ QaCd QasI QYX Qp5 Q4H QbR3 QjW Q0c.
Import QaFz Qb7 Qc4 Qck Qa8D QaG3.
Local Abbreviation catalog:=YbO.






Import Qn4 QaCd QaZ Qa8D QaG3.
Import extra.
Local Abbreviation checked:=(Yh guestFn_process_checked_system_transaction).
Local Abbreviation unchecked:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Definition YQf {F}(s e:state 64 F):=exists mid ls rt,
evaluate(Qc1.fresh_tx_call,s)=(None,mid) /\
QJ.entry_call mid(strlit "ext_code_of") [Var Local(strlit "target")]ext ls rt /\
e=set_locals ls(dec_clock mid).
End QaGy.

Module QajY.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QIJ Qa71 Qa6B Qae Qad QaC QaY.
Import QbbU QaGs QaB QZ Qp5 Q0c QLh QU.
Import Qam QaJ8 QaI QbbV QaXJ Qase QasI Qa5g QjW QYX QaaL QG QJ Qaf Qav Qc0 Qab QbaL.
Import Qfy QnZ QdT.
Import QKz.
Definition YvZ {F}(s:state 64 F)bo arr cap:=exists idx,w2n idx<=cap /\ YHV s bo arr idx.
Lemma YbZ5 {F}(s t:state 64 F)bo arr cap g args:
let call:=panLang.Call(Some(None,None))(strlit "requests_append")args in
mapped s ->cap<8 ->YvZ s bo arr cap ->evaluate(If g call Skip,s)=(None,t) ->
YvZ t bo arr(cap+1).
Proof.
intros call M Cap(idx & Bound & Rows)Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:Flag;[|rewrite evaluate_eqn in Run;injection Run as <-;exists idx;split;[lia|exact Rows]].
unfold call in Run;destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & Look & Body & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "requests_append")=Some([(strlit "type_byte",One);(strlit "data",One);(strlit "n",One)],(Yh guestFn_requests_append,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
pose proof(YaDE s en bo arr idx eq_refl eq_refl eq_refl eq_refl Rows)as Before.
pose proof(YkI2 en z bo arr idx rv M Before ltac:(lia)Body)as After.
exists(idx+n2w 1)%w;split;[|exact(YaDE z _ _ _ _ eq_refl eq_refl eq_refl eq_refl After)].
unfold word_add;rewrite w2n_n2w;change(w2n(n2w 1:word 64))with 1;rewrite N.mod_small;[lia|change(dimword 64)with 18446744073709551616;lia].
Qed.
End QajY.

Module Qapu.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qan Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB QfP QaZ Q6N.
Import Qf5 Qb2 Qey.
Import Qdm Qej Qac.
Import Qdh QaaL Qp5 QPr Qc1 QaN Qai QaW.
Import QaCd QasI QaFz QmI.
Local Abbreviation checked_body:=(Yh guestFn_process_checked_system_transaction).
Import QrZ Qaw.
Local Abbreviation YiO:=(Yh guestFn_process_general_purpose_requests).
Import QajY QKz.
Section CountedPath.
Context {F}(start:state 64 F)(lower:N)(bo arr:word 64).
Local Abbreviation root:=QG.entry_call.
Definition YfIc cap next p:=forall s t,reached root start p s ->evaluate(p,s)=(None,t) ->
lower<=clock t ->YvZ s bo arr cap ->YvZ t bo arr next.
Definition Yekg(post:state 64 F->Prop)cap p:=forall s sys,reached root start p s ->reached p s sysbody sys ->lower<=clock sys ->
YvZ s bo arr cap ->post sys.
Definition YfIb:=Yekg Yd1d.
Lemma counted_same(s t:state 64 F)cap:memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
YvZ s bo arr cap ->YvZ t bo arr cap.
Proof. intros W G D B(i & Small & Out);exists i;split;[exact Small|exact(YaDE s t _ _ _ W G D B Out)]. Qed.
Hypothesis M:mapped start.
Lemma Yib9(post:state 64 F->Prop)cap next p q:Seq p q<>sysbody ->excludes_site YHq YUQ p=true ->
YfIc cap next p ->Yekg post next q ->Yekg post cap(Seq p q).
Proof.
intros Diff No Write Tail s sys At R Cut T.
destruct(Yalp s sys p q Diff No(path_mapped _ _ _ _ M At)R)as(mid & Run & Sub & Next).
apply(Tail _ _(Yn _ _ _ _ _ _ At Next)Sub Cut).
apply(Write s mid);[eapply reached_child;[exact At|apply seq_left_run]|exact Run|pose proof(YaH _ _ _ _ Sub);lia|exact T].
Qed.






Lemma counted_seq cap next p q:Seq p q<>sysbody ->excludes_site YHq YUQ p=true ->
YfIc cap next p ->YfIb next q ->YfIb cap(Seq p q).
Proof. exact(Yib9 Yd1d cap next p q). Qed.






End CountedPath.
End Qapu.

Module QcJS.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import Qa71 Qa6B Qae Qad QaY.
Import QbbU QaGs Qp5 Q0c QU.
Import Qam QaJ8 QaI QbbV QaXJ Qase QasI Qa5g QjW QYX QaaL QG QJ Qaf Qav Qc0 Qab QbaL.
Import Qfy QnZ Qaat.
Import QaJa QZ QY QdT QLh.
Import Qasf QIJ QfZ Qbd QaC QaB Qdl Qik QnG Qbs.

Local Abbreviation var k:=(Var Local(strlit k):exp 64).
Definition YdxM:exp 64:=Op asm.Add[Panop Mul[var "dep_cap";Const(n2w 2)];Const(n2w 1024)].
Definition YiW5:prog 64:=Seq(copy_call(var "nd")(var "dep")(var "dep_n"))
(Seq(Assign Local(strlit "dep")(var "nd"))(Assign Local(strlit "dep_cap")YdxM)).
Definition Yeww:=DecCall(strlit "nd")One(strlit "alloc")[YdxM]YiW5.
Definition YenY {F}(root s:state 64 F)floor:=exists base used cap hp,
Ya s(strlit "dep")base /\Ya s(strlit "dep_n")used /\Ya s(strlit "dep_cap")cap /\
deposit_buffer_bounds floor base used cap hp /\YbdQ root s floor hp /\w2n(YaXj used)<=w2n cap.
Lemma YfUP {F}(s:state 64 F)cap:Ya s(strlit "dep_cap")cap ->
eval s YdxM=Some(ValWord(YbKz cap)).
Proof. intro C;unfold YdxM;cbn[eval extra.OPT_MMAP];unfold Ya in C;rewrite C;
change(Some(ValWord((cap*n2w 2)+(n2w 1024+n2w 0))%w)=Some(ValWord(YbKz cap)));rewrite(proj1 WORD_ADD_0);reflexivity. Qed.
Lemma Yea8 {F}(s t:state 64 F)key e v:
eval s e=Some v ->evaluate(Assign Local key e,s)=(None,t) ->t=set_var key v s.
Proof. intros V R;rewrite evaluate_eqn in R;cbn[evaluate_body]in R;rewrite V in R;destruct(is_valid_value _ _ _ _)in R;[injection R as <-;reflexivity|discriminate R]. Qed.
Theorem YiW6 {F}(root s t:state 64 F)floor:mapped s ->YaqQ root s floor ->
evaluate(Yeww,s)=(None,t) ->YenY root t floor.
Proof.
intros M(base & used & cap & hp & D & N & C & Bounds & Frame)Run.
pose proof Frame as(G & Words);assert(H:Yo s hp)by(unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity).
destruct(Yb4x s t _ _ _ _ hp M H(deposit_heap_bounded _ _ _ _ _ Bounds)(YfUP s cap C)Run)
as(b & fin & Mb & L & Mem & Ptr & Grow & Hi & Tail & _ & _ & Gb & ->).
set(size:=YbKz cap)in *;set(next:=Yaa hp size)in *.
destruct(YiqI _ _ _ _ _ next Bounds Grow Hi)as(Grown & Enough).
pose proof(YiqT root s b floor hp next Frame Gb Mem)as Fb.
destruct(Ya3 _ _ _ _ Tail)as(u & Copy & Rest);destruct(Ya3 _ _ _ _ Rest)as(v & SetDep & Install).
assert(Nd:Ya b(strlit "nd")hp)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Nb:Ya b(strlit "dep_n")used)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact N).
assert(Cb:Ya b(strlit "dep_cap")cap)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact C).
pose proof Bounds as[Flo Used Fits Upper];change(w2n hp<=2952790016)in Upper.
destruct(QfZ.copy_call_range b u(var "nd")(var "dep")(var "dep_n")hp(w2n used)(proj1 Mb)Nd ltac:(rewrite n2w_w2n;exact Nb)
ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)Copy)as(Lu & Range).
assert(Gu:globals u=globals b)by(exact(globals_check_sound _ YzT(copy_call(var "nd")(var "dep")(var "dep_n"))eq_refl b u _(proj1 Mb)Copy)).
pose proof(YfOd root b u floor next(w2n hp)(w2n used)Fb Gu ltac:(lia)Range)as Fu.
assert(Ud:Ya u(strlit "nd")hp)by(unfold Ya;rewrite Lu;exact Nd).
assert(Un:Ya u(strlit "dep_n")used)by(unfold Ya;rewrite Lu;exact Nb).
assert(Uc:Ya u(strlit "dep_cap")cap)by(unfold Ya;rewrite Lu;exact Cb).
pose proof(Yea8 u v _(var "nd")_ Ud SetDep)as ->.
pose proof(Yea8 _ fin _ _ _(YfUP _ cap(Yav u(strlit "dep")(ValWord hp)(strlit "dep_cap")cap ltac:(discriminate)Uc))Install)as ->.
exists hp,used,size,next;split;[apply YcI;[discriminate|apply Yav;[discriminate|apply YaS]]|split;[apply YcI;[discriminate|apply Yav;[discriminate|apply Yav;[discriminate|exact Un]]]|split;[apply YcI;[discriminate|apply YaS]|exact(conj Grown(conj Fu Enough))]]].
Qed.
End QcJS.

Module QdAL.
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
Import QT QU QaJ QaX QN QbN Qbc Qr7 QpN Qdz QaY QZ Qav.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbc Qay QaH QxH Qdx QA7 QmG Qgn Qd0 QY.
Import Qdl Qbe Qag QaP Qak QKy QJ Qaf Qat Qbd Qae Qac.
Import Qad Qavp QbL QcI Qbs QaB Qgh Qb2A QcEF QnG Qik.
Lemma YkFV {F}(s t:state 64 F)hp:
code s=Yi ->Yo s hp ->Ya s(strlit "mark")hp ->
evaluate(Y8P,s)=(None,t) ->Yx t=Yx s /\locals t=locals s.
Proof.
intros C Hp Mark Run.
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & rv & z & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "mark")]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "mark"))=Some(ValWord hp))in Mark;rewrite Mark in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "heap_release")=Some([(strlit "m",One)],(Yh guestFn_heap_release,One)))by(vm_compute;reflexivity).
rewrite C in Look;destruct(YdY _ _ _ _ _ _ _ _ Fn Look)as(m & E & Arg & ->);injection E as <-.
destruct(YaB(Assign Global(strlit "heap_ptr")(Var Local(strlit "m")))_ _ _ _ eq_refl Body)as(u & Store & Ret).
rewrite(YoG _ _ _ Ret);rewrite evaluate_eqn in Store;cbn[evaluate_body eval lookup_kvar set_locals locals]in Store;rewrite Arg in Store.
destruct(is_valid_value _ _ _ _)in Store;[injection Store as <-|discriminate Store].
assert(G:globals s |+(strlit "heap_ptr",ValWord hp)=globals s).
{ apply fmap_ext;intro x;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|Ne];[subst x;symmetry;exact Hp|reflexivity]. }
split;[unfold Yx;cbn[set_locals set_global empty_locals set_globals globals memory dec_clock set_clock];rewrite G;reflexivity|reflexivity].
Qed.
Lemma Yiq9 q:YbdR q ->YbdR(Seq Y8P q).
Proof.
intros Next F s t hp out rv C H K O Room Run.
destruct(YaB Y8P q s t rv eq_refl Run)as(u & Release & Tail).
destruct(YkFV s u hp C H K Release)as(Data & L).
apply(YcN2 s t u t out Data eq_refl);apply(Next F u t hp out rv(eq_trans(evaluate_code_invariant _ _ _ _ Release)C)).
- unfold Yo;rewrite(f_equal snd Data:globals u=globals s);exact H.
- unfold Ya;rewrite L;exact K.
- unfold Ya;rewrite L;exact O.
- exact Room.
- exact Tail.
Qed.
End QdAL.

Module QcJT.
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
Import QT QU QaJ QaX QN QbN Qbc Qr7 QpN Qdz QaY QZ Qav.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbc Qay QaH QxH Qdx QA7 QmG Qgn Qd0 QY.
Import Qdl Qbe Qag QaP Qak QKy QJ Qaf Qae Qac.
Import Qad Qavp QbL QcI Qbs QaB Qb2A QcEF QnG Qik.
Import QdAL QaH4 Qat Qgh Qbd.
Definition YenN:=match Yh guestFn_extract_deposit_data with
|Seq _(DecCall _ _ _ _ q)=>q|_=>Skip end.
Lemma YiqO:YbdR(Ydrt YenO).
Proof.
intros F s t hp out rv C Hp K O Room Run;split.
- exact(globals_check_sound _ YzT(Ydrt YenO)eq_refl s t _ C Run).
- apply(YiqN YenO s t out rv);try assumption;repeat constructor;cbn;lia.
Qed.
Lemma YiqG:YbdR YenN.
Proof.
unfold YenN;cbn[Yh guestFn_extract_deposit_data body].
repeat first[exact YiqO |apply Yiq9 |apply Yira;[vm_compute;reflexivity|reflexivity|reflexivity|] |
apply Yiq8;[discriminate|discriminate|] |apply Yiq7;[discriminate|discriminate|vm_compute;reflexivity|]].
Qed.
Theorem YiIa {F}(s t:state 64 F)hp out rv:
code s=Yi ->Yo s hp ->Ya s(strlit "out")out ->w2n out+192<=dimword 64 ->
evaluate(Yh guestFn_extract_deposit_data,s)=(Some(panSem.Return rv),t) ->deposit_effect s t out.
Proof.
intros C H O Room Run.
change(Yh guestFn_extract_deposit_data)with(Seq(If(Cmp NotEqual(Var Local(strlit "n"))(Const(n2w 576)))(Raise(strlit "BlockErr")(Const(n2w 60)))Skip)
(DecCall(strlit "mark")One(strlit "heap_mark")[]YenN))in Run.
destruct(YdS5 _ _ _ _ _ _ _ Run)as(_ & Tail).
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(vs & pc & ls & sh & v & z & last & Args & Look & Call & Body & ->).
change(Some[]=Some vs)in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "heap_mark")=Some([],(Yh guestFn_heap_mark,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
rewrite evaluate_eqn in Call;cbn[evaluate_body eval lookup_kvar set_locals globals dec_clock set_clock]in Call;unfold Yo in H;rewrite H in Call.
destruct(_<=?_)in Call;[injection Call as <- <-|discriminate Call].
lazymatch type of Body with evaluate(_,?en)=_=>apply(YcN2 s _ en last out eq_refl eq_refl);
apply(YiqG F en last hp out rv C H);[apply YaS| |exact Room|exact Body]end.
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact O.
Qed.
End QcJT.

Module QaMn.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import Qa71 Qa6B Qae Qad QaY.
Import QbbU QaGs Qp5 Q0c QU.
Import Qam QaJ8 QaI QbbV QaXJ Qase QasI Qa5g QjW QYX QaaL QG QJ Qaf Qav Qc0 Qab QbaL.
Import Qfy QnZ Qaat.
Import QaJa QZ QY QdT QLh.
Import Qasf QIJ QfZ Qbd QaC QaB Qik QnG Qbs.

Import Qb2A.
Import Qvy Qdf Qbv Qag Qbe QaP Qgh QIJ QaC Qasf Qbd Qaf Qaa.
Definition Ydrv:=map strlit["dep";"dep_n";"dep_cap"].
Definition YaAL(p:prog 64):=forall F(root s t:state 64 F)floor,mapped s ->YaqQ root s floor ->evaluate(p,s)=(None,t) ->YaqQ root t floor.
Lemma YcrZ {F}(root s t:state 64 F)floor:
Yx t=Yx s ->
(forall k,List.In k Ydrv ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) ->
YaqQ root s floor ->YaqQ root t floor.
Proof.
intros Eq Loc(base & used & cap & hp & D & N & C & Bounds & G & W);injection Eq as Mt Gt.
exists base,used,cap,hp;split;[unfold Ya;rewrite Loc by(cbv;auto);exact D|split;[unfold Ya;rewrite Loc by(cbv;auto);exact N|split;[unfold Ya;rewrite Loc by(cbv;auto);exact C|split;[exact Bounds|split;[congruence|intros a A;rewrite Mt;exact(W a A)]]]]].
Qed.
Lemma Yirl p:arithmetic_read_only(arithmetic_reader 8)p=true ->
forallb(fun k=>framed k p)Ydrv=true ->YaAL p.
Proof.
intros Check Names F root s t floor M Inv Run;apply(YcrZ root s t floor(Ydf _(YbP 8)p Check s t _(proj1 M)Run));[|exact Inv].
intros k In;pose proof(proj1(forallb_forall _ _)Names k In)as Frame;exact(Ybl _ _ Frame s t _ Run Logic.I).
Qed.
Lemma Yirm p q:YaAL p ->YaAL q ->YaAL(Seq p q).
Proof. intros P Q F root s t floor M I Run;destruct(Ya3 _ _ _ _ Run)as(u & A & B);exact(Q F root u t floor(YP _ _ _ _ A M)(P F root s u floor M I A)B). Qed.
Lemma Yirk g p q:YaAL p ->YaAL q ->YaAL(If g p q).
Proof. intros P Q F root s t floor M I Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s g)as[[[w]| |]|];try discriminate Run;destruct(negb _);[exact(P F root s t floor M I Run)|exact(Q F root s t floor M I Run)]. Qed.
Lemma Yirn g p:ordinary_with_bytes p=true ->YaAL p ->YaAL(While g p).
Proof.
intros Safe Body F root s t floor M I Run.
apply(proj2(YaCD(fun st=>mapped st /\YaqQ root st floor)g p Safe
(fun st X=>conj(proj1 X)(YcrZ root st(dec_clock st)floor eq_refl(fun _ _=>eq_refl)(proj2 X))) (fun a b X Ev=>conj(YP _ _ _ _ Ev(proj1 X))(Body F root a b floor(proj1 X)(proj2 X)Ev))s t(conj M I)Run)).
Qed.
Lemma Yirj key sh e p:~List.In key Ydrv ->YaAL p ->YaAL(Dec key sh e p).
Proof.
intros Fresh P F root s t floor M I Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s e)as[v|];[|discriminate Run];destruct(bool_decide _)eqn:Sh;[|discriminate Run].
destruct(evaluate(p,_))as[r u]eqn:Body;injection Run as -> <-.
assert(Pre:YaqQ root(set_var key v s)floor).
{ apply(YcrZ root s(set_var key v s)floor eq_refl);[|exact I];intros k K;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
apply(YcrZ root u(YcP s u key)floor eq_refl);[|exact(P F root(set_var key v s)u floor M Pre Body)].
intros k K;unfold YcP;cbn[set_locals locals];unfold res_var;destruct(FLOOKUP(locals s)key);rewrite FLOOKUP_UPDATE || rewrite DOMSUB_FLOOKUP_THM;destruct(decide _);congruence.
Qed.
End QaMn.

Module QdAM.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import Qa71 Qa6B Qae Qad QaY.
Import QbbU QaGs Qp5 Q0c QU.
Import Qam QaJ8 QaI QbbV QaXJ Qase QasI Qa5g QjW QYX QaaL QG QJ Qaf Qav Qc0 Qab QbaL.
Import Qfy QnZ Qaat.
Import QaJa QZ QY QdT QLh.
Import Qasf QIJ QfZ Qbd QaC QaB Qik QnG Qbs.

Import QcJS QcJT Qb2A.
Import Qvy Qag Qbe QaP Qgh QIJ QaC Qasf Qbd Qaf Qaa.
Import QaMn Qdf.
Lemma Yiri key sh f args p:~List.In key Ydrv ->arithmetic_reader 8 f=true ->
YaAL p ->YaAL(DecCall key sh f args p).
Proof.
intros Fresh Check P F root s t floor M I Run;destruct(Yhj _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & v & z & last & Args & Look & Call & Tail & ->).
rewrite(proj1 M)in Look.
pose proof(YbP 8 f Check vs pc ls rt Look(set_locals ls(dec_clock s))z _(proj1 M)Call)as Eq.
set(mid:=set_var key v(set_locals(locals s)z))in *.
assert(Pre:YaqQ root mid floor).
{ apply(YcrZ root s mid floor Eq);[|exact I];intros k K;unfold mid,set_var;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Mm:mapped mid)by(exact(YP _ _ _ _ Call M)).
pose proof(P F root mid last floor Mm Pre Tail)as Res.
apply(YcrZ root last(YcP s last key)floor eq_refl);[|exact Res];intros k K;unfold YcP;cbn[set_locals locals];unfold res_var;destruct(FLOOKUP(locals s)key);rewrite FLOOKUP_UPDATE || rewrite DOMSUB_FLOOKUP_THM;destruct(decide _);congruence.
Qed.
End QdAM.

Module QdAN.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import Qa71 Qa6B Qae Qad QaY.
Import QbbU QaGs Qp5 Q0c QU.
Import Qam QaJ8 QaI QbbV QaXJ Qase QasI Qa5g QjW QYX QaaL QG QJ Qaf Qav Qc0 Qab QbaL.
Import Qfy QnZ Qaat.
Import QaJa QZ QY QdT QLh.
Import Qasf QIJ QfZ Qbd QaC QaB Qik QnG Qbs.

Import lemmas.
Import QcJS QcJT Qb2A.
Local Abbreviation var k:=(Var Local(strlit k):exp 64).
Definition Ydrw:exp 64:=Op asm.Add[var "dep_n";Const(n2w 192)].
Definition YenS:exp 64:=Cmp asm.Lower(var "dep_cap")Ydrw.
Definition YeqW:=If YenS Yeww Skip.
Definition YiH9 data n:prog 64:=panLang.Call(Some(None,None))(strlit "extract_deposit_data")
[data;n;Op asm.Add[var "dep";var "dep_n"]].
Definition Yfnu data n:=Seq(YiH9 data n)(Assign Local(strlit "dep_n")Ydrw).
Lemma YfUO {F}(s:state 64 F)used:Ya s(strlit "dep_n")used ->eval s Ydrw=Some(ValWord(YaXj used)).
Proof. intro H;unfold Ydrw;cbn[eval extra.OPT_MMAP];unfold Ya in H;rewrite H;change(Some(ValWord(used+(n2w 192+n2w 0))%w)=Some(ValWord(YaXj used)));rewrite(proj1 WORD_ADD_0);reflexivity. Qed.
Lemma YiBJ {F}(root s t:state 64 F)floor:mapped s ->YaqQ root s floor ->
evaluate(YeqW,s)=(None,t) ->YenY root t floor.
Proof.
intros M Inv Run;pose proof Inv as(base & used & cap & hp & D & N & Cap & B & Fr).
unfold YeqW in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
assert(Eval:eval s YenS=Some(ValWord(if w2n cap<?w2n(YaXj used)then n2w 1 else n2w 0))).
{ unfold YenS;cbn[eval];rewrite(YfUO s used N);change(FLOOKUP(locals s)(strlit "dep_cap")=Some(ValWord cap))in Cap;rewrite Cap.
cbn[ValWord asm.word_cmp];rewrite word_lo_w2n;destruct(w2n cap<?w2n(YaXj used));reflexivity. }
rewrite Eval in Run;destruct(w2n cap<?w2n(YaXj used))eqn:Less.
- change(evaluate(Yeww,s)=(None,t))in Run;exact(YiW6 root s t floor M Inv Run).
- change(evaluate(Skip,s)=(None,t))in Run;rewrite evaluate_eqn in Run;injection Run as <-;apply N.ltb_ge in Less;exists base,used,cap,hp;auto 7.
Qed.
Theorem Yhxc {F}(root s t:state 64 F)floor data n:
mapped s ->YenY root s floor ->evaluate(Yfnu data n,s)=(None,t) ->YaqQ root t floor.
Proof.
intros M(base & used & cap & hp & D & N & Cap & Bounds & Fr & Enough)Run;destruct(Ya3 _ _ _ _ Run)as(u & Extract & AssignN).
pose proof(YiqH _ _ _ _ _ Bounds Enough)as(Addr & Flo & Fits & Inc).
assert(Dst:eval s(Op asm.Add[var "dep";var "dep_n"])=Some(ValWord(base+used)%w)).
{ cbn[eval extra.OPT_MMAP];unfold Ya in D,N;rewrite D,N;change(Some(ValWord(base+(used+n2w 0))%w)=Some(ValWord(base+used)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(YbI _ _ _ _ _ Extract Logic.I)as(vs & pc & ls & sh & rv & z & Args & Look & Body & _ & ->).
change(extra.OPT_MMAP(eval s)[data;n;Op asm.Add[var "dep";var "dep_n"]]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite Dst in Args;destruct(eval s data), (eval s n)in Args;try discriminate Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "extract_deposit_data")=Some([(strlit "data",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_extract_deposit_data,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Eout:Ya entry(strlit "out")(base+used)%w)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(H:Yo entry hp)by(change(Yo s hp);unfold Yo;rewrite(proj1 Fr),FLOOKUP_UPDATE;reflexivity).
destruct(YiIa entry z hp(base+used)%w rv(proj1 M)H Eout ltac:(pose proof(w2n_lt hp);lia)Body)as(G & W).
pose proof(YfOd root s z floor hp _ 192 Fr G Flo W)as Fz.
lazymatch type of AssignN with evaluate(_,?u)=_=>pose proof(Yea8 u t _ _ _(YfUO u used N)AssignN)as -> end.
exists base,(YaXj used),cap,hp;split;[apply Yav;[discriminate|exact D]|split;[apply YaS|split;[apply Yav;[discriminate|exact Cap]|exact(conj Inc Fz)]]].
Qed.
End QdAN.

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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import Qa71 Qa6B Qae Qad QaY.
Import QbbU QaGs Qp5 Q0c QU.
Import Qam QaJ8 QaI QbbV QaXJ Qase QasI Qa5g QjW QYX QaaL QG QJ Qaf Qav Qc0 Qab QbaL.
Import Qfy QnZ Qaat.
Import QaJa QZ QY QdT QLh.
Import Qasf QIJ QfZ Qbd QaC QaB Qik QnG Qbs.

Import QcJS QcJT Qb2A.
Import Qvy Qag Qbe QaP Qgh QIJ QaC Qasf Qbd Qaf Qaa.
Import QaMn Qdf.
Import QdAM QdAN Qase.
Lemma YjQV data n:YaAL(Seq YeqW(Yfnu data n)).
Proof.
intros F root s t floor M Inv Run;destruct(Ya3 _ _ _ _ Run)as(u & Check & Add).
exact(Yhxc root u t floor data n(YP _ _ _ _ Check M)(YiBJ root s u floor M Inv Check)Add).
Qed.
Theorem YbXG:YaAL Qase.request_loop.
Proof.
unfold Qase.request_loop;cbn[Qc2.declaration_named Yh guestFn_process_general_purpose_requests body].
repeat first[apply YjQV | apply Yirl;[vm_compute;reflexivity|reflexivity] |
apply Yirn;[reflexivity|] | apply Yirm | apply Yirk | apply Yirj;[cbv;intuition discriminate|] |
apply Yiri;[cbv;intuition discriminate|vm_compute;reflexivity|]].
Qed.
End QaNv.

Module QaIT.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qan Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB QfP QaZ Q6N.
Import Qf5 Qb2 Qey.
Import Qdm Qej Qac.
Import Qdh QaaL Qp5 QPr Qc1 QaN Qai QaW.
Import QaCd QasI QaFz QmI.
Local Abbreviation checked_body:=(Yh guestFn_process_checked_system_transaction).
Import QrZ Qaw.
Local Abbreviation YiO:=(Yh guestFn_process_general_purpose_requests).
Import Qase QaH4 QaG3 QrZ Qaw.
Import Qapu QajY QaLW QKz QnZ.
Import Qc2.
Definition YBx:=match declaration_named(strlit "i")YiO with Some(Dec _ _ _(Seq _ q))=>q|_=>Skip end.
End QaIT.

Module QaNw.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qan Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB QfP QaZ Q6N.
Import Qf5 Qb2 Qey.
Import Qdm Qej Qac.
Import Qdh QaaL Qp5 QPr Qc1 QaN Qai QaW.
Import QaCd QasI QaFz QmI.
Local Abbreviation checked_body:=(Yh guestFn_process_checked_system_transaction).
Import QrZ Qaw.
Local Abbreviation YiO:=(Yh guestFn_process_general_purpose_requests).
Import Qase QaH4 QaG3 QrZ Qaw.
Import Qapu QajY QaLW QKz QnZ.
Import QaIT QaMn Qasf QaJa QgY QagF Qad Qbd QdT.
Definition Yiq1:=Seq Qase.request_loop YBx.
Definition YfOg:prog 64:=Dec(strlit "dep_n")One(Const(n2w 0))(Dec(strlit "dep_cap")One(Const(n2w 0))(Dec(strlit "i")One(Const(n2w 0))Yiq1)).
Lemma YfkT {F}key q(s sys:state 64 F):
reached(Dec key One(Const(n2w 0))q)s sysbody sys ->
let t:=set_var key(ValWord(n2w 0))s in reached(Dec key One(Const(n2w 0))q)s q t /\reached q t sysbody sys.
Proof.
intros R t;destruct(Ya5 _ _ _ _ R)as[(Bad & _)|(p & u & E & Next)];[discriminate Bad|];inversion E;subst.
repeat match goal with H:eval _ _=Some ?v |- _=>progress cbn[eval]in H;injection H as <- end.
split;[eapply reached_child;[apply reached_root|exact E]|exact Next].
Qed.
End QaNw.

Module QaN3.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qan Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB QfP QaZ Q6N.
Import Qf5 Qb2 Qey.
Import Qdm Qej Qac.
Import Qdh QaaL Qp5 QPr Qc1 QaN Qai QaW.
Import QaCd QasI QaFz QmI.
Local Abbreviation checked_body:=(Yh guestFn_process_checked_system_transaction).
Import QrZ Qaw.
Local Abbreviation YiO:=(Yh guestFn_process_general_purpose_requests).
Import QajY QKz.
Section Invariant.
Context {F}(start:state 64 F)(lower:N)(I:state 64 F->N->Prop).
Local Abbreviation root:=QG.entry_call.
Hypothesis stable:forall(s t:state 64 F)cap,memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->I s cap ->I t cap.
Definition YgcP cap next p:=forall s t,reached root start p s ->evaluate(p,s)=(None,t) ->
lower<=clock t ->I s cap ->I t next.
Definition Ybtd(post:state 64 F->Prop)cap p:=forall s sys,reached root start p s ->reached p s sysbody sys ->lower<=clock sys ->
I s cap ->post sys.
Hypothesis M:mapped start.
Lemma Yjiy(post:state 64 F->Prop)cap next p q:Seq p q<>sysbody ->excludes_site YHq YUQ p=true ->
YgcP cap next p ->Ybtd post next q ->Ybtd post cap(Seq p q).
Proof.
intros Diff No Write Tail s sys At R Cut T.
destruct(Yalp s sys p q Diff No(path_mapped _ _ _ _ M At)R)as(mid & Run & Sub & Next).
apply(Tail _ _(Yn _ _ _ _ _ _ At Next)Sub Cut).
apply(Write s mid);[eapply reached_child;[exact At|apply seq_left_run]|exact Run|pose proof(YaH _ _ _ _ Sub);lia|exact T].
Qed.


Lemma Yjiw(post:state 64 F->Prop)cap k sh f args q ps body rt:
FLOOKUP Yi f=Some(ps,(body,rt)) ->
Ybtd post cap body ->
(forall s ls outsh t rv,let en:=set_locals ls(dec_clock s)in reached root start(DecCall k sh f args q)s ->QJ.entry_call s f args body ls outsh ->reached root start body en ->
evaluate(body,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->I en cap ->I t cap) ->
Ybtd post cap q ->Ybtd post cap(DecCall k sh f args q).
Proof.
intros Fn Within Returned Tail s sys At R Cut T;destruct(Ya5 _ _ _ _ R)as[(Bad & _)|(p & u & Edge & Next)];[discriminate Bad|].
inversion Edge;subst;match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof H as Ent;destruct H as(vs & Args & Look & NZ);
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1(path_mapped _ _ _ _ M At))Fn Look)as Eq;subst end.
- lazymatch type of Next with reached _ ?st _ _=>apply(Within st sys(reached_child _ _ _ _ _ _ At Edge)Next Cut);exact(stable s st cap eq_refl eq_refl eq_refl eq_refl T)end.
- lazymatch goal with Run:evaluate(body,?en)=(Some(panSem.Return ?rv),?t),N:reached _ ?st _ _ |- _=>
assert(Visit:reached root start body en)by(eapply reached_child;[exact At|eapply bound_run;exact Ent]);
pose proof(YaH _ _ _ _ Next)as Bound;change(clock sys<=clock t)in Bound;
pose proof(Returned s _ _ t rv At Ent Visit Run ltac:(lia) (stable s en cap eq_refl eq_refl eq_refl eq_refl T))as Out;
apply(Tail _ sys(reached_child _ _ _ _ _ _ At Edge)Next Cut);
exact(stable t st cap eq_refl eq_refl eq_refl eq_refl Out)end.
Qed.
Lemma Yjix(post:state 64 F->Prop)cap p:excludes_site YHq YUQ p=true ->Ybtd post cap p.
Proof. intros No s sys At R;pose proof(YaT _ _(proj1 header_excludes_system)p s _ _(proj1(path_mapped _ _ _ _ M At))No R)as Bad;discriminate Bad. Qed.
End Invariant.
End QaN3.

Module Qap3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qc4 QbM QiI QdJ QdU QlC Qrg QhW Qck QM2 QGl Qmb QJ Qad QZ Qau QaN Qai Qac Qd4 QaJ Qan QQ QG QN QT Qaf Qab QcL Qae Qaw Qdc Qah Qby QdT QaS Qp5 QjW QLh.
Open Scope N_scope.

Import Qaq Qak QY Qb7 QM4 QQr.

Theorem YkIn {F}(s t:state 64 F)bo arr pl rows n bs cell rv:
mapped s ->w2n pl+64<=w2n bo ->
(forall idx,YEB s bo arr idx ->w2n idx<8) ->
YbO s bo arr pl rows n bs cell ->
evaluate(Yh guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->
YbO t bo arr pl rows n bs cell.
Proof.
intros M PlBefore Bound(Payload & (idx & Journal) & Index &
hp & directory & parts & records & zones & keybuf & floor &
Dir & Views & Address & Floor & Buf & KeyEnd & Block & Cell & Buffer & KeyReg)Run.
pose proof(proj1 Dir)as H;pose proof(Bound idx Journal)as Ix.
pose proof(YanA _ _ _ _ Journal)as Output.
pose proof Journal as(h & key & log & bs0 & tab & Old & Sk & J & Capacity & Low & Before & End & Gap & Out & Read).
unfold Yo in Old;rewrite H in Old;injection Old as <-.
destruct Out as(Bo & Width & (q & Q & Fit & Hi) & Fields);rewrite H in Q;injection Q as <-.
destruct(YbOe s t hp bo arr idx rv M H Output Ix Run)as(top & Gl & Grow & Count & Frame).
pose proof(Ya8k s t hp bo arr idx rv M H Output Ix Run)as Keep.
destruct(YkIo s t bs pl rows n bo arr idx rv M(proj1 Payload)Journal Ix Index Run)as(NewIndex & Transport).
assert(Top:Yo t top)by(unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
split.
- destruct Payload as(Bs & PlLow & PlEnd & RLo & REnd & Rows & N).
assert(PlWords:forall a,YA pl 64 a ->memory t a=memory s a)
by(apply(Keep pl 64 ltac:(lia));unfold YS;left;lia).
split;[now rewrite Gl,FLOOKUP_UPDATE|split;[exact PlLow|split;[exact PlEnd|split;[exact RLo|split;[exact REnd|]]]]].
split;unfold Yj in *;rewrite PlWords;try assumption;
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split;[exists(idx+n2w 1)%w;exact(Yjla s t bo arr idx rv M Journal Ix Run)|split;[exact NewIndex|]].
exists top,directory,parts,records,zones,keybuf,floor;split.
+ refine(YoN s t hp top directory parts parts records zones Dir M D B Top ltac:(lia) (or_introl eq_refl)_ _).
* now rewrite Gl,FLOOKUP_UPDATE.
* intros base len Piece.
destruct(YmL s hp directory parts records zones Dir base len Piece)as(_ & _ & Last).
pose proof(Yun s hp directory parts records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir)))))Address base len Piece)as Begin.
apply(Keep base len Last);unfold YS;right;lia.
+ split;[exact(Transport hp top parts records zones H Top Views)|].
split;[exact Address|split;[lia|split;[now rewrite Gl,FLOOKUP_UPDATE|auto]]].
Qed.

Import QajY QnZ Qbs Qam Qav QKz Qapu Qaf Qaa Qac.
Lemma YbEF {F}(s:state 64 F)bo arr cap idx:
YvZ s bo arr cap ->YEB s bo arr idx ->w2n idx<=cap.
Proof.
intros(q & Bound & hp & key & bs & tab & H & Sk & Low & Gap & Out & Read)J.
destruct(YanA _ _ _ _ J)as(h & k & b & t & H' & Sk' & Low' & Gap' & Out' & Read').
destruct Out as(_ & _ & _ & Fields);destruct Out' as(_ & _ & _ & Fields').
destruct(Fields 64 q(or_intror(or_introl eq_refl)))as(_ & _ & Val).
destruct(Fields' 64 idx(or_intror(or_introl eq_refl)))as(_ & _ & Val').
rewrite Val in Val';injection Val' as <-;exact Bound.
Qed.
End Qap3.

Module QaN4.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qan Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB QfP QaZ Q6N.
Import Qf5 Qb2 Qey.
Import Qdm Qej Qac.
Import Qdh QaaL Qp5 QPr Qc1 QaN Qai QaW.
Import QaCd QasI QaFz QmI.
Local Abbreviation checked_body:=(Yh guestFn_process_checked_system_transaction).
Import QrZ Qaw.
Local Abbreviation YiO:=(Yh guestFn_process_general_purpose_requests).
Import Qase QaH4 QaG3 QrZ Qaw.
Import QaLW QKz QnZ.
Import QaIT QaMn QaJa QgY QagF Qad Qbd QdT.
Import QaNw QaNv.
Import Qb7.
Import QajY Qapu Qasf.
Local Definition YgGf {F}(s t:state 64 F)bo arr:=
forall cap,YvZ s bo arr cap ->YvZ t bo arr cap.




 
Local Lemma through_request_decl {F}(start:state 64 F)k sh expr q bo arr pl rows n bs cell:
mapped start ->
(forall s sys,reached QG.entry_call start q s ->reached q s sysbody sys ->
YbO s bo arr pl rows n bs cell ->
exists t,reached q s YBx t /\reached YBx t sysbody sys /\
YbO t bo arr pl rows n bs cell /\ YgGf s t bo arr) ->
forall s sys,reached QG.entry_call start(Dec k sh expr q)s ->
reached(Dec k sh expr q)s sysbody sys ->YbO s bo arr pl rows n bs cell ->
exists t,reached(Dec k sh expr q)s YBx t /\reached YBx t sysbody sys /\
YbO t bo arr pl rows n bs cell /\ YgGf s t bo arr.
Proof.
intros M Tail s sys At R Cat.
destruct(Ya5 _ _ _ _ R)as[(Bad & _)|(part & u & Edge & Next)];[discriminate Bad|].
inversion Edge;subst.
destruct(Tail _ _(reached_child _ _ _ _ _ _ At Edge)Next
(YyQ s(set_var k val s)bo arr pl rows n bs cell(path_mapped _ _ _ _ M At)eq_refl Cat))
as(t & To & Rest & Ct & Keep).
exists t;split;[|split;[exact Rest|split;[exact Ct|]]].
2: { intros cap C;apply Keep;exact(counted_same bo arr s(set_var k val s)cap eq_refl eq_refl eq_refl eq_refl C). }
eapply Yn;[eapply reached_child;[apply reached_root|exact Edge]|exact To].
Qed.
End QaN4.

Module QaN5.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qan Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB QfP QaZ Q6N.
Import Qf5 Qb2 Qey.
Import Qdm Qej Qac.
Import Qdh QaaL Qp5 QPr Qc1 QaN Qai QaW.
Import QaCd QasI QaFz QmI.
Local Abbreviation checked_body:=(Yh guestFn_process_checked_system_transaction).
Import QrZ Qaw.
Local Abbreviation YiO:=(Yh guestFn_process_general_purpose_requests).
Import Qase QaH4 QaG3 QrZ Qaw.
Import Qapu QajY QaLW QKz QnZ.
Import QaNv QaNw.
Import QaIT QaN3.
Import Qap3 Qb7 Qck Qc4.

Section RequestSuffix.
Context {F}(start:state 64 F)(lower:N)(bo arr pl rows n bs cell:word 64).
Local Definition catalog(s:state 64 F):= (YbO s bo arr pl rows n bs cell).
Local Abbreviation counted s cap:=(YvZ s bo arr cap).
Local Definition inv(s:state 64 F)cap:=forall t:state 64 F,
memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
counted t cap /\catalog t.
Local Lemma use_inv s cap:inv s cap ->counted s cap /\catalog s.
Proof. intro I;exact(I s eq_refl eq_refl eq_refl eq_refl). Qed.
Local Lemma put_inv s cap:mapped s ->counted s cap ->catalog s ->inv s cap.
Proof.
intros M Count Cat t W G A B;split;[exact(counted_same bo arr s t cap W G A B Count)|].
pose proof Cat as(_ & (idx & Journal) & _ & hp & directory & parts & records & zones & keybuf & floor & Dir & _).
destruct Journal as(h & key & log & owner & tab & H & _ & _ & _ & _ & _ & _ & _ & Out & _).
destruct Out as(_ & _ & (q & Alloc & Range) & _).
pose proof(proj1 Dir)as H';unfold Yo in H,H';rewrite H' in H,Alloc;injection Alloc as <-.
apply(Ycwp s t bo arr pl rows n bs cell hp hp M H'
ltac:(unfold Yo;now rewrite G) (conj(N.le_refl _)(proj2 Range))A B).
- intros a _ _;now rewrite W.
- intros k _;now rewrite G.
- exact Cat.
Qed.



End RequestSuffix.

Import QaN4.



Import Qaob QgF.
Lemma YkI4 input ctxt s0 k s sys lower bo arr pl rows n bs cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YiO s ->reached YiO s sysbody sys ->
lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
YbO s bo arr pl rows n bs cell ->w2n pl+64<=w2n bo.
Proof.
intros D start At Reach Cut U P((Bs & _ & PlEnd & _) & (idx & Journal) & _).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YeAL input ctxt s0 k sys lower D(Yn _ _ _ _ _ _ At Reach)Cut U P)
as(key & out & owner & _ & BoSys & _ & BsSys & Order).
destruct Journal as(h & buf & log & hdr & tab & _ & _ & _ & _ & _ & _ & _ & _ & (Bo & _) & _).
rewrite(proj2(Yam _ _(proj1 block_output_name_checked)_ _ _ _ C
(eq_refl:keeps_key(strlit "bo")YnH YiO=true)Reach)),Bo in BoSys.
rewrite(proj2(Yam _ _(proj1 Qc8.block_pointer_after_init)_ _ _ _ C
(eq_refl:keeps_key(strlit "bs")Ydm YiO=true)Reach)),Bs in BsSys.
injection BoSys as <-;injection BsSys as <-;lia.
Qed.
End QaN5.

Module QaLn.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qan Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB QfP QaZ Q6N.
Import Qf5 Qb2 Qey.
Import Qdm Qej Qac.
Import Qdh QaaL Qp5 QPr Qc1 QaN Qai QaW.
Import QaCd QasI QaFz QmI.
Local Abbreviation checked_body:=(Yh guestFn_process_checked_system_transaction).
Import QcE QaC Q28 QaG3.
Import QnZ QKz QaJX QaKJ QaH4.
Import QaGy QajY Qapu Qb7.
Local Abbreviation catalog:=YbO.
Lemma Ycde {F}(s t:state 64 F)v:
mapped s ->evaluate(YQg,s)=(Some(panSem.Return v),t) ->
exists en fin rv,reached YQg s sysbody en /\
evaluate(sysbody,en)=(Some(panSem.Return rv),fin) /\Yl en=Yl s /\
Yl t=Yl fin /\clock t=clock fin.
Proof.
intros Ms Run.
change YQg with(DecCall(strlit "out")One(strlit "process_unchecked_system_transaction")[Var Local(strlit "target");Var Local(strlit "empty");panLang.Const(n2w 0)]Yce7:prog 64)in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate Run].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:Look;[|discriminate Run].
assert(Fn:FLOOKUP Yi(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(sysbody,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
destruct(clock s=?0)eqn:NZ;[discriminate Run|];rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in *.
destruct(evaluate(sysbody,en))as[[r|]z]eqn:Body;[destruct r|];try discriminate Run.
destruct(_ && _)%bool eqn:Shapes;[|discriminate Run].
lazymatch type of Run with context[evaluate(Yce7,?st)]=>set(cont:=st)in * end.
destruct(evaluate(Yce7,cont))as[o last]eqn:Post;injection Run as -> <-.
destruct(YdS5 _ _ _(panLang.Return(Var Local(strlit "out")))cont last v Post)as(_ & Ret).
rewrite evaluate_eqn in Ret;cbn[evaluate_body]in Ret;destruct(eval _ _)in Ret;[|discriminate Ret];destruct(_<=?_)in Ret;[injection Ret as _ <-|discriminate Ret].
exists en,z,v0;split;[eapply reached_child;[apply reached_root|apply bound_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|apply N.eqb_neq,NZ]]]|].
split;[exact Body|repeat split;reflexivity].
Qed.




Import QaN5.
Local Abbreviation YiO:=(Yh guestFn_process_general_purpose_requests).
End QaLn.

Module QaIU.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qb7 QMv Qem Qc1 QbX Qas Qam QG QN QT QJ Qaf QQ Qab Qaa Qai QaW QbN Qad QaB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import extra.
Import QaGy Qm8 QAp Qbs Qa0 QasI Qav QbD QU.
Local Abbreviation body:=(Yh guestFn_process_checked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Theorem YaAc {F}(start s e:state 64 F)lower bo arr pl rows n bs cell:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->lower<=clock s ->reached QG.entry_call start body s ->
YQf s e ->YbO s bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists tx log buf directory floor target,
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord buf) /\
w2n arr+128<=floor /\w2n arr+128<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n tx /\
Ya s(strlit "target")target /\Ya e(strlit "addr")target /\
YaV e bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog e bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros M B U P Cut At(mid & ls & rt & Fresh & (vs & Args & Look & Tick) & ->)C CellOrder.
assert(Site:reached QG.entry_call start Qc1.fresh_tx_call s)
by(eapply reached_child;[exact At|apply seq_left_run]).
destruct C as((Bs & _ & _ & Rlo & Rend & _)&_&Ix&hp & directory & parts & records & zones & buf & floor &
Dir & Views & Address & Bound & Buf & KeyEnd & Block & Cell & Buffer & Key).
destruct(YaBg start s mid lower bs pl rows n bo arr hp directory parts records zones buf cell floor
M B Site U P Cut Fresh ltac:(lia)Bs Ix Dir Views Address(proj2 Bound)Buf CellOrder KeyEnd Block Cell Buffer Key)
as(tx & log & _ & J & Al & Low & High & Group & Active).
assert(Cm:code mid=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Fresh)(YN _ _(proj1 M)_ _ At))).
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals mid)(strlit "target"))as[arg|]eqn:A in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite Cm,Fn in Look;destruct(_ && _)%bool eqn:Shape in Look;[|discriminate Look].
injection Look as Local Rt;subst.
apply andb_true_iff in Shape as(_ & Sh);apply bool_decide_spec in Sh;inversion Sh as[|a a' l l' Value Nil];subst.
destruct(Ye4 arg(eq_sym Value))as[target ->].
exists tx,log,buf,directory,floor,target;split;[exact J|split;[exact Buf|split;[exact(proj1 Bound)|split;[exact Low|split;[exact Al|split;[exact High|]]]]]].
split;[unfold Ya;rewrite(Yhv _ _ _ _ Fresh)in A;exact A|split;[reflexivity|]].
lazymatch goal with |- YaV ?e _ _ _ _ _ _ _ _ _ /\ _ => exact(YGX bs pl rows n bo arr tx log buf cell directory floor mid e eq_refl(conj Group Active))end.
Qed.
End QaIU.

Module Qa1c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qbi QoM QJ Qaf QT QN Qaa Qa3O QpR QbqH Qax QG Qau QQ Qam Qbs Qac QaQ QhZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qfa QasI Qpr QaWH Qba Qez Qan Qcs Qah ProtectedGlobal Qpo QbNc QpX QU QbvY.
Local Abbreviation sys:=(Yh guestFn_process_checked_system_transaction).
Local Theorem YfBY {F}(start s:state 64 F):
code start=Yi ->reached QG.entry_call start sys s ->
exists u v ret last,reached QG.entry_call start Yzv u /\evaluate(Yzv,u)=(Some(panSem.Return ret),v) /\
globals last=globals v /\reached YBU last sys s /\code last=Yi.
Proof.
intros C Path;destruct(Ya5 _ _ _ _ Path)as[(Bad & _)|(p & main & Root & More)];[discriminate Bad|].
inversion Root;subst;lazymatch goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>
destruct E as(vs & A & L & Tick);unfold lookup_code in L;rewrite C,entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]end.
destruct before_system_fork as(Closed & Spine & Shape & _).
assert(Mark:YHq sys=true)by reflexivity.
lazymatch type of More with reached _ ?st _ _=>set(main:=st)in * end.
destruct(YahO _ _ 13 YoD main sys s Closed C Spine(eq_refl:YHq sys=true)More)as(x & Prefix & To).
pose proof(YaEp 13 YoD main x Prefix)as Step;rewrite Shape in To,Step.
assert(From:reached QG.entry_call start(Seq Y3m YBU)x)by(eapply Yn;[eapply reached_child;[apply reached_root|exact Root]|exact Step]).
assert(Cx:code x=Yi)by exact(YN _ _ C _ _ From).
destruct(Ya5 _ _ _ _ To)as[(Bad & _)|(p & last & Edge & Rest)];[discriminate Bad|].
inversion Edge;subst.
- pose proof(YaT _ _ Closed Y3m _ _ _ Cx eq_refl Rest);congruence.
- match goal with E:evaluate(Y3m,x)=(None,_) |- _=>destruct(YcW x last None _ _ E)as(pc & l & sh & ret & v & Enter & Body & Frame & _)end.
assert(Fn:FLOOKUP Yi(strlit "fork_init")=Some([],(Yzv,One)))by(vm_compute;reflexivity).
pose proof Enter as(values & Args & Lookup & _);pose proof(Yai _ _ _ _ _ _ _ _ _ Cx Fn Lookup)as ->.
exists(set_locals l(dec_clock x)),v,ret,last;split.
+ eapply reached_child;[eapply reached_child;[exact From|apply seq_left_run]|eapply called_run;exact Enter].
+ split;[exact Body|split;[exact(f_equal(@globals 64 F)Frame)|split;[exact Rest|exact(YN _ _ C _ _(reached_child _ _ _ _ _ _ From Edge))]]].
Qed.

Theorem Ybcx {F}(start s:state 64 F)ptr:
mapped start ->base_addr start=n2w InitE.InitE.Parameters.sourceBase ->reached QG.entry_call start sys s ->
Ya s(strlit "target")ptr ->w2n YF<=w2n ptr.
Proof.
intros M Base Root Ptr.
destruct(YcTS true start s ptr(proj1 M)Root Ptr)as(site & caller & scope & key & rest & Visit0 & Here & Good & Arg & G).
destruct scope;[discriminate Good|];pose proof(Yc1I true key Good)as Member.
assert(Target:FLOOKUP(globals s)key=Some(ValWord ptr))by(rewrite G;exact Arg).
destruct(YfBY start s(proj1 M)Root)as(u & v & ret & last & At & Run & Gl & From & Code).
destruct(Yc6o start u v key ret Member M Base At Run)as(p & nib & K & _ & _ & _ & Sp).
destruct sys_heap_checks as(_ & _ & _ & _ & Keys).
pose proof((proj1(forallb_forall _ _))verify_system_target_allocations key Member)as Check;
unfold Y0v in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_ & _) & Closed) & _) & _) & _) & _).
rewrite(proj2(Yam _ _ Closed _ _ _ _ Code((proj1(forallb_forall _ _))Keys key Member)From)),Gl,K in Target.
injection Target as <-;exact Sp.
Qed.
End Qa1c.

Module QdAO.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qn0 Qm8 QAp Qb7 Qem QbX Qas Qaby QI8 Qir Qc1 QuF Qe4 Qbdb Qbdc Qa0 Qan QbR QG QN QT QJ Qaf QQ Qab Qaa QaB Qai QU Qaz Qac Qaj Qau QqA Qa6 Qba Qcp.
Import Qrk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaIU QaGy Qa1c QaU7 QaN Qck Qrw Qb4.
Local Abbreviation checked:=(Yh guestFn_process_checked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Theorem YhZC input ctxt s0 k out s e t lower rv bo arr pl rows n bs cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out checked s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
YQf s e ->reached checked s ext e ->evaluate(ext,e)=(Some(panSem.Return rv),t) ->lower<=clock t ->
YbO s bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists tx log buf directory floor target,system_builder_geometry s bs tx arr buf floor /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
Ya s(strlit "target")target /\Ya e(strlit "addr")target /\
w2n YF<=w2n target /\w2n target+24<=w2n bs /\
YaV e bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog e bs pl rows n bo arr tx log buf cell directory floor /\
YaV t bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros D start Out Site U P Direct Visit Run Cut C Cell.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as B.
pose proof(Yn _ _ _ _ _ _ Out Site)as Root.
pose proof(evaluate_clock _ _ _ _ Run)as Ct;pose proof(YaH _ _ _ _ Visit)as Ce.
destruct(YaAc start s e lower bo arr pl rows n bs cell M B U P ltac:(lia)Root Direct C Cell)
as(tx & log & buf & dir & floor & target & J & Buf & Floor & Arr & Al & High & Target & Addr & Gr & Cat).
pose proof(Ybcx start s target M B Root Target)as Sp.
destruct(Ybcw input ctxt s0 k s target D Root Target)as(hdr & Name & Near).
pose proof(proj1(proj1 C))as Bs;rewrite Bs in Name;injection Name as <-.
destruct(YoV input ctxt s0 k out checked s D Out Site)as(owner & Global & Sk).
rewrite Bs in Global;injection Global as <-.
pose proof(YuZ input ctxt s0 k out checked s _ _ D Out Site Bs Sk)as KeyLow.
pose proof C as(_ & _ & _ & h & d & parts & records & zones & keybuf & top & _ & _ & _ & _ & _ & KeyEnd & _).
assert(Lo:sourceBase<=w2n target)by(assert(sourceBase<=w2n YF)by(vm_compute;discriminate);lia).
destruct(Yb5h bs pl rows n bo arr tx log buf cell dir floor Cell High KeyEnd ltac:(lia)
input ctxt s0 k out e t target lower rv D Out(Yn _ _ _ _ _ _ Site Visit) (conj Gr Cat)
ltac:(lia)ltac:(lia)Lo ltac:(lia)Addr U P Run Cut)as(Gt & Catt).
exists tx,log,buf,dir,floor,target;split;[constructor;try assumption;unfold Yah;lia|].
exact(conj J(conj Target(conj Addr(conj Sp(conj Near(conj Gr(conj Cat(conj Gt Catt)))))))).
Qed.
End QdAO.

Module Qc3E.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qn0 Qm8 QAp Qb7 Qem QbX Qas Qaby QI8 Qir Qc1 QuF Qe4 Qbdb Qbdc Qa0 Qan QbR QG QN QT QJ Qaf QQ Qab Qaa QaB Qai QU Qaz Qac Qaj Qau QqA Qa6 Qba Qcp.
Import Qrk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body := (Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body := (Yh guestFn_ext_code_of).
Local Abbreviation YxX := (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]YkT).

Import Qa1Q QfG QbNO QFA Qck QeC Qbn Qaq Qb5 Qaz Qby Qad QZ Qb2 QfW QfN Qcs.
Import QaN.
Import QaU7 Qah ProtectedGlobal Qfa Qez QaU Qbk Qlj QiO Qdj QhV Qba.
Local Abbreviation checked:=(Yh guestFn_process_checked_system_transaction).
Lemma YfCG input ctxt s0 k s p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start checked s ->reached checked s p u ->
FLOOKUP(globals u)YaD=FLOOKUP(globals(YcA start))YaD.
Proof.
intros D start Root Later;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct system_entry_after_state_init as(Closed & Safe & Bad).
destruct(Yft _ _ _ Closed _ _ _ _ C Safe(eq_refl:Ye0 Yd6 YHq YLF checked=false)Root)as(q & st & K & Visit & From).
pose proof(Yc9 Yd6 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(Yn _ _ _ _ _ _ From Later)as Full;pose proof(YN _ _ C _ _ Visit)as Cs.
assert(Stable:keeps_key YaD YsQ Yec=true)by(vm_compute;reflexivity).
rewrite(proj2(Yam _ _(proj1 nibble_key_checked)_ _ _ _ Cs Stable Full)).
exact(Y3z input ctxt s0 k st D Visit).
Qed.
Theorem YhZE input ctxt s0 k out sys en last lower bs pl rows n bo arr tx log buf cell directory floor target rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
w2n YF<=w2n pl ->
(forall nib,FLOOKUP(globals(YcA start))YaD=Some(ValWord nib) ->w2n nib+64<=w2n pl) ->
reached QG.entry_call start Yaq out ->reached Yaq out checked sys ->
reached checked sys ext_body en ->Ya sys(strlit "target")target ->Ya en(strlit "addr")target ->
YbO sys bo arr pl rows n bs cell ->
YaV en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell directory floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n arr+128<=w2n tx ->w2n bs<=floor ->
sourceBase<=w2n target ->w2n target+20<=w2n bs ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(ext_body,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
forall a,YgB pl bo a ->memory last a=memory en a.
Proof.
intros D start Sponge NibOrder Out Site Visit T Addr Prior Tables Cat Cell Buf Arr Floor Low Near U P Run Cut a Field.
pose proof(Yn _ _ _ _ _ _ Out Site)as Root.
pose proof(Yn _ _ _ _ _ _ Site Visit)as Ext.
assert(Time:lower<=clock sys)by(pose proof(YaH _ _ _ _ Visit);pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct Prior as((Bs & _ & PlEnd & _) & (index & previous_heap & key & j & owner & tab & _ & Key & _ & _ & _ & LogStart & LogEnd & BoEnd & _) & _ &
hp0 & parts0 & records0 & zones0 & keybuf & front & top & _ & _ & _ & _ & _ & KeyEnd & _).
destruct(YoV input ctxt s0 k out checked sys D Out Site)as(owner' & B & Sk).
rewrite Bs in B;injection B as <-;rewrite Sk in Key;injection Key as <-.
pose proof(YuZ input ctxt s0 k out checked sys _ _ D Out Site Bs Sk)as KeyLow.
pose proof(w2n_lt arr);pose proof(w2n_lt bs).
destruct(Yds6 pl bs(YE bs)bo PlEnd ltac:(lia)ltac:(lia)ltac:(lia)a Field)as(Above & Apart).
destruct(YAc bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a ltac:(lia)ltac:(lia)Field)as(base & len & R & W).
refine(proj2(Ycub bs pl rows n bo arr tx log buf cell directory floor Cell Buf KeyEnd Arr
input ctxt s0 k out en last target lower rv(fun st=>memory st a=memory en a)D Out Ext(conj Tables Cat)
Floor ltac:(lia)Low Near Addr U P(fun x y Keep Seen=>eq_trans(Keep base len a R W Apart)Seen)eq_refl _ Run Cut)).
intros v z ret AtV(Group & _)TimeZ Witness Seen.
destruct Group as(h & os & fs & Hp & _ & High & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
destruct(Bounds base len(or_introl R))as(_ & _ & Top).
pose proof(Yn _ _ _ _ _ _ Visit AtV)as AtW.
destruct(QaU7.Yehn input ctxt s0 k sys _ v D Root AtW)
as(nibOwner & nib & Owner & Nib & NibBs).
pose proof(YfCG input ctxt s0 k sys _ v D Root AtW)as Eq;rewrite Nib in Eq.
pose proof(NibOrder nib(eq_sym Eq))as NibLow.
pose proof(Yn _ _ _ _ _ _ Root AtW)as AtRoot.
assert(Room:w2n a+8<=w2n h)by(unfold YA in W;lia).
refine(eq_trans _ Seen).
apply(YjH v z a ret(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ _ AtRoot));[|exact Witness].
exact(initialized_witness_word input ctxt s0 k v z h nib a lower ret D AtRoot Hp High Room Nib ltac:(lia)ltac:(lia)U P Witness TimeZ).
Qed.
End Qc3E.

Module Qbcn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qc4 QbM QiI QdJ QdU QlC Qrg QhW Qck QM2 QGl Qmb QJ Qad QZ Qau QaN Qai Qac Qd4 QaJ Qan QQ QG QN QT Qaf Qab QcL Qae Qaw Qdc Qah Qby QdT QaS Qp5 QjW QLh.
Open Scope N_scope.

Import Qb7 QaGy QF3 Qc1.
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Definition YhZG:=Eval vm_compute in call_closure 5000[] [strlit "ext_code_of"].
Definition YfB5 f:=existsb(fun k=>bool_decide(k=f))YhZG.
Example checked_ext_globals_ok:
forallb(fun k=>forallb(Qah.entry_ok k YfB5)(functions guestAst) &&
keeps_key k YfB5 ext)Yhc=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YdmF {F}(s e t:state 64 F)rv:
mapped s ->YQf s e ->evaluate(ext,e)=(Some(panSem.Return rv),t) ->
forall k,List.In k Yhc ->
FLOOKUP(globals e)k=FLOOKUP(globals s)k /\ FLOOKUP(globals t)k=FLOOKUP(globals e)k.
Proof.
intros M(mid & ls & rt & Fresh & Ent & ->)Run k In.
pose proof checked_fresh_catalog_globals as Fr;pose proof checked_ext_globals_ok as Ex.
rewrite List.forallb_forall in Fr,Ex;specialize(Fr k In);specialize(Ex k In).
apply Bool.andb_true_iff in Fr as(Fc & Fk);apply Bool.andb_true_iff in Ex as(Ec & Ek).
split;[exact(Yao _ _ Fc(_,s)(proj1 M)Fk _ _ Fresh)|].
exact(Yao _ _ Ec(ext,set_locals ls(dec_clock mid))
(proj1(YP _ _ _ _ Fresh M))Ek _ _ Run).
Qed.
End Qbcn.

Module QaIV.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qn0 Qm8 QAp Qb7 Qem QbX Qas Qaby QI8 Qir Qc1 QuF Qe4 Qbdb Qbdc Qa0 Qan QbR QG QN QT QJ Qaf QQ Qab Qaa QaB Qai QU Qaz Qac Qaj Qau QqA Qa6 Qba Qcp.
Import Qrk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaIU QaGy Qa1c QaU7 QaN Qck Qrw Qb4.
Local Abbreviation checked:=(Yh guestFn_process_checked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Import QdAO Qc3E Qbcn QZN Qew QfG QdT Qdj Qcs Qak QY QZ.
Theorem Yehi input ctxt s0 k out s e t lower rv bo arr pl rows n bs cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out checked s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->
(forall nib,FLOOKUP(globals(YcA start))YaD=Some(ValWord nib) ->w2n nib+64<=w2n pl) ->
w2n cell+8<=w2n bs ->
YbO s bo arr pl rows n bs cell ->YQf s e ->reached checked s ext e ->
evaluate(ext,e)=(Some(panSem.Return rv),t) ->lower<=clock t ->
YbO e bo arr pl rows n bs cell ->YbO t bo arr pl rows n bs cell.
Proof.
intros D start Out Site U P Sponge Order Cell C Direct Visit Run Cut Before.
destruct(YhZC input ctxt s0 k out s e t lower rv bo arr pl rows n bs cell D Out Site U P Direct Visit Run Cut C Cell)
as(tx & log & buf & dir & floor & target & Geo & Log & Arg & Addr & Sp & Near & Gr & Cat & Gt & Catt).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Ms.
pose proof(YdmF s e t rv Ms Direct Run)as Keys.
destruct Geo as[Buf KeyOrder KeyEnd Arr Al High Floor].
assert(EGeo:system_builder_geometry e bs tx arr buf floor).
{ constructor;try assumption;unfold Ybz;rewrite(proj1(Keys(strlit "bal_key_buf")ltac:(unfold Yhc;cbn[List.In];tauto)));exact Buf. }
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log)).
{ rewrite(proj1(Keys(strlit "journal")ltac:(unfold Yhc;cbn[List.In];tauto)));exact Log. }
pose proof(proj1(proj1 Before))as Bs.
destruct(YoV input ctxt s0 k out ext e D Out(Yn _ _ _ _ _ _ Site Visit))as(owner & Be & Sk).
rewrite Bs in Be;injection Be as <-.
assert(Covers:forall a,YgB pl bo a ->memory t a=memory e a).
{ unfold Yah in KeyOrder.
assert(Low:sourceBase<=w2n target)by(assert(sourceBase<=w2n YF)by(vm_compute;discriminate);lia).
exact(YhZE input ctxt s0 k out s e t lower bs pl rows n bo arr tx log buf cell dir floor target rv D
Sponge Order Out Site Visit Arg Addr C Gr Cat Cell High ltac:(lia)ltac:(lia)Low ltac:(lia)U P Run Cut). }
destruct Before as(Payload & (idx & Journal) & _).
pose proof Journal as(h & key & j & hdr & tab & _ & _ & _ & _ & _ & _ & _ & _ & Old & _).
pose proof Gt as(hp & os & fs & Hp & _ & Limit & BsEnd & TxEnd & Bst & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _).
apply(Yhfg e t bs pl rows n bo arr tx log buf cell dir floor idx idx EGeo Journal Sk Bs Je);
try assumption.
- intros key0 In;exact(proj2(Keys key0 ltac:(unfold Yhc;cbn[List.In]in *;tauto))).
- destruct Old as(Bo & Bound & _ & Fields).
split;[rewrite(proj2(Keys(strlit "bo")ltac:(unfold Yhc;cbn[List.In];tauto)));exact Bo|].
split;[exact Bound|split;[exists hp;split;[exact Hp|lia]|]].
intros off v I;destruct(Fields off v I)as(Fit & Mem & W).
split;[exact Fit|split;[now rewrite Dom|]].
unfold Yj;rewrite Covers;[exact W|unfold YgB;destruct I as[[= <- <-]|[[= <- <-]|[]]];cbn[List.In];tauto].
- destruct Payload as(_ & Low & End & Rows & Size & Values & Count);split;[exact Bst|].
repeat split;try assumption;unfold Yj;rewrite Covers by(unfold YgB;cbn[List.In];tauto);assumption.
Qed.
End QaIV.

Module QaFj.
Import alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qan Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB QfP QaZ Q6N.
Import Qf5 Qb2 Qey.
Import Qdm Qej Qac.
Import Qdh QaaL Qp5 QPr Qc1 QaN Qai QaW.
Import QaCd QasI QaFz QmI.
Local Abbreviation checked_body:=(Yh guestFn_process_checked_system_transaction).
Import QcE QaC Q28 QaG3.
Import QnZ QKz QaJX QaKJ QaH4.
Import QaGy QajY Qapu Qb7.
Local Abbreviation catalog:=YbO.

Import QaLn QadT QaIV Qan Qdj Qcs QY Qck.
Local Abbreviation YiO:=(Yh guestFn_process_general_purpose_requests).
Lemma YbVz {F}(s:state 64 F)bo arr pl rows n bs cell idx:
catalog s bo arr pl rows n bs cell ->Yj s bo 64=panSem.Word idx ->
YvZ s bo arr(w2n idx).
Proof.
intros(_ & (j & J) & _)Word.
pose proof J as(h & key & log & hdr & tab & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & Fields) & _).
destruct(Fields 64 j(or_intror(or_introl eq_refl)))as(_ & _ & W).
rewrite Word in W;injection W as <-;exists idx;split;[lia|exact(YanA _ _ _ _ J)].
Qed.
End QaFj.

Module Qalw.
Import finite_map.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QDw QaA QbX Qas QcP QbC Qage Qsw Qdh Qdm Qb2 QaQ Qa1 QU QaK QbJ Qft QeG QaB Qac QaW Qai Qaj Qab Qaa QG QQ QN QT Qaf QJ.
Import Qrk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).


Import Qb7 Qsf Q2S Qau QbR.
Import finite_map.
Import Qbza QZN QchQ QdT QrZ Qcg Qabe Qbs Qav QfG Qa0.
Import Qc3z Qbt QbCM.
Import Qc3C QcrZ QaR Qv9 QadT.
Import QAh QzJ.
Import QaE QdH Qem QDw QY QmN Qc3D.

Import Q5X QcJR.

 






 



Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import panLang.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao QbO.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qhi Qac.
Import Qaz.
Import Qar Qb4 QeB Qeb Qfy QaD.
Import QFq.

Import Qbn Qe3 Qck Qfd QaG Qa9 Qef QdR Qas Qdm Qdh Qej QdC QcB Qai QR4 Qmy Qaq Qa4 QaL.
Import alignment.
Import QI9 QFq.


Import Qa76.


Import Qdy.
Import QiW QbJ Qabe QeK Qbt.
Import QDg.
Import Qcvp QRY QQg QbOG.
Import Qaz.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8.
Import QuF Qui Qwx Qcp QdD.
Import QbHa Q4H QjX Q2S QgF Qqz QZ.
Import QbKA QbKz Qip QfN QfW QaJd QcT QfT Qbs QcG.
Import QbbT.
Import Qx0 QfL Qe2.
Import Qmy Qk2 Qtl QlY.
Import QcbB Qbf Qh6.
Import QaF7 QbC QaA.
Import QasI QaJX QnZ Qcks QaG Qe0.
Import Qaob Qrw.
Import QcbA QKr.
Import QcbC.
Import Qam Qn0 Qb7 Qc1 QaB Qav Qc0 Qai.
Import Qckr Qcx.

Import extra.
Import asm.
Import QN QT QJ QQ QG Qab Qa8 Qdb Qo4 Qqh Qbl Qb0 QaZ QaM Qag Qd5 Qcv.
Import Qxb Qlz Qdm Qb2 Qt6 QpZ Qly Qn7 QiK QmI QSi QjX Qc1 QG6 Qb7 Qcr9 QbGF QaN Qai Qbu Qaa Qaf Qad QaB Qbs Qav.
Import Qam QY Qwk QnZ QvY Qc0 Qac QaW Qm6.
Import QaFj QajY.
Import SourceSemantics Parameters.
Import Qn0 Qaq Qaf.
Import QJO Qdm Qe3 Qb2 Qaz Qfd Qa8 Q67.
Import Qxb Qqh Qt6 QSi QjX Qc1 QG6 QmI QvY Qd5 Qlz Qc0 Qbu Qbs Qey.
Import QJe Qbg Qau Qaj.
Import QSO QgA QamY Qar Qa4 Qh6.
Import QzP QbJ Qcg.
Import Qei Qag Qcv QPD Qfo QdF.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Import Qb0 Qmb QaZ Qbz.
Import QL1 Qo4 QZZ QYt QL8 Qaa Qa5 QbB QaW Qac QaN.
Import Qai QNF Qly Qwk QiK Qn7 QWl Qb7.
Import QqW QpZ.
 
 
Definition YOr(start sys:state 64 HostMemory.HostMemory)(lower:N)(a:word 64):Prop:=
forall en u v,reached(Yh guestFn_process_unchecked_system_transaction)sys QaQ.Ycl en ->
evaluate(QaQ.Ycl,en)=(Some(panSem.Return v),u) ->lower<=clock u ->memory u a=memory en a.
Definition YiGU(start sys:state 64 HostMemory.HostMemory)(lower:N)(a:word 64):Prop:=
forall w,reached(Yh guestFn_process_unchecked_system_transaction)sys Yg0 w ->
(forall en z out,Yl en=Yl w ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ybe en ->reached QG.entry_call start Ybe en ->evaluate(Ybe,en)=(Some(panSem.Return(ValWord out)),z) ->
lower<=clock z ->forall req:word 64,w2n a+8<=w2n req ->w2n req<=w2n out ->
forall p st args pc ls sh v u,top_reached Ybe en p st ->YJ p(strlit "process_message")args ->
QJ.entry_call st(strlit "process_message")args pc ls sh ->evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return v),u) ->memory u a=memory st a) /\
(forall en z out,Yl en=Yl w ->forall u v,reached QG.entry_call start Ybe en ->evaluate(Ybe,en)=(Some(panSem.Return(ValWord out)),z) ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YeX u ->memory u=memory z ->globals u=globals z ->clock u=clock z ->
Ya u(strlit "out")out ->forall req:word 64,w2n a+8<=w2n req ->w2n req<=w2n out ->evaluate(Ybk,u)=(None,v) ->lower<=clock v ->
memory v a=memory u a).

Import panLang.
Local Lemma Ykau:FLOOKUP Yi(strlit "process_message")=Some([(strlit "msg",One)],(QaQ.Ycl,One)).
Proof. vm_compute;reflexivity. Qed.

Lemma YeGu(start sys:state 64 HostMemory.HostMemory)lower(a:word 64):
code sys=Yi ->YOr start sys lower a ->
(forall u v,reached(Yh guestFn_process_unchecked_system_transaction)sys YeX u ->evaluate(Ybk,u)=(None,v) ->memory v a=memory u a) ->
YiGU start sys lower a.
Proof.
intros C Pm Keep w W;split.
{ intros en z out Same Actual Visit Call Cut req Lo Hi p st args pc ls sh v u Path Here Enter Eval.
pose proof(YbAd Path)as Reach.
assert(Step:child_run p st pc(set_locals ls(dec_clock st))).
{ destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
pose proof(reached_child _ _ _ _ _ _ Reach Step)as Child.
pose proof(YaN _ _ _ _ Child)as T;rewrite Call,Eval in T;cbn[snd]in T.
destruct Enter as(vs & Args & Lookup & _).
pose proof(Yai _ _ _ _ _ _ _ _ _(YN _ _ C _ _(Yn _ _ _ _ _ _ Actual Reach))
Ykau Lookup)as ->.
exact(Pm _ u v(Yn _ _ _ _ _ _ Actual Child)Eval ltac:(lia)). }
intros en z out Same u v Visit Call Here Mem G Cl Out req Lo Hi Inc0 Cut;exact(Keep u v Here Inc0).
Qed.
End Qalw.

Module Qaws.
Import QaN Qab Qafj QKS Qb7.
Import Qaj Qau.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA QbC Qas Qai QbR Qft QaQ QU Qaa Qac QN QT Qaf QJ QQ QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).


 

 
Import QaQ.
Import QaDs.
Import Qb2.
 
Import Qb3S QcjP Qalw QbtU QU5 QagQ.
Theorem YhfU input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv actual final frame message:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
Y6h sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
reached body sys Yax actual ->Ya actual(strlit "msg")message ->
evaluate(Yax,actual)=(Some(panSem.Return(ValWord frame)),final) ->
forall a,w2n a+8<=w2n message ->memory final a=memory actual a ->YOr start sys lower a.
Proof.
intros D start Out Site U P Cut Run S Cell Here Message Exec.
pose proof(Ye12 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S Cell)as ProcessData.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
destruct ProcessData as(process & mid & child & msg & te & wrapper & returned & before & last & packet & tx & log & buf & directory & floor & fence & first
& (address & PFields) & JournalName & TxP & HdMsg & WSite & Wrap & PSite & Process & Before & Remain & WrapperFrame & Exit & Cl & Time & WarmProcess & Result & Name & Empty
& Order & Front & Floor & ArrBuf & Align & BufFit & G & Warm & Inputs & C & First & Builder & (target & Target & TargetWord & TargetRead) & stop & Reservation & Results).
set(owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in *.
assert(Cover:forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len H;now left).
pose proof(Yn _ _ _ _ _ _ WSite PSite)as Body.
assert(At:reached Yaq out Ycl process)by(exact(Yn _ _ _ _ _ _ Site Body)).
assert(Un:YC QG.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S0 A E B Arenas;exact(U p x f args b ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YB QG.entry_call start(lower+1))
by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(YeTu input ctxt s0 k lower process mid child msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence)owns address
D Un Pn Cover(Yn _ _ _ _ _ _ Out At)Name Empty Reservation Inputs C PFields Process Time)
as(after & tailfin & AFields & TailAt & Tail & MidFrame & _ & Child & Msg & Layout & _ & Link & Env & Handle & Recipient & Ga & Wa & Ca & FirstChild & MessageFields & BeforeBlock & BelowMsg).
assert(Cs:code sys=Yi)by exact(YN _ _(proj1 Mo)_ _ Site).
assert(actual=after)by(eapply YLP;[exact Cs|eapply Yn;[exact Here|apply YpP]|exact(Yn _ _ _ _ _ _ Body(Yn _ _ _ _ _ _ TailAt(YpP after)))]).
subst actual;rewrite Tail in Exec;injection Exec as _ <-.
unfold Ya in Message,Msg;rewrite Msg in Message;injection Message as <-.
intros a Low Keep en z v Entry Eval Clock.
assert(en=process)by exact(YblL sys en process Cs Entry Body);subst en.
rewrite Process in Eval;injection Eval as _ <-.
change(memory(Yl mid)a=memory process a);rewrite MidFrame.
exact(eq_trans Keep(BelowMsg a Low)).
Qed.

Lemma Yal8 input ctxt s0 k b lower bo arr pl rows n bs cell be:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start YaW b ->lower<=clock b ->
YbO b bo arr pl rows n bs cell ->
FLOOKUP(globals b)(strlit "be")=Some(ValWord be) ->
w2n(be+n2w 32)%w+8<=w2n bo.
Proof.
intros D start U P Rb Tb Cat Name.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D)).
destruct(Y2N start b lower M(Yad _ _ _ D)U P Rb Tb)as(before & Rbefore & ToB & BeB & Entry).
pose proof(YaH _ _ _ _ ToB)as Tbb.
destruct(Y3i input ctxt s0 k lower D U P before Rbefore ltac:(lia))as(env & hpE & Be & Hp & Room & _).
rewrite BeB,Be in Name;injection Name as <-.
destruct(Entry _ hpE Hp Room)as(_ & BoB).
destruct Cat as(_ & (idx & h & key & log & hdr & tab & _ & _ & _ & _ & _ & _ & _ & _ & (N & _) & _) & _).
rewrite BoB in N;injection N as <-;exact Room.
Qed.
End Qaws.

Module QPz.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import panSem panProps.
Import Ast.
Import Parameters.
Open Scope N_scope.
Import Qae Qcb Qi4 Qaq QaO Qac QbM QaG Qad QbW Qk2 Qa9 QaT Qbb Qar QY QaI QjS Qbf Qbzi QbA QwS Qxh QMP Qa9w QK0 QNj QZ Qbm.

 
Definition scan_kept {F}(u:state 64 F)(bs tx:word 64)(rows:list table_instance)(b:word 64)(len:N):Prop:=
(b=bs /\len=80) \/(b=tx /\len=72) \/
exists r,List.In r rows /\Yv r<>Y8(memory u)bs 72 /\Yv r<>Y8(memory u)tx 40 /\YV r b len.

Lemma YajF {A B}(R:A->B->Prop)xs ys y:List.Forall2 R xs ys ->List.In y ys ->exists x,List.In x xs /\R x y.
Proof. intros H;induction H as[|x y0 xs ys Rxy _ IH];[intros[]|intros[<-|I];[exists x;split;[now left|exact Rxy]|destruct(IH I)as(x' & I' & R');exists x';split;[now right|exact R']]]. Qed.

Lemma YaH0 {F}(u v:state 64 F)(K:word 64->N->Prop)base len off:
Yb0 K u v ->K base len ->off+8<=len ->w2n base+len<dimword 64 ->Yj v base off=Yj u base off.
Proof. intros Keep Kb O Fit;unfold Yj;apply(Keep base len _ Kb);unfold YA;rewrite Yq by lia;lia. Qed.

Lemma Yhru(a b:word 64):panSem.Word a=panSem.Word b ->a=b.
Proof. intros E;now injection E. Qed.

 
Theorem Yfa0 {F}(u v:state 64 F)bs tx buf arr dir hu os fs:
memaddrs v=memaddrs u ->be v=be u ->Yo u hu ->
List.Forall2(YaP u bs)(block_rows++[YaC])os ->List.Forall2(YaP u tx)tx_rows fs ->
(forall r,List.In r(os++fs) ->Ybb u hu r) ->
w2n bs+80<w2n tx ->w2n tx+72<w2n hu ->
(forall h,Yo v h ->w2n hu<=w2n h) ->
Yb0(scan_kept u bs tx(os++fs))u v ->Yq0 u v ->
YLt v dir buf ->w2n buf<=w2n(Y8(memory v)tx 40) ->
(forall h r,Yo v h ->Ybb v h r ->Yv r=Y8(memory v)bs 72 ->Yay v h r) ->
YrR v bs ->
YjJ u bs tx buf arr ->YjJ v bs tx buf arr.
Proof.
intros D Be Hu Bl Tr Rd BsTx TxHu Grow Keep Origin Span Floor Fresh72 Sep P hv old' fresh' ix Hv B' T' R' G' I'.
destruct(Origin hv ix Hv G' I')as(h0 & H0 & G0 & I0).
assert(h0=hu)by(unfold Yo in H0,Hu;rewrite Hu in H0;now injection H0);subst h0.
destruct(P hu os fs ix Hu Bl Tr Rd G0 I0)as(S1 & S2 & S3).
pose proof(Grow hv Hv)as Le;pose proof(w2n_lt hu).
assert(Slot72:Y8(memory v)bs 72=Y8(memory u)bs 72).
{ change(theWord(Yj v bs 72)=theWord(Yj u bs 72));f_equal;apply(YaH0 u v _ bs 80 72 Keep(or_introl(conj eq_refl eq_refl)));lia. }
assert(Slot40:Y8(memory v)tx 40=Y8(memory u)tx 40).
{ change(theWord(Yj v tx 40)=theWord(Yj u tx 40));f_equal;apply(YaH0 u v _ tx 72 40 Keep(or_intror(or_introl(conj eq_refl eq_refl))));lia. }
 
assert(KeptReady:forall r,List.In r(os++fs) ->Yv r<>Y8(memory u)bs 72 ->Yv r<>Y8(memory u)tx 40 ->Ybb v hv r).
{ intros r In N72 N40;destruct(Rd r In)as(L & W & Wide & Content).
split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Ylh u v hu hv _ _ _(table_lanes r)_ Content Le W eq_refl D Be _).
intros b n a S C;exact(Keep b n a(or_intror(or_intror(ex_intro _ r(conj In(conj N72(conj N40 S))))))C). }
 
assert(Same:forall base specs rows p spec len,(base=bs /\len=80 \/base=tx /\len=72) ->(forall sp,List.In sp specs ->record_offset sp+8<=len) ->
List.Forall2(YaP u base)specs rows ->(forall r,List.In r rows ->List.In r(os++fs)) ->
List.In spec specs ->YaP v base spec p ->Ybb v hv p ->
Yv p<>Y8(memory v)bs 72 ->Yv p<>Y8(memory v)tx 40 ->List.In p(os++fs)).
{ intros base specs rows p spec len Base Off Rows Sub Ins Rp Ready N72 N40.
destruct(Ybg u base specs rows spec Rows Ins)as(pre & r & post & Eq & Rr).
assert(Ir:List.In r rows)by(rewrite Eq;apply List.in_elt).
destruct Rp as((_ & Gp) & _);destruct Rr as((_ & Gr) & _).
assert(Cell:Yj v base(record_offset spec)=Yj u base(record_offset spec)).
{ pose proof(Off spec Ins);destruct Base as[(-> & ->)|(-> & ->)];
[apply(YaH0 u v _ bs 80 _ Keep(or_introl(conj eq_refl eq_refl)));lia|apply(YaH0 u v _ tx 72 _ Keep(or_intror(or_introl(conj eq_refl eq_refl))));lia]. }
rewrite Cell,Gr in Gp;apply Yhru in Gp.
rewrite Slot72 in N72;rewrite Slot40 in N40.
assert(r=p).
{ apply(Ya6 v hv hv r p);[apply KeptReady;[exact(Sub r Ir)|rewrite Gp;exact N72|rewrite Gp;exact N40]|exact Ready|exact Gp]. }
subst r;exact(Sub p Ir). }
split;[exact S1|split;[|exact S3]].
intros b len c k Prot Sg.
destruct Prot as[(-> & ->)|[(-> & ->)|(p & In & PS)]].
- exact(S2 _ _ c k(or_introl(conj eq_refl eq_refl))Sg).
- exact(S2 _ _ c k(or_intror(or_introl(conj eq_refl eq_refl)))Sg).
- pose proof(R' p In)as Rp.
destruct(classic(Yv p=Y8(memory v)bs 72))as[E72|N72].
{ exact(proj2 Sep hv ix p Hv G' I'(Fresh72 hv p Hv Rp E72)E72 b len c k PS Sg). }
destruct(classic(Yv p=Y8(memory v)tx 40))as[E40|N40].
{ pose proof(Ytj v hv p b len Rp PS)as Above.
pose proof(proj2(Span hv ix Hv G' I' c k Sg))as Below.
right;rewrite E40 in Above;lia. }
assert(Ip:List.In p(os++fs)).
{ apply List.in_app_iff in In;destruct In as[In|In].
- destruct(YajF _ _ _ _ B' In)as(spec & Is & Rs).
exact(Same bs _ os p spec 80(or_introl(conj eq_refl eq_refl))YcgC Bl(fun r I=>List.in_or_app _ _ _(or_introl I))Is Rs Rp N72 N40).
- destruct(YajF _ _ _ _ T' In)as(spec & Is & Rs).
exact(Same tx _ fs p spec 72(or_intror(conj eq_refl eq_refl))Yazd Tr(fun r I=>List.in_or_app _ _ _(or_intror I))Is Rs Rp N72 N40). }
exact(S2 b len c k(or_intror(or_intror(ex_intro _ p(conj Ip PS))))Sg).
Qed.
End QPz.

Module QaBI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qxh.
Import QMP.
Import QK0.
Import Qfn.
Import Qai.
Import Qan.
Import Qcs.
Import Qew.
Import Q6F.
Import Qm8.
Import Qaj.
Import Qaz.
Import QbR.
Import QbC.
Import Qi4.
Import QbA.
Import Qaq9 Qaq QaI Qad QZ Qar QaL QbJ Qcg QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QaxS Qaum QahT QavL QYj QatW QavK Qd2 Qc4 QeU Q2K QbT QIu QarJ QC4 Qaqp QaiP QiW Qvd QdF.
Open Scope N_scope.
Import QaAP QaR QAh QaT Qa9 QaO Qbm QaI Qem Qas Qaqo Qd2 Qbx Qbb QaG Qdp QmA QeU QbW QY Qcb Qbn.
Import Qpv QXn QaA4 Qayn.
Import QaBB QawL QNs QgC QjG QahT.
Import QhX QMW Qazl QavM QhO QbM QayO Qah QhW QdU.
Import QqU QaDM QaA QjO.
Import Qes Qix QyA QaAB QaIp.
Import Qa4 Qzi QCI.
Import QmP.
Import QPz QwS QaXQ Qbf QaLm QakC QcD Qare.

Definition Ywa {F}(s:state 64 F)bs:=
forall bw,Yj s bs 32=panSem.Word bw ->Yd5 s bw.

Lemma YaTw {F}(u v:state 64 F)bs:
Yl v=Yl u ->Ywa u bs ->Ywa v bs.
Proof. intros E Em;change(Ywa(Yl v)bs);now rewrite E. Qed.

Lemma Yedv {F}(s t:state 64 F)bs(K:word 64->N->Prop)len os hp:
List.Forall2(YaP s bs)block_rows os ->
(forall r,List.In r os ->Ybb s hp r) ->
w2n bs+len<dimword 64 ->40<=len ->K bs len ->
(forall q,List.In q os ->Yas q=20 ->Yj s bs 32=Word(Yv q) ->K(Yv q)88) ->
Yb0 K s t ->Ywa s bs ->Ywa t bs.
Proof.
intros Bl Rd Fit Low Region Header Keep Empty bw Slot.
rewrite(YaH0 s t K bs len 32 Keep Region Low Fit)in Slot.
destruct(Ybg s bs _ os(Build_record_table 32 20 24 32)Bl ltac:(cbn;tauto))
as(xs & q & ys & Eq & (_ & Stamp) & Width & _).
assert(Q:List.In q os)by(rewrite Eq;apply List.in_elt).
change(Yj s bs 32=Word(Yv q))in Stamp.
rewrite Stamp in Slot;injection Slot as <-.
pose proof(YOw s hp q(Yv q)88(Rd q Q)(or_introl(conj eq_refl eq_refl)))as Bound;pose proof(w2n_lt hp)as HpLim.
pose proof(Header q Q Width Stamp)as H.
unfold Yd5,Yj.
apply eq_trans with(memory s(Yv q+n2w 56)%w);[|exact(Empty _ Stamp)].
apply(Keep _ _ _ H);unfold YA;rewrite Yq;lia.
Qed.

Lemma Ye4F {F}(s t:state 64 F)bs tx hp os fs ws:
List.Forall2(YaP s bs)(block_rows++[YaC])os ->
List.Forall2(YaP s tx)tx_rows fs ->
(forall r,List.In r(os++fs) ->Ybb s hp r) ->
List.NoDup(map Yv((os++fs)++ws)) ->
w2n bs+80<dimword 64 ->Yb0(scan_kept s bs tx(os++fs))s t ->
Ywa s bs ->Ywa t bs.
Proof.
intros Bl Tl Rd ND Fit Keep.
destruct(List.Forall2_app_inv_l _ _ Bl)as(prefix & tail & B & T & ->).
inversion T as[|spec mark sl ol Bound Nil];subst;inversion Nil;subst.
assert(Incl:forall q,List.In q prefix ->List.In q((prefix++[mark])++fs)).
{ intros q I;apply in_or_app;left;apply in_or_app;now left. }
refine(Yedv s t bs _ 80 prefix hp B(fun q I=>Rd q(Incl q I))Fit ltac:(lia)
(or_introl(conj eq_refl eq_refl))_ Keep).
intros q I W Stamp;right;right;exists q;split;[exact(Incl q I)|split;[|split]].
- destruct Bound as((_ & M) & _);change(Yj s bs 72=Word(Yv mark))in M.
change(Yv q<>theWord(Yj s bs 72));rewrite M.
rewrite <-!List.app_assoc in ND;apply(YaGM prefix _ q mark ND I);now left.
- destruct(Ybg s tx _ fs(Build_record_table 40 52 56 8)Tl ltac:(cbn;tauto))
as(us & codeRow & vs & C & (_ & Code) & Size & _).
change(Yj s tx 40=Word(Yv codeRow))in Code.
change(Yv q<>theWord(Yj s tx 40));rewrite Code;intro E.
assert(J:List.In codeRow((prefix++[mark])++fs))by(apply in_or_app;right;rewrite C;apply List.in_elt).
pose proof(Ya6 s hp hp q codeRow(Rd q(Incl q I))(Rd codeRow J)E)as Same.
change(Yas codeRow=52)in Size;congruence.
- left;split;reflexivity.
Qed.
End QaBI.

Module Qad7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QdD Qfd Qbb QaO QJO QaBI QcD QqW QY Qaz.
Open Scope N_scope.

 
Definition Yfs {F}(s:state 64 F)bs tab:=
Yj s bs 32=Word tab /\Yd5 s tab /\
w2n bs+80<=w2n tab /\w2n tab+88<=w2n(YE bs).

Theorem Yb1a {F}(s:state 64 F)bs arr:
sourceBase<=w2n bs ->YrC s bs ->
YeL s bs arr /\exists tab,Yfs s bs tab.
Proof.
intros Low Init;split.
- exact(YdAx s bs(YE bs)arr Low Init(N.le_refl _)).
- destruct Init as(L & _ & Rows).
destruct(YaCE s bs _ _(List.app block_rows(cons YaC nil)) (Build_record_table 32 20 24 32)
ltac:(right;right;right;left;reflexivity)Rows)
as(tab & stop & A & ((_ & Slot) & Size & (ks & ns & os & half & _ & _ & Empty & _)) & B).
exists tab;split;[exact Slot|split;[exact Empty|lia]].
Qed.

Lemma YjW9 {F}(s t:state 64 F)bs tab:
Yfs s bs tab ->Yj t bs 32=Yj s bs 32 ->
Yj t tab 56=Yj s tab 56 ->Ywa t bs.
Proof.
intros(Slot & Empty & _)H R bw W;rewrite H,Slot in W;injection W as <-.
unfold Yd5;rewrite R;exact Empty.
Qed.
End Qad7.

Module Qckt.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qa8.
Import QQ.
Import QN QT QJ Qaf QaU QKt QaN Qdm Qb2 Qdh QUZ.
Open Scope N_scope.

 
Fixpoint pcalls(p:prog 64):nat:=match p with
|Seq a b|If _ a b=>pcalls a+pcalls b
|Dec _ _ _ a|While _ a=>pcalls a
|DecCall _ _ _ _ a=>S(pcalls a)
|Call _ _ _=>1
|_=>0 end.
Fixpoint passigns(p:prog 64):nat:=match p with
|Seq a b|If _ a b=>passigns a+passigns b
|Dec _ _ _ a|While _ a|DecCall _ _ _ _ a=>passigns a
|Assign _ _ _=>1
|_=>0 end.
Definition fp(p:prog 64):nat*nat*nat:=(psize p,pcalls p,passigns p).
Definition fp_eqb(x y:nat*nat*nat):bool:=Nat.eqb(fst(fst x))(fst(fst y)) &&Nat.eqb(snd(fst x))(snd(fst y)) &&Nat.eqb(snd x)(snd y).
Lemma YiPm x:fp_eqb x x=true.
Proof. unfold fp_eqb;now rewrite !Nat.eqb_refl. Qed.
 
Definition Ych6(n:nat*nat*nat)(p:prog 64):bool:=match p with
|Dec _ _ _ a=>fp_eqb(fp a)n
|Seq a b|If _ a b=>fp_eqb(fp a)n ||fp_eqb(fp b)n
|While _ a=>fp_eqb(fp a)n ||fp_eqb(fp p)n
|DecCall _ _ _ _ q=>fp_eqb(fp q)n
|Call(Some(_,Some(_,(_,h))))_ _=>fp_eqb(fp h)n
|_=>false end.

 
Lemma YiCh {F}(n:nat*nat*nat)root(t en:state 64 F)q:
fp root<>n ->YeS(Ych6 n)root=[] ->code t=Yi ->
reached root t q en ->fp q=n ->clock en<clock t.
Proof.
intros Root Sites C R Q;inversion R as[E1 E2|p u q' x Rp Step E1 E2];subst;[congruence|].
assert(NoChild:Ych6(fp q)p=false).
{ destruct(Ych6(fp q)p)eqn:B;[|reflexivity].
pose proof(Yc9(Ych6(fp q))_ _ _ _ C Rp B)as In;rewrite Sites in In;contradiction. }
pose proof(YaH _ _ _ _ Rp)as Pu.
clear - Step NoChild Pu.
destruct Step;cbn[Ych6]in NoChild;
try match type of NoChild with context[if ?c then _ else _]=>destruct c end;
try(rewrite YiPm in NoChild;rewrite ?Bool.orb_true_r in NoChild;discriminate NoChild);
match goal with H:QJ.entry_call _ _ _ _ _ _ |- _=>destruct H as(vs & _ & _ & NZ)end;cbn;lia.
Qed.

Example beacon_tail_entry_check:
fp YqL<>fp(Yh guestFn_process_unchecked_system_transaction) /\
YeS(Ych6(fp(Yh guestFn_process_unchecked_system_transaction)))YqL=[].
Proof. split;[vm_compute;discriminate|vm_compute;reflexivity]. Qed.

 
Theorem Yef7 {F}(b f en:state 64 F):
mapped b ->Yyx Yk9 b en ->
reached YaW b(Yh guestFn_process_unchecked_system_transaction)f ->
Y0G Yk9 b YqL f en ->False.
Proof.
intros M C R(rv & mid & t & Ev & _ & Cl & Rt & Rs).
assert(Cen:clock en=clock b-1)by(destruct C as(vs & body & ls & rt & _ & _ & ->);reflexivity).
destruct beacon_call_shape as(S & A).
assert(R':reached(Seq(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")Yk9)YqL)b(Yh guestFn_process_unchecked_system_transaction)f)by(rewrite <-A,<-S;exact R).
destruct(YcOv Yk9 YqL b f M R')as(e0 & _ & _ & C0 & W0).
assert(Ce0:clock e0=clock b-1)by(destruct C0 as(vs & body & ls & rt & _ & _ & ->);reflexivity).
assert(Fb:clock f<=clock b-1).
{ destruct W0 as[<-|(rv' & mid' & t' & Ev' & _ & Cl' & _ & Rs')];[lia|].
pose proof(YaH _ _ _ _ Rs');pose proof(evaluate_clock _ _ _ _ Ev');lia. }
pose proof(evaluate_clock _ _ _ _ Ev).
assert(Ct:code t=Yi).
{ rewrite(YlG _ _ _ _ Rt);exact(proj1 M). }
destruct beacon_tail_entry_check as(Ne & Sites).
pose proof(YiCh _ YqL t en _ Ne Sites Ct Rs eq_refl);lia.
Qed.
End Qckt.

Module QbPi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb7 QG Qdm Qb2 QQ Qaj QJ QN QT Qab Qac QU Qai Qan QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QaDs.
Import Qa4r Qlz QUZ Qckt.
 
Theorem Ycgf input ctxt s0 k b sys lower bo arr pl rows n bs cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YaW b ->Ya b(strlit "pl")pl ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
Yyx Yk9 b sys ->
lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
YbO b bo arr pl rows n bs cell ->
w2n YF<=w2n cell ->w2n cell+8<=w2n bs ->
reached YaW b(Yh guestFn_process_unchecked_system_transaction)sys /\
Yl sys=Yl b /\Y6h sys bo arr pl rows n bs cell.
Proof.
intros D start At Pl Sys Frame Cut U P Prior Sp End.
destruct(YiMd input ctxt s0 k sys lower D Sys Cut U P)
as(b2 & first & bo2 & arr2 & pl2 & rows2 & n2 & bs2 & At2 & Body & Same & Which & J & W & Index & SIndex & Pairs &
hp & directory & parts & keybuf & SView & Dir & Floor & Range & Key & Views & Block & Buffer & KeyReg & Cell).
pose proof(YfZ start b2 b(evaluate_decls_functions _ guestAst s0 D)At2 At)as ->.
destruct Prior as(Payload & (idx & Journal) & _ & h & d & ps & rs & zs & kb & lo & _ & _ & _ & _ & _ & KeyEnd & _).
pose proof Payload as(Bs & _ & _ & _ & _ & Row & Count).
destruct W as(Pl2 & Bs2 & _ & _ & _ & _ & Row2 & Count2).
unfold Ya in Pl,Pl2;rewrite Pl in Pl2;injection Pl2 as Epl;subst pl2.
rewrite Bs in Bs2;injection Bs2 as Eb;subst bs2.
rewrite Row in Row2;injection Row2 as Er;subst rows2.
rewrite Count in Count2;injection Count2 as En;subst n2.
pose proof J as(h2 & k2 & l2 & owner2 & tab2 & _ & _ & _ & _ & _ & _ & _ & _ & (N2 & _ & _ & Fields2) & _).
pose proof Journal as(h1 & k1 & l1 & owner1 & tab1 & _ & _ & _ & _ & _ & _ & _ & _ & (N1 & _ & _ & Fields1) & _).
change(FLOOKUP(globals(Yl first))(strlit "bo")=Some(ValWord bo2))in N2.
rewrite Same in N2;change(FLOOKUP(globals b)(strlit "bo")=Some(ValWord bo2))in N2.
rewrite N1 in N2;injection N2 as Ebo;subst bo2.
destruct(Fields2 56 arr2 ltac:(now left))as(_ & _ & A2).
destruct(Fields1 56 arr ltac:(now left))as(_ & _ & A1).
change(Yj(Yl first)bo 56=Word arr2)in A2;rewrite Same in A2.
change(Yj b bo 56=Word arr2)in A2;rewrite A1 in A2;injection A2 as Ea;subst arr2.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct Which as[<-|Later];[|exfalso;exact(Yef7 b first sys(path_mapped _ _ _ _ M At)Frame Body Later)].
split;[exact Body|split;[exact Same|]].
split.
- change(YazS(Yl first)pl rows n bs);rewrite Same;exact Payload.
- split;[exists(n2w 0);exact J|split;[exact Index|]].
exists hp,directory,parts,(fun _=>False),(fun _ _ _ _=>False),keybuf,(w2n arr+128).
split;[exact Dir|split;[exact Views|split;[exact Floor|split;[lia|split;[exact Key|]]]]].
exact(conj KeyEnd(conj Block(conj(Cell cell Sp End)(conj Buffer(conj KeyReg(conj SIndex(conj SView Pairs))))))).
Qed.
End QbPi.

Module Qcvq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import lemmas.
Import extra.
Import QfP QaB Qig QaWT Qci QcJ Qb0 QT Qah Qa2 QU QaKv QbH Qau Qg9 Qgs Qan QdK Qbu Qaj QaKw QaUt QgN QaN Qa9u QbGh QiM Qa0 QbY Qd5 QaZ Qbz QQ Qc2 Qab Qai QJ QbCq QaTF Qag QaS Qg8 Qcv QN QG Qc0 QeY Qam Qgq Qb2K QdZ QbCo Qav Q6N Qaw Qae QhD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem world_versioned_input_spans input ctxt s0 k t lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->
reached QG.entry_call start YtF t ->
Y7 t /\exists si pl hdr,FLOOKUP(globals t)(strlit "bs")=Some(ValWord hdr) /\Ya t(strlit "si")si /\w2n YF<=w2n si /\w2n si+96<=w2n pl /\memory t si=Word pl /\YaG(w2n hdr)(globals t) /\YaX0 t pl /\YJI t pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Qau.Yad _ _ _ D)as Base.
destruct(Ye9 _ _ _ _ _ _(proj1 allocated_hash_route)(proj1 M)Root)as(s & At & Path);pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(To:reached Yqq s YtF t).
{ destruct Path as(q1 & t1 & _ & E1 & q2 & t2 & _ & E2 & q3 & t3 & _ & E3 & q4 & t4 & _ & E4 & q5 & t5 & _ & E5 & Eq & Final);subst.
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|exact E3]|exact E4]|exact E5]. }
destruct(YdAH input ctxt s0 k s lower D Prior Saved ltac:(pose proof(YaH _ _ _ _ To);lia)At)
as(si & pl & hdr & Block & Input & Front & Gap & Obj & (floor & Ptr & Low & Cap) & Rows).
destruct(hash_payload_world input ctxt s0 k s lower D Prior Saved ltac:(pose proof(YaH _ _ _ _ To);lia)At)
as(ptr & val & _ & _ & Inp & _ & _ & Obj0 & World).
unfold Ya in Inp;rewrite Input in Inp;injection Inp as <-.
rewrite Obj in Obj0;injection Obj0 as <-.
destruct(Yb0l start s lower M Base Prior Saved At ltac:(pose proof(YaH _ _ _ _ To);lia))as(hp & fp & sp & P & O).
rewrite(proj1 P)in Ptr;injection Ptr as <-.
pose proof(Yb0m start s M Base At)as Scratch.
destruct allocated_hash_route as(U & Slot & Check & Pure).
pose proof(Yre _ _ _ _(strlit "si")s t U eq_refl(proj1 Ms)Path)as Si.
destruct Path as(q & b & [= <-] & Al & q2 & u & [= <-] & Ha & Steps).
destruct(YoS[seq_second;binding_tail;seq_second;seq_second]YapI _ _ _ _ _ YtF s b U(proj1 Ms)Al)
as(pc & ls & rt & ret & mid & (vs & Args & L & _) & Run & ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as <-;rewrite(proj1 Ms)in L.
destruct(YAB _ _ _ _(dec_clock s)mid hp fp sp ret(proj1 Ms)P O L Run)as(-> & Fit & Pm & Om & Mem).
lazymatch type of Ha with child_run _ ?en _ _=>set(b:=en)in * end.
assert(Hash:evaluate(discard "header_hash"[loc "hdr";loc "bh"],b)=(None,u))by(inversion Ha;subst;assumption).
assert(Mb:mapped b)by(exact(YP _(set_locals ls(dec_clock s))_ _ Run Ms)).
assert(Sc:YbY b Yc3 Yc2 YF).
{ destruct Scratch as(S & Pa & Rest);split;[|split;[|exact Rest]];change(globals b)with(globals mid);
[rewrite(Qa2.Ybw(strlit "keccak_st")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals ls(dec_clock s))mid _(proj1 Ms)Run);exact S |rewrite(Qa2.Ybw(strlit "keccak_pad")2(strlit "alloc")ltac:(vm_compute;reflexivity)_ _ _ _ L(set_locals ls(dec_clock s))mid _(proj1 Ms)Run);exact Pa]. }
assert(Bh:Ya b(strlit "bh")hp)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(next:=Yaa hp(n2w 32))in *;change(w2n hp+32<=w2n next)in Fit.
destruct(YbHI b u(loc "hdr")(loc "bh")next fp sp Yc3 Yc2 YF hp Mb Pm Om Sc Bh ltac:(pose proof(w2n_lt next);lia)Hash)as(Pu & Su & W).
assert(Tail:unique_route[binding_tail;seq_second;seq_second]YapI Ybps YtF)by(exact(proj2(proj2 U))).
pose proof(YP _ _ _ _ Hash Mb)as Mu.
destruct(YfW _ _ _ _ _(YxG _ _ _ _ _ _ _ Tail Check(proj1 Mu)Steps))as(end_ & Prefix & Mg).
assert(Same:Yx t=Yx u)by(rewrite <-Mg;exact(Yf6 _ Ybmr _ Pure u end_ _(proj1 Mu)Prefix)).
pose proof(f_equal fst Same)as Mt;pose proof(f_equal snd Same)as Gt;change(memory t=memory u)in Mt;change(globals t=globals u)in Gt.
assert(Keep:forall a,w2n YF<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a)by(intros a A B;rewrite Mt,W by lia;change(memory mid a=memory s a);rewrite Mem;reflexivity).
split;[exists next,fp,sp;split;[unfold YaL;rewrite Gt;exact Pu|exact Om]|].
exists si,pl,hdr;split;[rewrite(proj2(Yam _ _(proj1 QeY.block_pointer_after_init)Yqq _ _ _(proj1 Ms)eq_refl To));exact Block|].
split;[unfold Ya;rewrite Si;exact Input|split;[exact Front|split;[exact Gap|split]]].
- rewrite Keep;[exact Obj|exact Front|pose proof(proj1 Rows);lia].
- split;[exists next;rewrite Gt;split;[exact(proj1 Pu)|split;[lia|exact(proj1(proj2 Om))]]|].
split;[destruct World as(wp & Wp & Wb);exists wp;rewrite(proj2(Yam _ _(proj1 ws_pointer_after_init)Yqq _ _ _(proj1 Ms)eq_refl To));auto|].
apply(YWY s t pl hdr hdr Rows(N.le_refl _));intros;apply Keep;lia.
Qed.


Theorem world_validation_input_spans input ctxt s0 k s lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock s ->
reached QG.entry_call start YnQ s ->
Y7 s /\exists si pl hdr,FLOOKUP(globals s)(strlit "bs")=Some(ValWord hdr) /\Ya s(strlit "si")si /\w2n YF<=w2n si /\w2n si+96<=w2n pl /\memory s si=Word pl /\YaG(w2n hdr)(globals s) /\YaX0 s pl /\YJI s pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct count_validation_path as(_ & U & Slot & Spine & Pure).
destruct(Ye9 _ _ _ _ _ _ U(proj1 M)Root)as(b & V & Steps);pose proof(path_mapped _ _ _ _ M V)as Mb.
assert(To:reached YtF b YnQ s).
{ destruct Steps as(q1 & t1 & _ & E1 & q2 & t2 & _ & E2 & q3 & t3 & _ & E3 & q4 & t4 & _ & E4 & Eq & Final);subst.
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|exact E3]|exact E4]. }
destruct(world_versioned_input_spans input ctxt s0 k b lower D Prior Saved ltac:(pose proof(YaH _ _ _ _ To);lia)V)
as((hp & fp & sp & Ptr & Order) & si & pl & hdr & Block & Input & Front & Gap & Obj & (floor & Hp & Low & High) & World & Rows).
rewrite(proj1 Ptr)in Hp;injection Hp as <-.
pose proof(Yre _ _ _ _(strlit "si")b s U eq_refl(proj1 Mb)Steps)as Si.
destruct Steps as(q & c & [= <-] & Bound & Rest).
destruct(YoS[seq_second;seq_second;seq_second] (Ylj "validate_header")_ _ _ _ _ YnQ b c U(proj1 Mb)Bound)as(pc & ls & rt & rv & mid & (vs & Args & Look & _) & Run & ->).
assert(Fn:FLOOKUP Yi(strlit "is_valid_versioned_hashes")=Some([(strlit "si",One)],(Yh guestFn_is_valid_versioned_hashes,One)))by(vm_compute;reflexivity).
pose proof(Yai b _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Init:Ya7r entry entry hp fp sp)by(split;[exact Mb|exists hp;split;[exact Ptr|split;[exact Order|split;[lia|intros;reflexivity]]]]).
destruct(Ycdw entry entry mid hp fp sp _ Init Run Logic.I)as(_ & fin & Pf & Ofn & Gr & Cells).
lazymatch type of Rest with follows_route _ _ ?cont _ _=>set(c:=cont)in * end.
assert(Mc:mapped c)by(exact(YP _(set_locals ls(dec_clock b))_ _ Run Mb)).
assert(Tail:unique_route[seq_second;seq_second;seq_second] (Ylj "validate_header")YbAT YnQ)by(exact(proj2 U)).
destruct(YfW _ _ _ _ _(YxG _ _ _ _ _ _ _ Tail Spine(proj1 Mc)Rest))as(last & Prefix & Mg).
assert(Same:Yx s=Yx mid)by(rewrite <-Mg;exact(Yf6 no_reads YgZ _ Pure c last _(proj1 Mc)Prefix)).
pose proof(f_equal fst Same)as Mem;pose proof(f_equal snd Same)as Gl;change(memory s=memory mid)in Mem;change(globals s=globals mid)in Gl.
split;[exists fin,fp,sp;split;[unfold YaL;rewrite Gl;exact Pf|exact Ofn]|].
exists si,pl,hdr;split;[rewrite(proj2(Yam _ _(proj1 QeY.block_pointer_after_init)YtF _ _ _(proj1 Mb)eq_refl To));exact Block|].
split;[unfold Ya;rewrite Si;exact Input|split;[exact Front|split;[exact Gap|split]]].
- rewrite Mem,Cells;[exact Obj|pose proof(proj1 Rows);lia].
- split;[exists fin;rewrite Gl;split;[exact(proj1 Pf)|split;[lia|exact(proj1(proj2 Ofn))]]|].
split;[destruct World as(wp & Wp & Wb);exists wp;rewrite(proj2(Yam _ _(proj1 ws_pointer_after_init)YtF _ _ _(proj1 Mb)eq_refl To));auto|].
apply(YWY b s pl hdr hdr Rows(N.le_refl _));intros;rewrite Mem;apply Cells;lia.
Qed.


Theorem world_environment_input_spans input ctxt s0 k out lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock out ->
reached QG.entry_call start Yo0 out ->
exists si pl hdr,FLOOKUP(globals out)(strlit "bs")=Some(ValWord hdr) /\Ya9 start pl /\Ya out(strlit "si")si /\w2n YF<=w2n si /\w2n si+96<=w2n pl /\memory out si=Word pl /\YaG(w2n hdr)(globals out) /\YaX0 out pl /\YJI out pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(proj1 count_validation_path)as U.
destruct(Ye9 _ _ _ _ _ _ U(proj1 M)Root)as(s & Visit & q & t & [= <-] & Edge & _ & <-).
assert(Next:reached YnQ s Yo0 t)by(eapply reached_child;[apply reached_root|exact Edge]).
destruct(world_validation_input_spans input ctxt s0 k s lower D Prior Saved ltac:(pose proof(YaH _ _ _ _ Next);lia)Visit)
as((hp & fp & sp & P & O) & si & pl & hdr & Block & Si & Front & Gap & Obj & (floor & Ptr & Low & High) & World & Rows).
rewrite(proj1 P)in Ptr;injection Ptr as <-.
destruct(Ya7M start s YnQ M(Yad _ _ _ D) (YGk _ _ D)eq_refl Visit)as(ws & HpW & W).
pose proof(YcEU input ctxt s0 k s si D Visit Si ws HpW)as Dig.
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(YaVZ start s M(Yad _ _ _ D)Visit)as Sc.
assert(Normal:evaluate(YK1,s)=(None,t))by(inversion Edge;subst;assumption).
destruct(YbI _ _ _ _ _ Normal Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "validate_header")=Some([(strlit "parent",One);(strlit "h",One)],(Yxo,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
assert(At:reached QG.entry_call start Yxo en).
{ eapply reached_child;[eapply reached_child;[exact Visit|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(YkY _ _ _ _ Normal)]]. }
pose proof(YaSw start en ws M At W)as Writes.
destruct(Ybke en mid hdr ws hp fp sp rv Ms P O Low Sc Writes Body)as(Floor & Keep).
exists si,pl,hdr;split;[rewrite(proj2(Yam _ _(proj1 QeY.block_pointer_after_init)YnQ _ _ _(proj1 Ms)eq_refl Next));exact Block|].
split;[exact(Yd3Q input ctxt s0 k s si pl D Visit Si Gap)|].
split;[exact Si|split;[exact Front|split;[exact Gap|split]]].
- change(memory mid si=Word pl);rewrite Keep;[exact Obj|lia|lia|pose proof(proj1 Rows);lia].
- split;[exact Floor|];split;[destruct World as(wp & Wp & Wb);exists wp;rewrite(proj2(Yam _ _(proj1 ws_pointer_after_init)YnQ _ _ _(proj1 Ms)eq_refl Next));auto|].
apply(YWY s _ pl hdr hdr Rows(N.le_refl _));intros;apply Keep;lia.
Qed.


Theorem world_execute_suffix_spans input ctxt s0 k t lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->
reached QG.entry_call start Yzu t ->
exists si pl hdr,FLOOKUP(globals t)(strlit "bs")=Some(ValWord hdr) /\Ya9 start pl /\Ya t(strlit "si")si /\w2n YF<=w2n si /\w2n si+96<=w2n pl /\memory t si=Word pl /\YaG(w2n hdr)(globals t) /\YaX0 t pl /\YJI t pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct execute_from_setup as(_ & U & Ch & SlotCheck).
destruct(Ye9 _ _ _ _ _ _ U(proj1 M)Root)as(s & Site & Path).
pose proof(Yd3 _ _ _ _ _ Path)as At.
destruct(world_environment_input_spans input ctxt s0 k s lower D Prior Saved ltac:(pose proof(YaH _ _ _ _ At);lia)Site)as(si & pl & hdr & Block & Nibble & Si & Front & Gap & Obj & (floor & Ptr & Low & High) & World & Rows).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YaG2 start s lower M(Yad _ _ _ D)Prior Saved Site ltac:(pose proof(YaH _ _ _ _ At);lia))as(hp & fp & sp & P & O).
rewrite(proj1 P)in Ptr;injection Ptr as <-.
destruct(YfW _ _ _ _ _(YxG _ _ _ _ _ _ _ U Ch(proj1 Ms)Path))as(last & Run & Mg). assert(SiT:FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si")).
{ change(follows_route(seq_second::seq_second::Y0E)Yo0 s Yzu t)in Path.
destruct Path as(q & i & [= <-] & Sk & b & j & [= <-] & Al & Rest0).
assert(Sk':evaluate(panLang.Skip,s)=(None,i))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Sk';injection Sk' as <-.
assert(Alloc:evaluate(YafQ,s)=(None,j))by(inversion Al;subst;assumption).
assert(U':unique_route Y0E(Ylj "execute_block")Yall Yzu)by(exact(proj2(proj2 U))).
rewrite(Yre _ _ _ _ _ _ _ U' SlotCheck(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 Ms))Rest0),(Yam5 _ _ _ _ _ Alloc);reflexivity. }

assert(Keep:forall a,w2n a+8<=w2n hdr ->memory t a=memory s a)by(intros a Size;rewrite <-(f_equal fst Mg:memory last=memory t);apply(YaMq s last hp fp sp Ms P O Run);lia).
exists si,pl,hdr;split;[rewrite(proj2(Yam _ _(proj1 QeY.block_pointer_after_init)Yo0 _ _ _(proj1 Ms)eq_refl At));exact Block|].
split;[exact Nibble|].
split;[unfold Ya;rewrite SiT;exact Si|split;[exact Front|split;[exact Gap|split]]].
- rewrite Keep;[exact Obj|pose proof(proj1 Rows);lia].
- split.
+ rewrite <-(f_equal snd Mg:globals last=globals t);refine(Yp8 _(Ytr _)_(YaHI _) (before_mark(Ylj "execute_block")Yo0)_ s last None Ms _ Run Logic.I);[vm_compute;reflexivity|exists hp;exact(conj(proj1 P)(conj Low High))].
+ split;[destruct World as(wp & Wp & Wb);exists wp;rewrite(proj2(Yam _ _(proj1 ws_pointer_after_init)Yo0 _ _ _(proj1 Ms)eq_refl At));auto|].
apply(YWY s t pl hdr hdr Rows(N.le_refl _));intros;apply Keep;lia.
Qed.


Theorem world_block_entry_spans input ctxt s0 k en lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock en ->
reached QG.entry_call start Yjd en ->
exists si pl hdr,FLOOKUP(globals en)(strlit "bs")=Some(ValWord hdr) /\Ya9 start pl /\Ya en(strlit "si")si /\w2n YF<=w2n si /\w2n si+96<=w2n pl /\memory en si=Word pl /\YaG(w2n hdr)(globals en) /\YaX0 en pl /\YJI en pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(ProofBatch0075.Qa9u.timed_execute_caller start en M Root)as(c & Call & Time & G & Mem & _ & S).
destruct(Ye9 _ _ _ _ start c(proj1 execute_from_setup) (proj1 M)Call)as(z & Z & q & y & [= <-] & Edge & _ & ->).
assert(Eq:z=c)by(inversion Edge;subst;reflexivity);subst z.
destruct(world_execute_suffix_spans input ctxt s0 k c lower D Prior Saved ltac:(lia)Z)as(si & pl & hdr & Block & Nibble & Si & Front & Gap & Obj & Cap & World & Rows).
exists si,pl,hdr;split;[rewrite G;exact Block|].
split;[exact Nibble|].
split;[unfold Ya;rewrite S;exact Si|split;[exact Front|split;[exact Gap|split;[rewrite Mem;exact Obj|split;[rewrite G;exact Cap|]]]]].
split;[unfold YaX0;rewrite G;exact World|].
apply(YWY c en pl hdr hdr Rows(N.le_refl _));intros;rewrite Mem;reflexivity.
Qed.
End Qcvq.

Module QcbD.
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
Import Qig Qcvq QaWT QEd QaGT Qb2 QcJ QbR Qb0 QY Qah QU QbH Qaj QaN QaZ QQ Qab Qai QdB Qahh Qaf QJ QN QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Local Opaque guestAst evaluate_decls.
Import extra.
Theorem output_payload_world input ctxt s0 k lower out pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yaq out ->lower<=clock out ->Ya out(strlit "pl")pl ->YaX0 out pl.
Proof.
intros D start U P Root Cut Pl.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(Ye9 _ _ _ _ _ _(proj1 count_read_path) (proj1 M)Root)as(en & Entry & a & u & [= <-] & E1 & b & v & [= <-] & E2 & _ & <-).
assert(Path:reached Yjd en Yaq v)by(eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]).
destruct(world_block_entry_spans input ctxt s0 k en lower D U P ltac:(pose proof(YaH _ _ _ _ Path);lia)Entry)as(si & p & bs & _ & _ & Si & Sponge & Gap & Obj & _ & World & _).
inversion E1;subst;inversion E2;subst.
lazymatch goal with V:eval en _=Some ?x|-_=>destruct(Yhm _ _ _ V)as(w & ->);destruct(YJV en(strlit "si")0 w V)as(ptr & B & W);unfold Ya in B;rewrite Si in B;injection B as <-;unfold Yj in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as <- end.
unfold Ya in Pl;cbn[set_var set_locals locals]in Pl;rewrite !FLOOKUP_UPDATE in Pl;injection Pl as <-.
exact World.
Qed.
Local Opaque evaluate Yi guestAst.

Theorem beacon_payload_world input ctxt s0 k b lower pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start YaW b ->lower<=clock b ->Ya b(strlit "pl")pl ->YaX0 b pl.
Proof.
intros D start U P At Cut Pl.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct beacon_payload_route as(Route & Slot).
destruct(Ye9 _ _ _ _ start b Route(proj1 M)At)as(out & Visit & Path).
pose proof(YLz _ _ _ _ _ _ _ Route Slot(proj1(path_mapped _ _ _ _ M Visit))Path)as Keep.
assert(T:lower<=clock out)by(pose proof(YaH _ _ _ _(Yd3 _ _ _ _ _ Path));lia).
assert(L:Ya out(strlit "pl")pl)by(unfold Ya in *;rewrite <-Keep;exact Pl).
destruct(output_payload_world input ctxt s0 k lower out pl D U P Visit T L)as(ws & W & End).
exists ws;rewrite(proj2(Yam _ _(proj1 ws_pointer_after_init)Yaq out _ _(proj1(path_mapped _ _ _ _ M Visit))eq_refl(Yd3 _ _ _ _ _ Path))).
exact(conj W End).
Qed.

Lemma beacon_world_floor input ctxt s0 k b lower pl p s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start YaW b ->lower<=clock b ->Ya b(strlit "pl")pl ->
reached YaW b p s ->YaX0 s pl.
Proof.
intros D start U P At Cut Pl Path.
destruct(beacon_payload_world input ctxt s0 k b lower pl D U P At Cut Pl)as(ws & W & End).
pose proof(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ _ At)as C.
exists ws;rewrite(proj2(Yam _ _(proj1 ws_pointer_after_init)YaW b p s C eq_refl Path)).
exact(conj W End).
Qed.
End QcbD.

Module QcJU.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QDj QXH QaeS QWp QSD QbYD QKJ QaEJ QaEf Qbcd Qvg Q8y Qa4m Qas QT Qfq Qb8 Qan Qap QaE QbQ QCD QWz QaD QbK QaV Q4k Qbr Qkl QaM QQ QbZ QjR Qa6 Qab Qai QcO QoB QJ QaW Qac Qag QkZ Qaa QN QG Qaz Qj3 Qaw Qa7.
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

Local Abbreviation Tables:=(YjB bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).

Local Abbreviation Live:=(YeQ s bs pl rows n bo arr tx log buf address msg fence first lo).

Lemma Ykoq input ctxt s0 k sys lower h t f0 r ev rec kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->
w2n(YE bs)+64<=w2n log ->
Yah bs tx ->
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
Yl h=Yl s ->
evaluate(Yh f0,h)=(r,t) ->Yaf r ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yab s ev ->Y7 s ->mapped s ->
YG ev ->w2n rec+104<=w2n ev ->Qb8.Yaw s ev rec ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yjt s bs pl rows n bo arr tx log builder msg fence first ev ->
Tables s ->
let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in
(forall pre en mid,evaluate(YdN(Yh f0),h)=(None,pre) ->
Yx pre=Yx en ->reached(Yh f0)h Ybm en ->
YlW en ->evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->
Live ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->(exists v,r=Some(panSem.Return v)) ->Yl t=Yl mid ->Layout mid) ->
Layout t /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Yce t).
Proof.
intros D start main Sys Hit U P Time Sponge KeyGap Order Kind H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Layout Push.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Mx).
pose proof(Ycz s ev rec St)as Lo.
pose proof(Yb7x s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h)as PrefixRule.
assert(Prefix:forall pre result,evaluate(YdN(Yh f0),h)=(result,pre) ->YaU result ->
Live ev rec(ev+n2w 112)%w pre /\record_words s pre rec /\Layout pre).
{ intros pre result Run Fl;exact(PrefixRule pre f0 result ev rec kb D Sys Hit U P Time Sponge KeyGap Order Kind H Run Fl Before After Buf Arena Mx Fr Gap St LayoutS Init Seed). }
assert(Reject:forall pre,Live ev rec(ev+n2w 112)%w pre ->Layout pre ->Yrj pre t ev ->
Layout t /\Yce t).
{ intros pre((Watch & _) & _)L Tail.
destruct(YjR s ev rec 112 Fr Gap St eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Cls:Yel ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply Ydg in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
assert(Away:forall i,List.In i Yjf ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply Ydg in Eq;cbn[Yjf List.In]in I;change(dimword 64)with 18446744073709551616 in *;lia. }
destruct(Tail s bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_ & (Stack & _) & _) & Path).
split;[exact(YWA start pre t bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Path L)|].
exists ev,rec;auto. }
assert(Args:exists op,(op=244 \/op=250) /\fst(Yj9(Yh f0))=fst(Yj9(YnY op)))
by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct Args as(op & Op & Args).
assert(Cut:prefix_target Yhe[] (Yh f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yj9(Yh f0)))QCD.after_started))
by(destruct Kind as[->| ->];reflexivity).
pose proof(YaN _ _ _ _ Hit)as T;rewrite Exec in T;cbn[snd]in T.
destruct r as[[| | | |value|tag exn|evt]|];try contradiction.
- split;[|intros;discriminate].
destruct(Yafs op _ h t value Op Args Cut Mh Exec)as(pre & en & mid & flag & post & fin & Run & Data & R & E & Q & One & Fp & Mp & Tail & Exit).
destruct(Prefix pre None Run I)as(LiveP & Record & L).
destruct(classic(flag=ValWord(n2w 1)))as[Yes|No].
{ apply(YiR start mid t bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(One Yes)).
subst flag;exact(Push pre en mid Run Data R Q E LiveP Record L(ex_intro _ _ eq_refl) (One eq_refl)). }
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit R))as ReachG.
destruct(YeD input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty & Empty).
assert(A:YD en ev)by(unfold YD;rewrite <-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveP))))))).
pose proof(YaoH en mid ev empty flag(proj1(path_mapped _ _ _ _ Mh R))A Empty E No)as Depth.
exact(proj1(Reject pre LiveP L(YaY2 h pre en mid post fin t f0 ev flag value Mh Run Data R Depth Fp Mp Tail Exit))).
- change(tag=strlit "EvmErr")in Flow;subst tag.
enough(Ok:Layout t /\Yce t)by exact(conj(proj1 Ok)(fun _ _=>proj2 Ok)).
destruct(Yacn op _ h t exn Op Args Cut Mh Exec)as[Early|(pre & en & mid & Run & Data & R & Q & E & F)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP & _ & L);exact(Reject t LiveP L(YWC t ev)). }
destruct(Prefix pre None Run I)as(LiveP & Record & L).
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit R))as ReachG.
destruct(YeD input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty & Empty).
assert(A:YD en ev)by(unfold YD;rewrite <-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveP))))))).
pose proof(Ya4 _ _ _ _ _ _ _ _ R Exec E)as Le.
pose proof(evaluate_clock _ _ _ _ E)as Le'.
pose proof(YvP input ctxt s0 k lower en D U P ReachG ltac:(lia))as Ga.
exact(Reject pre LiveP L(Ybar h pre en mid t f0 ev exn Mh Run Data R A(ex_intro _ empty Empty)Ga E F)).
Qed.
End Loss.
End QcJU.

Module QcJV.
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
Import QaA QcH QaNt QvN Qvg QDP Qas Qqa QaD Qj8 Qnq QdL QlC Qbf QN Qaq Qad Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import ListNotations.

Lemma YlRW {F}(start x z:state 64 F)hp stop bs pl rows n bo arr tx log buf address msg fence first lo kb:
let builder:=BuilderKeyBuffer buf in
Yo x hp ->Yo z stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->
memaddrs z=memaddrs x ->be z=be x ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ws";strlit "bs";strlit "ts"] ->
FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
(forall ws item,YaA x ws item ->forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a) ->
storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros builder P T Al Span D B0 Keys Before After Keep
(ws & item & items & Work & PW & Placed & Loc & Cache & Gap & Rows).
pose proof(Keep ws item(proj1 Cache))as Mem.
destruct(YkR x ws bs item(proj1 Cache)Placed)as(Wlo & Floor).
pose proof Cache as(_ & _ & _ & p & old & fresh & warm & Lay & _).
pose proof(Yc7 x hp p P(proj1 Lay))as E;subst p.
pose proof Lay as(_ & _ & _ & BT & TF & FM & Top & FH & _).
assert(Bs:FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals x)(strlit "bs"))by(apply Keys;cbn;tauto).
assert(Ts:FLOOKUP(globals z)(strlit "ts")=FLOOKUP(globals x)(strlit "ts"))by(apply Keys;cbn;tauto).
exists ws,item,items;refine(conj Work(conj PW(conj _(conj Loc(conj _(conj Gap _)))))).
- apply(YgX x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros q Low End;apply Mem;lia.
- pose proof Cache as((h & H & _ & _ & Base & Ready) & Clear & Buf & _).
pose proof(Yc7 x hp h P H)as E;subst h.
split.
+ exists stop;refine(conj T(conj Al(conj(proj2 Span)(conj Base _)))).
refine(Yh4 x z hp stop ws item Ready(proj1 Span) (Keys(strlit "ws")ltac:(cbn;tauto))D B0 _).
intros b len a R C.
destruct(Ykw x hp ws item Base Ready b len R)as(_ & _ & End).
unfold YA in C.
apply Mem;[|lia].
destruct R as[(-> & _)|Seg];[lia|].
destruct Ready as(_ & _ & _ & Fit & Re).
pose proof(Ytb x hp item Re b len Seg);lia.
+ refine(conj Clear(conj Buf _)).
destruct Cache as(_ & _ & _ & q & o & f & w & L & Sep).
pose proof(Yc7 x hp q P(proj1 L))as E;subst q.
exists stop,o,f,w;split;[|exact Sep].
refine(Yqk x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop o f w L T Al Span Bs Ts D B0 _).
intros a A;apply Mem;[pose proof(YHe x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A);lia|exact(Ysq x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A)].
- pose proof Rows as(prior & (rn & _ & _ & _ & _ & _ & _ & Ext & _) & _).
refine(YbZz x z bs pl rows n bo arr tx first log _ address builder msg fence first lo hp old fresh warm items
Rows Lay After D B0 _ Bs Ts _(ex_intro _ stop(conj T(conj Al Span)))).
+ intros k I;apply Keys;cbn in I|-*;tauto.
+ pose proof(proj1(Ext hp old fresh warm Lay))as Gr.
intros a[[B|[Tx|[M|(r & b & len & I & Seg & Cell)]]]|J];apply Mem;
try solve[unfold YA in *;lia].
all:destruct(proj1(proj1 Gr r I))as(Base & Width & Wide & Rep);
destruct(Ycu x hp _ _ _ _ Rep Base Wide b len Seg)as(Lb & _ & End);
assert(Early:YR bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))
by(left;left;right;right;right;right;right;split;reflexivity);
pose proof(proj2(proj1 Gr r I)_ _ _ _ Early Seg)as Away;
unfold YA in Cell;unfold YS in Away;change(w2n(n2w 88:word 64))with 88 in Away;lia.
Qed.
End QcJV.

Module Qc3F.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import Qqx Qbib QauF Qbxc QiF QcJU QaQ Qbp.
Import Qma QaVm QaG0 QaVl QbpR Qug QbpA Q5W Qpx QWp QblF Qbgj QbPd QbKo Qbgk QbX7 QbrL Q4v QbDg QKJ Q8M QaIP Q8N Qave Qcbn QUK Qvg Q8y QbjT QaRc QbYz QaIQ QaMZ QdA Qas QY QT Qb8 Qan QaK Qa1 Qbg Qcc QaE Qgx Qaj QuH QaD Qpb Qbr Qkl QQ QbS Qab Qkv Qai QoB QJ Qac Qag QkZ QTj Qaa QN QG Qaz Qj3 Qeu Qaw.
Import Qbxb QcJV QbKn QbGW QbzH QXH Qf3 QcH QaW Qae Qad.
Import alignment.
Import Parameters.
Import QaDT QaSC.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YgKb op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
Yut start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YF<=w2n bs ->w2n(YE bs)+64<=w2n log ->(op=244 \/op=250) ->eval s Yan=Some(ValWord(n2w op)) ->
evaluate(Yz,s)=(None,t) ->w2n log+YH<=w2n tx ->
w2n bs+80<=w2n log ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
Yq4 msg tx s ->Yek bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
w2n YF<=w2n pl ->
(exists stop,Yo t stop /\aligned 3 stop /\w2n stop<=w2n Yy) ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_ & Fields) (_ & Marks & _)
Layout SP(stop & Hstop & Al & Lim).
destruct(YaaB start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf & Chain).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof Joint as Joint0;destruct Joint as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold YD in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof(Yfb input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.

pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Site))as Ms.
refine(YeEt start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb
Ms Before After ltac:(tauto)Fetch Call _).
intros h y r Hit Eq Run Flow End.
assert(Kind:Yaz op=guestFn_op_staticcall \/Yaz op=guestFn_op_delegatecall)
by(destruct Op as[->| ->];[right|left];reflexivity).
refine(Ykoq s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower h y(Yaz op)r ev rec kb D Root
(Yn _ _ _ _ _ _ Site Hit)U P Time Floor KeyGap Order Kind Eq Run Flow Before After Buf Arena Ms Fr Sep
(proj1 X)Layout(ex_intro _ aa(ex_intro _ ak L)) (conj Ix(conj Fields Marks))_).
intros pre en mid Prefix Data Reach Args Launch Live Record LayoutPre(value & Result)ReturnFrame.
pose proof(Yn _ _ _ _ _ _ Site Hit)as LocalHit.
pose proof(Yn _ _ _ _ _ _ Root LocalHit)as GlobalHit.
assert(Ok:YBW s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(YaWU input ctxt s0 k sys s s op lower
bs pl rows n bo arr tx log buf address msg fence first lo D Root Site U P Time Floor Order Arena Joint0).
apply(YaYW s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys
s op lower kb D Root Site U P Time Floor KeyGap After Order Layout).
apply(YaYX s bs pl rows n bo arr tx log buf address msg fence first lo start s op Ms Before After).
exact(YaYx s bs pl rows n bo arr tx log buf address msg fence first lo
start s op ev root stack rec tail l kb Before After M Buf Arena Ms eq_refl N X Layout
(ex_intro _ aa(ex_intro _ ak L))h(Yaz op)pre None Kind eq_refl GlobalHit Hit Eq Prefix I Missing). }
destruct Live as(((Pres & Stack & _ & Slot) & (_ & a & b & New) & (IxPre & OrderPre & Mark) & Msg & High) & _).
pose proof(Y6D s pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo
N X Hp Hi Ok High Record Slot)as Up.
pose proof(Yn _ _ _ _ _ _ GlobalHit Reach)as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.
pose proof(YaN _ _ _ _(Yn _ _ _ _ _ _ LocalHit Reach))as Le.
rewrite Launch in Le;cbn[snd]in Le.
pose proof(evaluate_clock _ _ _ _ Launch)as Le'.
pose proof(YvP input ctxt s0 k lower en D U P Here ltac:(lia))as Aen.
pose proof(Yei pre en ev rec(eq_sym Data)Stack)as St.
assert(Log:Yn5 en ev rec).
{ unfold Yn5,Yj;rewrite <-(f_equal fst Data:memory pre=memory en).
exact(YQE _ _ _ _ Up(YM9 _ _ _(proj1(proj1(proj2 X))))). }
pose proof(YaYF en mid ev rec(proj1 Men)Aen Fr Sep St Log Args Launch)as Push.
assert(Cs:YaK en ev rec tail).
{ exact(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St)))
(Yim pre en ev rec _(eq_sym(f_equal fst Data))
(Y4I s pre ev rec tail root stack Chain N Up)))). }
pose proof(YaTW en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push)as Entry.
pose proof(Ycw5 en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push Launch)as Keys.
pose proof LayoutPre as(w & q & items & _ & PW & _ & _ & Cache & _).
pose proof(proj1 Cache)as(top & Htop & _ & HighTop & _).
assert(He:Yo en top)by(unfold Yo;rewrite <-(f_equal snd Data:globals pre=globals en);exact Htop).
assert(Hz:Yo mid stop).
{ change(Yo(Yl mid)stop);rewrite <-ReturnFrame,<-(End value Result);exact Hstop. }
pose proof(Ybo6 en mid ev rec tail root stack top stop Men He HighTop Hz Entry)as Growth.
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0 & _ & B0 & _).
destruct(evaluate_invariants _ _ _ _ Launch)as(D1 & _ & B1 & _).
refine(YlRW start pre mid top stop bs pl rows n bo arr tx log buf address msg fence first lo kb
Htop Hz Al(conj Growth Lim)_ _ _ Before After _ LayoutPre).
- rewrite D1,D0,(proj2 Men);symmetry;exact(proj2(path_mapped _ _ _ _ M GlobalHit)).
- rewrite B1,B0;exact(reached_byte_order _ _ _ _ Reach).
- intros key I0;rewrite(f_equal snd Data:globals pre=globals en);exact(Keys key I0).
- intros ws item Live a0 Above Below.
destruct(live_cache_unique pre w q ws item(proj1 Cache)Live)as(-> & ->).
destruct Live as(_ & _ & _ & _ & _ & World & _).
rewrite(f_equal snd Data:globals pre=globals en)in World.
rewrite(f_equal fst Data:memory pre=memory en).
exact(Ycee input ctxt s0 k op h en mid ev rec tail root stack w top D GlobalHit Op Reach Entry World ltac:(lia)He HighTop a0 Above Below).
Qed.
End Qc3F.

Module Qc3G.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import QcH QjB QaG0 Qqx Qbxb Q8L Qh0 QauF QXH Qbxc Q5W QiF QbwM QvN Qbrz QWp QarQ QMx Qcvi QSD QbpC Qaw8 QayA Q4v QbTm QR1 QakG QblJ QaIP Q8u Qvg QaMZ Quw QDP Qas QT Qb8 Qan Qp7 QaK Qbg Qcc QaE Qgx QuH QaD Qpb Qbr Qkl QQ QaQ Qbp Qab Qai QJ QaW Qcn Qac Qag Qaa QN QdY QG Qaz Qj3 Qaw.
Import Qaht Q1H Qf3.
Import Qcjy QST.
Import QaDT QaSC.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YgAX op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
Yut start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YF<=w2n bs ->w2n(YE bs)+64<=w2n log ->(op=241 \/op=242) ->eval s Yan=Some(ValWord(n2w op)) ->
evaluate(Yz,s)=(None,t) ->w2n log+YH<=w2n tx ->
w2n bs+80<=w2n log ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
Yq4 msg tx s ->Yek bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
w2n YF<=w2n pl ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_ & Fields) (Target0 & Marks & _)
Layout Good SP.
destruct(YaaB start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf & Chain).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof Joint as Joint0;destruct Joint as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold YD in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & Hp & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof(Yfb input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.

pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Site))as Ms.
refine(YeEt start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb
Ms Before After ltac:(tauto)Fetch Call _).
intros h y r LocalHit H Run Fl End.

pose proof(Yn _ _ _ _ _ _ Site LocalHit)as Hit.
assert(Kind:Yaz op=guestFn_op_call \/Yaz op=guestFn_op_callcode)
by(destruct Op as[->| ->];[left|right];reflexivity).
pose proof(ex_intro _ aa(ex_intro _ ak L):
Yjt s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):YjB bs pl rows n bo arr tx log buf msg fence first s)as Seed.
pose proof(Target0 ev E)as Target.
refine(Yj4K s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower h y op r ev rec kb D Root Hit U P Time Floor KeyGap Order Op H Run Fl Before After Buf Arena Ms Fr Sep
(proj1 X)Layout Init Seed Target _).
intros pre u en mid value Exec(target & PaidPath)Eq Ret Reach Act Data Gen Out Addresses Live Keep LayoutPre.
pose proof(Yn _ _ _ _ _ _ Root Hit)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Mh.
assert(Eh:YD h ev)by(change(YD(Yl h)ev);rewrite H;exact E).
assert(Flow:YaU(@None(result 64)))by exact Logic.I.
pose proof(YMu s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(Yaz op)ev lower kb D Root Hit U P Time Floor KeyGap After Order Layout)as Safe.
assert(Ok:YBW s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(YaIG s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(Yaz op)ev lower kb D Root Hit U P Time Floor Order Before After Layout).
apply(YaQK s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys lower kb h op ev D Root Hit U P Time Floor Order Before After Layout Op Mh Eh H Arena Init Seed Target).
apply(YaJX s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h(Yaz op)ev lower kb D Root Hit U P Time Floor Order Before After Layout).
apply(YaI4 s bs pl rows n bo arr tx log buf address msg fence first lo
input ctxt s0 k sys h op ev lower D Root Hit U P Time Floor Order Op Mh H Arena Init Ix).
apply(YaJY s bs pl rows n bo arr tx log buf address msg fence first lo
h op ev Op H Arena Init Mh Before After Safe).
refine(YaCT s bs pl rows n bo arr tx log buf address msg fence first lo
start h pre _ None ev root stack rec tail l kb Kind Origin H Exec Flow Before After M Buf Arena Ms N X Layout Init Safe Seed _).
intros(_ & _ & GoodPre);exact(Missing GoodPre). }

destruct Live as(((Pres & Stack & _ & Slot) & (_ & a & b & New) & (IxPre & OrderPre & MarkPre) & Msg & High) & _).
pose proof(Y6D s pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo
N X Hp Hi Ok High Keep Slot)as Up.
pose proof(Yn _ _ _ _ _ _ Hit Reach)as AtEn.
pose proof(Yn _ _ _ _ _ _ Root AtEn)as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.

pose proof(N.le_trans _ _ _ Time(YaN _ _ _ _ AtEn))as Clock.
assert(Aen:Y7 en).
{ refine(YvP input ctxt s0 k lower en D U P Here _).
pose proof Clock as Low;rewrite Gen in Low;cbn[snd]in Low;pose proof(evaluate_clock _ _ _ _ Gen);lia. }
assert(Same:Yx en=Yx pre)by exact(eq_trans Data(eq_sym Eq)).
pose proof(Yei pre en ev rec Same Stack)as St.
pose proof(YQE _ _ _ _ Up(YM9 _ _ _(proj1(proj1(proj2 X)))))as Log.

assert(PreChain:YaK pre ev rec tail).
{ exact(conj(proj1(proj1 Stack))(conj(proj1(proj2(proj1 Stack)))
(Y4I s pre ev rec tail root stack Chain N Up))). }
destruct LayoutPre as(ws & item & labels & Work & PW & Placed & Loc & Prefix & Gap0 & Regions).
destruct(Y16 pre bs pl rows n bo arr tx log buf address msg fence first lo labels
Regions(proj1 IxPre)OrderPre MarkPre)as(Tables & Journal).
pose proof(YXZ s h pre ev bs pl rows n bo arr tx log buf msg fence first
Fr H Seed Target(conj Msg High)Pres)as Input.
assert(Rows:Yzd en).
{ refine(Y1b _ _ _ _ _ _ Exec Reach Eq Same Addresses _).
exact(YWw h pre u ev(Yaz op)target bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
Kind Mh Fr Eh PaidPath Tables Journal Input). }
pose proof(Ybw2 pre en mid ev rec tail root stack Men Aen Same Fr Sep Stack PreChain N Log Rows Gen)as Entry.
pose proof(evaluate_invariants _ _ _ _ Exec)as(Dp & _ & Bp & _).
pose proof(evaluate_invariants _ _ _ _ Gen)as(Dt & _ & Bt & _).
assert(De:memaddrs en=memaddrs pre)by(now rewrite Dp,(proj2 Men),(proj2 Mh)).
assert(Be:be en=be pre)by(rewrite Bp;exact(reached_byte_order _ _ _ _ Reach)).
pose proof(YYh h pre u en ev(Yaz op)target bs tx msg fence first
Kind Mh Fr Eh PaidPath Eq Addresses Input)as Keys.

pose proof(proj1 Prefix)as PreCache.
destruct(YkR pre ws bs item PreCache Placed)as(Bottom & Ceiling).
pose proof(Yqb pre en ws item PreCache Same De Be)as(hp1 & _ & _ & _ & BaseWs & Name & _).
assert(BaseLow:sourceBase<=w2n bs)by lia.
destruct(YeWR pre bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws sys
input ctxt s0 k lower en mid ev rec tail root stack D U P Root AtEn Bottom Ceiling
Work(proj1 Work)Name Same De Be Clock BaseLow Tables Journal Keys Entry Dt Bt)as(Ready & Band).
assert(PlacedMid:Yb7 mid ws bs).
{ apply(YgX pre mid ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
intros q Low Top;apply Band;lia. }
assert(Initial:YmK s pre bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ intros w q list0 P0 G0 F0 C0;exact(conj(proj1(proj2 Ok)list0 F0)(proj2(proj2 Ok)w q kb C0)). }
pose proof(Ybh7 pre en mid ev rec tail root stack Men Aen Same Fr Sep Stack PreChain N Log Rows Gen)as Opened.
pose proof(YePn pre bs pl rows n bo arr tx log s buf address lo kb msg fence first sys input ctxt s0 k lower en mid rec
D U P Root AtEn Before After SP Layout Initial Same De Be Clock BaseLow Tables Journal Keys Opened Dt Bt)as Last.
destruct(Y5n s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Good E)
as(w & q & list0 & P0 & G0 & F0 & C0).
destruct(Last w q list0 P0 G0 F0 C0)as(RowsMid & CacheMid).
destruct(live_cache_unique pre ws item w q PreCache(proj1(proj2(Initial w q list0 P0 G0 F0 C0))))as(-> & ->).
exists ws,item,list0;exact(conj Work(conj PW(conj PlacedMid(conj Loc(conj CacheMid(conj(proj1 G0)RowsMid)))))).
Qed.
End Qc3G.

Module Qc3H.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qqx Qbib QiF QEj Qtj Q84 Q4v QbYk Qvg Qas QT QR6 Qan QuV QcK QaK QaE QaD Qpb QQ QaQ Qai QJ Qaa QN QG Qaz QdZ.
Import QcO.
Import QaDT QaSC.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.
Theorem YdXX input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>YjE x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
Yut start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
w2n YF<=w2n pl ->Ya9 start pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
w2n(YE bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yan=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->
G s ->FLOOKUP(globals s)Yd2=Some(ValWord kb) ->
Yek bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
G t /\Yce t /\Live t /\storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start G builder Live main M Base U P Sys Path At Time AtHead(Ix & (child & r & a & b & Fr & Lo & Gap & St & L) & _)
Sponge Nib PL B After O BA Low KeyGap Early Fetch Call Before Key Target Layout.
destruct(YUL start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Sys Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof Layout as(ws & cache & items & Work & PW & Placed & Loc & Prefix & Sep & Rows).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold YD in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
assert(Align:YhM s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold YxD in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(Ybo s ev 32)A). }
destruct(YHp s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Target ev E))
as(cm & target & Ptr & Cell & SlotSafe & Account).
destruct(YcxI input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b ws kb cache items cm target D M Base Sys Site Time U P Sponge Nib(ex_intro _ driver Path) (or_intror Early)PL KeyGap After O BA Low
Fr Gap Align L Key(or_introl SlotSafe)Ptr Cell Account
Work PW Placed Loc Prefix Sep Rows Before Fetch Call)
as(Gt & StackT & RowsT & Pt & next & Ct & GapT & LocT & Carry).
split;[exact Gt|split;[exists ev,rec;auto|split]].
- destruct RowsT as(prior & (rn & State) & Bound);exists prior;split;[exists rn,items;exact State|exact Bound].
- exists ws,next,items;exact(conj Work(conj PW(conj Pt(conj LocT(conj Ct(conj GapT RowsT)))))).
Qed.
End Qc3H.

Module Qc3I.
Import Qlj.
Import Qcs Qdj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qqx QcaR Qbib QcaS QaeS QiF QEj Qtj Q84 Q4v QaH3 Qvg Qas QT QR6 Qan QuV QcK QaK QZ QaE QaD Qpb QQ QaQ Qai QJ Qaa QN QG Qaz QdZ.
Import QcO.
Import QaDT QaSC.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.
Theorem YdYD input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let Live:=fun x:state 64 HostMemory=>YjE x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
Yut start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
w2n YF<=w2n pl ->Ya9 start pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YH<=floor ->
w2n(YE bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yan=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->
G s ->FLOOKUP(globals s)Yd2=Some(ValWord kb) ->
w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->Yek bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
G t /\Yce t /\Live t /\storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start G builder Live main M Base U P Sys Path At Time AtHead(Ix & (child & r & a & b & Fr & Lo & Gap & St & L) & _)
Sponge Nib PL B After O BA Low KeyGap Early Fetch Call Before Key Older Above Packet Target Layout.
pose proof(YjS input ctxt s0 k sys driver head D Sys Path)as OriginHead.
destruct(YUL start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Sys Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof Layout as(ws & cache & items & Work & PW & Placed & Loc & Prefix & Sep & Rows).
pose proof(proj1(proj1 X))as(E & R & _).
pose proof St as(E' & R' & _).
unfold YD in E,E';rewrite E in E';injection E' as <-;rewrite R in R';injection R' as <-.
assert(Align:YhM s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold YxD in Copy;apply andb_true_iff in Copy as(A & _);apply N.eqb_eq in A.
eexists;exact(conj(Ybo s ev 32)A). }
destruct(YHp s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Target ev E))
as(cm & target & Ptr & Cell & SlotSafe & Account).
destruct(YjR s ev rec 112 Fr Gap(proj1 X)eq_refl)as(_ & _ & _ & Lev & _).
assert(Off112:YJz ev(ev+n2w 112)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
cbn[List.In]in I;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(proj2(proj2(proj1 Ix)))as Reads.
pose proof(proj1(proj2 Target))as Marks.
destruct(proj1 Target ev E)as(pm & addr & Ep & Ec & K & Place).
rewrite Ptr in Ep;injection Ep as <-;rewrite Cell in Ec;injection Ec as <-.
destruct K as[K0|K0].
- destruct(YcrD input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target ws cache items(ev+n2w 112)%w
D M Base Sys Site Time U P Sponge Nib OriginHead(ex_intro _ driver Path)Early PL KeyGap After O BA Low
Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0
Work PW Placed Loc Prefix Sep Rows Before Fetch Call Off112 ltac:(lia)Lev)
as(Gt & StackT & new & RowsT & Pt & next & Ct & GapT & LocT & Carry).
split;[exact Gt|split;[exists ev,rec;auto|split]].
+ destruct RowsT as(prior & (rn & State) & Bound);exists prior;split;[exists rn,new;exact State|exact Bound].
+ exists ws,next,new;exact(conj Work(conj PW(conj Pt(conj LocT(conj Ct(conj GapT RowsT)))))).
- destruct(YcjP input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target ws cache items(ev+n2w 112)%w
D M Base Sys Site Time U P Sponge Nib(ex_intro _ driver Path)Early PL KeyGap After O BA Low
Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0
Work PW Placed Loc Prefix Sep Rows Before Fetch Call Off112 ltac:(lia)Lev)
as(Gt & StackT & new & RowsT & Pt & next & Ct & GapT & LocT & Carry).
split;[exact Gt|split;[exists ev,rec;auto|split]].
+ destruct RowsT as(prior & (rn & State) & Bound);exists prior;split;[exists rn,new;exact State|exact Bound].
+ exists ws,next,new;exact(conj Work(conj PW(conj Pt(conj LocT(conj Ct(conj GapT RowsT)))))).
Qed.
End Qc3I.

Module Qc3J.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import QcH Qqx Qaht QbpG Qbib Qh0 QauF Qf3 Q1H QiF Q4v Qvg Qas QT Qan QaK QaE QuH QaD Qpb QQ QaQ Qai QJ Qaa QN QG.
Import Qc1R QcuM.
Import QaDT QaSC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YfPv input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
Yut start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YF<=w2n bs ->eval s Yan=Some(ValWord(n2w 255)) ->
evaluate(Yz,s)=(None,t) ->w2n log+YH<=w2n tx ->
w2n bs+80<=w2n log ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
Yq4 msg tx s ->Yek bs tx msg fence first s ->
Yfj s bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint Orders Read Good Layout.

refine(YitL input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint Orders Read Good _ Layout).
destruct Read as(Loc & Marks & _).
destruct(YUL start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf).
pose proof(proj1(proj1 X))as(E & R & _).
destruct Joint as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold YD in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & _ & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof(Yfb input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
exact(Yitp s bs pl rows n bo arr tx log buf address msg fence first lo kb
input ctxt s0 k sys t lower root stack ev rec tail l aa ak D Root Site U P Time Floor Before After Orders Marks Good Layout
(conj N(conj(conj X(conj C(fun _ _=>eq_refl)))(conj(conj(proj1(proj1 X))L)Ix))) (Loc ev E)Order Fetch Call).
Qed.
End Qc3J.

Module QdAP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import ListNotations.
Import Qi7 Q4u QciA QaAl Qkh Qaa3 QaCJ QJf Q3j QjB QhC QaBY Qh0 QvN QJ3 QbYd QeD Qa5C QbGS QbOV QbrB QajX QCE QDP QY QT Qke Qan Qp7 QZ Qaj Qm4 QaD Qhk QaV Qp1 QdN Qeg QQ QtA Qa6 QbS Qgf Qab Qai QJ QaW Qcn Qaa QN QkW QG QBl Qeu Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.
Theorem Ykwi input ctxt s0 k sys h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target floor kbuf address lo items ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let body:=Yh guestFn_op_selfbalance in
reached QG.entry_call start main sys ->reached main sys body h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
nested_frames root stack((ev,rec)::tail) ->
(w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->
Ycv bs tx msg fence first h target ->YbT h tx ->
Yba start ws ->
let P:=fun s=>Yb7 s ws bs /\YbB s ws item kb bs pl rows n bo arr tx log builder msg fence first /\
Ybs s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items /\
YeG h s bs tx msg fence first /\rj_inv h ev rec tail l bs tx msg fence first s /\
Yee s bs pl rows n bo arr tx log builder msg fence first /\
exists a b,YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b in
P h ->evaluate(body,h)=(r,t) ->Yaf r ->P t.
Proof.
intros D start main body Sys At U V Time Floor Order Before After N Lim C Target TK Fields Work P Live Run End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
pose proof Live as(_ & _ & _ & _ & J0 & Ix0 & _).
refine(YaD3 body h h t ev cm target r P(reached_root _ _)
(path_mapped _ _ _ _ M Root)Fr Lim C Target _ _ _ _ Live Run End).
- intros x(_ & _ & _ & _ & J & _);exact(proj1(proj1(proj1(proj1 J)))).
- intros x y F(Placed & Cc & Rows & Rec & J & Ix & a & b & L).
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(YnS x y ws bs F Placed)|].
split;[exact(YcD x y ws item kb bs pl rows n bo arr tx log builder msg fence first F Cc)|].
split;[exact(YcK x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After F Rows)|].
split;[exact(Yt6 h x y _ _ _ _ _ F Rec)|].
exact(conj(Yi0 x y h root stack ev rec tail l bs tx msg fence first N F J)
(conj(proj2(Yjw x y ev rec bs pl rows n bo arr tx log builder msg fence first F(conj St Ix)))
(ex_intro _ a(ex_intro _ b(proj2(Yix x y ev rec bs pl rows n bo arr tx log builder msg fence first a b F(conj St L))))))).
- intros stmt x y o fuel Check Mx(Placed & Cc & Rows & Rec & J & Ix & a & b & L)Call Flow.
pose proof(proj1(proj1(proj1 J)))as St.
split.
{ apply(YgX x y ws bs item kb pl rows n bo arr tx log builder msg fence first Cc Placed).
destruct(Ysx stmt x y ev rec fuel o Check Mx Fr St Call Flow)as(_ & _ & Keep).
pose proof Cc as(_ & _ & _ & hp & old & fresh & warm & (_ & _ & Max & BT & TF & FM & MF & FH & _) & _).
intros q _ Bound;apply Keep;change(w2n Yy)with scratchStart in Max;lia. }
split;[exact(YaMI ws item kb bs pl rows n bo arr tx log builder msg fence first stmt x y ev rec fuel o Check Mx Fr St Call Flow Cc)|].
split;[exact(Yahz stmt x y ev rec fuel o bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Check Mx Fr St Call Flow Before After Rows)|].
split;[exact(YaDB stmt h x y ev rec fuel o _ _ _ _ _ Check Mx Fr St Call Flow Rec)|].
exact(conj(YsC x y h root stack ev rec tail l bs tx msg fence first stmt fuel o Check Mx N J Call Flow)
(conj(proj2(Yqa stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first Check Mx Fr(conj St Ix)Call Flow))
(ex_intro _ a(ex_intro _ b(proj2(YrN stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first a b Check Mx Fr(conj St L)Call Flow)))))).
- intros en z v Site(mid & Fee & Eq)Key(Placed & Cc & Rows & Rec & J & Ix & a & b & L)Get.
pose proof(Yn _ _ _ _ _ _ At Site)as Visit.
pose proof(YaN _ _ _ _ Visit)as T;rewrite Get in T;cbn[snd]in T.
destruct(YeK en ev rec(proj1(proj1 J)))as(sp & Sp & Low & Cap).
destruct TK as[Sep|TK].
{ assert(Mode:YdQ en bs tx target).
{ destruct Sep as[Lo|Hi];[exact(Yog en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(YfL en bs tx target(proj2(proj2(proj1 Ix)))Mode)as(Kp & Kb).
split;[exact(YcRS input ctxt s0 k sys en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys Visit U V Get(N.le_trans _ _ _ Time T)Work Floor target Kp Kb Key Cc Placed)|].
split;[exact(YaOf input ctxt s0 k sys en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys Visit U V Get(N.le_trans _ _ _ Time T)Work Floor target Kp Kb Key Cc)|].
split;[exact(YavV input ctxt s0 k en z v lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items
D(Yn _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T)Floor Before After target Kp Kb Key Rows)|].
destruct(Y4R input ctxt s0 k en z v lower ev rec bs pl rows n bo arr tx log builder msg fence first D
(Yn _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T) (proj1(proj1 J)) (proj1 L)Floor target Kp Kb Key)as(Reg & High).
split;[exact(YpL h en z _ _ _ _ _ Rec Reg)|].
split;[exact(YMf input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Yn _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T)N J(proj1 L)Floor target Kp Kb Key Sp Low Cap)|].
destruct(Yaiy input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D
Sys Visit U V Time Floor Order Ix Key Mode Fr L Sp ltac:(lia)Get)as(I & Lz).
split;[exact I|now exists a,b]. }
assert(FieldsE:YbT en tx).
{ apply(Yhg h en tx Fields).
intros spec I;pose proof(YBv spec I)as Small.
pose proof(proj1(proj1 Ix0))as(hp & _ & _ & _ & _ & _ & Max & _ & Tf & Fm & Mf & Fh & _).
change(w2n hp<=scratchStart)in Max.
unfold Yj;rewrite(f_equal(@memory 64 _)Eq:memory en=memory mid).
apply(proj2(proj2(Ysx Ytv h mid ev rec 2%nat None eq_refl
(path_mapped _ _ _ _ M Root)Fr(proj1(proj1(proj1 J0)))Fee Logic.I))).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
pose proof(YQl h en bs tx msg fence first target Rec TK)as KeyE.
destruct(YkJ en bs tx msg fence first target KeyE(proj2(proj2(proj1 Ix))))as(Kp & Kb).
destruct(YaDJ input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b
D Sys Visit U V Time Floor Order Ix Key Kp Kb FieldsE Fr L Sp ltac:(lia)Get)
as(Iz & Linked & _ & Protected & Pass & Marks & Words).
pose proof(YbMA en z h root stack ev rec tail l bs tx msg fence first sp N J Sp Low Cap Protected Pass Words)as Jz.
split.
{ destruct(YkR en ws bs item(proj1 Cc)Placed)as(Bottom & Ceiling).
apply(YgX en z ws bs item kb pl rows n bo arr tx log builder msg fence first Cc Placed).
intros q W BoundQ.
exact(Yak1 input ctxt s0 k lower sys en z ws bs pl rows n bo arr tx log builder msg fence first target v
D M Sys Visit U V Bottom Ceiling(proj1 L)Work Floor Kp Kb Key Get ltac:(lia)q ltac:(lia)BoundQ). }
split;[exact(YdSe input ctxt s0 k lower sys en z ws item kb bs pl rows n bo arr tx log builder msg fence first target v
D M Sys Visit U V Cc Work Floor Kp Kb Key Get ltac:(lia))|].
split;[exact(Yb85 input ctxt s0 k lower sys en z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items target v
D M Sys Visit U V Rows Before After Floor Kp Kb Key Get ltac:(lia))|].
split;[refine(YpL h en z _ _ _ _ _ Rec _);intros owns O;exists owns;exact(conj(Pass owns O)(fun _ _ I=>I))|].
exact(conj Jz(conj Iz Linked)).
Qed.
End QdAP.

Module QdAQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjY Qkh Qaa3 QJf QjB Qh0 QvN QdAP QeD QaGY QaRV QCE QY QT Qan Qp7 QaK Qaj QaD QaV Qp1 QdN QQ Qa6 QbS Qgf Qab Qai Qcf QJ Qcn Qac Qaa QN QG Qeu.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.
Theorem Ykwf input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b floor kbuf address lo items ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let body:=Yh guestFn_op_selfbalance in
reached QG.entry_call start main sys ->reached main sys Yz s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
nested_frames root stack((ev,rec)::tail) ->
(w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) ->Yj s ev 112=Word cm ->Yj s cm 32=Word target ->
Ycv bs tx msg fence first s target ->YbT s tx ->
scratchStart<=w2n rec ->
rj_inv s ev rec tail l bs tx msg fence first s ->
Yee s bs pl rows n bo arr tx log builder msg fence first ->
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b ->
Yba start ws ->Yb7 s ws bs ->YbB s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ybs s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->eval s Yan=Some(ValWord(n2w 71)) ->
evaluate(Yz,s)=(None,t) ->
(Yb7 t ws bs /\YbB t ws item kb bs pl rows n bo arr tx log builder msg fence first) /\
Ybs t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items.
Proof.
intros D start main body Sys At U V Time Floor Order Before After N Lim C Target TK Fields Lo J Ix L Work Placed Prefix Rows Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))as Ms.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1 J)))as St.
assert(Both:forall h y r,reached main sys(Yh guestFn_op_selfbalance)h ->
Yl h=Yl s ->evaluate(Yh guestFn_op_selfbalance,h)=(r,y) ->Yaf r ->
Ya0 y ev rec /\(Yb7 y ws bs /\YbB y ws item kb bs pl rows n bo arr tx log builder msg fence first) /\
Ybs y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items).
{
intros h y r Site Eq Run Good.
destruct(YfT s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq
(conj N(conj J(conj(conj St L)Ix))))as(_ & (X & R & _) & (_ & Lh) & Ih).
pose proof(YcK s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Rows)as Bh.
assert(Mem:memory h=memory s)by exact(f_equal(@memory 64 _)Eq).
assert(Ch:Yj h ev 112=Word cm)by(unfold Yj;rewrite Mem;exact C).
assert(Th:Yj h cm 32=Word target)by(unfold Yj;rewrite Mem;exact Target).
assert(RegH:YeG s h bs tx msg fence first).
{ refine(Yt6 s s h _ _ _ _ _ Eq _);intros owns T;exists owns;auto. }
assert(FieldsH:YbT h tx).
{ apply(Yhg s h tx Fields);intros;unfold Yj;now rewrite Mem. }
pose proof(YcD s h ws item kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Cache.
assert(Id:YeG h h bs tx msg fence first)by(intros owns Q;exists owns;auto).
destruct(Ykwi input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target floor kbuf address lo items ws item kb
D Sys Site U V Time Floor Order Before After N Lim Ch Th(Yk7 bs tx msg fence first s h target RegH TK)FieldsH Work
(conj(YnS s h ws bs Eq Placed)(conj Cache(conj Bh(conj Id(conj(conj X(conj R(fun a _=>eq_refl)))(conj Ih(ex_intro _ a(ex_intro _ b Lh))))))))Run Good)as(Py & Cy & By & _ & Jy & _).
exact(conj(proj1(proj1(proj1 Jy)))(conj(conj Py Cy)By)). }
split.
- refine(YcBB main sys s t 71 ev rec ws item kb bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)At Fetch Ms Fr Lo Gap _ Call).
intros h y r S E R G;destruct(Both h y r S E R G)as(A & C0 & _);exact(conj A C0).
- refine(Yc9G main sys s t root stack ev rec tail 71 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items(or_introl eq_refl)At Fetch Ms N Lo Before After _ Call).
intros h y r S E R G;destruct(Both h y r S E R G)as(A & _ & B);exact(conj B A).
Qed.
End QdAQ.

Module Qc3K.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import Qqx Qbib QauF QiF Q4v QdAQ Qvg Qas QT Qan QaK QaE QuH QaD Qpb QQ QaQ Qbp Qai QJ Qaa QN QG.
Import QaDT QaSC.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.

Theorem Yg3R input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->
lower<=clock(snd(evaluate(main,sys))) ->
Yut start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YF<=w2n bs ->eval s Yan=Some(ValWord(n2w 71)) ->
evaluate(Yz,s)=(None,t) ->w2n log+YH<=w2n tx ->
w2n bs+80<=w2n log ->Yez bs pl rows n bo arr tx log builder msg fence first s ->
Yq4 msg tx s ->Yek bs tx msg fence first s ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint(_ & Fields) (Ready & _)
(ws & item & L0 & Work & PW & Placed & Loc & Prefix & Gap0 & Live).
destruct(YUL start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf).
pose proof(proj1(proj1 X))as(E & R & _).
destruct Joint as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold YD in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & _ & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(Yn _ _ _ _ _ _ Path At)as Site.
pose proof(Yfb input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
destruct(Ready ev E)as(cm & target & Ptr & Tgt & TK & Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right].
change(w2n hp<=scratchStart)in Hi;lia. }
destruct(Ykwf input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak first(n2w 0)address lo L0 ws item kb
D Root Site U P Time Floor Order Before After N Lim Ptr Tgt TK Fields
Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Work Placed Prefix Live Fetch Call)as((Pt & Ct) & Rows).
exists ws,item,L0;exact(conj Work(conj PW(conj Pt(conj Loc(conj Ct(conj Gap0 Rows)))))).
Qed.
End Qc3K.

Module QbKB.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbf Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import QmF QjO Qjj.
Import QAh.
Definition YdAZ {F}(s:state 64 F)hp bs tx dir parts records zones members index b len:=
(b=bs /\len=80) \/(b=tx /\len=72) \/(exists r,List.In r members /\YV r b len) \/
Yea s hp dir parts records zones b len \/YV index b len.
Theorem YjeB {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor hp packet bytes:
mapped s ->Yo s hp ->w2n bs+80<=w2n hp ->w2n tx+72<=w2n hp ->
YxM s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
exists parts records zones old fresh index,
let members:=old++fresh in
let reg:=Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
YcF s hp dir parts records zones /\
List.Forall2(YaP s bs)(block_rows++[YaC])old /\List.Forall2(YaP s tx)tx_rows fresh /\
YcS s hp reg members /\FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv index)) /\Yay s hp index /\
forall(t:state 64 F)top,Yo t top ->w2n hp<=w2n top ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->memaddrs t=memaddrs s ->be t=be s ->
(forall b len a,YdAZ s hp bs tx dir parts records zones members index b len ->YA b len a ->memory t a=memory s a) ->
YxM t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M Ptr Before TxEnd(h & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & DirAway & IndexAway).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
set(reg:=Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in *.
exists parts,records,zones,old,fresh,index;cbn zeta;refine(conj Dir(conj B(conj T(conj Group(conj Name(conj Ready _)))))).
intros t top Stop Grow Accounts K Dom Byte Write.
assert(BsRead:forall a,YA bs 80 a ->memory t a=memory s a)by(intros;apply(Write bs 80);[left;auto|assumption]).
assert(TxRead:forall a,YA tx 72 a ->memory t a=memory s a)by(intros;apply(Write tx 72);[right;left;auto|assumption]).
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,YV r b len ->YA b len a ->memory t a=memory s a)
by(intros r I b len a Seg W;apply(Write b len);[right;right;left;exists r;auto|exact W]).
assert(Parts:forall b len,Yea s hp dir parts records zones b len ->forall a,YA b len a ->memory t a=memory s a)
by(intros b len Part a W;apply(Write b len);[right;right;right;left;exact Part|exact W]).
assert(Ix:Yay t top index).
{ destruct Ready as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg Wd;apply(Write b len);[right;right;right;right;exact Seg|exact Wd]. }
pose proof(YoN s t hp top dir parts parts records zones Dir M Dom Byte Stop Grow(or_introl eq_refl)Accounts Parts)as Dt.
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split;[exact Dt|]].
split.
+ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|exact BsRead]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
+ split.
* apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|exact TxRead]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
* split;[exact(Yki s t hp top reg _ Group Grow Dom Byte(fun r b len a I=>RowWords r I b len a))|split].
-- intros r I Case;assert(Pre:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yv r)).
{ destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in *;rewrite <-Slot;symmetry;apply TxRead;unfold YA;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r I Pre)as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte);exact(RowWords r I).
-- split;[exact Sep|split;[now rewrite K|split;[exact Width|split;[exact Start|split;[exact Ix|split;[exact Apart|split;[exact Scratch|split;[exact Safe|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]]]]]]].
split;[intros b len Q;apply DirAway;exact(YvN s t hp top dir parts parts records zones Dir Parts b len Q)|exact IndexAway].
Qed.
End QbKB.

Module Qc3L.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Import QYu QhA QjO QgC QVJ QeU Qc4 QjS QbM Qcb QCf.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Import Q6U QuG QaR QaG QaA QAh QYP QbW Qcb QbC QFv Qjj QmF Qd2 Qem.
Import QAH QON Q6f.
Local Abbreviation setter := (Yh guestFn_htab_set).
Theorem YjIm {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br tr dst src key value ret:
let regular:=Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->
YZ s bs tx msg fence first owns ->YxM s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet) ->
List.In br(block_rows++[YaC]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->
Yj s bs(record_offset br)=Word dst ->Yj s tx(record_offset tr)=Word src ->
YhJ s src key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
YxM t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet).
Proof.
intros regular owns M(h & os & fs & warm & Ptr & Al & Limit & BsFit & TxFit & MF & Fst & Top & Bs & Ts & Bl & Tr & Warm & Gr & ND & Bounds)
(hp & parts & records & zones & old & fresh & index & H & Dir & Block & Tx & Group & Strong & SX & IndexName & IndexWidth & IndexOrder & IndexReady & IndexApart & IndexBuf & IndexCatalog & Floor & Bound & Regions & DirGap & IndexGap)
Bin Tin Sizes D S Row Dst Key Value Run.
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(OS:old=os).
{ apply(Yg8 s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(Yg8 s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>regular b len \/YV index b len).
assert(WithIndex:YcS s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy & Apart);split;[exact Rdy|intros b len p bytes[O|Ix]Part].
- exact(Apart b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YS in *;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len[O|Part];[exact(Bounds b len(or_introl(or_introl O)))|].
destruct IndexReady as(L & W & Wide & Live);exact(YgU _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Ybg s bs _ _ br Block Bin)as(pre & item & post & OldEq & ((_ & Dptr) & Dsize & _)).
destruct(Ybg s tx _ _ tr Tx Tin)as(before & other & after & FreshEq & ((_ & Sptr) & Ssize & _)).
rewrite D in Dptr;injection Dptr as Di;rewrite S in Sptr;injection Sptr as Si.
set(peers:=pre++(post++fresh)).
assert(ListEq:old++fresh=pre++item::(post++fresh))by(rewrite OldEq,<-app_assoc;reflexivity).
assert(Peer:List.In other peers)by(unfold peers;apply in_or_app;right;apply in_or_app;right;rewrite FreshEq;apply in_elt).
assert(Item:List.In item old)by(rewrite OldEq;apply in_elt).
pose proof(Strong item(in_or_app _ _ _(or_introl Item))(or_introl Item))as Rdy.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yv item<>Yv q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yv pre)(map Yv(post++fresh))(Yv item)Unique);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members pre(post++fresh)item r))as Incl.
assert(Iother:List.In other(old++fresh))by(apply in_or_app;right;rewrite FreshEq;apply in_elt).
destruct(YezZ s hp extended peers item other key(proj1(proj1 Group other Iother))Peer ltac:(congruence)ltac:(congruence))as(Fit & Query).
destruct(Ya6s s t hp extended item peers key value directory parts records zones ret M ltac:(congruence)Key Value Query Fit Ne ExtBounds Dir Al Limit Rdy
(Yz2 s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)
as(top & arrays & P & Align & Span & FinalDir & Growth & New & GrNew & SepNew & ReadCells & Keep).
set(more:=Yvu parts hp top)in *.
set(new:=Ydt item arrays)in *.
set(oldNew:=pre++new::post).
assert(NewList:oldNew++fresh=pre++new::(post++fresh))by(unfold oldNew;rewrite <-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(oldNew++fresh) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _)I)).
pose proof(Yz2 t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->YA b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl O))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Bframe:Yne s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:Yne s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:Yay t top index).
{ destruct IndexReady as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes index)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror Seg))Cell). }
exists top,more,records,zones,oldNew,fresh,index;split;[exact P|split;[exact FinalDir|split]].
- apply(YSN t bs _ pre item post arrays);rewrite <-OldEq.
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready & Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl O)R)).
* split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR];[exact New|].
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yv r)).
{ destruct Which as[OldR|(i & Off & Slot)].
- destruct(classic(r=new))as[->|Different];[|left;unfold oldNew in OldR;rewrite OldEq;apply in_app_or in OldR as[L|[E|R]];[apply in_or_app;auto|congruence|apply in_or_app;right;now right]].
exfalso;exact(Ne new PeerR eq_refl).
- right;exists i;split;[exact Off|]. unfold Yj in *;rewrite <-Slot;symmetry;apply(proj2 Tframe);unfold YA;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(YA5 s t ret M Run(Yae false)ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++ intros b len p bytes[Prefix|[TxPart|(r & I & R)]]Part.
** exact(IndexApart b len p bytes(or_introl Prefix)Part).
** exact(IndexApart b len p bytes(or_intror(or_introl TxPart))Part).
** pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror Part)R);unfold YS in *;tauto.
++ split;[exact IndexBuf|split;[exact(YXd s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
** destruct Regions as(B & T & C & K & S0).
assert(Ext:forall b len,Ycr parts records zones b len ->Ycr more records zones b len).
{ intros b len((p & size & Cover & L & R) & Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
** split;[intros b len Q;apply DirGap;exact(YvN s t hp top directory parts more records zones Dir(fun p k V x C=>ReadCells p k x V C)b len Q)|exact IndexGap].
Qed.
End Qc3L.

Module QcbE.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Import QYu QhA QjO QgC QVJ QeU Qc4 QjS QbM Qcb QCf.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Import QuG QaR QaG QaA QAh QYP QbW Qcb QbC.
Import Qa8h Qa8i Qaro QV1 QUs QfG.
Import QAH QON Qc3L.
Theorem YdZN {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop dst src key value rv:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=YLo bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)in
mapped s ->Inv s ->Yj s bs 32=Word dst ->Yj s tx 32=Word src ->
YhJ s src key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->
Inv t /\forall a,YgB pl bo a ->memory t a=memory s a.
Proof.
intros owns Inv M[G Cat]D S Row T K V Run.
set(br:=Build_record_table 32 20 24 32);set(tr:=Build_record_table 32 20 24 8).
assert(B:List.In br(block_rows++[YaC]))by(apply in_or_app;left;unfold br;cbn[block_rows List.In];tauto).
assert(Tr:List.In tr tx_rows)by(unfold tr;cbn[tx_rows List.In];tauto).
destruct(Ydkp s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src key value rv M G Cat B Tr eq_refl D S Row T K V Run)as(N & Keep).
split;[split;[exact N|exact(YjIm s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src key value rv M G Cat B Tr eq_refl D S Row T K V Run)]|].
clear B. destruct G as(hp & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(P:Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx pl 64)by(right;left;auto).
assert(B:Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx bo 72)by(right;right;right;left;left;right;left;auto).
pose proof(Bounds pl 64(or_introl(or_introl(or_introl P))));pose proof(Bounds bo 72(or_introl(or_introl(or_introl B)))).
intros a Fld;apply(YclG s t bs pl rows n log bo arr(BuilderKeyBuffer buf)tx);[pose proof(w2n_lt hp);lia|pose proof(w2n_lt hp);lia| |exact Fld].
intros b len x R W;exact(Keep b len x(or_introl(or_introl(or_introl R)))W).
Qed.
End QcbE.

Module QbrN.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Import QYu QhA QjO QgC QVJ QeU Qc4 QjS QbM Qcb QCf.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Import QuG QaG QaA QAh QYP QbW Qcb QbC.
Import Qa8h Qa8i Qaro QV1 QUs QfG.
Import QAH QON Qc3L.
Import QcbE Qamp QacU QaR Qae.
Definition YanW {F}(s:state 64 F)bs tx dst src:=
Yj s bs 32=Word dst /\Yj s tx 32=Word src.
Lemma YdBb {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop dst src key value rv:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=YLo bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)in
mapped s ->Inv s ->YanW s bs tx dst src ->YhJ s src key ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->YanW t bs tx dst src.
Proof.
intros owns Inv M[G Cat] (D & S)Row T K V Run.
set(br:=Build_record_table 32 20 24 32);set(tr:=Build_record_table 32 20 24 8).
assert(B:List.In br(block_rows++[YaC]))by(apply in_or_app;left;unfold br;cbn[block_rows List.In];tauto).
assert(Tr:List.In tr tx_rows)by(unfold tr;cbn[tx_rows List.In];tauto).
destruct(Ydkp s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src key value rv M G Cat B Tr eq_refl D S Row T K V Run)as(_ & Keep).
destruct G as(h & os & fs & ws & H & A & Fit & BL & TL & MF & Fst & Limit & _).
assert(BO:owns bs 80)by(left;left;left;left;auto).
assert(TO:owns tx 72)by(left;left;right;auto).
split;unfold Yj;[rewrite(Keep bs 80 _ BO);[exact D|]|rewrite(Keep tx 72 _ TO);[exact S|]];
unfold YA;rewrite Yq by(pose proof(w2n_lt h);lia);lia.
Qed.
Lemma Yejh {F}(s t:state 64 F)bs tx msg fence first owns dst src rv:
mapped s ->YZ s bs tx msg fence first owns ->YanW s bs tx dst src ->
evaluate(Yh guestFn_htab_new,s)=(Some(panSem.Return rv),t) ->YanW t bs tx dst src.
Proof.
intros M(h & os & fs & ws & H & A & Fit & BL & TL & MF & Fst & Limit & _) (D & S)Run.
pose proof(Yafw s t h rv M H Fit Run)as Keep.
split;unfold Yj;rewrite Keep;try assumption;rewrite Yq by(pose proof(w2n_lt h);lia);lia.
Qed.
End QbrN.

Module QbYJ.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import QjO Qjj.
Import QAh.
Import QbKB QOr QbrN Qaro QmF Qbf QdL QbC QfG.
Definition YeA3 {F}(s:state 64 F)hp owns members dir parts records zones ix b len:=
Ymx owns members b len \/Yea s hp dir parts records zones b len \/YV ix b len.
Theorem YjeN {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop dst src:
let bytes:=w2n stop-w2n packet in
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=YLo bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in
mapped s ->Inv s ->YanW s bs tx dst src ->
exists hp old fresh warm parts records zones ix,
let members:=(old++fresh)++warm in let reads:=YeA3 s hp owns members dir parts records zones ix in
Yo s hp /\aligned 3 hp /\w2n hp<=w2n Yy /\YcF s hp dir parts records zones /\
List.Forall2(YaP s bs)(block_rows++[YaC])old /\List.Forall2(YaP s tx)tx_rows fresh /\
List.Forall2(YaP s msg)message_access_rows warm /\YcS s hp owns members /\
FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv ix)) /\Yay s hp ix /\
(forall b len,reads b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) /\
forall(t:state 64 F)top,Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->(forall b len a,reads b len ->YA b len a ->memory t a=memory s a) ->
(Inv t /\YanW t bs tx dst src) /\forall a,YgB pl bo a ->memory t a=memory s a.
Proof.
intros bytes owns Inv Map[G C] (Ds & Ss).
pose proof G as(hp & os & fs & ws & H & A & Fit & BL & TL & MF & Fst & Limit & Bs & Ts & Bl & Tr & W & Gr & ND & Bounds).
destruct(YyX s bs tx msg fence first hp owns G H)as(old & fresh & warm & B & T & Warm & RG & Runtime).
destruct(YjeB s bs pl rows n bo arr tx log buf cell dir floor hp packet bytes Map H ltac:(lia)ltac:(lia)C)
as(parts & records & zones & os' & fs' & ix & Dir & CB & CT & CG & Name & Ready & Catalog).
assert(O:os'=old).
{ apply(Yg8 s hp hp bs _ _ _ CB B);intros q I;[apply(proj1(proj1 CG q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 RG q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fs'=fresh).
{ apply(Yg8 s hp hp tx _ _ _ CT T);intros q I;[apply(proj1(proj1 CG q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 RG q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os' fs';exists hp,old,fresh,warm,parts,records,zones,ix;cbn zeta.
refine(conj H(conj A(conj Fit(conj Dir(conj B(conj T(conj Warm(conj RG(conj Name(conj Ready(conj _ _))))))))))).
- intros b len[[Owned|(r & I & Seg)]|[Piece|Ix]].
+ exact(Bounds b len Owned).
+ destruct(proj1(proj1 RG r I))as(Base & Width & Wide & Live);exact(Ycu s hp _ _ _ _ Live Base Wide b len Seg).
+ exact(YmL s hp dir parts records zones Dir b len Piece).
+ destruct Ready as(Base & Width & Wide & Live);exact(YgU _ _ _ _ _ _ Live Base Wide b len Ix).
- intros t top P Al Span Globals Dom Byte Keep.
assert(Out:forall b len a,owns b len ->YA b len a ->memory t a=memory s a)
by(intros b len a O Wd;exact(Keep b len a(or_introl(or_introl O))Wd)).
assert(BO:owns bs 80)by(left;left;left;left;auto).
assert(TO:owns tx 72)by(left;left;right;auto).
assert(Next:Inv t).
{ split.
- apply(Runtime t top P Al Span(Globals _ ltac:(cbn;tauto))(Globals(strlit "ts")ltac:(cbn;tauto))Dom Byte).
intros a[B0|[T0|[M0|(r & b & len & I & Seg & Wd)]]].
+ exact(Out bs 80 a BO B0).
+ exact(Out tx 72 a TO T0).
+ apply(Out fence(w2n first-w2n fence)a);[left;right;auto|unfold YA in *;lia].
+ exact(Keep b len a(or_introl(or_intror(ex_intro _ r(conj I Seg))))Wd).
- apply(Catalog t top P(proj1 Span)(Globals(strlit "bal_accounts")ltac:(cbn;tauto))(Globals(Yae false)ltac:(cbn;tauto))Dom Byte).
intros b len a[(-> & ->)|[(-> & ->)|[(r & I & Seg)|[Piece|Ix]]]]Wd.
+ exact(Out bs 80 a BO Wd).
+ exact(Out tx 72 a TO Wd).
+ exact(Keep b len a(or_introl(or_intror(ex_intro _ r(conj(in_or_app _ _ _(or_introl I))Seg))))Wd).
+ exact(Keep b len a(or_intror(or_introl Piece))Wd).
+ exact(Keep b len a(or_intror(or_intror Ix))Wd). }
split;[split;[exact Next|split;unfold Yj;[rewrite(Out bs 80 _ BO);[exact Ds|]|rewrite(Out tx 72 _ TO);[exact Ss|]];unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]|].
assert(PO:Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx pl 64)by(right;left;auto).
assert(BB:Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx bo 72)by(right;right;right;left;left;right;left;auto).
pose proof(Bounds pl 64(or_introl(or_introl(or_introl PO))));pose proof(Bounds bo 72(or_introl(or_introl(or_introl BB)))).
intros a Field;apply(YclG s t bs pl rows n log bo arr(BuilderKeyBuffer buf)tx);[pose proof(w2n_lt hp);lia|pose proof(w2n_lt hp);lia| |exact Field].
intros b len x R Wd;exact(Out b len x(or_introl(or_introl(or_introl R)))Wd).
Qed.
End QbYJ.

Module QdAR.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import QjO Qjj.
Import QAh.
Import QbKB QOr QbrN Qaro QmF Qbf QdL QbC QfG.
Import Qah QbYJ QUb QFv QYu QCf.
Local Abbreviation body:=(Yh guestFn_htab_union_into).
Definition Ygbx {F}(s:state 64 F)hp regions:=
exists target source,Ya s(strlit "dst")(Yv target) /\Ya s(strlit "src")(Yv source) /\
Yas source=Yas target /\Yv target<>Yv source /\Yay s hp target /\
YcS s hp regions[target;source].
Lemma Yje2 {F}(initial s t:state 64 F)hp regions rv:
mapped initial ->reached QG.entry_call initial body s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
(forall b len,regions b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
Ygbx s hp regions ->evaluate(body,s)=(Some(panSem.Return rv),t) ->
exists top,Yo t top /\aligned 3 top /\w2n hp<=w2n top<=w2n Yy /\
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
memaddrs t=memaddrs s /\be t=be s /\forall b len a,regions b len ->YA b len a ->memory t a=memory s a.
Proof.
intros M At H A Fit Bounds(dst & src & D & S & Width & Ne & Ready & Group)Run.
destruct(Ydj2 initial s hp regions dst[src]src M At S D(or_introl eq_refl)Width ltac:(intros r[<-|[]];exact Ne)
Bounds t rv H A Fit Ready Group Run)as(top & arrays & P & Al & Span & _ & _ & _ & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exists top;refine(conj P(conj Al(conj Span(conj _(conj Dom(conj Byte _)))))).
- intros k InK;pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct InK as[<-|[<-|[<-|[<-|[]]]]].
+ exact(YbFK s t rv C Run _(or_introl eq_refl)).
+ exact(YbFK s t rv C Run _(or_intror(or_introl eq_refl))).
+ exact(Yao _ _(proj1 union_preserves_directory_name)(body,s)C(proj2 union_preserves_directory_name)_ _ Run).
+ exact(Yao _ _(proj1 union_preserves_builder_index)(body,s)C(proj2 union_preserves_builder_index)_ _ Run).
- intros b len a Reg Cell;exact(Keep b len a(or_introl Reg)Cell).
Qed.
End QdAR.

Module Qcvr.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QAh QzJ QaQ2 QzP Qcg QbJ QaG QaR Qad Qjj QjG QaI QfG Qaa Qac QQ QG QT QN Qaf QJ QU Qar.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaro Qbpe QKU Qdh QbC Qas QaA.
Import QaEz Qa3 QeP Qao QiW.
Import extra.
Import panLang.
Import Qamp Qbwl QdP Qab.
Import QacU QAH Qara QbtV Qbs QaG Qae.
Import QaoN QY QaI QZ.
Import Qasw Qs5 QdF Qd9.

Import Qapc Qav8 Qchv Qlw Qajq Qazi Qaad QbD QmM QAH.
Import list.
Local Abbreviation item_body:=(Yh guestFn_htab_item).
Import QapD Qchv.
Theorem YjE9 {F}(s t:state 64 F)hp r site args:
mapped s ->Ybb s hp r ->Ya s(strlit "outer")(Yv r) ->
lreach YX2 s site t ->YJ site(strlit "htab_set")args ->
exists en key value,Yl en=Yl s /\FLOOKUP(locals en)(strlit "bouter")=FLOOKUP(locals s)(strlit "bouter") /\
FLOOKUP(locals en)(strlit "s")=Some(panSem.RStruct[ValWord(n2w 1);ValWord key;value]) /\
YhJ s(Yv r)key /\lreach YKE en site t.
Proof.
intros M R Outer At Call;unfold YX2 in At.
destruct(lreach_first _ _ _ _ At)as[(EQ & _)|(q & u & E & Tail)];[subst site;destruct Call as[Bad _];discriminate Bad|].
inversion E;subst.
match goal with A:QJ.entry_call s _ _ _ _ _|-_=>destruct(Ycsx s _ _ _(proj1 M)A)as(-> & tab & i & Bind & T & I)end.
unfold Ya in Outer,Bind;rewrite Outer in Bind;injection Bind as <-.
destruct(YjjG _ _ _ _ Tail Call)as((w & Guard & NZ) & Reach).
match goal with B:evaluate(item_body,?entry)=(Some(panSem.Return ?rv),?fin)|-_=>set(en:=entry)in B;
pose proof(YIJ item_body eq_refl en fin _(proj1 M)B)as Frame;
pose proof(YeJe s en hp r eq_refl R)as Ready;
pose proof(YczF en hp r Ready en eq_refl(fun _ _ _ _ _=>eq_refl))as Rows;
destruct(Ycib en fin _ i _ rv T I(Yh2d en _ _ Rows)B)as[Empty|(key & value & Full & Row)]
end.
- subst;cbn[YaW9 eval set_var set_locals locals empty_item]in Guard;rewrite FLOOKUP_UPDATE in Guard.
change(Some(ValWord(n2w 0))=Some(ValWord w))in Guard;injection Guard as <-;contradiction.
- lazymatch type of Full with ?v=_=>subst v end.
lazymatch type of Reach with lreach _ ?u _ _=>exists u,key,value end.
split;[exact Frame|split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact(conj Row Reach)]]].
Qed.
End Qcvr.

Module QcJW.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QAh QzJ QaQ2 QzP Qcg QbJ QaG QaR Qad Qjj QjG QaI QfG Qaa Qac QQ QG QT QN Qaf QJ QU Qar.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaro Qbpe QKU Qdh QbC Qas QaA.
Import QaEz Qa3 QeP Qao QiW.
Import extra.
Import panLang.
Import Qamp Qbwl QdP Qab.
Import QacU QAH Qara QbtV Qbs QaG Qae.
Import QaoN Qd9 QY QaI QZ.
Import Qapc Qasw Qk2.
Import Qcvr QapD Qav8.
Theorem YjjE {F}(s t:state 64 F)hp r bs tx dst site args:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->Ybb s hp r ->
w2n bs+40<=w2n hp ->w2n tx+40<=w2n hp ->Yj s bs 32=Word dst ->Yj s tx 32=Word(Yv r) ->
Ya s(strlit "bouter")dst ->Ya s(strlit "outer")(Yv r) ->
lreach YX2 s site t ->YJ site(strlit "htab_set")args ->
exists key value,Ya t(strlit "bouter")dst /\FLOOKUP(locals t)(strlit "s")=Some(panSem.RStruct[ValWord(n2w 1);ValWord key;value]) /\
Yj t bs 32=Word dst /\Yj t tx 32=Word(Yv r) /\YhJ t(Yv r)key.
Proof.
intros M H Fit R B T D S Bind Outer At Call.
destruct(YjE9 s t hp r site args M R Outer At Call)as(mid & key & val & Frame & Loc & Item & Key & Reach).
exists key,val.
assert(Mm:mapped mid)by(change(mapped(Yl mid));rewrite Frame;exact M).
assert(Hm:Yo mid hp)by(change(Yo(Yl mid)hp);rewrite Frame;exact H).
assert(Dm:Yj mid bs 32=Word dst)by(change(Yj(Yl mid)bs 32=Word dst);rewrite Frame;exact D).
assert(Sm:Yj mid tx 32=Word(Yv r))by(change(Yj(Yl mid)tx 32=Word(Yv r));rewrite Frame;exact S).
assert(Row:YhJ mid(Yv r)key)by(change(YhJ(Yl mid)(Yv r)key);rewrite Frame;exact Key).
exact(YjFf mid t hp r key val bs tx dst site args Mm Hm Fit(YeJe s mid hp r Frame R)B T Dm Sm(eq_trans Loc Bind)Item Row Reach Call).
Qed.
End QcJW.

Module Qc3M.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QAh QzJ QaQ2 QzP Qcg QbJ QaG QaR Qad Qjj QjG QaI QfG Qaa Qac QQ QG QT QN Qaf QJ QU Qar.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaro Qbpe QKU Qdh QbC Qas QaA.
Import QaEz Qa3 QeP Qao QiW.
Import extra.
Import panLang.
Import Qamp Qbwl QdP Qab.
Import QacU QAH Qara QbtV Qbs QaG Qae.
Import QaoN Qd9 QY QaI QZ.
Import Qapc Qasw Qk2.
Import Qcvr QapD Qav8.
Import QcJW QaQ2.
Definition YeJh {F}(s:state 64 F)bs tx dst src:=
Yj s bs 32=Word dst /\Yj s tx 32=Word src /\Ya s(strlit "bouter")dst /\Ya s(strlit "outer")src.
Theorem YjFa {F}(s t:state 64 F)bs tx msg fence first owns dst src site args target key:
mapped s ->YZ s bs tx msg fence first owns ->YeJh s bs tx dst src ->
lreach YX2 s site t ->YJ site(strlit "htab_set")args ->
eval t(Var Local(strlit "bouter"))=Some(ValWord target) ->eval t(RField 1(Var Local(strlit "s")))=Some(ValWord key) ->
Yj t bs 32=Word target /\Yj t tx 32=Word src /\YhJ t src key.
Proof.
intros M Groups(D & S & Bind & Outer)At Call Target K.
pose proof Groups as(hp & os & fs & ws & H & A & Fit & BL & TL & MF & Fst & Limit & _).
destruct(Yc7y s bs tx msg fence first owns Groups)as(h & a & r & ac & sc & H' & _ & _ & (_ & Slot) & _ & Ready & _).
unfold Yo in H,H';rewrite H in H';injection H' as <-;rewrite S in Slot;injection Slot as ->.
destruct(YjjE s t hp r bs tx dst site args M H Fit Ready ltac:(lia)ltac:(lia)D S Bind Outer At Call)
as(k & val & B & Item & Record & Source & Q).
change(Ya t(strlit "bouter")target)in Target;unfold Ya in Target,B;rewrite B in Target;injection Target as <-.
cbn[eval]in K;rewrite Item in K;injection K as <-;auto.
Qed.
End Qc3M.

Module QdAS.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QAh QzJ QaQ2 QzP Qcg QbJ QaG QaR Qad Qjj QjG QaI QfG Qaa Qac QQ QG QT QN Qaf QJ QU Qar.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaro Qbpe QKU Qdh QbC Qas QaA.
Import QaEz Qa3 QeP Qao QiW.
Import extra.
Import panLang.
Import Qamp Qbwl QdP Qab.


Import QbtV QcbE Qh3 QdF QAH QY.
Local Abbreviation destination:=(Var Local(strlit "bouter"):exp 64).
Local Abbreviation addr_key:=(RField 1(Var Local(strlit "s")):exp 64).
Local Abbreviation inner:=(Var Local(strlit "binner"):exp 64).
Import Qc3M QbrN QapD Qamp.
Theorem Yjju {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop dst src:
let bytes:=w2n stop-w2n packet in
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=YLo bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in
let Stable:=fun st=>Inv st /\YanW st bs tx dst src in
mapped s ->w2n msg+176<=w2n packet ->Inv s ->YeJh s bs tx dst src ->
Ydmd YX2 s Stable pl bo[strlit "htab_union_into"] ->
Ydmd YX2 s Stable pl bo YcXY.
Proof.
intros bytes owns Inv Stable Map Gap Begin Binds Union site caller f args body ls rt z v Here Call Allowed Entry Run[Before Cells].
change((bool_decide(f=strlit "htab_new") || (bool_decide(f=strlit "htab_set") || Yvy[strlit "htab_union_into"]f))%bool=true)in Allowed.
apply Bool.orb_true_iff in Allowed as[New|Old].
- apply bool_decide_spec in New;subst f.
pose proof(Yfo _ _ _ _ _ _ Here Call)as Args.
change(List.In args[[panLang.Const(n2w 32);panLang.Const(n2w 8)]])in Args;destruct Args as[<-|[]].
pose proof(path_mapped _ _ _ _ Map(Yac _ _ _ _ Here))as Mc.
destruct Entry as(vs & E & Lookup & Tick);cbn[extra.OPT_MMAP eval]in E;injection E as <-.
rewrite(proj1 Mc)in Lookup.
assert(D:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
destruct(YcUm _ _ _ _ _ _ D Lookup)as(-> & K & C).
lazymatch type of Run with evaluate(_,?en)=_ => set(entry:=en)in Run end.
assert(EI:Inv entry)by(exact(Y3s caller entry bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes eq_refl Before)).
destruct(Yevm entry z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop v Mc Gap EI K C Run)as(N & Fields).
exact(conj(conj N(Yejh entry z bs tx msg fence first owns dst src v Mc(proj1 EI)Cells Run))Fields).
- apply Bool.orb_true_iff in Old as[Setter|U];[apply bool_decide_spec in Setter;subst f|exact(Union site caller f args body ls rt z v Here Call U Entry Run(conj Before Cells))].
pose proof(Yfo _ _ _ _ _ _ Here Call)as Args.
change(List.In args[[destination;addr_key;inner]])in Args;destruct Args as[<-|[]].
pose proof(path_mapped _ _ _ _ Map(Yac _ _ _ _ Here))as Mc.
destruct Entry as(vs & E & Lookup & Tick);rewrite(proj1 Mc)in Lookup.
pose proof(YeJi _ _ _ _ _ _ _ _ setter_decl Lookup)as ->.
destruct(YYK _ _ _ Lookup)as(target & key & val & -> & T & K & V).
cbn[extra.OPT_MMAP]in E.
destruct(eval caller destination)as[x|]eqn:D;[|discriminate E].
destruct(eval caller addr_key)as[y|]eqn:Read;[|discriminate E].
destruct(eval caller inner)as[u|]eqn:Value;[|discriminate E];injection E as -> -> ->.
destruct(YjFa s caller bs tx msg fence first owns dst src site _ target key Map(proj1 Begin)Binds Here Call D Read)as(B & S & Row).
assert(Id:target=dst)by(destruct Cells as(C0 & _);congruence);subst target.
set(en:=set_locals ls(dec_clock caller)).
assert(EI:Inv en)by(exact(Y3s caller en bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes eq_refl Before)).
destruct(YdZN en z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop dst src key val v Mc EI B S Row T K V Run)as(N & Fields).
exact(conj(conj N(YdBb en z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop dst src key val v Mc EI Cells Row T K V Run))Fields).
Qed.
End QdAS.

Module QdAT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QAh QzJ QaQ2 QzP Qcg QbJ QaG QaR Qad Qjj QjG QaI QfG Qaa Qac QQ QG QT QN Qaf QJ QU Qar.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaro Qbpe QKU Qdh QbC Qas QaA.
Import QaEz Qa3 QeP Qao QiW.
Import extra.
Import panLang.
Import Qamp Qbwl QdP Qab.
Import QacU QAH Qara QbtV Qbs QaG Qae.
Import QaoN Qd9 QY QaI QZ.
Import Qapc Qasw Qk2.
Import Qcvr QapD Qav8.
Import QcJW QaQ2.
Import QbhO.
Lemma YjE8 {F}(s t:state 64 F)bs tx dst src:
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
Yaj s bs 32 dst ->Yaj s tx 32 src ->
lreach YQN s YX2 t ->Ya t(strlit "bouter")dst /\Ya t(strlit "outer")src.
Proof.
intros Bs Ts D S At;unfold YQN in At.
destruct(lreach_first _ _ _ _ At)as[(Bad & _)|(q & u & E & Tail)];[discriminate Bad|inversion E;subst].
match goal with Eq:eval s(YaHb "ts" 32)=Some _|-_=>rewrite(YbGD s "ts" tx 32 src Ts S)in Eq;injection Eq as <- end.
destruct(lreach_first _ _ _ _ Tail)as[(Bad & _)|(q1 & u1 & E1 & Path)];[discriminate Bad|inversion E1;subst].
match goal with Eq:eval ?en(YaHb "bs" 32)=Some _|-_=>rewrite(YbGD en "bs" bs 32 dst Bs D)in Eq;injection Eq as <- end.
unfold Ya;split;[rewrite(YiQ(strlit "bouter")Ydhr _ _ _ eq_refl Path)|rewrite(YiQ(strlit "outer")Ydhr _ _ _ eq_refl Path)];
cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QdAT.

Module Qc3N.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QAh QzJ QaQ2 QzP Qcg QbJ QaG QaR Qad Qjj QjG QaI QfG Qaa Qac QQ QG QT QN Qaf QJ QU Qar.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaro Qbpe QKU Qdh QbC Qas QaA.
Import QaEz Qa3 QeP Qao QiW.
Import extra.
Import panLang.
Import Qamp Qbwl QdP Qab.
Import QacU QAH Qara QbtV Qbs QaG Qae.
Import QaoN Qd9 QY QaI QZ.
Import Qapc Qasw Qk2.
Import Qcvr QapD Qav8.
Import QcJW QaQ2.
Import QbhO.
Import Qfo Qei QaEz.
Definition Ybtg(p:prog 64):=bool_decide(p=YX2).
Example outer_iteration_check:checked_frame_control Ybtg(fun _=>false)YQN=true.
Proof.
set(test:=checked_frame_control Ybtg(fun _=>false)).
assert(D:forall k sh e b,test b=true ->test(Dec k sh e b)=true)by(intros;unfold test;cbn[checked_frame_control];destruct(Ybtg _);auto).
assert(W:forall g b,test b=true ->test(While g b)=true)by(intros;unfold test;cbn[checked_frame_control];destruct(Ybtg _);auto).
assert(S:forall a b,test a=true ->test b=true ->test(Seq a b)=true)by(intros a b A B;unfold test in *;cbn[checked_frame_control];destruct(Ybtg _);[reflexivity|now rewrite A,B]).
assert(R:forall e,test(panLang.Return e)=true)by(intros;unfold test;cbn[checked_frame_control];destruct(Ybtg _);reflexivity).
do 4 apply D;apply S;[apply W|apply R].
change(test YX2=true).
assert(Y:Ybtg YX2=true)by(apply bool_decide_spec;reflexivity).
unfold test;change((if Ybtg YX2 then true else false)=true);now rewrite Y.
Qed.
Lemma YjWZ {F}(s t:state 64 F)P rv:
code s=Yi ->Yadq YQN s P YX2 ->
evaluate(YQN,s)=(Some(panSem.Return rv),t) ->P(Yl s) ->P(Yl t).
Proof.
intros C Step Run Seed.
refine(Y0R YQN s P C Ybtg(fun _=>false)_ _ _ outer_iteration_check s t _(lr0 _ _)Run Logic.I Seed).
- intros site caller f args body ls rt Here Call Bad;discriminate Bad.
- intros p E;apply bool_decide_spec in E;subst;exact Step.
Qed.
End Qc3N.

Module Qcvs.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QAh QzJ QaQ2 QzP Qcg QbJ QaG QaR Qad Qjj QjG QaI QfG Qaa Qac QQ QG QT QN Qaf QJ QU Qar.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaro Qbpe QKU Qdh QbC Qas QaA.
Import QaEz Qa3 QeP Qao QiW.
Import extra.
Import panLang.
Import Qamp Qbwl QdP Qab.


Import QbtV QcbE Qh3 QdF QAH QY.
Local Abbreviation destination:=(Var Local(strlit "bouter"):exp 64).
Local Abbreviation addr_key:=(RField 1(Var Local(strlit "s")):exp 64).
Local Abbreviation inner:=(Var Local(strlit "binner"):exp 64).
Import Qc3M QbrN QapD Qamp.
Import QdAS QdAT Qc3N Qei QYP QaO Qbb QaT Qa9 Qcq.
Definition Ygbs {F}(s:state 64 F) (Inv:state 64 F->Prop)bs tx pl bo:=
forall dst src,Yaj s bs 32 dst ->Yaj s tx 32 src ->
forall e,lreach YQN s YX2 e ->
Ydmd YX2 e(fun st=>Inv st /\YanW st bs tx dst src)pl bo[strlit "htab_union_into"].
Example merge_iteration_effects:checked_frame_control(fun _=>false)(Ye4S YcXY)YX2=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YlmA {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop rv:
let bytes:=w2n stop-w2n packet in
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=YLo bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in
mapped s ->w2n msg+176<=w2n packet ->Inv s ->Ygbs s Inv bs tx pl bo ->
evaluate(YQN,s)=(Some(panSem.Return rv),t) ->
Inv t /\forall a,YgB pl bo a ->memory t a=memory s a.
Proof.
intros bytes owns Inv Map Gap Init Union Run.
pose proof(proj1 Init)as(hp & os & fs & ws & H & A & Fit & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & _).
set(br:=Build_record_table 32 20 24 32);set(tr:=Build_record_table 32 20 24 8).
assert(B:List.In br(block_rows++[YaC]))by(apply in_or_app;left;unfold br;cbn[block_rows List.In];tauto).
assert(Tr:List.In tr tx_rows)by(unfold tr;cbn[tx_rows List.In];tauto).
destruct(YawH s bs _ _ br Block B)as(dst & _ & D & _).
destruct(YawH s tx _ _ tr Tx Tr)as(src & _ & S & _).
set(Stable:=fun st=>Inv st /\YanW st bs tx(Yv dst)(Yv src)).
set(P:=fun st=>Stable st /\forall a,YgB pl bo a ->memory st a=memory s a).
assert(Fr:forall x y,Yl y=Yl x ->Stable x ->Stable y).
{ intros x y Frame(I & R);split;[exact(Y3s x y bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes Frame I)|].
change(YanW(Yl y)bs tx(Yv dst)(Yv src));rewrite Frame;exact R. }
assert(Seed:P(Yl s))by(split;[apply(Fr s(Yl s)eq_refl);exact(conj Init(conj(proj2 D)(proj2 S)))|intros;reflexivity]).
assert(Step:Yadq YQN s P YX2).
{ intros x y res At Ev Good[Layout Old].
destruct(Fr(Yl x)x eq_refl Layout)as(Ix & Rec).
destruct(YjE8 s x bs tx _ _ Bs Ts D S At)as(Bd & Sr).
pose proof(path_mapped _ _ _ _ Map(Yac _ _ _ _ At))as Mx.
assert(Binds:YeJh x bs tx(Yv dst)(Yv src))by(exact(conj(proj1 Rec)(conj(proj2 Rec)(conj Bd Sr)))).
pose proof(Yjju x bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ _ Mx Gap Ix Binds(Union _ _ D S x At))as Writes.
pose proof(YhWZ YX2 x s Stable pl bo YcXY Fr Writes)as Leaf.
pose proof(Ye4J YX2 x P YcXY(proj1 Mx)Leaf)as Env.
exact(Y0R YX2 x P(proj1 Mx)(fun _=>false)(Ye4S YcXY)Env
ltac:(intros q X;discriminate X)YX2 merge_iteration_effects x y res(lr0 _ _)Ev Good(conj Layout Old)). }
destruct(YjWZ s t P rv(proj1 Map)Step Run Seed)as(L & Keep).
exact(conj(proj1(Fr(Yl t)t eq_refl L))Keep).
Qed.
End Qcvs.

Module Qbz4.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import QjO Qjj.
Import QAh.
Import QbKB QOr QbrN Qaro QmF Qbf QdL QbC QfG.
Import QbYJ QdAR Qcvs QKU Qc3N Qls QdF Qiw Qbwl QiW Qa3 Qao QaEz.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Definition YcUo {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop:=
let bytes:=w2n stop-w2n packet in
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=YLo bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in
(forall u,reached YQN s union_body u ->Inv u ->
forall hp old fresh warm parts records zones ix,
Yo u hp ->YcF u hp dir parts records zones ->
List.Forall2(YaP u bs)(block_rows++[YaC])old ->
List.Forall2(YaP u tx)tx_rows fresh ->
List.Forall2(YaP u msg)message_access_rows warm ->
YcS u hp owns((old++fresh)++warm) ->
FLOOKUP(globals u)(Yae false)=Some(ValWord(Yv ix)) ->Yay u hp ix ->
Ygbx u hp(YeA3 u hp owns((old++fresh)++warm)dir parts records zones ix)).
Theorem YjeO {F}(initial s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop:
let bytes:=w2n stop-w2n packet in
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=YLo bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in
mapped initial ->reached QG.entry_call initial YQN s ->
YcUo s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ->
Ygbs s Inv bs tx pl bo.
Proof.
intros bytes owns Inv Map Root Pairs dst src D S e At site caller f args body ls rt z v Here Call One Entry Run[I Rec].
change((bool_decide(f=strlit "htab_union_into") || false)%bool=true)in One.
rewrite Bool.orb_false_r in One;apply bool_decide_spec in One;subst f.
pose proof(Yac _ _ _ _ At)as A.
pose proof(Yn _ _ _ _ _ _ A(Yac _ _ _ _ Here))as C.
pose proof(YeP _ _ _ _ _ _ _ _ _ C Call Entry)as U.
pose proof(YN _ _(proj1 Map)_ _(Yn _ _ _ _ _ _ Root C))as Code.
destruct Entry as(vs & E & Lookup & Tick);rewrite Code in Lookup.
pose proof(YeJi _ _ _ _ _ _ _ _ union_decl Lookup)as ->.
set(en:=set_locals ls(dec_clock caller))in *.
pose proof(Yn _ _ _ _ _ _ Root U)as Site.
pose proof(path_mapped _ _ _ _ Map Site)as M.
assert(EI:Inv en)by(exact(Y3s caller en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl I)).
destruct(YjeN en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop dst src M EI Rec)
as(hp & old & fresh & warm & parts & records & zones & ix & H & Al & Fit & Dir & B & T & W & Group & Name & Ready & Bounds & Restore).
destruct(Yje2 initial en z hp _ v Map Site H Al Fit Bounds
(Pairs en U EI hp old fresh warm parts records zones ix H Dir B T W Group Name Ready)Run)
as(top & Last & Align & Span & Names & Dom & Byte & Read).
exact(Restore z top Last Align Span Names Dom Byte Read).
Qed.
End Qbz4.

Module Qc3O.
Import Qab.
Import QbH.
Import QbC Qix.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QAh QzJ QaQ2 QzP Qcg QbJ QaG QaR Qad Qjj QjG QaI QfG Qaa Qac QQ QG QT QN Qaf QJ QU Qar.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import panLang.
Import Qaro QWS QUs QKU Qbpa Qbs Qav Qbi QaB.

Import QoG QaZ QtA Qbpe Qbz4 Qcvs QaA Qas.

 
Theorem YkVA {F}(initial x y z:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ret:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Inv:=YLo bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)in
mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)x ->
follows_route YaNZ(Yh guestFn_merge_tx_into_block)x Yv7 y ->
evaluate(Yv7,y)=(Some(panSem.Return ret),z) ->
w2n msg+176<=w2n packet ->Inv x ->
(Yo5 y \/YcUo y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop) ->
Inv z /\forall a,YgB pl bo a ->memory z a=memory x a.
Proof.
intros owns Inv M At Route Run Room G0 Inner.
pose proof(Yn _ _ _ _ _ _ At(Yd3 _ _ _ _ _ Route))as Site.
rewrite installed_union_order in At,Route;cbn[fold_right Y3c]in At,Route.
destruct Route as(q1 & u1 & D1 & E1 & q2 & u2 & D2 & E2 & q3 & u3 & D3 & E3 & q4 & u4 & D4 & E4 & q5 & u5 & D5 & E5 & Q & <-).
cbn[descend]in D1;injection D1 as <-.
destruct(YKj initial x u1 24 _ _ At E1 eq_refl ltac:(vm_compute;discriminate))as(A1 & R1).
destruct(YaAP initial x u1 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 24
M A1 ltac:(cbn[List.In];tauto)G0 R1)as(G1 & K1).
pose proof(reached_child _ _ _ _ _ _ At E1)as At1.
cbn[descend]in D2;injection D2 as <-.
destruct(YKj initial u1 u2 8 _ _ At1 E2 eq_refl ltac:(vm_compute;discriminate))as(A2 & R2).
destruct(YaAP initial u1 u2 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 8
M A2 ltac:(cbn[List.In];tauto)G1 R2)as(G2 & K2).
pose proof(reached_child _ _ _ _ _ _ At1 E2)as At2.
cbn[descend]in D3;injection D3 as <-.
destruct(YKj initial u2 u3 40 _ _ At2 E3 eq_refl ltac:(vm_compute;discriminate))as(A3 & R3).
destruct(YaAP initial u2 u3 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 40
M A3 ltac:(cbn[List.In];tauto)G2 R3)as(G3 & K3).
pose proof(reached_child _ _ _ _ _ _ At2 E3)as At3.
cbn[descend]in D4;injection D4 as <-.
destruct(YKj initial u3 u4 16 _ _ At3 E4 eq_refl ltac:(vm_compute;discriminate))as(A4 & R4).
destruct(YaAP initial u3 u4 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 16
M A4 ltac:(cbn[List.In];tauto)G3 R4)as(G4 & K4).
pose proof(reached_child _ _ _ _ _ _ At3 E4)as At4.
cbn[descend]in D5;injection D5 as <-.
destruct(YKj initial u4 u5 48 _ _ At4 E5 eq_refl ltac:(vm_compute;discriminate))as(A5 & R5).
destruct(YaAP initial u4 u5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 48
M A5 ltac:(cbn[List.In];tauto)G4 R5)as(G5 & K5).
assert(Tail:Inv z /\forall a,YgB pl bo a ->memory z a=memory u5 a).
{ destruct Inner as[Empty|Pairs].
- pose proof(YbqY u5 z ret Empty Run)as Eq.
split;[exact(Y3s u5 z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq G5)|].
intros a _;exact(f_equal(fun st=>memory st a)Eq).
- exact(YlmA u5 z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ret
(path_mapped _ _ _ _ M Site)Room G5
(YjeO initial u5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop M Site Pairs)Run). }
destruct Tail as(Final & K);split;[exact Final|].
intros a W;now rewrite(K a W),(K5 a W),(K4 a W),(K3 a W),(K2 a W),(K1 a W).
Qed.
End Qc3O.

Module QbrO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QasT Qes QUI QXn QaR QQ QG Qaa Qac Qab QN QT Qaf QJ Qm8 QbR Qaz Qzu QC4 Qei QdF Qym QiW Qak Qa6 Qaj.
Open Scope N_scope.
Local Abbreviation body := (Yh guestFn_get_code).
Import QaI Q9b Qas QaA QaG Qbf Qarn QcT QfT QaxT Qmy Qaq Qar QaT Qa9 Qbx QbW Qad QY Qa4 QZ QaO QU QbC QkQ Qbm QbI QaL.
Import lemmas.
Import QaHt Q78 Qpv QdV Qt4 Q18 QaEy Qf8 QIu.
Lemma scan_words_same_memory {F}(s t:state 64 F)tx:memory t=memory s ->YnK s t tx.
Proof. unfold YnK,Yj;intros E;rewrite E;auto. Qed.
Lemma scan_words_trans {F}(s u t:state 64 F)tx:
YnK s u tx ->YnK u t tx ->YnK s t tx.
Proof.
intros(A & Fields)(B & Next);split;[exact(eq_trans B A)|intros aw H off I;exact(eq_trans(Next aw(eq_trans A H)off I)(Fields aw H off I))].
Qed.

Theorem YfEY {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:
let base:=YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let owns:=Yag base packet stop in let key:=YE bs in
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->
Yah bs tx ->w2n key+52<=w2n arr+128 ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
YnK s t tx /\forall b len a,owns b len ->YA b len a ->
(w2n a+8<=w2n key \/w2n key+52<=w2n a) ->memory t a=memory s a.
Proof.
intros base owns key M Sk(Before & After)Early Inv Run.
change(w2n bs+80<=w2n key)in Before;change(w2n key+64<=w2n tx)in After.
assert(Own:owns key 64)by(left;left;apply active_key_region).
destruct(Yaaq s t key rv M Sk ltac:(pose proof(w2n_lt tx);lia)Run)
as[(Same & _)|(u & mid & At & K & G & D & B & Write & Mark & Final & _)].
- pose proof(f_equal fst Same:memory t=memory s)as E;split;[now apply scan_words_same_memory|intros;now rewrite E].
- pose proof(YaQY s u bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns key 52 M Inv
(or_intror(conj eq_refl(conj eq_refl Early)))Before ltac:(lia)Own G D B Write)as Iu.
pose proof(YcAr s u bs tx msg fence first owns key 52(proj1 Inv)Own ltac:(lia)ltac:(lia)Write)as Prefix.
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(proj1 Iu)as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Rows & _).
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybg u tx _ _ spec Rows Member)as(xs & q & ys & Eq & Slot & Width & Str).
destruct(YkP u mid 40 "k" tx(Yv q)key(proj1 Mu)Ts Slot K Mark)
as(en & fin & r & Tab & Key & Val & Entry & Ev & Exit).
pose proof(Yq8 u en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Iu)as Ie.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mu).
assert(Fields:YDl en transaction_code tx(Yv q)key).
{ split;[change(FLOOKUP(globals(Yl en))(strlit "ts")=Some(ValWord tx));now rewrite Entry|].
split;[change(memaddrs(Yl en)(tx+n2w 40)%w);rewrite Entry;exact(proj1 Slot)|].
split;[change(Yj(Yl en)tx 40=Word(Yv q));rewrite Entry;exact(proj2 Slot)|auto]. }
destruct(YeiE en fin bs pl rows n bo arr tx log buf msg fence first packet stop r(ex_intro _ tx(ex_intro _(Yv q)(ex_intro _ key Fields)))Me(proj1 Ie)Ev)as(Head & Keep).
pose proof(f_equal(@memory 64 F)Entry:memory en=memory u)as A.
pose proof(f_equal(@memory 64 F)Exit:memory mid=memory fin)as Z.
pose proof(f_equal fst Final:memory t=memory mid)as E.
split.
+ eapply scan_words_trans;[exact Prefix|];eapply scan_words_trans;[exact(scan_words_same_memory u en tx A)|].
eapply scan_words_trans;[exact Head|apply scan_words_same_memory;exact(eq_trans E Z)].
+ intros b len a O Cell Away;rewrite E,Z,(Keep b len a O Cell),A;exact(Write a Away).
Qed.
End QbrO.

Module QaPk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QasT Qes QUI QXn QaR QQ QG Qaa Qac Qab QN QT Qaf QJ Qm8 QbR Qaz Qzu QC4 Qei QdF Qym QiW Qak Qa6 Qaj.
Open Scope N_scope.
Local Abbreviation body := (Yh guestFn_get_code).
Import QaI Q9b Qas QaA QaG Qbf Qarn QcT QfT QaxT Qmy Qaq Qar QaT Qa9 Qbx QbW Qad QY Qa4 QZ QaO QU QbC QkQ Qbm QbI QaL.
Import lemmas.
Import QaHt Q78 Qpv QdV Qt4 Q18 QaEy Qf8 QIu.
Import QbrO QfG QbNO Qbn.
Theorem Yjcz input ctxt s0 k out s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out body s ->
Yah bs tx ->w2n(YE bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
YnK s t tx /\forall a,
((88<=w2n a /\w2n a+8<=w2n bs) \/ YgB pl bo a) ->memory t a=memory s a.
Proof.
intros owns D start Root Site Ord Low PL BO BOend Init Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Site))as Ms.
destruct(YoV input ctxt s0 k out _ s D Root Site)as(owner & B & Key).
destruct(proj1 Init)as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & Block & _).
rewrite Block in B;injection B as <-.
destruct(YfEY s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Ms Key Ord Low Init Run)as(Header & Keep).
split;[exact Header|intros a[Older|Field]];destruct Ord as(Before & After).
- apply(Keep(n2w 88)(w2n bs+80-88)a).
+ left;left;left;unfold Ybp;right;right;right;right;right;auto.
+ unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
+ left;lia.
- destruct(YAc bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a ltac:(pose proof(w2n_lt bs);lia)BOend Field)as(b & len & R & W).
exact(Keep b len a(or_introl(or_introl(or_introl R)))W(proj2(Yds6 pl bs(YE bs)bo PL ltac:(lia)BO BOend a Field))).
Qed.
End QaPk.

Module QaNx.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Import QYu QhA QjO QgC QVJ QeU Qc4 QjS QbM Qcb QCf.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Import Q6U QuG QaR QaG QaA QAh QYP QbW Qcb QbC QFv Qjj QmF Qd2 Qem.
Import QAH QON Q6f.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qes Q6V QqU QaIo.
Import QapZ QUI QlY Qrx QAH QiW Qac QaO QU.
Import QaLL Qip Qcp.
Import SourceSemantics Parameters.
Import QajF QaTJ QQA Qdj QbR Qcs Qan Qaj Qai QaW.
Import Qa1S QKs Qvd.
Import Qa8x QaQ4 QaWK Q3n Qew QhO.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import alignment.
Import Qfn Q9f QaVc Qba2.
Import Qvv QbeJ.
Theorem YeAq input ctxt s0 k out x en t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out Ydw x ->reached Ydw x index_body en ->
FLOOKUP(globals en)Ybz=Some(ValWord buf) ->FLOOKUP(globals en)YaD=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YF)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Tables en ->
aligned 3 buf ->YbA en msg ->
evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->(Tables t /\YbA t msg) /\Ymn en t tx(Yfx owns lo bs arr buf).
Proof.
intros owns Tables D start Root Scan At KB Nib lo L F I Low Hi U P Capture Rx Init Align Stable Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Root Scan)as Sx.
pose proof(Yn _ _ _ _ _ _ Scan At)as Out.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sx At))as Me.
assert(Frame:forall u v,Yl v=Yl u ->Tables u ->Tables v).
{ intros u v Eq;exact(Yq8 u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq). }
set(wanted:=Yfx owns lo bs arr buf).
set(Inv:=fun u=>(Tables u /\YbA u msg) /\Ymn en u tx wanted).
assert(Transfer:forall u v,Yl v=Yl u ->Inv u ->Inv v)by(intros u v E((Tu & Su) & O);exact(conj(conj(Frame u v E Tu)(Ynm u v msg E Su))(YuP en u v tx wanted O(YF3 u v tx wanted E)))).
assert(Id:forall a:state 64 HostMemory.HostMemory,Yl(Yl a)=Yl a)by(intros[];reflexivity).
apply(Transfer(Yl t)t(eq_sym(Id t))).
refine(YceB en buf Inv Me _ _ t ret KB(Transfer en _(Id en) (conj(conj Init Stable)(YF3 en en tx wanted eq_refl)))Run).
- intros p a b Piece Reach Key Ev Ta.
pose proof(path_mapped _ _ _ _ Me Reach)as Ma.
split;[exact(proj1(YKu a b buf p Piece(proj1 Ma)Key ltac:(pose proof(w2n_lt tx);lia)Ev))|].
apply(Transfer b _(Id b));destruct(Transfer(Yl a)a(eq_sym(Id a))Ta)as((Ta' & Sa) & O).
destruct(YaBJ a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta' Ev)as(Tb & Fd & Words).
split;[exact(conj Tb(Yanr a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta' Sa Ev))|].
apply(YuP en a b tx wanted O);split;[exact Fd|intros w(_ & _ & _ & Away & _);exact(Words w Away)].
- intros a b v Reach Key Ta Ev.
destruct(YaL0 start x en a bs pl rows n bo arr tx log buf msg fence first packet stop M Sx At Reach Capture Rx(proj1 Init)KB Hi)
as(addr & aw & Arg & Slot & Row).
pose proof(Yn _ _ _ _ _ _ Out Reach)as OA.
assert(Na:FLOOKUP(globals a)YaD=Some(ValWord nib)).
{ rewrite(YkW input ctxt s0 k out a _ D Root OA),
<-(YkW input ctxt s0 k out en _ D Root Out);exact Nib. }
change(reached index_body en(Yq2 false)a)in Reach.
pose proof(YaN _ _ _ _ Reach)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
apply(Transfer b _(Id b));destruct(Transfer(Yl a)a(eq_sym(Id a))Ta)as((Ta' & Sa) & O).
split;[exact(YeAW input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root OA Na L F I U P Ta' Arg Slot Row Key Low Hi Align Sa Ev ltac:(lia))|].
exact(YuP en a b tx wanted O(YeAs input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root OA Na L F I U P Ta' Arg Slot Row Key Low Hi Align Ev ltac:(lia))).
Qed.
End QaNx.

Module QaNy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QasT Qes QUI QXn QaR QQ QG Qaa Qac Qab QN QT Qaf QJ Qm8 QbR Qaz Qzu QC4 Qei QdF Qym QiW Qak Qa6 Qaj.
Open Scope N_scope.
Local Abbreviation body := (Yh guestFn_get_code).
Import QaAA QaPk Qaz4 QaG QaA QY Qas QbC QU QbJ QhO Qiw Qcg QfG QC4 Qaf Qa3 Qei QeP Qak QZ Q78 QaAk Qbf QUI QJ.
Import alignment.
Import QaNx Qvv Qfn Q9f QaPi QTc QaLJ QaKd Qvd Qew Qcs Qan Qai QaW QeY.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Lemma Ya1H {F}(initial x en:state 64 F):
code initial=Yi ->reached QG.entry_call initial Ydw x ->reached Ydw x index_body en ->Yl en=Yl x.
Proof.
intros C Start At.
destruct(Ye5b Ydw initial x en eq_refl eq_refl C Start At)as(caller & addr & Call & In & Arg & Entry).
destruct(YdVx Ydw initial x caller addr iteration_index_scope C Start Call In)
as(b & item & finish & aw & i & value & Iter & Aw & T & I & Item & Origin & Exit).
pose proof(YdBF x b(YN _ _ C _ _ Start)Iter)as ->;congruence.
Qed.
End QaNy.

Module QaP3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QasT Qes QUI QXn QaR QQ QG Qaa Qac Qab QN QT Qaf QJ Qm8 QbR Qaz Qzu QC4 Qei QdF Qym QiW Qak Qa6 Qaj.
Open Scope N_scope.
Local Abbreviation body := (Yh guestFn_get_code).
Import QaI Q9b Qas QaA QaG Qbf Qarn QcT QfT QaxT Qmy Qaq Qar QaT Qa9 Qbx QbW Qad QY Qa4 QZ QaO QU QbC QkQ Qbm QbI QaL.
Import lemmas.
Import QaHt Q78 Qpv Qt4 Q18 QIu.
Import QTq QaEy Qf8 Qbn Qb5 QbT QbX Qas QZ QdV.
Import alignment.
Import Qfn Q9f QayR QagL.
Theorem YfEW {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:
let base:=YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let owns:=Yag base packet stop in let key:=YE bs in
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->
Yah bs tx ->w2n key+52<=w2n arr+128 ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
YbA s msg ->evaluate(body,s)=(Some(panSem.Return rv),t) ->YbA t msg.
Proof.
intros base owns key M Sk(Before & After)Early Inv Stable Run.
change(w2n bs+80<=w2n key)in Before;change(w2n key+64<=w2n tx)in After.
assert(Own:owns key 64)by(left;left;apply active_key_region).
assert(Frame:forall u v:state 64 F,registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
YbA u msg ->memory v=memory u ->globals v=globals u ->memaddrs v=memaddrs u ->be v=be u ->YbA v msg).
{ intros u v Tu Su Mem G D B;apply(YcCB u v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Tu Su(conj Before After)Early G D B);intros;now rewrite Mem. }
destruct(Yaaq s t key rv M Sk ltac:(pose proof(w2n_lt tx);lia)Run)
as[(Same & Dom & Byte)|(u & mid & At & K & G & D & B & Write & Mark & Final & Dom & Byte)].
- exact(Frame s t Inv Stable(f_equal fst Same)(f_equal snd Same)Dom Byte).
- pose proof(YaQY s u bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns key 52 M Inv
(or_intror(conj eq_refl(conj eq_refl Early)))Before ltac:(lia)Own G D B Write)as Iu.
pose proof(YcCB s u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Inv Stable(conj Before After)Early G D B Write)as Su.
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(proj1 Iu)as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Rows & _).
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybg u tx _ _ spec Rows Member)as(xs & q & ys & Eq & Slot & Width & Str).
destruct(YkP u mid 40 "k" tx(Yv q)key(proj1 Mu)Ts Slot K Mark)
as(en & fin & r & Tab & Key & Val & Entry & Ev & Exit).
pose proof(Yq8 u en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Iu)as Ie.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mu).
assert(Bound:Yj en tx(record_offset spec)=Word(Yv q)).
{ change(Yj(Yl en)tx 40=Word(Yv q));rewrite Entry;exact(proj2 Slot). }
assert(Query:forall a,Yct key(record_key_size spec)a ->exists b len,Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx b len /\YA b len a).
{ intros a(j & J & ->);change(j<52)in J;exists key,64;split;[apply active_key_region|].
unfold YA;rewrite(Ynn key 52 j ltac:(pose proof(w2n_lt tx);lia)J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia. }
pose proof(YgRj en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop spec(Yv q)key(n2w 1)r Me Ie Member ltac:(cbn;tauto)Bound ltac:(change(w2n key+52<=dimword 64);pose proof(w2n_lt tx);lia)Query Tab Key Val Ev)as Done.
pose proof(Yq8 fin mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit Done)as End.
pose proof(YdQ9 en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec(Yv q)key(n2w 1)r Ie(Ynm u en msg Entry Su)Member Bound Me Tab Key Val Ev)as Sf.
exact(Frame mid t End(Ynm fin mid msg Exit Sf) (f_equal fst Final)(f_equal snd Final)Dom Byte).
Qed.
End QaP3.

Module QaYY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QasT Qes QUI QXn QaR QQ QG Qaa Qac Qab QN QT Qaf QJ Qm8 QbR Qaz Qzu QC4 Qei QdF Qym QiW Qak Qa6 Qaj.
Open Scope N_scope.
Local Abbreviation body := (Yh guestFn_get_code).
Import QaAA QaPk Qaz4 QaG QaA QY Qas QbC QU QbJ QhO Qiw Qcg QfG QC4 Qaf Qa3 Qei QeP Qak QZ Q78 QaAk Qbf QUI QJ.
Import alignment.
Import QaNx Qvv Qfn Q9f QaPi QTc QaLJ QaKd Qvd Qew Qcs Qan Qai QaW QeY.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import QaNy QaP3.
Import QcE Qf2 Qah.
Example account_scan_normal_fallthrough:falls_through Ydw=true.
Proof. reflexivity. Qed.
Example account_scan_key_scope:keeps_key Ybz YgW YbG=true.
Proof. reflexivity. Qed.
End QaYY.

Module Qa3b.
Import Qcq.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QasT Qes QUI QXn QaR QQ QG Qaa Qac Qab QN QT Qaf QJ Qm8 QbR Qaz Qzu QC4 Qei QdF Qym QiW Qak Qa6 Qaj.
Open Scope N_scope.
Local Abbreviation body := (Yh guestFn_get_code).
Import QaI Q9b Qas QaA QaG Qbf Qarn QcT QfT QaxT Qmy Qaq Qar QaT Qa9 Qbx QbW Qad QY Qa4 QZ QaO QU QbC QkQ Qbm QbI QaL.
Import lemmas.
Import QaHt Q78 Qpv Qt4 Q18 QIu.
Import QTq QaEy Qf8 Qbn Qb5 QbT QbX Qas QZ QdV.
Import alignment.
Import Qmy Qk2 QhU Qe2 QrJ Q78.
Import SourceSemantics Parameters.
Import QaI Qae Qds Qah QxM.
Import Qaz4 QarM QaBl QaAQ QnS QpL QnP Qd2.

Import Q6F Qaun Qa6P Qbeu Qvd Qfn Qeb QaLI QaL QaSu Qx1 Qas QZ Qcb Qc4 QaEb QvM QbM QaKC Qix QyA.
Local Abbreviation allocation:=(Yhh false).
Import QaQ4 Q3n QaVc Q18 ProtectedGlobal QaA Qbf Qbb Qbn Qbm QaO.
Import QWn QbW Qcb.
Import QPS Qjb.
Import QTr QDZ Qawp QdL.
Theorem YeiA {F}(s t:state 64 F)bs pl rows n bo arr tx log buf packet stop msg fence first rv(X Y:word 64->N->Prop):
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let key:=YE bs in
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->Yah bs tx ->
YZ s bs tx msg fence first owns ->Yje s bs tx msg owns X ->
(forall b len,X b len ->Y b len) ->YaDb t bs tx Y ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->Yje t bs tx msg owns Y.
Proof.
intros owns key M Sk(Before & After) (hp & old & fresh & warm & H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & B & T & W & Gr & ND & Bounds)Cov Ext Mark Run.
change(w2n bs+80<=w2n key)in Before;change(w2n key+64<=w2n tx)in After.
set(spec:=Build_record_table 40 52 56 8);assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybg s tx _ _ spec T Member)as(xs & r & ys & Eq & Slot & Wd & Str).
assert(InR:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr r InR)as(R & Apart).
assert(KeyReg:owns key 64)by(left;left;apply Qf8.active_key_region).
assert(Safe:forall p size,YV r p size ->YS key 52 p size).
{ intros p size S;pose proof(Apart key 64 p size KeyReg S);unfold YS in *;lia. }
destruct(YaM6 s t hp tx key r rv M H A Max Sk ltac:(lia)ltac:(pose proof(w2n_lt hp);lia)Ts Slot R Safe Run)as(_ & _ & Keep).
assert(KeptWord:forall p size off,owns p size ->YS p size key 52 ->off+8<=size ->Yj t p off=Yj s p off).
{ intros p size off Own Gap Off;destruct(Bounds p size Own)as(L & Size & End).
unfold Yj;apply(Keep p size);try assumption;[intros c k S;exact(Apart p size c k Own S)|unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
assert(TxReg:owns tx 72)by(left;left;right;auto).
assert(TxWord:forall off,off+8<=72 ->Yj t tx off=Yj s tx off)by(intros;apply(KeptWord tx 72);[exact TxReg|unfold YS;lia|assumption]).
refine(YdE6 s t bs tx msg owns hp old fresh warm X Y H B T W Gr Cov Ext _ _ _ _).
- intros sp J;apply(KeptWord bs 80);[left;left;left;left;auto|unfold YS;lia|].
apply in_app_or in J as[J|[<-|[]]];[exact(Yif _ _ block_rows_checked _ J)|reflexivity].
- intros sp J;apply TxWord;unfold tx_rows in J;cbn[List.In]in J;repeat destruct J as[<-|J];try contradiction;vm_compute;discriminate || reflexivity.
- intros sp J;assert(Off:record_offset sp+8<=176)by(destruct J as[<-|[<-|[]]];vm_compute;discriminate).
assert(Own:owns fence(w2n first-w2n fence))by(left;right;auto).
destruct(Bounds _ _ Own)as(L & Size & End).
unfold Yj;apply(Keep fence(w2n first-w2n fence));try assumption;[unfold YS;lia|intros c k S;exact(Apart _ _ c k Own S)|unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- intros p q top Ip Pt Q Addr;destruct(classical_dec(Yv p=Yv r))as[Same|Different].
+ right;apply(proj2 Mark top q Pt Q);rewrite TxWord by lia;pose proof(proj2 Slot)as S;change(Yj s tx 40=Word(Yv r))in S;congruence.
+ left;apply(YE0 s t hp top p q(proj1(proj1 Gr p Ip))Q Addr).
intros a Cell;assert(Header:YV p(Yv p)88)by(left;auto).
destruct(proj1(proj1 Gr p Ip))as(Base & Width & Stride & Live).
destruct(Ycu s hp _ _ _ _ Live Base Stride _ _ Header)as(L & Size & End).
apply(Keep(Yv p)88);try assumption.
* pose proof(proj2(proj1 Gr p Ip)key 64 _ _ KeyReg Header);unfold YS in *;lia.
* intros c k S;apply(proj2 Gr r p InR Ip ltac:(congruence)_ _ c k Header S).
Qed.
End Qa3b.

Module Qa3c.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QasT Qes QUI QXn QaR QQ QG Qaa Qac Qab QN QT Qaf QJ Qm8 QbR Qaz Qzu QC4 Qei QdF Qym QiW Qak Qa6 Qaj.
Open Scope N_scope.
Local Abbreviation body := (Yh guestFn_get_code).
Import QaI Q9b Qas QaA QaG Qbf Qarn QcT QfT QaxT Qmy Qaq Qar QaT Qa9 Qbx QbW Qad QY Qa4 QZ QaO QU QbC QkQ Qbm QbI QaL.
Import lemmas.
Import QaHt Q78 Qpv Qt4 Q18 QIu.
Import QTq QaEy Qf8 Qbn Qb5 QbT QbX Qas QZ QdV.
Import alignment.
Import Qmy Qk2 QhU Qe2 QrJ Q78.
Import SourceSemantics Parameters.
Import QaI Qae Qds Qah QxM.
Import Qaz4 QarM QaBl QaAQ QnS QpL QnP Qd2.

Import Q6F Qaun Qa6P Qbeu Qvd Qfn Qeb QaLI QaL QaSu Qx1 Qas QZ Qcb Qc4 QaEb QvM QbM QaKC Qix QyA.
Local Abbreviation allocation:=(Yhh false).
Import QaQ4 Q3n QaVc Q18 ProtectedGlobal QaA Qbf Qbb Qbn Qbm QaO.
Import QWn QbW Qcb.
Import QPS Qjb.
Local Definition Yh5C:=Eval vm_compute in grow_preparation 12[strlit "get_code"].
Local Definition YfE7 f:=existsb(fun g=>bool_decide(f=g))Yh5C.
Local Example code_preserves_index:
forallb(Qah.entry_ok(Yae false)YfE7)(functions guestAst)=true /\
keeps_key(Yae false)YfE7 body=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Ycez {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let key:=YE bs in
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->
Yah bs tx ->w2n key+52<=w2n arr+128 ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
YAy s bs X ->YAy t bs X.
Proof.
intros owns key M Sk(Before & After)Early Initial Run Cover.
change(w2n bs+80<=w2n key)in Before;change(w2n key+64<=w2n tx)in After.
destruct Initial as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & IXapart & Rest).
set(spec:=Build_record_table 40 52 56 8);assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybg s tx _ _ spec T Member)as(xs & r & ys & Eq & Slot & W & Str).
assert(InR:List.In r(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(R:Yay s hp r)by(apply Strong;[exact InR|right;exists 40;split;[cbn;tauto|exact(proj2 Slot)]]).
assert(MemberB:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ _ YaC B MemberB)as(xs0 & q & ys0 & EQ & QB & QW & QS).
assert(Old:List.In q old)by(rewrite EQ;apply in_elt).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;auto).
pose proof(Strong q InQ(or_introl Old))as Q.
destruct Runtime as(heap & old0 & fresh0 & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Bl & Tr & Warm & Gr & ND & Bounds).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(proj2(proj1 G r InR))as Apart.
assert(Safe:forall p size,YV r p size ->YS key 52 p size).
{ intros p size S;pose proof(Apart key 64 p size ltac:(apply Qf8.active_key_region)S)as Ap.
unfold YS in *;lia. }
destruct(YaM6 s t hp tx key r rv M H A Max Sk ltac:(lia)ltac:(pose proof(w2n_lt fence);lia)Ts Slot(YaO s hp r R)Safe Run)as(_ & _ & Keep).
assert(Ne:Yv r<>Yv q).
{ intros E;pose proof(Ya6 s hp hp r q(proj1(proj1 G r InR))(proj1(proj1 G q InQ))E)as Id.
change(Yas r=52)in W;change(Yas q=20)in QW;congruence. }
assert(QH:YV q(Yv q)88)by(left;auto).
assert(IH:YV ix(Yv ix)88)by(left;auto).
eapply(Ydgf s t hp bs q ix X);[exact H|exact Q|exact Ready|exact(proj2 QB)|exact Name| |exact(Yao _ _(proj1 code_preserves_index)(_,s)(proj1 M)(proj2 code_preserves_index)_ _ Run)| | |exact Cover].
- assert(Reg:Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx bs 80)by(left;left;auto).
pose proof(Bounds bs 80(or_introl(or_introl Reg)))as Low.
unfold Yj;apply(Keep bs 80);try lia;[unfold YS;lia|intros c k S;exact(Apart bs 80 c k Reg S)|unfold YA;rewrite Yq by(pose proof(w2n_lt tx);lia);lia].
- intros a InA;pose proof(Yc1 s hp q _ _ Q QH)as Span;pose proof(proj1 Q)as Low.
pose proof(proj2(proj1 G q InQ)key 64 _ _ ltac:(apply Qf8.active_key_region)QH)as Gap.
apply(Keep(Yv q)88);[change sourceBase with 2701131776 in Low;lia|lia|lia|unfold YS in *;lia|intros c k S;exact(proj2 G r q InR InQ Ne _ _ c k QH S)|exact InA].
- intros a InA;pose proof(Yc1 s hp ix _ _ Ready IH)as Span;pose proof(proj1 Ready)as Low.
apply(Keep(Yv ix)88);[change sourceBase with 2701131776 in Low;lia|lia|lia|unfold YS;lia| |exact InA].
intros c k S;pose proof(IXapart c k _ _(or_intror(or_intror(ex_intro _ r(conj InR S))))IH);unfold YS in *;lia.
Qed.
End Qa3c.

Module Qa3d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qaq9 Qaq QaI Qad QZ Qar QaL QbJ Qcg QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QaxS Qaum QahT QavL QYj QatW QavK Qd2 Qc4 QeU Q2K QbT QIu QarJ QC4 Qaqp QaiP QiW Qvd QdF.
Open Scope N_scope.
Import QaAP QAh QaT Qa9 QaI Qem Qas Qaqo Qd2 Qbx Qbb QaG Qdp QmA QeU QbW QY Qcb Qbn.
Import Qpv QXn QaA4 Qayn.
Import QaBB QawL QNs QgC QjG QahT.
Import QhX QMW QavM QhO QbM QayO Qah QhW QdU.
Import QqU QaDM QaA QjO.
Import Qes Qix QyA QaAB QaIp.
Import QaO Qbm Qbf QaR Qazl.
Import Qk2 Qe0 Qmy QcXL Qaz.
Import Qawp QaE1.
Lemma YeTV {F}(s t:state 64 F)bs tx msg fence first owns X:
YZ s bs tx msg fence first owns ->
YaLA s t tx(Build_record_table 40 52 56 8) ->
YaDb s bs tx X ->YaDb t bs tx X.
Proof.
intros(hp & os & fs & ws & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tr & _ & G & _)(Slot & Fields)(Key & Cover).
split;[exact Key|];intros top q Qt Rq Fq b len Piece.
set(spec:=Build_record_table 40 52 56 8);assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybg s tx _ _ spec Tr Member)as(xs & r & ys & Eq & Bind & _).
assert(InR:List.In r((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj1(proj1 G r InR))as R;pose proof(proj2 Bind)as Fr.
change(Yj s tx 40=Word(Yv r))in Fr;change(Yj t tx 40=Yj s tx 40)in Slot.
assert(Addr:Yv q=Yv r)by congruence.
assert(D:YAQ t(Yv r)=YAQ s(Yv r)).
{ unfold YAQ,YMC;repeat rewrite(Fields _ Fr)by(cbn;tauto);reflexivity. }
assert(Q:q=r)by(rewrite <-(Yqh t top q Rq),Addr,D;exact(Yqh s hp r R)).
subst q;exact(Cover hp r H R Fr b len Piece).
Qed.
End Qa3d.

Module QdAU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QasT Qes QUI QXn QaR QQ QG Qaa Qac Qab QN QT Qaf QJ Qm8 QbR Qaz Qzu QC4 Qei QdF Qym QiW Qak Qa6 Qaj.
Open Scope N_scope.
Local Abbreviation body := (Yh guestFn_get_code).
Import QaI Q9b Qas QaA QaG Qbf Qarn QcT QfT QaxT Qmy Qaq Qar QaT Qa9 Qbx QbW Qad QY Qa4 QZ QaO QU QbC QkQ Qbm QbI QaL.
Import lemmas.
Import Qy2 Qfv Qbb.
Import QaE1 QaO QaT.
Theorem YhLZ {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet stop spec dst key val rv peer:
let base:=YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let owns:=Yag base packet stop in
List.In peer tx_rows ->List.In spec(block_rows++[YaC]) ->Yj s bs(record_offset spec)=Word dst ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->mapped s ->
YZ s bs tx msg fence first owns ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->
YaLA s t tx peer /\
forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros base owns InP;pose proof(YLM peer InP)as Fit;intros InSpec Field T K V M Tables Run.
pose proof(Ypw s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop Tables)as R.
destruct Tables as(hp & os & fs & ws & H & Al & Max & Bl & Tr & Fence & After & Top & Bs & Ts & Old & Fresh & Warm & Group & Unique & Bounds).
destruct(Ybg s bs _ _ spec Old InSpec)as(pre & q & post & Eq & (_ & Slot) & Size & Str).
rewrite Slot in Field;injection Field as <-.
assert(InQ:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt).
destruct(proj1 Group q InQ)as(Ready & Sep).
assert(Keep:forall b len a,owns b len ->YA b len a ->memory t a=memory s a).
{ intros b len a O Cell;destruct(Bounds b len O)as(L & W & Hi).
exact(YjU s t hp q key val rv Ready H Max M T K V Run b len a L W Hi(proj1(YeZ _ _)Sep b len O)Cell). }
split;[split|exact Keep].
- unfold Yj;apply(Keep tx 72);[left;left;right;auto|].
unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros aw Aw off InOff.
destruct(Ybg s tx _ _ peer Fresh InP)as(xs & r & ys & Er & (_ & Other) & Width & Stride).
change(Yj s tx(record_offset peer)=Word(Yv r))in Other;rewrite Other in Aw;injection Aw as <-.
assert(InR:List.In r((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Er;apply in_elt).
pose proof(proj1(proj1 Group r InR))as Good.
assert(Ne:Yv q<>Yv r).
{ intro E;rewrite Eq in Unique;repeat rewrite <-app_assoc in Unique;rewrite map_app in Unique;cbn[map]in Unique.
apply(List.NoDup_remove_2(map Yv pre)(map Yv(post++fs++ws))(Yv q)Unique).
rewrite <-map_app,E;apply in_map;apply in_or_app;right;cbn;apply in_or_app;right;apply in_or_app;left;rewrite Er;apply in_elt. }
pose proof(proj2 Group q r InQ InR Ne)as Apart.
destruct Good as(L & W & Wide & Live);assert(Seg:YV r(Yv r)88)by(left;auto).
destruct(Ycu s hp _ _ _ _ Live L Wide _ _ Seg)as(Low & Len & Hi).
unfold Yj;eapply(YjU s t hp q key val rv Ready H Max M T K V Run(Yv r)88 _ Low Len Hi(proj1(YeZ _ _)Apart _ _ Seg)).
unfold YA;assert(off+8<=88)by(cbn in InOff;lia);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QdAU.

Module QdAV.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Import QYu QhA QjO QgC QVJ QeU Qc4 QjS QbM Qcb QCf.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Import Q6U QuG QaR QaG QaA QAh QYP QbW Qcb QbC QFv Qjj QmF Qd2 Qem.
Import QAH QON Q6f.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qes Q6V QqU QaIo.
Import QapZ QUI QlY Qrx QAH QiW Qac QU.
Import QchZ QXn.
Import QaE1 QaO QaT QdAU.
Theorem YkEj {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr ret peer:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
List.In peer tx_rows ->mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
YaLA s t tx peer /\forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros owns InPeer M Inv Addr Run.
pose proof(proj1 Inv)as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _ & Block & _).
assert(Member:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ _ YaC Block Member)as(xs & q & ys & Eq & (Slot & _) ).
destruct(Yoj s t bs(Yv q)ret(proj1 M)Bs Slot Run)as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as <-.
pose proof(Yq8 s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Inv)as Ie.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(D:Yj en bs(record_offset YaC)=Word(Yv q))by(change(Yj(Yl en)bs 72=Word(Yv q));rewrite Entry;exact(proj2 Slot)).
destruct(YhLZ en fin bs pl rows n bo arr tx log buf msg fence first packet stop YaC _ addr(n2w 1)rv peer InPeer Member D T K V Me(proj1 Ie)Body)as((Aw & Fields) & Kept).
split.
- split.
+ change(Yj(Yl t)tx(record_offset peer)=Yj(Yl s)tx(record_offset peer));rewrite Exit,<-Entry;exact Aw.
+ intros aw AwSlot off I;change(Yj(Yl t)aw off=Yj(Yl s)aw off);rewrite Exit,<-Entry;refine(Fields aw _ off I).
change(Yj(Yl en)tx(record_offset peer)=Word aw);rewrite Entry;exact AwSlot.
- intros b len a O Cell;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;exact(Kept b len a O Cell).
Qed.
End QdAV.

Module QdAW.
Import Qas.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QF3 Qcb QbM QjS.
Import QhA QAn.
Import Qalu Qes QaR QaA QaG Qas QbC QqY Qrc QqU.
Import Qfn QbXu.
Import QXn Qbf QbW QU QY QZ QbI Qbm.
Import QaE1 QaO QaT.
Theorem YhvK input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv peer:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
List.In peer tx_rows ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaD=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YF)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
YaLA en last tx peer /\forall b len a,owns b len ->YA b len a ->lo<=w2n a ->memory last a=memory en a.
Proof.
intros owns InP;pose proof(YLM peer InP)as Fit;intros D start At Nib lo L F I U P Inv Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base;pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(proj1 Inv)as(hp & os & fs & ws & Hp & Al & Hi & BsFit & TxFit & MF & Fst & Top & Bg & Tg & Br & Tr & Warm & Gr & ND & Bounds).
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End;apply(YjH en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in *;try assumption;lia. }
split.
- split.
+ unfold Yj;apply Old;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+ intros aw Slot off InOff.
destruct(Ybg en tx _ _ peer Tr InP)as(xs & q & ys & Eq & (_ & Field) & W & Stride).
change(Yj en tx(record_offset peer)=Word(Yv q))in Field;rewrite Slot in Field;injection Field as ->.
assert(Q:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Q)as((V & Wd & Wide & Live) & Apart).
assert(Seg:YV q(Yv q)88)by(left;auto).
destruct(Ycu en hp _ _ _ _ Live V Wide _ _ Seg)as(Lb & Min & End).
assert(Prefix:owns(n2w 88)(w2n bs+80-88)).
{ left;left;left;unfold Ybp;right;right;right;right;right;auto. }
pose proof(Apart _ _ _ _ Prefix Seg)as Clear;unfold YS in Clear;change(w2n(n2w 88:word 64))with 88 in Clear.
assert(Off:off+8<=88)by(cbn in InOff;lia). unfold Yj;apply Old;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros b len a B[L0 E]Lo;destruct(Bounds b len B)as(_ & _ & End);apply Old;lia.
Qed.
End QdAW.

Module QdAX.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Import QYu QhA QjO QgC QVJ QeU Qc4 QjS QbM Qcb QCf.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Import Q6U QuG QaR QaG QaA QAh QYP QbW Qcb QbC QFv Qjj QmF Qd2 Qem.
Import QAH QON Q6f.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qes Q6V QqU QaIo.
Import QapZ QUI QlY Qrx QAH QiW Qac QaO QU.
Import QaLL Qip Qcp.
Import SourceSemantics Parameters.
Import QajF QaTJ QQA Qdj QbR Qcs Qan Qaj Qai QaW.
Import Qfn Q9f QbJz QaLL Qa2Z QUI Qip.
Import QbGo QbJA QXn.
Import QaE1 QaO QaT QdAV QdAW.
Theorem YjdB input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret peer:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
List.In peer tx_rows ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out block_lookup_tail s ->
FLOOKUP(globals s)YaD=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YF)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->YhJ s aw addr ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
YaLA s t tx peer /\forall b len a,owns b len ->YA b len a ->lo<=w2n a ->memory t a=memory s a.
Proof.
intros owns InPeer D start Root At Nib lo L F I U P Init Arg Slot Row Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Root At)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Ms.
destruct(YoL block_lookup_tail s s t addr ret(reached_root _ _) (proj1 Ms)Arg Run)as[Eq|(en & fin & before & last & rv & Mark & Entry & In & Exec & Next & _ & Visit & RunW & Exit)].
- split;[split|].
+ exact(f_equal(fun z=>Yj z tx(record_offset peer))Eq).
+ intros q Sq off O;exact(f_equal(fun z=>Yj z q off)Eq).
+ intros b len a Own Cell Lo;exact(f_equal(fun z=>memory z a)Eq).
- assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
pose proof(Yq8 s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Init)as Te.
destruct(YkEj en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr rv peer InPeer Me Te In Exec)as((Aw & Fields) & MarkW).
assert(SlotE:Yj en tx 16=Word aw)by(change(Yj(Yl en)tx 16=Word aw);now rewrite Entry).
assert(RowE:YhJ en aw addr)by(change(YhJ(Yl en)aw addr);rewrite Entry;exact Row).
destruct(Yc43 en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw rv Me Te In SlotE RowE Exec)as(Tf & _).
pose proof(Yn _ _ _ _ _ _ At Visit)as To.
assert(Nb:FLOOKUP(globals before)YaD=Some(ValWord nib)).
{ rewrite(YkW input ctxt s0 k out before _ D Root To),<-(YkW input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(YaN _ _ _ _ Visit)as Time;rewrite Run,RunW in Time;cbn[snd]in Time.
destruct(YhvK input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret peer InPeer D(Yn _ _ _ _ _ _ Root To)Nb L F I U P
(Yq8 fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next Tf)RunW ltac:(lia))as((Bw & Later) & WitW).
assert(Bf:Yj before tx(record_offset peer)=Yj fin tx(record_offset peer))by(exact(f_equal(fun z=>Yj z tx(record_offset peer))Next)).
split;[split|].
+ change(Yj(Yl t)tx(record_offset peer)=Yj(Yl s)tx(record_offset peer));rewrite Exit,<-Entry;exact(eq_trans Bw(eq_trans Bf Aw)).
+ intros q Sq off O;change(Yj(Yl t)q off=Yj(Yl s)q off);rewrite Exit,<-Entry.
assert(Se:Yj en tx(record_offset peer)=Word q)by(change(Yj(Yl en)tx(record_offset peer)=Word q);rewrite Entry;exact Sq).
exact(eq_trans(Later q(eq_trans Bf(eq_trans Aw Se))off O)(eq_trans(f_equal(fun z=>Yj z q off)Next)(Fields q Se off O))).
+ intros b len a Own Cell Lo;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
exact(eq_trans(WitW b len a Own Cell Lo)(eq_trans(f_equal(fun z=>memory z a)Next)(MarkW b len a Own Cell))).
Qed.
End QdAX.

Module QdAY.
Import Qas.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QF3 Qcb QbM QjS.
Import QhA QAn.
Import Qalu Qes QaR QaA QaG Qas QbC QqY Qrc QqU.
Import Qbf Qbm Qaun Qvd QG QXn QZ Qac Qab.
Import QaE1 QaO QaT.
Theorem Yi8r {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns rv spec:
List.In spec tx_rows ->
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial(Yhh false)s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
evaluate(Yhh false,s)=(Some(panSem.Return rv),t) ->
YaLA s t tx spec /\forall a,88<=w2n a ->(w2n a+8<=w2n bs \/ (w2n a+8<=w2n arr+128 /\(w2n a+8<=w2n buf \/w2n buf+64<=w2n a))) ->memory t a=memory s a.
Proof.
intros Member;pose proof(YLM spec Member)as Fit;intros M Base Root Low Before Hi Align KB(Rt & hp & parts & records & zones & old & fresh & index & H & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & Rest)Run.
destruct Rt as(h & os & fs & ws & Ph & Al & Max & BTx & Tx & Fence & After & Top & _).
unfold Yo in Ph,H;rewrite H in Ph;injection Ph as <-.
set(prefix:=w2n arr+128-88).
set(pinned:=fun b k=>YLc bs tx(old++fresh)b k \/(b=n2w 88 /\k=prefix)).
assert(IdxEnd:w2n(Yv index)+88<=w2n hp)by(exact(proj2(Yc1 s hp index _ _ Ready(or_introl(conj eq_refl eq_refl))))).
assert(Range:forall b k,YtV pinned buf b k ->88<=w2n b /\24<=k /\w2n b+k<=w2n hp).
{ intros b k[[[(-> & ->)|[(-> & ->)|(q & In & Seg)]]|(-> & ->)]|(-> & ->)].
- change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
- unfold sourceBase in Low;lia.
- destruct(proj1(proj1 G q In))as(L & W & Wide & Live);exact(Ycu s hp _ _ _ _ Live L Wide b k Seg).
- unfold prefix;change(w2n(n2w 88:word 64))with 88;lia.
- unfold sourceBase in Low;lia. }
assert(Away:Yat(YtV pinned buf)index)by(intros b k q m[[A|(-> & ->)]|A]Seg;[exact(Apart _ _ _ _ A Seg)|left;unfold prefix;change(w2n(n2w 88:word 64))with 88;pose proof(Yc1 s hp index q m Ready Seg);lia|exact(Scratch _ _ _ _ A Seg)]).
destruct(Yac8 initial s t hp index buf rv pinned M Base Root H Al ltac:(lia)Max Width Ready Away Range Align ltac:(pose proof(w2n_lt tx);lia)KB Name Run)
as(top & arrays & _ & _ & _ & _ & _ & _ & Words).
split.
- split.
+ unfold Yj;apply(Words tx 72);[left;right;left;auto|unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia|right;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
+ intros aw Slot off In.
destruct(Ybg s tx _ _ spec Tr Member)as(xs & q & ys & Eq & (_ & Field) & W & Str).
change(Yj s tx(record_offset spec)=Word(Yv q))in Field;rewrite Slot in Field;injection Field as ->.
assert(Q:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(Seg:YV q(Yv q)88)by(left;auto).
assert(Pin:pinned(Yv q)88)by(left;right;right;exists q;auto).
destruct(Range _ _(or_introl Pin))as(_ & _ & End).
assert(Own:Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx buf 64).
{ left;unfold Ybp;cbn[YoM Ypo];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
unfold Yj;apply(Words _ _ _ Pin);assert(off+8<=88)by(cbn in In;lia).
* unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
* rewrite Yq by(pose proof(w2n_lt hp);lia);destruct(proj2(proj1 G q Q)_ _ _ _ Own Seg);[right|left];lia.
- intros a Lo[End|(End & Outside)].
+ apply(Words(n2w 88)(w2n bs+80-88));[left;left;auto|unfold YA;change(w2n(n2w 88:word 64))with 88;lia|left;lia].
+ apply(Words(n2w 88)prefix);[right;auto|unfold YA,prefix;change(w2n(n2w 88:word 64))with 88;lia|exact Outside].
Qed.
End QdAY.

Module QblP.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Import QYu QhA QjO QgC QVJ QeU Qc4 QjS QbM Qcb QCf.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Import Q6U QuG QaR QaG QaA QAh QYP QbW Qcb QbC QFv Qjj QmF Qd2 Qem.
Import QAH QON Q6f.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qes Q6V QqU QaIo.
Import QapZ QUI QlY Qrx QAH QiW Qac QaO QU.
Import QaLL Qip Qcp.
Import SourceSemantics Parameters.
Import QajF QaTJ QQA Qdj QbR Qcs Qan Qaj Qai QaW.
Import Qa1S QKs Qvd.
Import alignment.
Import Qfn Q9f Qa6P QbOl QbC1 Qau.
Import Qvv Qbeu QbOm.
Import QaE1 QaO QaT QdAX QdAY.
Theorem YjbG input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret peer:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
List.In peer tx_rows ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out(Yq2 false)s ->
FLOOKUP(globals s)YaD=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YF)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Tables s ->Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->YhJ s aw addr ->Ya s(strlit "kb")buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->
evaluate(Yq2 false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YaLA s t tx peer.
Proof.
intros owns Tables InPeer D start Root At Nib lo L F I U P Init Arg Slot Row KB Low Hi Align Run Cut.
pose proof(Yn _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(C:code s=Yi)by exact(YN _ _(proj1 M)_ _ Full).
assert(Frame:forall u v,Yl v=Yl u ->Tables u ->Tables v).
{ intros u v Eq;exact(Yq8 u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq). }
destruct(Yamc false _ s s t addr buf ret C(reached_root _ _)Arg KB Run)
as(g & m & a & z & v & G & En & Ga & Read & A & After & Key & Alloc & Exit & Cl & Time).
assert(Sg:Yj g tx 16=Word aw)by(change(Yj(Yl g)tx 16=Word aw);now rewrite En).
assert(Rg:YhJ g aw addr)by(change(YhJ(Yl g)aw addr);rewrite En;exact Row).
assert(Ng:FLOOKUP(globals g)YaD=Some(ValWord nib))by(change(FLOOKUP(globals(Yl g))YaD=Some(ValWord nib));now rewrite En).
pose proof(YcpB input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root
(Yn _ _ _ _ _ _ At G)Ng L F I U P(Frame s g En Init)Ga Sg Rg Read ltac:(lia))as Ready.
destruct(YjdB input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v peer InPeer D Root
(Yn _ _ _ _ _ _ At G)Ng L F I U P(Frame s g En Init)Ga Sg Rg Read ltac:(lia))as(Rd & Rw).
assert(B:sourceBase<=w2n bs)by(unfold lo in L;change(w2n YF)with 2701132496 in L;unfold sourceBase;lia).
destruct(Yi8r start a z bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ret peer InPeer M(Yad _ _ _ D)(Yn _ _ _ _ _ _ Full A)B Low Hi Align Key(Frame m a After Ready)Alloc)as(Ad & Aw).
exact(YccW s g t tx peer(Ydc5 s g tx peer En)(YccW g m t tx peer Rd(YccW m a t tx peer(Ydc5 m a tx peer After)(YccW a z t tx peer Ad(Ydc5 z t tx peer Exit))))).
Qed.
End QblP.

Module Qa3e.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Import QYu QhA QjO QgC QVJ QeU Qc4 QjS QbM Qcb QCf.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Import Q6U QuG QaR QaG QaA QAh QYP QbW Qcb QbC QFv Qjj QmF Qd2 Qem.
Import QAH QON Q6f.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qes Q6V QqU QaIo.
Import QapZ QUI QlY Qrx QAH QiW Qac QaO QU.
Import QaLL Qip Qcp.
Import SourceSemantics Parameters.
Import QajF QaTJ QQA Qdj QbR Qcs Qan Qaj Qai QaW.
Import Qa1S QKs Qvd.
Import Qa8x QaQ4 QaWK Q3n Qew QhO.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import alignment.
Import Qfn Q9f QaVc Qba2.
Import Qvv QbeJ.
Import QaO QaT QaE1 QblP Qb5 Qbn Qas QZ.
Theorem YeAr input ctxt s0 k out x en t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret peer:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
List.In peer tx_rows ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out Ydw x ->reached Ydw x index_body en ->
FLOOKUP(globals en)Ybz=Some(ValWord buf) ->FLOOKUP(globals en)YaD=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YF)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Tables en ->
aligned 3 buf ->YbA en msg ->
evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->(Tables t /\YbA t msg) /\YaLA en t tx peer.
Proof.
intros owns Tables InPeer D start Root Scan At KB Nib lo L F I Low Hi U P Capture Rx Init Align Stable Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Root Scan)as Sx.
pose proof(Yn _ _ _ _ _ _ Scan At)as Out.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sx At))as Me.
assert(Frame:forall u v,Yl v=Yl u ->Tables u ->Tables v).
{ intros u v Eq;exact(Yq8 u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq). }
set(Inv:=fun u=>(Tables u /\YbA u msg) /\YaLA en u tx peer).
assert(Transfer:forall u v,Yl v=Yl u ->Inv u ->Inv v)by(intros u v E((Tu & Su) & O);exact(conj(conj(Frame u v E Tu)(Ynm u v msg E Su))(YccW en u v tx peer O(Ydc5 u v tx peer E)))).
assert(Id:forall a:state 64 HostMemory.HostMemory,Yl(Yl a)=Yl a)by(intros[];reflexivity).
apply(Transfer(Yl t)t(eq_sym(Id t))).
refine(YceB en buf Inv Me _ _ t ret KB(Transfer en _(Id en) (conj(conj Init Stable)(Ydc5 en en tx peer eq_refl)))Run).
- intros p a b Piece Reach Key Ev Ta.
pose proof(path_mapped _ _ _ _ Me Reach)as Ma.
split;[exact(proj1(YKu a b buf p Piece(proj1 Ma)Key ltac:(pose proof(w2n_lt tx);lia)Ev))|].
apply(Transfer b _(Id b));destruct(Transfer(Yl a)a(eq_sym(Id a))Ta)as((Ta' & Sa) & O).
destruct(YaBJ a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta' Ev)as(Tb & Fd & Words).
split;[exact(conj Tb(Yanr a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta' Sa Ev))|].
apply(YccW en a b tx peer O).
assert(Own:owns buf 64)by(left;left;left;unfold Ybp;cbn[YoM Ypo];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]).
exact(YlBi a b bs tx msg fence first owns buf 64 peer InPeer(proj1 Ta')Own ltac:(lia)Hi Words).
- intros a b v Reach Key Ta Ev.
destruct(YaL0 start x en a bs pl rows n bo arr tx log buf msg fence first packet stop M Sx At Reach Capture Rx(proj1 Init)KB Hi)
as(addr & aw & Arg & Slot & Row).
pose proof(Yn _ _ _ _ _ _ Out Reach)as OA.
assert(Na:FLOOKUP(globals a)YaD=Some(ValWord nib)).
{ rewrite(YkW input ctxt s0 k out a _ D Root OA),
<-(YkW input ctxt s0 k out en _ D Root Out);exact Nib. }
change(reached index_body en(Yq2 false)a)in Reach.
pose proof(YaN _ _ _ _ Reach)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
apply(Transfer b _(Id b));destruct(Transfer(Yl a)a(eq_sym(Id a))Ta)as((Ta' & Sa) & O).
split;[exact(YeAW input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root OA Na L F I U P Ta' Arg Slot Row Key Low Hi Align Sa Ev ltac:(lia))|].
exact(YccW en a b tx peer O(YjbG input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v peer InPeer D Root OA Na L F I U P Ta' Arg Slot Row Key Low Hi Align Ev ltac:(lia))).
Qed.
End Qa3e.

Module QbgC.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q5e QcE Qf2 QaY.
Import Q3T Qac QmM Qd3.
Import QrJ Q94 Qak QY Qkr Qqq QaL QfB QQ Qae Qaa Qad QaF Qat.
Import Qbd Q23 Qe4 Qam QJ Qaf.
Import Qc7 Q3n QaP Qdr Qbw QapV.
Import Qazj QM0 Qbs Qab.
Import QaHT Qew QdF Q21.
Import QaHV QbtR QKs Qs5 QaM.
Section BuilderIndex.
Context {F:Type}(storage:bool)(start:state 64 F)(buf:word 64)(P Q:state 64 F->Prop).
Local Abbreviation index_body:=(builder_index_body storage).
Definition Yb6l p:=forall s t rv,reached index_body start p s ->Ya s(strlit "kb")buf ->
P(Yl s) ->evaluate(p,s)=(Some(panSem.Return rv),t) ->Q(Yl t).
Hypothesis Hit:forall u,P u ->Q u.
Hypothesis M:mapped start.
Hypothesis Key:forall p s t,YAK p ->reached index_body start p s ->Ya s(strlit "kb")buf ->
evaluate(p,s)=(None,t) ->P(Yl s) ->locals t=locals s /\P(Yl t).
Hypothesis Miss:Yb6l(Yq2 storage).
Lemma YhQ0 p q:YAK p ->falls_through p=true ->Yb6l q ->Yb6l(Seq p q).
Proof.
intros Piece Fall Next s t rv At K Live Run;destruct(YaB _ _ _ _ _ Fall Run)as(mid & Put & Tail).
destruct(Key p s mid Piece(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))K Put Live)as(L & G).
apply(Next mid t rv(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Put)));[unfold Ya;rewrite L;exact K|exact G|exact Tail].
Qed.
Lemma YhQ1 retshape args g e:
Yb6l(DecCall(strlit "m")retshape(strlit "htab_get")args(Seq(If g(panLang.Return e)Skip)(Yq2 storage))).
Proof.
intros s t rv At K Live Run;destruct(YeE _ _ _ _ _ _ _ _ _ _ At Run)as(vs & body & ls & rt & val & mid & last & Args & Look & Enter & Get & Post & Tail & Exit & Cl).
rewrite(YN _ _(proj1 M)_ _ At)in Look;lookup_merge_table_body Look(Yh guestFn_htab_get).
pose proof(YAJ _ mid val(YN _ _(proj1 M)_ _ Enter)Get)as Frame.
lazymatch type of Tail with evaluate(_,?x)=_=>set(pre:=x)in * end.
assert(Fr:Yl pre=Yl s)by(exact Frame);rewrite Exit.
destruct(Yb03 _ _ _ _ _ _ _ _ Post Tail)as[H|(Visit & Body)].
- rewrite H,Fr;now apply Hit.
- apply(Miss pre last rv Visit);[unfold pre,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K|now rewrite Fr|exact Body].
Qed.
End BuilderIndex.

Theorem YbDk {F}storage(start:state 64 F)(buf:word 64)(P Q:state 64 F->Prop):
(forall u,P u ->Q u) ->mapped start ->
(forall p s t,YAK p ->reached(builder_index_body storage)start p s ->Ya s(strlit "kb")buf ->
evaluate(p,s)=(None,t) ->P(Yl s) ->locals t=locals s /\P(Yl t)) ->
Yb6l storage start buf P Q(Yq2 storage) ->
forall t rv,FLOOKUP(globals start)Ybz=Some(ValWord buf) ->
P(Yl start) ->evaluate(builder_index_body storage,start)=(Some(panSem.Return rv),t) ->Q(Yl t).
Proof.
intros Hit M Key Miss t rv B Live Run.
assert(At:reached(builder_index_body storage)start(builder_index_body storage)start)by(apply reached_root).
destruct storage;cbn[builder_index_body]in At,Run.
all:destruct(YES _ _ _ _ _ _ _ _ _ At Run)as(x & last & Read & _ & Visit & Tail).
all:destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & z & R & E & Final).
all:rewrite Read in R;injection R as <-;rewrite Tail in E;injection E as <-.
all:change(FLOOKUP(globals start)Ybz=Some x)in Read;rewrite B in Read;injection Read as <-.
all:rewrite Final;change(Q(Yl last)).
all:lazymatch type of Tail with evaluate(?q,?en)=_=>
lazymatch type of Miss with Yb6l ?mode _ _ _ _ _=>
assert(Prefix:Yb6l mode start buf P Q q);
[|exact(Prefix en last rv Visit(YaS _ _ _)Live Tail)]end end.
all:repeat first[solve[eapply YhQ1;[exact Hit|exact M|exact Miss]]|
eapply YhQ0;[exact Key|unfold YAK;auto 6|reflexivity|]].
Qed.
End QbgC.

Module QbgD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QasT Qes QUI QXn QaR QQ QG Qaa Qac Qab QN QT Qaf QJ Qm8 QbR Qaz Qzu QC4 Qei QdF Qym QiW Qak Qa6 Qaj.
Open Scope N_scope.
Local Abbreviation body := (Yh guestFn_get_code).
Import QaI Q9b Qas QaA QaG Qbf Qarn QcT QfT QaxT Qmy Qaq Qar QaT Qa9 Qbx QbW Qad QY Qa4 QZ QaO QU QbC QkQ Qbm QbI QaL.
Import lemmas.
Import QaHt Q78 Qpv Qt4 Q18 QIu.
Import QTq QaEy Qf8 Qbn Qb5 QbT QbX Qas QZ QdV.
Import alignment.
Import Qmy Qk2 QhU Qe2 QrJ Q78.
Import SourceSemantics Parameters.
Import QaI Qae Qds Qah QxM.
Import Qaz4 QarM QaBl QaAQ QnS QpL QnP Qd2.

Import Q6F Qaun Qa6P Qbeu Qvd Qfn Qeb QaLI QaL QaSu Qx1 Qas QZ Qcb Qc4 QaEb QvM QbM QaKC Qix QyA.
Local Abbreviation allocation:=(Yhh false).
Import QaQ4 Q3n QaVc Q18 ProtectedGlobal QaA Qbf QbW Qbb Qbn Qbm QaO.
Import QWn.
Theorem YbBF {F}(s t:state 64 F)p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
YAK p ->mapped s ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
evaluate(p,s)=(None,t) ->forall X,YAy s bs X ->YAy t bs X.
Proof.
intros owns Piece M K Low Hi Plain Run X Cov.
destruct(YaBJ s t p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece M K Low Hi Plain Run)as(Final & Fd & Words).
destruct Plain as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & SI & Rest).
assert(Gl:globals t=globals s).
{ apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _(Yvk k 5)p _ s t _(proj1 M)Run).
destruct Piece as[->|[->| ->]];reflexivity. }
assert(Own:Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx buf 64).
{ left;unfold Ybp;cbn[YoM Ypo];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(Same:forall r,Yay s hp r ->(forall b len,YV r b len ->YS buf 64 b len) ->YAQ t(Yv r)=YAQ s(Yv r)).
{ intros r Rdy A;assert(S:YV r(Yv r)88)by(left;auto).
pose proof(Yc1 s hp r _ _ Rdy S)as(_ & End);specialize(A _ _ S).
assert(W:forall off,List.In off[0;8;32;40;48;80] ->Yj t(Yv r)off=Yj s(Yv r)off).
{ intros off O;unfold Yj;apply Words;assert(off+8<=88)by(cbn in O;lia);rewrite Yq by(pose proof(w2n_lt hp);lia);unfold YS in A;lia. }
unfold YAQ,YMC;repeat rewrite W by(cbn;tauto);reflexivity. }
intros h r P0 Rt Slot;assert(Select:exists q,Yay s hp q /\Yv q=Yv r /\(Yj s bs 72=Word(Yv q) \/FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv q))) /\(forall b len,YV q b len ->YS buf 64 b len)).
{ destruct Slot as[Bd|Ix].
- assert(Member:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ _ YaC B Member)as(xs & q & ys & Eq & Bind & _).
assert(Q:List.In q old)by(rewrite Eq;apply in_elt);assert(InQ:List.In q(old++fresh))by(apply in_or_app;now left).
pose proof(proj2 Bind)as S;change(Yj s bs 72=Word(Yv q))in S.
assert(Kept:Yj t bs 72=Yj s bs 72)by(unfold Yj;apply Words;rewrite Yq by(pose proof(w2n_lt tx);lia);left;lia).
exists q;split;[exact(Strong q InQ(or_introl Q))|split;[congruence|split;[now left|intros b len S0;exact(proj2(proj1 G q InQ)buf 64 b len Own S0)]]].
- rewrite Gl,Name in Ix;injection Ix as E;exists ix;split;[exact Ready|split;[exact E|split;[now right|intros b len S;exact(Scratch buf 64 b len(conj eq_refl eq_refl)S)]]]. }
destruct Select as(q & Q & Id & Old & Away).
assert(E:r=q)by(rewrite <-(Yqh t h r(YaO t h r Rt)),<-Id,(Same q Q Away);exact(Yqh s hp q(YaO s hp q Q))).
subst r;exact(Cov hp q H Q Old).
Qed.
End QbgD.

Module QbnE.
Import Qxh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QasT Qes QUI QXn QaR QQ QG Qaa Qac Qab QN QT Qaf QJ Qm8 QbR Qaz Qzu QC4 Qei QdF Qym QiW Qak Qa6 Qaj.
Open Scope N_scope.
Local Abbreviation body := (Yh guestFn_get_code).
Import QaI Q9b Qas QaA QaG Qbf Qarn QcT QfT QaxT Qmy Qaq Qar QaT Qa9 Qbx QbW Qad QY Qa4 QZ QaO QU QbC QkQ Qbm QbI QaL.
Import lemmas.
Import QaHt Q78 Qpv Qt4 Q18 QIu.
Import QTq QaEy Qf8 Qbn Qb5 QbT QbX Qas QZ QdV.
Import alignment.
Import Qmy Qk2 QhU Qe2 QrJ Q78.
Import SourceSemantics Parameters.
Import QaI Qae Qds Qah QxM.
Import Qaz4 QarM QaBl QaAQ QnS QpL QnP Qd2.

Import Q6F Qaun Qa6P Qbeu Qvd Qfn Qeb QaLI QaL QaSu Qx1 Qas QZ Qcb Qc4 QaEb QvM QbM QaKC Qix QyA.
Local Abbreviation allocation:=(Yhh false).
Import QaQ4 Q3n QaVc Q18 ProtectedGlobal QaA Qbf QbW Qbb Qbn Qbm QaO.
Import QWn Qzi QK0 Qbf7 QCI QbA QiI.
Theorem Yd7n {F}(s t:state 64 F)p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first(X:word 64->N->Prop):
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
YAK p ->mapped s ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
X buf 64 ->YAy s bs X ->
YdB s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yld X s dir packet) ->
YLt s dir buf ->evaluate(p,s)=(None,t) ->
YdB t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yld X t dir packet) /\Yq0 s t /\ YLt t dir buf /\Y8(memory t)tx 40=Y8(memory s)tx 40.
Proof.
intros owns Piece M K Low Hi Xb Cov Init Span Run.
pose proof(Y7K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as PlainStorage.
pose proof(proj1(Yfl3 s t p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X packet Piece M K Low Hi Xb Cov PlainStorage Run))as Next.
pose proof(Yd7 s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as Plain.
destruct(YaBJ s t p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece M K Low Hi Plain Run)as(Final & Fd & Words).
destruct Init as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & SI & Floor & Limit & Regions & (Heat & (origin & registry & R & Group & Accounts & Private) & item & Named & Width60 & Ready60 & Guard) & IX).
destruct Accounts as(_ & Addr & AC);destruct(YI1 s hp dir _ _ AC)as(ks & ns & ord & half & AT).
assert(Gl:globals t=globals s).
{ apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _(Yvk k 5)p _ s t _(proj1 M)Run).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Stop:Yo t hp)by(unfold Yo;rewrite Gl;exact H).
pose proof(proj2 Group)as(_ & _ & _ & _ & _ & _ & Al & Max).
assert(Ret:Yay t hp item).
{ destruct Ready60 as(Base & WidthI & Wide & Live);split;[exact Base|split;[exact WidthI|split;[exact Wide|]]].
apply(Yfr s t hp hp _ _ _(table_lanes item)_ Live(N.le_refl _)WidthI eq_refl Dom Byte).
intros b len a Seg C;apply Words;specialize(Span hp item H Named(conj Base(conj WidthI(conj Wide Live)))b len Seg);unfold YA in C;lia. }
split;[|split;[exact(YatX s t hp hp item H Named Ready60 ltac:(now rewrite Gl)Ret)|split]].
- refine(YaY1 t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns X hp parts records zones item Next _ _ Width60(conj Ret Guard));[|now rewrite Gl].
refine(YoN s t hp hp dir parts parts records zones Dir M Dom Byte Stop(N.le_refl _)(or_introl eq_refl)(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))Gl)_).
intros b len Part a C;apply Words.
pose proof(Y2o X origin s hp dir registry R ks ns ord half parts records zones packet buf 64 Group AT Dir Xb(proj1(proj2(proj2(proj2 Regions))))b len(or_intror Part))as Away.
unfold YA,YS in *;lia.
- apply(Yb37 t dir buf hp item);[now rewrite Gl|exact Ret|exact(Span hp item H Named Ready60)].
- unfold Y8;rewrite(Words(tx+n2w 40)%w);[reflexivity|].
destruct Runtime as(h & os & fs & ws & _ & _ & _ & _ & Tx & _).
rewrite Yq by(pose proof(w2n_lt fence);lia);lia.
Qed.
End QbnE.

Module Qa0b.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Import QYu QhA QjO QgC QVJ QeU Qc4 QjS QbM Qcb QCf.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Import Q6U QuG QaR QaG QaA QAh QYP QbW Qcb QbC QFv Qjj QmF Qd2 Qem.
Import QAH QON Q6f.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qes Q6V QqU QaIo.
Import QapZ QUI QlY Qrx QAH QiW Qac QaO QU.
Import QaLL Qip Qcp.
Import SourceSemantics Parameters.
Import QajF QaTJ QQA Qdj QbR Qcs Qan Qaj Qai QaW.
Import Qa1S QKs Qvd.
Import Qa8x QaQ4 QaWK Q3n Qew QhO.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import alignment.
Import Qfn Q9f QaVc Qba2.
Import Qvv QbeJ.
Import QaO QaT QaE1 QblP Qb5 Qbn Qas QZ.
Import QWn QbgC QyA Qix.
Import QaBV QbaT QDZ.
Import QaFC QK0 Qzi QaHu QaLM QMP Qxh QbA QbjH QbgD QbnE.
Theorem Ygam input ctxt s0 k out x en t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret(X:word 64->N->Prop)prefix:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u Y=>YdB u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yld Y u dir packet) /\ YLt u dir buf /\YrR u bs /\Y8(memory u)tx 40=Y8(memory en)tx 40 /\Yq0 en u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out Ydw x ->reached Ydw x index_body en ->
FLOOKUP(globals en)Ybz=Some(ValWord buf) ->FLOOKUP(globals en)YaD=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YF)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->
Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->YAy en bs X ->Reg en X ->
aligned 3 buf ->YbA en msg ->evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists Y:word 64->N->Prop,(forall b len,X b len ->Y b len) /\(Yje en bs tx msg owns X ->Yje t bs tx msg owns Y) /\YAy t bs Y /\Reg t Y.
Proof.
intros owns Reg D start Root Scan At KB Nib lo L F I Low Hi U P Capture Rx Xb Xp Wide Cov Initial Align Stable Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Root Scan)as Sx;pose proof(Yn _ _ _ _ _ _ Scan At)as Out.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sx At))as Me.
set(Pre:=fun a=>Reg a X /\(Yje en bs tx msg owns X ->Yje a bs tx msg owns X) /\YAy a bs X /\YbA a msg).
set(Post:=fun a=>exists Y:word 64->N->Prop,(forall b len,X b len ->Y b len) /\(Yje en bs tx msg owns X ->Yje a bs tx msg owns Y) /\YAy a bs Y /\Reg a Y).
assert(RegFrame:forall u v Y,Yl v=Yl u ->Reg u Y ->Reg v Y).
{ intros u v Y E(T & Span & S & W & OrU);split;[exact(YHG u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y E T)|].
exact(conj(YaCz u v dir buf E Span)(conj(YKc u v bs E S)(conj(eq_trans(f_equal(fun z=>Y8(memory z)tx 40)E)W)(YDH en u v OrU(YB5 u v E))))). }
assert(Fr:forall a b,Yl b=Yl a ->Pre a ->Pre b).
{ intros a b E(T & Cx & Mk & A);refine(conj(RegFrame a b X E T)(conj(fun Ce=>YQF a b bs tx msg owns X E(Cx Ce))(conj(Yazw a b bs X E Mk)(Ynm a b msg E A)))). }
assert(After:forall a b,Yl b=Yl a ->Post a ->Post b).
{ intros a b E(Y & Ext & Cx & C & T);exists Y;exact(conj Ext(conj(fun Ce=>YQF a b bs tx msg owns Y E(Cx Ce))(conj(Yazw a b bs Y E C)(RegFrame a b Y E T)))). }
assert(Id:forall a:state 64 HostMemory.HostMemory,Yl(Yl a)=Yl a)by(intros[];reflexivity).
apply(After(Yl t)t(eq_sym(Id t))).
refine(YbDk false en buf Pre Post _ Me _ _ t ret KB(Fr en _(Id en)(conj Initial(conj(fun Ce=>Ce)(conj Cov Stable))))Run).
- intros a(T & Trk & I0 & _);exists X;exact(conj(fun b len O=>O)(conj Trk(conj I0 T))).
- intros p a b Piece Reach Key Ev Ta;pose proof(path_mapped _ _ _ _ Me Reach)as Ma.
split;[exact(proj1(YKu a b buf p Piece(proj1 Ma)Key ltac:(pose proof(w2n_lt tx);lia)Ev))|].
apply(Fr b _(Id b));destruct(Fr(Yl a)a(eq_sym(Id a))Ta)as((Ra & SpanA & SepA & WA & OrA) & Trk & Ca & Sa).
destruct(Yd7n a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi Xb Ca Ra SpanA Ev)as(Ib & Origin & SpanB & WB).
pose proof(Yd7 a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)as Ta0.
pose proof(YbBF a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta0 Ev)as Adv.
pose proof(Adv X Ca)as Cb.
assert(SepB:YrR b bs).
{ apply(Yao3 a b bs Origin);[|exact(Yach b bs tx msg fence first owns(proj1 Ib))|exact SepA].
intros h r P0 R0 S0 W CW;exact(Adv W CW h r P0 R0 S0). }
assert(Rb:Reg b X)by(exact(conj Ib(conj SpanB(conj SepB(conj(eq_trans WB WA)(YDH en a b OrA Origin)))))).
refine(conj Rb(conj _(conj Cb(Yanr a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi(Yd7 a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)Sa Ev)))).
intro Ce;exact(YbBE a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi(Yd7 a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)Ev(Trk Ce)).
- intros a b v Reach Key Ta Ev.
destruct(YaL0 start x en a bs pl rows n bo arr tx log buf msg fence first packet stop M Sx At Reach Capture Rx(proj1(proj1 Initial))KB Hi)
as(addr & aw & Arg & Slot & Row).
pose proof(Yn _ _ _ _ _ _ Out Reach)as OA.
assert(Na:FLOOKUP(globals a)YaD=Some(ValWord nib))by(rewrite(YkW input ctxt s0 k out a _ D Root OA),<-(YkW input ctxt s0 k out en _ D Root Out);exact Nib).
change(reached index_body en(Yq2 false)a)in Reach;pose proof(YaN _ _ _ _ Reach)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
apply(After b _(Id b));destruct(Fr(Yl a)a(eq_sym(Id a))Ta)as((Ra & SpanA & SepA & WA & OrA) & Trk & Ca & Sa).
destruct(YjbF input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix D Root OA Na L F I U P Xb Xp Wide(fun h r H R S=>Ca h r H R(or_introl S))(fun h r H R N=>Ca h r H R(or_intror N))Ra Sa Arg Slot Row Key Low Hi Align SpanA SepA Ev ltac:(lia))as(Origin & SpanB & SepB & WB & Y & Ext & Step & Covered & Done).
exists Y;exact(conj Ext(conj(fun Ce=>Step(Trk Ce))(conj Covered(conj Done(conj SpanB(conj SepB(conj(eq_trans WB WA)(YDH en a b OrA Origin)))))))).
Qed.
End Qa0b.

Module QaTQ.
Import Qxh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QasT Qes QUI QXn QaR QQ QG Qaa Qac Qab QN QT Qaf QJ Qm8 QbR Qaz Qzu QC4 Qei QdF Qym QiW Qak Qa6 Qaj.
Open Scope N_scope.
Local Abbreviation body := (Yh guestFn_get_code).
Import QaI Q9b Qas QaA QaG Qbf Qarn QcT QfT QaxT Qmy Qaq Qar QaT Qa9 Qbx QbW Qad QY Qa4 QZ QaO QU QbC QkQ Qbm QbI QaL.
Import lemmas.
Import QaHt Q78 Qpv Qt4 Q18 QIu.
Import QTq QaEy Qf8 Qbn Qb5 QbT QbX Qas QZ QdV.
Import alignment.
Import Qmy Qk2 QhU Qe2 QrJ Q78.
Import SourceSemantics Parameters.
Import QaI Qae Qds Qah QxM.
Import Qaz4 QarM QaBl QaEb QaAQ Qix QyA QnS QpL QnP Qd2.
Import QaKC.
Import QK0 QaPV QNj Qbf7 Qzi QCI QiI QbA QbM.
Theorem Yeiw {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv(X Y:word 64->N->Prop):
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let key:=YE bs in
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->
Yah bs tx ->w2n key+52<=w2n arr+128 ->
X key 52 ->(forall hp r,Yo s hp ->Ybb s hp r ->Yj s tx 40=Word(Yv r) ->forall b len,YV r b len ->X b len) ->
YdB s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yld X s dir packet) ->
YLt s dir buf ->
w2n key+52<=w2n dir ->w2n dir<=w2n buf ->w2n buf<=w2n tx ->w2n buf<=w2n(Y8(memory s)tx 40) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
(forall hp top,Yo s hp ->Yo t top ->Yblt hp top X Y) ->
YdB t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yld Y t dir packet) /\ Yq0 s t /\ YLt t dir buf /\ Y8(memory t)tx 40=Y8(memory s)tx 40.
Proof.
intros owns key M Sk Order Early Xkey Cover Initial Span KeyFloor DirBuf BufTx RowFloor Run Ext.
pose proof(Y7K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Initial)as Storage.
pose proof(Yd7 s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Storage)as Plain.
pose proof(Yeiz s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y packet M Sk Order Early Xkey Cover Storage Run Ext)as Next.
destruct Initial as(Runtime & hp & parts & records & zones & old & fresh & ix & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & IXapart & Scratch & SI & Floor & Limit & Regions & (Heat & (origin & registry & R & Group & Accounts & Private) & item & Named & Width60 & Ready60 & Guard) & IX).
destruct(Yh5h s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp item rv M Sk Plain H Named Ready60
(Span hp item H Named Ready60)KeyFloor DirBuf BufTx RowFloor Run)as(top & Pt & Al & Grow & NamedT & Live & Words).
destruct Runtime as(h & os & fs & ws & Ptr & A & L & BT & TF & FM & MF & FP & _ & Ts & _).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
destruct Order as(Before & After);change(w2n key+64<=w2n tx)in After.
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybg s tx _ _ spec T Member)as(xs & q & ys & Eq & Slot & W & Str).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_or_app;right;now left).
destruct(proj1 G q InQ)as(Row & Apart).
assert(Safe:forall p size,YV q p size ->YS key 52 p size).
{ intros p size S;pose proof(Apart key 64 p size ltac:(apply Qf8.active_key_region)S)as Ap.
unfold YS in *;lia. }
destruct(YaM6 s t hp tx key q rv M H A L Sk ltac:(lia)ltac:(pose proof(w2n_lt fence);lia)Ts Slot Row Safe Run)as(Top & KeptName & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct Accounts as(_ & Base & AC);destruct(YI1 s hp dir _ _ AC)as(ks & ns & ord & half & AT).
split;cycle 1.
{ split;[exact(YatX s t hp top item H Named Ready60 NamedT Live)|].
split;[exact(Yb37 t dir buf top item NamedT Live(Span hp item H Named Ready60))|].
unfold Y8;rewrite(Keep tx 72(tx+n2w 40)%w);[reflexivity| |lia| |right;lia| |].
- destruct(proj1 G q InQ)as((Lq & _)& _);destruct Dir as(_ & _ & LD & _);lia.
- lia.
- intros c k S;exact(Apart tx 72 c k(or_intror(conj eq_refl eq_refl))S).
- unfold YA;rewrite Yq by(pose proof(w2n_lt fence);lia);lia. }
refine(YaY1 t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns Y top parts records zones item Next _ NamedT Width60(conj Live Guard)).
refine(YoN s t hp top dir parts parts records zones Dir M Dom Byte Pt(proj1 Grow)(or_introl eq_refl)KeptName _).
intros p len Piece a Cell;assert(Phys:YabI s hp dir registry R ks ns ord half parts records zones p len)by(now right).
destruct(Yalx X origin s hp dir registry R ks ns ord half parts records zones packet Group AT Dir p len Phys)as(Low & Width' & End).
apply(Keep p len a Low Width' End);[| |exact Cell].
- destruct Regions as(_ & _ & _ & _ & KeyPart);exact(Y2o X origin s hp dir registry R ks ns ord half parts records zones packet key 52 Group AT Dir Xkey KeyPart p len Phys).
- intros c k S;exact(Y2o X origin s hp dir registry R ks ns ord half parts records zones packet c k Group AT Dir(Cover hp q H Row(proj2 Slot)c k S)(Sep q InQ c k S)p len Phys).
Qed.
End QaTQ.

Module QaPl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qaq9 Qaq QaI Qad QZ Qar QaL QbJ Qcg QG QQ QT QN QJ Qaf Qaa Qac Qab QU Qae QaxS Qaum QahT QavL QYj QatW QavK Qd2 Qc4 QeU Q2K QbT QIu QarJ QC4 Qaqp QaiP QiW Qvd QdF.
Open Scope N_scope.
Import QaAP QaR QAh QaT Qa9 QaO Qbm QaI Qem Qas Qaqo Qd2 Qbx Qbb QaG Qdp QmA QeU QbW QY Qcb Qbn.
Import Qpv QXn QaA4 Qayn.
Import QaBB QawL QNs QgC QjG QahT.
Import QhX QMW Qazl QavM QhO QbM QayO Qah QhW QdU.
Import QqU QaDM QaA QjO.
Import Qes QUI QaAk QaEz Qiw QeP Qa3 Qei Qfo.
Import QaAA QaMT Qfn Q9f.
Import Qix QyA.
Import Qawp.
Import QWn QaLg.
Import QaBV QDZ QaMU.
Import QsV QaFC QK0 Qzi QaHu QaLM QMP Qxh QbA QaXQ Qa00.
Definition named_storage_index_covered {F}(s:state 64 F)(X:word 64->N->Prop):=
forall hp st,Yo s hp ->FLOOKUP(globals s)(Yae true)=Some(ValWord(Yv st)) ->
Yay s hp st ->forall b len,YV st b len ->X b len.
Import QAk.

 
Theorem Yi9e {F}(start en b x z:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(wanted:word 64->Prop)(seed:word 64->N->Prop)(Carry:state 64 F->Prop):
let Reg:=fun u X=>YOd u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X /\Ydc u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u /\YbA u msg) /\YnK x u tx /\forall a,wanted a ->memory u a=memory x a in
let Inv2:=fun u=>Inv u /\Carry u in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybk en ->
reached Ybk en YbG b ->reached YbG b Ydw x ->
(forall a,wanted a ->104<=w2n a /\w2n a+8<=floor) ->sourceBase<=w2n msg ->Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->Tables x ->YbA x msg ->
(forall u v,Yl v=Yl u ->Carry u ->Carry v) ->
(forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)Ysj ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->
reached Ydw x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Inv u ->Inv z ->Carry u ->Carry z) ->Carry x ->
YlA Ydw x Inv2(Yvy Yd7Q) ->
evaluate(Ydw,x)=(None,z) ->Inv2 z.
Proof.
intros Reg Tables Inv Inv2 M Base Root Build Scan Range Low Rx Capture Init Stable CF CV Cx Rest Run.
pose proof(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build Scan)))as C.
assert(Frame:forall u v,Yl v=Yl u ->Inv u ->Inv v).
{ intros u v E(((X & Inc & T) & Su) & (Slot & Fields) & Early);split;[split;[exists X;split;[exact Inc|];destruct T as[T Mk];split;[exact(Yav5 u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E T)|exact(YyA u v bs tx buf arr msg owns X E Mk)]|exact(Ynm u v msg E Su)]|].
split;[split|];[change(Yj(Yl v)tx 16=Yj x tx 16);now rewrite E|intros aw H off I;change(Yj(Yl v)aw off=Yj x aw off);rewrite E;exact(Fields aw H off I)|].
intros a W;change(memory(Yl v)a=memory x a);rewrite E;exact(Early a W). }
assert(Frame2:forall u v,Yl v=Yl u ->Inv2 u ->Inv2 v)by(intros u v E[I0 C0];exact(conj(Frame u v E I0)(CF u v E C0))).
assert(Fns:YlA Ydw x Inv2 account_scan_writer).
{ intros site caller f args body ls rt Here Call Allowed Entry last rv Exec Pre.
unfold account_scan_writer in Allowed;apply Bool.orb_true_iff in Allowed as[Other|Vec];[exact(Rest _ _ _ _ _ _ _ Here Call Other Entry _ _ Exec Pre)|].
destruct Pre as[Pre CPre].
pose proof(YeP Ydw x site caller f args body ls rt(Yac _ _ _ _ Here)Call Entry)as At.
destruct Entry as(vs & Args & Look & _);rewrite(YcV _ _ _ _ C Here)in Look.
unfold Yvy in Vec;apply existsb_exists in Vec as(name & Ns & Eq);apply bool_decide_spec in Eq;subst name.
assert(Target:List.In(f,body)Ysj).
{ change(List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]))in Ns;destruct Ns as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Look(Yh guestFn_add_balance_change)|lookup_merge_table_body Look(Yh guestFn_add_nonce_change)|lookup_merge_table_body Look(Yh guestFn_add_code_change)|lookup_merge_table_body Look(Yh guestFn_bal_remove_change)];cbn[Ysj List.In];auto. }
set(u:=set_locals ls(dec_clock caller))in *.
destruct(Frame(Yl caller)u eq_refl Pre)as((Avail & Su) & Ret & Early).
destruct Avail as(X & Inc & Facts).
destruct(proj1 Facts)as(Strong & Span & Apart & ReadFloor & CovIx).
pose proof(Yd7 u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as T.
destruct(YYu u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T)as(Group & Cat).
pose proof(Yd74 start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv X M Base Root Target Look Build Scan At Exec Low Strong Rx Capture Ret)as Next.
destruct(YfmJ start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv X M Base Root Target Look Build Scan At Exec Low Strong Rx Capture Ret Span)as(Origin & SpanT & Word).
pose proof(YceI start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec Low T Rx Capture Ret)as Adv.
assert(SepT:YrR last bs).
{ apply(Yao3 u last bs Origin);[|exact(Yach last bs tx msg fence first owns(proj1 Next))|exact Apart].
intros h r P R S W CW;exact(Adv W CW h r P R S). }
assert(FloorT:w2n buf<=w2n(Y8(memory last)tx 40))by(now rewrite Word).
assert(Good:Reg last X)by(exact(conj Next(conj SpanT(conj SepT(conj FloorT(YaPB u last X X Origin(fun _ _ O=>O)CovIx)))))).
destruct(Yc8g start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec Group Cat Rx Capture Ret)as(Keep & Slot & Fields).
enough(Old:Inv last).
{ split;[exact(Frame last(Yl last)eq_refl Old)|exact(CF last(Yl last)eq_refl(CV u last f vs body ls rt rv Target Look At Exec(Frame(Yl caller)u eq_refl Pre)Old(CF(Yl caller)u eq_refl CPre)))]. }
split;[split;[exists X;split;[exact Inc|];split;[exact Good|destruct(proj2 Facts)as(Mk & Buf & Prefix & Index & LC);split;[exact(Yd76 start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv X M Base Root Target Look Build Scan At Exec Low T Rx Capture Ret Mk)|exact(conj Buf(conj Prefix(conj(YceI start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec Low T Rx Capture Ret X Index)(Yd75 start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec Low T Rx Capture Ret X LC))))]]|exact(Yg2h start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec T Su Rx Capture Ret)]|split;[split|]].
- exact(eq_trans Slot(proj1 Ret)).
- intros aw H off I;rewrite(Fields aw ltac:(now rewrite(proj1 Ret))off I);exact(proj2 Ret aw H off I).
- intros a W;destruct(Range a W)as(L & U);exact(eq_trans(Keep a L U)(Early a W)). }
assert(Calls:YlA Ydw x Inv2(fun f=>Yvy scan_readers f ||account_scan_writer f)).
{ intros site caller f args body ls rt Here Call Allowed Entry last rv Exec Pre.
apply Bool.orb_true_iff in Allowed as[Reader|Writer];[|exact(Fns _ _ _ _ _ _ _ Here Call Writer Entry _ _ Exec Pre)].
eapply(Ye4J Ydw x Inv2[]C);[intros site0 caller0 f0 args0 body0 ls0 rt0 R0 C0 Bad;discriminate Bad|exact Here|exact Call|apply Bool.orb_true_iff;now left|exact Entry|exact Exec|exact Pre]. }
apply(Frame2(Yl z)z eq_refl).
apply(Y0R Ydw x Inv2 C(fun _=>false)_ Calls ltac:(intros p Bad;discriminate Bad)_ checked_account_scan_writers _ _ _(lr0 _ _)Run Logic.I).
apply(Frame2 x(Yl x)eq_refl);split;[split;[exact(conj Init Stable)|split;[split;intros;reflexivity|intros;reflexivity]]|exact Cx].
Qed.
End QaPl.
