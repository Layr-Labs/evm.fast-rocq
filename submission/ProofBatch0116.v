From Candidate Require Import ProofBatch0035 ProofBatch0095 ProofBatch0097 ProofBatch0096 ProofBatch0098 ProofBatch0103 ProofBatch0090 ProofBatch0054 ProofBatch0000 ProofBatch0034 ProofBatch0007 ProofBatch0001 ProofBatch0055 ProofBatch0024 ProofBatch0039 ProofBatch0047 ProofBatch0065 ProofBatch0002 ProofBatch0013 ProofBatch0080 ProofBatch0057 ProofBatch0109 ProofBatch0093 ProofBatch0094 ProofBatch0067 ProofBatch0003 ProofBatch0111 ProofBatch0115 ProofBatch0006 ProofBatch0084 ProofBatch0051 ProofBatch0085 ProofBatch0056 ProofBatch0092 ProofBatch0040 ProofBatch0086 ProofBatch0077 ProofBatch0011 ProofBatch0099 ProofBatch0100 ProofBatch0102 ProofBatch0014 ProofBatch0062 ProofBatch0073 ProofBatch0021 ProofBatch0023 ProofBatch0036 ProofBatch0032 ProofBatch0066 ProofBatch0004 ProofBatch0022 ProofBatch0076 ProofBatch0082 ProofBatch0081 ProofBatch0058 ProofBatch0012 ProofBatch0089 ProofBatch0078 ProofBatch0105 ProofBatch0068 ProofBatch0019 ProofBatch0005 ProofBatch0010 ProofBatch0063 ProofBatch0046 ProofBatch0009 ProofBatch0028 ProofBatch0070 ProofBatch0079 ProofBatch0075 ProofBatch0043 ProofBatch0108 ProofBatch0101 ProofBatch0083 ProofBatch0026 ProofBatch0025 ProofBatch0091 ProofBatch0113 ProofBatch0114 ProofBatch0110 ProofBatch0044 ProofBatch0088 ProofBatch0071 ProofBatch0072 ProofBatch0060 ProofBatch0104 ProofBatch0049 ProofBatch0053 ProofBatch0038 ProofBatch0061 ProofBatch0029 ProofBatch0018 ProofBatch0037 ProofBatch0042 ProofBatch0050 ProofBatch0052 ProofBatch0020 ProofBatch0059 ProofBatch0045 ProofBatch0030 ProofBatch0069 ProofBatch0041 ProofBatch0106 ProofBatch0112 ProofBatch0074 ProofBatch0107 ProofBatch0064 ProofBatch0087 ProofBatch0008 ProofBatch0017 ProofBatch0031 ProofBatch0033.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation SubmissionModel NatE Challenge Observations.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.coretypes Require option.
From InitE.Baseline Require Submission.
From Stdlib Require Relations ZArith.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.combin Require combin.
From InitE Require Parameters.
Module QcBY.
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
Import Qbc QbaF QbmX Qah QaV QbX Qaj Qnl QCi QbcC QW6 Qbyd Qfg Qbbr Qyu Q7I QbcB QbcQ QbnY QbmS QDp QE4 Qas QT QU Qe0 QbW Qan Qao QaE QQ Qa9 QYK Qac Qai QJ Qab QY QaQ QN QG Qa6 Qc2T Qc1u Qbmv QI2 QcBX QcAd Qc9w Qc3f QcAJ Qay.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Theorem Yheh head region tab ws input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let C:=Yfy o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_is_account_alive)en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->YeR ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yal bs tx ->Ya en(strlit "addr")target ->aligned 3 target ->let Held:=fun st:state 64 HostMemory.HostMemory=>exists owns,Y7 st bs tx msg fence first owns/\owns target 24 in 88<=w2n ws ->w2n ws+40<=w2n bs ->Ya6 start ws ->Held en ->C en ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->Ygf head bs tab ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf en ->band_state head bs tx msg fence first region tab log buf z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held Low End Work(owns&R&Own)Live Run Outer KeyGap LogBuf EndBuf Prior.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)by(intros x y;exact(YlG o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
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
assert(Rx:Y7 x bs tx msg fence first owns)by(exact(Yje en x _ _ _ _ _ _ R eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))).
destruct(YWy x bs tx msg fence first target(ex_intro _ owns(conj Rx Own))Al Read)as(Tk&Bk).
pose proof(YaP _ _ _ _ At)as T;rewrite B in T;cbn[snd]in T.
pose proof(optional_band input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first head region tab buf D(reached_trans _ _ _ _ _ _ Sys At)U P B ltac:(lia)Sponge target(or_intror(conj Tk Bk))eq_refl(proj1 Ix)Outer KeyGap LogBuf EndBuf(band_state_frame head en x bs tx msg fence first region tab log buf eq_refl Prior))as Keep.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YI _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdD _(Yb3 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
refine(Yhd3 head y _ bs tx msg fence first region tab log buf Outer(proj2 Order)EndBuf _ Keep).
refine(conj(f_equal snd Data)(conj Dom(conj Byte _)));intros;exact(f_equal(fun mem=>mem _) (f_equal fst Data:memory last=memory u)).
Qed.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Context(head:S)(region:word 64->N->Prop)(tab:word 64).
Definition Yhei(start:S)kb(post last:S)ev rec ca o:Prop:=exists v final,reached after_sender post YU6 v/\Ya v(strlit "contract_address")ca/\ Live ev rec(ev+n2w 112)%w v/\ (storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb/\band_state head bs tx msg fence first region tab log buf v) /\ (forall q,w2n rec<=w2n q ->memory v q=memory post q) /\ (exists owns,Y7 v bs tx msg fence first owns/\owns ca 24) /\ evaluate(YU6,v)=(o,final) /\Yj last=Yj final.
Theorem Yhej input ctxt s0 k sys lower kb post last ev rec ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys after_sender post ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->aligned 3 ca -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->Ygf head bs tab ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->Yhef s bs pl rows n bo arr tx log buf address msg fence first lo head region tab start kb post last ev rec ca o ->Yhei start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow Outer KeyGap LogBuf EndBuf(u&w&fin&_&_&_&At&Key&L& (LayoutX&Res) &_&High& (owns&R&Own) &Run&Exit).
destruct(YgYa w fin o ca(path_mapped _ _ _ _ M At)Key Flow Run)as(ls&z&val&final&Visit&Addr&Read&Tail&Arg&Eval&End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "alive")val(set_locals(locals w)z)).
destruct(YkM s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:YeR ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa6.YdC in E;change(dimword 64)with 18446744073709551616 in*;lia. }
pose proof(YlG s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(YgYv input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al(ex_intro _ owns(conj(YhO w en bs tx msg fence first owns eq_refl R)Own))Le Read)as((more&Rz&Oz) &Lz&Keep).
exists v,final;refine(conj(reached_trans _ _ _ _ _ _ At Tail)(conj Arg(conj _(conj _(conj _(conj _(conj Eval(eq_trans Exit End)))))))).
- exact(YlG s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ z v Fr Gap Cls Before After eq_refl eq_refl eq_refl Lz).
- destruct LayoutX as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Ylq w ws bs item(proj1 Cx)Placed)as(Low&Top).
pose proof Layout as(w0&q&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof L as((_& ((_&C) &_) &_) &_).
destruct(live_cache_unique w ws item w0 q(proj1 Cx)(proj1(C w0 q kb Cache)))as(-> & ->).
assert(Band:Yr8 en z ws bs).
{ exact(YgyL ws input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al Low Top Work(ex_intro _ owns(conj(YhO w en bs tx msg fence first owns eq_refl R)Own))Le Read). }
split.
2:{ refine(band_state_frame head z v bs tx msg fence first region tab log buf eq_refl _).
exact(Yheh head region tab ws input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al Low Top Work(ex_intro _ owns(conj(YhO w en bs tx msg fence first owns eq_refl R)Own))Le Read Outer KeyGap LogBuf EndBuf(band_state_frame head w en bs tx msg fence first region tab log buf eq_refl Res)). }
change(storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb).
pose proof(YlG s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ z v Fr Gap Cls Before After eq_refl eq_refl eq_refl Lz)as((_& ((Rv&Cv) &_) &_) &_).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cv ws item kb Cache)(conj Gap0(Rv rows0 Alive))))))).
apply(Yhn w v ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
intros q0 Low0 High0;exact(Band q0 ltac:(lia)High0).
- intros q Q;exact(eq_trans(Keep q Q)(High q(N.le_trans _ _ _(YcS s ev rec St)Q))).
- exists more;exact(conj(YhO z v bs tx msg fence first more eq_refl Rz)Oz).
Qed.
End Loss.
End QcBY.
Module QcBZ.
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
Import QbcS QFV QW6 Qbye QGM Qbbt Q7I Qbmv QI2 QDp Qas QZ QU Qao Q62 QaE QQ Qac QJ Qab QY QaQ QN Qc2U Qbyf Qc1u Qc9w Qc3f QcAz Qay QcBY.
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
Context(head:S)(region:word 64->N->Prop)(tab:word 64).
Definition Yhek(start:S)kb(post last:S)ev rec ca o:Prop:=exists v final,reached after_sender post YHi v/\Ya v(strlit "contract_address")ca/\ Live ev rec(ev+n2w 112)%w v/\(storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb/\band_state head bs tx msg fence first region tab log buf v) /\ (forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yl v ev i=Yl post ev i) /\ (exists owns,Y7 v bs tx msg fence first owns/\owns ca 24) /\ evaluate(YHi,v)=(o,final) /\Yj last=Yj final.
Theorem Yhel start kb post last ev rec ca o:mapped post ->YH ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->Ygf head bs tab ->w2n(YD bs)+64<=w2n tx ->w2n buf<=w2n tx ->Yhei s bs pl rows n bo arr tx log buf address msg fence first lo head region tab start kb post last ev rec ca o -> (exists v,Live ev rec(ev+n2w 112)%w v/\(storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb/\band_state head bs tx msg fence first region tab log buf v) /\(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yl v ev i=Yl post ev i) /\YwW ev rec v last/\refund_path v last) \/Yhek start kb post last ev rec ca o.
Proof.
intros M Fr Gap Before After F Outer Order EndBuf(v&final&At&Key&L&Lv&High& (owns&R&Own) &Run&Exit).
pose proof(proj1(proj2(proj1(proj1 L))))as St.
assert(Self:gas_step v v ev)by(repeat split;intros;reflexivity).
destruct(YgZB ev v v final o(path_mapped _ _ _ _ M At)(proj1(proj1 St)) (reached_root _ _)Self(fun _ _=>eq_refl)F Run)as[(G&D&B&W)|(u&stop&Site&Move&Loc&Tail&End)].
- left;exists v.
destruct(YSO post v v ev rec Fr Gap High Self)as(Rec&Fields).
refine(conj L(conj Lv(conj Rec(conj Fields _)))).
assert(Back:YwW ev rec v final).
{ refine(YgXJ ev rec Fr Gap v final G D B _ St).
intros a Away;apply W;intros i I;apply Away;cbn[Ykh List.In]in*;tauto. }
split;[|exact(refund_trans v final last(YhJ3 v final ev Fr(conj G(conj D(conj B W))))(YC7 final last Exit))].
exact(YxD ev rec v final last Back(YLd ev rec final last Exit(proj1(proj1 Back)))).
- right;exists u,stop.
destruct(YgYz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec v u Fr Gap Before After Move L)as(Lu&_&Hold).
destruct(YSO post v u ev rec Fr Gap High Move)as(Rec&Fields).
pose proof(Y0u start v u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(YhJ3 v u ev Fr Move) (proj1 Lv))as StoredU.
pose proof(Yhdy head v u bs tx msg fence first region tab log buf Outer Order EndBuf(YhJ3 v u ev Fr Move) (proj2 Lv))as Held.
refine(conj(reached_trans _ _ _ _ _ _ At Site)(conj _(conj Lu(conj(conj StoredU Held)(conj Rec(conj Fields(conj _(conj Tail(eq_trans Exit End))))))))).
+unfold Ya;rewrite Loc by(left;reflexivity);exact Key.
+exists owns;exact(conj(Hold owns R)Own).
Qed.
End Loss.
End QcBZ.
Module QcBa.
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
Import QbaF Qfg Qyu QbcX QbmX QE4 Qah QaV Qaj Qfn QCi QbcS QFV QW6 Qbyf Qbyg QbcZ Qbbr Q7I QbcB QDp QbWT Qas QZ QT QU Qky QbW Qan Qao QaE QQ Qa9 QYK Qac Qai QJ Qab QY QaQ QN QG Qa6 Qc2V Qc9w Qc3f QcAz Qay QcBZ QcA1 Qc9x Qc9u.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Definition deploy_checks:=match Yh guestFn_account_deployable with|DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Local Lemma deploy_entry:Yh guestFn_account_deployable=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.
Theorem Yhem head region tab input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let C:=Yfy o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_account_deployable)en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->YeR ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yal bs tx ->Ya en(strlit "addr")target ->aligned 3 target ->let Held:=fun st:state 64 HostMemory.HostMemory=>exists owns,Y7 st bs tx msg fence first owns/\owns target 24 in storage_layout start en bs pl rows n bo arr tx log buf address msg fence first lo kb ->Held en ->C en ->evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->Ygf head bs tab ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf en ->exists x last,reached(Yh guestFn_account_deployable)en deploy_checks x/\Ya x(strlit "addr")target/\ Held x/\C x/\(storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb/\band_state head bs tx msg fence first region tab log buf x) /\(forall q,w2n rec<=w2n q ->memory x q=memory en q) /\ evaluate(deploy_checks,x)=(Some(panSem.Return ret),last) /\Yj z=Yj last.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held Stored(owns&R&Own)Live Run Outer KeyGap LogBuf EndBuf Prior.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
assert(Move:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->C x ->C y)by(intros x y;exact(YlG o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x y Fr Fit Clear Before After)).
rewrite deploy_entry in Visit,Run|-*.
destruct(Yff _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 M),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in*end.
pose proof(Move en e eq_refl eq_refl eq_refl Live)as Le.
destruct(YgZN input ctxt s0 k sys e mid value lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target D Sys(reached_trans _ _ _ _ _ _ Visit ReadSite)U P Time Sponge Before After Fr Fit Clear Layout Order eq_refl Al(ex_intro _ owns(conj(YhO en e bs tx msg fence first owns eq_refl R)Own))Le Get)as((more&Rm&Om) &Lm&High).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
exists x,last;refine(conj Post(conj _(conj _(conj _(conj _(conj High(conj Tail Frame))))))).
- unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr.
- exists more;exact(conj(YhO mid x bs tx msg fence first more eq_refl Rm)Om).
- exact(Move mid x eq_refl eq_refl eq_refl Lm).
- destruct Stored as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Ylq en ws bs item(proj1 Cx)Placed)as(Low&Top).
pose proof Le as((_&_& ((Ix&_) &_) &_) &_).
destruct(YWy e bs tx msg fence first target(ex_intro _ owns(conj(YhO en e bs tx msg fence first owns eq_refl R)Own))Al(proj2(proj2 Ix)))as(Tk&Bk).
pose proof(reached_trans _ _ _ _ _ _ Visit ReadSite)as At.
pose proof(YaP _ _ _ _ At)as T;rewrite Get in T;cbn[snd]in T.
split.
2:{ destruct(band_state_frame head en e bs tx msg fence first region tab log buf eq_refl Prior)as(Re&Old).
destruct(YhcY input ctxt s0 k e mid value lower tab buf log region bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys At)U P Get(N.le_trans _ _ _ Time T) (proj1 Ix)Sponge target Tk Bk eq_refl Re(YyY _ _ _ _ _ _ Outer Old)KeyGap LogBuf EndBuf)as(Rmid&Band).
exact(band_state_frame head mid x bs tx msg fence first region tab log buf eq_refl(conj Rmid(YIn _ _ _ _ _ _ _ Old Band))). }
pose proof Layout as(w0&q&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof Live as((_& ((_&Src) &_) &_) &_).
destruct(live_cache_unique en ws item w0 q(proj1 Cx)(proj1(Src w0 q kb Cache)))as(-> & ->).
pose proof(Move mid x eq_refl eq_refl eq_refl Lm)as((_& ((Rv&Cv) &_) &_) &_).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cv ws item kb Cache)(conj Gap0(Rv rows0 Alive))))))).
apply(Yhn en x ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
pose proof(Ygw4 input ctxt s0 k lower sys e mid ws bs pl rows n bo arr tx log builder msg fence first target value D M0 Sys At U P Low Top(proj1 Ix)Work Sponge Tk Bk eq_refl Get(N.le_trans _ _ _ Time T))as Band.
intros q0 Low0 High0;exact(Band q0 ltac:(lia)High0).
Qed.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Context(head:S)(region:word 64->N->Prop)(tab:word 64).
Definition Yhen(start:S)kb(post last:S)ev rec ca o:Prop:=exists x exit z v final,reached after_sender post deploy_checks x/\Ya x(strlit "addr")ca/\ Live ev rec(ev+n2w 112)%w x/\(storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb/\band_state head bs tx msg fence first region tab log buf x) /\ (forall q,w2n rec<=w2n q<w2n ev ->memory x q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yl x ev i=Yl post ev i) /\ (exists owns,Y7 x bs tx msg fence first owns/\owns ca 24) /\ evaluate(deploy_checks,x)=(Some(panSem.Return v),exit) /\ Yj z=Yj exit/\reached after_sender post gc_t2 z/\ Ya z(strlit "contract_address")ca/\FLOOKUP(locals z)(strlit "deployable")=Some v/\ evaluate(gc_t2,z)=(o,final) /\Yj last=Yj final.
Theorem Yheo input ctxt s0 k sys lower kb post last ev rec ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys after_sender post ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->aligned 3 ca -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->Ygf head bs tab ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->Yhek s bs pl rows n bo arr tx log buf address msg fence first lo head region tab start kb post last ev rec ca o ->Yhen start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow Outer KeyGap LogBuf EndBuf(w&fin&At&Key&L& (Stored&Res) &Rec&Fields& (owns&R&Own) &Run&Exit).
destruct(YgZQ w fin o ca(path_mapped _ _ _ _ M At)Key Flow Run)as(ls&z&val&final&Visit&Addr&Read&Tail&Arg&Eval&End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "deployable")val(set_locals(locals w)z)).
destruct(YkM s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:YeR ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa6.YdC in E;change(dimword 64)with 18446744073709551616 in*;lia. }
pose proof(YlG s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(Yhem head region tab input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al(QbWT.YjO start w en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Stored) (ex_intro _ owns(conj(YhO w en bs tx msg fence first owns eq_refl R)Own))Le Read Outer KeyGap LogBuf EndBuf(band_state_frame head w en bs tx msg fence first region tab log buf eq_refl Res))as(x&exit&SiteX&KeyX&Held&Lx& (Sx&Rx0) &Keep&Rest&Done).
pose proof(conj Sx Rx0)as StoredX.
assert(Self:gas_step x x ev)by(repeat split;intros;reflexivity).
destruct(YSO w x x ev rec Fr Gap Keep Self)as(Rx&Fx).
exists x,exit,v,val,final.
refine(conj _(conj KeyX(conj Lx(conj StoredX(conj _(conj _(conj Held(conj Rest(conj Done(conj _(conj Arg(conj _(conj Eval(eq_trans Exit End)))))))))))))).
- exact(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit SiteX)).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
- exact(reached_trans _ _ _ _ _ _ At Tail).
- unfold v;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Loss.
End QcBa.
Module QcBb.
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
Import Qjo Qbcb Qbcj Qbci Qno QaV QnN Qkl QCi QbcS QFV QW6 QbaF Qbyh Qbcg Qfg Qbbr Qyu Q7I QbcB Qbck QbmS QDp Qbcn QE4 Qas QZ QT QU Qky QbW Qan Qao QaE QQ QYK Qac Qai QJ Qab Qaj QY QaQ QN QG Qa6 Qc2W Qb3 Qbna Qc9w Qc3f QcAz Qay QcBW QcBa Qaa.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Theorem Yhep head region tab ws item input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let C:=Yfy o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_ws_storage_root_of)en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->YeR ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->YbS o ws item kb bs pl rows n bo arr tx log builder msg fence first ->C en ->evaluate(Yh guestFn_ws_storage_root_of,en)=(Some(panSem.Return ret),z) ->Ycb en z bs tx msg fence first ->Ygf head bs tab ->w2n(YD bs)+64<=w2n log ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf en ->band_state head bs tx msg fence first region tab log buf z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Source(((Regions&Cell) & ((Rows&Cache) &Links) &Tables&Target) &Buf&Ga)Run.
destruct Layout as(w&q&items&Work&_&Placed&_&Original&_).
destruct(live_cache_unique o ws item w q(proj1 Source)(proj1 Original))as(-> & ->).
pose proof(Ylq o ws bs item(proj1 Original)Placed)as(_&Bound).
assert(Floor:w2n ws<=w2n bs)by lia.
destruct Work as(Front&_&_&nib&Nib&Below).
pose proof(eq_trans(Yka input ctxt s0 k sys _ en D Sys Visit)Nib)as Now.
pose proof(YaP _ _ _ _ Visit)as End;rewrite Run in End;cbn[snd]in End.
destruct(Yfq en ev rec(proj1 Cell))as(sp&Sp&Low&Cap).
pose proof(proj1(proj1(proj1 Tables)))as(hp&_&_&_&H&Al&Lim&Bt&Tf&Fm&Mf&Fh&_).
destruct(YgZp input ctxt s0 k en z lower ws hp nib sp rec ret D(reached_trans _ _ _ _ _ _ Sys Visit)U P ltac:(lia)H Al ltac:(lia)Front Now Below Run Low Cap Sp)as(stop&Out).
intros Pass Seed KeyGap EndBuf(Rx&Old);split;[exact(Pass _ Rx)|].
intros q I;rewrite<- (Old q I).
apply(window_low _ _ _ _ _ _ Out);pose proof Seed as(_&_&Bt0&Tk);destruct I as[Range|[->| ->]];try rewrite Yo by(pose proof(w2n_lt tx);lia);lia.
Qed.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Context(head:S)(region:word 64->N->Prop)(tab:word 64).
Definition Yheq(start:S)kb(post last:S)ev rec ca o:Prop:=exists z v final,reached after_sender post gc_t2 z/\Ya z(strlit "contract_address")ca/\ FLOOKUP(locals z)(strlit "deployable")=Some v/\ Live ev rec(ev+n2w 112)%w z/\(storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb/\band_state head bs tx msg fence first region tab log buf z) /\ (forall q,w2n rec<=w2n q<w2n ev ->memory z q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yl z ev i=Yl post ev i) /\ (exists owns,Y7 z bs tx msg fence first owns/\owns ca 24) /\ evaluate(gc_t2,z)=(o,final) /\Yj last=Yj final.
Theorem Yher input ctxt s0 k sys lower kb post last ev rec ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys after_sender post ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->aligned 3 ca ->Ygf head bs tab ->w2n(YD bs)+64<=w2n log ->128<=w2n buf ->w2n buf<=w2n tx ->Yhen s bs pl rows n bo arr tx log buf address msg fence first lo head region tab start kb post last ev rec ca o ->Yheq start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Before After Layout M Fr Gap St Al Seed KeyGap B128 EndBuf(x&exit&z&v&final&At&Key&L& (Stored&Res0) &Rec&Fields& (owns&R&Own) &Run&Ez&To&LocalKey&Val&Tail&End).
destruct(YkM s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:YeR ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa6.YdC in E;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct Stored as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Ylq x ws bs item(proj1 Cx)Placed)as(Low&Top).
pose proof Layout as(w0&q0&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof L as((_& ((_&Src) &_) &_) &_).
destruct(live_cache_unique x ws item w0 q0(proj1 Cx)(proj1(Src w0 q0 kb Cache)))as(-> & ->).
set(C:=Live ev rec(ev+n2w 112)%w).
set(Hold:=fun u:S=>Y7 u bs tx msg fence first owns).
set(Ok:=fun u:S=>C u/\Hold u/\band_state head bs tx msg fence first region tab log buf u/\Yr8 x u ws bs/\forall q,w2n rec<=w2n q ->memory u q=memory x q).
assert(Move:forall a b:S,Yj b=Yj a ->Ok a ->Ok b).
{ intros a b E(I&H&Px&Band&Keep).
refine(conj(YlG s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ a b Fr Gap Cls Before After(f_equal(@Yx HostMemory.HostMemory)E)(f_equal(@memaddrs 64 HostMemory.HostMemory)E)(f_equal(@be 64 HostMemory.HostMemory)E)I) (conj(YhO a b _ _ _ _ _ _ E H)(conj(band_state_frame head a b bs tx msg fence first region tab log buf E Px)(conj _ _)))).
{ intros q LB HB;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Band q LB HB)). }
intros q Q;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Keep q Q)). }
assert(Initial:Ok x)by exact(conj L(conj R(conj Res0(conj(fun _ _ _=>eq_refl)(fun _ _=>eq_refl))))).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Result:Ok exit).
{ destruct(YgZy _ _ _ _ _ _(reached_root _ _) (proj1 Mx)Key Run)as[Same|(m&y&a&b&r&q&Mark&Em&Km&Write&Root&Ea&Read&Eb)].
- exact(Move x exit Same Initial).
- destruct(Move x m Em Initial)as(Lm&Rm&Pm&Bm&High).
pose proof Lm as((_&_& ((Ix&_) &_) &_) &_).
destruct(YWy m bs tx msg fence first ca(ex_intro _ owns(conj Rm Own))Al(proj2(proj2 Ix)))as(_&Kb).
destruct(deploy_mark m y r s ev rec _ bs pl rows n bo arr tx log buf address msg fence first lo ca(path_mapped _ _ _ _ Mx Mark)Before After Fr Gap Cls Km Kb Lm Write)as(Res&Hy&Ly).
pose proof(YgyW ws m y ca r bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ Mx Mark)(proj1 Ix)Kb Km Write Low Top)as By.
pose proof(Yhed m y ca r bs pl rows n bo arr tx log builder msg fence first head region tab buf(path_mapped _ _ _ _ Mx Mark)(proj1 Ix)Kb Km Write Seed KeyGap B128 Pm)as Py.
assert(Oy:Ok y)by exact(conj Ly(conj(Res owns Rm)(conj Py(conj(fun c l h=>eq_trans(By c l h)(Bm c l h))(fun c Q=>eq_trans(Hy c Q)(High c Q)))))).
destruct(Move y a Ea Oy)as(La&Ra&Pa&Ba&Ha).
destruct(root_paid input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Root))U P Time Floor Before After Fr Gap Cls Layout La Read)as(Held&Hb&Lb).
pose proof(YgyV ws item input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Root))U P Time Floor Before After Fr Gap Cls Layout Cache La Read)as Bb.
pose proof(Yhep head region tab ws item input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Root))U P Time Floor Before After Fr Gap Cls Layout Cache La Read Held Seed KeyGap EndBuf Pa)as Pb.
exact(Move b exit Eb(conj Lb(conj(Held owns Ra)(conj Pb(conj(fun c l h=>eq_trans(Bb c l h)(Ba c l h))(fun c Q=>eq_trans(Hb c Q)(Ha c Q))))))). }
destruct(Move exit z Ez Result)as(Lz&Rz&Pz&Bz&Keep).
assert(Self:gas_step z z ev)by(repeat split;intros;reflexivity).
destruct(YSO x z z ev rec Fr Gap Keep Self)as(Rx&Fx).
exists z,v,final;refine(conj To(conj LocalKey(conj Val(conj Lz(conj _(conj _(conj _(conj(ex_intro _ owns(conj Rz Own))(conj Tail End))))))))).
- split;[|exact Pz]. pose proof Lz as((_& ((R1&C1) &_) &_) &_).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(C1 ws item kb Cache)(conj Gap0(R1 rows0 Alive))))))).
apply(Yhn x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
intros q Low0 High0;exact(Bz q ltac:(lia)High0).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
Qed.
End Loss.
End QcBb.
Module QcBc.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbf3 Qbyi QbcS QFV Qbyf Qbmv QCT QW6 Qbyo Qbkj Qbkk QzY Qy3 Qbyq Qbyr Q7I QbgM QdA QbWT Qas QT QU Qao QaE QQ Qac QJ Qab QY QN QG Qc2X Qc1u Qc2Y Qc2Z Qc9w Qc3f QcAz Qay QcBV QcBb.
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
Context(head:S)(region:word 64->N->Prop)(tab:word 64).
Theorem Yhes start kb(x z last:S)ls rt val addr ev rec ca o:code x=Yi ->QJ.entry_call x(strlit "get_account")sender_args(Yh guestFn_get_account)ls rt ->Ya(set_locals ls(dec_clock x))(strlit "addr")addr ->Yct bs tx msg fence first s addr ->let post:=set_var(strlit "sender")val(set_locals(locals x)z)in mapped post ->YH ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->Ygf head bs tab ->w2n(YD bs)+64<=w2n tx ->w2n buf<=w2n tx ->Yheq s bs pl rows n bo arr tx log buf address msg fence first lo head region tab start kb post last ev rec ca o ->Yhea s bs pl rows n bo arr tx log buf address msg fence first lo head region tab start kb post last ev rec ca o.
Proof.
intros C Ent A Key post M Fr Gap Before After F Outer KeyGap EndBuf(p&v&final&At&CA&Val&L& (Stored&Res) &Rec&Fields& (owns&R&Own) &Run&End).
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
pose proof(Y0u start p en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(YhJ3 p en ev Fr G)Stored)as Storage.
pose proof(Yhdy head p en bs tx msg fence first region tab log buf Outer KeyGap EndBuf(YhJ3 p en ev Fr G)Res)as ResE.
exists hit,en,fin,rv,after,stop,addr.
split;[exact(reached_trans _ _ _ _ _ _ Here Site)|].
refine(conj Arg(conj(Ymo bs tx msg fence first s en addr(proj1(proj1(proj1 Le)))Key)(conj Le(conj ResE(conj Storage(conj _(conj _(conj(ex_intro _ owns(conj(Hold owns R)Own)) (conj Body(conj Out(conj _(conj _(conj(reached_trans _ _ _ _ _ _ Here Next)(conj Tail(eq_trans End Exit))))))))))))))).
- intros i I;exact(eq_trans(Re i I)(Rec i I)).
- intros i I;exact(eq_trans(Fe i I)(Fields i I)).
- unfold Ya;rewrite Names,Loc by(left;reflexivity);exact CA.
- unfold Ya;rewrite Names;exact K.
Qed.
End Loss.
End QcBc.
Module QcBd.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjI QCi Qbdp Qbc8 QgL Qbbr QFG Q7I QbcB QbgL QdA QDp QE4 Qas QT QU Qky QbW Qan Qao Qah QaE Qgo QQ Qa9 Qjh Qai QJ QaV Qab QY Qnl QN QG Qa6 Qc1u QI2 QcA1 QcA0 QcAz Qc9w Qc9x Qc9u Qc3f Qay.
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
Theorem Yhet head region tab input ctxt s0 k sys lower kb ev rec pre en x ls z val target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let a:=(ev+n2w 112)%w in let g:=set_locals ls(dec_clock x)in reached QG.entry_call start main sys ->reached main sys YbU en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YH ev ->w2n rec+104<=w2n ev ->YaC s ev rec ->Yj pre=Yj en ->Live ev rec a pre ->YJP en x ev ->reached YbU en(Yh guestFn_get_account)g ->Ya g(strlit "addr")target ->Yct bs tx msg fence first en target ->evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb ->let post:=set_var(strlit "sender")val(set_locals(locals x)z)in Ygf head bs tab ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf pre ->band_state head bs tx msg fence first region tab log buf post.
Proof.
intros D start main a g Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run LayoutX post Outer KeyGap LogBuf EndBuf Prior.
pose proof(proj1(Ygj2 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec pre en x ls z val target D Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run))as((_& ((Rz&Cz) &_) &_) &_).
destruct(YkM s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Clear:YeR ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.YdC in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Frame:YJP pre x ev).
{ destruct ClearStep as(G&Dom&Byte&Words).
unfold YJP;rewrite(f_equal globals E:globals pre=globals en),(f_equal(@memaddrs 64 _)E:memaddrs pre=memaddrs en), (f_equal(@be 64 _)E:be pre=be en),(f_equal memory E:memory pre=memory en);auto. }
destruct(Ygcs s bs pl rows n bo arr tx log buf address msg fence first lo ev rec pre x Fr Gap Before After Frame L)as(Lx&Wx).
pose proof(YlG s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g Fr Gap Clear Before After eq_refl eq_refl eq_refl Lx)as Le.
destruct LayoutX as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Ylq pre ws bs item(proj1 Cx)Placed)as(Low&End).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(YaP _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
destruct Le as((_&_& (Ix&_) &_) &_).
refine(band_state_frame head z post bs tx msg fence first region tab log buf eq_refl _).
assert(Initial:band_state head bs tx msg fence first region tab log buf g).
{ refine(Yhdy head pre g bs tx msg fence first region tab log buf Outer(proj2 Order)EndBuf(refund_memory pre g _)Prior).
destruct Frame as(Gl&Dom&Byte&Words).
refine(conj Gl(conj Dom(conj Byte _)));intros q B;apply Words;intros i I;apply Yq3;[exact Fr|cbn in I;lia|lia]. }
destruct Initial as(Rg&Old).
pose proof(YyY _ _ _ _ _ _ Outer Old)as Seed.
enough(Held:band_state g bs tx msg fence first region tab log buf z)by exact(conj(proj1 Held)(YIn _ _ _ _ _ _ _ Old(proj2 Held))).
destruct Mode as[Mode|Mode].
+assert(KeyArg:Yem g bs tx target).
{ destruct Mode as[Lo|Hi];[exact(YpT g bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(Ygr g bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp&Kb).
exact(YhcV input ctxt s0 k g z val lower tab buf log region bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Path)U P Run(N.le_trans _ _ _ Time T) (proj1(proj1 Ix))Floor target Kp Kb Addr Rg Seed KeyGap LogBuf EndBuf).
+assert(Key:Ycj g bs tx msg fence first target).
{ refine(Yci en g _ _ _ _ _ _ _ Mode).
intros owns R.
refine(Yje en g _ _ _ _ _ _ R(proj1(proj2 ClearStep)) (proj1(proj2(proj2 ClearStep)))_ _).
- intros key _;rewrite<-(proj1 ClearStep);reflexivity.
- intros q B;apply(proj2(proj2(proj2 ClearStep)));intros i I;apply Yq3;[exact Fr|cbn in I;lia|lia]. }
destruct(YlY g bs tx msg fence first target Key(proj2(proj2(proj1 Ix))))as(Kp&Kb).
exact(YhcY input ctxt s0 k g z val lower tab buf log region bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Path)U P Run(N.le_trans _ _ _ Time T) (proj1(proj1 Ix))Floor target Kp Kb Addr Rg Seed KeyGap LogBuf EndBuf).
Qed.
End Loss.
End QcBd.
Module QcBe.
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
Import Qbf8 QbnW Qbyi Qbcs QbdO Qbyn QbdQ QgL Qbye Qbyf QbfL Qbyo QbnX Qbyp QbdS Qbyd Qbyh Qy3 Qbys QbgL Qbmv QZ Qaw Qhw Qv8 Qaa QbEx Qcr Qa9 Qio Qc2R Qc2L Qc2S Qc2a Qc2T Qc2U Qc2V Qc2W Qc2X Qc1u Qnd Qbc5 QB4 QXM Qbyj Qbyk Qbym Qbbr Q7I QPb QbgF Qbfu QFa QDp QbWT QbdT Qas QT Qky QbW Qan QaF QbK Qao QaG Qfo QaE QaU Q49 QaM QQ QaH Qbd Qac Qai Qb5 QJ Qab QY QN QG Qay Qa6 QdA Q19 Qbz QbN Qc2K Qc1s Qbcq Qbn Qc9w QcAz Qc3f QcBS QcBc QcBV QcBd QcBX QcBY QcBZ QcBa QcBb.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yheu head region tab(start s t:S)op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in forall second h y r ev rec pre u ls rt mid o,let en:=set_locals ls(dec_clock u)in Yh(Yax op)=creation_body second ->reached Yz s(creation_body second)h ->Yj h=Yj s ->evaluate(creation_body second,h)=(r,y) ->Yah r -> (forall v,r=Some(panSem.Return v) ->Yj t=Yj y) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YaC s ev rec ->YcC bs tx msg fence first s ev ->YpD s ev rec -> (exists tail root stack,YaH s ev rec tail/\nested_frames root stack((ev,rec)::tail)) -> (forall prior,evaluate(creation_cut true second,h)=(None,prior) ->Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w prior) ->evaluate(creation_prefix second,h)=(None,pre) ->Yj pre=Yj en ->caller_path YjF(YDn second)u(creation_body second)h ->QJ.entry_call u(strlit "generic_create")(creation_args second)YbU ls rt ->reached(creation_body second)h YbU en ->Y3p u en mid y r ->Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->YBT s pre ev rec ->Ye2 bs tx msg fence first pre ->Q pre ->evaluate(YbU,en)=(o,mid) -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->Ygin en mid ev bs tx msg fence first o ->band_state head bs tx msg fence first region tab log buf pre ->band_state head bs tx msg fence first region tab log buf y/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycr y).
Theorem Yhev head region tab op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n(YD bs)+64<=w2n log ->Ygf head bs tab ->128<=w2n buf ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->YheW head region tab start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yheu head region tab start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap Outer B128 AboveBuf EndBuf Next. unfold Yheu.
intros second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep Stack Target Logs(tail&root&stack&Chain&Nest)Early Exec Eq Path0 Enter At0 Out Live Keep Up Read LP Body Flow(x&ls' &rt' &z&val&last&addr&Caller&Xsite&Clear&Xentry&Visit&A&Key&Got&Post&Tail&Exit)Initial.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Site LocalHit)At0)as At.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Me.
pose proof(path_mapped _ _ _ _ Me Post)as Mp.
pose proof(Yhet s bs pl rows n bo arr tx log buf address msg fence first lo head region tab input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got LP Outer KeyGap ltac:(lia)EndBuf Initial)as Wpost.
pose proof(YhJI s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got LP)as Fresh.
destruct(Ygj2 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got)as(LivePost&Record&Fields&Zero&Preserve&Transfer).
destruct(YgyJ _ _ ev rec o Mp Fr Sep(proj1(proj2(proj1(proj1 LivePost))))Flow Tail)as[(Refund&Steps)|Warm].
- assert(F:YaZ r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(YgyK u en mid y _ last ev rec r Me Fr Sep F Out Exit Refund Steps)as(St&Back).
split;[exact(Yhdy head _ y bs tx msg fence first region tab log buf Outer(proj2 Order)EndBuf Back Wpost)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St)))).
- pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Site LocalHit)))as Mh.
destruct(YgaC h u x z second ls rt val Mh Path0 Enter Caller)as(prior&ca&Cut&Hp&Room&Limit&LocalKey).
pose proof(Early prior Cut)as BeforeAlloc.
destruct(proj2(proj2 BeforeAlloc))as(q&fp&sp& (Q&_) &_&Bound&_&_&_&Align&_).
pose proof(Ydf prior ca q Hp Q)as Equal;subst q.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yac _ _ _ D);reflexivity. }
pose proof(YHT start _ Yz M Base ltac:(vm_compute;reflexivity) (reached_trans _ _ _ _ _ _ Sys Site))as Scratch.
pose proof(proj1(proj1(proj2(proj2(proj1 BeforeAlloc)))))as PriorHandle.
destruct BeforeAlloc as((_& (_&aa&ak&Link) & ((_&Handle&_) &_) &_) &_).
assert(ScratchH:Yb6 h Yc1 Yc0 YG).
{ unfold Yb6;rewrite(f_equal globals H:globals h=globals s);exact Scratch. }
pose proof(proj1(proj1(proj2(proj2(proj1 Live)))))as PreHandle.
destruct(Ygbl h u prior pre ca second bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Mh ScratchH Path0 Cut Exec Hp(Room Bound)Floor PriorHandle PreHandle)as(owns&R&Own).
destruct(Preserve owns R)as(more&Rp&Ext).
destruct(Ygbp h u prior pre ca second bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev aa ak Mh ScratchH Path0 Cut Exec Hp(Room Bound)Fr Floor Link Handle)as(Allocated&Safe).
pose proof(Yhej s bs pl rows n bo arr tx log buf address msg fence first lo head region tab input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ At Post)U P Time Floor Order Before After Layout Mp Fr Sep Stack Align Flow Outer KeyGap ltac:(lia)EndBuf(Yheg s bs pl rows n bo arr tx log buf address msg fence first lo head region tab start kb _ last ev rec ca o Mp Fr Sep Stack Before After LocalKey(Transfer ca Safe)LivePost Flow(ex_intro _ more(conj Rp(Ext ca 24 Own)))Fresh Wpost Outer KeyGap B128 Warm))as Alive.
destruct(Yhel s bs pl rows n bo arr tx log buf address msg fence first lo head region tab start kb _ last ev rec ca o Mp Fr Sep Before After Flow Outer(proj2 Order)EndBuf Alive)as[(v&Lv&Sv&Rec&Handles&Reject&Path)|Deploy].
{ assert(F:YaZ r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(YgyK u en mid y v last ev rec r Me Fr Sep F Out Exit Reject Path)as(St&Back).
split;[exact(Yhdy head _ y bs tx msg fence first region tab log buf Outer(proj2 Order)EndBuf Back(proj2 Sv))|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St)))). }
assert(OriginKey:Yct bs tx msg fence first s addr).
{ destruct Target as(pm0&addr0&P0&A0&K0&Loc).
destruct Key as(_&pm&Ptr&MsgAt).
pose proof Live as(((_&_&_&Slot) &_&_&Msg&High) &_).
unfold Yl in P0,A0,Slot,Ptr,MsgAt.
rewrite<-(f_equal memory Eq:memory pre=memory en)in Ptr,MsgAt.
rewrite Slot,P0 in Ptr;injection Ptr as<-.
assert(F:Yl pre pm0 32=Yl s pm0 32)by(destruct Loc as[->|Top];[exact Msg|apply High;exact Top]).
unfold Yl in F;rewrite F,A0 in MsgAt;now injection MsgAt as<-. }
pose proof(Yheo s bs pl rows n bo arr tx log buf address msg fence first lo head region tab input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ At Post)U P Time Floor Order Before After Layout Mp Fr Sep Stack Align Flow Outer KeyGap ltac:(lia)EndBuf Deploy)as Checks.
pose proof(Yher s bs pl rows n bo arr tx log buf address msg fence first lo head region tab input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ At Post)U P Time Floor Before After Layout Mp Fr Sep Stack Align Outer KeyGap B128 EndBuf Checks)as Collision.
pose proof(Yhes s bs pl rows n bo arr tx log buf address msg fence first lo head region tab start kb x z last ls' rt' val addr ev rec ca o(proj1(path_mapped _ _ _ _ Me Xsite))Xentry A OriginKey Mp Fr Sep Before After Flow Outer(proj2 Order)EndBuf Collision)as Nonce.
destruct(Yhec s bs pl rows n bo arr tx log buf address msg fence first lo head region tab input ctxt s0 k sys lower kb ev rec _ last s ca o D Sys Site(reached_trans _ _ _ _ _ _ LocalHit(reached_trans _ _ _ _ _ _ At0 Post))U P Time Floor Order Before After Layout M KeyGap Mp Fr Sep Stack Outer AboveBuf EndBuf Nonce)as(hit&entry&after&stop&sender&LiveU&Band&Slots&Held&Tables&St&Wafter&Stored&Step&High&Heap&CA&Sender&KeyA&NextA&RunA&Final).
destruct hit.
{ pose proof(path_mapped _ _ _ _ Mp NextA)as Ma.
pose proof(Ygg4 after stop ev rec o Ma Fr Sep St Flow RunA)as Rf.
pose proof(YgyI after stop ev rec o Ma Fr Sep St Flow RunA)as Pf.
assert(F:YaZ r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(YgyK u en mid y after stop ev rec r Me Fr Sep F Out(eq_trans Exit Final)Rf Pf)as(Sy&Back).
split;[exact(Yhdy head _ y bs tx msg fence first region tab log buf Outer(proj2 Order)EndBuf Back Wafter)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 Sy)))). }
pose proof(Early prior Cut)as((_&_& (((RM&_) &_) &_) &_) &_).
pose proof(YgU8 prior after bs tx msg fence first ca pl rows n bo arr log(BuilderKeyBuffer buf)RM Hp Align Held)as Owner.
assert(Hi:forall i,i<=216 ->Yl after ev i=Yl entry ev i).
{ intros i Small;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Next second h y r ev rec after stop o ca sender K LocalHit H Run Fl End(Ygga _ _ _ _ _ _ _ Out Body(eq_trans Exit Final)) (reached_trans _ _ _ _ _ _ At0(reached_trans _ _ _ _ _ _ Post NextA))RunA Flow Fr Lo Sep St Tables Sender KeyA CA Owner _ _ _ Stored Step Wafter).
+intros l L;rewrite Hi,Slots,(Fields 88(or_intror eq_refl))in L by lia;exact(YUn _ _ _ _ Up Logs l L).
+rewrite Hi,Slots by lia;rewrite Zero.
refine(Ygbr _ _ _(proj1 Me)_ _ Caller).
*unfold YF;rewrite<-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 Live)))))).
*unfold empty_word;rewrite<-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj2(proj2(proj1(proj1(proj2(proj1(proj1 Live)))))))).
+exists tail,root,stack;split;[|exact Nest].
pose proof(proj1 St)as(Act&Cur&_);refine(conj Act(conj Cur _)).
refine(Yqt s after ev rec _ _(proj2(proj2 Chain)) (proj1(YqG _ _ _ _ _ Nest))_).
intros q0([(i&Small& ->)|Above] &_).
*assert(B:w2n rec<=w2n(rec+n2w i)%w<w2n ev)by(rewrite Yo by(pose proof(w2n_lt ev);lia);lia).
rewrite High by lia;rewrite Band,Record by lia;apply Keep;lia.
*rewrite High by lia.
destruct LiveU as((_&_&_&_&Hu) &_);exact(Hu q0 Above).
Qed.
End QcBe.
Module QcBf.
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
Import QCi Qnd Qbc5 QB4 QXM Qbyj Qbyk Qb8R Qbym QbWX Qbbr Q7I QPb QbgF Qbfu QFa QDp QbWT QbdT QRA Qas QT Qky Qan QaF QbK Qao QaG Qfo Qzy QaE Qos Qml QaM QQ QaH Qbd Qac Qai Qcn QJ Qab Qaj QY QN QG Qay Qa6 QdA Q19 Qbz QbTj Qbms Qc2K Qc1s Qbcq Qbn Qc9w QcBL QcBe QcBS QcBN QcB1 Qc3f.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yhew anchor region tab op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yvk start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->(op=240 \/op=245) ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->Yfk bs pl rows n bo arr tx log builder msg fence first s ->Ysd msg tx s ->Ye2 bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n pl ->Ygf anchor bs tab ->88<=w2n bs ->128<=w2n buf ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->band_state anchor bs tx msg fence first region tab log buf s ->band_state anchor bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_&Fields)Old Layout Good SP Outer BaseBS B128 AboveBuf EndBuf Prior.
pose proof Old as(Target0&Marks&_).
destruct(Ygx5 start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf&Chain).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof Joint as Joint0;destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(YfP input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Site))as Ms.
pose proof(YheR anchor region tab input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf address msg fence first lo kb D U P Root Site Time Floor SP Before After Layout Good ltac:(exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1(proj1 X))))))Outer BaseBS AboveBuf EndBuf KeyGap)as Launch.
pose proof(YheX anchor region tab op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M U P Root Site Time Floor Order Before After Layout KeyGap Outer AboveBuf EndBuf Launch)as Opened.
pose proof(Yhev anchor region tab op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M U P Root Site Time Floor Order Before After Layout KeyGap Outer B128 AboveBuf EndBuf Opened)as Next.
refine(Yhe1 s t anchor region tab op bs tx log buf msg fence first Ms Outer(proj2 Order)EndBuf ltac:(tauto)Fetch Call _).
intros h y r LocalHit H Run Fl End.
assert(K:exists second,Yh(Yax op)=creation_body second)by(destruct Op as[->| ->];[exists false|exists true];reflexivity).
destruct K as(second&K);rewrite K in LocalHit,Run.
pose proof(ex_intro _ aa(ex_intro _ ak L):YkB s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):YkO bs pl rows n bo arr tx log buf msg fence first s)as Seed.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact Ms).
pose proof(YhJC s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys s lower h)as Setup.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Fl]. }
assert(Write:forall pre rr,evaluate(creation_prefix second,h)=(rr,pre) ->YaZ rr ->band_state anchor bs tx msg fence first region tab log buf pre).
{ intros pre rr Prefix Fl0.
destruct(YkM s ev rec 112 Fr Sep(proj1 X)eq_refl)as(Slot&Hand&Unt&Lev&Cell).
assert(Cls:YeR ev rec(ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qa6.YdC in Equal;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(YheP s bs pl rows n bo arr tx log buf address msg fence first lo anchor region tab input ctxt s0 k sys s lower h pre false second rr ev rec kb(ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Prefix Fl0 Before After Buf Arena Fr Sep(proj1 X)Cls Hand Cell Layout Init Seed(Target0 ev E)Outer KeyGap ltac:(lia)EndBuf Prior)as(_&_&Held);exact Held. }
destruct(YRy h y second r Mh Shape Run)as[(ex&Early)|(pre&u&ls&rt&mid&Exec&Data&Path0&Enter&At0&Out)].
{ destruct(Setup y second _ ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Early eq_refl Before After Buf Arena Fr Sep(proj1 X)N X Chain Hp Hi Layout Init Seed Old)as((((_&St&_) &_) &_) &_&_&_&Y).
split;[exact(Write y _ Early eq_refl)|intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St))))]. }
destruct(Setup pre second None ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Exec Logic.I Before After Buf Arena Fr Sep(proj1 X)N X Chain Hp Hi Layout Init Seed Old)as(Live&Keep&Up&Read&LP).
pose proof(proj1(proj2(proj1(proj1 Live))))as St.
pose proof(proj1 St)as(Ev&_&Emp&_).
set(en:=set_locals ls(dec_clock u))in*.
destruct(YAD _ _ _ _ _ Path0)as(z&Ze&Eq).
change(evaluate(creation_prefix second,h)=(None,z))in Ze;rewrite Exec in Ze;injection Ze as<-.
change(Yj pre=Yj en)in Eq.
pose proof(path_mapped _ _ _ _ Mh At0)as Me.
pose proof(Yog bs tx msg fence first pre en(eq_sym Eq)Read)as Le.
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:empty_word en)by(unfold empty_word;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(YbU,en)=(o,mid) /\ ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\ (forall ex,o=Some(Exception(strlit "EvmErr")ex) ->Yj y=Yj mid))as(o&Body&Flow&Throw).
{ destruct(YgY6 en mid o Me Flow Body)as[(Back&ex&Fail)|Sender].
- pose proof(eq_trans(Throw ex Fail)(eq_trans Back(eq_sym Eq)))as Y.
split;[exact(band_state_frame anchor pre y bs tx msg fence first region tab log buf Y(Write pre _ Exec Logic.I))|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(YiI pre y ev rec(f_equal(@Yx _)Y)(proj1 St))))).
- assert(Early:forall prior,evaluate(creation_cut true second,h)=(None,prior) ->Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w prior).
{ intros prior Cut.
destruct(YkM s ev rec 112 Fr Sep(proj1 X)eq_refl)as(Slot&Hand&Unt&Lev&Cell).
assert(Cls:YeR ev rec(ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qa6.YdC in Equal;change(dimword 64)with 18446744073709551616 in*;lia. }
exact(proj1(YhJB s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys s lower h prior true second None ev rec kb(ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Cut Logic.I Before After Buf Arena Fr Sep(proj1 X)Cls Hand Cell Layout Init Seed(Target0 ev E))). }
refine(Next second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep(proj1 X) (Target0 ev E) (YQK _ _ _(proj1(proj1(proj2 X)))) (ex_intro _ tail(ex_intro _ root(ex_intro _ stack(conj Chain N))))Early Exec Eq Path0 Enter At0 Out Live Keep Up Read LP Body Flow _(Write pre _ Exec Logic.I)).
change(w2n hp<=scratchStart)in Hi.
exact(Ygio en mid ev msg bs tx fence first o Me Fr A B(proj1 Le ev A)ltac:(lia)Flow Sender). }
destruct Out as[(ex& -> &Body&Back)|(v&w&Body&_)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.
End QcBf.
Module QcBg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcBf Qc9w QcAC Qb8R QbTj QbWY QbWX Qc3f QmI QeO Qbfu QDp QbWT QcI Qas QT QU Qan FrameIterationWork QaJ QaE Qos QQ QaH Qbd Qai QJ Qab QY QN QG Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Import Parameters SourceSemantics.
Import ListNotations.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import SourceSemantics.
Import ListNotations.
Definition Yhex {F}(head x y:state 64 F)bs tx msg fence first owns tab log buf:=let I:=band_state head bs tx msg fence first owns tab log buf in(forall mid fin,reached YR(dec_clock x)Ybo mid ->Yj mid=Yj x ->Ya mid(strlit "done")(n2w 1) ->evaluate(Ybo,mid)=(None,fin) ->Yj y=Yj fin ->I mid ->I fin).
Lemma Yhey n:List.In n YfS ->n=240 \/n=245 \/List.In n[241;242;244;250;255;85;84;60;49;63;59;71;93;160;161;162;163;164].
Proof.
assert(Check:forallb(fun x=>existsb(N.eqb x)[240;245;241;242;244;250;255;85;84;60;49;63;59;71;93;160;161;162;163;164])YfS=true)by(vm_compute;reflexivity).
intro I;pose proof(proj1(forallb_forall _ _)Check n I)as Found.
apply existsb_exists in Found as(v&In&Eq);apply N.eqb_eq in Eq;subst v.
destruct In as[<-|[<-|In]];auto.
Qed.
Theorem Yhez input ctxt s0 k sys lower(x t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:let s:=dec_clock x in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YR s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Ysd msg tx x ->w2n YG<=w2n pl ->Yvk start head x lower bs pl rows n bo arr tx log buf address msg fence first lo ->YfY x bs pl rows n bo arr tx log buf address msg fence first lo ->88<=w2n bs ->Ye2 bs tx msg fence first x ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbZ start x ->Yfk bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->128<=w2n buf ->Ygf head bs tab ->w2n(YD bs)+64<=w2n log ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->Yhex head x t bs tx msg fence first region tab log buf ->Yhcr[241;242;244;250;255;85;84;60;49;63;59;71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf.
Proof.
intros s D start main M Base Sys Path At U P Time Floor Orders SP Funding Good BaseBS Read Before After Layout Sep Bank Live Low Seed KeyGap LogBuf EndBuf Fin.
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
assert(Kind:w2n op=240 \/w2n op=245).
{ destruct(Yhey _ Writers)as[H|[H|H]];[auto|auto|contradiction]. }
assert(Eq:Yj en=Yj x)by reflexivity.
assert(Le:clock en<=clock x)by(pose proof(Yay _ _ _ _ Site)as Hc;change(clock en<=clock x-1)in Hc;lia).
refine(Yhew head region tab(w2n op)input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M Base U P Sys Path(reached_trans _ _ _ _ _ _ At Site)Time _ Floor KeyGap Kind Fetch Call After Before(YpP bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live) (Y8B msg tx x en eq_refl Orders) (Yog bs tx msg fence first x en Eq Read) (YjO start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout) (Ywx bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Good)SP Seed BaseBS Low LogBuf EndBuf Ia).
- destruct Funding as(cut&pre&A&B&C&L&E&Rest).
exists cut,pre;exact(conj A(conj B(conj C(conj L(conj(eq_trans Eq E)Rest))))).
Qed.
End QcBg.
Module QcBh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qb4k Qb97 Qc3f Qc9u Qb8f QZ QT QQw QzJ Qaa QaE Qw9 QaQ Qat Qau Qay Qae QdJ QbC.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
  Lemma journal_before_transaction {F}(x:state 64 F)bs pl rows n bo arr tx log address builder msg fence first lo:Ykf x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->Yb8 x tx ->w2n tx<=lo ->w2n bs<=w2n tx ->Yerc x log bs(w2n tx-w2n bs).
Proof.
intros(prior&State&Floor)Fields End Low.
destruct State as(count&inners&N&_& (_&outer&_&_&_&Id& (_& (_&Slot) &_) &_) &Hist& (hp&old&fresh&warm&Lay) &_&Ext&Cv).
pose proof Lay as(H&Al&Lim&_&_&_&_&_&_&_&_&Bind&_).
destruct(Ext hp old fresh warm Lay)as(Group&_).
set(allrows:=inners++(old++fresh)++warm).
set(P:=fun tab=>exists i,w2n i<w2n count/\Yl x(YhD log i)0=Word tab).
destruct(Yf24 P allrows)as(items&ND&Sub&Cover).
exists hp,items,count;refine(conj H(conj Al(conj Lim(conj N(conj _(conj ND _)))))).
- split.
+intros r I;destruct(Sub r I)as(J&Q).
destruct(proj1 Group r J)as(R&Apart);split;[exact R|].
intros d l c k[[-> ->]|[-> ->]]Seg.
*destruct Q as(i&Lt&T).
destruct(Hist i Lt)as(t&key&val&Sl&_&_&Known);rewrite T in Sl;injection Sl as<-.
assert(Bound:forall off,List.In off[16;32;48;64] ->Yl x tx off=Word(Yq r) ->w2n tx<=w2n(Yq r)).
{ intros off Io S;destruct(YYw off Io)as(spec&Tin&_&Eq);subst off.
pose proof(Fields spec _ Tin S);lia. }
pose proof(Yuo x hp r c k R Seg).
assert(A:w2n tx<=w2n(Yq r)).
{ destruct Known as[(off&Io&_&S)|[Eq|Reg]].
- apply(Bound off);[cbn in Io|-*;tauto|exact S].
- apply(Bound 32);[cbn;auto|congruence].
- pose proof(Floor _ Reg);lia. }
unfold YU;lia.
*apply(Apart log YP c k);[|exact Seg].
left;left;right;right;right;left;right;split;reflexivity.
+intros r q Ir Iq;exact(proj2 Group r q(proj1(Sub r Ir))(proj1(Sub q Iq))).
- split.
2:{ intros t X;contradiction. }
intros i tab Lt T;apply Cover;[exists i;auto|].
destruct(Hist i Lt)as(t&key&val&Sl&_&_&Known);rewrite T in Sl;injection Sl as<-.
apply in_map_iff.
assert(SlotMember:forall off,List.In off[16;32;48;64] ->Yl x tx off=Word tab ->exists r,Yq r=tab/\List.In r allrows).
{ intros off Io S;destruct(YYw off Io)as(spec&Tin&_&Eq);subst off.
destruct(Ybq x tx _ _ spec Bind Tin)as(pre&q&post&E& ((_&Sq) &_)).
exists q;split;[congruence|unfold allrows;apply in_or_app;right;apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt]. }
destruct Known as[(off&Io&_&S)|[Eq|Reg]].
+apply(SlotMember off);[cbn in Io|-*;tauto|exact S].
+apply(SlotMember 32);[cbn;auto|congruence].
+destruct(Cv tab Reg)as(q&I&E);exists q;split;[exact E|unfold allrows;apply in_or_app;now left].
Qed.
Lemma Yhf0 {F}(x y:state 64 F)bs pl rows n bo arr tx log address builder msg fence first lo owns tab buf:Ykf x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->Yb8 x tx ->w2n tx<=lo ->88<=w2n bs ->w2n(YD bs)<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->Ygf x bs tab ->Y7 x bs tx msg fence first owns ->YJW x y log ->Ypm x y bs tab log buf.
Proof.
intros Live Fields End Low Key LogHi Hi Seed Rt Pass.
destruct Rt as(h&os&fs&ws&Hp&_&_&Bt&Tx&Fm&M&H&_).
assert(Fit:forall u,Yn x u ->w2n bs+(w2n tx-w2n bs)<=w2n u).
{ intros u Hu;unfold Yn in Hp,Hu;rewrite Hu in Hp;injection Hp as<-;lia. }
destruct(Pass bs(w2n tx-w2n bs) (fun _=>False)Low ltac:(lia)Fit(journal_before_transaction x bs pl rows n bo arr tx log address builder msg fence first lo Live Fields End ltac:(lia)))as(_&Words).
destruct Seed as(_&_&L&R).
intros a P;apply Words;unfold YC.
destruct P as[A|[-> | -> ]];try rewrite Yo by(pose proof(w2n_lt log);lia);lia.
Qed.
End QcBh.
Module QcBi.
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
Import QaC Qc9x QcBh Qc9v QnK Qc3f QzT Qc9u Qui Qas QbU FrameIterationWork Qa4 QaE Qbq QaR QQ QaH Qab Qnp QaQ QN Qau Qay.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QaQ QbRb Qui QnK QaE Qab QJ QAx QcF Qgj FrameIterationWork QdE Qtc Qnp Qag QfK QlE.
Import QcBg Qc9w Qnl.
Section Driver.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address tab:word 64).
Let X:=band_owns(Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)bs buf.
Let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let L:=@YhL F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Let I:=(fun x:state 64 F=>Y7 x bs tx msg fence first X/\Ypm head x bs tab log buf).
Definition Yhf1(x y:state 64 F):Prop:=forall mid ep fin,reached YR(dec_clock x)Ybo mid ->Yj mid=Yj x ->evaluate(epilogue_call,mid)=(None,ep) ->eval ep YlL=Some(ValWord(n2w 0)) ->reached Ybo mid Ygg ep ->evaluate(Ygg,ep)=(None,fin) ->Yj y=Yj fin ->G ep ->I ep ->I fin.
Theorem Yhf2 x y:mapped x ->G x ->L x ->w2n msg+176<=w2n packet ->88<=w2n bs ->w2n bs+80<=w2n log ->w2n(YD bs)<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->w2n log+YP<=w2n tx ->w2n tx+72<=w2n address ->Ygf head bs tab ->Yhf1 x y ->Yhex head x y bs tx msg fence first(Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab log buf.
Proof.
intros Mx Gx Live Fit Low Before Key Hi Bt After Addr Seed Child mid fin Site Frame Done Run End(Rm&Km).
destruct(Yetv mid fin Done Run)as(ep&_&Epi&Branch).
assert(M:mapped mid)by(change(mapped(Yj mid));rewrite Frame;exact Mx).
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Frame Gx)as Gm.
assert(Lm:L mid)by(eapply YyZ;[exact Frame|exact Live]).
pose proof(YyY _ _ _ _ _ _ Seed Km)as Em.
destruct(Yf1X head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address mid ep M Gm Lm Fit Before After ltac:(lia)Addr Epi)as((Ge&Pres) &_&_&_&Pass).
assert(Order:w2n tx<=w2n packet+96)by(edestruct Rm as(_&_&_&_&_&_&_&_&Tx&Gap&_);lia).
pose proof(Yhf0 mid ep bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)X tab buf Lm(proj2(proj1(proj2 Gm)))Order Low Key Hi Bt Em Rm Pass)as K.
pose proof(conj(Pres X Rm)(YIn _ _ _ _ _ _ _ Km K):I ep)as Ie.
destruct Branch as[(Stop&Root)|(Test&At&Arm)].
- destruct(evaluate_invariants _ _ _ _ Root)as(D&_&B&_).
pose proof(YI _ _ _ _ Epi M)as Me.
split.
+refine(Yje ep fin _ _ _ _ _ X(proj1 Ie)D B _ _).
*intros k InK;refine(Yap k(fun _=>false)_(YoT,ep)(proj1 Me)_ _ _ Root).
-- apply forallb_forall;intros item _;reflexivity.
-- destruct InK as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
*intros;now rewrite(YN0 _ _ Root).
+intros q InQ;rewrite(YN0 _ _ Root);exact(proj2 Ie q InQ).
- exact(Child mid ep fin Site Frame Epi Test At Arm End Ge Ie).
Qed.
End Driver.
End QcBi.
Module QcBj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qgj QaA Qf6 Qhy QbK Qb5 QN QQ QsB Qag.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QzT Qb2 QaG Qas.
  Import QcA2 Qc9w Qc3f Qay.
Theorem Yhf3 {F}(head s t:state 64 F)bs tx log buf msg fence first region tab:Ygf head bs tab ->w2n(YD bs)+64<=w2n tx ->w2n buf<=w2n tx ->mapped s ->band_state head bs tx msg fence first region tab log buf s ->Ycr t ->evaluate(YxM,s)=(None,t) ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros Seed KeyGap EndBuf Ms Old Stack Run.
destruct(YbM _ _ s t None Run Logic.I)as(vs&b&ls&sh&rv&u&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(Yns,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(Yays _ _ Shape)as(err& ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
destruct Stack as(ev&rec&Fr&Lo&Gap&Ev&Cur& (ew&Empty) &_).
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty";Yag true] ->FLOOKUP(globals u)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap k allow _(Yns,en)(proj1 Ms)_ _ _ Body);destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
assert(A:YF en ev)by(unfold YF;rewrite<-K by(now left);exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite<-K by(right;now left);exact Cur).
assert(E:empty_word en)by(exists ew;rewrite<-K by(do 2 right;now left);exact Empty).
destruct(Yux en u ev rec err rv Ms E A Fr C Lo Gap eq_refl Body)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(Y7k head s _ bs tx msg fence first region tab log buf Seed KeyGap EndBuf D B Keys _ Old).
intros q Q;apply Words;lia.
Qed.
End QcBj.
Module QcBk.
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
Import QaC Qc9v QnK Qc3f QzT Qc9u Qui Qas QbU FrameIterationWork Qa4 QaE Qbq QaR QQ QaH Qab Qnp QaQ QN Qau Qay.
Import QcBi QcBj QbRq.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QaQ QbRb Qui QnK QaE Qab QJ QAx QcF Qgj FrameIterationWork QdE Qnp Qb5 QfK QlE.
Import QcBg Qc9w.
Section Driver.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address tab:word 64).
Let X:=band_owns(Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)bs buf.
Let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let L:=@YhL F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Let I:=(fun x:state 64 F=>Y7 x bs tx msg fence first X/\Ypm head x bs tab log buf).
Definition Yhf4(x y:state 64 F):Prop:=forall mid ep fin en z result,reached YR(dec_clock x)Ybo mid ->Yj mid=Yj x ->evaluate(epilogue_call,mid)=(None,ep) ->eval ep YlL=Some(ValWord(n2w 0)) ->reached Ybo mid Ygg ep ->evaluate(Ygg,ep)=(None,fin) ->Yj y=Yj fin ->Yj en=Yj ep ->reached Ygg ep Qcu.finish_body en -> ((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->evaluate(Qcu.finish_body,en)=(Some result,z) ->G en ->I en ->I z.
Theorem Yhf5 x y:mapped x ->G x ->L x ->Ycr y ->w2n msg+176<=w2n packet ->88<=w2n bs ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->w2n log+YP<=w2n tx ->w2n tx+72<=w2n address ->Ygf head bs tab ->Yhf4 x y ->Yhex head x y bs tx msg fence first(Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab log buf.
Proof.
intros Mx Gx Live Stack Fit Low Before Key Hi Bt After Addr Seed Child.
refine(Yhf2 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address tab x y Mx Gx Live Fit Low Before ltac:(lia)Hi Bt After Addr Seed _).
intros mid ep fin Site Frame Epi Test At Arm End Ge Ie.
assert(M:mapped mid)by(change(mapped(Yj mid));rewrite Frame;exact Mx).
pose proof(YI _ _ _ _ Epi M)as Me.
destruct(Yg8z ep fin Me Arm)as(en&z&Same&Visit&Exit).
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(Pass:forall a b,Yj b=Yj a ->I a ->I b).
{ intros a b E;exact(band_state_frame head a b _ _ _ _ _ _ _ _ _ E). }
specialize(Child mid ep fin en z).
destruct Exit as[(rv&Return&FrameZ)|(exn&Throw&h&u&H&Catch&U)].
- exact(Pass z fin FrameZ(Child _ Site Frame Epi Test At Arm End Same Visit(or_introl(ex_intro _ rv eq_refl))Return Gen(Pass ep en Same Ie))).
- pose proof(Child _ Site Frame Epi Test At Arm End Same Visit(or_intror(ex_intro _ exn eq_refl))Throw Gen(Pass ep en Same Ie))as Iz.
assert(Men:mapped en)by(change(mapped(Yj en));rewrite Same;exact Me).
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact(YI _ _ _ _ Throw Men)).
apply(Pass u fin U).
refine(Yhf3 head h u bs tx log buf msg fence first _ tab Seed ltac:(lia)Bt Mh(Pass z h H Iz)_ Catch).
change(Ycr(Yj y))in Stack;rewrite End,U in Stack;exact Stack.
Qed.
End Driver.
End QcBk.
Module QcBl.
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
Import QT QN Qao QQ Qbb.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QbZ Qaa Qgb Qae QBm Qbs.
Import alignment.
Import QqO.
Import Q7t Qoa QJ QR7 QaP Qau QbE9 QbEA Q2P QzT Qas QbOR QcA2 Qc9w Qc3f Qay Qb3.
Theorem Yhf6 {F}(head s t:state 64 F)ev rec bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop region tab:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped s ->YH ev ->Yex s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yzp s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(YpF,s)=(None,t) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yfyo s ev fence ->G s ->Ygf head bs tab ->w2n(YD bs)+64<=w2n tx ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf s ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros builder G M Fr Ix Valid Run Pl Bo Floor(Inv& (Warm&Fields) &Old) (_&_&Bt&Tk)High EndBuf(R0&Old0).
destruct(Yfyp s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix Valid Run Floor)as(Early&Accounts&Names&FT).
destruct(YfRf s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix Valid Run)as(_& (hp&old&fresh&warm&Lay&LK)).
destruct(YfRh s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix Valid Run)as(hs&top&Hs&Hst&Al&Span&BG&TG).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
pose proof(proj1 Lay)as(H&_&_&_&Tx&_&MF&_).
assert(hs=hp)by(unfold Yn in H,Hs;rewrite H in Hs;now injection Hs);subst hs.
split.
- exact(Y1P s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm(proj1 Lay)Hst Al Span BG TG D B LK _ R0).
- intros q Iq;rewrite Early;[exact(Old0 q Iq)|].
destruct Iq as[Range|[->| ->]];try rewrite Yo by(pose proof(w2n_lt tx);lia);lia.
Qed.
Import QLm QuO QzF Qbn QC5 Qyh.
Theorem Yhf7 {F}(head s t:state 64 F)p ev rec r bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop region tab:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in(p=YBc \/p=YuW) ->mapped s ->YH ev ->Yex s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yzp s ev bs pl rows n bo arr tx log builder msg fence first ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yfyo s ev fence ->G s ->evaluate(p,s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Ygf head bs tab ->w2n(YD bs)+64<=w2n tx ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf s ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros builder G Q M Fr Ix Valid Pl Bo Floor Inv Run Flow Seed High EndBuf B0.
assert(Shape:p=Seq YpF(YAl p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(Yqv YpF(YAl p)s t r ltac:(apply Yno;unfold Ynb;cbn[List.In];tauto) (proj1 M)Run Flow)as(u&SetData&Push).
destruct(Yfyq head s u ev rec bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop M Fr Ix Valid SetData Pl Bo Floor Inv)as(GU&_).
pose proof(YI _ _ _ _ SetData M)as Mu.
destruct(YdfG s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix Valid SetData)as(Iu&Vu).
assert(Flow':YaZ r)by(destruct Flow as[->|(exn& ->)];[exact Logic.I|reflexivity]).
destruct(Yub(YAl p)u t ev rec 1 r(Ydez p Q)Mu Fr(proj1 Iu)Push Flow')as(_&Keys&Low).
destruct(evaluate_invariants _ _ _ _ Push)as(D&_&B&_).
refine(Y7k head u t bs tx msg fence first region tab log buf Seed High EndBuf D B _ Low _).
- intros k In;apply Keys;apply in_or_app;now right.
- exact(Yhf6 head s u ev rec bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop region tab M Fr Ix Valid SetData Pl Bo Floor Inv Seed High EndBuf B0).
Qed.
End QcBl.
Module QcBm.
Import Qb8W Qcl Qb0.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qao.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qb8P Qb8d QDY Qcl QkJ Qab.
Import Qb8e Qc9w Qc9v Qc3f Qb3 Qay QaC Q9e Qas Qjm Qb0 QH5 QT QU QxH Qaa Qao QQ QzF QuO QbDo Qaz QN Qap Qae.
Theorem Yhf8 {F}(head s t:state 64 F)child bs pl rows n bo arr tx log buf cell dir msg fence first floor owns bound account storage tab region:mapped s ->Ya s(strlit "child")child -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YDj bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->driver_orders bs pl bo msg tx head s ->Yfs s bound child account storage ->Ybh s child msg ->YH child ->evaluate(Yiw,s)=(None,t) ->Ygf head bs tab ->w2n(YD bs)+64<=w2n tx ->w2n buf<=w2n tx -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->region b len) ->band_state head bs tx msg fence first region tab log buf s ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros M Ch Cover Inv Orders Access Links Fr Call(_&_&Bt&Tk)High EndBuf IncludeR(Rt&Old).
pose proof(proj1 Inv)as(hp&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&_&_&W&Gr&_).
destruct(YV8 s hp bound child msg old fresh warm account storage owns W Gr Access Links)as(_&A&K).
pose proof Access as(AT&KT&_);pose proof Links as(LA&LK).
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(YXH s t _ _ _ child _ Fn Arg Call)as(ret&last&Body& ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:Ya en(strlit "child")child)by(unfold Ya,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(AA:Yky s msg 152).
{ intros h P;unfold Yn in H,P;rewrite H in P;injection P as<-.
exists account;split;[rewrite AT,LA;apply Ybt|exact A]. }
assert(AK:Yky s msg 160).
{ intros h P;unfold Yn in H,P;rewrite H in P;injection P as<-.
exists storage;split;[rewrite KT,LK;apply Ybt|exact K]. }
destruct(Yf0c en last child ret bs pl rows n bo arr tx log buf cell dir msg fence first floor owns M Name Cover(Yezq s en bs pl rows n bo arr tx log buf cell dir msg fence first floor owns eq_refl Inv) (proj1(proj1 Orders)) (Yf0e s en msg 152 eq_refl AA)(Yf0e s en msg 160 eq_refl AK)Links Fr Body)as(_&_&_&_&Early&_).
destruct(YaB YE(Yh guestFn_rollback_child_access)en)as(k&Debit).
split.
- destruct(YfQj en last bs tx msg fence first(band_owns region bs buf)child bound account storage ret k M Name Fr(Yi2 s en bound child account storage eq_refl Access)Links(Ya4 s en _ _ _ _ _ eq_refl _ Rt)ltac:(left;apply IncludeR;left;left;left;split;reflexivity)ltac:(left;apply IncludeR;left;right;split;reflexivity)ltac:(left;apply IncludeR;right;split;reflexivity)Body Debit)as(_&Post&_).
exact(Ya4 last(set_locals(locals s)last)_ _ _ _ _ eq_refl _ Post).
- pose proof Rt as(_&_&_&_&_&_&_&_&Tf&Fm&_).
intros q Iq;change(memory last q=memory head q);rewrite Early;[exact(Old q Iq)|].
destruct Iq as[Range|[->| ->]];try rewrite Yo by(pose proof(w2n_lt tx);lia);lia.
Qed.
End QcBm.
Module QcBn.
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
Import QN QT QQ QaT QU Qaa QZ QqO QeG QaP Qao QUD QbAB QbAC QPy Qmo Q8T QbAL Q8U QB6 QRo QzT Qas.
Open Scope N_scope.
Local Opaque Yi evaluate.
  Import QbOU Qc9w Qc3f Qb3 Qay.
Theorem Yhf9 {F}(head s t:state 64 F)child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop region tab:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped s ->YH parent ->w2n child+280<=w2n parent ->Ya s(strlit "child")child ->Yex s parent previous bs pl rows n bo arr tx log builder msg fence first ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->G s -> (forall hp old fresh warm,YYq s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->let P:=Yfyz bs tx msg((old++fresh)++warm)parent fence in Yjl s parent P/\YvD s P) ->evaluate(Ydm,s)=(None,t) ->Ygf head bs tab ->w2n(YD bs)+64<=w2n tx ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf s ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros builder G M Fr Gap Ch(Stack&Handles)Pl Bo(Inv& (Warm&Fields0) &Old)Sites E(_&_&Bt&Tk)High EndBuf(R0&Old0).
destruct(YB5 s _ _ _ _ _ _ _ _ _ _ _ _ Handles)as(hp&old&fresh&warm&L).
destruct(Sites hp old fresh warm L)as(Own&Union).
pose proof(proj1 L)as Layout;pose proof Layout as(Ptr&Al&Limit&_&Tx&FM&MF&FH&_).
destruct(Yf6W s t hp M Ptr Al Limit E)as(top&P&A&Span).
pose proof(Yf6Y s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr)as Apart.
set(R:=Yfyz bs tx msg((old++fresh)++warm)parent fence).
assert(Band:forall a,R a ->w2n a+8<=w2n hp \/w2n parent<=w2n a).
{ intros a[B|B];[exact(Yf6g s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr a B)|left;lia]. }
assert(Away:forall a,R a ->YB9 parent a/\a<>(parent+n2w 96)%w).
{ intros a[[Read| ->]|Low].
- exact(Apart a Read).
- split;[intros i I Eq|intro Eq];apply WORD_EQ_ADD_LCANCEL in Eq;try destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate.
- pose proof Fr as(Pf&Roof&_).
change(w2n parent+280<=2965299200)in Roof;change(scratchStart<=w2n parent)in Pf.
change(w2n hp<=scratchStart)in Limit.
assert(Off:forall i,i<=192 ->a<>(parent+n2w i)%w).
{ intros i Bound Eq;rewrite Eq,Yo in Low by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[intros i I;apply Off;cbn in I;intuition lia|apply Off;lia]. }
pose proof(Yf72 s t parent child hp R M Fr Gap(proj1 Stack)Ch Ptr Limit Band(or_introl(or_intror eq_refl))Away Own Union E)as All.
assert(Early:forall a,w2n a+8<=w2n fence ->memory t a=memory s a)by(intros;apply All;now right).
assert(Keep:forall a,Yf6X bs tx msg((old++fresh)++warm)parent a ->memory t a=memory s a)by(intros a Read;apply All;left;now left).
assert(Fields:forall i,List.In i YBp ->Yl t parent i=Yl s parent i)by(intros i I;apply Keep;right;exists i;auto).
pose proof(fun key I=>Yf6S s t None key I(proj1 M)E)as Keys.
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
assert(LK:forall a,YiJ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a)by(intros;apply Keep;now left).
split.
- refine(Y1P s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Layout P A Span _ _ Dom Byte LK _ R0);apply Keys;cbn;auto.
- intros q Iq;rewrite Early;[exact(Old0 q Iq)|].
destruct Iq as[Range|[->| ->]];try rewrite Yo by(pose proof(w2n_lt tx);lia);lia.
Qed.
End QcBn.
Module QcBo.
Import QaC.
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
Import QT QN QU QZ Qao QaG QQ Qap Qaz Qbb.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QbZ Qaa Qgb QBm Qbs.
Import alignment.
Import QqO.
Import Qoa QJ QR7 QbE QaP Qau Q2P QzT Qas QbU.
Import Qos QUX QbOR Qb8e QuO QzF Qjm Qb0 QVc QC5 QcN QcA2 Qc9w Qc3f Qay QcBl QcBm QaC.
Theorem YhfA {F}(head s u t:state 64 F)child parent previous r bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop tab:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in Yfk bs pl rows n bo arr tx log builder msg fence first s ->YF s child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybh s parent msg ->mapped u ->Ya u(strlit "child")child ->Yex u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yae u parent ->Yzp u parent bs pl rows n bo arr tx log builder msg fence first -> (memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yfyo u parent fence ->G u ->evaluate(Ykj,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Ygf head bs tab ->w2n(YD bs)+64<=w2n tx ->w2n buf<=w2n tx ->band_state head bs tx msg fence first(Yaj(YS bs pl rows n bo arr tx log builder fence first)packet stop)tab log buf u ->band_state head bs tx msg fence first(Yaj(YS bs pl rows n bo arr tx log builder fence first)packet stop)tab log buf t.
Proof.
intros builder G Joint Ch Fr Low Gap Parent M Name Active Buf Valid View Pl Bo Floor(Inv&Ord)Run Flow Seed KeyEnd EndBuf B0.
pose proof View as View';injection View' as Mem Dom Be.
rewrite failed_message_code in Run.
destruct(Yqv Yiw _ _ _ _ ltac:(apply Yno;unfold Ynb;cbn[List.In];tauto) (proj1 M)Run Flow)as(a&Roll&After).
destruct(YaB YE Yiw u)as(k&W).
destruct(Yf6M s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first Joint Ch Fr Low Gap Parent M Name Active Buf Valid View Roll W)as(_&Ja&Ia&Va&High&_).
pose proof(YI _ _ _ _ Roll M)as Ma.
destruct(Yqv YWO _ _ _ _ ltac:(apply Yno;unfold Ynb;cbn[List.In];tauto) (proj1 Ma)After Flow)as(b&Merge&Next).
destruct(Yqv Yqz _ _ _ _ ltac:(apply Yno;unfold Ynb;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma))Next Flow)as(c&Refund&End).
assert(Account:evaluate(YoR,a)=(None,c)).
{ unfold YoR;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
pose proof(Ydf1 a c parent previous None _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr Ia Account)as Ic.
pose proof(Yf64 a c None parent _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr(proj1(proj1 Ia))Va Account)as Vc.
pose proof(YI _ _ _ _ Account Ma)as Mc.
pose proof(proj1(proj1 Ia))as Act.
assert(FC:Yfyo c parent fence).
{ pose proof Fr as(Pf&Roof&_).
change(w2n parent+280<=2965299200)in Roof.
assert(Keep:forall i,i=144 \/i=216 ->Yl c parent i=Yl u parent i).
{ intros i I;unfold Yl;rewrite(YNF a c parent None(proj1 Ma)Act Account).
- rewrite High;[now rewrite Mem|rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros j J Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct I as[->| ->];destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
unfold Yfyo;rewrite(Keep 144 ltac:(tauto)),(Keep 216 ltac:(tauto));exact Floor. }
destruct Joint as(_& (ev&rec&x&y&Fc&_&_& (Ev&_) &_& (bound&Rows) &Links) &_).
unfold YF in Ev,Ch;rewrite Ch in Ev;injection Ev as<-.
assert(Ru:Yfs u bound child x y).
{ destruct Rows as(A&B&Wa&Wb&Ra&Rb&Sep).
unfold Yfs;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb(conj(Yij s u bound x Mem Dom Be Ra)(conj(Yij s u bound y Mem Dom Be Rb)Sep)))))). }
destruct(Yf0f head u a child bs pl rows n bo arr tx log buf cell dir msg fence first floor(Yaj(YS bs pl rows n bo arr tx log builder fence first)packet stop)bound x y M Name(fun _ _ W=>or_introl W)Inv Ord Ru(Yox s u child msg Mem Links)Fc Roll)as(Ta&Oa&_).
pose proof(Yf0g head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop a c parent None Ma Act Fr Account(conj Ta Oa))as GC.
pose proof(Yhf8 head u a child bs pl rows n bo arr tx log buf cell dir msg fence first floor(Yaj(YS bs pl rows n bo arr tx log builder fence first)packet stop)bound x y tab _ M Name(fun _ _ W=>or_introl W)Inv Ord Ru(Yox s u child msg Mem Links)Fc Roll Seed KeyEnd EndBuf(fun _ _ W=>or_introl W)B0)as Ba.
destruct(evaluate_invariants _ _ _ _ Account)as(D&_&B&_).
refine(Yhf7 head c t YBc parent previous r bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop _ tab(or_introl eq_refl)Mc Fr Ic Vc Pl Bo FC GC End Flow Seed KeyEnd EndBuf _).
refine(Y7k head a c _ _ _ _ _ _ _ _ _ Seed KeyEnd EndBuf D B(fun k _=>Y95 a c None k(proj1 Ma)Account)_ Ba).
destruct Fr as(Pf&Roof&_).
intros z Bound;apply(YNF a c parent None(proj1 Ma)Act Account z).
intros i I E;subst z;unfold accounting_slots in I;cbn in I.
change(w2n parent+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616 in*.
rewrite Yo in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QcBo.
Module QcBp.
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
Import QN QU Qao QQ QJ Qaa QaG QaP Qcs QuO Qa2 Qyh QSd Qb9 QbA QzT QsB Qb2 Qas.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QcA2 Qc9w Qc3f Qay.
Section Suffix.
Context {F:Type}(head:state 64 F)(bs tx msg fence first tab log buf:word 64)(region:word 64 ->N ->Prop).
Context(Seed:Ygf head bs tab)(High:w2n(YD bs)+64<=w2n tx)(EndBuf:w2n buf<=w2n tx).
Let Good:=band_state head bs tx msg fence first region tab log buf.
Local Example copy_registered:forallb(fun k=>call_global_check k(preserves_key k 8)Ytj)(Yag true::Yjb)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_registered:forallb(fun k=>call_global_check k(preserves_key k 8)YjE)(Yag true::Yjb)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhfB(s t:state 64 F)hi:mapped s ->hi+32<dimword 64 ->YxU s scratchStart hi ->evaluate(Ytj,s)=(None,t) ->Good s ->Good t.
Proof.
intros M End Range Run Gi.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
pose proof(Yde9 s t scratchStart hi(proj1 M)End Range Run)as K.
assert(Keys:forall k,List.In k(Yag true::Yjb) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(YbN _ _(YbK _ 8)_((proj1(forallb_forall _ _))copy_registered _ Kk)s t _(proj1 M)Run). }
refine(Y7k head s t bs tx msg fence first region tab log buf Seed High EndBuf Dom Be _ _ Gi);[intros;apply Keys;now right|intros;apply K;now left].
Qed.
Local Example release_writes_checked:Yqo YjE=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhfC(s t:state 64 F) (ev:word 64)r:mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->evaluate(YjE,s)=(r,t) ->Good s ->Good t.
Proof.
intros M Fe Ev Run Gi.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n ev ->memory t a=memory s a).
{ intros a A.
assert(Safe:Yft YjE s a).
{ destruct Yaxd as(Calls&Glob&Body).
apply(YCY _ _ _ _ _ _(proj1 M)Ev(Yz6 _ _ Glob)(Yxj _ _ Calls)Body).
intros i[<-|[]]E;apply A;rewrite E,Off by lia;lia. }
exact(YhE YjE s a(proj1 M)Safe(YjE,s)(reached_root _ _)release_writes_checked r t Run). }
assert(Keys:forall k,List.In k(Yag true::Yjb) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(YbN _ _(YbK _ 8)_((proj1(forallb_forall _ _))release_registered _ Kk)s t _(proj1 M)Run). }
refine(Y7k head s t bs tx msg fence first region tab log buf Seed High EndBuf Dom Be _ _ Gi);[intros;apply Keys;now right|intros;apply HK;lia].
Qed.
Import QsL QK6 Qmo QcG QBm QzF QBx Qag Qck QaG.
Lemma YhfD root(start s t:state 64 F)kind r hi:mapped s ->Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached root start Yeo s ->hi+32<dimword 64 -> (forall p u o,(p=Ykj \/p=YlU) ->reached root start p s ->evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u/\(o=None ->YxU u scratchStart hi)) ->evaluate(YjG,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Good t.
Proof.
intros M K NC At End Arms Run Flow.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity. }
unfold YjG in Run;apply(YaxU _ _ _ _ _ _ G)in Run.
pose proof(YbO3 _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in*end.
assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u/\ (o=None ->YxU u scratchStart hi)).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn& ->)];discriminate Pick];pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm;[apply(Arms Ykj u o(or_introl eq_refl)Arm Pick OK)|apply(Arms YlU u o(or_intror eq_refl)Arm Pick OK)]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
- injection Run as<- <-;exact(proj1(Transfer u(Some q)Pick Flow)).
- destruct(Transfer u None Pick(or_introl eq_refl))as(Gu&Imp).
destruct Flow as[->|(exn& ->)].
+exact(YhfB u t hi(YI _ _ _ _ Pick M)End(Imp eq_refl)Run Gu).
+exfalso;exact(Yno Ytj ltac:(unfold Ynb;cbn[List.In];tauto)u t exn(eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M))Run).
Qed.
Theorem YhfE root(start s t:state 64 F)kind ev r hi:mapped s ->Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached root start Yeo s ->YH ev ->YF s ev ->hi+32<dimword 64 -> (forall p u o,(p=Ykj \/p=YlU) ->reached root start p s ->evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u/\(o=None ->YxU u scratchStart hi)) -> ((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->evaluate(Yeo,s)=(Some r,t) ->Good t.
Proof.
intros M K NC At Fr Act End Arms Flow Run.
pose proof(fun u o=>YhfD root start s u kind o hi M K NC At End Arms)as Keep.
change(evaluate(Seq YjG YjE,s)=(Some r,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YjG,s))as[[q|]u]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv& ->)|(exn& ->)].
+exfalso;exact(YiD YjG eq_refl _ _ _ Prefix).
+exact(Keep t _ Prefix(or_intror(ex_intro _ exn eq_refl))).
- pose proof(YI _ _ _ _ Prefix M)as Mu.
assert(Ev:YF u ev).
{ unfold YF;rewrite(Yap _ _(proj1 active_writer_table)(YjG,s)(proj1 M)dispatch_before_release_check None u Prefix);exact Act. }
exact(YhfC u t ev _ Mu Fr Ev Run(Keep u None Prefix(or_introl eq_refl))).
Qed.
End Suffix.
End QcBp.
Module QcBq.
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
Import QN QT QQ QaT QU QZ QqO QaG QaP Qao QUD Qmo Q8T QB6 QRo QzT Qas.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qc9w Qc3f Qay QcBl QaC Qyh QcBn QbOU QcBo QcBp QbU QC5 QBm QbOT QuO QJ Qos Qb0 QbE QAc QaP QsL QSd QzF.
Section Dispatch.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop:word 64).
Let Good:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Theorem YhfF root(start s u t:state 64 F)kind child parent previous rec r hi tab:let builder:=BuilderKeyBuffer buf in Yfk bs pl rows n bo arr tx log builder msg fence first s ->YF s child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybh s parent msg ->mapped u ->Ya u(strlit "child")child ->YF u parent ->Yex u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yae u parent ->holds(suspended_output parent rec)(memory s) -> (memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Good u ->Ya u(strlit "kind")kind ->kind<>n2w 2 ->reached root start Yeo u ->hi+32<dimword 64 -> (forall p v,(p=Ykj \/p=YlU) ->reached root start p u ->evaluate(p,u)=(None,v) ->YxU v scratchStart hi) ->w2n child+280<=w2n parent -> (forall hp old fresh warm,YYq u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->let P:=Yfyz bs tx msg((old++fresh)++warm)parent fence in Yjl u parent P/\YvD u P) -> ((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->evaluate(Yeo,u)=(Some r,t) ->Ygf head bs tab ->w2n(YD bs)+64<=w2n tx ->w2n buf<=w2n tx ->band_state head bs tx msg fence first(Yaj(YS bs pl rows n bo arr tx log builder fence first)packet stop)tab log buf u ->band_state head bs tx msg fence first(Yaj(YS bs pl rows n bo arr tx log builder fence first)packet stop)tab log buf t.
Proof.
intros builder Joint Ch Fr Low Gap Parent M Name Ev Active Buf SO View Pl Bo Gu K NC At High Range Above Sites Flow Run Seed KeyEnd EndBuf B0.
apply(YhfE head bs tx msg fence first tab log buf _ Seed KeyEnd EndBuf root start u t kind parent r hi M K NC At Fr Ev High);[|exact Flow|exact Run].
intros p v o Which Site Arm OK;split;[|intros ->;exact(Range p v Which Site Arm)].
destruct Which as[->| ->].
- pose proof View as V;injection V as Mem Dom Be.
assert(Su:holds(suspended_output parent rec)(memory u))by(now rewrite Mem).
exact(YhfA head s u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop tab Joint Ch Fr Low Gap Parent M Name Active Buf(YdfH u parent rec _ _ _ _ _ _ _ _ _ _ _ _ Su)View Pl Bo(or_introl(proj1 Su))Gu Arm OK Seed KeyEnd EndBuf B0).
- unfold YlU in Arm,Site.
destruct(Yqv Ydm YuW _ _ _ ltac:(apply Yno;unfold Ynb;cbn[List.In];tauto) (proj1 M)Arm OK)as(c&Succ&End).
destruct(Yfz0 head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop M Fr Above Name Active Pl Bo Gu Sites Succ)as(Gc&Ic&Fields).
injection View as Mem Dom Be.
assert(Zero:Yl c parent 216=Word(n2w 0)).
{ rewrite Fields by(unfold YBp;cbn;tauto).
unfold Yl;rewrite Mem;exact(proj1 SO). }
refine(Yhf7 head c v YuW parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop _ tab(or_intror eq_refl) (YI _ _ _ _ Succ M)Fr Ic(or_introl Zero)Pl Bo(or_introl Zero)Gc End OK Seed KeyEnd EndBuf _).
exact(Yhf9 head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop _ tab M Fr Above Name Active Pl Bo Gu Sites Succ Seed KeyEnd EndBuf B0).
Qed.
End Dispatch.
End QcBq.
Module QcBr.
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
Import QN Qao QQ QaP Qb0 Qos QqO QbE QzT QAc Qas QbOU QdS QZ QT QbRe Q97 QbRf QP8 Qc5 QLb Qcu QeC QfC QX4 Qcn Q2P QsB Qds Qb2.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QcA2 Qc9w Qc3f Qay QaC QcBq QbU.
Theorem YhfG {F}(head s t:state 64 F)child rec parent previous kind message result bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop tab:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped s ->G s ->Yfk bs pl rows n bo arr tx log builder msg fence first s ->Ya7 s child rec ->Yjk s rec parent previous kind message ->kind<>n2w 2 ->w2n child+280<=w2n parent ->YWm s parent ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybh s parent msg ->Yae s parent ->holds(suspended_output parent rec)(memory s) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ycx s bs tx msg fence first[(parent,previous)] ->YcF s parent previous ->YJ8 s parent bs pl rows n bo arr tx log builder msg fence first ->Yvl s parent fence -> ((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->evaluate(Yh guestFn_finish_child,s)=(Some result,t) ->Ygf head bs tab ->w2n(YD bs)+64<=w2n tx ->w2n buf<=w2n tx ->band_state head bs tx msg fence first(Yaj(YS bs pl rows n bo arr tx log builder fence first)packet stop)tab log buf s ->band_state head bs tx msg fence first(Yaj(YS bs pl rows n bo arr tx log builder fence first)packet stop)tab log buf t.
Proof.
intros builder G M Gs Joint Stack Link Kind Above Saved Fr Low Gap Parent Buf SO Pl Bo C Pk Logs Floor Flow Run Seed KeyEnd EndBuf B0.
assert(OK:result<>Error)by(destruct Flow as[(v& ->)|(v& ->)];discriminate).
destruct(Yg8Z s t child rec parent previous kind message result OK(proj1(proj2 Stack))(proj1 Stack)Link Kind Run)as(u&last&At&Ev&Cur&Ch&Ki&Ms&Frame&Dispatch&End&Code&Dom&Mark&MemMark&Off&Size&_).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(Mem:memory u=memory s)by exact(f_equal(@memory _ _)Frame).
assert(Byte:be u=be s)by exact(f_equal(@be _ _)Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k(Yag true::Yjb) ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfO s parent previous)).
unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yjb,YmU in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply Yv2;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:Yex u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(YR2 s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia)Saved(proj1 Joint))). }
assert(Bu:Yae u parent).
{ apply(Yjs s u parent);[rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfO s parent previous));unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yl;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:Ycx u bs tx msg fence first[(parent,previous)]).
{ eapply YfGm;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p r[E|[]];injection E as<- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:YcF u parent previous).
{ apply(Yop s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h&H&B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:Yvl u parent fence)by(unfold Yvl,Yl;rewrite Mem;exact Floor).
pose proof(Y9B u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu(YVT s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu)as Sites.
pose proof Fr as(_&Roof&_);change(w2n parent+280<=2965299200)in Roof.
set(I:=band_state head bs tx msg fence first(Yaj(YS bs pl rows n bo arr tx log builder fence first)packet stop)tab log buf).
assert(Iu0:I u).
{ refine(Y7k head s u _ _ _ _ _ _ _ _ _ Seed KeyEnd EndBuf Dom Byte _ _ B0).
- intros;apply Keys;now right.
- intros;now rewrite Mem. }
assert(Gl:I last).
{ refine(YhfF head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop finish_body s s u last kind child parent previous rec result(w2n parent)tab Joint(proj1 Stack)Fr Low Gap Parent Mu Ch Ev Iu Bu SO View Pl Bo Gu Ki Kind At ltac:(change(dimword 64)with 18446744073709551616;lia)_ Above Sites Flow Dispatch Seed KeyEnd EndBuf Iu0).
intros p v Which _ Arm.
exact(Yg8Y head s u v child parent previous rec p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Joint(proj1 Stack)Fr Low Gap Parent Mu Ch Iu Bu SO View Pl Bo Gu Above Sites Off Size Which Arm). }
exact(band_state_frame head last t _ _ _ _ _ _ _ _ _(eq_sym End)Gl).
Qed.
End QcBr.
Module QcBs.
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
Import QaC Qc9v QnK Qc3f QzT Qc9u Qui Qas QZ QbU FrameIterationWork Qa4 QaE Qbq QaR QQ QaH Qab Qnp QaQ QN Qau Qay.
Import QcBi QbRq.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QJ QAx QcF Qgj FrameIterationWork QdE Qnp.
Import Qc9w QnK QbRv QmI QzT QbRb Qbfu Qui QcI QZ QfK QlE QaE Qos QQ Qab QaQ QN QbmE QaC Qas QcBk QbmF QcBr Qb1J.
Section Driver.
Local Abbreviation F:=HostMemory.HostMemory.
Context(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address tab:word 64).
Let X:=band_owns(Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)bs buf.
Let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let L:=@YhL F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Let I:=(fun x:state 64 F=>Y7 x bs tx msg fence first X/\Ypm head x bs tab log buf).
Definition YhfH(x y:state 64 F):Prop:=forall mid ep fin en z result,reached YR(dec_clock x)Ybo mid ->Yj mid=Yj x ->evaluate(epilogue_call,mid)=(None,ep) ->eval ep YlL=Some(ValWord(n2w 0)) ->reached Ybo mid Ygg ep ->evaluate(Ygg,ep)=(None,fin) ->Yj y=Yj fin ->Yj en=Yj ep ->reached Ygg ep Qcu.finish_body en -> ((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->evaluate(Qcu.finish_body,en)=(Some result,z) ->G en ->I en ->(exists ptr,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord ptr) /\Yl en ptr 16=panSem.Word(n2w 2)) ->I z.
Theorem YhfI start x y:mapped x ->G x ->L x ->w2n msg+176<=w2n packet ->88<=w2n bs ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->w2n log+YP<=w2n tx ->w2n tx+72<=w2n address ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ygf head bs tab ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x ->YbZ start x ->Yfk bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->Ye2 bs tx msg fence first x ->YhfH x y ->Yhf4 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop tab x y.
Proof.
intros Mx Gx Live Fit Low Before Key Hi Bt After Addr Pl Bo Seed Sep Bank Joint Read Create mid ep fin en z result Site Frame Epi Test At Arm End Same Visit Flow Eval Gen Ien.
assert(M:mapped mid)by(change(mapped(Yj mid));rewrite Frame;exact Mx).
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Frame Gx)as Gm.
assert(Lm:L mid)by(eapply YyZ;[exact Frame|exact Live]).
assert(Cut:clock mid<=clock x)by(pose proof(Y6u _ _ _ _ Site)as Hcut;change(clock mid<=clock x-1)in Hcut;lia).
destruct(Ygva start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x mid ep en M Gm Gen Lm Fit Before After ltac:(lia)Addr Frame Cut Sep Bank Joint Read Epi Test Same)as[(Entry&_)|Tag].
- assert(Men:mapped en)by(change(mapped(Yj en));rewrite Same;exact(YI _ _ _ _ Epi M)).
destruct Entry as(J&child&rec&parent&prev&kind&message&St&Link&Kind&Above&Saved&Fr&Lo&Gap&Parent&Buf&SO&C&Pk&Logs&Floor&Rlog).
exact(YhfG head en z child rec parent prev kind message _ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop tab Men Gen J St Link Kind Above Saved Fr Lo Gap Parent Buf SO Pl Bo C Pk Logs Floor Flow Eval Seed ltac:(lia)Bt Ien).
- exact(Create mid ep fin en z result Site Frame Epi Test At Arm End Same Visit Flow Eval Gen Ien Tag).
Qed.
End Driver.
End QcBs.
Module QcBt.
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
Import Qbm5 Qbxo Q34 QzT Qbgc QbQu Q5m Q63 Qui Qbxf QbmJ Qbxj Qbxg QbxR Qc7O Qbgb Q9e Qbis QXd QbWU Qbm7 Qb2 Qas QZ QU Qaa QaG QbE QqO Qos QQ QLb QP8 QuO Qcn Qab QsB QaQ QN Qds QdS QbbQ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcA2 Qc9w Qc3f Qay QaC QcBo QbU.
Lemma YhfJ(head mid x:S)bs tx msg fence first tab log buf region parent prev:Yj x=Yj(YfO mid parent prev) ->Ygf head bs tab ->w2n(YD bs)+64<=w2n tx ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf mid ->band_state head bs tx msg fence first region tab log buf x.
Proof.
intros X Seed KeyEnd EndBuf B0.
assert(MemX:memory x=memory mid)by exact(f_equal(@memory _ _)X).
assert(Dom:memaddrs x=memaddrs mid)by exact(f_equal(@memaddrs _ _)X).
assert(Byte:be x=be mid)by exact(f_equal(@be _ _)X).
assert(Names:forall name,List.In name(Yag true::Yjb) ->FLOOKUP(globals x)name=FLOOKUP(globals mid)name).
{ intros name InK;rewrite(f_equal(@globals _ _)X:globals x=globals(YfO mid parent prev)).
unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yjb,YmU in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
refine(Y7k head mid x _ _ _ _ _ _ _ _ _ Seed KeyEnd EndBuf Dom Byte _ _ B0).
- intros;apply Names;now right.
- intros;now rewrite MemX.
Qed.
Lemma YhfK(before s mid x v:S)o head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first tab child rec parent prev message rest:let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in mapped s ->mapped mid ->G mid ->YrV s mid bs tx msg ->YgkT s mid child ->YDE bs pl rows n bo arr tx log buf msg fence first s ->YsA before s child rec parent prev(n2w 2)message rest -> (forall a,w2n rec<=w2n a ->YgkH child a ->memory mid a=memory s a) ->Yj x=Yj(YfO mid parent prev) ->mapped x ->Ya x(strlit "child")child ->evaluate(Ykj,x)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ygf head bs tab ->w2n(YD bs)+64<=w2n tx ->w2n buf<=w2n tx ->band_state head bs tx msg fence first(Yaj(YS bs pl rows n bo arr tx log builder fence first)packet stop)tab log buf mid ->band_state head bs tx msg fence first(Yaj(YS bs pl rows n bo arr tx log builder fence first)packet stop)tab log buf v.
Proof.
intros G builder M Mid Gm Replay Safe Parked Return High X Mx Name Arm Flow PlF BoF Seed KeyEnd EndBuf B0.
destruct Parked as(Joint&ev&r&p&pr&tag&m&Stack&Link&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&Chain&Pk&Logs&FloorL&Rlog).
destruct Return as(_&_&_&Fc&Rlo&Rhi&Ahead&Fp&Top&A&R&EnLink).
pose proof Stack as(Ev0&Cur0& (ew&Empty) &Pl);unfold YF in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&_).
pose proof EnLink as(L0&L8&_).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)by(intros a H L;exact(High a ltac:(lia)(YMZ child a Fc(or_intror L)))).
pose proof Safe as(Keep&Keys).
assert(St:Ya7 mid child rec).
{ split;[unfold YF;rewrite Keys by(cbn;tauto);exact A|split;[rewrite Keys by(cbn;tauto);exact R|split]].
- exists ew;rewrite Keys by(cbn;tauto);exact Empty.
- exact(Ygkc s mid child child Safe Fc(or_introl eq_refl)Pl). }
destruct(Replay(YRR s bs pl rows n bo arr tx log builder msg fence first Joint))as(Reads&Cells).
assert(Jm:Yfk bs pl rows n bo arr tx log builder msg fence first mid).
{ pose proof(Yqg mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
refine(Yg5r mid child rec bs pl rows n bo arr tx log builder msg fence first Tables(proj1(proj1(proj2 Gm)))Reads Fc Rlo Rhi St _ _).
- destruct Joint as(_&_& (e&rr&_&_& (E&_) &B)).
unfold YF in E;rewrite A in E;injection E as<-.
exact(recovery_buffer s mid child child Safe Fc(or_introl eq_refl)B).
- destruct Joint as(_& (e&rr&a&b&_&_&_& (E&_) &_&_&Links) &_).
unfold YF in E;rewrite A in E;injection E as<-.
exact(Ygkd s mid child child Safe Fc(or_introl eq_refl)msg Cells Links). }
pose proof(Ygkd s mid child parent Safe Fr(or_intror Above)msg Cells Parent)as Pm.
assert(Slot:forall i,i<=232 ->Yl mid parent i=Yl s parent i).
{ intros i L;unfold Yl;apply Hi;destruct Fr as(H&EndP&_);rewrite Yo by(assert(DimBound:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:YWm mid parent).
{ apply(Ydev s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(YR2 mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first St ltac:(lia)Placed(proj1 Jm))as Idx.
assert(MemX:memory x=memory mid)by exact(f_equal(@memory _ _)X).
assert(Ix:Yex x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Dom:memaddrs x=memaddrs mid)by exact(f_equal(@memaddrs _ _)X).
assert(Byte:be x=be mid)by exact(f_equal(@be _ _)X).
assert(Names:forall name,List.In name(Yag true::Yjb) ->FLOOKUP(globals x)name=FLOOKUP(globals mid)name).
{ intros name InK;rewrite(f_equal(@globals _ _)X:globals x=globals(YfO mid parent prev)).
unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yjb,YmU in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(BufferX:Yae x parent).
{ apply(Yjs mid x parent);[rewrite(f_equal(@globals _ _)X:globals x=globals(YfO mid parent prev));unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yl;rewrite MemX;reflexivity|].
exact(recovery_buffer s mid child parent Safe Fr(or_intror Above)Buf). }
assert(Zero:Yl x parent 216=panSem.Word(n2w 0)).
{ unfold Yl;rewrite MemX;exact(eq_trans(Slot 216 ltac:(lia))(proj1 SO)). }
assert(View:(memory x,memaddrs x,be x)=(memory mid,memaddrs mid,be mid)).
{ rewrite MemX,(f_equal(@memaddrs _ _)X:memaddrs x=memaddrs mid),(f_equal(@be _ _)X:be x=be mid);reflexivity. }
assert(Gx:G x).
{ eapply Yv2;[exact Mid|exact Dom|exact Byte|intros;apply Names;now right|apply Names;now left|intros;now rewrite MemX|exact Gm]. }
refine(YhfA head mid x v child parent prev o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop tab Jm(proj1 St)Fr Low Gap Pm Mx Name Ix BufferX(or_introl Zero)View PlF BoF(or_introl Zero)Gx Arm Flow Seed KeyEnd EndBuf _).
exact(YhfJ head mid x _ _ _ _ _ _ _ _ _ parent prev X Seed KeyEnd EndBuf B0).
Qed.
End QcBt.
Module QcBu.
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
Import Qbc7 Qbxo Qbxg Q9e Qbis QbWU QbOU Q97 Qas QZ QBm Qa2 QU QC5 QXw Qmo Qaa Qao QaG QqO Qbn QQ QP8 Qcn Qab QN QLm Q8T Qbc6 QzT QsB Qb2.
Open Scope N_scope.
Local Example tail_registered:forallb(fun k=>call_global_check k(preserves_key k 8)push_address)(Yag true::Yjb)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcA2 Qc9w QcBn Qay Qc3f.
Theorem YhfL(head s t:S)ev rec r bs pl rows n bo arr tx log buf msg fence first region tab:let builder:=BuilderKeyBuffer buf in mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yl3 s ev rec ->Yex s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(YJR,s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Ygf head bs tab ->w2n(YD bs)+64<=w2n tx ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf s ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros builder M Fr Low Gap Bank Ix Run Flow Seed KeyEnd EndBuf B0.
pose proof(proj1 Ix)as(Act&Cur& (empty&Emp) &Stack).
destruct(YgY9 s t r ev empty(proj1 M)Act Emp Run Flow M)as(x&z&Mx&G&Dx&Bx&Clear&Push&End).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Slots:forall i,List.In i[8;16;232] ->Yl x ev i=Yl s ev i).
{ intros i I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in I,J;rewrite !Yo in Eq by lia;lia. }
pose proof(YAq s x ev rec Slots Bank)as Bk.
assert(Sx:Ya7 x ev rec).
{ split;[unfold YF;now rewrite G|split;[now rewrite G|split;[exists empty;now rewrite G|]]].
destruct Stack as(base&sp&cap&fp&top&L);exists base,sp,cap,fp,top;rewrite !Slots by(cbn;tauto);now rewrite G. }
assert(Flow':YaZ r)by(destruct Flow as[->|(exn& ->)];[exact Logic.I|reflexivity]).
destruct(Yub push_address x z ev rec 1 r ltac:(vm_compute;reflexivity)Mx Fr Sx Push Flow')as((Ez&Cz&_) &Keys&Keep).
destruct(evaluate_invariants _ _ _ _ Push)as(D&_&B&_).
assert(W:forall a,w2n a+8<=scratchStart ->memory z a=memory s a).
{ intros a A;rewrite(Keep a A);apply Clear;intros i I Eq;subst a;cbn in I;rewrite Yo in A by lia;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
refine(Y7k head s t _ _ _ _ _ _ _ _ _ Seed KeyEnd EndBuf Dom Be _ _ B0).
- intros k InK;rewrite(f_equal(@globals _ _)End:globals t=globals z),<-G.
apply Keys;apply in_or_app;now right.
- intros;rewrite(f_equal(@memory _ _)End:memory t=memory z);apply W;assumption.
Qed.
Theorem YhfM(head u v:S)child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop region tab:let builder:=BuilderKeyBuffer buf in mapped u ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YhHm head u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first parent previous ->evaluate(YAx,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Ygf head bs tab ->w2n(YD bs)+64<=w2n tx ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf u ->band_state head bs tx msg fence first region tab log buf v.
Proof.
intros builder Mu Fr Low Gap Above Ch Pl Bo(Gu&Iu&Bank&Cu&Pu&Logs&Fu&ReservedLog&Clear&Capacity)Arm Ok Seed KeyEnd EndBuf B0.
pose proof(Y9B u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu)as Sites.
rewrite create_success_structure in Arm.
destruct(Yqv Ydm YJR _ _ _ ltac:(apply Yno;unfold Ynb;cbn[List.In];tauto) (proj1 Mu)Arm Ok)as(c&Succ&Tail).
destruct(Yfz0 head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(Gc&Ic&Fields).
assert(Bc:Yl3 c parent previous).
{ apply(YAq u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold YBp;cbn in Hit|- *;tauto. }
pose proof(YI _ _ _ _ Succ Mu)as Mc.
refine(YhfL head c v parent previous o bs pl rows n bo arr tx log buf msg fence first region tab Mc Fr Low Gap Bc Ic Tail Ok Seed KeyEnd EndBuf _).
exact(Yhf9 head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop region tab Mu Fr Above Ch Iu Pl Bo Gu Sites Succ Seed KeyEnd EndBuf B0).
Qed.
End QcBu.
Module QcBv.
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
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcD Qjo Qc7Q Qbm5 Qbx7 Qc6y Qbxo Qbgh Qhc QnK Qbgc Q63 Qc7P Qbgb QXd QbOH QDp QbWT QbWU Qbm7 Qas QZ Qag QjD Qck Qcu Qyh Qvx QbQw QaG QaE QbJ QK6 QQ Qac QJ Qab QaS QY QN QG QcG QbOT Qui QzT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QU QcBp Qc9w QcBt QcBu Qc3f Qay QaC QbU.
Lemma YhfN input ctxt s0 k start before rest kb head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result tab:w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YBM bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start before ->YkR before en ->Yx0 before msg -> (exists ws item,Yaz before ws item/\Yaz en ws item) ->YDE bs pl rows n bo arr tx log buf msg fence first en ->YsA before en child rec parent prev(n2w 2)message rest ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en ->YhL bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)en ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->storage_layout start en bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb ->packet_live en en parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96) ->mapped en ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->reached QG.entry_call start Qcu.finish_body en -> ((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) -> (forall sn mid,Yj sn=Yj en ->evaluate(YcE,sn)=(None,mid) ->returned_deposit en sn mid child message ->Yl mid child 160=panSem.Word(n2w 0) /\ (forall low,YaK low(globals en) ->YaK low(globals mid)) /\ ((exists L,YbL en bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L/\ ~YbL mid bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L) ->False) /\ (exists ws item,Yaz en ws item/\Ych mid ws bs/\Ylc pl bs msg item/\ YbS mid ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)) ->YhWO head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result ->Ygf head bs tab ->w2n(YD bs)+64<=w2n tx ->w2n buf<=w2n tx ->let I:=band_state head bs tx msg fence first(Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab log buf in(forall sn mid,reached Qcu.finish_body en YcE sn ->Yj sn=Yj en ->Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->Ya sn(strlit "msg")message ->evaluate(YcE,sn)=(None,mid) ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop mid ->I en ->I mid) ->I en ->I z.
Proof.
intros Pl Bo Bx Prot Safe Caches Parked Target Ge Le Fit Before After Low Ord Layout ParentLive M D Boot Root Result Cache(sn&mid&u&last&Site&Frame&K&Ch&Ms&Pre&Gm&Mm&Records&Replay&High&Keys&Choice&At&Child&Kind&Msg&Shift&Dispatch&End&Mark&Mem&Saved)Outer KeyEnd EndBuf I ProtectPrefix Ie.
pose proof(ProtectPrefix sn mid Site Frame K Ch Ms Pre Gm Ie)as Im.
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(reached_trans _ _ _ _ _ _ Root At)as StartU;rewrite Boot in StartU.
destruct(YeV input ctxt s0 k _ _ u(strlit "evm_empty")D StartU(or_introl eq_refl))as(e0&Empty0).
pose proof Target as(_&_&_&_&_&_&_&ParentFrame&_).
assert(Arms:forall t o,evaluate(YjG,u)=(o,t) -> (o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->I t).
{ intros t o PrefixRun Flow.
destruct(YhGV _ en u t child e0 o At Kind Child Empty0 PrefixRun Flow)as(p&v&Name&Which&Seen&Run&FrameV).
set(x:=set_var(strlit "empty")(ValWord e0)u)in*.
assert(Eq:Yj x=Yj u)by reflexivity.
enough(BothEnd:I v)by exact(band_state_frame head v t _ _ _ _ _ _ _ _ _ FrameV BothEnd).
assert(Cell:Yl u child 160=Yl mid child 160).
{ unfold Yl;rewrite(f_equal memory Shift:memory u=memory mid);reflexivity. }
rewrite Cell in Which.
{ destruct Choice as[F|(Z&Ret&Rest)],Which as[(F' &P)|(Z' &P)];try contradiction.
- subst p.
pose proof Parked as(_&ev&r&par&pr&tag&m& (_&_& (empty&Empty) &_) &_).
pose proof Target as(_&_&_&Fr&_&_&_&_&_&Act&_).
assert(Me:mapped sn)by(change(mapped(Yj sn));rewrite Frame;exact M).
assert(Ae:YF sn child)by(change(YF(Yj sn)child);rewrite Frame;exact Act).
assert(Ee:FLOOKUP(globals sn)(strlit "evm_empty")=Some(ValWord empty))by(rewrite(f_equal globals Frame:globals sn=globals en);exact Empty).
destruct(YgkZ head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address en sn mid child message empty(proj1 M)Me(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en sn Frame Ge) (YyZ bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)en sn Frame Le)Fit Before After Low Ord Fr Ae Ee Site K Ch Ms Pre)as[Returned|(_&Protect&_)];[exfalso;exact(F(proj1(Cache sn mid Frame Pre Returned)))|].
exact(YhfK before en mid x v o head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first tab child rec parent prev message rest M Mm Gm Replay(Ygka en sn mid child Frame Protect)Parked Target High(eq_trans Eq Shift) (path_mapped _ _ _ _ M Seen)Name Run Flow Pl Bo Outer KeyEnd EndBuf Im).
- destruct(Cache sn mid Frame Pre Ret)as(_&Grow&Reduce&Prefix).
destruct Rest as(Live&Setter&Words).
pose proof Prefix as(ws&item&Old&_&_&New).
pose proof(YhHn start before en mid x head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest Bx Prot Safe Caches(ex_intro _ ws(ex_intro _ item(conj Old(proj1 New))))M Mm Gm Setter Parked Target High Words Grow(eq_trans Eq Shift)(Ygjz en u x parent prev bs tx msg fence first Eq Saved))as Ready.
pose proof Target as(_&_&_&_&Bottom&Room&Ahead&Fr&Gap&_).
subst p.
refine(YhfM head x v child parent prev o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop _ tab(path_mapped _ _ _ _ M Seen)Fr ltac:(lia)Gap ltac:(lia)Name Pl Bo Ready Run Flow Outer KeyEnd EndBuf _).
exact(YhfJ head mid x _ _ _ _ _ _ _ _ _ parent prev(eq_trans Eq Shift)Outer KeyEnd EndBuf Im).
} }
enough(BothEnd:I last)by exact(band_state_frame head last z _ _ _ _ _ _ _ _ _(eq_sym End)BothEnd).
change(evaluate(Seq YjG YjE,u)=(Some result,last))in Dispatch;rewrite evaluate_eqn in Dispatch;cbn[evaluate_body]in Dispatch;rewrite fix_clock_evaluate in Dispatch.
destruct(evaluate(YjG,u))as[[q|]t]eqn:Body in Dispatch.
- injection Dispatch as -> ->;destruct Result as[(rv& ->)|(exn& ->)].
+exfalso;exact(YiD YjG eq_refl _ _ _ Body).
+exact(Arms last _ Body(or_intror(ex_intro _ exn eq_refl))).
- pose proof(YI _ _ _ _ Body Mu)as Mt.
assert(Ev:YF t parent).
{ unfold YF;rewrite(Yap _ _(proj1 active_writer_table)(YjG,u)(proj1 Mu)dispatch_before_release_check None t Body);exact(proj1 Saved). }
exact(YhfC head bs tx msg fence first tab log buf _ Outer KeyEnd EndBuf t last parent _ Mt ParentFrame Ev Dispatch(Arms t None Body(or_introl eq_refl))).
Qed.
End QcBv.
Module QcBw.
Import QcY Qd1.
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
Import QLN Qbm5 QbmD Qc6v QbmG Qc6y Qbbo Qc6x Qbju Qc7o QnK QbWY QbWX QzT Qbfu Qui Qc7T QXd QDp QbWT Qbm7 QZ QT Qaw Qan FrameIterationWork QaE QQ Qa9 Qac Qai QJ Qab QY QN QG Qd3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qgj QtN QdA QcBv Qc9w Qc3f Qay QaC QbU QU Qcu QfK QlE QjD Qbgc QXd Qbxg Qas.
Definition YhfO(start sys head:S)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb tab:Prop:=let I:=band_state head bs tx msg fence first(Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab log buf in forall x en child rec parent prev message rest,YBM bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start x ->YDE bs pl rows n bo arr tx log buf msg fence first en ->YsA x en child rec parent prev(n2w 2)message rest ->reached(Yh guestFn_process_unchecked_system_transaction)sys Qcu.finish_body en ->YcC bs tx msg fence first en child ->Yl en child 112=panSem.Word message ->Yvi en child rec ->mapped en ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en ->YhL bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)en ->storage_layout start en bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb ->forall sn post,reached Qcu.finish_body en YcE sn ->Yj sn=Yj en ->Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->Ya sn(strlit "msg")message ->evaluate(YcE,sn)=(None,post) ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop post ->I en ->I post.
Theorem YhfP input ctxt s0 k lower sys head x mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let lo:=w2n packet+96 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys Ybo mid ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yal bs tx ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->Yj mid=Yj(dec_clock x) ->clock mid<=clock x ->G mid ->YhL bs pl rows n bo arr tx log buf address msg fence first lo mid ->storage_layout start mid bs pl rows n bo arr tx log buf address msg fence first lo kb ->YBM bs pl rows n bo arr tx log buf address msg fence first lo start x ->Ye2 bs tx msg fence first mid ->Yx0 mid msg ->YfY mid bs pl rows n bo arr tx log buf address msg fence first lo ->Ygf head bs tab ->w2n(YD bs)+64<=w2n tx ->w2n buf<=w2n tx ->YhfO start sys head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb tab ->let I:=band_state head bs tx msg fence first(Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab log buf in forall y ep en z result,evaluate(epilogue_call,mid)=(None,ep) ->eval ep YlL=Some(ValWord(n2w 0)) ->reached Ybo mid Ygg ep ->evaluate(Ygg,ep)=(None,y) ->Yj en=Yj ep ->reached Ygg ep Qcu.finish_body en -> ((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->evaluate(Qcu.finish_body,en)=(Some result,z) ->forall ptr,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord ptr) ->Yl en ptr 16=panSem.Word(n2w 2) ->I en ->I z.
Proof.
intros D start G lo main Mstart Sys Path Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib OriginHead OrderK Pl Bo Fit Low Addr X Cut Gmid L Cmid Bx Rmid Clear Logs Outer KeyEnd EndBuf Deposit I y ep en z result Epi Test ArmPath Arm Same Visit Flow Run ptr Ptr Two Ien.
pose proof(path_mapped _ _ _ _ Mstart(reached_trans _ _ _ _ _ _ Sys Path))as Mm.
change(Yj mid=Yj x)in X.
assert(Mx:mapped x)by(change(mapped(Yj x));rewrite<-X;exact Mm).
pose proof(Yog bs tx msg fence first mid x(eq_sym X)Rmid)as Ready.
pose proof(YhXi mid x msg(eq_sym X)Clear)as Safe.
destruct(YgvY start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb x mid ep en Mx(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop mid x(eq_sym X)Gmid) (YjO start mid x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(eq_sym X)Cmid)Bx(Ywx bs pl rows n bo arr tx log buf address msg fence first lo mid(dec_clock x) (eq_sym X)Logs)Fit Before After Low Addr X Epi Test Same)as(M&Ge&Ce&H&R&Cache&_).
pose proof Bx as(Sep&Bank&Joint).
destruct(Y0H start x ep en Bank Test Same H)as(child&rec&parent&prev&kind&message&rest&Target).
pose proof Target as(Chain&Link&_&_&_&_&_&_&_&_&Cur&_&_&Tag&_).
rewrite Cur in Ptr;injection Ptr as<-;rewrite Tag in Two;injection Two as ->.
pose proof(Ygvb start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x mid ep en Mm Gmid Ge L Fit Before After Low Addr X Cut Sep Bank Joint Ready Epi Test Same)as Parked.
pose proof(YhWK start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x mid ep en child rec parent prev(n2w 2)message rest Mm Gmid Ge L Fit Before After Low Addr X Cut Sep Bank Joint Ready Epi Test Same Target)as ParentLive.
pose proof(Ygqw bs pl rows n bo arr tx log buf msg fence first address lo mid ep Mm L Before After Low Addr Epi)as Restore.
pose proof(Yho x mid en tx msg(YgV x mid tx msg X) (Yho mid ep en tx msg Restore(YgV ep en tx msg Same)))as Calls.
pose proof(reached_trans _ _ _ _ _ _ Path(reached_trans _ _ _ _ _ _ ArmPath Visit))as Here.
assert(Matched:Yl x child 112=panSem.Word message).
{ apply NNPP;intro Mismatch;apply(YgX1 x(proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto. }
assert(Live:YhL bs pl rows n bo arr tx log buf address msg fence first lo en).
{ destruct Ce as(ws&item&L0&_&_&_&_&_&_&prior& (rn&Data) &Base).
exists prior;split;[now exists rn,L0|exact Base]. }
destruct(YhWN x en(set_clock k s0)bs tx msg fence first child rec parent prev message rest(proj1(proj2 Bx))H Calls R(proj1 Ready child(proj1 Chain))Matched Target)as(Loc&Match0&Ex).
refine(YhfN input ctxt s0 k start x rest kb head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result tab Pl Bo Bx H Safe Cache Parked Target Ge Live Fit Before After Low Addr Ce ParentLive M D eq_refl(reached_trans _ _ _ _ _ _ Sys Here)Flow _ _ Outer KeyEnd EndBuf(Deposit x en child rec parent prev message rest Bx Parked Target Here Loc Match0 Ex M Ge Live Ce)Ien).
{ intros sn post Frame Pre Ret.
destruct(YhWN x en(set_clock k s0)bs tx msg fence first child rec parent prev message rest(proj1(proj2 Bx))H Calls R(proj1 Ready child(proj1 Chain))Matched Target)as(LocS&MatchS&ExS).
exact(YhX9 kb input ctxt s0 k lower sys head x en sn post bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest D Mstart(Yac guestAst _ s0 D)Sys Here Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib OriginHead OrderK LocS MatchS ExS Parked Target Frame Pre Ge Live Ret Ce). }
exact(YhWP input ctxt s0 k lower sys head x en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest D Mstart(Yac guestAst _ s0 D)Sys Here Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib OriginHead OrderK(proj1(proj2 Bx))H Calls R(proj1 Ready child(proj1 Chain))Matched Parked Target M Ge Live Fit Low Addr Flow Run).
Qed.
End QcBw.
Module QcBx.
Import QcY Qd1.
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
Import Qbm5 QbmD Qc6v QbmG Qbbo Qbju Qc7o QnK QbWY QbWX QzT Qbfu Qui QDp QbWT Qbm7 QT Qan FrameIterationWork QaE QQ Qa9 Qai QJ Qab QY QN QG Qd3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdA Qc9w Qc3f Qay Qcu Qbgc Qbxg Qas QcBw QcBs Qb1J.
Theorem YhfQ input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let lo:=w2n packet+96 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys YR(dec_clock x) ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yal bs tx ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->G x ->YhL bs pl rows n bo arr tx log buf address msg fence first lo x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YBM bs pl rows n bo arr tx log buf address msg fence first lo start x ->Ye2 bs tx msg fence first x ->Yx0 x msg ->YfY x bs pl rows n bo arr tx log buf address msg fence first lo ->Ygf head bs tab ->w2n(YD bs)+64<=w2n tx ->w2n buf<=w2n tx ->YhfO start sys head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb tab ->YhfH head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop tab x y.
Proof.
intros D start G lo main Mstart Sys Path Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib OriginHead OrderK Pl Bo Fit Low Addr Gx L Cx Bx Rx Clear Logs Outer KeyEnd EndBuf Deposit mid ep fin en z result Site Frame Epi Test At Arm End Same Visit Flow Eval Gen Ien(ptr&Cur&Tag).
assert(Cut:clock mid<=clock x)by(pose proof(Y6u _ _ _ _ Site)as Hcut;change(clock mid<=clock x-1)in Hcut;lia).
exact(YhfP input ctxt s0 k lower sys head x mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb tab D Mstart Sys(reached_trans _ _ _ _ _ _ Path Site)Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib OriginHead OrderK Pl Bo Fit Low Addr Frame Cut(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Frame Gx) (YyZ bs pl rows n bo arr tx log buf address msg fence first lo x mid Frame L) (YjO start x mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Cx)Bx(Yog bs tx msg fence first x mid Frame Rx) (YhXi x mid msg Frame Clear) (Ywx bs pl rows n bo arr tx log buf address msg fence first lo x mid Frame Logs)Outer KeyEnd EndBuf Deposit fin ep en z result Epi Test At Arm Same Visit Flow Eval ptr Cur Tag Ien).
Qed.
End QcBx.
Module QcBy.
Import Qan Qb8V.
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
Import Qcw QLN QbjO QbjP Qbj8 QnK QzT QbUR Qui QbmS QbjE QbjR Qas QZ QT QU QlD Qv8 QaE Qcr QQ Qac QJ QaV Qab QY QaQ QN Qat QJi Qbs Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaa Qc9w Qc3f Qc9u Qay QaC QbU.
Section Hash.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@YhL F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.
Theorem YhfR(s t:state 64 F)ptr len key st pad frontier ret:mapped s ->G s ->Live s ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->Yb6 s st pad frontier ->w2n frontier<=w2n pl/\w2n frontier<=w2n YG ->evaluate(Yh guestFn_set_code,s)=(Some(panSem.Return ret),t) ->exists en fin hp,reached(Yh guestFn_set_code)s Yjj en/\ mapped en/\G en/\Live en/\ Ya en(strlit "h")hp/\Ya en(strlit "code_len")len/\ Ya en(strlit "code")ptr/\Ya en(strlit "addr")key/\ (forall a,YcM hp 32 a ->YC hp 32 a) /\ Ygpo s en bs tx msg fence first hp/\YfW s en tx msg/\YrV s en bs tx msg/\ YkR s en/\Yr8 s en pl tx/\ evaluate(Yjj,en)=(Some(panSem.Return ret),fin) /\Yj t=Yj fin.
Proof.
intros M Gs Ls Code Len Addr Scratch Low Run.
pose proof(proj1(proj1 Gs))as(hp&os&fs&ws&H&Al&Cap&BT&TF&FM&MF&FH&_).
destruct(YgqG s t hp len st pad frontier ret M H Cap Len Scratch Run)as(en&fin&Visit&Hash&Narg&Loc&Top&Span&Gl&D&B&W&Updates&End).
set(next:=Yab hp(n2w 32))in*.
assert(Align:aligned 3 next)by exact(Ymf _ _).
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a)by(intros a L U;apply W;[lia|now left]).
assert(Ge:G en).
{ refine(YgI4 head s en bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp next M Gs PL Before ltac:(lia)Output Array Floor H Top Align ltac:(lia)_ _ _ _ D B _).
5:{ intros a[Lo|[E|(_&_&Sfront&_)]]EndA.
- exact(Band a Lo EndA).
- apply Band;[|exact EndA];pose proof(w2n_lt arr);destruct E as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo by lia;lia.
- apply W;[lia|now left]. }
all:try intros[];rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(Above:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a)by(intros a L;apply Band;lia).
pose proof(YgqF s en bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)hp next Before After H Align ltac:(lia)Gl D B Above Ls)as Le.
destruct(Ygpp s en bs pl rows n bo arr tx log builder msg fence first hp next(Yqg s bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gs))) (Yqg en bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Ge)))H Top Align Span Gl D B Above)as(P&C&R).
exists en,fin,hp;refine(conj Visit(conj(path_mapped _ _ _ _ M Visit)(conj Ge(conj Le(conj Hash(conj Narg(conj _(conj _(conj _(conj P(conj C(conj R(conj _(conj(fun q L(U:w2n q+8<=w2n tx)=>Band q L ltac:(lia))(conj Updates End))))))))))))))).
- unfold Ya;rewrite Loc by discriminate;exact Code.
- unfold Ya;rewrite Loc by discriminate;exact Addr.
- intros x(j&Jj& ->);unfold YC.
assert(Fit:w2n hp+32<=dimword 64)by(pose proof(w2n_lt Yy);lia).
rewrite(YoB hp 32 j Fit Jj).
apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia.
- split;[intros a High;apply W;[lia|right;lia]|split].
+intros k I;rewrite Gl;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite FLOOKUP_UPDATE;reflexivity.
+split;[exact D|intros low(p&Ptr&Bound)].
exists next;split;[exact Top|rewrite(Ydf s hp p H Ptr)in Bound;lia].
Qed.
End Hash.
Section Rule.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@YhL F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.
Let Step:=YSg head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address.
Let Progress:=Ygq0 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address.
Local Abbreviation root:=(Yh guestFn_set_code).
Context(outer:word 64)(Seed:Ygf head bs outer)(KeyEnd:w2n(YD bs)+64<=w2n log)(Hi:w2n log<=w2n buf)(Bt:w2n buf<=w2n tx).
Let Q:=(fun x y:state 64 F=>Ypm x y bs outer log buf).
Let B:=band_state head bs tx msg fence first(Yaj(YS bs pl rows n bo arr tx log builder fence first)packet stop)outer log buf.
Lemma YhfS x y:Yr8 x y pl tx ->Q x y.
Proof.
intros R a W;apply R;destruct Seed as(_&_&Bt0&Tk);destruct W as[H|[->| ->]];try rewrite Yo by(pose proof(w2n_lt tx);lia);lia.
Qed.
Theorem YhfT(s t:state 64 F)ptr len key st pad frontier ret lower:mapped s ->G s ->Live s ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->Yb6 s st pad frontier ->w2n frontier<=w2n pl/\w2n frontier<=w2n YG ->evaluate(root,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->B s -> (forall x y v tab desc hash,reached root s(Yh guestFn_jset)x ->mapped x ->Progress s x hash ->B x ->(forall a,YcM hash 32 a ->YC hash 32 a) ->Ya x(strlit "t")tab ->Ya x(strlit "key")hash ->Ya x(strlit "value")desc ->Yl x tx 48=panSem.Word tab ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Step x y/\Q x y) -> (forall b x y v hash,(b=Yh guestFn_get_account \/b=Yh guestFn_modify_state_commit) ->reached root s b x ->mapped x ->Progress s x hash ->B x ->Ya x(strlit "addr")key ->evaluate(b,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Step x y/\Q x y) ->Step s t/\B t.
Proof.
intros M Gs Ls Code Len Addr Scratch Low Run Time Bs0 Publish Account.
destruct(YhfR head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor s t ptr len key st pad frontier ret M Gs Ls Code Len Addr Scratch Low Run)as(en&fin&hp&Visit&Me&Ge&Le&Hash&Narg&Ptr&Key&Words&Own&C&R&High&Preserved&Updates&Back).
pose proof(Ygq2 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s en hp Ge Le High Own C R)as Initial.
assert(Ts:FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx)).
{ destruct(proj1(proj1 Ge))as(_&_&_&_&_&_&_&_&_&_&_&_&_&T&_);exact T. }
assert(AfterCall:forall b x y v,reached Yjj en b x ->evaluate(b,x)=(Some(panSem.Return v),y) ->reached root s b x/\mapped x/\lower<=clock y).
{ intros b x y v Hit Body;pose proof(reached_trans _ _ _ _ _ _ Visit Hit)as Site.
pose proof(YaP _ _ _ _ Site)as H;rewrite Run,Body in H;cbn[snd]in H.
exact(conj Site(conj(path_mapped _ _ _ _ M Site)(N.le_trans _ _ _ Time H))). }
pose(I:=fun x=>Progress s x hp/\Q s x).
assert(Next:forall x y,I x ->Step x y/\Q x y ->I y).
{ intros x y(Px&X) (E&Y).
exact(conj(Ygq1 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s x y hp Px E)(YIn _ _ _ _ _ _ _ X Y)). }
assert(Move:forall x y,mapped y ->Yj y=Yj x ->I x ->I y).
{ intros x y My E Px;pose proof Px as(((Gx&Lx&_) &_) &_).
apply(Next x y Px);split.
- exact(Ygpx head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y E Gx Lx).
- intros a W;exact(f_equal(fun z:state 64 F=>memory z a)E). }
assert(Here:forall x,I x ->B x).
{ intros x(((_&_&_&Pass&_) &_) &W);destruct Bs0 as(Rt&BW).
exact(conj(Pass _ Rt)(YIn _ _ _ _ _ _ _ BW W)). }
assert(Pfin:I fin).
{ refine(YgqI en I tx ptr len hp Me Move _ _ _ _ fin ret Ts Hash Ptr Narg Updates(conj Initial(YhfS _ _ Preserved))).
- intros x(((Gx&_) &_) &_);destruct(proj1(proj1 Gx))as(h&_&_&_&H&A&Cap&_);exists h;auto.
- intros x y p top Mx Frame Keys Keep Px;pose proof Px as(((Gx&Lx&_) &_) &_).
apply(Next x y Px);split.
+exact(Ygpz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor x y p top Mx Gx Lx Frame Keys Keep).
+apply YhfS;intros q _ Bound;apply(table_older_words _ _ _ _ Frame).
destruct(proj1(proj1 Gx))as(h&_&_&_&H&_&_&BT&TF&FM&MF&FH&_).
pose proof(table_heap_before _ _ _ _ Frame)as PtrHeap.
rewrite(Ydf x h p H PtrHeap);lia.
- intros x y v tab desc Hit T K V Slot Px Body.
destruct(AfterCall _ x y v Hit Body)as(Site&Mx&Ty).
exact(Next x y Px(Publish x y v tab desc hp Site Mx(proj1 Px) (Here x Px)Words T K V Slot Body Ty)).
- intros b x y v Which Hit Inh Px Body.
destruct(AfterCall _ x y v Hit Body)as(Site&Mx&Ty).
exact(Next x y Px(Account b x y v hp Which Site Mx(proj1 Px) (Here x Px) (Inh key Key)Body Ty)). }
pose proof(Move fin t(YI _ _ _ _ Run M)Back Pfin)as Last;exact(conj(proj1(proj1 Last))(Here t Last)).
Qed.
End Rule.
End QcBy.
Module QcBz.
Import QcY Qd1 Qan.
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
Import Qcw QgL QnK QzT QbjU QbmZ Qbj5 QbjE Qas QZ QT QU Qan Qao Qm2 QaE Qcr QQ Qa9 Qac Qai QJ QaV QY QaQ QN Qat QG Qd3 QcBy QcA0 QcA1 Qc9w Qc3f Qc9x Qc9u Qay QaC QbU QjI QFG Qgo.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation root:=(Yh guestFn_set_code).
Theorem YhfU outer input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhL HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in let Step:=YSg head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in let Progress:=Ygq0 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in let region:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let B:=band_state head bs tx msg fence first region outer log buf in Ygf head bs outer ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->B s ->mapped start ->reached QG.entry_call start main sys ->reached main sys root s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->G s ->Live s ->YCH s child rec bs tx msg ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yal bs tx -> (YcG bs key \/Ycj s bs tx msg fence first key) ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->Yb6 s st pad frontier ->w2n frontier<=w2n pl/\w2n frontier<=w2n YG ->evaluate(root,s)=(Some(panSem.Return ret),t) -> (forall x y v tab desc hash,reached main sys(Yh guestFn_jset)x ->mapped x ->Progress s x hash ->B x ->YCH x child rec bs tx msg -> (forall a,YcM hash 32 a ->YC hash 32 a) ->Ya x(strlit "t")tab ->Ya x(strlit "key")hash ->Ya x(strlit "value")desc ->Yl x tx 48=panSem.Word tab ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Step x y/\Ypm x y bs outer log buf) -> (forall x y v hash,reached main sys(Yh guestFn_modify_state_commit)x ->mapped x ->Progress s x hash ->B x ->YCH x child rec bs tx msg ->Ya x(strlit "addr")key ->evaluate(Yh guestFn_modify_state_commit,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Step x y/\Ypm x y bs outer log buf) ->Step s t/\B t.
Proof.
intros D start G Live main Step Progress region B Seed KeyEnd Hi Bt B0 Map Sys Path U P Time Gs Ls Child PL Before After Output Array Floor Sponge Nibble OriginHead Order Sep Fr Rlo Gap Code Len Addr Scratch Low Body Publish Commit.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Path))as M.
pose proof(YaP _ _ _ _ Path)as End;rewrite Body in End;cbn[snd]in End.
assert(Keep:forall x h,Progress s x h ->YCH x child rec bs tx msg).
{ intros x h((_&_&Safe&_&_&Replay) &_);exact(Ygpl s x child rec bs tx msg Fr Safe Replay Child). }
refine(YhfT head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor outer Seed KeyEnd Hi Bt s t ptr len key st pad frontier ret lower M Gs Ls Code Len Addr Scratch Low Body(N.le_trans _ _ _ Time End)B0 _ _).
- intros x y v tab desc h Hit Mx Px Bx.
exact(Publish x y v tab desc h(reached_trans _ _ _ _ _ _ Path Hit)Mx Px Bx(Keep x h Px)).
- intros b x y v h Which Hit Mx Px Bx Key Run Ty.
pose proof(reached_trans _ _ _ _ _ _ Path Hit)as Site.
pose proof(Keep x h Px)as Cx.
destruct Which as[->| ->];[|exact(Commit x y v h Site Mx Px Bx Cx Key Run Ty)].
destruct Cx as(St&Buf&Links&Reads);destruct Px as((Gx&Lx&_&Pass&_) &_).
assert(Ready:YcG bs key \/Ycj x bs tx msg fence first key).
{ destruct Sep as[K|K];[now left|right;exact(Yci s x bs tx msg fence first key Pass K)]. }
split;[exact(proj1(YgqL input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec key v D Map Sys Site U P Time Gx Lx Reads PL Before After Output Array Floor Sponge Nibble OriginHead Order Ready Key Fr Rlo Gap St Buf Links Run))|].
pose proof(Yqg x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop(proj1(proj1 Gx)))as RM.
destruct Bx as(Rt&W);pose proof(YyY _ _ _ _ _ _ Seed W)as Ox.
assert(SB:w2n YG<=w2n bs)by lia.
destruct Ready as[LowKey|Held].
+destruct Reads as(Cache&Idx&_).
assert(Mode:Yem x bs tx key).
{ destruct LowKey as[L|H];[exact(YpT x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first key(conj RM(conj Cache Idx))L)|now left]. }
destruct(Ygr x bs tx key Idx Mode)as(Kp&Kb).
exact(proj2(YhcV input ctxt s0 k x y v lower outer buf log region bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D(reached_trans _ _ _ _ _ _ Sys Site)U P Run Ty RM SB key Kp Kb Key Rt Ox KeyEnd Hi Bt)).
+destruct(YlY x bs tx msg fence first key Held(proj1(proj2 Reads)))as(Tk&Bk).
exact(proj2(YhcY input ctxt s0 k x y v lower outer buf log region bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D(reached_trans _ _ _ _ _ _ Sys Site)U P Run Ty RM SB key Tk Bk Key Rt Ox KeyEnd Hi Bt)).
Qed.
End QcBz.
Module QcC0.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QnK Qb8u Qas QZ QT QU QaE QQ Qac QJ Qab Qcy QkY Qj1 Qajc QN Qat QB7 Qau QG Qae Qfk QcN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb8f Qc3f Qc9u QQw QdJ Qay Qaa.
Theorem YhfV {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first(packet:word 64)address off tab key value ret outer:let builder:=BuilderKeyBuffer buf in mapped start ->YhL bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->List.In off[16;48;64] ->Yl s tx off=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->reached QG.entry_call start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->Yb8 s tx ->Ygf s bs outer ->88<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n buf<=w2n tx ->Ypm s t bs outer log buf.
Proof.
intros builder Ms(prior& (rn&L&N&_&D&_& (hp&old&fresh&warm&Lay) &O&Ext&Cv) &_)Before After Field Slot T K V At Run Fields(_&_&Bt&Tk)Low KeyEnd EndBuf.
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&_&_&_&_&_&Gr&_).
pose proof D as(_&_&_&_&_&_& (_&_&_&_&_&_&Journal&Cap&_) &_).
assert(Fit:w2n log+YP<=dimword 64)by(pose proof(w2n_lt tx);lia).
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YEH QG.entry_call start s t hp log tab key value ret M H Lim Fit Journal Cap T K V At Run)as(en&fin&rv&next&nj&AtE&Ev&Ft&_&Te&Ke&Ve&Aln&Span&_&Ge&De&Be&Jf).
pose proof(path_mapped _ _ _ _ Ms AtE)as Me.
destruct(Yf1R s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm prior L tab Lay Ext Cv ltac:(left;exists off;split;[cbn in Field;cbn;tauto|exact Slot]))as(r&Addr&Ready&Apart).
destruct(O hp rn H N off Field)as(q&Sq&Tr&Far&_).
assert(q=r)by(apply(Ya9 s hp hp q r(proj1 Tr)Ready);congruence).
subst q.
assert(Hen:Yn en next).
{ unfold Yn;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(Rs:YaS en next r).
{ apply(YY9 en hp next r);[|exact(proj1 Span)].
apply(YeU s en hp r Tr De Be).
intros b len a Seg C.
pose proof(Yjm s hp r b len Tr Seg).
pose proof(Far log YP b len(conj eq_refl eq_refl)Seg).
apply Jf;unfold YC,YU in*;lia. }
rewrite<-Addr in Te.
assert(Above:w2n tx+72<=w2n(Yq r)).
{ rewrite Addr;destruct(YYw off ltac:(cbn in Field|-*;tauto))as(spec&Tin&_&Eq);subst off.
exact(Fields spec _ Tin Slot). }
set(X:=fun(b:word 64)n=>b=bs/\n=w2n tx-w2n bs).
assert(Sep:Yav X r).
{ intros b len0 c k[-> ->]Seg;pose proof(Yuo s hp r c k Ready Seg).
unfold YU;lia. }
intros a W.
assert(Bounds:w2n bs<=w2n a/\w2n a+8<=w2n tx/\(w2n a+8<=w2n log \/w2n log+YP<=w2n a)).
{ destruct W as[Hq|[->| ->]];try rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
change(memory(Yj t)a=memory s a);rewrite Ft;change(memory fin a=memory s a).
transitivity(memory en a).
- apply(YIf en fin next r key value rv a(proj1 Rs)Hen(proj2 Span)Me Te Ke Ve Ev).
exists bs,(w2n tx-w2n bs).
refine(conj Low(conj _(conj _(conj(proj1(YfK _ r)Sep _ _(conj eq_refl eq_refl))_))));unfold YC;lia.
- apply Jf;lia.
Qed.
End QcC0.
Module QcC1.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QVU QeF QaC Qbjh QnK QzT Qb8u Qas QZ QT QU Qec Qv8 QaE QQ Qa9 Qac QJ Qab Qcy QmE QbLk Qj1 Qajc QN Qat QB7 Qau QG Qay QDe Qby QaT Qae QbC Qa0 Qfk QcN Qc3f Qc9u QQw Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YhfW(root:word 64) {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address ret:let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhL F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in mapped s ->G s ->Live s ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->Yal bs tx ->w2n(YD bs)+64<=w2n log ->FLOOKUP(globals s)sk_key=Some(ValWord(YD bs)) ->evaluate(Yh guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->Ygf head bs root ->w2n(YD bs)+64<=w2n log ->w2n buf<=w2n tx ->88<=w2n bs ->Ypm s t bs root log buf.
Proof.
intros G Live M Gs(prior& (rn&L&Facts) &Pf)PL After Bo Arr Floor(Lo&Hi)Gap Key Run.
pose proof Facts as(_&_&_&_&R&_).
pose proof R as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&Al&Lim&BaseTx&TF&FM&Top&Fit&_&_&_&_&_&Gr&_).
pose proof(w2n_lt hp)as Dim.
destruct(YjT s t(YD bs)ret(proj1 M)Key ltac:(lia)Run)as(Gl&W).
intros(_&_&Bt&Tk)KeyEnd EndBuf Base a Aw;apply W.
destruct Aw as[A|[->| ->]];try rewrite Yo by lia;lia.
Qed.
Theorem YhfX(root:word 64) {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address:let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhL F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in mapped s ->G s ->Live s ->w2n log+YP<=w2n tx ->Yal bs tx ->Ya s(strlit "k")(YD bs) ->evaluate(Yec 24 "k",s)=(None,t) ->Ygf head bs root ->w2n(YD bs)+64<=w2n log ->w2n buf<=w2n tx ->88<=w2n bs ->Ypm s t bs root log buf.
Proof.
intros G Live M Gs(prior& (rn&L&Facts) &Pf)After Order K Run.
pose proof Facts as(_&_&_&_&R&_).
pose proof R as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&Al&Lim&BaseTx&TF&FM&Top&Fit&_&Ts&_&Tx&_).
set(builder:=BuilderKeyBuffer buf).
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(right;right;left;reflexivity).
destruct(Ybq s tx _ _ spec Tx Member)as(pre&item&post&Parts& (Slot&_)).
set(key:=YD bs).
destruct(Yl4 s t 24 "k" tx(Yq item)key(proj1 M)Ts Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Hen:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact H).
destruct(Ygqj s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm _ Lay(proj2 Slot))as(r&Addr&Ready&Apart).
rewrite<-Addr in T.
pose proof(YyS s en hp r Entry Ready)as Re.
intros(_&_&Bt&Tk)Gap EndBuf Base a Aw.
pose proof(proj2(proj1(proj2 Gs))spec(Yq item)Member(proj2 Slot))as Up.
assert(Above:w2n tx<=w2n(Yq r))by(rewrite Addr;lia).
set(X:=fun(b:word 64)n=>b=bs/\n=w2n tx-w2n bs).
assert(Sep:Yav X r).
{ intros b len c k[-> ->]Seg;pose proof(Yuo s hp r c k Ready Seg).
unfold YU;lia. }
change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry.
apply(YIf en fin hp r key(n2w 1)ret a Re Hen Lim Me T Key V Body).
exists bs,(w2n tx-w2n bs).
subst key;destruct Order as(Lo&Hi).
refine(conj Base(conj _(conj _(conj(proj1(YfK _ r)Sep _ _(conj eq_refl eq_refl))_))));[lia|lia|].
unfold YC;destruct Aw as[A|[->| ->]];try rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
Theorem YhfY(root:word 64) {F}(start head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key ret:let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhL F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in mapped start ->G s ->Live s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Yl s tx 32=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->reached QG.entry_call start(Yh guestFn_jdel)s ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->Ygf head bs root ->w2n(YD bs)+64<=w2n log ->w2n buf<=w2n tx ->88<=w2n bs ->Ypm s t bs root log buf.
Proof.
intros G Live Ms Gs Ls.
pose proof Ls as(prior& (rn&L&N&C&D&Tg&R&O&E&Cv) &Pf).
intros PL Before After Bo Arr Floor Slot T K At Run.
set(builder:=BuilderKeyBuffer buf).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Own:base log YP)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof(proj2(proj1(proj2 Gs)))as Fields.
pose proof R as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&Al&Lim&BaseTx&TF&FM&Top&Fit&_&_&_&_&_&Gr&_&Bounds).
pose proof(Bounds bs 80 ltac:(left;left;left;auto))as(Low&_).
set(spec:=Build_record_table 32 20 24 8).
assert(Member:List.In spec tx_rows)by(cbn;auto 10).
pose proof(Fields spec tab Member Slot)as Gap.
pose proof D as(h0&outer&rws&_&_&Id& (_&Sl&_&_&H0&_&J&Cap& (Tr&LogO&_) &_) &_).
pose proof(Ydf s hp h0 H H0)as Eq;subst h0.
pose proof(proj2 Sl)as S0;rewrite Slot in S0;injection S0 as Eq;subst tab.
assert(Bound:w2n tx+72<=w2n address)by congruence.
assert(FitLog:w2n log+YP<=dimword 64)by(pose proof(w2n_lt tx);lia).
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct(Yfqs QG.entry_call start s t hp log(Yq outer)key rn ret M H Lim FitLog J Cap T K N At Run)as[Same|(en&fin&rv&next&AtE&Ev&Ft&Te&Ke&Aln&Span&Ge&De&Be&Jf)].
{ intros _ _ _ _ q _;now rewrite(f_equal fst Same:memory t=memory s). }
pose proof(path_mapped _ _ _ _ Ms AtE)as Me.
assert(Rs:YaS en next outer).
{ apply(YY9 en hp next outer);[|exact(proj1 Span)].
apply(YeU s en hp outer Tr De Be).
intros b len a Seg C0.
pose proof(Yjm s hp outer b len Tr Seg).
pose proof(YJ3 s hp log outer Tr LogO log YP b len(conj eq_refl eq_refl)Seg).
apply Jf;unfold YC,YU in*;lia. }
destruct(Yf1R s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm prior L(Yq outer)Lay E Cv ltac:(left;exists 32;split;[cbn;tauto|exact Slot]))as(r&Addr&Ready&Apart).
assert(r=outer)by(exact(Ya9 s hp hp r outer Ready(proj1 Tr)Addr));subst r.
pose proof(YwH en fin outer next rv(proj1 Rs)(proj1 Me)Te Ev)as W.
intros(_&_&Bt&Tk)KeyEnd EndBuf Base a A.
assert(BoundsA:w2n a+8<=w2n tx/\(w2n a+8<=w2n log \/w2n log+YP<=w2n a)).
{ destruct A as[In0|[->| ->]];try rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
change(memory(Yj t)a=memory s a);rewrite Ft;change(memory fin a=memory s a).
transitivity(memory en a).
- apply W;intros(c&k&Hit&Aw).
pose proof(Yuo s hp outer c k Ready Hit).
unfold YC in Aw;lia.
- apply Jf;lia.
Qed.
End QcC1.
Module QcC2.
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
Import QcC1 Qc3f Qc9u QeF Qbjf Qbjl Qbjc Qbji Qbjd QbjF QnK QzT QbjE QZ QT QU QaE QQ Qa9 QJ Qaj QY QN QG Qay Qby.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation clear:= (Yh guestFn_destroy_storage).
Theorem YhfZ(root:word 64)input ctxt s0 k head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhL HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let Step:=YSg head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in let Write:=fun x y=>Step x y/\Yl y tx 32=Yl x tx 32/\Ypm x y bs root log buf in mapped start ->mapped s ->reached QG.entry_call start clear s ->G s ->Live s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Yal bs tx ->evaluate(clear,s)=(Some(panSem.Return ret),t) ->Ygf head bs root ->w2n(YD bs)+64<=w2n log ->w2n buf<=w2n tx ->88<=w2n bs ->Step s t/\Ypm s t bs root log buf.
Proof.
intros D start G Live Step Write Map M Site Gs Ls PL Before After Output Array Floor Order Body Seed KeyEnd EndBuf Base.
assert(Buf:forall x y v,mapped x ->G x ->Live x ->FLOOKUP(globals x)sk_key=Some(ValWord(YD bs)) ->evaluate(Yh guestFn_sk_make,x)=(Some(panSem.Return v),y) ->w2n(YD bs)+64<=w2n log ->Write x y).
{ intros x y v Mx Gx Lx Key Run Gap.
destruct(YgqZ head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address v Mx Gx Lx PL After ltac:(lia)Array ltac:(lia)Order Gap Key Run)as(A&B&_).
exact(conj A(conj B(YhfW root head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address v Mx Gx Lx PL After ltac:(lia)Array ltac:(lia)Order Gap Key Run Seed KeyEnd EndBuf Base))). }
assert(Mark:forall x y,mapped x ->G x ->Live x ->Ya x(strlit "k")(YD bs) ->evaluate(Yec 24 "k",x)=(None,y) ->Write x y).
{ intros x y Mx Gx Lx K Run.
destruct(clear_mark head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address Mx Gx Lx After Order K Run)as(A&B&_).
exact(conj A(conj B(YhfX root head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address Mx Gx Lx After Order K Run Seed KeyEnd EndBuf Base))). }
assert(Delete:forall x y v tab key,reached QG.entry_call start(Yh guestFn_jdel)x ->mapped x ->G x ->Live x ->Yl x tx 32=Word tab ->Ya x(strlit "t")tab ->Ya x(strlit "key")key ->evaluate(Yh guestFn_jdel,x)=(Some(panSem.Return v),y) ->Write x y).
{ intros x y v tab key Hit Mx Gx Lx Slot T K Run.
destruct(Ygqo start head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key v Map Gx Lx PL Before After Output Array Floor Slot T K Hit Run)as(A&B&_).
exact(conj A(conj B(YhfY root start head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key v Map Gx Lx PL Before After Output Array Floor Slot T K Hit Run Seed KeyEnd EndBuf Base))). }
pose proof(proj1(proj1 Gs))as(_&_&_&_&_&_&_&BT&_&_&_&_&Bs&Ts&_).
pose proof Ls as(_& (_&_&_&_& (_&_&_&_&_&_& (_&_&_&_&_&_&J&_) &_) &_) &_).
destruct(YgqW input ctxt s0 k s clear s bs tx log D Site(reached_root _ _)Bs Ts J BT)as(Key&Gap).
set(P:=fun x:state 64 HostMemory=>forall y:state 64 HostMemory,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Write s y).
assert(Join:forall x y,Write s x ->Write x y ->Write s y).
{ intros x y(A&I&Wx)(B&K&Wy);exact(conj(Ygpy head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s x y A B)(conj(eq_trans K I)(fun a C=>eq_trans(Wy a C)(Wx a C)))). }
assert(Lift:forall x,mapped x ->Write s x ->P x).
{ intros x Mx W y E Dom B;pose proof W as((Gx&Lx&_) &_).
apply(Join x y W);split.
- exact(Ygq3 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After ltac:(lia)Array ltac:(lia)x y Mx Gx Lx E Dom B).
- split;[exact(f_equal(fun m=>m(tx+n2w 32)%w)(f_equal fst E))|].
intros a C;now rewrite(f_equal fst E:memory y=memory x). }
assert(Pt:P t).
{ refine(clear_rule s t bs tx ret P M Order Key Ts _ _ _ _ Body _).
- intros x y E Dom B Px z E' D' B';exact(Px z(eq_trans E' E)(eq_trans D' Dom)(eq_trans B' B)).
- intros x y v Hit Mx Px K Run;pose proof(Px x eq_refl eq_refl eq_refl)as W;pose proof W as((Gx&Lx&_) &_).
exact(Lift y(YI _ _ _ _ Run Mx)(Join x y W(Buf x y v Mx Gx Lx K Run Gap))).
- intros x y Mx Px K Run;pose proof(Px x eq_refl eq_refl eq_refl)as W;pose proof W as((Gx&Lx&_) &_).
exact(Lift y(YI _ _ _ _ Run Mx)(Join x y W(Mark x y Mx Gx Lx K Run))).
- intros x y v tab key Hit Mx Px Sl T K Run;pose proof(Px x eq_refl eq_refl eq_refl)as W;pose proof W as((Gx&Lx&_) &Eq&_).
exact(Lift y(YI _ _ _ _ Run Mx)(Join x y W(Delete x y v tab key(reached_trans _ _ _ _ _ _ Site Hit)Mx Gx Lx(eq_trans Eq Sl)T K Run))).
- exact(Lift s M(conj(Ygpx head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s s eq_refl Gs Ls)(conj eq_refl(fun _ _=>eq_refl)))). }
destruct(Pt t eq_refl eq_refl eq_refl)as(S&_&W);exact(conj S W).
Qed.
End QcC2.
Module QcC3.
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
Import QbjF QnK QzT QbjE Qas QZ QT QIq QHR QU QaE QQ Qac QJ Qab Qaj QbMU QN Qc9u.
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
Let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@YhL F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.
Let Step:=YSg head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address.
Theorem Yhfa(outer:word 64) (s t:state 64 F)key ret:mapped s ->G s ->Live s ->Ya s(strlit "addr")key ->evaluate(commit,s)=(Some(panSem.Return ret),t) -> (forall x y v tab value,reached commit s jset x ->mapped x ->Step s x ->Ypm s x bs outer log buf ->Yl x tx 16=Word tab ->Ya x(strlit "t")tab ->Ya x(strlit "key")key ->Ya x(strlit "value")value ->evaluate(jset,x)=(Some(panSem.Return v),y) ->Step x y/\Ypm x y bs outer log buf) -> (forall x y v,reached commit s clear_storage x ->mapped x ->Step s x ->evaluate(clear_storage,x)=(Some(panSem.Return v),y) ->Step x y/\Ypm x y bs outer log buf) ->Step s t/\Ypm s t bs outer log buf.
Proof.
intros M Gs Ls Addr Run Journal Destroy.
set(P:=fun x:state 64 F=>forall y:state 64 F,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Step s y/\Ypm s y bs outer log buf).
assert(Lift:forall x,mapped x ->Step s x ->Ypm s x bs outer log buf ->P x).
{ intros x Mx Sx Wx y E D B;pose proof Sx as(Gx&Lx&_).
split;[|intros a C;rewrite(f_equal fst E:memory y=memory x);exact(Wx a C)].
exact(Ygpy head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s x y Sx(Ygq3 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor x y Mx Gx Lx E D B)). }
assert(Pt:P t).
{ refine(Y2x s t ret P(proj1 M)_ _ Run _).
- intros x y E D B Px z E' D' B';exact(Px z(eq_trans E' E)(eq_trans D' D)(eq_trans B' B)).
- intros f vs p ls rt Check Lookup x y v Site Eval Inv.
pose proof(path_mapped _ _ _ _ M Site)as Mx.
pose proof(Inv x eq_refl eq_refl eq_refl)as(Sx&Wx).
assert(Next:Step x y/\Ypm x y bs outer log buf ->P(Yj y)).
{ intros(Sy&Wy).
pose proof(Ygpy head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s x y Sx Sy)as St.
exact(Lift y(YI _ _ _ _ Eval Mx)St(fun a C=>eq_trans(Wy a C)(Wx a C))). }
apply Next.
change((bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage"))=true)in Check.
apply orb_true_iff in Check as[W|W];apply bool_decide_spec in W;subst f;unfold lookup_code in Lookup.
+rewrite(proj1 lookups)in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
pose proof Sx as(Gx&_);destruct(proj1(proj1 Gx))as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(Yzs s x tx(proj1 M)Site Ts)as(tab&k&value&_&Slot&T&_&V).
exact(Journal x y v tab value Site Mx Sx Wx Slot T(YyN s x key(proj1 M)Addr Site)V Eval).
+rewrite(proj2 lookups)in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
exact(Destroy x y v Site Mx Sx Eval).
- intros y E D B;split;[|intros a C;now rewrite(f_equal fst E:memory y=memory s)];exact(Ygq3 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor s y M Gs Ls E D B). }
exact(Pt t eq_refl eq_refl eq_refl).
Qed.
End Effects.
End QcC3.
Module QcC4.
Import QcY Qd1 Qan.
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
Import Qbja QbmV QgL QbjH QbjJ QnK Qbj4 QzT Qbma Qbj5 QbjE QbgI QT QU Qan Qao Qm2 QaE Qcr QQ Qa9 Qai QJ QY QN QG Qd3 QcBz Qc9w Qc3f Qc9x Qay QaC QbU Qas QcC0 QcC2 QcC3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation root:=(Yh guestFn_set_code).
Theorem Yhfb outer input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhL HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in let Step:=YSg head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in let Progress:=Ygq0 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in let region:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let B:=band_state head bs tx msg fence first region outer log buf in Ygf head bs outer ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->B s ->88<=w2n bs ->mapped start ->reached QG.entry_call start main sys ->reached main sys root s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->G s ->Live s ->YCH s child rec bs tx msg ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yal bs tx -> (YcG bs key \/Ycj s bs tx msg fence first key) ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->Yb6 s st pad frontier ->w2n frontier<=w2n pl/\w2n frontier<=w2n YG ->evaluate(root,s)=(Some(panSem.Return ret),t) ->Step s t/\B t.
Proof.
intros D start G Live main Step Progress region B Seed KeyEnd Hi Bt B0 Base Map Sys Path U P Time Gs Ls Child PL Before After Output Array Floor Sponge Nibble OriginHead Order Sep Fr Rlo Gap Code Len Addr Scratch Low Body.
refine(YhfU outer input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret D Seed KeyEnd Hi Bt B0 Map Sys Path U P Time Gs Ls Child PL Before After ltac:(lia)Array ltac:(lia)Sponge Nibble OriginHead Order Sep Fr Rlo Gap Code Len Addr Scratch Low Body _ _).
{ intros x y v tab desc hash Site Mx((Gx&Lx&_) &Hash)Bx _ Q T K V Slot Run _.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as At.
destruct(Ygq8 start head s x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab hash desc v Map Ls Gx Lx Hash Q PL Before After Output Array Floor Slot T K V At Run)as(Gy&Regions&Records).
pose proof(Ygq6 start head s x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab hash desc v Map Ls Gx Lx Hash Q Before After Slot T K V At Run)as Ly.
destruct(Ygpk start x y bs pl rows n bo arr tx log buf msg fence first packet address 48 tab hash desc v Map Lx Before After ltac:(cbn;tauto)Slot T K V At Run)as(Safe&Replay&Preserved).
split;[|exact(YhfV start x y bs pl rows n bo arr tx log buf msg fence first packet address 48 tab hash desc v outer Map Lx Before After ltac:(cbn;tauto)Slot T K V At Run(proj2(proj1(proj2 Gx))) (YyY _ _ _ _ _ _ Seed(proj2 Bx))Base KeyEnd Bt)].
exact(conj Gy(conj Ly(conj(YM9 x y Safe)(conj Regions(conj Records Replay))))).
}
intros en fin rv hash Site Me((Ge&Le&_&ToEntry&_) &_)Ben Ce Ke Run _.
assert(Keep:forall x,Step en x ->YCH x child rec bs tx msg).
{ intros x(_&_&Safe&_&_&Replay);exact(Ygpl en x child rec bs tx msg Fr Safe Replay Ce). }
refine(Yhfa head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After ltac:(lia)Array ltac:(lia)outer en fin key rv Me Ge Le Ke Run _ _).
- intros x y v tab value Hit Mx Sx Wx Slot T K V Eval.
pose proof Sx as(Gx&Lx&_&ToJournal&_).
assert(Ready:YcG bs key \/Ycj x bs tx msg fence first key).
{ destruct Sep as[K0|K0];[now left|right].
exact(Yci en x bs tx msg fence first key ToJournal(Yci s en bs tx msg fence first key ToEntry K0)). }
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Here.
destruct(YgqU start head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key value v Map Gx Lx Ready PL Before After Output Array Floor Slot T K V(reached_trans _ _ _ _ _ _ Sys Here)Eval)as(Gy&Ly&Regions&Records).
destruct(Ygpk start x y bs pl rows n bo arr tx log buf msg fence first packet address 16 tab key value v Map Lx Before After ltac:(cbn;tauto)Slot T K V(reached_trans _ _ _ _ _ _ Sys Here)Eval)as(Safe&Replay&Preserved).
split;[|exact(YhfV start x y bs pl rows n bo arr tx log buf msg fence first packet address 16 tab key value v outer Map Lx Before After ltac:(cbn;tauto)Slot T K V(reached_trans _ _ _ _ _ _ Sys Here)Eval(proj2(proj1(proj2 Gx))) (YyY _ _ _ _ _ _(YyY _ _ _ _ _ _ Seed(proj2 Ben))Wx)Base KeyEnd Bt)].
exact(conj Gy(conj Ly(conj(YM9 x y Safe)(conj Regions(conj Records Replay))))).
- intros x y v Hit Mx Sx Eval;pose proof Sx as(Gx&Lx&_).
exact(YhfZ outer input ctxt s0 k head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address v D Map Mx(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Site Hit))Gx Lx PL Before After Output Array Floor Order Eval Seed KeyEnd Bt Base).
Qed.
End QcC4.
Module QcC5.
Import QcY Qd1.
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
Import QgL Qbjo Qbgh QnK QzT QdA Q63 Qbj5 Qbjn QZ QT Qcu Qan Qao QaE QQ Qa9 Qai QJ QY QN QG Qae Qbs Qd3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcC4 Qc9w QcA2 Qc3f Qay QaC QbU Qas Qaa.
Theorem Yhfc outer input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhL HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in let B:=band_state head bs tx msg fence first(Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)outer log buf in Ygf head bs outer ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->B en ->88<=w2n bs ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->mapped en ->G en ->Live en ->YCH en child rec bs tx msg ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yal bs tx ->YcC bs tx msg fence first en child ->Yl en child 112=panSem.Word message ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->returned_deposit s en mid child message ->B mid.
Proof.
intros D start G Live main B Seed KeyEnd Hi Bt B0 Low Map Base Sys Path U P Time M Ge Le Child PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg Fr Rlo Gap Ret.
destruct Child as((A&Cur& (ew&Empty) &Stack) &Buf&Links&Reads).
destruct(Ygqr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After ltac:(lia)Array ltac:(lia)s en mid child message M A Fr Ge Le Ret)as(x&y&rv&hp&len&key&At&Heap&Mx&Gx&Lx&Ax&H&Code&Len&Addr&Cell&_&_&Res&Calls&R&Safe&Zero&Body&Back&Dom&Byte).
assert(Sep:Yct bs tx msg fence first x key).
{ destruct Loc as(pm&addr&Ptr&Field&Held&Where).
rewrite Msg in Ptr;injection Ptr as<-.
assert(E:Yl x message 32=Yl en message 32).
{ destruct Where as[->|Above];[exact(proj1 Calls)|].
unfold Yl;apply(proj1 Safe);[pose proof(proj1 Fr);lia|exact(YMZ _ _ Fr(or_intror Above))]. }
rewrite E,Field in Cell;injection Cell as<-.
destruct Held as[K|K];[now left|right;exact(Yci en x bs tx msg fence first addr Res K)]. }
pose proof(reached_trans _ _ _ _ _ _ Path At)as Hit.
pose proof(Ygqq start x y rv Map Base(reached_trans _ _ _ _ _ _ Sys Hit)Body)as Scratch.
destruct(R Reads)as(Rx&Cells).
assert(Cx:YCH x child rec bs tx msg).
{ split;[split;[exact Ax|split;[rewrite(proj2 Safe)by(cbn;tauto);exact Cur|split]]|split].
- exists ew;rewrite(proj2 Safe)by(cbn;tauto);exact Empty.
- exact(Ygkc en x child child Safe Fr(or_introl eq_refl)Stack).
- exact(recovery_buffer en x child child Safe Fr(or_introl eq_refl)Buf).
- split;[exact(Ygkd en x child child Safe Fr(or_introl eq_refl)msg Cells Links)|exact Rx]. }
assert(Bx:B x).
{ destruct B0 as(Rt&W);split;[exact(Res _ Rt)|].
intros q A0;rewrite<-(W q A0);apply(table_older_words _ _ _ _ Heap).
destruct(proj1(proj1 Ge))as(h&_&_&_&Ptr&_&_&BT&TF&FM&MF&FH&_).
pose proof(table_heap_before _ _ _ _ Heap)as H0.
unfold Yn in Ptr,H0;rewrite Ptr in H0;injection H0 as<-.
destruct Seed as(_&_&Bt0&Tk);destruct A0 as[Inside|[->| ->]];try rewrite Yo by(pose proof(w2n_lt tx);lia);lia. }
destruct(Yhfb outer input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec hp len key Yc1 Yc0 YG rv D Seed KeyEnd Hi Bt Bx Low Map Sys Hit U P Time Gx Lx Cx PL Before After Output Array Floor Sponge Nibble OriginHead Order Sep Fr Rlo Gap Code Len Addr Scratch(conj Sponge(N.le_refl _))Body)as(_&By).
refine(Y7k head y mid bs tx msg fence first _ outer log buf Seed ltac:(lia)Bt Dom Byte _ _ By).
- intros;now rewrite(f_equal snd Back:globals mid=globals y).
- intros;now rewrite(f_equal fst Back:memory mid=memory y).
Qed.
End QcC5.
Module QcC6.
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
Import QbXH Qxw Q34 QnK QzT Qb3 Qui Qas QT QU QPW Q7N QDP QW4 Qao QaG Qsy QaE QQ Qab QjN QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcA2 Qc9w Qc9x QcBh Qc3f Qbgf Qb4k Qc9u Qay QaC QbU.
Section Handler.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@YhL F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Context(tab:word 64)(Seed:Ygf head bs tab)(Bs:88<=w2n bs)(Key:w2n(YD bs)+64<=w2n log) (Hi:w2n log<=w2n buf)(Bt:w2n buf<=w2n tx).
Let region:=Yaj(YS bs pl rows n bo arr tx log builder fence first)packet stop.
Let I:=band_state head bs tx msg fence first region tab log buf.
Lemma Yhfd(s t:state 64 F)child:YH child ->YOV s t child ->I s ->I t.
Proof.
intros Fr C B0;pose proof C as(Keys&D&B&_).
refine(Y7k head s t bs tx msg fence first region tab log buf Seed ltac:(lia)Bt D B _(YgkN s t child Fr C)B0).
intros;now rewrite Keys.
Qed.
Lemma Yhfe(s t:state 64 F):w2n msg+176<=w2n packet ->G s ->Live s ->Ycb s t bs tx msg fence first ->YJW s t log ->I s ->I t.
Proof.
intros Fit Gs Ls Pres Pass(Rm&Km).
pose proof(YyY _ _ _ _ _ _ Seed Km)as Em.
assert(Order:w2n tx<=w2n packet+96)by(edestruct Rm as(_&_&_&_&_&_&_&_&Tx&Gap&_);lia).
pose proof(Yhf0 s t bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96)_ tab buf Ls(proj2(proj1(proj2 Gs)))Order Bs ltac:(lia)Hi Bt Em Rm Pass)as K.
exact(conj(Pres _ Rm)(YIn _ _ _ _ _ _ _ Km K)).
Qed.
Theorem Yhff(s en z h last t:state 64 F)child err empty:mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YH child ->YF s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->Yj en=Yj s ->evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->Yj h=Yj z ->Ya h(strlit "err")err ->evaluate(Yf1b,h)=(None,last) ->Yj t=Yj last ->I s ->I t.
Proof.
intros M Gs Ls Fit Before After Low Ord Fr Act Empty Pre Run Caught Err Handler End Is.
destruct(YgkO s en z h child err M Act Pre Run Caught)as(NZ&Fee).
pose proof(YgkQ head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h child M Fr Fee Gs)as Gh.
pose proof(YgkR head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s h child Fr Fee Gs Ls Before After)as Lh.
assert(Mh:mapped h).
{ change(mapped(Yj h));rewrite Caught;apply(YI _ _ _ _ Run).
change(mapped(Yj en));rewrite Pre;exact M. }
rewrite deposit_exception_shape in Handler.
destruct(YM7 _ _ _ _ Handler)as(u&Restore&Tail).
destruct(YgkP h u Mh Restore)as(e&w&E&W&T).
destruct(YgN2 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address h u e w Mh Gh Lh Fit Before After Low Ord E W T)as((Gu&Pres) &High&Replay&Records&Pass).
pose proof(YI _ _ _ _ Restore Mh)as Mu.
pose proof(proj1 Fee)as Keys;pose proof(proj1(proj2 High))as K.
assert(Au:YF u child)by(unfold YF;rewrite K by(cbn;tauto);now rewrite Keys).
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord empty))by(rewrite K by(cbn;tauto);now rewrite Keys).
assert(Erru:Ya u(strlit "err")err)by(unfold Ya;rewrite(Ymy _ Y1w eq_refl _ _ _ Restore Logic.I);exact Err).
destruct(YgkM u last child err empty Mu Fr Au Erru Eu Tail)as(G0&Flag&Keep).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&B&_).
assert(Change:YOV u t child).
{ refine(conj(eq_trans(f_equal(@globals _ _)End)G0)(conj(eq_trans(f_equal(@memaddrs _ _)End)D) (conj(eq_trans(f_equal(@be _ _)End)B)_))).
intros a A;rewrite(f_equal(@memory _ _)End:memory t=memory last);exact(Keep a A). }
exact(Yhfd u t child Fr Change(Yhfe h u Fit Gh Lh Pres Pass(Yhfd s h child Fr Fee Is))).
Qed.
End Handler.
End QcC6.
Module QcC7.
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
Import Qbgf QbXI Qbgg QnK QzT Qui Qas QZ QT QU QjD Qcu Qao QaG QaE QQ QJ Qab QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition returned_deposit {F}(s en mid:state 64 F)child message:Prop:=Yl en child 160=panSem.Word(n2w 0) /\ exists d done rv,reached finish_body s(Yh guestFn_create_finish)d/\ Ya d(strlit "child")child/\Ya d(strlit "msg")message/\Yj d=Yj en/\ evaluate(Yh guestFn_create_finish,d)=(Some(panSem.Return rv),done) /\Yj mid=Yj done.
Import QcC6 Qc9w Qc3f Qay QaC QbU.
Section Prefix.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@YhL F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Context(tab:word 64)(Seed:Ygf head bs tab)(Bs:88<=w2n bs)(Key:w2n(YD bs)+64<=w2n log) (Hi:w2n log<=w2n buf)(Bt:w2n buf<=w2n tx).
Let region:=Yaj(YS bs pl rows n bo arr tx log builder fence first)packet stop.
Let I:=band_state head bs tx msg fence first region tab log buf.
Theorem Yhfg(s en mid:state 64 F)child message empty:code s=Yi ->mapped en ->G en ->Live en ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YH child ->YF en child ->FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->reached finish_body s YcE en ->Ya en(strlit "kind")(n2w 2) ->Ya en(strlit "child")child ->Ya en(strlit "msg")message ->evaluate(YcE,en)=(None,mid) ->I en ->returned_deposit s en mid child message \/I mid.
Proof.
intros Code Me Ge Le Fit Before After Low Ord Fr A E Path K Ch Ms Pre Ien.
destruct(classic(Yl en child 160=panSem.Word(n2w 0)))as[Zero|Fail].
2:{ right;destruct(YgN5 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address en mid child Me Ge Le Fit Before After Low Ord K Ch Fail Pre)as((Gm&Pres) & (High&Keys&_) &Replay&Records&Pass).
exact(Yhfe head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address tab Seed Bs Key Hi Bt en mid Fit Ge Le Pres Pass Ien). }
destruct(YgkX _ _ _ _ _ _ Path Code K Ch Ms Zero Pre)as(d&done&Site&C&M&Same& [(rv&Run&End)|(err&h&last&Run&_&Err&H&Handler&End)]).
- left;split;[exact Zero|exists d,done,rv;exact(conj Site(conj C(conj M(conj Same(conj Run End))))) ].
- right;exact(Yhff head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address tab Seed Bs Key Hi Bt en d done h last mid child err empty Me Ge Le Fit Before After Low Ord Fr A E Same Run H Err Handler End Ien).
Qed.
End Prefix.
End QcC7.
Module QcC8.
Import QcY Qd1.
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
Import Qbgh QnK QzT Qbgc QbQu QdA Qui Qbj5 QbgI Qas QZ QT Qcu Qan QaG QaE QQ Qa9 Qai QJ Qab QN QG Qd3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcC5 QcBw QcC7 Qc9w Qc3f Qay.
Theorem Yhfh input ctxt s0 k lower sys head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhL HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yal bs tx ->Ygf head bs tab ->88<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->w2n msg+176<=w2n packet ->w2n tx+72<=w2n address ->YhfO start sys head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb tab.
Proof.
intros D start G Live main Map Base Sys Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Seed Bs KeyEnd Hi Bt Fit Addr before s child rec parent prev message rest Bx(J&ev&r&p&pr&kind&m&Stack&_) (_&_&_&Fc&Rlo&Rhi&Above&Fp&Top&A&Cur&Link)Path Loc Msg _ M Gs Ls _ en mid Site Frame K Ch Ms Pre Gm Is.
pose proof(YyZ bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)s en Frame Ls)as Le.
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Frame Gs)as Ge.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Frame;exact M).
pose proof(f_equal(@memory _ _)Frame:memory en=memory s)as Mem.
pose proof(f_equal(@globals _ _)Frame:globals en=globals s)as Gl.
pose proof Stack as(Ev&Rc0&_);unfold YF in Ev,A;rewrite A in Ev;injection Ev as<-.
rewrite Cur in Rc0;injection Rc0 as<-.
pose proof(YRR s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first J)as Reads.
assert(Child:YCH s child rec bs tx msg).
{ split;[exact Stack|split;[|split;[|exact Reads]]].
- destruct J as(_&_& (e&rr&_&_& (E&_) &B)).
unfold YF in E;rewrite A in E;injection E as<-;exact B.
- destruct J as(_& (e&rr&a&b&_&_&_& (E&_) &_&_&Links) &_).
unfold YF in E;rewrite A in E;injection E as<-;exact Links. }
pose proof(Ygpl s en child rec bs tx msg Fc(YM9 s en(Ynr s en Frame)) (Yz1 s en bs tx msg Frame)Child)as Ce.
assert(Loce:YcC bs tx msg fence first en child)by exact(YfA bs tx msg fence first s en child Frame Loc).
pose proof(band_state_frame head s en _ _ _ _ _ _ _ _ _ Frame Is)as Ie.
pose proof Stack as(_&_& (empty&Empty) &_).
assert(Ae:YF en child)by(unfold YF;now rewrite Gl).
destruct(Yhfg head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address tab Seed Bs KeyEnd Hi Bt s en mid child message empty(proj1 M)Me Ge Le Fit Before After ltac:(lia)Addr Fc Ae ltac:(now rewrite Gl)Site K Ch Ms Pre Ie)as[Ret|Done];[|exact Done].
exact(Yhfc tab input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message D Seed KeyEnd Hi Bt Ie Bs Map Base Sys Path Unp P Time Me Ge Le Ce PL Before After Output Array Floor Sponge Nibble OriginHead Order Loce ltac:(unfold Yl;rewrite Mem;exact Msg)Fc Rlo Rhi Ret).
Qed.
End QcC8.
Module QcC9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qbkj QblF QbiW Qbbr QzC QbRv QmI QbiD QbiJ Qbfu Qbic Qbiq Qbie Qbin Qbii Qbbn Qbig QDp QbWT Qbm8 QcI Qas QT Qgz Qan QaF FrameIterationWork QaG Qzy QaE Qos Qfs QsY Qbd Qai QJ Qab QY QN QG Qay QdJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Import Parameters SourceSemantics.
Import QcA3 QcAC Qc9w Qc3f Qay QaJ.
Import ListNotations.
Theorem Yhfi input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start main sys ->reached main sys Yz s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yb8 s tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yfk bs pl rows n bo arr tx log builder msg fence first s ->eval s Yaq=Some(ValWord(n2w 71)) ->evaluate(Yz,s)=(None,t) ->Ye2 bs tx msg fence first s ->Ygf head bs tab ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf s ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder Root Site U P Time Floor Fields Before After(ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&LiveRows) (((B&Xs) &Chain) &_) (Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &_)Fetch Call Saved.
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
unfold YF in E,Ev;rewrite Ev in E;injection E as Ec;subst c.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfP input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(proj1 Saved ev Ev)as PlaceEv.
destruct PlaceEv as(cm&target&Ptr&Tgt&TK&Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right].
change(w2n hp<=scratchStart)in Hi;lia. }
intros Seed KeyGap LogBuf EndBuf Old.
exact(Yhca input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak first(n2w 0)address lo L0 head region tab buf D Root Site U P Time Floor Order Before After N Lim Ptr Tgt TK Fields Lo J Ix L Seed KeyGap LogBuf EndBuf Old LiveRows Fetch Call).
Qed.
Theorem Yhfj input ctxt s0 k sys lower(x t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:let s:=dec_clock x in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yb8 x tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbZ start x ->Yfk bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->Ye2 bs tx msg fence first x ->Ygf head bs tab ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->Yhcr[71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf ->Yhcr[93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf.
Proof.
intros s D start main Sys At U P Time Floor Fields Before After Layout Sep Bank Live Read Seed KeyGap LogBuf EndBuf(Fin&Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
destruct(N.eq_dec(w2n op)71)as[Hit|Ne].
2:{ refine(Disp pc u op Site Fetch Cheap Arith Writers _ Call End Ia).
intros[E|Bad];[congruence|contradiction]. }
assert(Eq:Yj en=Yj x)by reflexivity.
pose proof(Yay _ _ _ _ Site)as Clock.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(Yhfi input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab D Sys(reached_trans _ _ _ _ _ _ At Site)U P Time Floor _ Before After(YjO start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout) (YA0 start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq(Yt9 start x en Eq Le Bank)Sep) (YpP bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live)Fetch Call(Yog bs tx msg fence first x en Eq Read)Seed KeyGap LogBuf EndBuf Ia).
change(Yb8(Yj en)tx);rewrite Eq;exact Fields.
Qed.
End QcC9.
Module QcCA.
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
Import QN Qaa QZ Qao.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QeC QfC QaQ Qau QaK QJD QbSr QbB4 QaT.
Import ListNotations.
Import BBCopy Qnd QbTj QbSr Qas QT Qcl QaF QQ QaH Qac Qai QJ QY QN QG Qae.
Import Qay QbDT Q3o Qc9w Qc9u Qc3f Qpp.
Lemma Yhfk {F}(s:state 64 F)ev rec l bs tx msg fence first hp region:YcF s ev rec ->Yl s ev 88=panSem.Word l ->Ykq s bs tx msg fence first ev ->Y7 s bs tx msg fence first region ->Yn s hp ->YHm s ev l hp(fun a=>w2n a+8<=w2n tx \/YfOl s hp bs tx msg region a).
Proof.
intros(tab&keys&nodes&ord&max&size&stride&_&_&_& (l0&data&count&cap&Slot&Vec&Low&Top&Pos&Fit&Gap&_) &_)L Res Lay Hs.
rewrite L in Slot;injection Slot as<-.
pose proof(YfOm s hp bs tx msg fence first region Lay Hs)as Below.
pose proof Lay as(h0&os&fs&wm&Hp&Al&Hi&F1&F2&F3&F4&F5&_).
unfold Yn in Hp,Hs;rewrite Hs in Hp;injection Hp as<-.
change(w2n hp<=scratchStart)in Hi.
exists data,count,cap;split;[exact Hs|split;[exact Hi|split;[exact Vec|]]].
refine(conj Pos(conj Fit(conj Low(conj Top(conj Gap _))))).
intros a A;assert(B:w2n a+8<=w2n hp)by(destruct A as[LowA|Look];[lia|exact(Below a Look)]).
split;[exact B|].
destruct(N.lt_ge_cases(w2n data)scratchStart)as[D|D];[|lia].
assert(Small:cap<dimword 64)by(pose proof(w2n_lt l);lia).
destruct(Res l data cap L(proj1 Vec)(proj2(proj2 Vec))Small D)as(Above&owns&Rt&O).
destruct A as[LowA|(old&fresh&warm&L1&L2&L3&Gr&A)];[lia|].
destruct(YfGi s bs tx msg fence first owns data _ Rt O Above)as(h&old' &fresh' &warm' &H&B1&B2&B3&Ready&Apart).
assert(Rl:forall r,List.In r((old++fresh)++warm) ->Ybi s hp r)by(intros r I;exact(proj1(proj1 Gr r I))).
assert(E1:old=old').
{ apply(Y3z s s hp h bs _ _ _ eq_refl L1 B1);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;left;exact I. }
assert(E2:fresh=fresh').
{ apply(Y3z s s hp h tx _ _ _ eq_refl L2 B2);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;right;exact I. }
assert(E3:warm=warm').
{ apply(Y3z s s hp h msg _ _ _ eq_refl L3 B3);intros r I;[apply Rl|apply Ready];apply in_or_app;right;exact I. }
subst old' fresh' warm'.
exact(Apart a A).
Qed.
Theorem Yhfl start sys head s t lower op bs pl rows n bo arr tx log buf address msg fence first lo owns tab:let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yvk start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->160<=op<=164 ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->w2n(YD bs)+64<=w2n tx ->log_ready s bs tx msg fence first ->Ygf head bs tab ->w2n buf<=w2n tx ->band_state head bs tx msg fence first owns tab log buf s ->band_state head bs tx msg fence first owns tab log buf t.
Proof.
intros main builder M Base U P Root Path At Time Funding Range Fetch Call After Ready Seed EndBuf(Group&Old).
pose proof Group as(hp&os&fs&wm&H&_&_&Bt&_).
destruct(YYz start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time Funding)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(proj1(proj1(proj1 X)))as E.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Path At))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(Yhfk s ev rec l bs tx msg fence first hp _(proj1(proj1(proj2 X))) (proj2(proj2(proj2 X))) (Ready ev E)Group H)as Storage.
destruct(Yvx s ev Buf Arena(Copy ev E))as(H32&H64&Gas&Align&_).
pose proof(Y8i start s t root stack ev rec tail l op _ _ hp _ Storage M Site Range Fetch Ms N X Buf Arena(Ybt _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call)as Foot.
pose proof Foot as(St&Bs&Ts&Keep&High&top&Pt&Al&Span).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
split.
- apply(Yewi s t bs tx msg fence first hp top _ Group H Pt Al Span Bs Ts Dom Byte).
intros o f w O F0 W G a A;apply Keep;right;exists o,f,w;auto.
- apply(YIn head s t bs tab log buf Old).
intros a A;apply Keep;left.
destruct Seed as(_&_&BaseTab&Key).
destruct A as[Inside|[-> | -> ]];try rewrite Yo by(pose proof(w2n_lt tx);lia);lia.
Qed.
Import QbbF QcAC FrameIterationWork Qab.
Lemma Yhfm start sys head x y lower bs pl rows n bo arr tx log buf address msg fence first lo owns tab:let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YR(dec_clock x) ->lower<=clock(snd(evaluate(main,sys))) ->Yvk start head x lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n(YD bs)+64<=w2n tx ->log_ready x bs tx msg fence first ->Ygf head bs tab ->w2n buf<=w2n tx ->Yhcr[93;160;161;162;163;164]head x y bs tx msg fence first owns tab log buf ->Yhcr[93]head x y bs tx msg fence first owns tab log buf.
Proof.
intros main M Base U P Root Path At Time Funding Low Ready Seed EndBuf(Fin&Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
destruct(N.le_gt_cases 160(w2n op))as[L|L];[destruct(N.le_gt_cases(w2n op)164)as[R|R]|].
- assert(Rdy:log_ready en bs tx msg fence first).
{ intros ev E l data cap Slot Data Cap Small LowD.
destruct(Ready ev E l data cap Slot Data Cap Small LowD)as(Away&region&Rt&O).
split;[exact Away|exists region;split;[exact(YTN x en bs tx msg fence first region eq_refl Rt)|exact O]]. }
exact(Yhfl start sys head en u lower(w2n op)bs pl rows n bo arr tx log buf address msg fence first lo owns tab M Base U P Root Path(reached_trans _ _ _ _ _ _ At Site)Time Funding(conj L R)Fetch Call Low Rdy Seed EndBuf Ia).
- exact(Disp pc u op Site Fetch Cheap Arith Writers ltac:(cbn[List.In]in Other|- *;intuition lia)Call End Ia).
- exact(Disp pc u op Site Fetch Cheap Arith Writers ltac:(cbn[List.In]in Other|- *;intuition lia)Call End Ia).
Qed.
End QcCA.
Module QcCB.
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
Import QaC Qc9x QcBh Qc9v QcD QnK Qc3f QzT Qc9u Qb3 Qui Qbpu Qas QZ QbU FrameIterationWork Qa4 Qcm QaE Qbq QaR QQ QaH Qb6 Qac Qab Qcy Qdl Qnp QaQ QN Qau Qay QuB Qb6R QcA.
Open Scope N_scope.
Local Opaque Yi evaluate.
Definition cache_safe_row {F}(last:state 64 F)row:=forall ws item,Yaz last ws item ->Yav(YV row)item.
Lemma Yhfn {F}(s t:state 64 F)bs tx msg fence first owns buf:Y7 s bs tx msg fence first(band_owns owns bs buf) ->memory t=memory s ->Ye7 t bs(YCP buf).
Proof.
intros(h&os&fs&ws&_&_&_&_&_&_&_&_&_&_&O&_&_&G&_)Mem hp items B Ready q I b n Seg.
destruct(YewM s t bs _ _ _(fun _ _=>ltac:(unfold Yl;now rewrite Mem))B O q I)as(r&Ir&E).
assert(J:List.In r((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;exact Ir).
destruct(proj1 G r J)as(R&Apart).
assert(r=q).
{ rewrite<-(Yrq s h r R),<-(Yrq t hp q(YaQ t hp q(Ready q I))),E.
unfold YC6,YP0,Yl;now rewrite Mem. }
subst r;exact(Apart _ _ b n(or_intror(conj eq_refl eq_refl))Seg).
Qed.
Section Driver.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address tab:word 64).
Let X:=band_owns(Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)bs buf.
Let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let L:=@YhL F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Let I:=(fun x:state 64 F=>Y7 x bs tx msg fence first X/\Ypm head x bs tab log buf).
Theorem Yhfo endrun ret lower:mapped head ->evaluate(driver,head)=(Some(panSem.Return ret),endrun) ->lower<=clock endrun ->w2n msg+176<=w2n packet ->88<=w2n bs ->w2n(YD bs)<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->w2n log+YP<=w2n tx ->w2n tx+72<=w2n address ->Ygf head bs tab ->YaW head bs tx msg fence first X -> (forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->lower<clock x ->G x/\L x) -> (forall x y,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->lower<clock y ->I x ->I y) ->Ypm head endrun bs tab log buf/\Ye7 endrun bs(YCP buf).
Proof.
intros Mh Run Time Fit Low Key Hi Bt After Addr Seed Tables Ready Step.
assert(Prefix:forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->lower<clock x ->I x).
{ intros x P;induction P as[|a b P IH On Iter];intros Again Lt.
- split;[exact(Ya4 head(Yc9 head)bs tx msg fence first eq_refl X(YAs head bs tx msg fence first X Tables))|intros u _;reflexivity].
- pose proof(evaluate_clock _ _ _ _ Iter)as T;change(clock b<=clock a-1)in T.
exact(Step a b P On Iter Again Lt(IH On ltac:(lia))). }
destruct(Yh2t head endrun ret(proj1 Mh)Run)as(x&mid&ep&fin&Pr&On&Lt&Frame&Epi&Root&End).
destruct(Ready x Pr On ltac:(lia))as(Gx&Live).
destruct(Prefix x Pr On ltac:(lia))as(Rt&Words).
pose proof(path_mapped _ _ _ _ Mh(Ycl head x Pr))as Mx.
assert(M:mapped mid)by(change(mapped(Yj mid));rewrite Frame;exact Mx).
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Frame Gx)as Gm.
assert(Lm:L mid)by(eapply YyZ;[exact Frame|exact Live]).
assert(Rm:Y7 mid bs tx msg fence first X)by exact(Ya4 x mid bs tx msg fence first Frame X Rt).
assert(Km:Ypm head mid bs tab log buf)by(change(Ypm head(Yj mid)bs tab log buf);rewrite Frame;exact Words).
pose proof(YyY _ _ _ _ _ _ Seed Km)as Em.
pose proof Em as(_&_&Td&Tk).
destruct(Yf1X head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address mid ep M Gm Lm Fit ltac:(lia)After ltac:(lia)Addr Epi)as((_&Pres) &_&_&_&Pass).
assert(Order:w2n tx<=w2n packet+96)by(destruct Rt as(_&_&_&_&_&_&_&_&Tx&Gap&_);lia).
pose proof(Yhf0 mid ep bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)X tab buf Lm(proj2(proj1(proj2 Gm)))Order Low Key Hi Bt Em Rm Pass)as K.
assert(Mem:memory endrun=memory ep)by exact(eq_trans(f_equal(@memory _ _)End)(YN0 ep fin Root)).
split.
- intros u H;rewrite Mem,(K u H);exact(Km u H).
- exact(Yhfn ep endrun bs tx msg fence first _ buf(Pres X Rm)Mem).
Qed.
End Driver.
End QcCB.
Module QcCC.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qc6T QT Qb1J QaG QawM QaM Qbo4 QaH Qai QawL Qd7 Qaf Qbo5 QJ Qcd Qfv QY QN QG Q1U.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import panLang.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Lemma Yhfp input ctxt s0 k lower sys after tailfin launch launched child head:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start body sys ->reached body sys YaA after ->evaluate(YaA,after)=(Some(panSem.Return(ValWord child)),tailfin) ->reached YaA after Yce launch ->evaluate(Yce,launch)=(Some(panSem.Return(ValWord child)),launched) ->YF launch child ->Ykt launch child ->reached Yce launch driver head ->lower<=clock launch ->exists post,evaluate(preparation,after)=(None,post) /\reached YaA after prepared post/\ lower<=clock post/\(forall a,w2n a<scratchStart ->memory head a=memory post a).
Proof.
intros D start U P Root At Run Visit Call Active Quiet Head Time.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YJ _ _ C _ _ Root)as Cs.
pose proof(YJ _ _ Cs _ _ At)as Ca.
destruct(YhVq after head Ca(reached_trans _ _ _ _ _ _ Visit Head))as(x&Site).
destruct(YgzM after x Ca Site)as(post&E).
assert(R:reached YaA after prepared post).
{ change(reached(Seq panLang.Skip(Seq preparation prepared))after prepared post).
eapply reached_child;[|apply seq_right_run;exact E].
eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
change(evaluate(Seq panLang.Skip(Seq preparation prepared),after)=(Some(panSem.Return(ValWord child)),tailfin))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Run.
change(evaluate(Seq preparation prepared,after)=(Some(panSem.Return(ValWord child)),tailfin))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,E in Run.
destruct(Yhd _ _ _ _ root_frame_launch_path _ _ _ _ _(reached_root prepared post)Run)as(u&z&Path&V&_&Actual).
assert(u=launch)by exact(YgzK sys u launch Cs(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ R V))(reached_trans _ _ _ _ _ _ At Visit)).
subst u.
assert(Un:YB QG.entry_call start(lower+1))by(intros p y f args prog0 ls sh C0 S0 A0 E0 B0 Arenas;exact(U p y f args prog0 ls sh C0 S0 A0 E0 ltac:(lia)Arenas)).
assert(Pn:YA QG.entry_call start(lower+1))by(intros tag y sp fp S0 B0;exact(P tag y sp fp S0 ltac:(lia))).
pose proof(reached_trans _ _ _ _ _ _ Root At)as G.
assert(T:lower<=clock post)by(pose proof(Y6u _ _ _ _ V);lia).
destruct(YeFZ input ctxt s0 k lower post launch D Un Pn(reached_trans _ _ _ _ _ _ G R)T Path)as(_&Words).
destruct(YeFa input ctxt s0 k lower launch launched child D Un Pn(reached_trans _ _ _ _ _ _ G Visit)Time Active Call)as(en&mid&rv&h&last&out&Entry&In&Init&H&From&Drive&End&Saved).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as L.
assert(h=head)by exact(YXI sys h head Cs(reached_trans _ _ _ _ _ _ L H)(reached_trans _ _ _ _ _ _ L Head)).
subst h;exists post;split;[exact E|split;[exact R|split;[exact T|]]].
intros a A;exact(eq_trans(Saved Quiet a A)(Words a A)).
Qed.
End QcCC.
Module QcCD.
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
Import Qb7x Qc9v Qc9u Qbl QZ Qaa Qcy QaQ QN Qau QaT QuB Qb6R QcA Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Definition Yhfq {F}(s:state 64 F)bs buf:=forall t:state 64 F,(forall x,w2n x<scratchStart ->memory t x=memory s x) ->Ye7 t bs(YCP buf).
Lemma Yhfr {F}(s:state 64 F)bs tx msg fence first owns buf:Y7 s bs tx msg fence first(band_owns owns bs buf) ->Yhfq s bs buf.
Proof.
intros(h&os&fs&ws&_&_&Lim&Bf&Tf&Fm&Mf&Top&_&_&O&_&_&G&_)t Mem hp items B Ready q I b n Seg.
change(w2n Yy)with scratchStart in Lim.
assert(Same:forall spec,List.In spec(block_rows++[YaJ]) ->Yl t bs(record_offset spec)=Yl s bs(record_offset spec)).
{ intros spec J;pose proof(YewL spec J).
unfold Yl;apply Mem;rewrite Yo by(pose proof(w2n_lt h);lia);lia. }
destruct(YewM s t bs _ _ _ Same B O q I)as(r&Ir&E).
assert(J:List.In r((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;exact Ir).
destruct(proj1 G r J)as(R&Apart).
assert(Hi:w2n(Yq r)+88<=w2n Yy).
{ destruct R as(_&_&_&_&_&_&_&_&pos&next&live&slots& ((HR&NR&OR) &_) &_);lia. }
assert(q=r).
{ rewrite<-(Yrq t hp q(YaQ t hp q(Ready q I))),<-E.
rewrite(Yeyj s t 0 Yy(Yq r)ltac:(lia)Hi).
- exact(Yrq s h r R).
- intros x _ L;change(w2n Yy)with scratchStart in L;apply Mem;lia. }
subst q;exact(Apart _ _ b n(or_intror(conj eq_refl eq_refl))Seg).
Qed.
End QcCD.
Module QcCE.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qc9x QcCC QcCD Qc3f Qc9u QT Qaa QaG QaH Qai Qd7 QJ Qab Qcd Qfv QN QG Qay QuB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import panLang.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem Yhfs input ctxt s0 k lower sys after tailfin launch launched child head endrun bs tab log buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start body sys ->reached body sys YaA after ->evaluate(YaA,after)=(Some(panSem.Return(ValWord child)),tailfin) ->reached YaA after Yce launch ->evaluate(Yce,launch)=(Some(panSem.Return(ValWord child)),launched) ->YF launch child ->Ykt launch child ->reached Yce launch driver head ->lower<=clock launch ->Yj tailfin=Yj endrun ->w2n(YD bs)<=w2n buf ->w2n buf<=scratchStart ->Ygf after bs tab -> (forall post,evaluate(preparation,after)=(None,post) ->lower<=clock post ->Ypm after post bs tab log buf/\Yhfq post bs buf) -> (Ygf head bs tab ->Ye7 head bs(YCP buf) ->Ypm head endrun bs tab log buf/\Ye7 endrun bs(YCP buf)) ->Ypm after tailfin bs tab log buf/\Ye7 tailfin bs(YCP buf).
Proof.
intros D start U P Root At Run Visit Call Active Quiet Head Time Back Key Hi Seed Prep Drive.
destruct(Yhfp input ctxt s0 k lower sys after tailfin launch launched child head D U P Root At Run Visit Call Active Quiet Head Time)as(post&E&R&T&Keep).
destruct(Prep post E T)as(K&S).
assert(H:Ypm after head bs tab log buf).
{ apply(YIn after post head bs tab log buf K).
destruct Seed as(_&_&Bt&Tk).
intros x W;apply Keep;destruct W as[A|[-> | -> ]];try rewrite Yo by(pose proof(w2n_lt buf);lia);lia. }
pose proof(S head Keep)as Snap.
destruct(Drive(YyY _ _ _ _ _ _ Seed H)Snap)as(End&Rows).
change(Ypm after(Yj tailfin)bs tab log buf/\Ye7(Yj tailfin)bs(YCP buf)).
rewrite Back;exact(conj(YIn after head endrun bs tab log buf H End)Rows).
Qed.
End QcCE.
Module QcCF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaYO QeF Qyk Qcq QcX QT Qag QU Qaw Qah QaL QaRI QQ QMM QDM Qai QbG QJ QaV QAz Qab QaS Qhr QxE Qbk Qy0 QN QG Qay QaT Qfq QjO Qae Qd4 Qa0 Q6u.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst.
Local Transparent Yi.
Import lemmas.
Import alignment.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Theorem Yhft input ctxt s0 k sys fin lower bs pl rows n bo arr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YGU sys bs pl rows n bo arr ->exists st last rv target tx log builder,reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st/\ evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) /\lower<=clock last/\ Ya st(strlit "addr")target/\w2n(YD bs)+64<=w2n tx/\96<=w2n target/\w2n target+24<=w2n bs/\Ya3 st bs pl rows n bo arr tx log builder/\ Ya sys(strlit "target")target/\Yn sys tx/\(112<=w2n tx ->block_prefix_frame sys st tx) /\ (exists ct lim,Ytu st tx ct lim/\w2n tx+72<=w2n ct/\YaK(w2n lim)(globals st)) /\ exists result,Yj result=Yj last/\Yd68 sys result fin target ret.
Proof.
intros D start At U P Cut Run Base Bs Init;assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]. }
destruct(Yd69 input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)Run Base Bs Init)as(mid&mark&after&target&tx&log&builder&Fresh&Target&Frame&Addr&Mark&Group&_&KeyEnd&Low&High&AfterAt&result&value&Tail&Cont).
destruct(ProofBatch0049.QxE.Ycao start sys mid mark after target M(Yac _ _ _ D)At Fresh Frame Addr Mark)as(owner&hp&src&frontier&Ma&OwnerLo&Span&Span' &Hi&Ts&H&Src&Live&Later).
set(wr:=Build_record_table 16 20 24 32).
destruct(Later wr ltac:(unfold wr;cbn[tx_rows List.tl List.In];tauto)ltac:(reflexivity|| (vm_compute;discriminate)))as(tab&stop& (Field&Fit&ks&ns&ord&half&Lay&Head&Empty&_) &_).
assert(AddrA:Ya after(strlit "addr")target).
{ destruct(Ydi mark after None _ _ Mark)as(pc&l&sh&v&m&Ent&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr. }
destruct(YcuQ _ _ after result owner tab target value AfterAt(proj1 Ma)Ts Field Empty AddrA Tail)as(second&st&last&rv&SecondAddr&Entry&Second&St&Read&Final).
assert(Ms:mapped second)by(change(mapped(Yj second));rewrite Entry;exact Ma).
assert(Gs:Ya3 second bs pl rows n bo arr tx log builder)by(change(Ya3(Yj second)bs pl rows n bo arr tx log builder);rewrite Entry;exact Group).
destruct(Yd66 second st bs pl rows n bo arr tx log builder target Ms Gs Low ltac:(lia)SecondAddr Second)as(Post&Keep).
assert(AddrS:Ya st(strlit "addr")target).
{ destruct(Ydi second st None _ _ Second)as(pc&l&sh&v&m&Ent&Ev&Eq&Names);unfold Ya;rewrite Names;exact SecondAddr. }
pose proof(YaP _ _ _ _ St)as End;rewrite Run,Read in End;cbn[snd]in End.
assert(Enough:lower<=clock last)by lia.
assert(SecondOwner:FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner)).
{ change(FLOOKUP(globals(Yj second))(strlit "ts")=Some(ValWord owner));now rewrite Entry. }
assert(SecondHeap:Yn second hp).
{ change(Yn(Yj second)hp);now rewrite Entry. }
pose proof(Ycub start sys mid mark after second st target lower owner hp M(Yac _ _ _ D)At Fresh Frame Addr Mark Entry SecondAddr Second SecondOwner SecondHeap U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia))as Old.
pose proof SecondOwner as Ts2;pose proof SecondHeap as Hp2.
destruct(Later code_row ltac:(cbn[tx_rows List.tl List.In];tauto)ltac:(change(48<=72);lia))as(ct&limit&Row&Gap&Bound).
assert(TsS:FLOOKUP(globals st)(strlit "ts")=Some(ValWord owner)).
{ rewrite(Yap(strlit "ts")setter_member(proj1(YcRS _(or_introl eq_refl))) (Yec 8 "addr",second) (proj1 Ms)eq_refl _ _ Second);exact Ts2. }
assert(Rs:YBP st owner ct limit code_row).
{ apply(Ycam second st owner hp src frontier ct limit 20 24 code_row "addr" target);try assumption;try lia.
all:first[change(48<=72);lia|unfold Ylj;lia|change(Yao(Yj second)owner 8 src);rewrite Entry;exact Src|change(YIB(Yj second)frontier src 20 24);rewrite Entry;exact Live|change(YBP(Yj second)owner ct limit code_row);rewrite Entry;exact Row]. }
assert(Credit:YaK(w2n limit)(globals st)).
{ apply(YcuT(w2n limit)_(proj1 mark_heap_checks)second st _ Ms ltac:(exists hp;split;[exact Hp2|lia])Second Logic.I). }
exists st,last,rv,target,tx,log,builder;split;[exact St|split;[exact Read|split;[exact Enough|]]].
split;[exact AddrS|split;[exact KeyEnd|split;[exact Low|split;[exact High|split;[exact Post|]]]]].
pose proof Gs as(h0&os&fs&_&_&_&_&_&_&T0&_).
rewrite SecondOwner in T0;injection T0 as<-.
split;[exact Target|split;[exact(proj1 Old)|split;[exact(proj2 Old)|split]]].
- exists ct,limit;split;[exact(conj TsS Rs)|split;[lia|exact Credit]].
- exists result;exact(conj Final Cont).
Qed.
End QcCF.
Module QcCG.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import Qcw Qc3f Qc9u Qbl QZ QT QU Qaa QQ Qbh Qcy Qhj QN Qat Qau Qhk Qay QaT QuB Qb6R Qae QbC QcA Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Theorem Yhfu {F}(s t:state 64 F)hp(owns:word 64->N->Prop)bs tab log buf pre r key value ret:List.Forall2(YaV s bs)block_rows pre ->YaV s bs YaJ r ->Yd6 s hp owns(pre++[r]) ->List.NoDup(map Yq(pre++[r])) -> (forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->owns bs 80 ->Ygf s bs tab ->Ye7 s bs(YCP buf) ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n hp -> (forall cell,YcM key(Yau r)cell ->exists b n,owns b n/\YC b n cell) ->w2n key+Yau r<=dimword 64 ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Ypm s t bs tab log buf/\Ye7 t bs(YCP buf).
Proof.
intros Pre R Gr ND Bounds Bs Seed R0 Key Log End Query Fit Ptr Al Hi M T K V Run.
pose proof Seed as(Slot&_&Bt&Tk).
destruct(Bounds _ _ Bs)as(L&_&H).
pose proof(w2n_lt hp)as Cap.
pose proof(YhcD buf ltac:(lia))as Eq.
assert(Bind:List.Forall2(YaV s bs)(block_rows++[YaJ])(pre++[r])).
{ apply List.Forall2_app;[exact Pre|constructor;[exact R|constructor]]. }
pose proof(R0 hp _ Bind(fun q I=>proj1(proj1 Gr q I)))as Gap.
set(X:=YNi owns(YD bs)(YCP buf)).
assert(Bx:forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp).
{ intros b n[O|[-> ->]];[exact(Bounds b n O)|unfold Ydl;lia]. }
destruct(Ycxt s t hp X pre r[]key value ret(YehV s hp _ _ _ _ Gr Gap)ND Bx ltac:(intros a Q;destruct(Query a Q)as(b&n&O&C);exists b,n;split;[left;left;exact O|exact C])Fit Ptr Al Hi M T K V Run)as(top&arrays&_&_&_&Gt&Keep).
split.
- intros a[Inside|[Handle|Root]].
+apply(Keep(YD bs)(Ydl(YD bs)(YCP buf))); [left;right;auto|unfold YC,Ydl;lia].
+subst a;apply(Keep bs 80);[left;left;exact Bs|unfold YC;rewrite Yo by lia;lia].
+destruct(Ybq s bs block_rows pre(Build_record_table 32 20 24 32)Pre ltac:(right;right;right;left;reflexivity))as(l&q&u&P& ((_&Q) &_)).
change(Yl s bs 32=Word(Yq q))in Q.
rewrite Slot in Q;injection Q as A.
subst a;apply(Keep tab 88).
*right;exists q;split;[rewrite P,List.app_nil_r;apply in_elt|left;auto].
*unfold YC;rewrite Yo by lia;lia.
- assert(Same:forall spec,List.In spec(block_rows++[YaJ]) ->Yl t bs(record_offset spec)=Yl s bs(record_offset spec)).
{ intros spec In;pose proof(YewL spec In)as O.
unfold Yl;apply(Keep bs 80);[left;left;exact Bs|].
unfold YC;rewrite Yo by lia;lia. }
intros h xs BindT Ready q I c k Seg.
destruct(YewM s t bs _ xs _ Same BindT Bind q I)as(i&Ii&Ai).
assert(Member:exists m,List.In m(pre++[YdP r arrays]) /\Yq m=Yq q).
{ apply in_app_or in Ii as[Ip|[<-|[]]].
- exists i;split;[apply in_or_app;left;exact Ip|exact Ai].
- exists(YdP r arrays);split;[apply in_or_app;right;left;reflexivity|exact Ai]. }
destruct Member as(m&Im&Am).
destruct(proj1 Gt m Im)as(Rm&Apart).
assert(E:q=m)by exact(Ya9 t h top q m(YaQ t h q(Ready q I)) (YaQ t top m Rm)(eq_sym Am)).
subst q;exact(Apart _ _ c k(or_intror(conj eq_refl eq_refl))Seg).
Qed.
End QcCG.
Module QcCH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qcq QcCG Qc3f Qc9u Qbl QT QU QqS QcP QQ QvQ Qbh QbG Qab QN Qau Qay QuB Qae QbC.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Lemma Yhfv {F}(s t:state 64 F)bs pl rows n bo arr tx ownerLog builder addr ret tab log buf:mapped s ->Ya3 s bs pl rows n bo arr tx ownerLog builder ->96<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->Ygf s bs tab ->Ye7 s bs(YCP buf) ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->Ya3 t bs pl rows n bo arr tx ownerLog builder/\ Ypm s t bs tab log buf/\Ye7 t bs(YCP buf).
Proof.
intros M G Low High Addr Run Seed R0 Key Log End.
split;[exact(proj1(Yd3m s t bs pl rows n bo arr tx ownerLog builder addr ret M G Low High Addr Run))|].
destruct G as(hp&old&fresh&H&Al&Max&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
destruct(List.Forall2_app_inv_l _ _ Block)as(pre&tail&Pre&Last& ->).
inversion Last as[|spec r sl ol Br Bnil];subst.
inversion Bnil;subst.
destruct(YpW s t bs(Yq r)ret(proj1 M)Bs(proj1 Br)Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
set(X:=YdF(YbC bs pl rows n ownerLog bo arr builder tx)tx).
assert(Sub:Yd6 s hp X(pre++[r])).
{ split.
- intros q I;exact(proj1 Gr q(in_or_app _ _ _(or_introl I))).
- intros q p I J;exact(proj2 Gr q p(in_or_app _ _ _(or_introl I))(in_or_app _ _ _(or_introl J))). }
rewrite map_app in Unique;apply NoDup_app_remove_r in Unique.
assert(Bx:X bs 80)by(left;left;auto).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
pose proof(proj1(proj2 Br))as W;change(Yau r=20)in W.
assert(Call:forall x:state 64 F,Yj x=Yj s ->Ya x(strlit "t")(Yq r) ->Ya x(strlit "key")addr ->Ya x(strlit "value")(n2w 1) ->evaluate(Yh guestFn_htab_set,x)=(Some(panSem.Return rv),fin) ->Ypm x fin bs tab log buf/\Ye7 fin bs(YCP buf)).
{ intros x E A B C D.
refine(Yhfu x fin hp X bs tab log buf pre r addr(n2w 1)rv _ _ _ Unique Bounds Bx _ _ Key Log ltac:(lia)_ ltac:(rewrite W;lia)_ Al Max _ A B C D).
- change(List.Forall2(YaV(Yj x)bs)block_rows pre);rewrite E;exact Pre.
- change(YaV(Yj x)bs YaJ r);rewrite E;exact Br.
- change(Yd6(Yj x)hp X(pre++[r]));rewrite E;exact Sub.
- change(Ygf(Yj x)bs tab);rewrite E;exact Seed.
- change(Ye7(Yj x)bs(YCP buf));rewrite E;exact R0.
- rewrite W;exact(Yyw bs pl rows n ownerLog bo arr builder tx addr 20 Low High Fit).
- change(Yn(Yj x)hp);rewrite E;exact H.
- change(mapped(Yj x));rewrite E;exact M. }
destruct(Call en Entry T K V Body)as(Fr&R).
split.
- intros a P;change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry;exact(Fr a P).
- change(Ye7(Yj t)bs(YCP buf));rewrite Exit;exact R.
Qed.
End QcCH.
Module QcCI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qcq QbpU Qc3f Qc9u QcX Qbl Qdi Qan Qaa QcP Qah QQ QcY Qai QbG Qaf QJ QN Qat Qau QG Qay QuB Qa8 QdQ QbC Qhp QhG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
  Theorem Yhfw input ctxt s0 k en last lower bs pl rows n bo arr tx ownerLog builder buf tab log nib rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaG=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ya3 en bs pl rows n bo arr tx ownerLog builder ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->Ygf en bs tab ->Ye7 en bs(YCP buf) ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->Ypm en last bs tab log buf/\Ye7 last bs(YCP buf).
Proof.
intros D start At Nib lo L U P Inv Run Time Seed R0 Key Log Btx.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct Inv as(hp&os&fs&Hp&Al&Hi&BsFit&TxFit&Bg&Tg&Br&Tr&ND&Gr&Bounds).
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End;apply(YkG en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in*;try assumption;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(w2n_lt hp)as Cap.
split.
- destruct Seed as(_&_&Bt&Tk).
intros x P0;apply Old;destruct P0 as[A|[-> | -> ]];try rewrite Yo by lia;lia.
- set(X:=YdF(YbC bs pl rows n ownerLog bo arr builder tx)tx).
assert(Prefix:X(n2w 88)(w2n bs+80-88))by(left;unfold YbC;right;right;right;right;right;auto).
assert(Gt:Yd6 last hp X(os++fs)).
{ apply(Yyc en last hp hp X _ Gr(N.le_refl _)Dom Byte).
intros r b len x I S Cell.
destruct(proj1 Gr r I)as((V&Wd&Wide&Live) &Apart).
destruct(YhM en hp _ _ _ _ Live V Wide _ _ S)as(Lb&Min&End).
pose proof(Apart _ _ _ _ Prefix S)as Clear;unfold YU in Clear;change(w2n(n2w 88:word 64))with 88 in Clear.
unfold YC in Cell;apply Old;lia. }
refine(rows_transfer_same_old en last hp hp bs _ os Br _(fun r I=>proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))) (fun r I=>proj1(proj1 Gt r(in_or_app _ _ _(or_introl I))))R0).
apply(transfer_table_bindings en last bs _ _ 80 ltac:(lia));[|split;[exact Dom|]|exact Br].
+intros row Ir;apply in_app_or in Ir as[Ir|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ Ir)|reflexivity].
+intros x Cx;apply Old;unfold YC in Cx;lia.
Qed.
End QcCI.
Module QcCJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qcq Qai1 Qc9x QcCH QcCI Qc3f Qc9u QcX QT Qag QU Qaw Qan Qah QQ QcY Qac Qai QuP Qj9 Qaf QJ QaV Qab Qa5 QY QN QG Qay QuB Qjb.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Theorem band_lookup input ctxt s0 k sys st last lower bs pl rows n bo arr tx ownerLog builder target rv tab log buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ya3 st bs pl rows n bo arr tx ownerLog builder ->w2n YG<=w2n bs ->Ya st(strlit "addr")target ->96<=w2n target ->w2n target+20<=w2n bs ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->Ya sys(strlit "target")target ->Ygf st bs tab ->Ye7 st bs(YCP buf) ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->Ypm st last bs tab log buf/\Ye7 last bs(YCP buf).
Proof.
intros D start Sys Site U P G Floor Addr Low High Run Time Target Seed R0 B Log Bt.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(Yqn _ _ st last target rv Site(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- change(Ypm st(Yj last)bs tab log buf/\Ye7(Yj last)bs(YCP buf)).
rewrite Eq;exact(conj(fun a _=>eq_refl)R0).
- assert(MarkG:Ya3 en bs pl rows n bo arr tx ownerLog builder)by(change(Ya3(Yj en)bs pl rows n bo arr tx ownerLog builder);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Ms).
assert(S0:Ygf en bs tab)by(change(Ygf(Yj en)bs tab);rewrite Entry;exact Seed).
assert(B0:Ye7 en bs(YCP buf))by(change(Ye7(Yj en)bs(YCP buf));rewrite Entry;exact R0).
destruct(Yhfv en fin bs pl rows n bo arr tx ownerLog builder target v tab log buf Me MarkG Low High Key Mark S0 B0 B Log Bt)as(Fin&Kept&R1).
assert(Gw:Ya3 before bs pl rows n bo arr tx ownerLog builder)by(change(Ya3(Yj before)bs pl rows n bo arr tx ownerLog builder);rewrite Next;exact Fin).
pose proof(YaP _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
destruct(Y7b start sys target M(Yac _ _ _ D)Sys Target)as(post&nib&_&Nib&Nlo&Sp&_&Post&_).
pose proof(YJ _ _(proj1 M)_ _ Sys)as Cs.
assert(Cp:code post=Yi)by(rewrite<-(YlT _ _ _ _ Post);exact Cs).
assert(N:FLOOKUP(globals before)YaG=Some(ValWord nib)).
{ rewrite(proj2(Yai _ _(proj1 nibble_key_checked) (Yh guestFn_process_unchecked_system_transaction)sys after_block_read before Cs ltac:(vm_compute;reflexivity)AtW)), (proj2(Yai _ _(proj1 nibble_key_checked)YD8 post _ _ Cp ltac:(vm_compute;reflexivity)Post));exact Nib. }
pose proof(YyY _ _ _ _ _ _ S0 Kept)as S1.
assert(S2:Ygf before bs tab)by(change(Ygf(Yj before)bs tab);rewrite Next;exact S1).
assert(R2:Ye7 before bs(YCP buf))by(change(Ye7(Yj before)bs(YCP buf));rewrite Next;exact R1).
destruct(Yhfw input ctxt s0 k before done_ lower bs pl rows n bo arr tx ownerLog builder buf tab log nib rv D(reached_trans _ _ _ _ _ _ Sys AtW)N ltac:(lia)U P Gw Read ltac:(lia)S2 R2 B Log Bt)as(W&R3).
split.
+intros a P0;change(memory(Yj last)a=memory st a);rewrite Exit;change(memory done_ a=memory st a);rewrite(W a P0).
change(memory(Yj before)a=memory(Yj st)a);rewrite Next,<-Entry;exact(Kept a P0).
+change(Ye7(Yj last)bs(YCP buf));rewrite Exit;exact R3.
Qed.
End QcCJ.
Module QcCK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaT Qay Qaa Qc3f Qc9u QjO Qt8 QJ QN QT Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Yhfx {F}(s t:state 64 F)bs tab log buf hp:sourceBase<=w2n bs ->Ygf s bs tab ->88<=w2n log ->w2n(YD bs)<=w2n buf ->w2n buf<=w2n hp ->block_prefix_frame s t hp ->Ypm s t bs tab log buf.
Proof.
intros Low(_&_&Bt&Tk)L K B(_&_&_&Keep)a P.
change sourceBase with 2701131776 in Low.
pose proof(w2n_lt hp).
apply Keep;destruct P as[A|[-> | -> ]];try rewrite Yo by lia;lia.
Qed.
End QcCK.
Module QcCL.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import Qb7x Qc9u Qbl QZ Qaa Qgt Qbh Qcy QN Qat Qau Qay QaT QuB Qee Qb6R QcA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition Yhfy {F}(s:state 64 F)bs:=forall spec,List.In spec(block_rows++[YaJ]) ->exists h,Yl s bs(record_offset spec)=Word h/\w2n bs+80<=w2n h/\w2n h+88<=w2n(YD bs).
Lemma Yhfz {F}(s:state 64 F)bs:YsG s bs ->Yhfy s bs.
Proof.
intros(L&_&Ordered)spec I.
destruct(YcRP s bs _ _ _ spec I Ordered)as(h&stop&A& ((_&Slot) &Size&_) &B).
exists h;split;[exact Slot|lia].
Qed.
Lemma Yhg0 {F}(s t:state 64 F)bs:w2n bs+80<=w2n(YD bs) ->Yhfy s bs -> (forall x,YC bs 80 x ->memory t x=memory s x) ->Yhfy t bs.
Proof.
intros B H W spec I;destruct(H spec I)as(h&Slot&Range).
exists h;split;[|exact Range].
unfold Yl in*;rewrite W;[exact Slot|].
pose proof(YewL spec I);unfold YC.
rewrite Yo by(pose proof(w2n_lt(YD bs));lia);lia.
Qed.
Lemma Yhg1 {F}(s:state 64 F)bs specs items:Yhfy s bs ->List.Forall2(YaV s bs)specs items -> (forall q,List.In q specs ->List.In q(block_rows++[YaJ])) ->forall m,List.In m items ->w2n bs+80<=w2n(Yq m) /\w2n(Yq m)+88<=w2n(YD bs).
Proof.
intros H P;induction P as[|q r qs rs B P IH];intros Sub m Im;[contradiction|].
destruct Im as[<-|J].
- destruct(H q(Sub _(or_introl eq_refl)))as(h&Slot&Size).
rewrite(proj2(proj1 B))in Slot;injection Slot as<-;exact Size.
- apply IH;[intros i I;apply Sub;right;exact I|exact J].
Qed.
Theorem Yhg2 {F}(s t:state 64 F)bs buf hp items:w2n bs+80<=w2n(YD bs) ->Yhfy s bs ->Ye7 s bs(YCP buf) ->List.Forall2(YaV s bs)(block_rows++[YaJ])items -> (forall q,List.In q items ->YaD s hp q) -> (forall x,w2n bs<=w2n x ->w2n x+8<=w2n(YD bs) ->memory t x=memory s x) ->Yhfy t bs/\Ye7 t bs(YCP buf).
Proof.
intros B H R Br Ready W;split.
- apply(Yhg0 s t bs B H);intros x C;unfold YC in C;apply W;lia.
- intros h xs Bt Rt q I c k Seg.
assert(Same:forall spec,List.In spec(block_rows++[YaJ]) ->Yl t bs(record_offset spec)=Yl s bs(record_offset spec)).
{ intros spec J;pose proof(YewL spec J).
unfold Yl;apply W;rewrite Yo by(pose proof(w2n_lt(YD bs));lia);lia. }
destruct(YewM s t bs _ xs items Same Bt Br q I)as(m&Im&Addr).
destruct(Yhg1 s bs _ _ H Br(fun _ i=>i)m Im)as(A&C).
assert(E:q=m).
{ rewrite<-(Yrq t h q(YaQ t h q(Rt q I))),<-Addr.
rewrite(Yeyj s t(w2n bs)(YD bs)(Yq m)ltac:(lia)C W).
exact(Yrq s hp m(YaQ s hp m(Ready m Im))). }
subst q;exact(R hp items Br Ready m Im c k Seg).
Qed.
End QcCL.
Module QcCM.
Import Qas QaV Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qc7 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgy Qg4 QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qac Qhf Qan QbY Qab Qau Qfw Qa8 Qat.
Import alignment.
Import QcP QbG Qcq Qhp QhG QcX QlU.
Import alignment.
Import QvQ Qj9.
Theorem Yhg3 input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv b len a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ya3 st bs pl rows n bo arr tx log builder ->w2n YG<=w2n bs ->Ya st(strlit "addr")target ->96<=w2n target ->w2n target+20<=w2n bs ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->YdF(YbC bs pl rows n log bo arr builder tx)tx b len ->YC b len a ->w2n bs<=w2n a ->memory last a=memory st a.
Proof.
intros D start Sys Site U P G Floor Addr Low High Run Time Owned Cell Above.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(Yqn _ _ st last target rv Site(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- change(memory(Yj last)a=memory st a);now rewrite Eq.
- assert(MarkG:Ya3 en bs pl rows n bo arr tx log builder)by(change(Ya3(Yj en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Ms).
destruct(Yd3m en fin bs pl rows n bo arr tx log builder target v Me MarkG Low High Key Mark)as(Fin&Kept).
assert(Gw:Ya3 before bs pl rows n bo arr tx log builder)by(change(Ya3(Yj before)bs pl rows n bo arr tx log builder);rewrite Next;exact Fin).
pose proof(YaP _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
pose proof Gw as(hp&old&fresh&Hp&_&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
destruct(YcvV input ctxt s0 k sys after_block_read before D Sys AtW)as(owner&nib&B&Nib&Nlo);rewrite Bs in B;injection B as<-.
destruct(Bounds _ _ Owned)as(_&_&Top).
pose proof(reached_trans _ _ _ _ _ _ Sys AtW)as Root.
assert(W:memory done_ a=memory before a).
{ apply(YkG before done_ a rv(YJ _ _(proj1 M)_ _ Root));[|exact Read].
apply(initialized_witness_word input ctxt s0 k before done_ hp nib a lower rv D Root Hp Hi ltac:(unfold YC in Cell;lia)Nib ltac:(lia)ltac:(lia)U P Read ltac:(lia)). }
change(memory(Yj last)a=memory st a);rewrite Exit;change(memory done_ a=memory st a);rewrite W.
change(memory(Yj before)a=memory st a);rewrite Next;change(memory fin a=memory st a).
rewrite(Kept b len a Owned Cell);change(memory(Yj en)a=memory st a);now rewrite Entry.
Qed.
End QcCM.
Module QcCN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qcq QcX QT QU Qah QQ Qai QbG QJ Qab Qy0 QN QG Qay QaT Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst.
Local Transparent Yi.
Import lemmas.
Import alignment.
Import QcCF QcCJ QcCK Qc3f Qc9u Qc9x QuB QHL Qgt Qan.
Local Opaque Yi.
Import Qfq QaS Qc30 Qcv Q7d Qee Qaf Qce QaL Qc8 Qbl QcCL QcCM.
Definition Yhg4 {F}(s:state 64 F)bs(buf:word 64):=Yhfy s bs/\exists tx ct lim,w2n buf<=w2n tx/\w2n tx+72<=w2n ct/\Ytu s tx ct lim/\ YaK(w2n lim)(globals s) /\ exists pl rows n bo arr j builder,Ya3 s bs pl rows n bo arr tx j builder.
Theorem Yhg5 log buf tab out input ctxt s0 k sys fin lower bs pl rows n bo arr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YGU sys bs pl rows n bo arr ->YsG sys bs ->Ygf sys bs tab ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) ->FLOOKUP(globals sys)(strlit "bo")=Some(ValWord out) ->w2n out+88<=w2n buf ->w2n(YD bs)<=w2n out ->exists result target,Ya sys(strlit "target")target/\Ypm sys result bs tab log buf/\ Ye7 result bs(YCP buf) /\Yhg4 result bs buf/\Yd68 sys result fin target ret.
Proof.
intros D start Sys U P Time Run Low Bs Prep Init Seed Sp Key L Buf Name OldOut OutKey.
destruct(Yhft input ctxt s0 k sys fin lower bs pl rows n bo arr ret D Sys U P Time Run Low Bs Prep)as(st&last&rv&target&tx&j&builder&Site&Read&Cut&Addr&Order&Lo&Hi&Group&Target&Tx&Prefix& (ct&lim&Code&Gap&Credit) &result&Exit&Next).
destruct Prep as(h&jl&base&b&items&H&_&B&_&_&Bound&_).
rewrite Buf in B;injection B as<-.
unfold Yn in H,Tx;rewrite Tx in H;injection H as<-.
pose proof Seed as(_&_&Bt&Tk).
specialize(Prefix ltac:(lia)).
pose proof(Yhfx sys st bs tab log buf tx Low Seed ltac:(lia)ltac:(lia)ltac:(lia)Prefix)as W.
destruct Prefix as(_&Dom&_&Old).
assert(I:YsG st bs).
{ apply(Yclg sys st bs Init Dom).
intros x A C;apply Old;lia. }
destruct(band_lookup input ctxt s0 k sys st last lower bs pl rows n bo arr tx j builder target rv tab log buf D Sys Site U P Group Sp Addr Lo ltac:(lia)Read ltac:(rewrite Run;exact Time)Target(YyY _ _ _ _ _ _ Seed W) (Yevo st bs _ _ Low I(N.le_refl _))Key L ltac:(lia))as(Keep&Rows).
pose proof(Yd6E input ctxt s0 k sys st last lower bs pl rows n bo arr tx j builder target rv D Sys Site U P Group Sp Addr Lo ltac:(lia)Read ltac:(rewrite Run;exact Time))as G.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yh2 block_lookup_tail st last(w2n lim)rv(YJ _ _(YJ _ _(proj1 M)_ _ Sys)_ _ Site)eq_refl eq_refl eq_refl Credit Read)as Limit.
destruct(YhQG input ctxt s0 k sys st last lower out 24 target tx ct lim rv D Sys Site U P ltac:(rewrite Run;exact Time)Name ltac:(lia)ltac:(lia)Gap Credit Code Addr Read)as(Rlast&_).
{ intros en Visit Frame Input;left.
destruct I as(_&_&Ordered).
destruct(YcRP st bs _ _(block_rows++[YaJ])YaJ ltac:(apply in_or_app;right;left;reflexivity)Ordered)as(br&frontier&_& (Slot&_&Empty) &Top).
destruct Group as(h&os&fs&_&_&_&_&_&Bst&_).
exists bs,br,frontier.
split;[change(FLOOKUP(globals(Yj en))(strlit "bs")=Some(ValWord bs));rewrite Frame;exact Bst|].
change(Yao(Yj en)bs 72 br/\YAM(Yj en)frontier br 20 24 YBh/\w2n frontier<=w2n out).
rewrite Frame;exact(conj Slot(conj Empty(N.le_trans _ _ _ Top OutKey))). }
exists result,target;split;[exact Target|split;[|split;[|split;[|exact Next]]]].
- change(Ypm sys(Yj result)bs tab log buf);rewrite Exit;exact(YIn _ _ _ _ _ _ _ W Keep).
- change(Ye7(Yj result)bs(YCP buf));rewrite Exit;exact Rows.
- change(Yhg4(Yj result)bs buf);rewrite Exit.
split.
{ apply(Yhg0 st(Yj last)bs ltac:(lia) (Yhfz st bs I)).
intros x Cx;exact(Yhg3 input ctxt s0 k sys st last lower bs pl rows n bo arr tx j builder target rv bs 80 x D Sys Site U P Group Sp Addr Lo ltac:(lia)Read ltac:(rewrite Run;exact Time) (or_introl(or_introl(conj eq_refl eq_refl)))Cx(proj1 Cx)). }
exists tx,ct,lim;split;[lia|split;[exact Gap|split;[exact Rlast|split;[exact Limit|]]]].
exists pl,rows,n,bo,arr,j,builder;exact G.
Qed.
End QcCN.
Module QcCO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qah QQ Qai QJ Qab Qy0 QN QG QaT.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst.
Local Transparent Yi.
Import lemmas.
Import alignment.
Import Qc3f Qc9u QuB Qgt.
Local Opaque Yi.
Import Qac QcCN QbSJ Qk7 QTs QdW Qc3g Qb8C Qb8 Qb5C Qt8.
Theorem Yhg6 input ctxt s0 k b sys fin lower bs bo arr pl rows n cell tx log buf tab floor ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO b ->Yx1 Yk7 b sys ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->Y8K sys bo arr pl rows n bs cell ->YsG sys bs ->Ygf sys bs tab ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->system_builder_geometry sys bs tx arr buf floor ->exists result target,Ya sys(strlit "target")target/\Ypm sys result bs tab log buf/\ Ye7 result bs(YCP buf) /\Yhg4 result bs buf/\Yd68 sys result fin target ret.
Proof.
intros D start At Entry Sys U P Time Run Pair Init Seed J Geo.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Cut:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(YezF input ctxt s0 k sys lower D Sys Cut U P)as(b2&first&owner&p&rs&n0&o&a&lo&buf2&hp&At2&First&Same&Which&Low&Bs&Prepared&Front&_).
pose proof(Yfo start b2 b(proj1 M)At2 At)as ->.
destruct Which as[Eq|Later];[subst first|exfalso;exact(YhRx b first sys(path_mapped _ _ _ _ M At)Entry First Later)].
destruct Pair as((B&_) & (idx&h&key&j&hdr&t0&_&_&J0&_&_&_&LogEnd&BA& (Name&_) &_) &_).
rewrite B in Bs;injection Bs as<-.
rewrite J in J0;injection J0 as<-.
destruct Geo as[Buf _ _ Bound _ _ _].
pose proof(YgAX input ctxt s0 k sys lower bs log D Sys Cut U P B J)as Key.
exact(Yhg5 log buf tab bo input ctxt s0 k sys fin lower bs p rs n0 o a ret D Sys U P Time Run Low B Prepared Init Seed Front Key ltac:(lia)Buf Name ltac:(lia)ltac:(lia)).
Qed.
End QcCO.
Module QcCP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QeF QaT Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import QaD Qax.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq Qbe Qak Q6t QPV Qbc Qaj Qac Qec QcU QbL.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQu Qmu Qbb QaYU.
Theorem Yhg7 {F}(s t:state 64 F)owner tab stop buf ret a:mapped s ->Ytu s owner tab stop ->w2n owner+72<=w2n tab ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n owner ->evaluate(getcode,s)=(Some(panSem.Return ret),t) -> (w2n a+8<=w2n buf \/w2n buf+52<=w2n a) -> (w2n a+8<=w2n tab \/w2n tab+(w2n stop-w2n tab)<=w2n a) ->memory t a=memory s a.
Proof.
intros M R Gap Buf Floor Run Outside KeyTab.
destruct(YPZ _(Yb3 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- exact(f_equal(fun pair=>fst pair a)Data).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
pose proof(Ycar _ _ _ _ _ R Before De)as Re.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybc _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfD val(YpH _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(Ycat entry z owner tab stop buf(ValWord key)Me Re Sk Floor Gap Make)as Rz;destruct(YjT entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt owner);lia)Make)as(_&Keep)end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaE(Yec 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&End).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")key)by(unfold u;apply YaT).
change(Ytu u owner tab stop)in Rz;destruct Rz as(Ts&Row).
pose proof(Ycuu u mid code_row "k" owner tab stop key Mu Ts Row Key Write)as Fr.
pose proof(YI _ _ _ _ Write Mu)as Mm.
pose proof(YdD _(Yb3 8)YI0(proj2 code_insert_suffix)_ _ _(proj1 Mm)End)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
rewrite(f_equal(fun pair=>fst pair a)All:memory t a=memory mid a).
rewrite(Fr a KeyTab).
change(memory z a=memory s a);rewrite(Keep a Outside);exact(f_equal(fun pair=>fst pair a)Before).
Qed.
End QcCP.
Module QcCQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QKY.
Import lemmas.
Import SourceSemantics.
Import asm.
Import Parameters.
Import alignment.
Import Base.
Import Qhx QT QU Qc7 QaP Qeg Qbb Qgv QJ Qab Qoz QhS QbV QIy QK9 QKL Qj4 QbL QsC QDU Qao Qw5 Qow Qr0 QDy.
Import QHa ProtectedGlobal QCC.
Import Qj0 LowCells QJK.
Import QKy Quw QLG Qfw Qas QKF QEU QdB QDH QaT Qbs Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Open Scope N_scope.
Theorem Yhg8 {F}(x y:state 64 F)lo floor rv:88<=w2n lo ->YG5 x lo floor x ->evaluate(YeNL,x)=(Some(panSem.Return rv),y) ->exists c q z msg,q=Ybfp/\reached YeNL x q c/\YG5 x lo floor c/\ evaluate(q,c)=(Some(panSem.Return rv),z) /\Yj y=Yj z/\Ya c(strlit "m")msg/\w2n floor<=w2n msg.
Proof.
intros Lo88 I Run.
pose proof(reached_root YeNL x)as At.
assert(Fy:Yj y=Yj y)by reflexivity.
unfold YeNL in At,Run;cbn[Yh guestFn_process_unchecked_system_transaction body]in At,Run.
repeat setup_step x lo floor Lo88.
lazymatch goal with Run:evaluate(?q,?c)=(_,?zz),At:reached _ _ ?q ?c,I:YG5 x lo floor ?c,Fy:Yj y=Yj ?zz,Wm:Ya ?c(strlit "m")?mm|- _=>exists c,q,zz,mm;split;[vm_compute;reflexivity|split;[exact At|split;[exact I|split;[exact Run|split;[exact Fy|split;[exact Wm|lia]]]]]]end.
Qed.
End QcCQ.
Module QcCR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcCL Qc3f Qc9u QT Qaa QQ QJ QjY Qab QN Qay QuB.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst.
Local Transparent Yi.
Import lemmas.
Import alignment.
Local Opaque Yi.
Import QU QcCQ QKY QdV QAw QaS.
Definition Yhg9 {F}(s:state 64 F)bs buf:=forall t:state 64 F,(forall x,w2n bs<=w2n x ->w2n x+8<=w2n(YD bs) ->memory t x=memory s x) ->Yhfy t bs/\Ye7 t bs(YCP buf).
Lemma YhgA {F}(sys ready last:state 64 F)bs tab log buf rv:mapped ready ->88<=w2n bs ->Ygf sys bs tab ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->YaK(w2n buf)(globals ready) ->Ypm sys ready bs tab log buf ->Yhg9 ready bs buf ->evaluate(Yl5,ready)=(Some(panSem.Return rv),last) ->exists c z msg,reached Yl5 ready YhS c/\Ya c(strlit "m")msg/\ evaluate(YhS,c)=(Some(panSem.Return rv),z) /\Yj last=Yj z/\ w2n buf<=w2n msg/\YaK(w2n buf)(globals c) /\Ypm sys c bs tab log buf/\Yhg9 c bs buf.
Proof.
intros M Low Seed L B Floor Prefix Rows Tail.
assert(I:YG5 ready bs buf ready)by(exact(conj M(conj eq_refl(conj(fun a _ _=>eq_refl)Floor)))).
destruct(Yhg8 ready last bs buf rv Low I Tail)as(c&q&z&msg& -> &At& (_&_&Cells&Heap) &Run&Exit&Name&MsgFloor).
rewrite(proj1 actual_system_out_bind)in At,Run.
exists c,z,msg;split;[exact At|split;[exact Name|split;[exact Run|split;[exact Exit|split;[exact MsgFloor|split;[exact Heap|split]]]]]].
- apply(YIn sys ready c bs tab log buf Prefix).
destruct Seed as(_&_&Bt&Tk).
intros x P;pose proof(w2n_lt buf);apply Cells;destruct P as[A|[-> | -> ]];try rewrite Yo by lia;lia.
- intros t W;apply Rows;intros x A C;rewrite(W x A C);apply Cells;lia.
Qed.
End QcCR.
Module QcCS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcCL QcCN Qc3f Qc9u QZ QT Qag QPV QcCP QHG Qaa Qah Qa7 Qcg QQ Qac QJ QjY Qab Qy0 QN QG Qay Qfq QuB.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst.
Local Transparent Yi.
Import lemmas.
Import alignment.
Local Opaque Yi.
Import QcCR Qcv QaS.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem YhgB input ctxt s0 k sys result fin bs tab log buf target ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start body sys ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->Ygf sys bs tab ->Ypm sys result bs tab log buf ->Ye7 result bs(YCP buf) ->Yhg4 result bs buf ->Yd68 sys result fin target ret ->exists ready last,reached body sys Yl5 ready/\evaluate(Yl5,ready)=(Some(panSem.Return ret),last) /\ Yj fin=Yj last/\clock fin=clock last/\ Ypm sys ready bs tab log buf/\YaK(w2n buf)(globals ready) /\Yhg9 ready bs buf.
Proof.
intros D start Sys Bs L B Seed Prefix R0(Headers&tx&ct&lim&Fit&Gap&Row& (hp&H&Bound&Cap) &pl&rows&n&bo&arr&j&builder&Group) (lookup&codefin&cv&At&Code&_& (ready&last&Visit&Eq&Tail&Frame&Clock) &Carry).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
destruct(Ym4 input ctxt s0 k sys _ lookup D Sys At)as(owner&G&Sk).
destruct location_keys_checked as(_&_&CBs&_).
rewrite(proj2(Yai _ _ CBs _ _ _ _(proj1 Ms) (eq_refl:keeps_key(strlit "bs")Ydx body=true)At)),Bs in G;injection G as<-.
destruct(Carry hp H Cap)as(next&New&Sizes&Ts&Dom&_&Cells).
pose proof(proj1(proj2(proj2 Row)))as Size.
pose proof Seed as(_&_&Bt&Tk).
assert(Look:Ytu lookup tx ct lim).
{ apply(Ycaq result lookup tx ct lim Row Ts Dom);unfold Yl.
- apply Cells;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros i Sm;apply Cells;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
assert(Keep:forall a,w2n a+8<=w2n buf -> (w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a) ->memory ready a=memory result a).
{ intros a A Apart.
change(memory(Yj ready)a=memory result a);rewrite Eq;change(memory codefin a=memory result a).
rewrite(Yhg7 lookup codefin tx ct lim(YD bs)cv a(path_mapped _ _ _ _ Ms At)Look Gap Sk ltac:(lia)Code Apart ltac:(left;lia)).
apply Cells;lia. }
exists ready,last;split;[exact Visit|split;[exact Tail|split;[exact Frame|split;[exact Clock|split]]]].
- apply(YIn sys result ready bs tab log buf Prefix).
intros x P;pose proof(w2n_lt hp);apply Keep;destruct P as[A|[-> | -> ]];try rewrite Yo by lia;lia.
- split.
+change(YaK(w2n buf)(globals(Yj ready)));rewrite Eq.
refine(Yh2(Yh guestFn_get_code)lookup codefin(w2n buf)cv(proj1(path_mapped _ _ _ _ Ms At))eq_refl eq_refl eq_refl _ Code).
exists next;split;[exact New|lia].
+intros t Stable.
destruct Group as(h&os&fs&_&_&_&_&_&_&_&Br&_&_&Gr&_).
apply(Yhg2 result t bs buf h os ltac:(lia)Headers R0 Br).
*intros q I;exact(proj1(proj1 Gr q(in_or_app _ _ _(or_introl I)))).
*intros x A C;rewrite(Stable x A C);apply Keep;lia.
Qed.
End QcCS.
Module QcCT.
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
Import QaC Qcb QDm Qas QZ QT QU QfV Qaw QbU QLe Qaa Qah QQ QcU QdV Qnh Qac Qai Qb5C Qbqj QbL Qaf Qbo5 QJ QaV QKv QqK Qfn Qfv QY QN QG QAw Qbs QXB Qb4y Qbqe Qbqg.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
  Theorem YhgC input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->Y8K sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->forall c actual m,reached body sys YhS c ->Ya c(strlit "m")m ->reached body sys YaA actual ->forall x,w2n x+8<=w2n m ->memory actual x=memory c x.
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(Yh3r input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as(call&end_&msg&tx&log&buf&directory&floor&fence&first& (address&AddrFit&LogFit&FZero&FJ&FCap&FSlot&FLeaf&FRoots) &JournalName&TxW&HdMsg&CallSite&Wrap&Frame&Clock&Time&Msg&Front&Order&Floor&ArrBuf&Align&BufFit&G&Warm&C&First&Builder&target&Target&TargetLow&TargetNear&TargetWord&TargetRead).
pose proof(reached_trans _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
intros c actual m Csite Mc Here.
assert(Cs:code sys=Yi)by exact(YJ _ _(proj1 M)_ _ At).
assert(c=call)by exact(Yed7 sys c call Cs Csite CallSite);subst c.
unfold Ya in Mc;rewrite Msg in Mc;injection Mc as<-.
destruct(YJC start call msg lower M Base Full U P Time Msg)as(ptr&Lo&Region&Field).
destruct(Yd25 input ctxt s0 k call msg lower D Full U P Time Msg)as(te&_&Gap&Sized&Link&Zero).
pose proof G as(h&old&fresh&_&_&_&_&_&Bs&_).
pose proof(Yd6U input ctxt s0 k call msg lower bs D Full U P Time Msg Bs)as Inputs.
rewrite<-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in CallSite,Wrap.
destruct(Yff _ _ _ _ _ _ _ _ _ _ CallSite Wrap)as(vs&pc&ls&rt&val&returned&last&Args&Lookup&E&R&Post&Tail&Exit&Cl).
assert(EvalArgs:extra.OPT_MMAP(eval call)[Var Local(strlit "m")]=Some[ValWord msg])by(cbn[extra.OPT_MMAP eval];unfold Ya in Msg;rewrite Msg;reflexivity).
rewrite EvalArgs in Args;injection Args as<-.
pose proof(YpH _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap EvalArgs Lookup R)as Shape.
unfold lookup_code in Lookup;rewrite(proj1 Mw),output_wrapper_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
destruct(YfD val Shape)as(packet& ->).
lazymatch type of R with evaluate(_,?st)=_=>set(wrapper:=st)in*end.
assert(Message:Ya wrapper(strlit "msg")msg)by reflexivity.
set(owns:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
destruct(Yh3t wrapper returned msg ptr packet bs pl rows n bo arr tx log buf cell directory floor fence first owns address(fun _ _ Own=>Own)Mw Message Region Field Lo Warm(YesJ call wrapper bs pl rows n bo arr tx log buf cell directory floor _ eq_refl C) (conj AddrFit(conj LogFit(conj FZero(conj FJ(conj FCap(conj FSlot(conj FLeaf FRoots)))))))R)as(process&mid&frame&top&Preserved&Process&Body&Name&Prefix&Span96&Reservation&Pc&Finish&TxKeep).
pose proof(YQO wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as Fit.
pose proof(Y2Z wrapper process msg bs packet top Inputs Prefix Fit)as Recipients.
assert(Empty:Yhv process msg te).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
split;[exact Sized|split;[exact Gap|]].
split;unfold Yl in*;rewrite Keep;first[assumption|rewrite Yo by(pose proof(w2n_lt packet);lia);lia]. }
pose proof(reached_trans _ _ _ _ _ _ E Process)as Psite.
assert(BodyTime:lower<=clock mid).
{ pose proof(YaP _ _ _ _ Psite)as T;rewrite Run,Body in T;cbn[snd]in T;lia. }
assert(Un:YB QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S0 A E0 B0 Arenas;exact(U p x f args b ls sh C0 S0 A E0 ltac:(lia)Arenas)).
assert(Pn:YA QG.entry_call start(lower+1))by(intros tag x sp fp S0 B0;exact(P tag x sp fp S0 ltac:(lia))).
destruct(Yh3x input ctxt s0 k lower process mid frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence) (Yaj owns packet top)address D Un Pn(fun b len Own=>or_introl Own) (reached_trans _ _ _ _ _ _ At Psite)Name Empty Reservation Recipients Pc Preserved Body BodyTime)as(after&tailfin&_&TailAt&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Below).
assert(actual=after)by(eapply YPc;[exact Cs|eapply reached_trans;[exact Here|apply Yrl]|exact(reached_trans _ _ _ _ _ _ Psite(reached_trans _ _ _ _ _ _ TailAt(Yrl after)))]).
subst actual;intros x End;rewrite(Below x End);exact(table_older_words _ _ _ _ Prefix x ltac:(lia)).
Qed.
End QcCT.
Module QcCU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qah QQ Qai QJ Qab QN QG QaT.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst.
Local Transparent Yi.
Import lemmas.
Import alignment.
Import Qc3f Qc9u Qgt.
Local Opaque Yi.
Import Qac QbSJ QTs QdW Qb8 Qb5C Qt8 QcCO QcCS QcCR QdV QaS QY.
Theorem YhgD input ctxt s0 k b sys fin lower bs bo arr pl rows n cell tx log buf tab floor ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO b ->Yx1 Yk7 b sys ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->Y8K sys bo arr pl rows n bs cell ->YsG sys bs ->Ygf sys bs tab ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->system_builder_geometry sys bs tx arr buf floor ->exists c z msg,reached(Yh guestFn_process_unchecked_system_transaction)sys YhS c/\ Ya c(strlit "m")msg/\evaluate(YhS,c)=(Some(panSem.Return ret),z) /\ w2n buf<=w2n msg/\YaK(w2n buf)(globals c) /\Ypm sys c bs tab log buf/\Yhg9 c bs buf.
Proof.
intros D start At Entry Sys U P Time Run Pair Init Seed J Geo.
destruct(Yhg6 input ctxt s0 k b sys fin lower bs bo arr pl rows n cell tx log buf tab floor ret D At Entry Sys U P Time Run Pair Init Seed J Geo)as(result&target&_&Prefix&R0&Tables&Cont).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Cut:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct Pair as((B&_&PL&Base&Width&_) & (idx&h&key&j&hdr&t0&_&_&J0&_&_&_&LogEnd&BA&_) &_).
rewrite J in J0;injection J0 as<-.
destruct Geo as[_ _ _ Bound _ _ _].
pose proof(YgAX input ctxt s0 k sys lower bs log D Sys Cut U P B J)as Key.
assert(L:w2n log<=w2n buf)by lia.
destruct(YhgB input ctxt s0 k sys result fin bs tab log buf target ret D Sys B Key L Seed Prefix R0 Tables Cont)as(ready&last&Visit&Tail&Frame&Clock&Through&H&Snap).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Sys)Visit)as Mr.
change sourceBase with 2701131776 in Base.
destruct(YhgA sys ready last bs tab log buf ret Mr ltac:(lia)Seed Key L H Through Snap Tail)as(c&z&msg&Path&Name&Route&_&End).
exists c,z,msg;exact(conj(reached_trans _ _ _ _ _ _ Visit Path)(conj Name(conj Route End))).
Qed.
End QcCU.
Module QcCV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qai QJ Qab QN QG QaT.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst.
Local Transparent Yi.
Import lemmas.
Import alignment.
Import Qc3f Qc9u Qgt.
Local Opaque Yi.
Import QTs QdW Qb8 Qb5C Qt8 QcCR QcCT QcCU Q6j Qfv Qaa.
Theorem YhgE after input ctxt s0 k b sys fin lower bs bo arr pl rows n cell tx log buf tab floor ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO b ->Yx1 Yk7 b sys ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->Y8K sys bo arr pl rows n bs cell ->YsG sys bs ->Ygf sys bs tab ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->system_builder_geometry sys bs tx arr buf floor ->w2n cell+8<=w2n bs ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaA after ->Ypm sys after bs tab log buf/\Yhg9 after bs buf.
Proof.
intros D start At Entry Sys U P Time Run Pair Init Seed J Geo Cell Here.
destruct(YhgD input ctxt s0 k b sys fin lower bs bo arr pl rows n cell tx log buf tab floor ret D At Entry Sys U P Time Run Pair Init Seed J Geo)as(c&z&msg&Visit&Name&_&End&_&Prefix&Snap).
destruct(YUY start sys(Yh guestFn_process_unchecked_system_transaction) (evaluate_decls_functions _ guestAst s0 D)eq_refl eq_refl Sys)as(out&Out&Site).
pose proof(YhgC input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret D Out Site U P Time Run Pair Cell c after msg Visit Name Here)as Keep.
destruct Geo as[_ _ Key Bound _ _ _].
destruct Seed as(_&_&Bt&Tk).
split.
- apply(YIn sys c after bs tab log buf Prefix).
intros x P0;pose proof(w2n_lt msg);apply Keep;destruct P0 as[A|[-> | -> ]];try rewrite Yo by lia;lia.
- intros t W;apply Snap;intros x A C;rewrite(W x A C);apply Keep;lia.
Qed.
End QcCV.
Module QcCW.
Import QaJ Qac Q9x QHG Qcc Qah Qaw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qas Qai Qfv QaH Qab QN QT QJ QQ QG Qag Qa7 Qb8 QaD QTs QaE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YhgF args sys log input ctxt s0 k b lower bo arr pl rows n bs cell be:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YaO b ->lower<=clock b ->YbT b bo arr pl rows n bs cell ->FLOOKUP(globals b)(strlit "be")=Some(ValWord be) ->Yx1 args b sys ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->w2n log+YP<=w2n(be+n2w 32)%w.
Proof.
intros D start U P Rb Tb Cat Name.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
destruct(YXZ start b lower M(Yac _ _ _ D)U P Rb Tb)as(before&Rbefore&ToB&BeB&Entry).
pose proof(Yay _ _ _ _ ToB)as Tbb.
destruct(YYg input ctxt s0 k lower D U P before Rbefore ltac:(lia))as(env&hpE&Be&Hp&Room&_&Loc).
rewrite BeB,Be in Name;injection Name as<-.
intros(vs&fn&ls&rt&_&_&Es)Root.
intros J.
assert(Gsys:globals sys=globals b)by(rewrite Es;reflexivity).
rewrite Gsys in J.
destruct location_keys_checked as(_&CJ&_).
rewrite(proj2(Yai _ _ CJ _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key(strlit "journal")Ydx Yo6=true)ToB))in J.
exact(proj1(proj2(proj2(proj2(proj2 Loc))))_ J).
Qed.
End QcCW.
Module QcCX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC QcB7 Qc9v Qc9w Qc3f Qc9u QT QU QZs QacN Q6h QbU Qan Qah QaE Qgo QEa QQ Qa9 QeY Qac Qai QhA Q7e QacC QJ QaV Qab Qdl QY QaQ QN QG QER Qay.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import alignment.
Theorem YhgG input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first outer buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaM dispatch ->reached YaM dispatch YjU warmed ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->let base:=YS bs pl rows n bo arr tx log builder fence first in let owns:=Yaj(band_owns base bs buf)key stop in YaW warmed bs tx msg fence first owns ->Ye0 warmed bs pl rows n bo arr tx log builder msg fence first ->Yem warmed bs tx key ->Yal bs tx ->w2n YG<=w2n bs ->Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->Ygf warmed bs outer ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n buf ->w2n buf<=w2n tx ->evaluate(YjU,warmed)=(None,fin) ->exists post last,reached YjU warmed Ype post/\evaluate(Ype,post)=(None,last) /\Yj fin=Yj last/\YaW post bs tx msg fence first owns/\Ypm warmed post bs outer log buf.
Proof.
intros D start Sys Active At U P Time base owns G(Ix&Oh)Mode Order Floor K Al Gap Seed Low Bound EndBuf Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Active At)))as Mw.
pose proof(reached_root YjU warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YBz _ _ _ _ _ _ _ _ _ Self Run)as(vs&b&ls&sh&val&ef&last&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>pose proof(Yd81 input ctxt s0 k sys dispatch ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns(fun b n O=>or_introl(or_introl O))D Sys Active(reached_trans _ _ _ _ _ _ At Entry)U P Time G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (YsX key stop(band_owns base bs buf)Al Gap)Call)as(End&Keep)end.
lazymatch type of Call with evaluate(_,?st)=_=>set(ex:=st)in*end.
pose proof(reached_trans _ _ _ _ _ _ Active(reached_trans _ _ _ _ _ _ At Entry))as V.
assert(Te:lower<=clock ef).
{ pose proof(YaP _ _ _ _ V)as T;rewrite Call in T;cbn[snd]in T;lia. }
pose proof(Yi1 warmed ex bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
assert(Pre:band_state warmed bs tx msg fence first base outer log buf ex).
{ split;[apply YAs;exact(YB8 ex bs tx msg fence first owns _(fun b n O=>or_introl O)G)|intros x _;reflexivity]. }
pose proof(Yhe9 input ctxt s0 k sys ex ef val lower warmed base outer buf bs pl rows n bo arr tx log builder msg fence first key D Sys V U P Te Floor Low ltac:(lia)Seed ltac:(lia)EndBuf Pre(proj1 I)(proj1(proj2 I))(proj2(proj2 I))Order eq_refl(YB4 warmed ex bs tx key Mode eq_refl eq_refl eq_refl)Call)as Kept.
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[exact End|exact(proj2 Kept)]]]].
Qed.
End QcCX.
Module QcCY.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import Qbc Qc3f Qc9u QZ Qca QacK Q2s Qac2 QacM Qaa Qao QQ QWM Qac Qai QhA Qaf QacC QJ QbD Qdu Qdl QcZ QY QN QG Qay Qae.
Open Scope N_scope.
Local Opaque evaluate.
Import SourceSemantics.
Import asm.
Import panLang.
Import Parameters.
Import SourceSemantics Parameters.
Import asm.
Import panLang.
Local Opaque Yi guestAst.
Lemma YhgH {F}(s:state 64 F)bs tx msg fence first owns outer log buf a:YaW s bs tx msg fence first owns ->Ygf s bs outer ->w2n(YD bs)<=w2n buf ->w2n buf<=w2n tx ->YhcB bs outer log buf a ->forall hp,Yn s hp ->w2n a+8<=w2n hp/\forall off,List.In off[104;112;120;168] ->a<>(msg+n2w off)%w.
Proof.
intros(h&os&fs&ws&H&_&_&B&T&Fm&M&Top&_) (_&_&Bt&Tk)L U W hp P.
unfold Yn in H,P;rewrite H in P;injection P as<-.
pose proof(w2n_lt h).
assert(Fit:w2n a+8<=w2n tx)by(destruct W as[C|[-> | -> ]];try rewrite Yo by lia;lia).
split;[lia|intros off I Eq;apply(f_equal w2n)in Eq].
assert(off<=168)by(destruct I as[<-|[<-|[<-|[<-|[]]]]];lia).
rewrite Yo in Eq by lia;lia.
Qed.
Theorem YhgI {F}(en s t:state 64 F)child bs tx msg fence first owns outer log buf:mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yd9 child ->YH child ->Yl en child 112=Word msg ->reached YaM en Ype s ->owns fence(w2n first-w2n fence) ->YaW s bs tx msg fence first owns ->evaluate(Ype,s)=(None,t) ->Ygf s bs outer ->w2n(YD bs)<=w2n buf ->w2n buf<=w2n tx ->Ypm s t bs outer log buf.
Proof.
intros M Ev Cells Fr Link At Reg G Run;pose proof G as(hp&old&fresh&warm&Ptr&Al&Hi&_).
intros Seed Low High a W.
destruct(YhgH s bs tx msg fence first owns outer log buf a G Seed Low High W hp Ptr)as(Fit&Away).
assert(Below:forall i,i<=192 ->a<>(child+n2w i)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia. }
exact(delegated_result_away en child msg a(memory s a)M Ev Cells Link Away Below s _ t At eq_refl Run Logic.I).
Qed.
Theorem YhgJ {F}(start en s t:state 64 F)lower child bs tx msg fence first owns rv outer log buf:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YaM en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yd9 child ->YH child ->Yl en child 112=Word msg ->reached YaM en Yf1 s ->owns fence(w2n first-w2n fence) ->YaW s bs tx msg fence first owns ->evaluate(Yf1,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Ygf s bs outer ->w2n(YD bs)<=w2n buf ->w2n buf<=w2n tx ->Ypm s t bs outer log buf.
Proof.
intros M B U P Root Ev Cells Fr Link At Reg G Run Time.
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof G as(hp&old&fresh&warm&Ptr&Al&Hi&_).
intros Seed Low High a W.
destruct(YhgH s bs tx msg fence first owns outer log buf a G Seed Low High W hp Ptr)as(Fit&Away).
assert(Below:forall i,i<=192 ->a<>(child+n2w i)%w)by(intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia).
assert(Kept:Yej Yf1 s(Ynp a(memory s a))Yf1).
{ refine(YzC _ _ _(Yx2 a(memory s a))Y3t _ _ _ _ dispatch_final_check).
- intros p H u o z Visit Val E Good;unfold Y3t in H;apply Bool.orb_true_iff in H as[Pure|Direct].
+exact(Yx2 _ _ _ _(YdD _(@YhH _)p Pure u z o(YJ _ _(proj1 Me)_ _(reached_trans _ _ _ _ _ _ At Visit))E)Val).
+destruct p;try discriminate Direct;unfold Ynp in*;rewrite(Yd6l en u z child msg a _ _ o Me Ev Cells Link Away Below(reached_trans _ _ _ _ _ _ At Visit)Direct E);exact Val.
- intros site f args Name Here;apply bool_decide_spec in Name;subst f;apply(bitmap_keeps_heap_word start s lower a M B U P(reached_trans _ _ _ _ _ _ Root At));[now rewrite Run|change(w2n hp<=scratchStart)in Hi;lia|exact Here]. }
exact(Kept s _ t(reached_root _ _)eq_refl Run Logic.I).
Qed.
End QcCY.
Module QcCZ.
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
Import QaD Qc3f Qbl QZ QT QU QZs Qaa QaL QQ Qab Qdl Qbk QsM Qb8c Qbi QaQ QN Qat Qau QaT Qc2 QiF QbC Q5x.
Open Scope N_scope.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Local Opaque evaluate Yi guestAst.
Lemma YhgK {F}(s t:state 64 F)bs tx msg fence first addr key value ret tab owns:mapped s ->Y7 s bs tx msg fence first owns ->Yl s msg 152=Word addr ->Ya s(strlit "t")addr ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->Ygf s bs tab ->Yl t tab 56=Yl s tab 56.
Proof.
intros M(hp&old&fresh&warm&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Slot ArgD Key Val Run(Outer&_&Bt&Tk).
destruct(Ybq s msg _ _(Build_record_table 152 20 24 4)Warm(or_introl eq_refl))as(pre&r&post&WarmEq& ((_&Dptr) &_)).
change(Yl s msg 152=Word(Yq r))in Dptr;rewrite Slot in Dptr;injection Dptr as ->.
assert(Iw:List.In r warm)by(rewrite WarmEq;apply in_elt).
assert(It:List.In r((old++fresh)++warm))by(apply in_or_app;now right).
pose proof(Yla s t hp r key value ret(proj1(proj1 Gr r It))H Max M ArgD Key Val Run)as Keep.
destruct(List.Forall2_app_inv_l _ _ Block)as(prefix&tail&Pre&Last&Eold).
destruct(Ybq s bs block_rows prefix(Build_record_table 32 20 24 32)Pre ltac:(right;right;right;left;reflexivity))as(l&q&u&Eq0& ((_&Qs) &_)).
change(Yl s bs 32=Word(Yq q))in Qs.
assert(Addr:Yq q=tab)by congruence.
assert(Iq:List.In q(old++fresh))by(apply in_or_app;left;rewrite Eold;apply in_or_app;left;rewrite Eq0;apply in_elt).
assert(Im:List.In q((old++fresh)++warm))by(apply in_or_app;now left).
assert(Ne:Yq r<>Yq q)by(intro Bad;exact(Yf0a(old++fresh)warm q r ND Iq Iw(eq_sym Bad))).
pose proof(proj2 Gr r q It Im Ne)as Peer.
destruct(proj1(proj1 Gr q Im))as(Base&_&Str&Rep).
assert(Seg:YV q tab 88)by(left;auto).
destruct(YcI s hp _ _ _ _ Rep Base Str tab 88 Seg)as(Low&Size&End).
exact(Keep tab 88(tab+n2w 56)%w Low Size End(proj1(YfK _ _)Peer tab 88 Seg)ltac:(unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia)).
Qed.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import SourceSemantics.
Local Opaque guestAst.
Import alignment.
Import lemmas.
Import asm.
Import panLang.
Local Opaque guestAst Yi evaluate.
Definition warm_mark_args:list(exp 64):=[YgZ 168;Var Local(strlit "addr");Const(n2w 1)].
Definition warm_mark:=Call(Some(None,None))(strlit "htab_set")warm_mark_args.
Theorem YhgL {F}(s t:state 64 F)child tab key bs tx msg fence first owns outer:mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yao s child 168 tab ->Yl s msg 152=Word tab ->YaW s bs tx msg fence first owns ->evaluate(delegated_warm,s)=(None,t) ->Ygf s bs outer ->Yl t outer 56=Yl s outer 56.
Proof.
intros M K Ev(D&Slot)MsgSlot G Run Seed.
destruct(Ydi s t None _ _ Run)as(b&ls&sh&ret&z& (vs&Args&Look&_) &Call&Outer&Names).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
change(evaluate(Seq warm_mark(panLang.Return(Const(n2w 0))),entry)=(Some(panSem.Return ret),z))in Call;destruct(YaE warm_mark _ entry z ret eq_refl Call)as(mid&Write&End).
assert(EndFrame:Yj z=Yj mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Ydi entry mid None _ _ Write)as(pc&l&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval entry)[YgZ 168;Var Local(strlit "addr");Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(Ye4 entry child 168 tab Ev D Slot)in Read.
change(eval entry(Var Local(strlit "addr")))with(Some(ValWord key))in Read;injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code entry)with(code s)in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(YM8:=st)in*end.
change(Yl(Yj t)outer 56=Yl s outer 56);rewrite Outer,EndFrame,Inner.
exact(YhgK YM8 fin bs tx msg fence first tab key(n2w 1)rv outer owns M(YAs YM8 _ _ _ _ _ _ G)MsgSlot eq_refl eq_refl eq_refl SetCall Seed).
Qed.
End QcCZ.
Module QcCa.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaC Qcw Qc9x QcCZ Qc3f Qc9u QZ QT QU QZs QakN QxD Qac3 QakL Qaa Qao Qgo QaL QEa Qyl QQ QDg QeY Qac Qaij QacD QaZ Q7e QJ Qab Qhj Qdl Qbk QaK QN Qat QER Qay Qae Qaci.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import SourceSemantics.
Local Opaque guestAst.
Import alignment.
Import lemmas.
Import asm.
Import panLang.
Local Opaque guestAst Yi evaluate.
Lemma guard_word {F}(s:state 64 F)bs outer log buf child:Ygf s bs outer ->w2n(YD bs)+64<=w2n log ->w2n buf<=scratchStart ->w2n log<=w2n buf ->YH child ->forall x,YhcB bs outer log buf x ->x<>(child+n2w 64)%w/\x<>(child+n2w 184)%w.
Proof.
intros(_&_&Bt&Tk)L B Lb(Lo&Hi&_)x W.
change scratchEnd with 2965299200 in Hi.
assert(Fit:w2n x+8<=scratchStart).
{ destruct W as[C|[-> | -> ]];try rewrite Yo by(pose proof(w2n_lt buf);lia);lia. }
split;intros E;rewrite E,Yo in Fit by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem YhgM {F}(copied last:state 64 F)child tab key bs pl rows n bo arr tx log builder msg fence first owns outer buf:mapped copied ->YH child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->Yao copied child 168 tab ->Yl copied msg 152=Word tab ->YaW copied bs tx msg fence first owns -> (forall base len,YS bs pl rows n bo arr tx log builder fence first base len ->owns base len) ->Ye0 copied bs pl rows n bo arr tx log builder msg fence first ->Yem copied bs tx key ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 -> (forall a,YcM key 20 a ->exists b len,owns b len/\YC b len a) ->Ygf copied bs outer ->w2n(YD bs)+64<=w2n log ->128<=w2n buf ->w2n log<=w2n buf ->w2n buf<=scratchStart ->owns(YD bs)(Ydl(YD bs)(YCP buf)) ->evaluate(Yld,copied)=(None,last) ->exists warmed fin,reached Yld copied YjU warmed/\evaluate(YjU,warmed)=(None,fin) /\Yj last=Yj fin/\ Ya warmed(strlit "daddr")key/\(Ye0 warmed bs pl rows n bo arr tx log builder msg fence first/\Yem warmed bs tx key) /\YaW warmed bs tx msg fence first owns/\Ypm copied warmed bs outer log buf.
Proof.
intros M Fr K Ev Slot Msg G Cover I0 Mode Bs Tx Reg Fit Query Seed Gap B Lb Bh Band Run;pose proof(reached_root Yld copied)as At.
rewrite(proj1 cold_access_shape)in At,Run.
destruct(YBz _ _ _ _ _ _ _ _ _ At Run)as(vs&b&ls&rt&val&z&fin&Args&Look&_&Test&_&Site&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "is_warm_address")=Some([(strlit "addr",One)],(Yh guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Test with evaluate(_,?c)=_=>pose proof(Yd6o c z _(proj1 M)Test)as Data end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in*end.
pose proof(path_mapped _ _ _ _ M Site)as Mm.
pose proof(f_equal fst Data:memory mid=memory copied)as Mem;pose proof(f_equal snd Data:globals mid=globals copied)as Gl.
pose proof(evaluate_invariants _ _ _ _ Test)as(Dom&_&Byte&_).
pose proof(lookup_handles_data copied mid bs pl rows n bo arr tx log builder msg fence first I0 Data Dom Byte)as Im.
pose proof(YB4 copied mid bs tx key Mode Data Dom Byte)as Km0.
assert(Km:Ya mid(strlit "daddr")key)by(unfold mid,YE9,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
assert(Sm:Yao mid child 168 tab)by(split;[rewrite(Dom:memaddrs mid=memaddrs copied);exact(proj1 Slot)|unfold Yl;rewrite Mem;exact(proj2 Slot)]).
assert(Vm:Yl mid msg 152=Word tab)by(unfold Yl;rewrite Mem;exact Msg).
assert(Em:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord child))by(now rewrite Gl).
pose proof G as(h&o&f&w&Ptr&Al&Hi&_).
assert(Gm:YaW mid bs tx msg fence first owns).
{ refine(YIF copied mid bs tx msg fence first owns h h G Ptr _ Al(conj(N.le_refl _)Hi) (f_equal(fun g=>FLOOKUP g(strlit "bs"))Gl) (f_equal(fun g=>FLOOKUP g(strlit "ts"))Gl)Dom Byte _).
- unfold Yn;now rewrite Gl.
- intros;now rewrite Mem. }
rewrite(proj2 cold_access_shape)in Site,Tail;destruct(Ya2 _ _ _ _ Tail)as(warmed&Branch&End).
exists warmed,fin;split;[eapply reached_child;[exact Site|apply seq_right_run;exact Branch]|split;[exact End|split;[reflexivity|]]].
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;destruct(eval mid warm_test)as[[[flag]| |]|]eqn:V;try discriminate Branch.
destruct(negb _)in Branch.
- destruct(Yd79 mid warmed child 100 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Branch)as(Gw&Nm&_).
split;[unfold Ya;rewrite Nm;exact Km|split;[exact(Yddf mid warmed child 100 bs pl rows n bo arr tx log builder msg fence first key Mm Fr Em Im Km0 Branch)|split;[exact Gw|]]].
intros x W;destruct(guard_word copied bs outer log buf child Seed Gap Bh Lb Fr x W)as(X&Y).
destruct(returning_delegation_fee mid warmed child 100 Mm Em Branch)as(_&_&Paid);now rewrite(Paid x X Y),Mem.
- destruct(Ya2 _ _ _ _ Branch)as(paid&Fee&Warm).
destruct(Yd79 mid paid child 3000 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Fee)as(Gp&Np&GpGl&Sp&Vp).
assert(Kp:Ya paid(strlit "daddr")key)by(unfold Ya;rewrite Np;exact Km).
destruct(Yd8J paid warmed child tab key bs tx msg fence first owns(YI _ _ _ _ Fee Mm)Kp ltac:(now rewrite GpGl)Sp Vp Gp Bs Tx Reg Fit Query Warm)as(Nw&Gw&Keep).
split;[unfold Ya;rewrite Nw;exact Kp|split;[|split;[exact Gw|]]].
{ destruct(Yddf mid paid child 3000 bs pl rows n bo arr tx log builder msg fence first key Mm Fr Em Im Km0 Fee)as(Ip&Mp).
exact(Yddi paid warmed child tab key bs pl rows n bo arr tx log builder msg fence first(YI _ _ _ _ Fee Mm)Kp ltac:(now rewrite GpGl)Sp Vp Ip Mp(Ycy2 warmed bs pl rows n bo arr tx log builder msg fence first(YB8 warmed bs tx msg fence first owns _ Cover Gw))Warm). }
assert(Ep:FLOOKUP(globals paid)(strlit "ev")=Some(ValWord child))by(now rewrite GpGl).
assert(Bp:Ypm copied paid bs outer log buf).
{ intros x W;destruct(guard_word copied bs outer log buf child Seed Gap Bh Lb Fr x W)as(X&Y).
destruct(returning_delegation_fee mid paid child 3000 Mm Em Fee)as(_&_&Paid);now rewrite(Paid x X Y),Mem. }
apply(YIn copied paid warmed bs outer log buf Bp).
pose proof(YhgL paid warmed child tab key bs tx msg fence first owns outer(YI _ _ _ _ Fee Mm)Kp Ep Sp Vp Gp Warm(YyY _ _ _ _ _ _ Seed Bp))as Peer.
intros x[W|[-> | -> ]].
+apply Keep;left;exists(YD bs),(Ydl(YD bs)(YCP buf)).
split;[exact Band|unfold YC,Ydl;pose proof(YhcD buf B);lia].
+apply Keep;left;exists bs,80;split;[exact Bs|].
destruct Seed as(_&_&Bt&Tk);unfold YC;rewrite Yo by(pose proof(w2n_lt buf);lia);lia.
+exact Peer.
Qed.
End QcCa.
Module QcCb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC Qc9x QcCX QcCY QcCa Qc9v Qc3f Qc9u QZ QT Qca QakK Qmm QacN QacK Q2s Qaw QbU QacH QacM Qan Qao Qbj Qah QaE QaL QQ Qa9 QeY Qac Qai Qbm Qlh QhA Q7e QJ QaV Qab Qdl QMu QY QN QG Qay Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import alignment.
Theorem YhgN input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first outer buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaM en ->reached YaM en YfL gate ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yd9 child ->Yl en child 112=Word msg ->Ydu gate child msg ->YH child ->let base:=YS bs pl rows n bo arr tx log builder fence first in let band:=band_owns base bs buf in YaW gate bs tx msg fence first band ->Ye0 gate bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->Ygf gate bs outer ->w2n(YD bs)+64<=w2n log ->128<=w2n buf ->w2n log+YP<=w2n buf ->w2n buf<=w2n tx ->evaluate(YfL,gate)=(YdN false rv,ended) ->YaW ended bs tx msg fence first band/\Ypm gate ended bs outer log buf.
Proof.
intros D start Sys Entry Guard U P Time Ev0 Cells Link Handle Fr base band G Ig Order Floor Seed Low Big Bound High Run.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Ms(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Entry Guard)))as M.
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ Ms Root)as Me.
assert(Reg:band fence(w2n first-w2n fence))by(left;right;auto).
assert(Tm:lower<=clock ended)by(pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ Entry Guard))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Finish:forall u,reached YaM en Yf1 u ->evaluate(Yf1,u)=(Some(panSem.Return rv),ended) ->YaW u bs tx msg fence first band ->Ypm gate u bs outer log buf ->YaW ended bs tx msg fence first band/\Ypm gate ended bs outer log buf).
{ intros u V E Gu Bu;split.
- exact(Yd7Q start en u ended lower child bs tx msg fence first band rv Ms(Yac _ _ _ D)U P Root Ev0 Cells Fr Link V Reg Gu E Tm).
- apply(YIn gate u ended bs outer log buf Bu).
exact(YhgJ start en u ended lower child bs tx msg fence first band rv outer log buf Ms(Yac _ _ _ D)U P Root Ev0 Cells Fr Link V Reg Gu E Tm(YyY _ _ _ _ _ _ Seed Bu)ltac:(lia)High). }
destruct(YIv gate ended false rv bs tx msg fence first band M G Run)as[Skip|(end_arm&key&stop&copied&last&At&Tail&Exit&Key& (Al&Gap&Obs) &Gc&Same)].
{ destruct Skip as(_&Next&End);exact(Finish gate(reached_trans _ _ _ _ _ _ Guard Next)End G(fun _ _=>eq_refl)). }
pose proof(path_mapped _ _ _ _ M At)as Mc.
set(owns:=Yaj band key stop).
assert(Cover:forall b n,base b n ->owns b n)by(intros;left;now left).
destruct(Ydde gate copied bs pl rows n bo arr tx log builder msg fence first key stop Ig(YB8 copied bs tx msg fence first owns base Cover Gc)Obs Al Gap ltac:(now rewrite(proj2 Mc),(proj2 M))(Qbj.reached_byte_order _ _ _ _ At))as(Ic&Mode).
pose proof Obs as(Ptr&_&Keep).
assert(Bc:Ypm gate copied bs outer log buf).
{ intros x W;apply Keep;left;exact(proj1(YhgH gate bs tx msg fence first band outer log buf x G Seed ltac:(lia)High W key Ptr)). }
pose proof(YyY _ _ _ _ _ _ Seed Bc)as Sc.
destruct(YMt gate copied child bs tx msg fence first band key stop Fr G Handle Obs)as(tab&Ec&Slot&Msg).
assert(Sl:Yao copied child 168 tab)by(split;[apply(Ycn copied child 168 Mc Fr);[lia|reflexivity]|exact Slot]).
pose proof G as(h&_&_&_&H&_&Hi&_&T&Fm&Fst&Top&_).
change(w2n Yy)with scratchStart in Hi.
destruct(YhgM copied last child tab key bs pl rows n bo arr tx log builder msg fence first owns outer buf Mc Fr Key Ec Sl Msg Gc Cover Ic Mode ltac:(apply Cover;left;left;left;auto)ltac:(apply Cover;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (YsX key stop band Al Gap)Sc Low Big ltac:(lia)ltac:(lia)ltac:(left;right;auto)Tail)as(warmed&fin&W&End&Back&Kw& (Iw&Mw) &Gw&Bw).
pose proof(reached_trans _ _ _ _ _ _ At W)as Path.
destruct(YhgG input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first outer buf D Sys Entry(reached_trans _ _ _ _ _ _ Guard Path)U P Time Gw Iw Mw Order Floor Kw Al Gap(YyY _ _ _ _ _ _ Sc Bw)Low Bound High End)as(post&z&Stores&Done&Eq&Gz&Bp).
pose proof(reached_trans _ _ _ _ _ _ Guard(reached_trans _ _ _ _ _ _ Path Stores))as Pub.
pose proof(YyY _ _ _ _ _ _(YyY _ _ _ _ _ _ Sc Bw)Bp)as Sp.
pose proof(Yd7N en post z child bs tx msg fence first owns Me Ev0 Cells Fr Link Pub(or_introl Reg)Gz Done)as Gend.
pose proof(YhgI en post z child bs tx msg fence first owns outer log buf Me Ev0 Cells Fr Link Pub(or_introl Reg)Gz Done Sp ltac:(lia)High)as Bz.
destruct Same as(Next&EndArm).
assert(Fz:Yj end_arm=Yj z)by(now rewrite Exit,Back,Eq).
apply(Finish end_arm(reached_trans _ _ _ _ _ _ Guard Next)EndArm).
- change(YaW(Yj end_arm)bs tx msg fence first band);rewrite Fz.
exact(YB8 z bs tx msg fence first owns band(fun b l O=>or_introl O)Gend).
- change(Ypm gate(Yj end_arm)bs outer log buf);rewrite Fz.
exact(YIn _ _ _ _ _ _ _ Bc(YIn _ _ _ _ _ _ _ Bw(YIn _ _ _ _ _ _ _ Bp Bz))).
Qed.
End QcCb.
Module QcCc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbWs Qb8 QT QtD Qa9 Qai Qaf Qbo5 QJ Qeh Qab Qdl Qfv QY QN QG Qay QXB.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem YhgO input ctxt s0 k b sys fin lower rv after bs0 tx0 msg0 fence0 first0 owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO b ->reached YaO b body sys ->Yj sys=Yj b ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->reached body sys YaA after ->YaW after bs0 tx0 msg0 fence0 first0 owns ->Yal bs0 tx0/\Ygb after tx0(YD bs0) /\Yb2 after bs0 tx0.
Proof.
intros D start At Entry Frame U P Ord SysRun After G0.
pose proof(evaluate_clock _ _ _ _ SysRun)as Clock.
destruct(YgMK input ctxt s0 k b sys lower D At Entry Frame ltac:(lia)U P)as(bo&arr&pl&rows&n&bs&Input&Journal&Rows).
destruct(Rows fin rv SysRun Ord)as(en&last&child&m&te&before&returned&out&tx&log&builder&operand&InitialGas&Credit&Target&CodeAtOpen&Test&Site&Run& (Ch&Name) &Layout&Packet&Link&Empty& (Order&Floor) &Block& (fence&first&G&Ix&hp&other&Hp&Linked&Links& (a&z&Both&LA&LB) &Sa&Sb) & (Inputs&Handle) &Inc).
pose proof(reached_trans _ _ _ _ _ _ At Entry)as Sys.
pose proof(YJ _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Sys)as C.
assert(en=after)by(eapply YPc;[exact C|eapply reached_trans;[exact Site|apply Yrl]|eapply reached_trans;[exact After|apply Yrl]]).
subst en.
destruct Block as(_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct G0 as(_&_&_&_&_&_&_&_&_&_&_&_&Bs0&Ts0&_).
rewrite Bs in Bs0;injection Bs0 as<-.
rewrite Ts in Ts0;injection Ts0 as<-.
destruct Ix as((_&Cache&Idx) &_);exact(conj Order(conj Cache Idx)).
Qed.
End QcCc.
Module QcCd.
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
Import QaC Qcb QDm Qas QZ QT QU QfV Qaw QbU QLe Qaa Qah QQ QcU Qnh Qac Qai Qb5C Qbqj QbL Qaf Qbo5 QJ QaV QKv QqK Qfn Qfv QY QN QG QAw Qbs QXB Qb4y Qbqe Qbqg.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
  Import Qt8 QfG Qmm Qayv QaD Q0r Qc4 Qc64 QdJ Qw1 Qat.
Theorem YhgP input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->Y8K sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->forall actual,reached body sys YaA actual ->exists frame msg te tx log buf fence first floor,Ya actual(strlit "msg")msg/\opened_child_layout actual frame/\Yl actual frame 112=panSem.Word msg/\ Yhv actual msg te/\Ydu actual frame msg/\Ygt actual msg bs/\ Yc8 actual bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ Yb8 actual tx/\system_builder_geometry sys bs tx arr buf floor/\ FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log).
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(Yh3r input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as(call&end_&msg&tx&log&buf&directory&floor&fence&first& (address&AddrFit&LogFit&FZero&FJ&FCap&FSlot&FLeaf&FRoots) &JournalName&TxW&HdMsg&CallSite&Wrap&Frame&Clock&Time&Msg&Front&Order&Floor&ArrBuf&Align&BufFit&G&Warm&C&First&Builder&target&Target&TargetLow&TargetNear&TargetWord&TargetRead).
pose proof(reached_trans _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
intros actual Here.
assert(Cs:code sys=Yi)by exact(YJ _ _(proj1 M)_ _ At).
destruct(YJC start call msg lower M Base Full U P Time Msg)as(ptr&Lo&Region&Field).
destruct(Yd25 input ctxt s0 k call msg lower D Full U P Time Msg)as(te&_&Gap&Sized&Link&Zero).
pose proof G as(h&old&fresh&_&_&_&_&_&Bs&_).
pose proof(Yd6U input ctxt s0 k call msg lower bs D Full U P Time Msg Bs)as Inputs.
rewrite<-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in CallSite,Wrap.
destruct(Yff _ _ _ _ _ _ _ _ _ _ CallSite Wrap)as(vs&pc&ls&rt&val&returned&last&Args&Lookup&E&R&Post&Tail&Exit&Cl).
assert(EvalArgs:extra.OPT_MMAP(eval call)[Var Local(strlit "m")]=Some[ValWord msg])by(cbn[extra.OPT_MMAP eval];unfold Ya in Msg;rewrite Msg;reflexivity).
rewrite EvalArgs in Args;injection Args as<-.
pose proof(YpH _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap EvalArgs Lookup R)as Shape.
unfold lookup_code in Lookup;rewrite(proj1 Mw),output_wrapper_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
destruct(YfD val Shape)as(packet& ->).
lazymatch type of R with evaluate(_,?st)=_=>set(wrapper:=st)in*end.
assert(Message:Ya wrapper(strlit "msg")msg)by reflexivity.
set(owns:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
destruct(Yh3t wrapper returned msg ptr packet bs pl rows n bo arr tx log buf cell directory floor fence first owns address(fun _ _ Own=>Own)Mw Message Region Field Lo Warm(YesJ call wrapper bs pl rows n bo arr tx log buf cell directory floor _ eq_refl C) (conj AddrFit(conj LogFit(conj FZero(conj FJ(conj FCap(conj FSlot(conj FLeaf FRoots)))))))R)as(process&mid&frame&top&Preserved&Process&Body&Name&Prefix&Span96&Reservation&Pc&Finish&TxKeep).
pose proof(YQO wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as Fit.
pose proof(Y2Z wrapper process msg bs packet top Inputs Prefix Fit)as Recipients.
assert(Empty:Yhv process msg te).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
split;[exact Sized|split;[exact Gap|]].
split;unfold Yl in*;rewrite Keep;first[assumption|rewrite Yo by(pose proof(w2n_lt packet);lia);lia]. }
pose proof(reached_trans _ _ _ _ _ _ E Process)as Psite.
assert(BodyTime:lower<=clock mid).
{ pose proof(YaP _ _ _ _ Psite)as T;rewrite Run,Body in T;cbn[snd]in T;lia. }
assert(Un:YB QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S0 A E0 B0 Arenas;exact(U p x f args b ls sh C0 S0 A E0 ltac:(lia)Arenas)).
assert(Pn:YA QG.entry_call start(lower+1))by(intros tag x sp fp S0 B0;exact(P tag x sp fp S0 ltac:(lia))).
destruct(Yh3x input ctxt s0 k lower process mid frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence) (Yaj owns packet top)address D Un Pn(fun b len Own=>or_introl Own) (reached_trans _ _ _ _ _ _ At Psite)Name Empty Reservation Recipients Pc Preserved Body BodyTime)as(after&tailfin&_&TailAt&_&_&_&_&NameA&Layout&_&LinkOpened&EnvOpened&HandleOpened&RecipientOpened&_&Owned&_&_&_&Below).
assert(actual=after)by(eapply YPc;[exact Cs|eapply reached_trans;[exact Here|apply Yrl]|exact(reached_trans _ _ _ _ _ _ Psite(reached_trans _ _ _ _ _ _ TailAt(Yrl after)))]).
subst actual.
exists frame,msg,te,tx,log,buf,fence,first,floor.
split;[exact NameA|split;[exact Layout|split;[exact LinkOpened|split;[exact EnvOpened|split;[exact HandleOpened|split;[exact RecipientOpened|]]]]]].
pose proof Owned as(hp&os&fs&ws&HOpened&AlOpened&Max&BT&TF&FM&MF&FH&B0Opened&Ts&_).
split.
- destruct Owned as(hO&oO&fO&wO&Hs&AOpened&Cap&Sh&Tx&Fm&Mf&Fh&Bs0&Ts0Opened&Bl&Tr&Wa& (Each&Aside) &ND&Bounds).
exists hO,oO,fO,wO;split;[exact Hs|split;[exact AOpened|split;[exact Cap|split;[exact Sh|split;[exact Tx|split;[exact Fm|split;[exact Mf|split;[exact Fh|split;[exact Bs0|split;[exact Ts0Opened|split;[exact Bl|split;[exact Tr|split;[exact Wa|]]]]]]]]]]]]].
split;[split;[|exact Aside]|split;[exact ND|intros;apply Bounds;now left]].
intros qO IO;destruct(Each qO IO)as(Rdy&Apart);split;[assumption|].
intros bO lenO dO n0 OOpened Seg;exact(Apart bO lenO dO n0(or_introl OOpened)Seg).
- split;[|exact(conj Builder JournalName)].
rewrite YGw in Run,At.
destruct(YaE Qc4.fresh_tx_call YeWI sys fin rv eq_refl Run)as(mO&FreshO&_).
assert(VisitOpened:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ eapply reached_child;[exact At|apply seq_left_run]. }
destruct(YeWH start sys mO M Base VisitOpened FreshO)as(tx0&Ts0Opened&FieldsO).
destruct ts_checks as(_&_&_&_&_&_&Mt&Mb&_).
rewrite(proj2(YhVL sys mO after YaA Cs FreshO(reached_trans _ _ _ _ _ _ Psite TailAt)(or_intror(conj Mt Mb)))),Ts0Opened in Ts;injection Ts as<-.
apply(Yih mO after tx0 FieldsO);intros spec IO;pose proof(YDe spec IO).
unfold Yl;pose proof(w2n_lt hp);rewrite Below by(rewrite Yo by lia;lia).
rewrite(table_older_words _ _ _ _ Prefix)by(rewrite Yo by lia;lia).
apply(TxW mO FreshO);left;unfold YC;rewrite Yo by lia;lia.
Qed.
End QcCd.
Module QcCe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QDm QZ Qca Qmm QxQ Qaa Qao Qow QTX QaL QQ QaH QDg Qdg QfG QA0 Qnh Qac Qai Qaz Qbm Qlh QhA Qbo5 QJ Qab Qdl Qfv QY QN QkG QG Qap Qae Qba.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Lemma YhgQ {F}(start s post:state 64 F)lower child msg te bs tx fence first owns:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->reached QG.entry_call start YaA s ->lower<=clock post ->opened_child_layout s child ->Yl s child 112=Word msg ->Yhv s msg te ->Ygt s msg bs ->Ydu s child msg ->YaW s bs tx msg fence first owns ->evaluate(preparation,s)=(None,post) ->memory post=memory s \/exists dispatch ended val,reached YaA s YaM dispatch/\ evaluate(YaM,dispatch)=(YdN false val,ended) /\ memory dispatch=memory s/\globals dispatch=globals s/\memory post=memory ended/\ Yd9 child/\YH child/\Yao dispatch child 112 msg/\ Ydu dispatch child msg/\Ygt dispatch msg bs/\ YaW dispatch bs tx msg fence first owns/\YgG dispatch(child+n2w 168)%w.
Proof.
intros M0 Base U P Here Time Layout Link(Size&Gap&Env&Zero)Inputs Handle Warm Run.
pose proof Layout as(Rec&Ev&_).
pose proof(path_mapped _ _ _ _ M0 Here)as M.
destruct(YaB YE preparation s)as(work&W).
destruct(YCC s post work(proj1 M)Run W)as[(Data&_)|(depth&finish&rv&j&_&Eq&PrepRun&_&Data&_&_&Visit)].
{ left;exact(f_equal fst Data). }
right;pose proof(Yrl s)as Prep.
pose proof(reached_trans _ _ _ _ _ _ Prep Visit)as Depth.
pose proof(path_mapped _ _ _ _ M Depth)as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem.
pose proof(f_equal snd Eq:globals depth=globals s)as Globals.
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(Ycn depth child 112 Md Rec);[lia|reflexivity]).
assert(Ed:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by(now rewrite Globals).
assert(L:Yl depth child 112=Word msg)by(unfold Yl;now rewrite Mem).
assert(E:Yl depth msg 8=Word te)by(unfold Yl;now rewrite Mem).
assert(Z:Yl depth te 152=Word(n2w 0))by(unfold Yl;now rewrite Mem).
destruct(YRE false depth finish child msg te rv(proj1 Md)Ed Dom L E Z PrepRun)as(dispatch&ended&val&At&Frame&Eval&End).
pose proof Warm as(hp&old&fresh&warm&Ptr&Align&Hi&_).
assert(Top:Yn depth hp)by(unfold Yn;now rewrite Globals).
pose proof(YbJ _ _ _ _ Depth)as Domain.
pose proof(QTX.reached_byte_order _ _ _ _ Depth)as Byte.
assert(WarmE:YaW dispatch bs tx msg fence first owns).
{ change(YaW(Yj dispatch)bs tx msg fence first owns);rewrite Frame.
change(YaW depth bs tx msg fence first owns).
apply(YIF s depth bs tx msg fence first owns hp hp Warm Ptr Top Align(conj(N.le_refl _)Hi));[now rewrite Globals|now rewrite Globals|exact Domain|exact Byte|intros;now rewrite Mem]. }
assert(Ready:Ygt dispatch msg bs).
{ change(Ygt(Yj dispatch)msg bs);rewrite Frame;change(Ygt depth msg bs).
unfold Ygt,Yl in*;now rewrite Mem. }
assert(WarmHandle:Ydu dispatch child msg).
{ change(Ydu(Yj dispatch)child msg);rewrite Frame;change(Ydu depth child msg).
unfold Ydu,Yl in*;now rewrite Globals,Mem. }
assert(DepthSlots:Yd9 child).
{ apply Ylw;rewrite<-(proj2 Md);apply(Ycn depth child _ Md Rec);[lia|reflexivity|lia|reflexivity]. }
exists dispatch,ended,val;split;[exact(reached_trans _ _ _ _ _ _ Depth At)|].
split;[exact Eval|].
split;[change(memory(Yj dispatch)=memory s);now rewrite Frame|].
split;[change(globals(Yj dispatch)=globals s);now rewrite Frame|].
split;[rewrite(f_equal fst Data:memory post=memory finish);change(memory(Yj finish)=memory ended);now rewrite End|].
split;[exact DepthSlots|split;[exact Rec|]].
split.
{ change(Yao(Yj dispatch)child 112 msg);rewrite Frame;exact(conj Dom L). }
split;[exact WarmHandle|split;[exact Ready|split;[exact WarmE|]]].
pose proof(evaluate_clock _ _ _ _ Run)as Tick.
apply(Yu1 start s depth dispatch lower child _ M0 Base U P(reached_trans _ _ _ _ _ _ Here Prep)ltac:(lia)Layout Visit Eq At).
destruct(YtQ child Rec)as(High&Low);change scratchEnd with 2965299200 in High.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QcCe.
Module QcCf.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC Qcw QcB7 Qc9v Qc9w Qc3f Qc9u QDm QZ QT Qag Qca Qmm QU QZU Q6h Qod QEC Qck Q7l Qan Qaa Qao Qah Qaje QaE Qgo QaL Qyl QQ Qa9 QeY Qac Qai Qlh QhA Qaf QJ QaV Qab Qaj Qbu Qdl QMu QY QaQ QN Qat QkG QG Qay QpL QND QbC.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Theorem YhgR input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first outer buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaM en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->Yd9 child ->YH child ->Yao en child 112 msg ->Ydu en child msg ->Ygt en msg bs ->Ye0 en bs pl rows n bo arr tx log builder msg fence first ->YaW en bs tx msg fence first(band_owns(YS bs pl rows n bo arr tx log builder fence first)bs buf) ->Yal bs tx ->w2n YG<=w2n bs ->YgG en(child+n2w 168)%w ->Ygf en bs outer ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n buf ->w2n buf<=w2n tx ->evaluate(YaM,en)=(YdN false rv,ended) ->exists gate z,reached YaM en YfL gate/\evaluate(YfL,gate)=(YdN false rv,z) /\ Yj ended=Yj z/\ YaW gate bs tx msg fence first(band_owns(YS bs pl rows n bo arr tx log builder fence first)bs buf) /\ Ye0 gate bs pl rows n bo arr tx log builder msg fence first/\Ydu gate child msg/\ Ypm en gate bs outer log buf.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs Handles G Order Floor Ord Seed Gap Bound EndBuf Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Entry))as Me.
destruct(YFq false _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YFX en msg bs Inputs)Run)as(site&last&target&Visit&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_);rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YHy),site)=(YdN false rv,last))in Eval.
destruct(YFY false YaM en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yis(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(owns:=band_owns base bs buf).
assert(Gx:YaW ex bs tx msg fence first owns)by(change(YaW(Yj ex)bs tx msg fence first owns);rewrite Frame,Eq;exact G).
pose proof G as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,YcM ptr 20 a ->exists b len,base b len/\YC b len a).
{ intros cell Owned;destruct(Yyw bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit cell Owned)as(base0&len&Cover&Cell);exists base0,len;exact(conj(or_introl Cover)Cell). }
destruct(Yd81 input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first owns(fun _ _ O=>or_introl O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)ltac:(intros x H;destruct(Q x H)as(d&l&O&C);exists d,l;exact(conj(or_introl O)C))Call)as(Ge&Word).
assert(Fex:Yj ex=Yj en)by(now rewrite Frame,Eq).
destruct(lookup_handles_data en ex bs pl rows n bo arr tx log builder msg fence first Handles(f_equal(@Yx _)Fex)(f_equal(@memaddrs _ _)Fex)(f_equal(@be _ _)Fex))as(Ix&Ox).
pose proof(Ydbv input ctxt s0 k sys ex ef lower ptr val bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ Entry AtEx)U P Time Floor Ix Order Arg(Yddc ex bs pl rows n bo arr tx log builder msg fence first ptr Ix ltac:(lia))Call)as Iy.
assert(Oy:ordered_message_handles ef bs msg).
{ assert(Keep:forall j,j+8<=176 ->Y8(memory ef)msg j=Y8(memory ex)msg j).
{ intros j Off;unfold Y8;rewrite Word;[reflexivity|left;unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia]. }
unfold ordered_message_handles in*;rewrite !Keep by lia;exact Ox. }
assert(Te:lower<=clock ef).
{ pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ Entry AtEx))as T;rewrite Call in T;cbn[snd]in T;lia. }
assert(Pre:band_state en bs tx msg fence first base outer log buf ex).
{ split;[apply YAs;exact Gx|intros x _;exact(f_equal(fun f=>memory f x)Fex)]. }
pose proof(Yhe9 input ctxt s0 k sys ex ef val lower en base outer buf bs pl rows n bo arr tx log builder msg fence first ptr D Sys(reached_trans _ _ _ _ _ _ Entry AtEx)U P Te Floor Gap ltac:(lia)Seed ltac:(lia)EndBuf Pre(proj1 Ix)(proj1(proj2 Ix))(proj2(proj2 Ix))Order Arg(Yddc ex bs pl rows n bo arr tx log builder msg fence first ptr Ix ltac:(lia))Call)as Kept.
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
destruct(YLf _ _ _ _ msg rv(YJ _ _(proj1 Me)_ _ Post)Post Mp Tail)as(gate&z&Gate&_&Gp&R&Z).
assert(Obs:forall a,Yll en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yj gate)a=memory en a);rewrite Gp,FramePost.
change(memory ef a=memory en a);rewrite(Word a Where).
change(memory(Yj ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:Ydu gate child msg).
{ exists tab;split.
- rewrite(proj2(Yai _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Gate));exact Ev.
- split;unfold Yl;rewrite Obs;try assumption.
+right;split;[rewrite Yo by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
+left;unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
assert(Eg:Yj gate=Yj ef)by(now rewrite Gp,FramePost).
exists gate,z;split;[exact Gate|split;[exact R|split;[now rewrite Final,Exit,Z|]]].
split;[change(YaW(Yj gate)bs tx msg fence first owns);rewrite Eg;exact Ge|].
split;[exact(lookup_handles_data ef gate bs pl rows n bo arr tx log builder msg fence first(conj Iy Oy)(f_equal(@Yx _)Eg)(f_equal(@memaddrs _ _)Eg)(f_equal(@be _ _)Eg))|].
split;[exact Handle|exact(proj2(band_state_frame en ef gate bs tx msg fence first base outer log buf Eg Kept))].
Qed.
End QcCf.
Module QcCg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC Qc9x QcCb QcCD QcCc QcCd Qc9v QcCe QcCf QcCR Qc3f Qc9u Qb8 Qas Q6j QT QU Qaw Qan Qah Qaje QaE QTX QtD QQ QaH QnO QeY Qai Qb5C Q7e QJ Qeh Qab Qfv QY QaK QaQ QN QG Qay Qt8 Qba.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import alignment.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem YhgS input ctxt s0 k b sys fin lower bs pl rows n bo arr cell rv after msg tx0 log buf floor0 tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO b ->reached YaO b body sys ->Yj sys=Yj b ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->Y8K sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys YaA after ->Ya after(strlit "msg")msg ->YbG after msg ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->system_builder_geometry sys bs tx0 arr buf floor0 ->w2n YG<=w2n bs ->88<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n buf ->Ygf after bs tab ->Yhg9 after bs buf ->forall post,evaluate(preparation,after)=(None,post) ->lower<=clock post ->Ypm after post bs tab log buf/\Yhfq post bs buf.
Proof.
intros D start Beacon Entry Frame U P Cut Run S Cell Here Name Warm J Geo Sponge Low Gap Bound Seed Snap post Eval Time.
pose proof(reached_trans _ _ _ _ _ _ Beacon Entry)as Sys.
destruct(YUY start sys body(evaluate_decls_functions _ guestAst s0 D)eq_refl eq_refl Sys)as(out&Out&Site).
destruct(YhgP input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S Cell after Here)as(child&m&te&tx&j&buf1&fence&first&floor&Nm&Layout&Link&Empty&Handle&Input&G&Fields&Geo1&J1).
unfold Ya in Name,Nm;rewrite Name in Nm;injection Nm as<-.
rewrite J in J1;injection J1 as<-.
pose proof(system_builder_key _ _ _ _ _ _ Geo1)as K1;rewrite(system_builder_key _ _ _ _ _ _ Geo)in K1;injection K1 as<-.
pose proof(system_builder_buffer_bound _ _ _ _ _ _ Geo1)as Bt.
pose proof(system_builder_buffer_order _ _ _ _ _ _ Geo1)as Ab.
destruct(YhgO input ctxt s0 k b sys fin lower rv after bs tx msg fence first _ D Beacon Entry Frame U P Cut Run Here G)as(Order&Cache&Idx).
set(base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
pose proof(YhcG after bs tx msg fence first base buf G(conj Warm Fields)ltac:(pose proof(proj1 Order);lia)ltac:(lia)ltac:(lia) (proj2(Snap after(fun _ _ _=>eq_refl))))as Plus.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
assert(Un:YB QG.entry_call start(lower+1))by(intros p x f args bd ls sh C0 S0 A E0 B0 Arenas;exact(U p x f args bd ls sh C0 S0 A E0 ltac:(lia)Arenas)).
assert(Pn:YA QG.entry_call start(lower+1))by(intros tag x sp fp S0 B0;exact(P tag x sp fp S0 ltac:(lia))).
destruct(YhgQ start after post lower child msg te bs tx fence first _ M(Yac _ _ _ D)Un Pn(reached_trans _ _ _ _ _ _ Sys Here)Time Layout Link Empty Input Handle Plus Eval)as[Skip|(en&ended&val&V&Call&Mem&Gl&Exit&Cells&Fr&Slot&Wh&Inputs&Ge&Ord)].
{ split;[intros x _;now rewrite Skip|].
intros t Keep;apply(Yhfr after bs tx msg fence first base buf(YAs after _ _ _ _ _ _ Plus)t);intros x H;now rewrite(Keep x H),Skip. }
pose proof(YbJ _ _ _ _ V)as Dom;pose proof(QTX.reached_byte_order _ _ _ _ V)as Byte.
assert(Ix:Ye0 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ split.
- split;[apply Ycy2;exact(YB8 en bs tx msg fence first(band_owns base bs buf)base(fun b n O=>or_introl O)Ge)|].
exact(conj(Yxa after en _ _ Cache Gl Dom Byte Mem)(YFG after en _ _ Idx Gl Dom Byte Mem)).
- destruct G as(h&os&fs&ws&_&_&_&B&T&Fm&_).
destruct Warm as(W1&W2);unfold ordered_message_handles;rewrite Mem;split;lia. }
pose proof(reached_trans _ _ _ _ _ _ Here V)as Visit.
assert(T:lower<=clock(snd(evaluate(body,sys))))by(rewrite Run;exact Cut).
assert(Be:Ypm after en bs tab log buf)by(intros x _;now rewrite Mem).
destruct(YhgR input ctxt s0 k sys en ended val lower child bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first tab buf D Sys Visit U P T Cells Fr Slot Wh Inputs Ix Ge Order Sponge Ord(YyY _ _ _ _ _ _ Seed Be)Gap Bound ltac:(lia)Call)as(gate&z&At&R&Back&Gg&Ig&Hg&Bg).
pose proof(YIn _ _ _ _ _ _ _ Be Bg)as Before.
pose proof Wh as(_&Ev&_).
destruct(YhgN input ctxt s0 k sys en gate z val lower child bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first tab buf D Sys Visit At U P T Ev Cells(proj2 Slot)Hg Fr Gg Ig Order Sponge(YyY _ _ _ _ _ _ Seed Before)Gap ltac:(lia)Bound ltac:(lia)R)as(Gz&Bz).
assert(End:memory post=memory z)by(rewrite Exit;exact(f_equal(@memory _ _)Back)).
split.
- intros x W;rewrite End,(Bz x W);exact(Before x W).
- intros t Keep;apply(Yhfr z bs tx msg fence first base buf(YAs z _ _ _ _ _ _ Gz)t);intros x H;now rewrite(Keep x H),End.
Qed.
End QcCg.
Module QcCh.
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
Import QcD QnK QzT QbQu Qb8v Qui Qbpu Qas QZ Qag QlE Qa4 Qg2 Qcm QaE Qos Qbq QaR QQ QaH Qac Qab Qnp QN Qau Qae QcN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Definition cache_safe_row {F}(last:state 64 F)row:=forall ws item,Yaz last ws item ->Yav(YV row)item.
Section Exit.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Theorem YhgT endrun tailfin ret lower:mapped head ->evaluate(driver,head)=(Some(panSem.Return ret),endrun) ->Yj tailfin=Yj endrun ->lower<=clock endrun ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address -> (forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->lower<clock x ->G x/\YhL bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x/\Yfk bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)) ->YcO tailfin bs.
Proof.
intros Mh Run Exit Time Fit Before After Low Addr Ready.
destruct(Yh2t head endrun ret(proj1 Mh)Run)as(x&mid&ep&fin&Pr&On&Lt&Frame&Epi&Root&End).
destruct(Ready x Pr On ltac:(lia))as(Gx&Live&J).
pose proof(path_mapped _ _ _ _ Mh(Ycl head x Pr))as Mx.
assert(M:mapped mid)by(change(mapped(Yj mid));rewrite Frame;exact Mx).
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Frame Gx)as Gm.
assert(Lm:YhL bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)mid).
{ eapply YyZ;[exact Frame|exact Live]. }
destruct(Yf1X head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address mid ep M Gm Lm Fit Before After Low Addr Epi)as(_&_&Replay&_).
pose proof(YRR(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ J)as Rx.
destruct(proj1(Replay(Yf1T(dec_clock x)mid bs tx msg Frame Rx)))as(_& (_&hp&item&P& (D&Cell) &R&W) &_).
pose proof(YI _ _ _ _ Epi M)as Me.
apply(Yoa fin tailfin bs(eq_trans Exit End)).
pose proof(YN0 ep fin Root)as Mem.
destruct(evaluate_invariants _ _ _ _ Root)as(Dom&_&Byte&_).
exists hp,item;split.
- unfold Yn.
assert(Key:FLOOKUP(globals fin)(strlit "heap_ptr")=FLOOKUP(globals ep)(strlit "heap_ptr")).
{ refine(Yap(strlit "heap_ptr")(fun _=>false)_(YoT,ep)(proj1 Me)_ _ _ Root).
- apply forallb_forall;intros row _;reflexivity.
- reflexivity. }
rewrite Key;exact P.
- split;[split;[now rewrite Dom|unfold Yl;now rewrite Mem]|exact(conj(Yij ep fin hp item Mem Dom Byte R)W)].
Qed.
End Exit.
End QcCh.
Module QcCi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaC Qbl Qas QZ QbU Qaa Qg2 QKn Qcy QaQ Qat QaT Qae QbC Qfk.
Open Scope N_scope.
Import list.
Import extra.
Lemma YhgU {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet(stop:word 64):let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in Y7 s bs tx msg fence first owns ->88<=w2n pl ->w2n buf+64<=w2n tx ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->memaddrs t=memaddrs s ->be t=be s -> (forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory t a=memory s a) -> (forall k,List.In k YrY ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->YcO s bs ->YcO t bs.
Proof.
intros owns(hp&os&fs&ws&H&Al&Max&BH&TH&Fence&MH&First&_&_&Block&Tx&Warm&Group&_)L B Packet End D Byte Keep Keys(h&item&P0& (Domain&Cell) &R&W).
unfold Yn in H,P0;rewrite H in P0;injection P0 as<-.
assert(In:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybq s bs _ _ _ Block In)as(pre&q&post&ListEq&Sq&_).
assert(Member:List.In q os)by(rewrite ListEq;apply in_elt).
assert(I:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;auto).
destruct(proj1 Group q I)as(Ready&Apart).
assert(E:item=q).
{ apply(Ya9 s hp hp item q(proj1 R)Ready).
pose proof(proj2 Sq)as Q;cbn[YaJ record_offset]in Q;congruence. }
subst item.
exists hp,q;split;[unfold Yn;rewrite(Keys(strlit "heap_ptr")ltac:(cbn;tauto));exact H|split].
- split;[now rewrite D|].
unfold Yl;rewrite Keep;[exact Cell|].
intros i Hi Eq;apply(f_equal(@w2n 64))in Eq;pose proof(w2n_lt stop).
rewrite !Yo in Eq by lia;lia.
- split;[|exact W].
apply(YeU s t hp q R D Byte).
intros b len x Seg C;apply Keep;intros i Hi Eq;subst x.
pose proof(Apart packet(w2n stop-w2n packet)b len(or_intror(conj eq_refl eq_refl))Seg)as Gap.
unfold YC in C;unfold YU in Gap.
rewrite Yo in C by(pose proof(w2n_lt stop);lia);lia.
Qed.
End QcCi.
Module QcCj.
Import Qno QbY0 Q1U Qb8W Qb8V Qb8U Qan Qbnk QaxM Qbmo Qbmp Qbo6 Qbq1 Qbpo Qbqn Qbqo Qbpl Qaa QOG Qoq QayN Qc2c Qbbi QaJ QBe QbXz Qgx Qbrn Qnd QbST Qos QbQu QaR Qjl Qc2d Q8M QeO QbSS QbSR QbSQ QbSP QcI QbQv QbSN QbSJ QbSM QbSL Qb6 Qb5q QbRv QmI Qa4 QbRs Qc2e Qb8P QFx Qag Qb2 Q6j Qc3d Qc3c Q2P Qc3f QHL Qc3h Qb5C.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC QbU Qas Qai QbV Qfv QaH QU Qab QN QT QJ QG Qt8 QbX9 Qc3m Qc3n Qbyn Qbyt Qc3o Qc3p Qc3q Qc3t.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaH.
Import Qc2e QzJ FrameIterationWork QaF QlE Qb5i.
Import QN Qb5C Qfv Qb8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qab QT QJ.
Open Scope N_scope.
Import QaC Qas QbU QU QbV Qfy QJ.
Import alignment.
Import Qai.
Import panLang.
Import Qae.
  Import Qt8 Qai.
Import list.
Import pan_commonProps.
Import Qae QaC QU QT QJ Qas.
Import Base.
Import words alignment.
Import QT QU Qab QJ Qae.
Import QbU QaC QG Qfy Qas.
Import QuB QzJ QlE QK4 QbV Qt8.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qc6C.
  Import Qc3h Qaf QTs QdW Qcc Qan QQ QG QY Qab Qac Qah Qb5 Qpe Qaw Qbqn Qbqo QaT Qaa Qc6F Qb8D QbRq Qc2e.
  Import QbTi QeQ BBCopy Qc6G Qgw QAF QbVi Qc6H QbVb Qb4l QsB Qb2.
Import Qc6I QbSw Qc6P QAo Qgx QU.
Import QbbZ QYJ Qc6U Qc6Y QDp QbWT QzT Qjl Qui Qfg QbWZ QbiN QbiO QbiP QbiR QbiU QbiV QbiW Qc6q Qbbo Qc6r QbWa Qbm4 Qc6s Qbm5 Qc6w Qc7l Qc7m Qc7n QbWW Qbfu QbWY QbWX Qbyu QJM Qc7o Qbm7 Qa9 Qf7 Qc7r Qbuu Qbvl Qc82 Qbuv Qbv6 Qc85 Qbut QoP Qbms QbTj.
Definition dispatch_snapshot(start:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo(a:state 64 HostMemory.HostMemory):Prop:=Ye2 bs tx msg fence first a/\ YfY a bs pl rows n bo arr tx log buf address msg fence first lo/\ exists kb,w2n kb+128<=w2n pl/\FLOOKUP(globals a)Yeu=Some(ValWord kb) /\ storage_layout start a bs pl rows n bo arr tx log buf address msg fence first lo kb.
Import Qc87 Qbpr QbrY Qc8A Qc8G Qby0 Qc8H QbzK Qbz8 QbzE Qc84 Qc8I Qbrx QbsB QbsC Qbsi Qbsj Qbus.
Lemma after_storage_cases n:List.In n YhVs ->~(160<=n<=164) ->n<>71 ->n<>84 ->n<>85 ->n<>255 ->~(n=244 \/n=250) ->~(n=241 \/n=242) ->(n=240 \/n=245).
Proof.
intros I No NS NL NW ND NQ NP;unfold YhVs in I;cbn[List.In]in*.
repeat destruct I as[<-|I];try contradiction;first[tauto|lia].
Qed.
Import Qbut QbvS Qc8J QbvR QbvQ Qc8l Qbvm Qc6V QbpL Q7g Qc9j Qc9t Qc8n Qbq0 QlE QhV QcAI QcAO QcAY QcAj QcAy QcB9 QcBI QcBg QcBk QcBs QcBx QcC8 QcC9 QcCA QcAC QcA5 Qb6 QcA4 QcCB Qc9v QcCE Qb1J QcCV Qay Qc9u Qc9x QaE Qc6T QcCg Qc9i QcCh QcCi Qg2 Qc9g.
Definition YhgV(start sys:state 64 HostMemory.HostMemory)bs arr:=exists before mark packet,reached sys_body sys YeJ before/\ Ya before(strlit "out")packet/\evaluate(Yba,before)=(None,mark) /\ Yhbt start sys mark bs arr packet.
Theorem YhgW input ctxt s0 k beacon sys fin lower bs pl rows n bo arr cell env rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO beacon ->Ya beacon(strlit "pl")pl ->Yx1 Yk7 beacon sys ->reached QG.entry_call start sys_body sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(sys_body,sys)=(Some(panSem.Return rv),fin) ->YbT beacon bo arr pl rows n bs cell ->w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->w2n(YD bs)+64<=w2n env ->w2n env+8<=w2n bo -> (forall j,FLOOKUP(globals sys)(strlit "journal")=Some(ValWord j) ->w2n j+YP<=w2n env) ->Yezv sys lower pl bo/\ (forall h z r,reached sys_body sys driver h ->evaluate(driver,h)=(Some(panSem.Return r),z) ->forall a,Yf0E h bs pl bo a ->memory z a=memory h a) /\ (YhgV start sys bs arr/\YNK sys fin rv bs pl rows n bo arr cell/\YcO fin bs/\ exists before mark,reached sys_body sys YeJ before/\ evaluate(Yba,before)=(None,mark) /\ (forall a,scan_words start pl bo a ->memory mark a=memory before a)) /\ (YOQ start sys lower(bo+n2w 24)%w/\YOQ start sys lower(bo+n2w 32)%w) /\YOQ start sys lower env.
Proof.
intros D start Beacon Local Entry Root U P Time Run Prior Sp Cell Band Room JournalBound.
destruct(Yhby input ctxt s0 k beacon sys fin lower bs pl rows n bo arr cell rv D Beacon Local Entry Root U P Time Run Prior Sp Cell)as(after&tailfin&child&msg&before&mark&last&packet&tx&log&buf&dir&floor&fence&first&target&stop&address&AF&TA&Msg&Warm&Journal&At&Child&Tail&Name&Inc&Mark&End&Clock&Target&Geo&Fit&Len&Cases).
assert(Cut:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(YhRy input ctxt s0 k beacon sys lower bo arr pl rows n bs cell D Beacon Local Root Entry Cut U P Prior Sp Cell)as(First&EntryFrame&Pair).
destruct(Y9A input ctxt s0 k sys lower beacon sys bs pl rows n bo arr cell D Root Cut U P Beacon EntryFrame(Yesh sys bo arr pl rows n bs cell Pair))as(Low&Initial&_).
destruct(YhRs sys bs arr Low Initial)as(Rows&tab&Empty).
destruct(YhgE after input ctxt s0 k beacon sys fin lower bs bo arr pl rows n cell tx log buf tab floor rv D Beacon Entry Root U P Time Run Pair Initial Empty Journal Geo Cell At)as(InitBand&BandSnap).
destruct Cases as(launch&launched&head&endrun&ret&Visit&Call&Quiet&Active&Group&Head&Drive&E&Seed&HeadGroup&Joint& (Placed&BufHead&Place& (Aligned&RootFields) &SlotHead) &Orders&Marks&TimeH&Packets&Restore&Build).
pose proof(YhPh input ctxt s0 k beacon sys fin rv lower bs tx msg fence first _ head D Beacon First EntryFrame U P Run Time(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)) (proj1 Joint)BufHead SlotHead)as ReadSeed.
assert(Mstart:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ Mstart Root)as Msys.
pose proof(path_mapped _ _ _ _ Msys At)as Ma.
pose proof(path_mapped _ _ _ _ Ma Visit)as Ml.
pose proof(path_mapped _ _ _ _ Ml Head)as Mh.
pose proof(Yg9V head lower bs pl rows n bo arr tx log buf msg fence first packet address Mh Placed(proj1 Orders)BufHead Packets ReadSeed)as SeededReads.
pose proof(YgBI bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first input ctxt s0 k head lower D(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))))as ToSteps.
pose(ReadHead:=fun residual=>SeededReads(ToSteps residual)).
assert(Fences:w2n pl+64<=w2n fence/\w2n bo+72<=w2n fence).
{ pose proof Prior as((_&_&PL&_) & (idx&h&key&j&hdr&t0&_&_&_&_&_&_&_&BA&_) &_).
pose proof(proj1 Joint)as(_&_&_&_&_&_&_&BT&TX&_).
pose proof(system_builder_buffer_bound _ _ _ _ _ _ Geo).
pose proof(system_builder_buffer_order _ _ _ _ _ _ Geo);lia. }
destruct(YUY start sys sys_body(evaluate_decls_functions _ guestAst s0 D)eq_refl eq_refl Root)as(out&Out&Site).
assert(B80:w2n bs+80<=w2n log)by exact(YhPj input ctxt s0 k out sys lower bs pl rows n bo arr cell tx buf floor log D Out Site Cut U P Pair Geo Journal).
pose proof Seed as(_&Addr&AfterLog&_).
assert(LogLow:88<=w2n log)by(pose proof Prior as((_&PLow&PL&_) &_);lia).
pose(Inv:=YDj bs pl rows n bo arr tx log buf cell dir msg fence first floor(Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) (F:=HostMemory.HostMemory)).
pose(Live:=fun x:state 64 HostMemory.HostMemory=>Ykf x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)).
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)))as Seen.
pose proof(Yesh _ _ _ _ _ _ _ _ Pair)as((SysBs&_) &_).
pose proof(YgAX input ctxt s0 k sys lower bs log D Root Cut U P SysBs Journal)as KeyGap.
assert(Sponge:w2n YG<=w2n bs)by lia.
pose proof(YfzR input ctxt s0 k beacon sys fin lower rv head D Beacon Entry Root U P Time Run(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)))as Meter.
assert(CutHead:lower<=clock head)by(pose proof(evaluate_clock _ _ _ _ Drive);lia).
pose proof(YfzT input ctxt s0 k lower head bs tx msg fence first _ D U P Seen CutHead Meter Place(proj1 Joint)RootFields)as Base.
pose proof(YfzS start head Meter BufHead(proj1(proj1 Base)))as SeedB.
assert(PathAt:forall cut,lower<=cut ->YgB8 start head cut bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) ->forall pre,Qbq.driver_prefix head pre ->Yan Yar pre=true ->cut<=clock pre ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre/\YbZ start pre).
{ intros cut Le WriterSteps.
assert(Uc:YB QG.entry_call start cut)by(intros p u f args q ls sh Full R0 Here E0 T A;exact(U p u f args q ls sh Full R0 Here E0 ltac:(lia)A)).
assert(Pc:YA QG.entry_call start cut)by(intros tag u sp fp R0 T;exact(P tag u sp fp R0 ltac:(lia))).
pose proof(YgB9 input ctxt s0 k cut head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)D B80 AfterLog Seen WriterSteps)as ShortSteps.
pose proof(YgB1 input ctxt s0 k cut head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)D Uc Pc B80 AfterLog Seen ShortSteps)as CopySteps.
pose proof(YgAx input ctxt s0 k cut head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)D Uc Pc Sponge B80 AfterLog Seen CopySteps)as OutSteps.
pose proof(YgAt input ctxt s0 k cut head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)D Uc Pc B80 AfterLog Seen OutSteps)as MemSteps.
pose proof(YgAp input ctxt s0 k cut head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)D Uc Pc B80 AfterLog Seen MemSteps)as Steps.
pose proof(YgAh input ctxt s0 k cut head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)D B80 AfterLog KeyGap Seen(fun a z j H On Run Next Cut Bh Bx W Rest=>proj1(Steps a z j H On Run Next Cut Bh Bx W Rest)))as Div.
pose proof(Yg9G input ctxt s0 k cut bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)D Uc Pc B80 AfterLog head Seen Base Packets SeedB(fun a z j H On Run Next Cut Bh Bx W Short=>proj2(Steps a z j H On Run Next Cut Bh Bx W(Yg5t _ _ _ Short))Short) (YgAb input ctxt s0 k cut head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)D B80 AfterLog Seen(YgAd input ctxt s0 k cut head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)D B80 AfterLog Seen Div)) )as PrefixesAt.
exact PrefixesAt. }
pose proof(YgD5 start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)lower PathAt(fun cut _ RR=>Yg9V head cut bs pl rows n bo arr tx log buf msg fence first packet address Mh Placed(proj1 Orders)BufHead Packets ReadSeed(YgBI bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first input ctxt s0 k head cut D Seen RR)))as CoupledAt.
pose proof(YgE9 start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)lower input ctxt s0 k sys D eq_refl Sponge Mstart(Qaw.Yac guestAst _ s0 D)Seen U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))ltac:(rewrite Run;exact Time))as Memory.
pose proof(YhVr input ctxt s0 k lower beacon sys fin rv after launch launched head endrun ret child bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop D U P Beacon First EntryFrame Time Run At Visit Call Head Drive Active Quiet Group)as CacheBase.
pose(Coupled:=fun Steps0=>CoupledAt(Memory(Yh63 start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)lower input ctxt s0 k sys D eq_refl Mstart(Qaw.Yac guestAst _ s0 D)Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))ltac:(rewrite Run;exact Time)U P Meter Aligned Journal AfterLog B80 KeyGap Sponge CacheBase Steps0))).
pose(Funded:=Yh60 start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)lower).
assert(FundedPast:Funded ->YBa start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)lower/\Yrc head lower).
{ intro Steps.
destruct(Coupled(or_intror Steps))as(Pack&Reads).
assert(Past:YBa start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)lower).
{ intros pre Prefix On High.
destruct(PathAt lower(N.le_refl _)Pack pre Prefix On ltac:(lia))as(Sep&Bank).
exact(conj Sep(conj Bank(Yg9W start pre bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(ReadHead Reads pre Prefix On ltac:(lia))Bank))). }
split;[exact Past|].
exact(Yh62 start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)lower input ctxt s0 k sys D eq_refl Mstart(Qaw.Yac guestAst _ s0 D)Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))ltac:(rewrite Run;exact Time)U P Meter Aligned Journal AfterLog B80 KeyGap Sponge CacheBase Steps lower(N.le_refl _)Past). }
pose(Snapshot:=dispatch_snapshot start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
pose(LocalDispatch:=fun x y:state 64 HostMemory.HostMemory=>Yvk start head x lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) /\ Yfk bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first y).
assert(FullLocal:forall x y,reached driver head Yz x ->evaluate(Yz,x)=(None,y) ->Funded ->LocalDispatch x y).
{ intros x y Hit RunD Steps.
destruct(FundedPast Steps)as(Past&Credit).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))as SelfPath.
destruct(Yh2l start sys head x y endrun ret(proj1 Mstart)Root SelfPath Drive Hit RunD)as(z&Trace&On&Eq&ClockY).
pose proof(Yh2m head z lower ltac:(rewrite Drive;exact TimeH)Trace On)as Strict.
pose proof(YpP bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock z)y(eq_sym Eq) (proj2(proj2(Past z Trace On Strict))))as JointY.
split;[|exact JointY].
destruct(YgGs start sys head x lower Mstart Root SelfPath Hit ltac:(rewrite Run;exact Time))as(pre&Prefix&OnPre&Before&FramePre).
exists lower,pre;exact(conj(N.le_refl _)(conj Prefix(conj OnPre(conj Before(conj FramePre(conj Past Credit)))))). }
assert(FullDispatch:(forall x y(op:word 8),reached driver head Yz x ->eval x Yaq=Some(ValWord(w2w op)) ->~Yfd x op ->evaluate(Yz,x)=(None,y) ->lower<=clock y ->Inv x ->Ycr x ->driver_orders bs pl bo msg tx head x ->Live x ->LocalDispatch x y ->Snapshot x ->Inv y/\driver_orders bs pl bo msg tx head y)).
{ intros x y op Hit Fetch No RunD TimeD Ix Sx Ox Lx LocalAt SnapshotAt.
destruct(classic((w2n op=71 \/w2n op=49 \/w2n op=63 \/w2n op=59 \/w2n op=60)))as[Kind|NotSelf].
{ pose proof(proj1 LocalAt)as AtHead.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))as SelfPath.
destruct(Y8g start head x lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)AtHead)as(JointX&Copy&Safe).
destruct(Yn4 input ctxt s0 k beacon lower D U P ltac:(pose proof(Yay _ _ _ _ First);lia)Beacon)as(payload&hdr0&out0&cnt&_&Nib&SP&LocalPl&_).
unfold Ya in LocalPl,Local;rewrite Local in LocalPl;injection LocalPl as<-.
pose proof Pair as((_&_&PL&_) & (idx&hp&key&j&hdr&tab0&_&_&J&_&_&_&LogEnd&BA&_) &_).
rewrite Journal in J;injection J as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
unfold w2w in Fetch.
destruct Kind as[Code|Kind].
- rewrite Code in Fetch.
destruct(YhYE input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address(w2n packet+96)D Mstart(Qaw.Yac guestAst _ s0 D)U P Root SelfPath Hit ltac:(rewrite Run;exact Time)AtHead JointX SP Nib PL B80 AfterLog ltac:(lia)BA ltac:(lia)Fetch RunD(conj Ix Ox)Lx(proj1 SnapshotAt))as(Post&Sy&Ly).
exact Post.
- destruct(YhVm input ctxt s0 k(w2n op)lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address(w2n packet+96)D Mstart(Qaw.Yac guestAst _ s0 D)U P Root SelfPath Hit ltac:(rewrite Run;exact Time)AtHead JointX SP Nib PL B80 AfterLog ltac:(lia)BA ltac:(lia)KeyGap Kind Fetch RunD(conj Ix Ox)Lx)as(Post&Sy&Ly).
exact Post. }
destruct(classic(w2n op=84))as[Code|NotStorage].
{ pose proof(proj1 LocalAt)as AtHead.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))as SelfPath.
destruct(Y8g start head x lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)AtHead)as(JointX&Copy&Safe).
destruct(Yn4 input ctxt s0 k beacon lower D U P ltac:(pose proof(Yay _ _ _ _ First);lia)Beacon)as(payload&hdr0&out0&cnt&_&Nib&SP&LocalPl&_).
unfold Ya in LocalPl,Local;rewrite Local in LocalPl;injection LocalPl as<-.
pose proof Pair as((_&_&PL&_) & (idx&hp&key&j&hdr&tab0&_&_&J&_&_&_&LogEnd&BA&_) &_).
rewrite Journal in J;injection J as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
unfold w2w in Fetch.
rewrite Code in Fetch.
destruct SnapshotAt as(ReadX&_&kb&Kpl&StableX&LayoutX).
destruct(YhS3 input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address(w2n packet+96)kb D Mstart(Qaw.Yac guestAst _ s0 D)U P Root SelfPath Hit ltac:(rewrite Run;exact Time)AtHead JointX SP Nib PL B80 AfterLog ltac:(lia)BA ltac:(lia)KeyGap Kpl Fetch RunD(conj Ix Ox)StableX ReadX LayoutX)as(Post&Sy&Ly&_).
exact Post. }
destruct(classic(w2n op=85))as[Code|NotWrite].
{ pose proof(proj1 LocalAt)as AtHead.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))as SelfPath.
destruct(Y8g start head x lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)AtHead)as(JointX&Copy&Safe).
destruct(Yn4 input ctxt s0 k beacon lower D U P ltac:(pose proof(Yay _ _ _ _ First);lia)Beacon)as(payload&hdr0&out0&cnt&_&Nib&SP&LocalPl&_).
unfold Ya in LocalPl,Local;rewrite Local in LocalPl;injection LocalPl as<-.
pose proof Pair as((_&_&PL&_) & (idx&hp&key&j&hdr&tab0&_&_&J&_&_&_&LogEnd&BA&_) &_).
rewrite Journal in J;injection J as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
unfold w2w in Fetch.
rewrite Code in Fetch.
destruct SnapshotAt as(ReadX&_&kb&Kpl&StableX&LayoutX).
destruct(YhS4 input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address(w2n packet+96)kb D Mstart(Qaw.Yac guestAst _ s0 D)U P Root SelfPath Hit ltac:(rewrite Run;exact Time)AtHead JointX SP Nib PL B80 AfterLog ltac:(lia)BA ltac:(lia)KeyGap Kpl Fetch RunD(conj Ix Ox)StableX Addr ltac:(lia)Len ReadX LayoutX)as(Post&Sy&Ly&_).
exact Post. }
destruct(classic(w2n op=255))as[Code|Not255].
{ pose proof(proj1 LocalAt)as AtHead.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))as SelfPath.
destruct(Y8g start head x lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)AtHead)as(JointX&Copy&Safe).
destruct(Yn4 input ctxt s0 k beacon lower D U P ltac:(pose proof(Yay _ _ _ _ First);lia)Beacon)as(payload&hdr0&out0&cnt&_&Nib&SP&LocalPl&_).
unfold Ya in LocalPl,Local;rewrite Local in LocalPl;injection LocalPl as<-.
pose proof Pair as((_&_&PL&_) & (idx&hp&key&j&hdr&tab0&_&_&J&_&_&_&LogEnd&BA&_) &_).
rewrite Journal in J;injection J as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
unfold w2w in Fetch.
rewrite Code in Fetch.
destruct SnapshotAt as(ReadX&LogsX&kb&Kpl&StableX&LayoutX).
exact(Yh5N cell dir floor packet stop input ctxt s0 k sys head x y lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart(Qaw.Yac guestAst _ s0 D)U P Root SelfPath Hit ltac:(rewrite Run;exact Time)AtHead Sponge Fetch RunD AfterLog B80 JointX(proj1 Ox)ReadX LogsX LayoutX eq_refl PL LogEnd BA ltac:(lia)SP Nib(proj1 Fences) (proj2 Fences) (conj Ix Ox)). }
destruct(classic((w2n op=240 \/w2n op=245)))as[Code|NotCreateLaunch].
{ pose proof(proj1 LocalAt)as AtHead.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))as SelfPath.
destruct(Y8g start head x lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)AtHead)as(JointX&Copy&Safe).
destruct(Yn4 input ctxt s0 k beacon lower D U P ltac:(pose proof(Yay _ _ _ _ First);lia)Beacon)as(payload&hdr0&out0&cnt&_&Nib&SP&LocalPl&_).
pose proof(proj2(YhI3 input ctxt s0 k beacon lower pl D U P Beacon ltac:(pose proof(Yay _ _ _ _ First);lia)Local))as InputFloor.
unfold Ya in LocalPl,Local;rewrite Local in LocalPl;injection LocalPl as<-.
pose proof Pair as((_&_&PL&_) & (idx&hp&key&j&hdr&tab0&_&_&J&_&_&_&LogEnd&BA&_) &_).
rewrite Journal in J;injection J as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
unfold w2w in Fetch.
destruct SnapshotAt as(ReadX&LogsX&kb&Kpl&StableX&LayoutX).
refine(YhK5 cell dir floor packet stop(w2n op)input ctxt s0 k sys head x y lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart(Qaw.Yac guestAst _ s0 D)U P Root SelfPath Hit ltac:(rewrite Run;exact Time)AtHead Sponge KeyGap Code Fetch RunD AfterLog B80 JointX(proj1 Ox)ReadX LayoutX LogsX SP PL ltac:(lia)ltac:(lia)BA(proj2 Fences)Nib(conj Ix Ox)_).
pose proof(proj1 Ix)as(hpX&_&_&_&_&_&LimX&BtX&TfX&FmX&MfX&FhX&_).
assert(DispatchOrder:Yal bs tx)by(split;[apply YlI|];lia).
pose proof(reached_trans _ _ _ _ _ _ SelfPath Hit)as PathX.
refine(YhYP head cell dir floor packet stop(w2n op)input ctxt s0 k sys x y lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart U P Root PathX ltac:(rewrite Run;exact Time)Sponge DispatchOrder B80 AfterLog LayoutX KeyGap eq_refl PL LogEnd BA ltac:(lia)Nib(Yka input ctxt s0 k sys _ head D Root SelfPath)SP(proj2 Fences)_).
refine(YhJx head cell dir floor packet stop(w2n op)input ctxt s0 k sys x y lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart U P Root PathX ltac:(rewrite Run;exact Time)Sponge DispatchOrder B80 AfterLog LayoutX KeyGap eq_refl PL LogEnd BA ltac:(lia)Nib(Yka input ctxt s0 k sys _ head D Root SelfPath)SP(proj2 Fences)_).
exact(YhJq head cell dir floor packet stop input ctxt s0 k sys x lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D U P Root PathX ltac:(rewrite Run;exact Time)Sponge SP B80 AfterLog LayoutX LogsX Sx eq_refl PL LogEnd BA ltac:(lia)Nib(Yka input ctxt s0 k sys _ head D Root SelfPath) (ex_intro _ _ SelfPath)InputFloor(proj1 Fences) (proj2 Fences)). }
destruct(classic((w2n op=241 \/w2n op=242)))as[Code|NotPaidLaunch].
{ pose proof(proj1 LocalAt)as AtHead.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))as SelfPath.
destruct(Y8g start head x lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)AtHead)as(JointX&Copy&Safe).
destruct(Yn4 input ctxt s0 k beacon lower D U P ltac:(pose proof(Yay _ _ _ _ First);lia)Beacon)as(payload&hdr0&out0&cnt&_&Nib&SP&LocalPl&_).
pose proof(proj2(YhI3 input ctxt s0 k beacon lower pl D U P Beacon ltac:(pose proof(Yay _ _ _ _ First);lia)Local))as InputFloor.
unfold Ya in LocalPl,Local;rewrite Local in LocalPl;injection LocalPl as<-.
pose proof Pair as((_&_&PL&_) & (idx&hp&key&j&hdr&tab0&_&_&J&_&_&_&LogEnd&BA&_) &_).
rewrite Journal in J;injection J as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
unfold w2w in Fetch.
destruct SnapshotAt as(ReadX&LogsX&kb&Kpl&StableX&LayoutX).
exact(YhYH cell dir floor packet stop(w2n op)input ctxt s0 k sys head x y lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart(Qaw.Yac guestAst _ s0 D)U P Root SelfPath Hit ltac:(rewrite Run;exact Time)AtHead Sponge KeyGap Code Fetch RunD AfterLog B80 JointX(proj1 Ox)ReadX LayoutX LogsX SP eq_refl PL LogEnd BA ltac:(lia)Nib InputFloor(proj1 Fences) (proj2 Fences) (conj Ix Ox)). }
destruct(classic((w2n op=244 \/w2n op=250)))as[Code|NotQuietLaunch].
{ pose proof(proj1 LocalAt)as AtHead.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))as SelfPath.
destruct(Y8g start head x lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)AtHead)as(JointX&Copy&Safe).
destruct(Yn4 input ctxt s0 k beacon lower D U P ltac:(pose proof(Yay _ _ _ _ First);lia)Beacon)as(payload&hdr0&out0&cnt&_&Nib&SP&LocalPl&_).
pose proof(proj2(YhI3 input ctxt s0 k beacon lower pl D U P Beacon ltac:(pose proof(Yay _ _ _ _ First);lia)Local))as InputFloor.
unfold Ya in LocalPl,Local;rewrite Local in LocalPl;injection LocalPl as<-.
pose proof Pair as((_&_&PL&_) & (idx&hp&key&j&hdr&tab0&_&_&J&_&_&_&LogEnd&BA&_) &_).
rewrite Journal in J;injection J as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
unfold w2w in Fetch.
destruct SnapshotAt as(ReadX&LogsX&kb&Kpl&StableX&LayoutX).
pose proof(proj2 LocalAt)as JointY.
destruct JointY as(_& (evY&rY&aaY&akY&_&_&_&_&LY) &_).
destruct(proj1 LY)as(stopB&_&_&_&HpB&AlB&LimB&_).
exact(YhYO cell dir floor packet stop(w2n op)input ctxt s0 k sys head x y lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart(Qaw.Yac guestAst _ s0 D)U P Root SelfPath Hit ltac:(rewrite Run;exact Time)AtHead Sponge KeyGap Code Fetch RunD AfterLog B80 JointX(proj1 Ox)ReadX LayoutX SP(ex_intro _ stopB(conj HpB(conj AlB LimB)))PL InputFloor ltac:(lia)ltac:(lia)BA(proj2 Fences)Nib(conj Ix Ox)). }
destruct(classic(160<=w2n op<=164/\ YgDJ x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)))as[(Range&LogReady)|NotLog].
{ pose proof(proj1 LocalAt)as AtHead.
destruct(YhVa start sys head x y lower(w2n op)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address(w2n packet+96)Mstart(Qaw.Yac guestAst _ s0 D)U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))Hit ltac:(rewrite Run;exact Time)AtHead Range Fetch RunD AfterLog(proj1 Fences)(proj2 Fences)Ix Sx Ox Lx LogReady)as(Post&Sy&Ly).
exact Post. }
destruct(N.eq_dec(w2n op)64)as[Hash|NotHash].
{ unfold w2w in Fetch;rewrite Hash in Fetch.
pose proof Pair as((_&_&PL&_) & (idx&hp&key&j&hdr&tab0&_&_&J&_&_&_&LogEnd&BA&_) &_).
rewrite Journal in J;injection J as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
destruct(YhVY start head x y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address(w2n packet+96) (path_mapped _ _ _ _ Mh Hit)PL B80 AfterLog LogEnd BA ltac:(lia)Mstart(reached_trans _ _ _ _ _ _ Seen Hit)Fetch RunD Ix Sx Ox Lx)as(Post&Sy&Ly).
exact Post. }
destruct(N.eq_dec(w2n op)93)as[Code|Other].
2:{ destruct(classic((Yk4 op \/w2n op=92) \/Ynd x(w2n op)))as[Kind|Rest].
2:{ assert(Case:YH7(w2n op))by exact(YgBG x op ltac:(tauto)NotHash ltac:(tauto)No).
exfalso.
pose proof(proj1 LocalAt)as AtHead.
destruct(Y8g start head x lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)AtHead)as(JointX&Copy&Safe).
assert(NoMem:~Ynd x(w2n op))by(intro Rmem;exact(Rest(or_intror Rmem))).
assert(NoLog:~(160<=w2n op<=164)).
{ intro Range;apply NotLog;refine(conj Range _).
exact(YgLS x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) (proj1(proj1(proj2 SnapshotAt)))). }
apply NotCreateLaunch.
exact(after_storage_cases _(YhVt _(YgGu x _ Other(YgE6 x _ NoMem Case)Safe) (fun Kind=>NotSelf(or_intror Kind)))NoLog(fun Self=>NotSelf(or_introl Self)) (fun LoadOp=>NotStorage LoadOp) (fun StoreOp=>NotWrite StoreOp) (fun SD=>Not255 SD) (fun Qop=>NotQuietLaunch Qop) (fun Pop=>NotPaidLaunch Pop)). }
pose proof(YAa input ctxt s0 k beacon lower pl D U P Beacon ltac:(pose proof(Yay _ _ _ _ First);lia)Local)as Digits.
destruct(Yf09 input ctxt s0 k beacon lower pl D U P Beacon ltac:(pose proof(Yay _ _ _ _ First);lia)Local)as(Payload&KeyFloor).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit(reached_trans _ _ _ _ _ _ Head Hit)))as PathX.
pose proof Pair as((_&_&PL&_) & (idx&hp&key&j&hdr&tab0&_&_&J&_&_&_&LogEnd&BA&_) &_).
assert(Interval:Ycr y/\ (forall key,List.In key Yjb ->FLOOKUP(globals y)key=FLOOKUP(globals x)key) /\ FLOOKUP(globals y)(Yag true)=FLOOKUP(globals x)(Yag true) /\ (forall key,List.In key Qb4l.rollback_counter_keys ->FLOOKUP(globals y)key=FLOOKUP(globals x)key) /\ forall top a,Yn x top ->(w2n pl<=w2n a \/(w2n a+16<=w2n pl/\w2n YG<=w2n a/\Yf0A head a)) ->w2n a+8<=w2n top ->YgJl bs log a ->memory y a=memory x a).
{ pose proof(proj1 Ix)as(top&_&_&_&Ptr&_&Max&_).
destruct Kind as[Ar|MemoryCode].
- destruct(YgJz input ctxt s0 k sys x y op bs pl tx msg fence first _ log D Mstart Root PathX Ar Fetch RunD Digits KeyFloor PL KeyGap(proj1 Ix)Sx)as(Sy&Keys&Index&Counters&Mem).
refine(conj Sy(conj Keys(conj Index(conj Counters _)))).
intros h a H L Z Safe;unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
destruct L as[L|(Gap&Frontier&Work)];[exact(Mem a L(N.le_trans _ _ _ Z Max)Safe)|].
destruct(proj1(Yf0C input ctxt s0 k sys driver head a D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)))Work)as(Da&Ka).
destruct(YgJz input ctxt s0 k sys x y op bs a tx msg fence first _ log D Mstart Root PathX Ar Fetch RunD Da Ka ltac:(lia)KeyGap(proj1 Ix)Sx)as(_&_&_&_&MemA).
exact(MemA a(N.le_refl _) (N.le_trans _ _ _ Z Max)Safe).
- destruct(YhYB input ctxt s0 k sys head x y lower(w2n op)top bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)D Mstart U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))Hit ltac:(rewrite Run;exact Time) (proj1 LocalAt)Ptr Max Sx MemoryCode Fetch RunD)as(Sy&Keys&Index&Counters&Mem).
refine(conj Sy(conj Keys(conj Index(conj Counters _)))).
intros h a H L Z Safe;unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
destruct L as[L|(_&L&_)];apply Mem;lia. }
destruct Interval as(Sy&Keys&Index&Counters&Mem).
rewrite Journal in J;injection J as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
destruct(evaluate_invariants _ _ _ _ RunD)as(Dom&_&Byte&_).
destruct(YhVZ head x y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address(w2n packet+96) (path_mapped _ _ _ _ Msys PathX)PL B80 AfterLog LogEnd BA ltac:(lia)Keys Index Counters Dom Byte Mem Ix Ox Lx)as(Post&Ly).
exact Post. }
unfold w2w in Fetch;rewrite Code in Fetch.
destruct(YgPG input ctxt s0 k sys x y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first lower first(n2w 0)address(w2n packet+96)D Mstart(Qaw.Yac guestAst _ s0 D)Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit(reached_trans _ _ _ _ _ _ Head Hit)))Cut U P AfterLog Sx(proj2(proj1 Ox)) (proj1(proj1 Ox))Lx Fetch RunD)as(Ly&PairD&Saved&Sy&Fy&Wy).
assert(Iy:Inv y).
{ pose proof Pair as(_& (idx&hp&key&j&hdr&tab0&_&_&J&_&_&_&LogEnd&BA&_) &_).
rewrite Journal in J;injection J as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
exact(PairD buf cell dir floor packet stop eq_refl ltac:(lia)ltac:(lia)Ix). }
destruct(Yf09 input ctxt s0 k beacon lower pl D U P Beacon ltac:(pose proof(Yay _ _ _ _ First);lia)Local)as(Payload&KeyFloor).
pose proof(YgPH input ctxt s0 k driver sys head x y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first cell D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))KeyFloor Pair Journal(proj2 Ox)Saved)as Ky.
exact(conj Iy(conj(conj Wy Fy)Ky)). }
assert(PrefixReady:forall edge,lower<=edge ->YBa start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)edge ->Yrc head edge -> (forall z,Qbq.driver_prefix head z ->Yan Yar z=true ->edge<clock z ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z/\ Snapshot z/\ YO2 start(Yj z)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first) /\ (edge=lower ->((forall x,reached driver head Yz x ->Snapshot x) /\ (forall z,Qbq.driver_prefix head z ->Yan Yar z=true ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z/\Live z)) /\ (forall x y,reached driver head Yz x ->evaluate(Yz,x)=(None,y) ->Ycr y/\Live y))).
{ intros edge LeEdge Past Credit.
destruct(YgMj input ctxt s0 k beacon sys fin rv lower bs head msg D Beacon First EntryFrame SysBs U P Run Time(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))SlotHead)as(dst&ToDst&DstEnd&MsgFit).
assert(L0:Live head).
{ destruct(Packets child)as(prior&R&Fl&_);exists prior;exact(conj R Fl). }
pose proof(YAa input ctxt s0 k beacon lower pl D U P Beacon ltac:(pose proof(Yay _ _ _ _ First);lia)Local)as Digits.
destruct(Yn4 input ctxt s0 k beacon lower D U P ltac:(pose proof(Yay _ _ _ _ First);lia)Beacon)as(payload&hdr0&out0&cnt&_&Nib&SP&LocalPl&_).
pose proof Local as Lpl;unfold Ya in LocalPl,Lpl;rewrite Lpl in LocalPl;injection LocalPl as<-.
pose proof Pair as((_&_&PL&_) & (idx&hp&key&j&hdr&tab0&_&_&J&_&_&_&LogEnd&BA&_) &_).
rewrite Journal in J;injection J as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
refine(YhVx input ctxt s0 k lower edge beacon sys fin rv after launch launched head endrun ret child bs pl rows n bo arr tx log buf msg fence first packet stop address cell dir floor dst Snapshot D U P Beacon First EntryFrame Time Run At Visit Call Head Drive Active Quiet Group Local PL B80 AfterLog ltac:(lia) (proj2 Fences)L0 ToDst DstEnd MsgFit LeEdge Past Credit SP Nib Digits ltac:(lia)BA ltac:(lia)Addr ltac:(lia)Len KeyGap(conj Joint(conj Orders(fun _ _=>eq_refl)))_).
intros kb Kpl Stable C A SeedC.
assert(Recovered:forall a b,edge<=clock b ->YgLE head(fun x=>C x/\Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x)a b ->C a ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop a ->Yal bs tx/\Ye2 bs tx msg fence first a/\ YfY a bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) /\ Yfk bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a/\(edge<clock b ->Yx0 a msg)).
{ intros a b Later History Ca Ga.
pose proof Ca as(_&_&_&_&_&_&_&_&_&_& (_&_&_&_&_& (hpL&_&_&_&_&_&Limit&Bt&Tf&Fm&Mf&Fh&BsL&TsL&_) &_) &_).
assert(DispatchOrder:Yal bs tx)by(split;[apply YlI|];lia).
destruct(YhXg bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)head a b C(Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop) (fun x y Frame Cx Gx=>conj(YjO start x y bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb B80 AfterLog Frame Cx) (Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Frame Gx))Ca Ga(YgLX head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Placed RootFields L0)History)as[(pre&PathPre&OnPre&FramePre&LtPre&All)|(traceCut&TraceBound&PriorStates&PriorLogs&Loss)].
{ pose proof(YhXh bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k sys head lower edge(clock pre)kb(Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop)dst D U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))ltac:(rewrite Run;exact Time)Sponge KeyGap Seen LeEdge ltac:(lia)Credit B80 AfterLog Past(fun z Pz Lz=>proj1(All z Pz Lz)) (fun z Pz Lz=>proj2(All z Pz Lz)) (fun x Gx=>proj2(proj1(proj2 Gx))) (fun x Gx=>proj1(proj1(proj2 Gx))) (proj1 Fences) (proj2 Fences)ltac:(intros z Gz;exists cell,dir,floor,packet,stop;split;[reflexivity|split;[exact Fit|]];split;[exact Len|];split;[lia|split;[exact BA|split;[lia|exact(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z(dec_clock z)eq_refl Gz)]]])ltac:(intros z Gz;exists head,cell,dir,floor,packet,stop;split; [exact(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z(dec_clock z)eq_refl Gz)|split;[lia|split;[exact BA|split;[lia|exact Addr]]]])SP Nib Kpl PL Stable ToDst DstEnd SlotHead Marks(match Meter with ex_intro _ depth Hdepth=>YgX2 head depth(proj1 Hdepth)end) (match Meter with ex_intro _ depth Hdepth=>YgWi bs tx msg fence first head depth(proj1 Hdepth)end)DispatchOrder)as ReadAll.
pose proof(ReadAll pre PathPre OnPre(N.le_refl _))as ReadPre.
pose proof(Yog bs tx msg fence first(dec_clock pre)a FramePre ReadPre)as ReadA.
pose proof(Ywx bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre a FramePre(proj2(All pre PathPre(N.le_refl _))))as GoodA.
destruct(Past pre PathPre OnPre ltac:(lia))as(_&_&JointPre).
pose proof(YpP bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock pre)a FramePre JointPre)as JointA.
refine(conj DispatchOrder(conj ReadA(conj GoodA(conj JointA _)))).
intro StrictAfter.
refine(YhXi pre a msg FramePre _).
refine(YhXe start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb(clock pre-1)input ctxt s0 k sys lower Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)KeyGap D eq_refl Seen Mh Mstart Digits PL SP Kpl Nib ltac:(lia)BA ltac:(lia)DispatchOrder Len ltac:(lia) (match Meter with ex_intro _ depth Hdepth=>ex_intro _ depth(proj1 Hdepth)end)_(proj1 Fences) (proj2 Fences)Fit B80 AfterLog LogLow Addr pre PathPre OnPre ltac:(lia)).
{ intros z Pz Onz Tz;destruct(All z Pz ltac:(lia))as((Cz&Gz) &GoodZ).
refine(conj Cz(conj Gz(conj GoodZ(conj(Past z Pz Onz ltac:(lia)) (conj(Yog bs tx msg fence first(dec_clock z)z eq_refl(ReadAll z Pz Onz ltac:(lia)))_))))).
pose proof(Qcm.Ycl head z Pz)as LoopZ.
split;[|exact(conj(Credit z Pz Onz ltac:(lia)) (Stable _ _ LoopZ))].
exact(Qci.Ymi start z Yb9 lower Mstart(Qaw.Yac guestAst _ s0 D)U P eq_refl(reached_trans _ _ _ _ _ _ Seen LoopZ)ltac:(lia)). }
}
exfalso.
assert(EarlierBound:edge<traceCut)by lia.
assert(Filtered:Ygoc bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)head traceCut C(YhWE bs pl tx msg head)).
2:{ destruct(YgvD bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k sys head lower edge traceCut traceCut kb(Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop) (YhWE bs pl tx msg head)dst D U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))ltac:(rewrite Run;exact Time)Sponge KeyGap Seen LeEdge EarlierBound(N.le_refl _)Credit B80 AfterLog Past PriorStates PriorLogs(fun x Gx=>proj2(proj1(proj2 Gx))) (fun x Gx=>proj1(proj1(proj2 Gx))) (proj1 Fences) (proj2 Fences)ltac:(intros z Gz;exists cell,dir,floor,packet,stop;split;[reflexivity|split;[exact Fit|]];split;[exact Len|];split;[lia|split;[exact BA|split;[lia|exact(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z(dec_clock z)eq_refl Gz)]]])ltac:(intros z Gz;exists head,cell,dir,floor,packet,stop;split; [exact(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z(dec_clock z)eq_refl Gz)|split;[lia|split;[exact BA|split;[lia|exact Addr]]]])SP Nib Kpl PL Stable ToDst DstEnd SlotHead Marks(match Meter with ex_intro _ depth Hdepth=>YgX2 head depth(proj1 Hdepth)end) (match Meter with ex_intro _ depth Hdepth=>YgWi bs tx msg fence first head depth(proj1 Hdepth)end)DispatchOrder Filtered)as(ReadAll&Between).
refine(YhXf start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb(clock b)traceCut input ctxt s0 k sys lower Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)KeyGap D eq_refl Seen Mh Mstart Digits PL SP Kpl Nib ltac:(lia)BA ltac:(lia)DispatchOrder Len ltac:(lia) (N.lt_le_incl _ _ TraceBound) (match Meter with ex_intro _ depth Hdepth=>ex_intro _ depth(proj1 Hdepth)end)_(proj1 Fences) (proj2 Fences)Fit B80 AfterLog LogLow Addr _).
{ intros z Pz Onz Tz;destruct(PriorStates z Pz ltac:(lia))as(Cz&Gz).
refine(conj Cz(conj Gz(conj(PriorLogs z Pz Tz) (conj(Past z Pz Onz ltac:(lia)) (conj(ReadAll z Pz Onz Tz)_))))).
pose proof(Qcm.Ycl head z Pz)as LoopZ.
split;[|exact(conj(Credit z Pz Onz ltac:(lia)) (Stable _ _ LoopZ))].
exact(Qci.Ymi start z Yb9 lower Mstart(Qaw.Yac guestAst _ s0 D)U P eq_refl(reached_trans _ _ _ _ _ _ Seen LoopZ)ltac:(lia)). }
refine(YhWM start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb traceCut Mh Fit B80 AfterLog LogLow Addr _).
refine(YgvF bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start head traceCut edge C _ Mh EarlierBound Past _).
apply YhWH;exact Between. }
refine(YhWF bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k sys head lower edge traceCut kb cell dir floor packet stop dst D U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))ltac:(rewrite Run;exact Time)ltac:(lia)KeyGap B80 AfterLog LeEdge EarlierBound Past Credit Kpl PL Stable SP Nib(proj2(Yf09 input ctxt s0 k beacon lower pl D U P Beacon ltac:(pose proof(Yay _ _ _ _ First);lia)Local))ltac:(lia)BA ltac:(lia)Addr ltac:(lia)Len ToDst DstEnd MsgFit(fun x Px E=>proj2(PriorStates x Px(N.lt_le_incl _ _ E)))_).
refine(Ygos bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k head lower edge traceCut kb D U P Seen SP PL B80 AfterLog LeEdge EarlierBound Past Credit _).
refine(Ygon bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k head lower edge traceCut kb Ygok Ygoo D U P Seen B80 AfterLog LeEdge EarlierBound Past(Ygop input ctxt s0 k D)_).
refine(Ygol bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k head edge traceCut kb D Seen Stable KeyGap B80 AfterLog EarlierBound(fun x Pr On Lt=>proj1(Past x Pr On Lt))_).
refine(Ygog bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k head edge traceCut kb D Seen Digits PL Mh B80 AfterLog EarlierBound(fun x Pr On Lt=>proj1(Past x Pr On Lt))_).
exact Loss. }
split.
{ intros a b q SiteA Later History Ca Ga.
destruct(Recovered a b Later History Ca Ga)as(_&ReadA&GoodA&_).
exact(conj ReadA(conj GoodA(ex_intro _ kb(conj Kpl(conj(Stable _ _ SiteA)Ca))))). }
split;[|split].
3:{ intros a b op LogDispatchSite Fetch LogDispatchBody LogDispatchBound Orig Test Pending LogDispatchSelf Missing History Ca Ga.
pose proof(Ygx4 start head a b lower edge bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)LeEdge(N.lt_le_incl _ _ LogDispatchBound)Orig Past Credit)as AtHead.
destruct(Recovered a b(N.lt_le_incl _ _ LogDispatchBound)History Ca Ga)as(DispatchOrder&ReadA&GoodA&JointA&_).
destruct(classic(w2n op=255))as[SelfDestruct|OtherOpcode].
{ intros _ _ _ _ _.
unfold w2w in Fetch;rewrite SelfDestruct in Fetch.
exact(YhS5 input ctxt s0 k sys head a b lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart(Qaw.Yac guestAst _ s0 D)U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))LogDispatchSite ltac:(rewrite Run;exact Time)AtHead Sponge Fetch LogDispatchBody AfterLog B80 JointA(proj1(proj2 Ga))ReadA GoodA Ca). }
destruct(classic(w2n op=71))as[SelfBalance|NotSelf].
{ intros _ _ _ _ _.
unfold w2w in Fetch;rewrite SelfBalance in Fetch.
exact(YhS8 input ctxt s0 k sys head a b lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart(Qaw.Yac guestAst _ s0 D)U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))LogDispatchSite ltac:(rewrite Run;exact Time)AtHead Sponge Fetch LogDispatchBody AfterLog B80 JointA(proj1(proj2 Ga))ReadA Ca). }
destruct(classic(w2n op=84))as[Code84|Not84].
{ intros _ _ _ _ _.
unfold w2w in Fetch;rewrite Code84 in Fetch.
exact(proj2(proj2(proj2(YhS3 input ctxt s0 k lower sys head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address(w2n packet+96)kb D Mstart(Qaw.Yac guestAst _ s0 D)U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))LogDispatchSite ltac:(rewrite Run;exact Time)AtHead JointA SP Nib PL B80 AfterLog ltac:(lia)BA ltac:(lia)KeyGap Kpl Fetch LogDispatchBody Ga(Stable _ _ LogDispatchSite)ReadA Ca)))). }
destruct(classic(w2n op=85))as[Code85|Not85].
{ intros _ _ _ _ _.
unfold w2w in Fetch;rewrite Code85 in Fetch.
exact(proj2(proj2(proj2(YhS4 input ctxt s0 k lower sys head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address(w2n packet+96)kb D Mstart(Qaw.Yac guestAst _ s0 D)U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))LogDispatchSite ltac:(rewrite Run;exact Time)AtHead JointA SP Nib PL B80 AfterLog ltac:(lia)BA ltac:(lia)KeyGap Kpl Fetch LogDispatchBody Ga(Stable _ _ LogDispatchSite)Addr ltac:(lia)Len ReadA Ca)))). }
intros ActiveA Gb Not93 _ _.
destruct(classic(w2n op=244 \/w2n op=250))as[QuietOp|NotQuiet].
{ destruct(proj1(proj1 Gb))as(stopB&_&_&_&HpB&AlB&LimB&_).
exact(YhS1(w2n op)input ctxt s0 k sys head a b lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart(Qaw.Yac guestAst _ s0 D)U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))LogDispatchSite ltac:(rewrite Run;exact Time)AtHead Sponge KeyGap QuietOp Fetch LogDispatchBody AfterLog B80 JointA(proj1(proj2 Ga))ReadA Ca SP(ex_intro _ stopB(conj HpB(conj AlB LimB)))). }
destruct(classic(w2n op=241 \/w2n op=242))as[PaidOp|NotPaid].
{ exact(YhS2(w2n op)input ctxt s0 k sys head a b lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart(Qaw.Yac guestAst _ s0 D)U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))LogDispatchSite ltac:(rewrite Run;exact Time)AtHead Sponge KeyGap PaidOp Fetch LogDispatchBody AfterLog B80 JointA(proj1(proj2 Ga))ReadA Ca GoodA SP). }
enough(Cases:w2n op=240 \/w2n op=245).
{ refine(YhJF(w2n op)input ctxt s0 k sys head a b lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart(Qaw.Yac guestAst _ s0 D)U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))LogDispatchSite ltac:(rewrite Run;exact Time)AtHead Sponge KeyGap Cases Fetch LogDispatchBody AfterLog B80 JointA(proj1(proj2 Ga))ReadA Ca GoodA SP _).
refine(YhJO(w2n op)input ctxt s0 k sys a b lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart U P Root(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))LogDispatchSite)ltac:(rewrite Run;exact Time)Sponge DispatchOrder B80 AfterLog Ca KeyGap _).
refine(YhJQ(w2n op)input ctxt s0 k sys a b lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart U P Root(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))LogDispatchSite)ltac:(rewrite Run;exact Time)Sponge DispatchOrder B80 AfterLog Ca KeyGap _).
exact(YhJR input ctxt s0 k sys a lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D U P Root(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))LogDispatchSite)ltac:(rewrite Run;exact Time)Sponge SP B80 AfterLog Ca GoodA(proj1 ActiveA)). }
assert(NoLog:~(160<=w2n op<=164)).
{
intro Range;destruct(Missing Range)as[Heap Bad].
pose proof(YgLQ start a bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb Ca Heap Bad)as Obs.
exact(YgLU a bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) (proj1 GoodA)(proj1(proj2 GoodA))Obs). }
pose proof(proj2 Pending)as Bytes.
clear - Bytes Not84 Not85 Not93 NotSelf OtherOpcode NoLog NotQuiet NotPaid.
change(List.In(w2n op) (71::84::85::93::160::161::162::163::164::240::241::242::244::245::250::255::nil)%list)in Bytes.
cbn[List.In]in Bytes;repeat destruct Bytes as[CodeByte|Bytes];try contradiction;lia. }
- intros x y Ax Done R T Orig FOrigin Other Go History Cx(Ix&Ox) (Sx&Lx).
destruct(Recovered x y(N.lt_le_incl _ _ T)History Cx(conj Ix Ox))as(KeyOrderX&ReadX&LogsX&_&ClearX).
pose proof FOrigin as(pre&Pr&On&FrameFin&CutFin&BeforeFin).
pose proof(Past pre Pr On ltac:(lia))as Earlier.
pose proof(YhXp input ctxt s0 k lower sys head pre x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb D Mstart Root(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))Ax)U P ltac:(rewrite Run;exact Time)PL B80 AfterLog ltac:(lia)BA ltac:(lia)SP Nib(Yka input ctxt s0 k sys _ head D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)))KeyOrderX(proj1 Fences) (proj2 Fences)Fit LogLow Addr FrameFin BeforeFin(conj Ix Ox)Lx Cx Earlier ReadX(ClearX T)LogsX y)as Create.
assert(RetSites:YhY9 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start x y).
{ destruct(Yg9S bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first x start(Y4x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock pre)x FrameFin(conj(proj1(proj2(proj2 Earlier))) (proj1(proj2(proj2(proj2 Earlier)))))) (Yt9 start pre x FrameFin BeforeFin(proj1(proj2 Earlier))))as(J&Links).
exact(YhYR head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start x y ReadX(YRR x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first J)Links(YhYS head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start kb x y Create)). }
destruct Orig as(z0&z&Pz0&Oz0&IterZ&Oz&_&ZFrame&ZTime&_).
pose proof(Qbq.prefix_next head z0 z Pz0 Oz0 IterZ)as Pz.
destruct(Past z Pz Oz ltac:(lia))as(SepZ&BankZ&_).
pose proof(Yt9 start pre x FrameFin BeforeFin(proj1(proj2 Earlier)))as SelX.
destruct(Yg94 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y(path_mapped _ _ _ _ Mh Ax)Sx Lx Fit B80 AfterLog LogLow Addr(proj1 Fences)(proj2 Fences)(conj Ix Ox)Done R(Yg9L head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start pre x y FrameFin SelX Sx(proj1(proj1 Ox))Lx(proj1 Earlier) (YhYC head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start x y z Pz Oz ZFrame ZTime SepZ BankZ RetSites)))as((Gy&_) & [Stop|Ay]).
{ contradiction. }
split;[|exact Gy].
exact(YgWJ start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb x y(path_mapped _ _ _ _ Mh Ax)(conj Ix Ox)Lx Fit B80 AfterLog LogLow Addr Done R Go(proj1 Fences)(proj2 Fences) (ex_intro _ pre(conj FrameFin(conj BeforeFin Earlier))) (proj1 Ay)Cx(YhXk start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb x y ReadX(ClearX T)Create)).
- intros x y op Hit Fetch RunD TimeD Origin No SnapshotX Cx(Ix&Ox) (Sx&Lx).
assert(LocalXY:LocalDispatch x y).
{ split.
- exact(Ygx4 start head x y lower edge bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)LeEdge ltac:(lia)Origin Past Credit).
- destruct Origin as(pre&next&Pr&On&Iter&OnNext&_&FrameY&ClockY&_).
exact(YpP bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock next)y FrameY(proj2(proj2(Past next(Qbq.prefix_next head pre next Pr On Iter)OnNext ltac:(lia))))). }
exact(FullDispatch x y op Hit Fetch No RunD ltac:(lia)Ix Sx Ox Lx LocalXY SnapshotX). }
  assert(ByCut:YhCg start head bs pl rows n bo arr tx log buf msg fence first packet address(fun z=>Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z/\ Snapshot z)lower).
{ intros edge LeEdge Past Credit;split.
2:{ intro Snap.
assert(OrderX:Yal bs tx).
{ pose proof(proj1 Joint)as(hpX&_&_&_&_&_&LimX&BtX&TfX&FmX&MfX&FhX&_).
split;[apply YlI|];lia. }
destruct(Yn4 input ctxt s0 k beacon lower D U P ltac:(pose proof(Yay _ _ _ _ First);lia)Beacon)as(payload&hdr0&out0&cnt&_&Nib&SP&LocalPl&_).
pose proof Local as Lpl;unfold Ya in LocalPl,Lpl;rewrite Lpl in LocalPl;injection LocalPl as<-.
pose proof Pair as((_&_&PL&_) & (idx&hp&key&j&hdr&tab0&_&_&J&_&_&_&LogEnd&BA&_) &_).
rewrite Journal in J;injection J as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
pose proof(YAa input ctxt s0 k beacon lower pl D U P Beacon ltac:(pose proof(Yay _ _ _ _ First);lia)Local)as Digits.
assert(L0:Live head).
{ destruct(Packets child)as(prior&R&Fl&_);exists prior;exact(conj R Fl). }
destruct(YhVu input ctxt s0 k lower beacon sys fin rv after launch launched head endrun ret child bs pl rows n bo arr tx log buf msg fence first packet stop address D U P Beacon First EntryFrame Time Run At Visit Call Head Drive Active Quiet Group Local PL B80 AfterLog ltac:(lia) (proj2 Fences)L0)as(kb&Kpl&Stable&_).
pose proof(proj2(YhI3 input ctxt s0 k beacon lower pl D U P Beacon ltac:(pose proof(Yay _ _ _ _ First);lia)Local))as InputFloor.
  assert(BothSteps:YhDy start head edge bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)YhDT/\ YhCi bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first YhDT head edge).
{ refine(YhPg start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address edge input ctxt s0 k sys lower D eq_refl Mstart Mh U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))ltac:(rewrite Run;exact Time)SP Nib(Yka input ctxt s0 k sys _ head D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)))PL B80 AfterLog LogEnd BA ltac:(lia)KeyGap Addr ltac:(lia)Len OrderX Fit LogLow(proj1 Fences) (proj2 Fences)LeEdge InputFloor Past Credit(match Meter with ex_intro _ depth Hdepth=>ex_intro _ depth(proj1 Hdepth)end)_).
intros z Pz Onz Tz;destruct(Snap z Pz Onz Tz)as(Gz&ReadZ&GoodZ&KeysZ).
refine(conj Gz(conj(Past z Pz Onz Tz)(conj ReadZ(conj _(conj(Credit z Pz Onz Tz)(conj GoodZ KeysZ)))))).
exact(Qci.Ymi start z Yb9 lower Mstart(Qaw.Yac guestAst _ s0 D)U P eq_refl(reached_trans _ _ _ _ _ _ Seen(Qcm.Ycl head z Pz))ltac:(lia)). }
destruct BothSteps as(PacketStep&Reads).
pose proof(YhDz start head edge bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k sys lower cell dir floor packet stop D eq_refl Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)SP Nib LogEnd BA ltac:(lia)KeyGap B80 AfterLog eq_refl(proj1 Fences) (proj2 Fences)LeEdge Past Credit Snap PL PacketStep)as Post255.
assert(Packet84:YhDv start head edge bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)YhCx).
{ refine(YhZ6 start head edge bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k sys lower cell dir floor packet stop D eq_refl Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)SP Nib ltac:(lia)BA ltac:(lia)KeyGap B80 AfterLog Addr ltac:(lia)Len LeEdge Past Credit _ PL Post255).
intros x Pr On Lt;destruct(Snap x Pr On Lt)as(Gx&Targets&Pack&KeysX).
refine(conj Gx(conj Targets(conj Pack(conj _ KeysX)))).
intro Tick.
refine(YhXe start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb(clock x-1)input ctxt s0 k sys lower Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)KeyGap D eq_refl Seen Mh Mstart Digits PL SP Kpl Nib ltac:(lia)BA ltac:(lia)OrderX Len ltac:(lia) (match Meter with ex_intro _ depth Hdepth=>ex_intro _ depth(proj1 Hdepth)end)_(proj1 Fences) (proj2 Fences)Fit B80 AfterLog LogLow Addr x Pr On ltac:(lia)).
intros z Pz Onz Tz;destruct(Snap z Pz Onz ltac:(lia))as(Gz&ReadZ&GoodZ&kbZ&_&KeyZ&Cz).
pose proof(Qcm.Ycl head z Pz)as LoopZ.
rewrite(Stable _ _ LoopZ)in KeyZ;injection KeyZ as<-.
refine(conj Cz(conj Gz(conj GoodZ(conj(Past z Pz Onz ltac:(lia)) (conj ReadZ _))))).
split;[|exact(conj(Credit z Pz Onz ltac:(lia)) (Stable _ _ LoopZ))].
exact(Qci.Ymi start z Yb9 lower Mstart(Qaw.Yac guestAst _ s0 D)U P eq_refl(reached_trans _ _ _ _ _ _ Seen LoopZ)ltac:(lia)). }
clear kb Kpl Stable.
assert(PacketsAt:YhCd start head edge bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
{ pose proof(YhY7 start head edge bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k sys lower D eq_refl Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)Sponge B80 AfterLog LeEdge Past Credit ltac:(intros x Pr On Lt;destruct(Snap x Pr On Lt)as(Gx&Targets&_&KeysX);exact(conj(proj2(proj1(proj2 Gx)))KeysX)) (proj1(proj2(proj2(proj1 Pair))))Packet84)as PacketRest.
refine(YhDw start head edge bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k sys lower D eq_refl Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)Sponge B80 AfterLog LeEdge Past Credit _ PacketRest).
intros x Pr On Lt;destruct(Snap x Pr On Lt)as(Gx&Targets&_&kb&_&_&Layout).
exact(conj(proj2(proj1(proj2 Gx))) (conj Targets(ex_intro _ kb Layout))). }
split;[exact PacketsAt|].
pose proof(YhYU start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)lower input ctxt s0 k sys edge D eq_refl Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))ltac:(rewrite Run;exact Time)U P AfterLog B80 KeyGap Sponge LeEdge Past Credit(fun x Pr On Lt=>proj1(proj2(proj2(Snap x Pr On Lt))))PacketsAt)as WritersAt.
pose proof(YhDV input ctxt s0 k sys head lower edge bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)cell dir floor packet stop D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)B80 AfterLog SP Nib PL LogEnd BA ltac:(lia)eq_refl(proj1 Fences) (proj2 Fences) (fun y Pr On T=>proj2(PathAt edge LeEdge WritersAt y Pr On T))LeEdge Past Credit Snap Reads)as Read255.
pose proof(YhDS input ctxt s0 k sys head lower edge bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)cell dir floor packet stop D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)B80 AfterLog SP Nib PL ltac:(lia)BA ltac:(lia)Addr ltac:(lia)Len KeyGap LeEdge Past Credit ltac:(intros x Pr On Lt;destruct(Snap x Pr On Lt)as(Gx&Targets&_&KeysX);exact(conj Gx(conj Targets KeysX)))Read255)as Read85.
pose proof(YhDP input ctxt s0 k sys head lower edge bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)cell dir floor packet stop D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)B80 AfterLog SP Nib PL ltac:(lia)BA ltac:(lia)KeyGap LeEdge Past Credit ltac:(intros x Pr On Lt;destruct(Snap x Pr On Lt)as(Gx&Targets&_&KeysX);exact(conj Gx(conj Targets KeysX)))Read85)as Read84.
pose proof(YhCz input ctxt s0 k sys head lower edge bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)B80 AfterLog LeEdge Past Credit ltac:(intros x Pr On Lt;destruct(Snap x Pr On Lt)as(Gx&Targets&_&kb&_&_&Layout);exact(conj(proj2(proj1(proj2 Gx))) (ex_intro _ kb Layout)))Read84)as ReadRest.
refine(YhCk input ctxt s0 k sys head lower edge bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)Sponge OrderX LeEdge Past Credit _ ReadRest).
intros x Pr On Lt;destruct(Snap x Pr On Lt)as(Gx&Targets&_).
exact(conj(proj2(proj1(proj2 Gx)))Targets). }
intros z Pr On Lt.
destruct(proj1(PrefixReady edge LeEdge Past Credit)z Pr On Lt)as(Gz&Sn&_).
exact(conj Gz Sn). }
assert(Paid:Funded).
{
destruct(Yn4 input ctxt s0 k beacon lower D U P ltac:(pose proof(Yay _ _ _ _ First);lia)Beacon)as(payload&hdr0&out0&cnt&_&Nib&SP&LocalPl&_).
pose proof Local as Lpl;unfold Ya in LocalPl,Lpl;rewrite Lpl in LocalPl;injection LocalPl as<-.
pose proof Pair as((_&_&PL&_) & (idx&hp&key&j&hdr&tab0&_&_&J&_&_&_&LogEnd&BA&_) &_).
rewrite Journal in J;injection J as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
assert(MsgLow:w2n msg+176<=scratchStart).
{ destruct(proj1 Joint)as(h&o&f&w&_&_&Cap&_&_&_&MF&FH&_).
change(w2n h<=scratchStart)in Cap;lia. }
pose proof(proj1 Joint)as(hpX&_&_&_&_&_&LimX&BtX&TfX&FmX&MfX&FhX&_).
assert(DispatchOrder:Yal bs tx)by(split;[apply YlI|];lia).
pose proof(YhCh start head bs pl rows n bo arr tx log buf msg fence first packet address(fun z=>Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z/\ dispatch_snapshot start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)z)lower cell dir floor stop(fun z Data=>Data)ByCut)as PaidCut.
pose proof(YhCZ start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address(fun z=>Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z/\ dispatch_snapshot start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)z)lower input ctxt s0 k sys D eq_refl Mstart Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)PL B80 AfterLog SP KeyGap DispatchOrder ltac:(intros z(Gz&ReadZ&LogZ&keyZ&_&_&LayoutZ);exact(conj Gz(conj ReadZ(conj LogZ(ex_intro _ keyZ LayoutZ)))))PaidCut)as LaunchSteps.
pose proof(Yh7j start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address(fun z=>Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z/\ dispatch_snapshot start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)z)lower input ctxt s0 k sys D eq_refl Mstart Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)PL B80 AfterLog SP DispatchOrder ltac:(intros z(Gz&ReadZ&LogZ&keyZ&_&_&LayoutZ);exact(conj Gz(conj ReadZ(conj LogZ(ex_intro _ keyZ LayoutZ)))))LaunchSteps)as WriterSteps.
pose proof(Yh7g start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address(fun z=>Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z/\ dispatch_snapshot start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)z)lower input ctxt s0 k sys D eq_refl Mstart Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)PL B80 AfterLog ltac:(lia)BA ltac:(lia)SP Nib DispatchOrder Fit LogLow Addr(proj1 Fences)(proj2 Fences) (fun z Data=>conj(proj1 Data)(conj(proj1(proj2 Data))(proj1(proj2(proj2 Data)))))WriterSteps)as CleanupSteps.
pose proof(Yh6k start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address(fun z=>Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z/\ dispatch_snapshot start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)z)lower Fit MsgLow B80 AfterLog LogLow Addr(fun z Pr Data=>conj(path_mapped _ _ _ _ Mstart(reached_trans _ _ _ _ _ _ Seen(Qcm.Ycl head z Pr))) (conj(proj1 Data)(proj1(proj2(proj2 Data)))))CleanupSteps)as StoreSteps.
refine(Yh6e start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)_ lower input ctxt s0 k sys D eq_refl Mstart Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))ltac:(rewrite Run;exact Time)SP Nib PL B80 KeyGap AfterLog ltac:(lia)BA U P _ StoreSteps).
intros z(Gz&Readable&_&Layout).
split;[exact(proj1(proj2 Readable))|split;[|exact Layout]].
exists cell,dir,floor,packet,stop;split;[exact Gz|lia]. }
assert(Resolve:(forall x y,reached driver head Ybo x ->Ya x(strlit "done")(n2w 1) ->evaluate(Ybo,x)=(None,y) ->lower<=clock y ->YeuC head x y ->~YeuT x ->Inv x ->Ycr x ->driver_orders bs pl bo msg tx head x ->Live x ->(Funded ->YhY9 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start x y) ->Yg93 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y)).
{ intros x y Ax Done R TimeY Origin Other Ix Sx Ox Lx SnapshotAt.
destruct(Coupled(or_intror Paid))as(Pack&_).
pose proof(PathAt lower(N.le_refl _)Pack)as Prefixes.
pose proof Origin as(pre&Prefix&On&Frame&Cl&CutX).
destruct(Prefixes pre Prefix On(N.le_trans _ _ _ TimeY Cl))as(Sep&Bank).
pose proof(Yt9 start pre x Frame CutX Bank)as Selected.
exact(Yg9L head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start pre x y Frame Selected Sx(proj1(proj1 Ox))Lx Sep(YhYA head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start x y endrun ret lower(proj1 Mh)Drive Ax Done R TimeH Prefixes(SnapshotAt Paid))). }
assert(Ready:Funded ->((forall x,reached driver head Yz x ->Snapshot x) /\ (forall z,Qbq.driver_prefix head z ->Yan Yar z=true ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z/\Live z)) /\ (forall x y,reached driver head Yz x ->evaluate(Yz,x)=(None,y) ->Ycr y/\Live y)).
{ intro Steps;destruct(FundedPast Steps)as(Past&Credit).
exact(proj2(PrefixReady lower(N.le_refl _)Past Credit)eq_refl). }
assert(Complete:forall x y(op:word 8),reached driver head Yz x ->eval x Yaq=Some(ValWord(w2w op)) ->~Yfd x op ->evaluate(Yz,x)=(None,y) ->lower<=clock y ->Inv x ->Ycr x ->driver_orders bs pl bo msg tx head x ->Live x -> (Inv y/\driver_orders bs pl bo msg tx head y) /\Ycr y/\(~Yetu x ->Live y)).
{ intros x y op Hit Fetch No RunD TimeD Ix Sx Ox Lx.
split;[exact(FullDispatch x y op Hit Fetch No RunD TimeD Ix Sx Ox Lx(FullLocal x y Hit RunD Paid) (proj1(proj1(Ready Paid))x Hit))|].
destruct(proj2(Ready Paid)x y Hit RunD)as(Sy&Ly);exact(conj Sy(fun _=>Ly)). }
destruct(Restore(fun x y Ax Done R TimeY Origin Other Ix Sx Ox Lx=>Yg94 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y(path_mapped _ _ _ _ Mh Ax)Sx Lx Fit B80 AfterLog LogLow Addr(proj1 Fences)(proj2 Fences)(conj Ix Ox)Done R(Resolve x y Ax Done R TimeY Origin Other Ix Sx Ox Lx(fun Steps=>YhYT head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start x y(proj2(proj1(Ready Steps))))))Complete)as(EndInv&Pub& (Order&Fields) &Early&Observed&Returned).
split;[exact Early|split].
{ intros h z r SeenH CallH.
assert(h=head)by exact(YXI sys h head(proj1 Msys)SeenH(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))).
subst h;rewrite Drive in CallH;injection CallH as _<-;exact Observed. }
pose proof(system_builder_buffer_order _ _ _ _ _ _ Geo)as ArrBufPrep.
pose proof Prior as(_& (iP&hP&kP&jP&hdP&tP&_&_&_&_&_&_&_&BAP&_) &_).
pose proof(JournalBound log Journal)as EnvLogPrep.
pose proof(YhgS input ctxt s0 k beacon sys fin lower bs pl rows n bo arr cell rv after msg tx log buf floor tab D Beacon First EntryFrame U P Time Run Pair Cell At Msg Warm Journal Geo Sponge ltac:(pose proof Prior as((_&PLow&PL&_) &_);lia)KeyGap ltac:(lia) (YyY _ _ _ _ _ _ Empty InitBand)BandSnap)as PrepBand.
assert(Below:w2n buf<=scratchStart).
{ destruct Group as(h&os&fs&ws&_&_&Max&_&TxEnd&Gap&MsgEnd&FEnd&_).
change(w2n h<=scratchStart)in Max;pose proof(system_builder_buffer_bound _ _ _ _ _ _ Geo);lia. }
assert(Tlaunch:lower<=clock launch)by(pose proof(Y6u _ _ _ _ Head);pose proof(evaluate_clock _ _ _ _ Drive);lia).
destruct(FundedPast Paid)as(ScanPast&ScanCredit).
pose proof(proj1(PrefixReady lower(N.le_refl _)ScanPast ScanCredit))as ScanReady.
assert(BandReady:Ygf head bs tab ->Ye7 head bs(YCP buf) ->Ypm head endrun bs tab log buf/\Ye7 endrun bs(YCP buf)).
{ intros Em Snap.
pose proof(system_builder_buffer_order _ _ _ _ _ _ Geo)as ArrBuf.
pose proof(system_builder_buffer_bound _ _ _ _ _ _ Geo)as BufTx.
pose proof Prior as(_& (i0&h0&k0&j0&hd0&t0&_&_&_&_&_&_&_&BA&_) &_).
pose proof(JournalBound log Journal)as EnvLog.
assert(BsLow:88<=w2n bs)by(pose proof Prior as((_&PLow&PL&_) &_);lia).
pose proof(YhcG head bs tx msg fence first _ buf HeadGroup Orders ltac:(pose proof Em as(_&_&Bt&Tk);lia)ltac:(lia)ltac:(lia)Snap)as Extra.
apply(Yhfo head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address tab endrun ret lower Mh Drive TimeH Fit BsLow ltac:(lia)ltac:(lia)ltac:(lia)AfterLog Addr Em Extra).
- intros x Pr On Lt;exact(proj2(proj1(Ready Paid))x Pr On).
- intros x y Pr On Step Again Lt Ix.
pose proof(evaluate_clock _ _ _ _ Step)as Txy;change(clock y<=clock x-1)in Txy.
destruct(ScanPast x Pr On ltac:(lia))as(_&_&JointX).
destruct JointX as(_& (ev&rec&_&_&Fr&Bound&Gap&St&_) &_).
assert(Plx:Ycr x)by(exists ev,rec;exact(conj Fr(conj Bound(conj Gap St)))).
destruct(Yfe x On)as(w&Enter&Pos&Cl).
pose proof(Qcm.Ycl head x Pr)as Loop.
pose proof(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Seen Loop) (while_body_run _ _ _ w Enter Pos Cl))as Inside.
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Enter Pos Cl))as InDriver.
pose proof(YAa input ctxt s0 k beacon lower pl D U P Beacon ltac:(pose proof(Yay _ _ _ _ First);lia)Local)as DigitsBand.
destruct(Yf09 input ctxt s0 k beacon lower pl D U P Beacon ltac:(pose proof(Yay _ _ _ _ First);lia)Local)as(_&KeyFloorBand).
pose proof Pair as((_&_&PLBand&_) &_).
assert(FundingBand:Yvk start head x lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
{ exists lower,x;split;[lia|split;[exact Pr|split;[exact On|split;[lia|exact(conj eq_refl(conj ScanPast ScanCredit))]]]]. }
destruct(ScanReady x Pr On ltac:(lia))as((_& (WarmX&FieldsX) &_) & (ReadBandX&GoodLogX&kbX&LowX&KeyX&LayoutX) &_).
destruct(ScanPast x Pr On ltac:(lia))as(SepX&BankX&LiveX).
destruct(Yn4 input ctxt s0 k beacon lower D U P ltac:(pose proof(Yay _ _ _ _ First);lia)Beacon)as(payload&hdr0&out0&cnt&_&NibBand&SPBand&LocalPl&_).
unfold Ya in LocalPl,Local;rewrite Local in LocalPl;injection LocalPl as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
pose proof(proj1(ScanReady y(Qbq.prefix_next _ _ _ Pr On Step)Again Lt))as PostBand.
destruct(proj1(proj1 PostBand))as(stopB&_&_&_&HpB&AlB&LimB&_).
destruct(ScanPast y(Qbq.prefix_next _ _ _ Pr On Step)Again Lt)as(_&_&JointY).
destruct JointY as(_& (evY&recY&_&_&FrY&BoundY&GapY&StY&_) &_).
assert(Ply:Ycr y)by(exists evY,recY;exact(conj FrY(conj BoundY(conj GapY StY)))).
destruct(proj2(proj1(Ready Paid))x Pr On)as(GxBand&LiveBand).
assert(OrderBand:Yal bs tx)by(pose proof(proj1(proj1 GxBand))as(hpX&_&_&_&_&_&MaxBand&LimX&BtX&TfX&FmX&MfX&FhX&_);split;[apply YlI|];lia).
assert(SafeBand:Yx0 x msg).
{ assert(L0:Live head).
{ destruct(Packets child)as(prior&R&Fl&_);exists prior;exact(conj R Fl). }
destruct(YhVu input ctxt s0 k lower beacon sys fin rv after launch launched head endrun ret child bs pl rows n bo arr tx log buf msg fence first packet stop address D U P Beacon First EntryFrame Time Run At Visit Call Head Drive Active Quiet Group Local PLBand B80 AfterLog ltac:(lia) (proj2 Fences)L0)as(kb0&Kpl&Stable&_).
rewrite(Stable _ _ Loop)in KeyX;injection KeyX as<-.
refine(YhXe start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb0(clock x-1)input ctxt s0 k sys lower Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)KeyGap D eq_refl Seen Mh Mstart DigitsBand PLBand SPBand Kpl NibBand ltac:(lia)BA ltac:(lia)OrderBand Len ltac:(lia) (match Meter with ex_intro _ depth Hdepth=>ex_intro _ depth(proj1 Hdepth)end)_(proj1 Fences) (proj2 Fences)Fit B80 AfterLog LogLow Addr x Pr On ltac:(lia)).
intros z Pz Onz Tz;destruct(ScanReady z Pz Onz ltac:(lia))as(Gz& (ReadZ&GoodZ&kbZ&_&KeyZ&Cz) &_).
pose proof(Qcm.Ycl head z Pz)as LoopZ.
rewrite(Stable _ _ LoopZ)in KeyZ;injection KeyZ as<-.
refine(conj Cz(conj Gz(conj GoodZ(conj(ScanPast z Pz Onz ltac:(lia)) (conj ReadZ _))))).
split;[|exact(conj(ScanCredit z Pz Onz ltac:(lia)) (Stable _ _ LoopZ))].
exact(Qci.Ymi start z Yb9 lower Mstart(Qaw.Yac guestAst _ s0 D)U P eq_refl(reached_trans _ _ _ _ _ _ Seen LoopZ)ltac:(lia)). }
pose proof(YhfQ input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kbX tab D Mstart Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit(reached_trans _ _ _ _ _ _ Head InDriver)))U P ltac:(rewrite Run;exact Time)PLBand B80 AfterLog ltac:(lia)BA ltac:(lia)SPBand NibBand(Yka input ctxt s0 k sys _ head D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)))OrderBand(proj1 Fences) (proj2 Fences)Fit LogLow Addr GxBand LiveBand LayoutX(ScanPast x Pr On ltac:(lia))ReadBandX SafeBand GoodLogX Em ltac:(lia)ltac:(lia) (Yhfh input ctxt s0 k lower sys head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kbX tab D Mstart(Qaw.Yac guestAst _ s0 D)Root U P ltac:(rewrite Run;exact Time)PLBand B80 AfterLog ltac:(lia)BA ltac:(lia)SPBand NibBand(Yka input ctxt s0 k sys _ head D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)))OrderBand Em BsLow KeyGap ltac:(lia)ltac:(lia)Fit Addr))as FinishBand.
pose proof(Yhf5 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address tab x y(path_mapped _ _ _ _ Mh Loop)GxBand LiveBand Ply Fit BsLow ltac:(lia)KeyGap ltac:(lia)ltac:(lia)AfterLog Addr Em(YhfI head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address tab start x y(path_mapped _ _ _ _ Mh Loop)GxBand LiveBand Fit BsLow ltac:(lia)KeyGap ltac:(lia)ltac:(lia)AfterLog Addr(proj1 Fences) (proj2 Fences)Em SepX BankX LiveX ReadBandX FinishBand))as CleanupBand.
pose proof(Yhez input ctxt s0 k sys lower x y bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kbX head(Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab D Mstart(Qaw.Yac guestAst _ s0 D)Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))InDriver U P ltac:(rewrite Run;exact Time)Sponge(conj WarmX FieldsX)SPBand FundingBand GoodLogX ltac:(lia)ReadBandX ltac:(lia)AfterLog LayoutX SepX BankX LiveX ltac:(lia)Em KeyGap ltac:(lia)ltac:(lia)CleanupBand)as NoCreate.
pose proof(YheN input ctxt s0 k sys lower x y bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kbX head(Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab D Mstart(Qaw.Yac guestAst _ s0 D)Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))InDriver U P ltac:(rewrite Run;exact Time)Sponge(conj WarmX FieldsX)SPBand FundingBand GoodLogX ltac:(lia)ReadBandX ltac:(lia)AfterLog LayoutX SepX BankX LiveX ltac:(lia)Em KeyGap ltac:(lia)ltac:(lia)NoCreate)as NoPaid.
pose proof(YheC input ctxt s0 k sys lower x y bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kbX head(Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab D Mstart(Qaw.Yac guestAst _ s0 D)Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))InDriver U P ltac:(rewrite Run;exact Time)Sponge(conj WarmX FieldsX)SPBand FundingBand(ex_intro _ stopB(conj HpB(conj AlB LimB)))ReadBandX ltac:(lia)AfterLog LayoutX SepX BankX LiveX ltac:(lia)Em KeyGap ltac:(lia)ltac:(lia)NoPaid)as NoQuiet.
pose proof(Yhdx input ctxt s0 k sys lower x y bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kbX head(Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit(reached_trans _ _ _ _ _ _ Head InDriver)))U P ltac:(rewrite Run;exact Time)Sponge(conj WarmX FieldsX)GoodLogX ReadBandX ltac:(lia)AfterLog LayoutX SepX BankX LiveX BsLow Em KeyGap ltac:(lia)ltac:(lia)NoQuiet)as NoDestruct.
pose proof(Yhdd input ctxt s0 k sys lower x y bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kbX head(Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab cell dir floor packet stop D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit(reached_trans _ _ _ _ _ _ Head InDriver)))U P ltac:(rewrite Run;exact Time)SPBand NibBand(ex_intro _ _(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))) (proj1(ScanReady x Pr On ltac:(lia)))ltac:(lia)BA ltac:(lia)Addr ltac:(lia)Len KeyX LowX PLBand ReadBandX ltac:(lia)AfterLog LayoutX SepX BankX LiveX(ScanCredit x Pr On ltac:(lia))Em KeyGap ltac:(lia)ltac:(lia)NoDestruct)as NoSstore.
pose proof(YhdP input ctxt s0 k sys lower x y bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kbX head(Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab cell dir floor packet stop D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit(reached_trans _ _ _ _ _ _ Head InDriver)))U P ltac:(rewrite Run;exact Time)SPBand NibBand(ex_intro _ _(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))) (proj1(ScanReady x Pr On ltac:(lia)))ltac:(lia)BA ltac:(lia)KeyX LowX PLBand ReadBandX ltac:(lia)AfterLog LayoutX SepX BankX LiveX(ScanCredit x Pr On ltac:(lia))Em KeyGap ltac:(lia)ltac:(lia)NoSstore)as NoSload.
pose proof(YhdD input ctxt s0 k sys lower x y bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kbX head(Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit(reached_trans _ _ _ _ _ _ Head InDriver)))U P ltac:(rewrite Run;exact Time)Sponge WarmX ltac:(lia)AfterLog LayoutX SepX BankX LiveX(ScanCredit x Pr On ltac:(lia))BsLow Em KeyGap ltac:(lia)ltac:(lia)NoSload)as NoCopy.
pose proof(Yhd2 input ctxt s0 k sys lower x y bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kbX head(Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit(reached_trans _ _ _ _ _ _ Head InDriver)))U P ltac:(rewrite Run;exact Time)Sponge WarmX ltac:(lia)AfterLog LayoutX SepX BankX LiveX BsLow Em KeyGap ltac:(lia)ltac:(lia)NoCopy)as NoBalance.
pose proof(Yhfj input ctxt s0 k sys lower x y bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kbX head(Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit(reached_trans _ _ _ _ _ _ Head InDriver)))U P ltac:(rewrite Run;exact Time)Sponge FieldsX ltac:(lia)AfterLog LayoutX SepX BankX LiveX ReadBandX Em KeyGap ltac:(lia)ltac:(lia)NoBalance)as NoSelf.
pose proof(Yhfm start sys head x y lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) (Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab Mstart(Qaw.Yac guestAst _ s0 D)U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))InDriver ltac:(rewrite Run;exact Time)FundingBand ltac:(lia) (proj1(proj1 GoodLogX))Em ltac:(lia)NoSelf)as NoLogs.
pose proof(Yhcs input ctxt s0 k sys head x y lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) (Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab kbX D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit(reached_trans _ _ _ _ _ _ Head InDriver)))U P Cut ltac:(lia)AfterLog FieldsX KeyX LowX PLBand LayoutX SepX BankX LiveX(ScanCredit x Pr On ltac:(lia))Em ltac:(lia)NoLogs)as RestBand.
pose proof(Yhcj input ctxt s0 k sys head x y lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) (Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab D Mstart U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))InDriver ltac:(rewrite Run;exact Time)FundingBand DigitsBand KeyFloorBand PLBand Sponge Plx Em KeyGap ltac:(lia)ltac:(lia)ltac:(left;left;left;right;right;right;right;right;split;reflexivity)ltac:(left;left;apply active_key_region)RestBand)as WritersBand.
exact(Yhce input ctxt s0 k head x y bs tx msg fence first(Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab log buf D Inside(path_mapped _ _ _ _ Mh Loop)Plx Em ltac:(lia)ltac:(lia)ltac:(lia)ltac:(left;left;left;right;right;right;right;right;split;reflexivity)Step Ix WritersBand). }
destruct(Yhfs input ctxt s0 k lower sys after tailfin launch launched child head endrun bs tab log buf D U P Root At Child Visit Call Active Quiet Head Tlaunch E ltac:(pose proof(system_builder_buffer_order _ _ _ _ _ _ Geo);destruct Prior as(_& (i0&h0&k0&j0&hd0&t0&_&_&_&_&_&_&_&BA&_) &_);lia)Below(YyY _ _ _ _ _ _ Empty InitBand)PrepBand BandReady)as(KeptBand&RowBand).
pose proof Pair as(_& (idxB&hpB&kbB&jB&hdrB&tabB&_&_&_&_&_&_&_&BAend&_) &_).
destruct(YhcJ sys after tailfin bs pl rows n bo arr tx log buf cell dir floor msg fence first _ env tab Geo BAend(JournalBound log Journal)Room Empty EndInv InitBand KeptBand RowBand)as(K24&Kenv&Slab&Bound&Em).
pose proof(YhRj input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after tailfin child msg D Out Site U P Time Run Pair Cell At Msg Child)as PM.
assert(LowBo:w2n bo+88<=w2n msg).
{ pose proof Prior as(_& (idx&h&key&j&hdr&t0&_&_&_&_&_&_&_&BA&_) &_).
pose proof(proj1 EndInv)as(_&_&_&_&_&_&_&_&TX&FM&_).
pose proof(system_builder_buffer_bound _ _ _ _ _ _ Geo).
pose proof(system_builder_buffer_order _ _ _ _ _ _ Geo);lia. }
assert(K32:memory tailfin(bo+n2w 32)%w=memory after(bo+n2w 32)%w).
{ apply KeptBand;left.
pose proof(JournalBound log Journal).
pose proof(system_builder_buffer_order _ _ _ _ _ _ Geo).
rewrite Yo by(pose proof(w2n_lt msg);lia);lia. }
split;[|split;[split|exact(PM env ltac:(lia)Kenv)]].
2:{ exact(PM(bo+n2w 24)%w ltac:(rewrite Yo by(pose proof(w2n_lt msg);lia);lia)K24). }
2:{ exact(PM(bo+n2w 32)%w ltac:(rewrite Yo by(pose proof(w2n_lt msg);lia);lia)K32). }
assert(Clear:forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->lower<clock x ->Ygwr x packet).
{ apply(Ygwu start head bs pl rows n bo arr tx log buf address msg fence first(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop lower);[|exact Len| |].
- destruct(YhVq after head(proj1 Ma)(reached_trans _ _ _ _ _ _ Visit Head))as(post&Prepared).
destruct(YgzN input ctxt s0 k lower beacon sys fin rv after post launch launched head endrun ret child bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop D U P Beacon First EntryFrame Time Run At Prepared Visit Call Head Drive Active Quiet Group)as(ws&lo&hi&item&_&_&_&_&Cache&_).
pose proof(proj1 Joint)as(_&_&_&_&_&_&_&BT&TF&FM&_).
exact(Ygws head bs packet ws item Cache ltac:(lia)).
- intros x Pr On Lt;destruct(ScanReady x Pr On Lt)as(Gx& (_&_&kb&_&_&Layout) &_).
exact(conj(path_mapped _ _ _ _ Mh(Qcm.Ycl head x Pr)) (conj(proj1(proj1 Gx))(ex_intro _ kb Layout))).
- intros x y Pr On Step Again Lt.
pose proof(evaluate_clock _ _ _ _ Step)as Ck;change(clock y<=clock x-1)in Ck.
destruct(ScanReady x Pr On ltac:(lia))as(Gx&Sx&_).
destruct(ScanReady y(Qbq.prefix_next _ _ _ Pr On Step)Again Lt)as(Gy&Sy&_).
intros ClearX Header NoCache.
destruct Sx as(ReadX&GoodX&kb&Kpl&KeyX&LayoutX).
destruct Sy as(_&_&kb2&_&KeyY&LayoutY).
pose proof(Yap _ _(proj1(proj2(proj2 evm_startup_checks))) (YR,dec_clock x) (YJ _ _(proj1 Mh)_ _(Qcm.Ycl head x Pr))eq_refl _ _ Step)as StableKey.
change(FLOOKUP(globals y)Yeu=FLOOKUP(globals x)Yeu)in StableKey.
rewrite StableKey,KeyX in KeyY;injection KeyY as<-.
pose proof(YAa input ctxt s0 k beacon lower pl D U P Beacon ltac:(pose proof(Yay _ _ _ _ First);lia)Local)as Digits.
destruct(Yn4 input ctxt s0 k beacon lower D U P ltac:(pose proof(Yay _ _ _ _ First);lia)Beacon)as(payload&hdr0&out0&cnt&_&Nib&SP&LocalPl&_).
pose proof Local as Lpl;unfold Ya in LocalPl,Lpl;rewrite Lpl in LocalPl;injection LocalPl as<-.
pose proof Pair as((_&_&PL&_) & (idx&hpScan&key&j&hdr&tab0&_&_&J&_&_&_&LogEnd&BA&_) &_).
rewrite Journal in J;injection J as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
pose proof(proj1 Joint)as(hpX&_&_&_&_&_&LimX&BtX&TfX&FmX&MfX&FhX&_).
assert(OrderScan:Yal bs tx)by(split;[apply YlI|];lia).
refine(Ygyv start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb input ctxt s0 k sys lower x y Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)KeyGap D eq_refl Seen Mh Mstart Digits PL SP Kpl Nib LogEnd BA ltac:(lia)OrderScan Len Fit B80 AfterLog Addr Pr On Step Again _ LayoutY(ScanPast y(Qbq.prefix_next _ _ _ Pr On Step)Again Lt)LogLow(proj1 Fences)(proj2 Fences)ltac:(lia)ScanPast ScanCredit Gy ClearX NoCache).
refine(conj LayoutX(conj Gx(conj GoodX(conj(ScanPast x Pr On ltac:(lia))(conj ReadX(conj _(conj(ScanCredit x Pr On ltac:(lia))KeyX))))))).
exact(Qci.Ymi start x Yb9 lower Mstart(Qaw.Yac guestAst _ s0 D)U P eq_refl(reached_trans _ _ _ _ _ _ Seen(Qcm.Ycl head x Pr))ltac:(lia)). }
assert(BothExit:Yh2b tailfin bs pl rows n bo arr tx log buf msg fence first packet/\ exists ep fin0,mapped ep/\Yh2z bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(cache_safe_row tailfin)ep(w2n packet+96) /\ evaluate(YoT,ep)=(None,fin0) /\Yj tailfin=Yj fin0).
{ apply(Yh33 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address endrun tailfin ret lower Mh Drive E TimeH Fit B80 AfterLog LogLow Addr);[|intros x Pr On Lt ws item C b0 len(Seg&_);exact(Clear x Pr On Lt ws item C b0 len Seg)].
intros x Pr On Lt;destruct(FundedPast Paid)as(Past&Credit).
destruct(proj1(PrefixReady lower(N.le_refl _)Past Credit)x Pr On Lt)as(Gx& (_&_&kb&_&_&Layout) &_).
exact(conj Gx(conj(proj2(proj2(proj1(Ready Paid))x Pr On))(ex_intro _ kb Layout))). }
destruct BothExit as(ExitCache&Selected).
destruct(Build Selected EndInv Pub(conj(conj(or_intror Slab)(conj Bound Em))Order)Fields)as(b&final&hp&outer&sources&R&Done&Frame&Dir&Nil&SafeRows&Close).
destruct(Yh43 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Time Run Pair Cell)as(a2&f2&c2&b2&p2&A2&T2&B2&O2&D2&E2&K2&G2).
destruct(Yh46 sys after tailfin before a2 f2 b2 child c2 packet p2(proj1 Msys)At Child Tail Name A2 T2 B2 O2 D2 E2 K2 G2)as(DomPub&BytePub&KeepPub&KeysPub).
assert(ExitIndex:YcO tailfin bs).
{ apply(YhgT head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address endrun tailfin ret lower Mh Drive E TimeH Fit B80 AfterLog LogLow Addr).
intros x Pr On Lt.
exact(conj(proj1(ScanReady x Pr On Lt))(conj(proj2(proj2(proj1(Ready Paid))x Pr On))(proj2(proj2(ScanPast x Pr On Lt))))). }
pose proof(YhgU tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop(proj1 EndInv) (proj1(proj2(proj1 Prior))) (system_builder_buffer_bound _ _ _ _ _ _ Geo)Fit Len DomPub BytePub KeepPub KeysPub ExitIndex)as AtBuilder.
enough(Joined:Yhbt start sys mark bs arr packet/\YNK sys fin rv bs pl rows n bo arr cell/\Yhbw before fin bs/\(forall a,scan_words start pl bo a ->memory mark a=memory before a))by(split;[exists before,mark,packet;exact(conj Tail(conj Name(conj Inc(proj1 Joined))))|split;[exact(proj1(proj2 Joined))|split;[exact(proj1(proj2(proj2 Joined))Sponge AtBuilder)|exists before,mark;exact(conj Tail(conj Inc(proj2(proj2(proj2 Joined)))))]]]).
apply Close.
pose proof(Yh2c tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop dir(proj1 EndInv) (proj1(proj2(proj1 Prior))) (system_builder_buffer_bound _ _ _ _ _ _ Geo)Fit Len DomPub BytePub KeepPub KeysPub(Yh2d sys after tailfin before child Msys At Child Tail)ExitCache)as SeedData.
split;[left;left;reflexivity|].
split;[exact(Yh2V before b bs pl tx msg fence first _ Frame SeedData)|].
intros Registered.
split;[exact(YhZB tailfin before b bs pl rows n bo arr tx log buf msg fence first packet sources ExitCache SafeRows(proj1(proj2(proj1 Prior)))ltac:(pose proof(proj1 EndInv)as(h0&_&_&_&_&_&_&Bt&Tf&Fm&_);lia)ltac:(pose proof(w2n_lt stop);lia)DomPub BytePub KeepPub(Yh2d sys after tailfin before child Msys At Child Tail)Frame)|].
intros mid Mid Loop Good.
intros u X Hit State Headers LoopU Workspace Cache ScanKB ScanIx.
assert(Here:reached sys_body sys Yba before).
{ eapply reached_child;[exact Tail|rewrite system_incorporate_shape;apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Here(reached_trans _ _ _ _ _ _ R Mid)))as ToMid.
destruct(proj1(proj1 State))as(Y&_&_&_&SourcePeers&Prot).
destruct(Yn4 input ctxt s0 k beacon lower D U P ltac:(pose proof(Yay _ _ _ _ First);lia)Beacon)as(payload&hdr0&out0&cnt&_&Nib&SP&LocalPl&_).
pose proof Local as Lpl;unfold Ya in LocalPl,Lpl;rewrite Lpl in LocalPl;injection LocalPl as<-.
pose proof(Yesh sys bo arr pl rows n bs cell Pair)as((_&_&PL&_) & (idx2&h2&key2&j2&hdr2&tab2&_&_&J2&_&_&_&EndLog&BA&_) &_).
rewrite Journal in J2;injection J2 as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
destruct(YeMf start mid u(proj1 Mstart)ToMid Hit)as(call0&addr0&slot0&_&_&_&Addr0&_).
destruct Cache as(LowPl&ws&item&W&Data&High).
assert(World:FLOOKUP(globals u)(strlit "ws")=Some(ValWord ws)).
{ rewrite(proj2(Yai _ _(proj1 decoder_keeps_ws)YbB mid _ _(YJ _ _(proj1 Mstart)_ _ ToMid)ltac:(vm_compute;reflexivity)Hit));exact W. }
pose proof(Yh48 u ws bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item LoopU Data World(fun _=>High))as BodyData.
split.
2:{ intros dst val RunIdx Post Wt RowsT.
exact(YhcA input ctxt s0 k sys u lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item val dst D Root(reached_trans _ _ _ _ _ _ Here(reached_trans _ _ _ _ _ _ R(reached_trans _ _ _ _ _ _ Mid Hit)))ltac:(rewrite Run;exact Time)U P Nib SP PL ltac:(lia)ltac:(lia) (system_builder_buffer_order _ _ _ _ _ _ Geo) (system_builder_buffer_bound _ _ _ _ _ _ Geo)ltac:(lia) (system_builder_storage_key _ _ _ _ _ _ Geo) (system_builder_buffer_alignment _ _ _ _ _ _ Geo)Workspace ScanKB(ex_intro _ addr0(conj Addr0(ScanIx addr0 Addr0)))Prot SourcePeers LoopU Headers Data World BodyData RunIdx High Post mid W). }
refine(Yh1a start mid u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(scan_words start pl bo)X sources(proj1 Mstart)ToMid Hit ltac:(change(w2n YG)with 2701132496 in Sp;lia)LoopU Prot _).
exact(Yh1h input ctxt s0 k sys u lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources D Root(reached_trans _ _ _ _ _ _ Here(reached_trans _ _ _ _ _ _ R(reached_trans _ _ _ _ _ _ Mid Hit)))ltac:(rewrite Run;exact Time)U P Nib SP PL ltac:(lia)ltac:(lia) (system_builder_buffer_order _ _ _ _ _ _ Geo) (system_builder_buffer_bound _ _ _ _ _ _ Geo)ltac:(lia) (system_builder_storage_key _ _ _ _ _ _ Geo) (system_builder_storage_key_bound _ _ _ _ _ _ Geo)Workspace ScanKB(ex_intro _ addr0(conj Addr0(ScanIx addr0 Addr0)))Prot SourcePeers LoopU(conj Headers BodyData)).
Qed.
Theorem YhgX input ctxt s0 k beacon sys fin lower bs pl rows n bo arr cell env rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO beacon ->Ya beacon(strlit "pl")pl ->Yx1 Yk7 beacon sys ->reached QG.entry_call start sys_body sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(sys_body,sys)=(Some(panSem.Return rv),fin) ->YbT beacon bo arr pl rows n bs cell ->w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->w2n(YD bs)+64<=w2n env ->w2n env+8<=w2n bo -> (forall j,FLOOKUP(globals sys)(strlit "journal")=Some(ValWord j) ->w2n j+YP<=w2n env) ->Yezv sys lower pl bo/\(YhgV start sys bs arr/\YNK sys fin rv bs pl rows n bo arr cell/\YcO fin bs) /\ (YOQ start sys lower(bo+n2w 24)%w/\YOQ start sys lower(bo+n2w 32)%w) /\YOQ start sys lower env.
Proof.
intros D start Beacon Local Entry Root U P Time Run Prior Sp Cell Band Room JournalBound.
destruct(YhgW input ctxt s0 k beacon sys fin lower bs pl rows n bo arr cell env rv D Beacon Local Entry Root U P Time Run Prior Sp Cell Band Room JournalBound)as(A&_& (M&J&L&_) &Rest).
exact(conj A(conj(conj M(conj J L))Rest)).
Qed.
Theorem YhgY input ctxt s0 k beacon sys fin lower bs pl rows n bo arr cell env rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO beacon ->Ya beacon(strlit "pl")pl ->Yx1 Yk7 beacon sys ->reached QG.entry_call start sys_body sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(sys_body,sys)=(Some(panSem.Return rv),fin) ->YbT beacon bo arr pl rows n bs cell ->w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->w2n(YD bs)+64<=w2n env ->w2n env+8<=w2n bo -> (forall j,FLOOKUP(globals sys)(strlit "journal")=Some(ValWord j) ->w2n j+YP<=w2n env) ->Yezv sys lower pl bo/\(YNK sys fin rv bs pl rows n bo arr cell/\YcO fin bs) /\ (YOQ start sys lower(bo+n2w 24)%w/\YOQ start sys lower(bo+n2w 32)%w) /\YOQ start sys lower env.
Proof.
intros D start Beacon Local Entry Root U P Time Run Prior Sp Cell Band Room JournalBound.
destruct(YhgX input ctxt s0 k beacon sys fin lower bs pl rows n bo arr cell env rv D Beacon Local Entry Root U P Time Run Prior Sp Cell Band Room JournalBound)as(A& (_&J) &Rest).
exact(conj A(conj J Rest)).
Qed.
Theorem YhgZ input ctxt s0 k beacon sys fin lower bs pl rows n bo arr cell env rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO beacon ->Ya beacon(strlit "pl")pl ->Yx1 Yk7 beacon sys ->reached QG.entry_call start sys_body sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(sys_body,sys)=(Some(panSem.Return rv),fin) ->YbT beacon bo arr pl rows n bs cell ->w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->w2n(YD bs)+64<=w2n env ->w2n env+8<=w2n bo -> (forall j,FLOOKUP(globals sys)(strlit "journal")=Some(ValWord j) ->w2n j+YP<=w2n env) ->Yezv sys lower pl bo/\YNK sys fin rv bs pl rows n bo arr cell/\ YOQ start sys lower(bo+n2w 24)%w/\YOQ start sys lower env.
Proof.
intros D start Beacon Local Entry Root U P Time Run Prior Sp Cell Band Room JournalBound.
destruct(YhgY input ctxt s0 k beacon sys fin lower bs pl rows n bo arr cell env rv D Beacon Local Entry Root U P Time Run Prior Sp Cell Band Room JournalBound)as(A& (C&_) & (P24&_) &E).
exact(conj A(conj C(conj P24 E))).
Qed.
End QcCj.
Module QcCk.
Import QaH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qfv.
Import extra.
Import option.
Import Qcc Qas.
Import asm.
Import list.
Import alist.
Import ffi.
Import QLe.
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
Import lemmas.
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
Import lemmas.
Import Qb0z.
Local Opaque Yi guestAst.
Strategy opaque[Yrj sys_allowed].
    Lemma catalog_same_frame {F}(s t:state 64 F)bo arr pl rows n bs cell:mapped s ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall hp,Yn s hp ->w2n hp<=w2n Yy) ->YbT s bo arr pl rows n bs cell ->YbT t bo arr pl rows n bs cell.
Proof.
intros Ms Me Ge De Be Hb Ct.
pose proof Ct as(_&_& (hp&_&_&_&_&H&_) &_).
apply(YeAK s t bo arr pl rows n bs cell hp hp Ms H); [unfold Yn in*;rewrite Ge;exact H|split;[lia|exact(Hb hp H)]|exact De|exact Be|intros a _ _ _;now rewrite Me|intros k _;now rewrite Ge|exact Ct].
Qed.
  End QcCk.
Module QcCl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaC Qjm Qb0 Qb6O QaK QbA7 Qbu Qdj QZ Qaa Qao Qau Qab QJ QT Qej.
Open Scope N_scope.
Lemma Yhga {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ak child:Yc8 s bs pl rows n bo arr tx log builder msg fence first ->YH child ->Ybh s child msg ->Yl s msg 152=Word first ->Yl s msg 160=Word ak ->Yep s first ->Yep s ak ->w2n first+88<=w2n ak ->exists hp a b,Yfs s hp child a b/\w2n bs<=w2n(Yq a) /\w2n bs<=w2n(Yq b).
Proof.
intros Group Fr Links AA AK Ea Ek Order.
pose proof Group as(hp&old&fresh&warm&H&Al&Limit&Bs&Tx&Fence&Top&First&_).
assert(A:Y8(memory s)msg 152=first)by(unfold Y8;unfold Yl in AA;now rewrite AA).
assert(K:Y8(memory s)msg 160=ak)by(unfold Y8;unfold Yl in AK;now rewrite AK).
destruct(Yevj s bs pl rows n bo arr tx log builder msg fence first hp(Ycy2 _ _ _ _ _ _ _ _ _ _ _ _ _ Group)H ltac:(now rewrite A)ltac:(now rewrite K))as(other&G).
destruct(Yf6I s hp msg child other G Fr Limit(proj1 Links)(proj2 Links))as(a&b&R).
exists hp,a,b;split;[exact R|];pose proof R as(Pa&Pb&_).
rewrite Pa,Pb,(proj1 Links),(proj2 Links),A,K;lia.
Qed.
Lemma Yhgb {F}(s x:state 64 F)child rec:Yg8 s child ->YH child ->w2n rec+104<=w2n child ->globals x=globals s -> (forall addr,addr<>(rec+n2w 24)%w ->memory x addr=memory s addr) ->Yg8 x child.
Proof.
intros(base&height&cap&fp&top&Ptr&Height&Cap&Rest)Fr Gap Gl Keep.
pose proof(proj1(proj2 Fr))as Top;change(w2n child+280<=2965299200)in Top.
assert(W:forall off,off<=232 ->Yl x child off=Yl s child off).
{ intros off Bound;unfold Yl;apply Keep;intro E;apply(f_equal w2n)in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
exists base,height,cap,fp,top;rewrite !W by lia;rewrite Gl;auto 8.
Qed.
End QcCl.
Module QcCm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaqr Qjf QiS Qdg QF5 QZT QxB Qca Qao QZ QG QJ QT.
Import QcQ Qar QcF Q1K.
Open Scope N_scope.
Import Q1K.
Definition Yhgc {F}(start en:state 64 F):Prop:=forall ev msg a,reached QG.entry_call start Ya1 en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yl en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->YH ev ->Yd9 ev ->scratchStart<=w2n a ->Yhw en ev a ->YZ en ->Yeq(w2n a)(globals en) ->forall cell,w2n a<w2n cell ->Ydy8 ev cell ->YdyB en cell.
End QcCm.
Module QcCn.
Import Qas QaV Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qc7 QU QaS ProtectedGlobal.
Import Parameters.
Import QQ QY Qgy Qg4 QaX QG Qa5 Qae Qad.
Import SourceSemantics.
Import Qac Qah QaT QaL Qaa QG.
Import lemmas.
Import Qaw QZ QU Qaa Qdh Qac Qhf Qan Qcv Qgr Qag QbY Qab Qau Qcg Qfw Qa8 Qcw Qat.
Import alignment.
Import QbG QbC Qcq Qcv Qhp QhG QcY QcX.
Import alignment.
Import QvQ Qj9 Qai1 Qjb QuP.
Import Qcg.
Import QbU QZs QacC QER.
Import QgT QadB.
Import Qair Qais Q5L QadC Qait QEC QFK Qaa QacG Qail QAs Qjm Qb0 Qbu Qbj Qcl QacI QIR QaK QxH Qaim Qain Qaio Qaip Qacf Qace Qach Qacj Qaic QIk QbG QaC.
Import QN QT QJ Qaf QaM Qag Qc7 QU QaS ProtectedGlobal.
Import QG QQ QY Qgy Qg4 QaX Qa5 Qae Qad Qac Qah QaT QaL Qaw QZ Qan Qdh QbY.
Import Qhp QhG QcY QcX Qh7 Qbk QjY QbL Qyo.
Import QQl QWe QkG.
Import QZU QacQ Qacb QDn Qacc.
Import Qau Qdl Qg7 QbC Qbb Qb0o Qcw Qat QUK QDg Qa9 QQf QEi QBo QhA Qbm Qmm QacH Q7e QacK QacM QacN Qca Qao Qlh Q2s QMu Qoz QTO QaP Qhl Qeg Qhx Qj7 QBa QaH Qfv.
Import FrameIterationWork QfG.
Import QTP Qgb.
Import asm.
Import QbL QND QpL QjY Qrl Qbb.
Import ffi.
Import Qzk Qex QvO Qa6 Qa3 Qa4 QhS Qdu.
Import QF5 QxB QWM QaMt.
Import QcN Qfk Qj1 Qcv QaS QbU Qb0o Q7l QND QDm QMu Q9I Qck QEC Qod QkG Qjm Qb0 QxH Qbu.
Import QacN QZU Qair Qb0p Q6P QaV.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Theorem Yhgd input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ya3 st bs pl rows n bo arr tx log builder ->w2n YG<=w2n bs ->Ya st(strlit "addr")target ->96<=w2n target ->w2n target+20<=w2n bs ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(block_lookup_tail,st))) ->Ya sys(strlit "target")target ->memory last target=memory st target.
Proof.
intros D start Sys Site U P G Floor Addr Low High Run Time Target.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(Yqn _ _ st last target rv(reached_root _ _) (proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtL&Read&Exit)].
- change(memory(Yj last)target=memory st target);now rewrite Eq.
- assert(MarkG:Ya3 en bs pl rows n bo arr tx log builder)by(change(Ya3(Yj en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Ms).
destruct(Yd3m en fin bs pl rows n bo arr tx log builder target v Me MarkG Low High Key Mark)as(Fin&Kept).
assert(Gw:Ya3 before bs pl rows n bo arr tx log builder)by(change(Ya3(Yj before)bs pl rows n bo arr tx log builder);rewrite Next;exact Fin).
pose proof(reached_trans _ _ _ _ _ _ Site AtL)as AtW;pose proof(YaP _ _ _ _ AtL)as End;rewrite Read in End;cbn[snd]in End.
destruct(Y7b start sys target M(Yac _ _ _ D)Sys Target)as(post&nib&_&Nib&Nlo&Sp&_&Post&_).
pose proof(YJ _ _(proj1 M)_ _ Sys)as Cs.
assert(Cp:code post=Yi)by(rewrite<-(YlT _ _ _ _ Post);exact Cs).
assert(N:FLOOKUP(globals before)YaG=Some(ValWord nib)).
{ rewrite(proj2(Yai _ _(proj1 nibble_key_checked) (Yh guestFn_process_unchecked_system_transaction)sys after_block_read before Cs ltac:(vm_compute;reflexivity)AtW)), (proj2(Yai _ _(proj1 nibble_key_checked)YD8 post _ _ Cp ltac:(vm_compute;reflexivity)Post));exact Nib. }
destruct Gw as(hp&old&fresh&Hp&_&Hi&BsFit&TxFit&_).
pose proof(reached_trans _ _ _ _ _ _ Sys AtW)as Root.
assert(W:memory done_ target=memory before target).
{ apply(YkG before done_ target rv(YJ _ _(proj1 M)_ _ Root));[|exact Read].
apply(initialized_witness_word input ctxt s0 k before done_ hp nib target lower rv D Root Hp Hi ltac:(lia)N Nlo Sp U P Read ltac:(lia)). }
change(memory(Yj last)target=memory st target);rewrite Exit;change(memory done_ target=memory st target);rewrite W.
change(memory(Yj before)target=memory st target);rewrite Next;change(memory fin target=memory st target).
rewrite(Kept(n2w 88)(w2n bs+80-88)target);[change(memory(Yj en)target=memory st target);now rewrite Entry|left;unfold YbC;right;right;right;right;right;auto|unfold YC;change(w2n(n2w 88:word 64))with 88;lia].
Qed.
  Theorem Yhge input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)target rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->YaW st bs tx msg fence first owns ->w2n YG<=w2n bs ->Ya st(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcM target 20 a ->exists b len,owns b len/\YC b len a) ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(block_lookup_tail,st))) ->YaW last bs tx msg fence first owns.
Proof.
intros D start Sys Site U P G Floor Addr Fit Query Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(Yqn _ _ st last target rv(reached_root _ _) (proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtL&Read&Exit)].
- change(YaW(Yj last)bs tx msg fence first owns);rewrite Eq;exact G.
- assert(MarkG:YaW en bs tx msg fence first owns)by(change(YaW(Yj en)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Ms).
destruct(Yd3t en fin bs pl rows n bo arr tx log builder msg fence first owns Cover target v Me MarkG Fit Query Key Mark)as(Fin&Kept).
assert(Gw:YaW before bs tx msg fence first owns)by(change(YaW(Yj before)bs tx msg fence first owns);rewrite Next;exact Fin).
pose proof(reached_trans _ _ _ _ _ _ Site AtL)as AtW;pose proof(YaP _ _ _ _ AtL)as End;rewrite Read in End;cbn[snd]in End.
pose proof(Yd74 input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder msg fence first owns Cover rv D Sys AtW U P Gw Floor Read ltac:(lia))as Gt.
change(YaW(Yj last)bs tx msg fence first owns);rewrite Exit;exact Gt.
Qed.
  Theorem Yhgf input ctxt s0 k sys ex ef target value lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate((Yh guestFn_ext_code_of),ex))) ->YaW ex bs tx msg fence first owns ->Yal bs tx ->w2n YG<=w2n bs ->Ya ex(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcM target 20 a ->exists b len,owns b len/\YC b len a) ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->YaW ef bs tx msg fence first owns.
Proof.
intros D start Sys Site U P Time G Order Floor Key Fit Query Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
destruct(Yctn _ _ ex ef target value(reached_root _ _) (proj1 Me)Key Run)as(mark&after&result&rv&lookup&codefin&cv&Addr&Entry&Mark&After&Tail&Visit&Code&CodeAddr&Exit&_&_&Memory&_).
assert(Gm:YaW mark bs tx msg fence first owns)by(change(YaW(Yj mark)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Me).
set(row:=Build_record_table 8 20 24 32).
destruct(Yd3r mark after bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" Mm Gm(or_introl eq_refl)Addr Fit Query Mark)as(Ga&_).
assert(Ka:Ya after(strlit "addr")target)by(destruct(Ydi mark after None _ _ Mark)as(pc&l&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Gr:YaW result bs tx msg fence first owns).
{ destruct(Yze _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&A&Fm&W&Where&Read&Final)].
- change(YaW(Yj result)bs tx msg fence first owns);rewrite Hit;exact Ga.
- assert(G2:YaW m bs tx msg fence first owns)by(change(YaW(Yj m)bs tx msg fence first owns);rewrite Fm;exact Ga).
assert(M2:mapped m)by(change(mapped(Yj m));rewrite Fm;exact Ma).
destruct(Yd3r m z bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" M2 G2(or_introl eq_refl)A Fit Query W)as(G3&_).
assert(K3:Ya z(strlit "addr")target)by(destruct(Ydi m z None _ _ W)as(pc&l&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact A).
pose proof(Yhge input ctxt s0 k sys z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v D Sys(reached_trans _ _ _ _ _ _ Site Where)U P G3 Floor K3 Fit Query Read(N.le_trans _ _ _ Time(YaP _ _ _ _ Where)))as End.
change(YaW(Yj result)bs tx msg fence first owns);rewrite Final;exact End. }
pose proof Gr as(hp&old&fresh&warm&H&Al&Hi&_&_&_&_&_&BG&_).
destruct(Memory hp Me H Hi)as(next&Hn&Span&Ts&Dom&Byte&Old).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Lookup;pose proof(reached_trans _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(Y0g start lookup next M(Yac _ _ _ D)Root Hn)as An.
destruct(Ym4 input ctxt s0 k sys _ lookup D Sys Lookup)as(owner&BsL&Buf).
pose proof G as(h&o&f&warm0&_&_&_&_&_&_&_&_&B0&_).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(Yai _ _(proj1 Qdh.block_pointer_after_init) (Yh guestFn_ext_code_of)ex _ lookup(proj1 Me)eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as<-.
assert(Gl:YaW lookup bs tx msg fence first owns).
{ apply(YIF result lookup bs tx msg fence first owns hp next);try assumption;now rewrite B,B0,BG. }
pose proof(Yd77 lookup codefin bs pl rows n bo arr tx log builder msg fence first owns Cover cv(path_mapped _ _ _ _ M Root)Gl Buf(proj1 Order)(proj2 Order)Code)as End.
change(YaW(Yj ef)bs tx msg fence first owns);rewrite Exit;exact End.
Qed.
  Theorem Yhgg input ctxt s0 k sys warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YjU warmed ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(YjU,warmed))) ->let base:=YS bs pl rows n bo arr tx log builder fence first in let owns:=Yaj base key stop in YaW warmed bs tx msg fence first owns ->Yal bs tx ->w2n YG<=w2n bs ->Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(YjU,warmed)=(None,fin) ->exists post last,reached YjU warmed Ype post/\evaluate(Ype,post)=(None,last) /\Yj fin=Yj last/\YaW post bs tx msg fence first owns.
Proof.
intros D start Sys At U P Time base owns G Order Floor K Al Gap Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Mw.
pose proof(reached_root YjU warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YBz _ _ _ _ _ _ _ _ _ Self Run)as(vs&b&ls&sh&val&ef&last&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>pose proof(Yhgf input ctxt s0 k sys ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns(fun b n O=>or_introl O)D Sys(reached_trans _ _ _ _ _ _ At Entry)U P(N.le_trans _ _ _ Time(YaP _ _ _ _ Entry))G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (YsX key stop base Al Gap)Call)as End end.
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|exact End]]].
Qed.
  Theorem Yhgh input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)target rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaM dispatch ->reached YaM dispatch block_lookup_tail st ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->YaW st bs tx msg fence first owns ->w2n YG<=w2n bs ->Ya st(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcM target 20 a ->exists b len,owns b len/\YC b len a) ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(YaM,dispatch))) ->YaW last bs tx msg fence first owns/\ (forall a,Yll dispatch msg a ->memory last a=memory st a) /\ (forall a,YOK start bs a ->memory last a=memory st a).
Proof.
intros D start Sys EntryD LocalSite U P G Floor Addr Fit Query Run Time.
pose proof(reached_trans _ _ _ _ _ _ EntryD LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(Yqn _ _ st last target rv LocalSite(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- split;[|split;intros a _;change(memory(Yj last)a=memory st a);now rewrite Eq].
change(YaW(Yj last)bs tx msg fence first owns);rewrite Eq;exact G.
- assert(MarkG:YaW en bs tx msg fence first owns)by(change(YaW(Yj en)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Ms).
destruct(Yd3s en fin bs pl rows n bo arr tx log builder msg fence first owns Cover target v Me MarkG Fit Query Key Mark)as(Fin&Kept).
assert(Gw:YaW before bs tx msg fence first owns)by(change(YaW(Yj before)bs tx msg fence first owns);rewrite Next;exact Fin).
pose proof(reached_trans _ _ _ _ _ _ EntryD AtW)as SysW;pose proof(YaP _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
pose proof(Yd74 input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder msg fence first owns Cover rv D Sys SysW U P Gw Floor Read ltac:(lia))as Gt.
split;[change(YaW(Yj last)bs tx msg fence first owns);rewrite Exit;exact Gt|].
assert(Chain:forall a,YIy owns a ->memory done_ a=memory before a ->memory last a=memory st a).
{ intros a Owned W.
change(memory(Yj last)a=memory st a);rewrite Exit;change(memory done_ a=memory st a);rewrite W.
change(memory(Yj before)a=memory st a);rewrite Next;change(memory fin a=memory st a).
rewrite(Kept a Owned);change(memory(Yj en)a=memory st a);now rewrite Entry. }
split.
+intros a Obs;apply Chain.
*exact(proj1(message_external_region en bs tx msg fence first owns a MarkG(Cover _ _(or_intror(conj eq_refl eq_refl))) (YUa _ _ _ Obs))).
*exact(Yd7d input ctxt s0 k sys dispatch before done_ lower bs tx msg fence first owns rv a D Sys EntryD AtW U P Gw Floor Obs Read ltac:(lia)).
+intros a Older;apply Chain.
*left;exists(n2w 88),(w2n bs+80-88);split.
-- apply Cover;left;left;unfold YbC;right;right;right;right;right;auto.
-- unfold YC;change(w2n(n2w 88:word 64))with 88.
pose proof(Yd7X _ _ _ Older);pose proof(proj1(proj2 Older));lia.
*pose proof Gw as(hp&old&fresh&warm&Hp&_&Max&BsFit&TxFit&Fence&Message&Header&_).
exact(Yd7Y input ctxt s0 k sys before done_ lower hp bs a rv D Sys SysW U P Hp Max ltac:(lia)Older Read ltac:(lia)).
Qed.
  Theorem Yhgi input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)target rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaM dispatch ->reached YaM dispatch block_lookup_tail st ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->YaW st bs tx msg fence first owns ->w2n YG<=w2n bs ->Ya st(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcM target 20 a ->exists b len,owns b len/\YC b len a) ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(YaM,dispatch))) ->YaW last bs tx msg fence first owns/\forall a,Yll dispatch msg a ->memory last a=memory st a.
Proof.
intros D start Sys At Visit U P Group Floor Addr Fit Query Run Time.
destruct(Yhgh input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target rv D Sys At Visit U P Group Floor Addr Fit Query Run Time)as(Post&Keep&_).
exact(conj Post Keep).
Qed.
  Theorem Yhgj input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)target rv child floor a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaM dispatch ->reached YaM dispatch block_lookup_tail st ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->YaW st bs tx msg fence first owns ->w2n YG<=w2n bs ->Ya st(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcM target 20 a ->exists b len,owns b len/\YC b len a) ->Yfs st floor child a b ->Ybh st child msg ->YH child ->w2n bs<=w2n(Yq a) ->w2n bs<=w2n(Yq b) ->(forall f,f=168 \/f=176 ->YgG dispatch(child+n2w f)%w) ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(YaM,dispatch))) ->exists hp,Yfs last hp child a b/\Ybh last child msg.
Proof.
intros D start Sys EntryD LocalSite U P G Floor Addr Fit Query R Links Fr LA LB Order Run Time.
pose proof(reached_trans _ _ _ _ _ _ EntryD LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(Yhgi input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target rv D Sys EntryD LocalSite U P G Floor Addr Fit Query Run Time)as(EndG&Changed).
pose proof G as(h0&o0&f0&w0&_&_&_&_&_&_&MsgEnd&First&_).
assert(LinksT:Ybh last child msg)by(apply(Yda5 st last dispatch child msg Fr ltac:(pose proof(w2n_lt h0);lia)Order Changed Links)).
destruct(Yqn _ _ st last target rv LocalSite(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- exists floor;split;[exact(Yi2 st last _ _ _ _ Eq R)|exact LinksT].
- assert(MarkG:YaW en bs tx msg fence first owns)by(change(YaW(Yj en)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Ms).
pose proof(Yi2 st en _ _ _ _ Entry R)as Ren.
pose proof(Yox st en _ _(f_equal(@memory _ _)Entry)Links)as Le.
pose proof(YdBZ en bs pl rows n bo arr tx log builder msg fence first owns MarkG Cover)as Runtime.
destruct(YFI en bs pl rows n bo arr tx log builder msg fence first child floor a b Runtime Ren(proj1 Le)(proj2 Le))as(hp&Ptr&Al&Hi&Reb).
pose proof(YdBX en fin bs pl rows n bo arr tx log builder msg fence first hp child a b target v Me Runtime Ptr Fr Reb(proj1 Le)(proj2 Le)Key Mark)as RowsF.
destruct(Yd3s en fin bs pl rows n bo arr tx log builder msg fence first owns Cover target v Me MarkG Fit Query Key Mark)as(Fin&Kept).
pose proof(YdBI en fin bs tx msg fence first owns child MarkG(Cover _ _(or_intror(conj eq_refl eq_refl)))Fr Kept Le)as Lf.
pose proof(Yox fin before _ _(f_equal(@memory _ _)Next)Lf)as Lw.
pose proof(Yi2 fin before _ _ _ _ Next RowsF)as Rw.
assert(Gw:YaW before bs tx msg fence first owns)by(change(YaW(Yj before)bs tx msg fence first owns);rewrite Next;exact Fin).
pose proof(YdBZ before bs pl rows n bo arr tx log builder msg fence first owns Gw Cover)as Rt.
destruct(YFI before bs pl rows n bo arr tx log builder msg fence first child hp a b Rt Rw(proj1 Lw)(proj2 Lw))as(next&Hn&An&Roof&Rn).
pose proof Gw as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&_).
pose proof(YaP _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
pose proof(YdBY input ctxt s0 k sys dispatch before done_ lower bs child next a b rv D Sys EntryD AtW U P Bs Hn Roof Floor LA LB Fr Order Rn Read ltac:(lia))as Finished.
exists next;exact(conj(Yi2 done_ last _ _ _ _ Exit Finished)LinksT).
Qed.
  Theorem Yhgk input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaM dispatch ->reached YaM dispatch(Yh guestFn_ext_code_of)ex ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(YaM,dispatch))) ->YaW ex bs tx msg fence first owns ->Yal bs tx ->w2n YG<=w2n bs ->Ya ex(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcM target 20 a ->exists b len,owns b len/\YC b len a) ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->YaW ef bs tx msg fence first owns/\ (forall a,Yll dispatch msg a ->memory ef a=memory ex a) /\ (forall a,YOK start bs a ->memory ef a=memory ex a).
Proof.
intros D start Sys Active LocalSite U P Time G Order Floor Key Fit Query Run.
pose proof(reached_trans _ _ _ _ _ _ Active LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
destruct(Yd7h _ _ ex ef target value(reached_root _ _) (proj1 Me)Key Run)as(mark&after&result&rv&lookup&codefin&cv&Addr&Entry&Mark&After&Tail&Visit&Code&CodeAddr&Exit&Matched&_&_&Memory&_).
assert(Gm:YaW mark bs tx msg fence first owns)by(change(YaW(Yj mark)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Me).
set(row:=Build_record_table 8 20 24 32).
destruct(Yd3q mark after bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" Mm Gm(or_introl eq_refl)Addr Fit Query Mark)as(Ga&Wa).
assert(Ka:Ya after(strlit "addr")target)by(destruct(Ydi mark after None _ _ Mark)as(pc&l&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
pose proof(path_mapped _ _ _ _ Me After)as Ma.
set(protected:=fun a=>Yll dispatch msg a \/YOK start bs a).
assert(Obs:forall a,protected a ->YIy owns a).
{ intros a[Dispatch|Older].
- exact(proj1(message_external_region ex bs tx msg fence first owns a G(Cover _ _(or_intror(conj eq_refl eq_refl))) (YUa _ _ _ Dispatch))).
- left;exists(n2w 88),(w2n bs+80-88);split.
+apply Cover;left;left;unfold YbC;right;right;right;right;right;auto.
+unfold YC;change(w2n(n2w 88:word 64))with 88.
pose proof(Yd7X _ _ _ Older);pose proof(proj1(proj2 Older));lia. }
assert(Rpair:YaW result bs tx msg fence first owns/\forall a,protected a ->memory result a=memory after a).
{ destruct(Yze _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&A&Fm&W&Where&Read&Final)].
- split;[|intros a _;change(memory(Yj result)a=memory after a);now rewrite Hit].
change(YaW(Yj result)bs tx msg fence first owns);rewrite Hit;exact Ga.
- assert(G2:YaW m bs tx msg fence first owns)by(change(YaW(Yj m)bs tx msg fence first owns);rewrite Fm;exact Ga).
assert(M2:mapped m)by(change(mapped(Yj m));rewrite Fm;exact Ma).
destruct(Yd3q m z bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" M2 G2(or_introl eq_refl)A Fit Query W)as(G3&Wz).
assert(K3:Ya z(strlit "addr")target)by(destruct(Ydi m z None _ _ W)as(pc&l&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact A).
destruct(Yhgh input ctxt s0 k sys dispatch z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v D Sys Active(reached_trans _ _ _ _ _ _ LocalSite Where)U P G3 Floor K3 Fit Query Read Time)as(End&Wb&Earlier).
split;[change(YaW(Yj result)bs tx msg fence first owns);rewrite Final;exact End|].
intros a O;change(memory(Yj result)a=memory after a);rewrite Final;change(memory last a=memory after a).
assert(Preserved:memory last a=memory z a)by(destruct O as[Legacy|Old];[exact(Wb a Legacy)|exact(Earlier a Old)]).
rewrite Preserved,(Wz a(Obs a O)).
change(memory(Yj m)a=memory after a);now rewrite Fm. }
destruct Rpair as(Gr&Wr).
pose proof Gr as(hp&old&fresh&warm&H&Al&Hi&BsFit&TxFit&MsgBase&MsgTop&FirstBound&BG&_).
destruct(Memory hp Me H Hi)as(next&Hn&Span&Ts&Dom&Byte&Old).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Lookup;pose proof(reached_trans _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(Y0g start lookup next M(Yac _ _ _ D)Root Hn)as An.
destruct(Ym4 input ctxt s0 k sys _ lookup D Sys Lookup)as(owner&BsL&Buf).
pose proof G as(h&o&f&warm0&_&_&_&_&_&_&_&_&B0&_).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(Yai _ _(proj1 Qdh.block_pointer_after_init) (Yh guestFn_ext_code_of)ex _ lookup(proj1 Me)eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as<-.
assert(Gl:YaW lookup bs tx msg fence first owns).
{ apply(YIF result lookup bs tx msg fence first owns hp next);try assumption;now rewrite B,B0,BG. }
destruct(Yd76 lookup codefin bs pl rows n bo arr tx log builder msg fence first owns Cover cv(path_mapped _ _ _ _ M Root)Gl Buf(proj1 Order)(proj2 Order)Code)as(End&Wc).
pose proof(proj2(Yd6N lookup codefin bs pl rows n bo arr tx log builder cv(path_mapped _ _ _ _ M Root) (Yph lookup bs pl rows n bo arr tx log builder msg fence first owns Cover Gl)Buf(proj1 Order)(proj2 Order)Code))as CodeOlder.
split;[change(YaW(Yj ef)bs tx msg fence first owns);rewrite Exit;exact End|].
assert(Chain:forall a,protected a ->memory codefin a=memory lookup a ->memory lookup a=memory result a ->memory ef a=memory ex a).
{ intros a KeptWord CodeKeep Keep;change(memory(Yj ef)a=memory ex a);rewrite Exit;change(memory codefin a=memory ex a).
rewrite CodeKeep,Keep,(Wr a KeptWord),(Wa a(Obs a KeptWord));change(memory(Yj mark)a=memory ex a);now rewrite Entry. }
split.
- intros a O;apply Chain;[now left|exact(Wc a(YUa _ _ _ O))|].
destruct O as[(_&Limit)|(High&_)];[apply Old;lia|].
exact(Yd7z input ctxt s0 k(Yh guestFn_ext_code_of)ex result lookup a D(reached_trans _ _ _ _ _ _ Sys Site)Matched High).
- intros a Earlier;apply Chain;[now right| |].
+exact(CodeOlder a(Yd7X _ _ _ Earlier) (proj1(proj2 Earlier))).
+apply Old;pose proof(proj1(proj2 Earlier));lia.
Qed.
  Theorem Yhgl input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaM dispatch ->reached YaM dispatch(Yh guestFn_ext_code_of)ex ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(YaM,dispatch))) ->YaW ex bs tx msg fence first owns ->Yal bs tx ->w2n YG<=w2n bs ->Ya ex(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcM target 20 a ->exists b len,owns b len/\YC b len a) ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->YaW ef bs tx msg fence first owns/\forall a,Yll dispatch msg a ->memory ef a=memory ex a.
Proof.
intros D start Sys At Site U P Time Group Order Floor Key Fit Query Run.
destruct(Yhgk input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first owns Cover D Sys At Site U P Time Group Order Floor Key Fit Query Run)as(Final&Keep&_).
exact(conj Final Keep).
Qed.
  Theorem Yhgm input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)child floor account storage:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaM dispatch ->reached YaM dispatch(Yh guestFn_ext_code_of)ex ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(YaM,dispatch))) ->YaW ex bs tx msg fence first owns ->Yal bs tx ->w2n YG<=w2n bs ->Ya ex(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcM target 20 a ->exists b len,owns b len/\YC b len a) ->Yfs ex floor child account storage ->Ybh ex child msg ->YH child ->w2n bs<=w2n(Yq account) ->w2n bs<=w2n(Yq storage) ->(forall f,f=168 \/f=176 ->YgG dispatch(child+n2w f)%w) ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->exists top,Yfs ef top child account storage/\Ybh ef child msg.
Proof.
intros D start Sys Active LocalSite U P Time G Order Floor Key Fit Query R Links Fr LA LB Ord Run.
pose proof(reached_trans _ _ _ _ _ _ Active LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
destruct(Yhgl input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first owns Cover D Sys Active LocalSite U P Time G Order Floor Key Fit Query Run)as(Gef&We).
pose proof G as(h0&o0&f0&w0&_&_&_&_&_&_&MsgEnd&First&_).
assert(Lef:Ybh ef child msg)by(exact(Yda5 ex ef dispatch child msg Fr ltac:(pose proof(w2n_lt h0);lia)Ord We Links)).
destruct(Yd7h _ _ ex ef target value(reached_root _ _) (proj1 Me)Key Run)as(mark&after&result&rv&lookup&codefin&cv&Addr&Entry&Mark&After&Tail&Visit&Code&CodeAddr&Exit&Matched&_&_&Memory&_).
assert(Gm:YaW mark bs tx msg fence first owns)by(change(YaW(Yj mark)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Me).
set(row:=Build_record_table 8 20 24 32).
pose proof(Yi2 ex mark _ _ _ _ Entry R)as Rm;pose proof(Yox ex mark _ _(f_equal(@memory _ _)Entry)Links)as Lm.
destruct(Yda7 mark after bs pl rows n bo arr tx log builder msg fence first owns child floor account storage row target "addr" Cover Mm Gm Fr Rm Lm(or_introl eq_refl)Addr Fit Query Mark)as(Ga&La&ha&Ra).
assert(Ka:Ya after(strlit "addr")target)by(destruct(Ydi mark after None _ _ Mark)as(pc&l&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Rpair:YaW result bs tx msg fence first owns/\Ybh result child msg/\exists h,Yfs result h child account storage).
{ destruct(Yze _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&A&Fm&W&Where&Read&Final)].
- split;[change(YaW(Yj result)bs tx msg fence first owns);rewrite Hit;exact Ga|].
exact(conj(Yox after result _ _(f_equal(@memory _ _)Hit)La)(ex_intro _ ha(Yi2 after result _ _ _ _ Hit Ra))).
- assert(G2:YaW m bs tx msg fence first owns)by(change(YaW(Yj m)bs tx msg fence first owns);rewrite Fm;exact Ga).
assert(M2:mapped m)by(change(mapped(Yj m));rewrite Fm;exact Ma).
destruct(Yda7 m z bs pl rows n bo arr tx log builder msg fence first owns child ha account storage row target "addr" Cover M2 G2 Fr(Yi2 after m _ _ _ _ Fm Ra)(Yox after m _ _(f_equal(@memory _ _)Fm)La)(or_introl eq_refl)A Fit Query W)as(G3&Lz&hz&Rz).
assert(K3:Ya z(strlit "addr")target)by(destruct(Ydi m z None _ _ W)as(pc&l&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact A).
pose proof(reached_trans _ _ _ _ _ _ LocalSite Where)as At.
destruct(Yhgj input ctxt s0 k sys dispatch z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v child hz account storage D Sys Active At U P G3 Floor K3 Fit Query Rz Lz Fr LA LB Ord Read Time)as(hl&Rl&Ll).
pose proof(proj1(Yhgi input ctxt s0 k sys dispatch z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v D Sys Active At U P G3 Floor K3 Fit Query Read Time))as End.
split;[change(YaW(Yj result)bs tx msg fence first owns);rewrite Final;exact End|].
exact(conj(Yox last result _ _(f_equal(@memory _ _)Final)Ll)(ex_intro _ hl(Yi2 last result _ _ _ _ Final Rl))). }
destruct Rpair as(Gr&Lr&hr&Rr).
pose proof Gr as(hp&old&fresh&warm&H&Al&Hi&_&_&_&MsgTop&FirstBound&BG&_).
destruct(Memory hp Me H Hi)as(next&Hn&Span&Ts&Dom&Byte&Old).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Lookup;pose proof(reached_trans _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(Y0g start lookup next M(Yac _ _ _ D)Root Hn)as An.
destruct(Ym4 input ctxt s0 k sys _ lookup D Sys Lookup)as(owner&BsL&Buf).
pose proof G as(h&o&f&warm0&_&_&_&_&_&_&_&_&B0&_).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(Yai _ _(proj1 Qdh.block_pointer_after_init) (Yh guestFn_ext_code_of)ex _ lookup(proj1 Me)eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as<-.
assert(Gl:YaW lookup bs tx msg fence first owns).
{ apply(YIF result lookup bs tx msg fence first owns hp next);try assumption;now rewrite B,B0,BG. }
pose proof(YdBZ result bs pl rows n bo arr tx log builder msg fence first owns Gr Cover)as Rt.
destruct(YFI result bs pl rows n bo arr tx log builder msg fence first child hr account storage Rt Rr(proj1 Lr)(proj2 Lr))as(h' &H' &_&_&R').
assert(Eq:hp=h')by(change(Yn result hp)in H;unfold Yn in H,H';rewrite H in H';now injection H');subst h'.
assert(High:forall addr,scratchStart<=w2n addr ->memory lookup addr=memory result addr)by(intros addr Above;exact(Yd7z input ctxt s0 k(Yh guestFn_ext_code_of)ex result lookup addr D(reached_trans _ _ _ _ _ _ Sys Site)Matched Above)).
pose proof(YdZo result lookup hp child account storage R' Fr Dom Byte Old High)as Rk.
assert(Lk:Ybh lookup child msg).
{ refine(Yda5 result lookup dispatch child msg Fr ltac:(pose proof(w2n_lt h0);lia)Ord _ Lr).
intros addr[(Low&End)|(Above&_)];[apply Old;lia|exact(High addr Above)]. }
destruct(Yda8 lookup codefin bs pl rows n bo arr tx log builder msg fence first owns Cover cv hp child account storage(path_mapped _ _ _ _ M Root)Gl Buf(proj1 Order)(proj2 Order)Fr Rk Lk Code)as(top&Rc).
exists top;exact(conj(Yi2 codefin ef _ _ _ _ Exit Rc)Lef).
Qed.
  Theorem Yhgn input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first child floor account storage:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaM dispatch ->reached YaM dispatch YjU warmed ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(YaM,dispatch))) ->let base:=YS bs pl rows n bo arr tx log builder fence first in let owns:=Yaj base key stop in YaW warmed bs tx msg fence first owns ->Yal bs tx ->w2n YG<=w2n bs ->Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->Yfs warmed floor child account storage ->Ybh warmed child msg ->YH child ->w2n bs<=w2n(Yq account) ->w2n bs<=w2n(Yq storage) ->(forall f,f=168 \/f=176 ->YgG dispatch(child+n2w f)%w) ->evaluate(YjU,warmed)=(None,fin) ->exists post last,reached YjU warmed Ype post/\evaluate(Ype,post)=(None,last) /\Yj fin=Yj last/\YaW post bs tx msg fence first owns/\exists top,Yfs post top child account storage/\Ybh post child msg.
Proof.
intros D start Sys Active At U P Time base owns G Order Floor K Al Gap Rows Links Fr Fa Fb Ord Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Active At)))as Mw.
pose proof(reached_root YjU warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YBz _ _ _ _ _ _ _ _ _ Self Run)as(vs&b&ls&sh&val&ef&last&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>pose proof(Yhgl input ctxt s0 k sys dispatch ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns(fun b n O=>or_introl O)D Sys Active(reached_trans _ _ _ _ _ _ At Entry)U P Time G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (YsX key stop base Al Gap)Call)as(End&Keep)end.
lazymatch type of Call with evaluate(_,?ex)=_=>destruct(Yhgm input ctxt s0 k sys dispatch ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns(fun b n O=>or_introl O)child floor account storage D Sys Active(reached_trans _ _ _ _ _ _ At Entry)U P Time G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (YsX key stop base Al Gap) (Yi2 warmed ex _ _ _ _ eq_refl Rows)Links Fr Fa Fb Ord Call)as(top&R&L)end.
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[exact End|exists top;split;[eapply(Yi2 ef);[reflexivity|exact R]|exact L]]]]].
Qed.
  Theorem Yhgo input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaM dispatch ->reached YaM dispatch YjU warmed ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(YaM,dispatch))) ->let base:=YS bs pl rows n bo arr tx log builder fence first in let owns:=Yaj base key stop in YaW warmed bs tx msg fence first owns ->Yal bs tx ->w2n YG<=w2n bs ->Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(YjU,warmed)=(None,fin) ->exists post last,reached YjU warmed Ype post/\evaluate(Ype,post)=(None,last) /\Yj fin=Yj last/\YaW post bs tx msg fence first owns/\ (forall a,Yll dispatch msg a ->memory post a=memory warmed a) /\ (forall a,YOK start bs a ->memory post a=memory warmed a).
Proof.
intros D start Sys Active At U P Time base owns G Order Floor K Al Gap Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Active At)))as Mw.
pose proof(reached_root YjU warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YBz _ _ _ _ _ _ _ _ _ Self Run)as(vs&b&ls&sh&val&ef&last&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>pose proof(Yhgk input ctxt s0 k sys dispatch ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns(fun b n O=>or_introl O)D Sys Active(reached_trans _ _ _ _ _ _ At Entry)U P Time G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (YsX key stop base Al Gap)Call)as(End&Keep&Older)end.
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|exact(conj End(conj Keep Older))]]].
Qed.
  Theorem Yhgp input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaM dispatch ->reached YaM dispatch YjU warmed ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(YaM,dispatch))) ->let base:=YS bs pl rows n bo arr tx log builder fence first in let owns:=Yaj base key stop in YaW warmed bs tx msg fence first owns ->Yal bs tx ->w2n YG<=w2n bs ->Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(YjU,warmed)=(None,fin) ->exists post last,reached YjU warmed Ype post/\evaluate(Ype,post)=(None,last) /\Yj fin=Yj last/\YaW post bs tx msg fence first owns/\forall a,Yll dispatch msg a ->memory post a=memory warmed a.
Proof.
intros D start Sys At Warm U P Time base owns G Order Floor Key Align Room Run.
destruct(Yhgo input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys At Warm U P Time G Order Floor Key Align Room Run)as(post&last&Visit&Return&Frame&Ready&Keep&_).
exists post,last;exact(conj Visit(conj Return(conj Frame(conj Ready Keep)))).
Qed.
  Theorem Yhgq input ctxt s0 k sys en gate ended raised rv lower child bs pl rows n bo arr tx log builder msg fence first floor a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaM en ->reached YaM en YfL gate ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(YaM,en))) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yd9 child ->Yl en child 112=Word msg ->FLOOKUP(globals gate)(strlit "ev")=Some(ValWord child) ->YH child ->Yc8 gate bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->Yfs gate floor child a b ->Ybh gate child msg ->w2n bs<=w2n(Yq a) ->w2n bs<=w2n(Yq b) ->(forall f,f=168 \/f=176 ->YgG en(child+n2w f)%w) ->evaluate(YfL,gate)=(YdN raised rv,ended) ->exists hp acc,Yfs ended hp child acc b/\Ybh ended child msg.
Proof.
intros D start Sys Entry Guard U P Time Ev0 Cells Link Ev Fr G Order Floor Rows Links Fa Fb Ord Run.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Ms(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Entry Guard)))as M.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ Ms Root)as Me.
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Tm:lower<=clock ended)by(pose proof(YaP _ _ _ _ Guard)as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Finish:forall u h acc,reached YaM en Yf1 u ->evaluate(Yf1,u)=(Some(panSem.Return rv),ended) ->Yc8 u bs pl rows n bo arr tx log builder msg fence first ->Yfs u h child acc b ->Ybh u child msg ->exists hp,Yfs ended hp child acc b/\Ybh ended child msg).
{ intros u h acc At End Gu Ru Lu;exact(YdZr start en u ended lower child bs tx msg fence first base rv pl rows n bo arr log builder h acc b Ms(Yac _ _ _ D)U P Root Ev0 Cells Fr Link At Reg Gu End Tm(Ycy2 _ _ _ _ _ _ _ _ _ _ _ _ _ Gu)Ru Lu Ord). }
destruct(YIv gate ended raised rv bs tx msg fence first base M G Run)as[Skip|(end_arm&key&stop&copied&last&At&Tail&Exit&Key& (Al&Gap&Obs) &Gc&Same)].
{ destruct Skip as(-> &Next&End);destruct(Finish gate floor a(reached_trans _ _ _ _ _ _ Guard Next)End G Rows Links)as(h&R&L);exists h,a;auto. }
pose proof(path_mapped _ _ _ _ M At)as Mc.
destruct(YFI gate bs pl rows n bo arr tx log builder msg fence first child floor a b(Ycy2 _ _ _ _ _ _ _ _ _ _ _ _ _ G)Rows(proj1 Links)(proj2 Links))as(h&H&_&Lim&Rh).
pose proof Obs as(Ptr&GcGl&_);assert(E:h=key)by(unfold Yn in H,Ptr;rewrite H in Ptr;now injection Ptr);subst h.
pose proof G as(h&_&_&_&Ph&_&_&_&_&_&MsgEnd&Bound&_).
assert(E:h=key)by(change(Yn gate h)in Ph;unfold Yn in Ph,Ptr;rewrite Ph in Ptr;now injection Ptr);subst h.
pose proof Gc as(h&_&_&_&Hp&Ah&Hi&_).
assert(Hc:Yn copied stop)by(unfold Yn;rewrite GcGl,FLOOKUP_UPDATE;reflexivity).
assert(E:h=stop)by(change(Yn copied h)in Hp;unfold Yn in Hp,Hc;rewrite Hp in Hc;now injection Hc);subst h.
assert(Rc:Yfs copied key child a b)by(exact(YdZp gate copied key key stop child a b Rh(N.le_refl _)Fr ltac:(lia)Obs ltac:(now rewrite(proj2 Mc),(proj2 M))(Qbj.reached_byte_order _ _ _ _ At))).
pose proof(YdZq gate copied msg child key stop Links Fr ltac:(lia)ltac:(lia)Obs)as Lc.
destruct raised.
- change(end_arm=ended)in Same;subst end_arm.
pose proof(Yd7J copied last rv(proj1 Mc)Tail)as Data.
pose proof(evaluate_invariants _ _ _ _ Tail)as(Dom&_&Byte&_).
pose proof(f_equal fst Data:memory last=memory copied)as Mem.
exists key,a;exact(conj(Yi2 last ended _ _ _ _ Exit(child_rows_data copied last _ _ _ _ Mem Dom Byte Rc))(Yox last ended _ _(f_equal(@memory _ _)Exit)(Yox copied last _ _ Mem Lc))).
- change(reached YfL gate Yf1 end_arm/\evaluate(Yf1,end_arm)=(Some(panSem.Return rv),ended))in Same;destruct Same as(Next&EndArm).
assert(Ec:FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child))by(rewrite GcGl,FLOOKUP_UPDATE;exact Ev).
set(tab:=Y8(memory copied)child 168).
assert(Slot:Yao copied child 168 tab)by(split;[apply(Ycn copied child 168 Mc Fr);[lia|reflexivity]|apply Ybt]).
pose proof(proj1 Lc)as Field;change(tab=Y8(memory copied)msg 152)in Field.
assert(Msg:Yl copied msg 152=Word tab)by(rewrite Field;apply Ybt).
set(owns:=Yaj base key stop).
destruct(YdZt copied last child tab key bs tx msg fence first owns key stop a b Mc Fr Key Ec Slot Msg Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (YsX key stop base Al Gap)Rc(N.le_refl _)Al Hc Ah Hi ltac:(lia)Tail)as(warmed&fin&W&End&Back&Kw&Gw& (top&acc&Span&New) &Keep).
destruct(YdZu copied warmed bs tx msg fence first owns child Gc(or_introl Reg)Fr Keep Lc)as(Lw&Pc).
assert(Ea:Yq acc=Yq a)by(rewrite(proj1 New),Pc;exact(eq_sym(proj1 Rc))).
pose proof(reached_trans _ _ _ _ _ _ At W)as Path.
destruct(Yhgn input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first child top acc b D Sys Entry(reached_trans _ _ _ _ _ _ Guard Path)U P Time Gw Order Floor Kw Al Gap New Lw Fr ltac:(now rewrite Ea)Fb Ord End)as(post&z&Stores&Done&Eq&Gz&t&Rz&Lz).
pose proof(reached_trans _ _ _ _ _ _ Guard(reached_trans _ _ _ _ _ _ Path Stores))as Pub.
assert(BasePost:Yc8 post bs pl rows n bo arr tx log builder msg fence first)by(exact(YB8 post bs tx msg fence first owns base(fun b l O=>or_introl O)Gz)).
destruct(YdZs en post z child bs tx msg fence first base pl rows n bo arr log builder t acc b Me Ev0 Cells Fr Link Pub Reg BasePost Done(Ycy2 _ _ _ _ _ _ _ _ _ _ _ _ _ BasePost)Rz Lz)as(h&Res&Lres).
pose proof(Yd7N en post z child bs tx msg fence first base Me Ev0 Cells Fr Link Pub Reg BasePost Done)as BaseZ.
assert(Fz:Yj end_arm=Yj z)by(now rewrite Exit,Back,Eq).
assert(BaseArm:Yc8 end_arm bs pl rows n bo arr tx log builder msg fence first)by(change(YaW(Yj end_arm)bs tx msg fence first base);now rewrite Fz).
destruct(Finish end_arm h acc(reached_trans _ _ _ _ _ _ Guard Next)EndArm BaseArm(Yi2 z end_arm _ _ _ _ Fz Res)(Yox z end_arm _ _(f_equal(@memory _ _)Fz)Lres))as(final&Rfin&Lfin).
exists final,acc;auto.
Qed.
  Theorem Yhgr input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaM en ->reached YaM en YfL gate ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(YaM,en))) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yd9 child ->YH child ->Yl en child 112=Word msg ->Yc8 gate bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->YgG en(child+n2w 112)%w ->Ydu gate child msg ->evaluate(YfL,gate)=(Some(panSem.Return rv),ended) -> (Yl ended msg 136=Yl gate msg 136/\Yl ended child 112=Yl gate child 112).
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor Ord Handle Run.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(YaP _ _ _ _ At)as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached YaM en Yf1 u ->evaluate(Yf1,u)=(Some(panSem.Return rv),ended) ->forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory u a).
{ intros u Visit End a Low X Y;exact(YT9 start en u ended lower child msg rv a M(Yac _ _ _ D)U P Root Ev Cells Fr Link Visit Low X Y End Tm). }
pose proof G as(hp&old&fresh&warm&Hptr&Alb&Hi&_&_&F0&F1&F2&_).
assert(Size:w2n msg+176<=scratchStart)by(change(w2n Yy)with scratchStart in Hi;lia).
set(x:=(msg+n2w 136)%w);set(y:=(child+n2w 112)%w).
assert(X:w2n x=w2n msg+136)by(unfold x;rewrite Yo by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Y:w2n y=w2n child+112)by(unfold y;rewrite Yo by(pose proof(proj1 Cells);lia);reflexivity).
assert(Old:Yll en msg x/\Yll en msg y).
{ split;[left;unfold YC;lia|right;split;[pose proof(proj1 Fr);lia|exact Ord]]. }
assert(Away:forall a,a=x \/a=y ->a<>(child+n2w 64)%w/\a<>(child+n2w 184)%w).
{ intros a[->| ->];split;intro Bad;apply(f_equal w2n)in Bad;rewrite Yo in Bad by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
assert(Fin:forall u,reached YaM en Yf1 u ->evaluate(Yf1,u)=(Some(panSem.Return rv),ended) ->memory ended x=memory u x/\memory ended y=memory u y).
{ intros u AtF End;split.
- apply(Finish u AtF End x);[lia|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad].
- exact(Yd8H en u ended child msg rv Me Ev Cells Fr Link Size Ord AtF End). }
destruct(YIv gate ended false rv bs tx msg fence first base Mg G Run)as[(_&Visit&End)|(end_arm&key&stop&copied&last&Where&Rest&Frame&K& (Al&Gap&Obs) &Gc&Exit)].
- exact(Fin gate(reached_trans _ _ _ _ _ _ At Visit)End).
- change(reached YfL gate Yf1 end_arm/\evaluate(Yf1,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next&End).
destruct(Fin end_arm(reached_trans _ _ _ _ _ _ At Next)End)as(Fx&Fy).
set(owns:=Yaj base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YMt gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab&Ec&Wc&Field).
assert(Slot:Yao copied child 168 tab)by(split;[exact(Ycn copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
destruct(Yd8K copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (YsX key stop base Al Gap)Rest)as(warmed&fin&Warm&Tail&Eq&Kw&Gw&Wwarm).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
destruct(Yhgp input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Gw Order Floor Kw Al Gap Tail)as(post&z&Stores&Done&Back&Gz&Wcode).
pose proof(reached_trans _ _ _ _ _ _ Site Stores)as AtStores.
assert(Miss:forall i,List.In i[104;112;120;168] ->x<>(msg+n2w i)%w).
{ intros i I EqX;unfold x in EqX;apply WORD_EQ_ADD_LCANCEL in EqX;destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate EqX. }
assert(Upper:forall i,i<=192 ->x<>(child+n2w i)%w).
{ intros i I EqX;apply(f_equal w2n)in EqX;rewrite Yo in EqX by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
pose proof(delegated_result_away en child msg x(memory post x)Me Ev Cells Link Miss Upper post None z AtStores eq_refl Done Logic.I)as Dx.
pose proof(Yd8I en post z child msg Me Ev Cells Fr Link Size AtStores Done)as Dy.
destruct Obs as(Ptr&_&Wcopy);unfold Yn in Hptr,Ptr;rewrite Ptr in Hptr;injection Hptr as ->.
assert(Copy:forall a,a=x \/a=y ->memory copied a=memory gate a).
{ intros a[->| ->];apply Wcopy;[left;lia|right;change(w2n Yy)with scratchStart in Hi;pose proof(proj1 Fr);pose proof Gc as(hh&_o&_f&_w&_&_&Limit&_&_&_&_&_&_&_&_&_&_&_&Bounds);destruct(proj2 Bounds hp(w2n stop-w2n hp)(or_intror(conj eq_refl eq_refl)))as(_&_&EndKey);change(w2n Yy)with scratchStart in Limit;lia]. }
assert(Kept:forall a,a=x \/a=y ->memory end_arm a=memory gate a).
{ intros a Sel;assert(O:Yll en msg a)by(destruct Sel as[->| ->];apply Old).
assert(Observed:YIy owns a)by(exact(proj1(message_external_region copied bs tx msg fence first owns a Gc(or_introl Reg)(YUa en msg a O)))).
change(memory(Yj end_arm)a=memory gate a);rewrite Frame,Eq,Back;change(memory z a=memory gate a).
assert(Dz:memory z a=memory post a)by(destruct Sel as[->| ->];assumption).
rewrite Dz,(Wcode a O),(Wwarm a Observed(proj1(Away a Sel))(proj2(Away a Sel)));exact(Copy a Sel). }
change(memory ended x=memory gate x/\memory ended y=memory gate y);rewrite Fx,Fy;split;apply Kept;auto.
Qed.
  Theorem Yhgs input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaM en ->reached YaM en YfL gate ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(YaM,en))) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yd9 child ->YH child ->Yl en child 112=Word msg ->Yc8 gate bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->List.In j[8;16;232] ->YgG en(child+n2w j)%w ->Ydu gate child msg ->evaluate(YfL,gate)=(Some(panSem.Return rv),ended) -> (Yl ended msg 136=Yl gate msg 136/\Yl ended child j=Yl gate child j).
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor J Ord Handle Run.
assert(Safe:YZa j/\ j<>64/\ j<>184)by(destruct J as[<-|[<-|[<-|[]]]];unfold YZa;cbn;intuition lia).
destruct Safe as(Safe&D64&D184);pose proof(proj1 Safe)as Max.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(YaP _ _ _ _ At)as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached YaM en Yf1 u ->evaluate(Yf1,u)=(Some(panSem.Return rv),ended) ->forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory u a).
{ intros u Visit End a Low X Y;exact(YT9 start en u ended lower child msg rv a M(Yac _ _ _ D)U P Root Ev Cells Fr Link Visit Low X Y End Tm). }
pose proof G as(hp&old&fresh&warm&Hptr&Alb&Hi&_&_&F0&F1&F2&_).
assert(Size:w2n msg+176<=scratchStart)by(change(w2n Yy)with scratchStart in Hi;lia).
set(x:=(msg+n2w 136)%w);set(y:=(child+n2w j)%w).
assert(X:w2n x=w2n msg+136)by(unfold x;rewrite Yo by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Y:w2n y=w2n child+j)by(unfold y;rewrite Yo by(pose proof(proj1 Cells);lia);reflexivity).
assert(Old:Yll en msg x/\Yll en msg y).
{ split;[left;unfold YC;lia|right;split;[pose proof(proj1 Fr);lia|exact Ord]]. }
assert(Away:forall a,a=x \/a=y ->a<>(child+n2w 64)%w/\a<>(child+n2w 184)%w).
{ intros a[->| ->];split;intro Bad;apply(f_equal w2n)in Bad;rewrite Yo in Bad by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
assert(Fin:forall u,reached YaM en Yf1 u ->evaluate(Yf1,u)=(Some(panSem.Return rv),ended) ->memory ended x=memory u x/\memory ended y=memory u y).
{ intros u AtF End;split.
- apply(Finish u AtF End x);[lia|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad].
- exact(YdZg en u ended child msg rv j Me Ev Cells Fr Link Size Safe Ord AtF End). }
destruct(YIv gate ended false rv bs tx msg fence first base Mg G Run)as[(_&Visit&End)|(end_arm&key&stop&copied&last&Where&Rest&Frame&K& (Al&Gap&Obs) &Gc&Exit)].
- exact(Fin gate(reached_trans _ _ _ _ _ _ At Visit)End).
- change(reached YfL gate Yf1 end_arm/\evaluate(Yf1,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next&End).
destruct(Fin end_arm(reached_trans _ _ _ _ _ _ At Next)End)as(Fx&Fy).
set(owns:=Yaj base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YMt gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab&Ec&Wc&Field).
assert(Slot:Yao copied child 168 tab)by(split;[exact(Ycn copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
destruct(Yd8K copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (YsX key stop base Al Gap)Rest)as(warmed&fin&Warm&Tail&Eq&Kw&Gw&Wwarm).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
destruct(Yhgp input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Gw Order Floor Kw Al Gap Tail)as(post&z&Stores&Done&Back&Gz&Wcode).
pose proof(reached_trans _ _ _ _ _ _ Site Stores)as AtStores.
assert(Miss:forall i,List.In i[104;112;120;168] ->x<>(msg+n2w i)%w).
{ intros i I EqX;unfold x in EqX;apply WORD_EQ_ADD_LCANCEL in EqX;destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate EqX. }
assert(Upper:forall i,i<=192 ->x<>(child+n2w i)%w).
{ intros i I EqX;apply(f_equal w2n)in EqX;rewrite Yo in EqX by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
pose proof(delegated_result_away en child msg x(memory post x)Me Ev Cells Link Miss Upper post None z AtStores eq_refl Done Logic.I)as Dx.
pose proof(YdZh en post z child msg j Me Ev Cells Fr Link Size Safe AtStores Done)as Dy.
destruct Obs as(Ptr&_&Wcopy);unfold Yn in Hptr,Ptr;rewrite Ptr in Hptr;injection Hptr as ->.
assert(Copy:forall a,a=x \/a=y ->memory copied a=memory gate a).
{ intros a[->| ->];apply Wcopy;[left;lia|right;change(w2n Yy)with scratchStart in Hi;pose proof(proj1 Fr);pose proof Gc as(hh&_o&_f&_w&_&_&Limit&_&_&_&_&_&_&_&_&_&_&_&Bounds);destruct(proj2 Bounds hp(w2n stop-w2n hp)(or_intror(conj eq_refl eq_refl)))as(_&_&EndKey);change(w2n Yy)with scratchStart in Limit;lia]. }
assert(Kept:forall a,a=x \/a=y ->memory end_arm a=memory gate a).
{ intros a Sel;assert(O:Yll en msg a)by(destruct Sel as[->| ->];apply Old).
assert(Observed:YIy owns a)by(exact(proj1(message_external_region copied bs tx msg fence first owns a Gc(or_introl Reg)(YUa en msg a O)))).
change(memory(Yj end_arm)a=memory gate a);rewrite Frame,Eq,Back;change(memory z a=memory gate a).
assert(Dz:memory z a=memory post a)by(destruct Sel as[->| ->];assumption).
rewrite Dz,(Wcode a O),(Wwarm a Observed(proj1(Away a Sel))(proj2(Away a Sel)));exact(Copy a Sel). }
change(memory ended x=memory gate x/\memory ended y=memory gate y);rewrite Fx,Fy;split;apply Kept;auto.
Qed.
  Theorem Yhgt input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaM en ->reached YaM en YfL gate ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(YaM,en))) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yd9 child ->YH child ->Yl en child 112=Word msg ->Yc8 gate bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->Ydu gate child msg ->evaluate(YfL,gate)=(Some(panSem.Return rv),ended) -> (Yl ended msg 168=Word(n2w 1) \/forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory gate a).
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor Handle Run.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(YaP _ _ _ _ At)as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached YaM en Yf1 u ->evaluate(Yf1,u)=(Some(panSem.Return rv),ended) ->forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory u a).
{ intros u Visit End a Low X Y;exact(YT9 start en u ended lower child msg rv a M(Yac _ _ _ D)U P Root Ev Cells Fr Link Visit Low X Y End Tm). }
destruct(YIv gate ended false rv bs tx msg fence first base Mg G Run)as[(_&Visit&End)|(end_arm&key&stop&copied&last&Where&Rest&Frame&K& (Al&Gap&Obs) &Gc&Exit)].
- right;apply(Finish gate(reached_trans _ _ _ _ _ _ At Visit)End).
- change(reached YfL gate Yf1 end_arm/\evaluate(Yf1,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next&End).
left.
set(owns:=Yaj base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YMt gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab&Ec&Wc&Field).
assert(Slot:Yao copied child 168 tab)by(split;[exact(Ycn copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
destruct(Yd7E copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (YsX key stop base Al Gap)Rest)as(warmed&fin&Warm&Tail&Eq&Kw&Gw).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
destruct(Yhgg input ctxt s0 k sys warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ Entry Site)U P(N.le_trans _ _ _ Time(YaP _ _ _ _ Site))Gw Order Floor Kw Al Gap Tail)as(post&z&Stores&Done&Back&Gz).
pose proof(Yd8C en post z child msg Me Ev Cells Link(reached_trans _ _ _ _ _ _ Site Stores)Done)as Disabled.
assert(ArmFlag:Yl end_arm msg 168=Word(n2w 1))by(change(Yl(Yj end_arm)msg 168=Word(n2w 1));rewrite Frame,Eq,Back;exact Disabled).
pose proof G as(hp&old&fresh&warm&Ptr&Alh&Hi&_&_&_&MF&FT&_).
unfold Yl;rewrite(Finish end_arm(reached_trans _ _ _ _ _ _ At Next)End);[exact ArmFlag| | |].
+rewrite Yo by(pose proof(w2n_lt hp);lia);change(w2n Yy)with scratchStart in Hi;lia.
+intro X;apply WORD_EQ_ADD_LCANCEL in X;discriminate X.
+intro X;apply WORD_EQ_ADD_LCANCEL in X;discriminate X.
Qed.
  Theorem Yhgu input ctxt s0 k sys en gate ended raised rv lower child bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaM en ->reached YaM en YfL gate ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(YaM,en))) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yd9 child ->YH child ->Yl en child 112=Word msg ->Yc8 gate bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs -> (raised=false ->Ydu gate child msg) ->evaluate(YfL,gate)=(YdN raised rv,ended) ->Yc8 ended bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor Handle Run.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
destruct raised;[exact(Yd7K gate ended rv bs tx msg fence first base Mg G Run)|].
assert(Tm:lower<=clock ended)by(pose proof(YaP _ _ _ _ At)as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached YaM en Yf1 u ->evaluate(Yf1,u)=(Some(panSem.Return rv),ended) ->YaW u bs tx msg fence first base ->YaW ended bs tx msg fence first base).
{ intros u Visit End Gu;exact(Yd7Q start en u ended lower child bs tx msg fence first base rv M(Yac _ _ _ D)U P Root Ev Cells Fr Link Visit Reg Gu End Tm). }
destruct(YIv gate ended false rv bs tx msg fence first base Mg G Run)as[(_&Visit&End)|(end_arm&key&stop&copied&last&Where&Rest&Frame&K& (Al&Gap&Obs) &Gc&Exit)].
- apply(Finish gate(reached_trans _ _ _ _ _ _ At Visit)End G).
- change(reached YfL gate Yf1 end_arm/\evaluate(Yf1,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next&End).
apply(Finish end_arm(reached_trans _ _ _ _ _ _ At Next)End).
set(owns:=Yaj base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YMt gate copied child bs tx msg fence first base key stop Fr G(Handle eq_refl)Obs)as(tab&Ec&Wc&Field).
assert(Slot:Yao copied child 168 tab)by(split;[exact(Ycn copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
destruct(Yd7E copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (YsX key stop base Al Gap)Rest)as(warmed&fin&Warm&Tail&Eq&Kw&Gw).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
destruct(Yhgg input ctxt s0 k sys warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ Entry Site)U P(N.le_trans _ _ _ Time(YaP _ _ _ _ Site))Gw Order Floor Kw Al Gap Tail)as(post&z&Stores&Done&Back&Gz).
pose proof(Yd7N en post z child bs tx msg fence first owns Me Ev Cells Fr Link(reached_trans _ _ _ _ _ _ Site Stores) (or_introl Reg)Gz Done)as Good.
change(YaW(Yj end_arm)bs tx msg fence first base);rewrite Frame,Eq,Back.
exact(YB8 z bs tx msg fence first owns base(fun b l O=>or_introl O)Good).
Qed.
  Theorem Yhgv input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaM dispatch ->reached YaM dispatch(Yh guestFn_ext_code_of)ex ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(YaM,dispatch))) ->YaW ex bs tx msg fence first owns ->Yal bs tx ->w2n YG<=w2n bs ->Ya ex(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcM target 20 a ->exists b len,owns b len/\YC b len a) ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->Ya sys(strlit "target")target ->96<=w2n target ->w2n target+24<=w2n bs ->memory ef target=memory ex target.
Proof.
intros D start Sys Active LocalSite U P Time G Order Floor Key Fit Query Run Target Low High.
pose proof(reached_trans _ _ _ _ _ _ Active LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
destruct(Yd7h _ _ ex ef target value(reached_root _ _) (proj1 Me)Key Run)as(mark&after&result&rv&lookup&codefin&cv&Addr&Entry&Mark&After&Tail&Visit&Code&CodeAddr&Exit&Matched&_&_&Memory&_).
assert(Gm:YaW mark bs tx msg fence first owns)by(change(YaW(Yj mark)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Me).
set(row:=Build_record_table 8 20 24 32).
destruct(Yd3q mark after bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" Mm Gm(or_introl eq_refl)Addr Fit Query Mark)as(Ga&Wa).
assert(Ka:Ya after(strlit "addr")target)by(destruct(Ydi mark after None _ _ Mark)as(pc&l&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Obs:YIy owns target).
{ left;exists(n2w 88),(w2n bs+80-88);split;[apply Cover;left;left;unfold YbC;right;right;right;right;right;auto|unfold YC;change(w2n(n2w 88:word 64))with 88;lia]. }
assert(Rpair:YaW result bs tx msg fence first owns/\memory result target=memory after target).
{ destruct(Yze _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&A&Fm&W&Where&Read&Final)].
- split;[|change(memory(Yj result)target=memory after target);now rewrite Hit].
change(YaW(Yj result)bs tx msg fence first owns);rewrite Hit;exact Ga.
- assert(G2:YaW m bs tx msg fence first owns)by(change(YaW(Yj m)bs tx msg fence first owns);rewrite Fm;exact Ga).
assert(M2:mapped m)by(change(mapped(Yj m));rewrite Fm;exact Ma).
destruct(Yd3q m z bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" M2 G2(or_introl eq_refl)A Fit Query W)as(G3&Wz).
assert(K3:Ya z(strlit "addr")target)by(destruct(Ydi m z None _ _ W)as(pc&l&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact A).
destruct(Yhgi input ctxt s0 k sys dispatch z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v D Sys Active(reached_trans _ _ _ _ _ _ LocalSite Where)U P G3 Floor K3 Fit Query Read Time)as(End&Wb).
split;[change(YaW(Yj result)bs tx msg fence first owns);rewrite Final;exact End|].
change(memory(Yj result)target=memory after target);rewrite Final;change(memory last target=memory after target).
pose proof(reached_trans _ _ _ _ _ _ Site Where)as ReadAt.
rewrite(Yhgd input ctxt s0 k sys z last lower bs pl rows n bo arr tx log builder target v D Sys ReadAt U P(Yph z bs pl rows n bo arr tx log builder msg fence first owns Cover G3)Floor K3 Low ltac:(lia)Read(N.le_trans _ _ _ Time(YaP _ _ _ _(reached_trans _ _ _ _ _ _ LocalSite Where)))Target),(Wz target Obs).
change(memory(Yj m)target=memory after target);now rewrite Fm. }
destruct Rpair as(Gr&Wr).
pose proof Gr as(hp&old&fresh&warm&H&Al&Hi&_&_&_&MsgTop&FirstBound&BG&_).
destruct(Memory hp Me H Hi)as(next&Hn&Span&Ts&Dom&Byte&Old).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Lookup;pose proof(reached_trans _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(Y0g start lookup next M(Yac _ _ _ D)Root Hn)as An.
destruct(Ym4 input ctxt s0 k sys _ lookup D Sys Lookup)as(owner&BsL&Buf).
pose proof G as(h&o&f&warm0&_&_&_&_&_&_&_&_&B0&_).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(Yai _ _(proj1 Qdh.block_pointer_after_init) (Yh guestFn_ext_code_of)ex _ lookup(proj1 Me)eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as<-.
assert(Gl:YaW lookup bs tx msg fence first owns).
{ apply(YIF result lookup bs tx msg fence first owns hp next);try assumption;now rewrite B,B0,BG. }
change(memory(Yj ef)target=memory ex target);rewrite Exit;change(memory codefin target=memory ex target).
rewrite(YdZQ lookup codefin bs pl rows n bo arr tx log builder cv target(path_mapped _ _ _ _ M Root) (Yph lookup bs pl rows n bo arr tx log builder msg fence first owns Cover Gl)Buf(proj1 Order)(proj2 Order)Code ltac:(lia)ltac:(lia)).
pose proof Gr as(h2&_o&_f&_w&H2&_&_&Bf&Tf&Mf&Mt&End&_);unfold Yn in H,H2;rewrite H in H2;injection H2 as<-.
rewrite(Old target ltac:(lia)),Wr,(Wa target Obs);change(memory(Yj mark)target=memory ex target);now rewrite Entry.
Qed.
  Theorem Yhgw input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)target rv r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaM dispatch ->reached YaM dispatch block_lookup_tail st ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->YaW st bs tx msg fence first owns ->w2n YG<=w2n bs ->Ya st(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcM target 20 a ->exists b len,owns b len/\YC b len a) ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(YaM,dispatch))) ->tracked st msg r ->YUR st last r.
Proof.
intros D start Sys EntryD LocalSite U P G Floor Addr Fit Query Run Time Tr.
pose proof(reached_trans _ _ _ _ _ _ EntryD LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(Yqn _ _ st last target rv LocalSite(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- intros b len x _ _;change(memory(Yj last)x=memory st x);now rewrite Eq.
- assert(MarkG:YaW en bs tx msg fence first owns)by(change(YaW(Yj en)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Ms).
assert(Te:tracked en msg r)by(change(tracked(Yj en)msg r);rewrite Entry;exact Tr).
pose proof(Yec9 en fin bs tx msg fence first owns target v r Me MarkG Fit Query Key Te Mark)as K1.
destruct(Yd3s en fin bs pl rows n bo arr tx log builder msg fence first owns Cover target v Me MarkG Fit Query Key Mark)as(Fin&Kept).
pose proof(YecF en fin bs tx msg fence first owns r MarkG(Cover _ _(or_intror(conj eq_refl eq_refl)))Te K1 Kept)as Tf.
assert(Gw:YaW before bs tx msg fence first owns)by(change(YaW(Yj before)bs tx msg fence first owns);rewrite Next;exact Fin).
assert(Tb:tracked before msg r)by(change(tracked(Yj before)msg r);rewrite Next;exact Tf).
pose proof(reached_trans _ _ _ _ _ _ EntryD AtW)as SysW;pose proof(YaP _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
pose proof(YecD input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder msg fence first owns Cover rv r D Sys SysW U P Gw Floor Read ltac:(lia)Tb)as K2.
intros b len x Sg C;change(memory(Yj last)x=memory st x);rewrite Exit;change(memory done_ x=memory st x);rewrite(K2 b len x Sg C).
change(memory(Yj before)x=memory st x);rewrite Next;change(memory fin x=memory st x);rewrite(K1 b len x Sg C);change(memory(Yj en)x=memory st x);now rewrite Entry.
Qed.
  Theorem Yhgx input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaM dispatch ->reached YaM dispatch(Yh guestFn_ext_code_of)ex ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(YaM,dispatch))) ->YaW ex bs tx msg fence first owns ->Yal bs tx ->w2n YG<=w2n bs ->Ya ex(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcM target 20 a ->exists b len,owns b len/\YC b len a) ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->tracked ex msg r ->YUR ex ef r.
Proof.
intros D start Sys Active LocalSite U P Time G Order Floor Key Fit Query Run Tr.
pose proof(reached_trans _ _ _ _ _ _ Active LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
pose proof(Cover _ _(or_intror(conj eq_refl eq_refl)))as Reg.
destruct(Yd7h _ _ ex ef target value(reached_root _ _) (proj1 Me)Key Run)as(mark&after&result&rv&lookup&codefin&cv&Addr&Entry&Mark&After&Tail&Visit&Code&CodeAddr&Exit&Matched&_&_&Memory&_).
assert(Gm:YaW mark bs tx msg fence first owns)by(change(YaW(Yj mark)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Me).
assert(Tm:tracked mark msg r)by(change(tracked(Yj mark)msg r);rewrite Entry;exact Tr).
set(row:=Build_record_table 8 20 24 32).
pose proof(Yec8 mark after bs tx msg fence first owns row target "addr" r Mm Gm(or_introl eq_refl)Addr Fit Query Tm Mark)as K1.
destruct(Yd3q mark after bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" Mm Gm(or_introl eq_refl)Addr Fit Query Mark)as(Ga&Wa).
pose proof(YecF mark after bs tx msg fence first owns r Gm Reg Tm K1 Wa)as Ta.
assert(Ka:Ya after(strlit "addr")target)by(destruct(Ydi mark after None _ _ Mark)as(pc&l&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
pose proof(path_mapped _ _ _ _ Me After)as Ma.
set(protected:=fun a=>Yll dispatch msg a \/YOK start bs a).
assert(Obs:forall a,protected a ->YIy owns a).
{ intros a[Dispatch|Older].
- exact(proj1(message_external_region ex bs tx msg fence first owns a G(Cover _ _(or_intror(conj eq_refl eq_refl))) (YUa _ _ _ Dispatch))).
- left;exists(n2w 88),(w2n bs+80-88);split.
+apply Cover;left;left;unfold YbC;right;right;right;right;right;auto.
+unfold YC;change(w2n(n2w 88:word 64))with 88.
pose proof(Yd7X _ _ _ Older);pose proof(proj1(proj2 Older));lia. }
assert(Rpair:YaW result bs tx msg fence first owns/\(forall a,protected a ->memory result a=memory after a) /\YUR after result r).
{ destruct(Yze _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&A&Fm&W&Where&Read&Final)].
- split;[|split;[intros a _;change(memory(Yj result)a=memory after a);now rewrite Hit|intros b len x _ _;change(memory(Yj result)x=memory after x);now rewrite Hit]].
change(YaW(Yj result)bs tx msg fence first owns);rewrite Hit;exact Ga.
- assert(G2:YaW m bs tx msg fence first owns)by(change(YaW(Yj m)bs tx msg fence first owns);rewrite Fm;exact Ga).
assert(M2:mapped m)by(change(mapped(Yj m));rewrite Fm;exact Ma).
assert(T2:tracked m msg r)by(change(tracked(Yj m)msg r);rewrite Fm;exact Ta).
pose proof(Yec8 m z bs tx msg fence first owns row target "addr" r M2 G2(or_introl eq_refl)A Fit Query T2 W)as K2.
destruct(Yd3q m z bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" M2 G2(or_introl eq_refl)A Fit Query W)as(G3&Wz).
pose proof(YecF m z bs tx msg fence first owns r G2 Reg T2 K2 Wz)as T3.
assert(K3:Ya z(strlit "addr")target)by(destruct(Ydi m z None _ _ W)as(pc&l&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact A).
pose proof(Yhgw input ctxt s0 k sys dispatch z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v r D Sys Active(reached_trans _ _ _ _ _ _ LocalSite Where)U P G3 Floor K3 Fit Query Read Time T3)as K4.
destruct(Yhgh input ctxt s0 k sys dispatch z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v D Sys Active(reached_trans _ _ _ _ _ _ LocalSite Where)U P G3 Floor K3 Fit Query Read Time)as(End&Wb&Earlier).
split;[change(YaW(Yj result)bs tx msg fence first owns);rewrite Final;exact End|split].
+intros a O;change(memory(Yj result)a=memory after a);rewrite Final;change(memory last a=memory after a).
assert(Preserved:memory last a=memory z a)by(destruct O as[Legacy|Old];[exact(Wb a Legacy)|exact(Earlier a Old)]).
rewrite Preserved,(Wz a(Obs a O)).
change(memory(Yj m)a=memory after a);now rewrite Fm.
+intros b len x Sg C;change(memory(Yj result)x=memory after x);rewrite Final;change(memory last x=memory after x).
rewrite(K4 b len x Sg C),(K2 b len x Sg C);change(memory(Yj m)x=memory after x);now rewrite Fm. }
destruct Rpair as(Gr&Wr&K5).
assert(Tr5:tracked result msg r).
{ apply(Yec6 after result msg r Ta K5(proj1(Yec7 _ _ _ _ _ _ _ Ga)));intros a C;apply Wr;left;left;exact C. }
pose proof Gr as(hp&old&fresh&warm&H&Al&Hi&BsFit&TxFit&MsgBase&MsgTop&FirstBound&BG&_).
destruct(Memory hp Me H Hi)as(next&Hn&Span&Ts&Dom&Byte&Old).
assert(K6:YUR result lookup r).
{ apply(YecE result lookup bs tx msg fence first owns r Gr Tr5);intros h Hh x Lx.
unfold Yn in H,Hh;rewrite H in Hh;injection Hh as<-;exact(Old x Lx). }
assert(Tl:tracked lookup msg r).
{ apply(Yec6 result lookup msg r Tr5 K6(proj1(Yec7 _ _ _ _ _ _ _ Gr)));intros a C;unfold YC in C;exact(Old a ltac:(lia)). }
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Lookup;pose proof(reached_trans _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(Y0g start lookup next M(Yac _ _ _ D)Root Hn)as An.
destruct(Ym4 input ctxt s0 k sys _ lookup D Sys Lookup)as(owner&BsL&Buf).
pose proof G as(h&o&f&warm0&_&_&_&_&_&_&_&_&B0&_).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(Yai _ _(proj1 Qdh.block_pointer_after_init) (Yh guestFn_ext_code_of)ex _ lookup(proj1 Me)eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as<-.
assert(Gl:YaW lookup bs tx msg fence first owns).
{ apply(YIF result lookup bs tx msg fence first owns hp next);try assumption;now rewrite B,B0,BG. }
pose proof(YecB lookup codefin bs pl rows n bo arr tx log builder msg fence first owns Cover cv r(path_mapped _ _ _ _ M Root)Gl Buf(proj1 Order)(proj2 Order)Tl Code)as K7.
intros b len x Sg C;change(memory(Yj ef)x=memory ex x);rewrite Exit;change(memory codefin x=memory ex x).
rewrite(K7 b len x Sg C),(K6 b len x Sg C),(K5 b len x Sg C),(K1 b len x Sg C);change(memory(Yj mark)x=memory ex x);now rewrite Entry.
Qed.
Section SelectedAccessTableLt.
Variable selected:N.
Hypothesis selected_access:selected=152 \/selected=160.
  Theorem Yhgy input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaM dispatch ->reached YaM dispatch YjU warmed ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(YaM,dispatch))) ->let base:=YS bs pl rows n bo arr tx log builder fence first in let owns:=Yaj base key stop in YaW warmed bs tx msg fence first owns ->Yal bs tx ->w2n YG<=w2n bs ->Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(YjU,warmed)=(None,fin) ->tracked warmed msg r ->exists post last,reached YjU warmed Ype post/\evaluate(Ype,post)=(None,last) /\Yj fin=Yj last/\ YaW post bs tx msg fence first owns/\YUR warmed post r/\Yl post msg selected=Yl warmed msg selected/\ (forall low,YaK low(globals warmed) ->YaK low(globals post)) /\be post=be warmed.
Proof.
intros D start Sys Active Local U P Time base owns G Order Floor K Al Gap Run Tr.
pose proof(reached_trans _ _ _ _ _ _ Active Local)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Mw.
pose proof(Yec7 warmed bs tx msg fence first owns G)as(MF&_).
pose proof(reached_root YjU warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YBz _ _ _ _ _ _ _ _ _ Self Run)as(vs&b&ls&sh&val&ef&last&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>pose proof(Yhgx input ctxt s0 k sys dispatch ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns(fun b n O=>or_introl O)r D Sys Active(reached_trans _ _ _ _ _ _ Local Entry)U P Time G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (YsX key stop base Al Gap)Call Tr)as Ks;destruct(Yhgk input ctxt s0 k sys dispatch ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns(fun b n O=>or_introl O)D Sys Active(reached_trans _ _ _ _ _ _ Local Entry)U P Time G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (YsX key stop base Al Gap)Call)as(Ge&Wd&_);assert(Floor':forall low,YaK low(globals ex) ->YaK low(globals ef))by(intros low L;exact(Yh2 _ ex ef low val(proj1 Mw)YecZ Yeca Yy5 L Call))end.
pose proof(evaluate_invariants _ _ _ _ Call)as(_&_&Byte&_).
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[exact Ge|split;[exact Ks|split;[|split;[exact Floor'|exact Byte]]]]]]].
unfold Yl;apply Wd;left;unfold YC;rewrite Yeby by lia;lia.
Qed.
  Theorem Yhgz input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first(h:word 64)r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaM en ->reached YaM en YfL gate ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(YaM,en))) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yd9 child ->YH child ->Yl en child 112=Word msg ->Yc8 gate bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->Ydu gate child msg ->evaluate(YfL,gate)=(YdN false rv,ended) ->YaS gate h r ->Yl gate msg selected=Word(Yq r) ->(forall hp,Yn gate hp ->w2n h<=w2n hp) ->(selected=152 ->Yau r<=24) ->exists top r',YaS ended top r' /\Yq r'=Yq r/\Yau r'=Yau r/\ Yl ended msg selected=Word(Yq r) /\forall hp,Yn ended hp ->w2n top<=w2n hp.
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor Handle Run Trg Wg Hg Bytes.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(YaP _ _ _ _ At)as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u top r',reached YaM en Yf1 u ->evaluate(Yf1,u)=(Some(panSem.Return rv),ended) ->YaW u bs tx msg fence first base ->YaS u top r' ->Yq r'=Yq r ->Yau r'=Yau r ->Yl u msg selected=Word(Yq r) ->(forall hp,Yn u hp ->w2n top<=w2n hp) ->exists top r',YaS ended top r' /\Yq r'=Yq r/\Yau r'=Yau r/\ Yl ended msg selected=Word(Yq r) /\forall hp,Yn ended hp ->w2n top<=w2n hp).
{ intros u top r' Visit End Gu Tu E1 E2 Wu Hu.
assert(Tk:tracked u msg r')by(apply((YecR selected selected_access)u top r' msg Tu);rewrite E1;exact Wu).
destruct((YecW selected selected_access)start en u ended lower child bs tx msg fence first base rv r' M(Yac _ _ _ D)U P Root Ev Cells Fr Link Visit Reg Gu End Tm Tk)as(Ks&W152&Hp&Be).
pose proof(path_mapped _ _ _ _ Me Visit)as Mu;pose proof(YI _ _ _ _ End Mu)as Mend.
assert(Dom:memaddrs ended=memaddrs u)by(rewrite(proj2 Mend),(proj2 Mu);reflexivity).
exists top,r';split;[exact(YeU u ended top r' Tu Dom Be Ks)|split;[exact E1|split;[exact E2|split]]].
- rewrite W152;exact Wu.
- intros hp H;apply Hu;unfold Yn in*;rewrite<-Hp;exact H. }
destruct(YIv gate ended false rv bs tx msg fence first base Mg G Run)as[(_&Visit&End)|(end_arm&key&stop&copied&last&Where&Rest&Frame&K& (Al&Gap&Obs) &Gc&Exit)].
- exact(Finish gate h r(reached_trans _ _ _ _ _ _ At Visit)End G Trg eq_refl eq_refl Wg Hg).
- change(reached YfL gate Yf1 end_arm/\evaluate(Yf1,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next&End).
set(owns:=Yaj base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
pose proof Obs as(Hkey&Gcop&Around).
destruct(YMt gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab&Ec&Wc&Field).
assert(Slot:Yao copied child 168 tab)by(split;[exact(Ycn copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
pose proof(Hg key Hkey)as Hk.
pose proof G as(hg&o&f&w&Hgp&Alg&Lg&BsFit&TxFit&Fence&Top&First&_).
unfold Yn in Hkey,Hgp;rewrite Hkey in Hgp;injection Hgp as<-.
pose proof(Yec7 gate bs tx msg fence first base G)as(MF&_).
assert(Dc:memaddrs copied=memaddrs gate)by(rewrite(proj2 Mc),(proj2 Mg);reflexivity).
pose proof(YHw _ _ _ _ Where)as Bc.
assert(Trc:YaS copied h r).
{ apply(YeU gate copied h r Trg Dc Bc);intros b len c Sg C;apply Around;left.
pose proof(Yjm gate h r b len Trg Sg);unfold YC in C;lia. }
assert(Wc2:Yl copied msg selected=Word(Yq r)).
{ unfold Yl;rewrite Around;[exact Wg|left;rewrite Yeby by lia;lia]. }
destruct((YecY selected selected_access)copied last child tab key stop bs tx msg fence first owns h r Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (YsX key stop base Al Gap) (or_intror(conj eq_refl eq_refl))Al Gap Trc Wc2 Hk Bytes Rest)as(warmed&fin&Warm&Tail&Eq&Kw&Gw&top&r1&Tr1&E1&E2&W1&H1).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
assert(Tw:tracked warmed msg r1)by(apply((YecR selected selected_access)warmed top r1 msg Tr1);rewrite E1;exact W1).
destruct(Yhgy input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first r1 D Sys Entry Site U P Time Gw Order Floor Kw Al Gap Tail Tw)as(post&z&Stores&Done&Back&Gz&Kz&Wz&Hz&Bz).
pose proof(path_mapped _ _ _ _ Me Site)as Mw;pose proof(path_mapped _ _ _ _ Mw Stores)as Mp;pose proof(YI _ _ _ _ Done Mp)as Mz.
assert(Trp:YaS post top r1)by(apply(YeU warmed post top r1 Tr1 ltac:(rewrite(proj2 Mp),(proj2 Mw);reflexivity)Bz Kz)).
assert(Wp:Yl post msg selected=Word(Yq r))by(rewrite Wz;exact W1).
assert(Hp:forall hp,Yn post hp ->w2n top<=w2n hp).
{ pose proof Gw as(hw&_&_&_&Hw&_&Lw&_).
destruct(Hz(w2n top)(ex_intro _ hw(conj Hw(conj(H1 hw Hw)Lw))))as(hp' &Hp' &Lo&_).
intros hp Hh;unfold Yn in Hh;rewrite Hh in Hp';injection Hp' as<-;exact Lo. }
assert(Tp:tracked post msg r1)by(apply((YecR selected selected_access)post top r1 msg Trp);rewrite E1;exact Wp).
destruct((YecV selected selected_access)en post z child bs tx msg fence first owns r1 Me Ev Cells Fr Link(reached_trans _ _ _ _ _ _ Site Stores) (or_introl Reg)Gz Done Tp)as(Kr&Wr&Hr&Br).
assert(Trz:YaS z top r1)by(apply(YeU post z top r1 Trp ltac:(rewrite(proj2 Mz),(proj2 Mp);reflexivity)Br Kr)).
assert(Wz2:Yl z msg selected=Word(Yq r))by(rewrite Wr;exact Wp).
assert(Hz2:forall hp,Yn z hp ->w2n top<=w2n hp)by(intros hp Hh;apply Hp;unfold Yn in*;rewrite<-Hr;exact Hh).
pose proof(Yd7N en post z child bs tx msg fence first owns Me Ev Cells Fr Link(reached_trans _ _ _ _ _ _ Site Stores) (or_introl Reg)Gz Done)as Good.
assert(Ge:YaW end_arm bs tx msg fence first base).
{ change(YaW(Yj end_arm)bs tx msg fence first base);rewrite Frame,Eq,Back.
exact(YB8 z bs tx msg fence first owns base(fun b l O=>or_introl O)Good). }
assert(SF:Yj end_arm=Yj z)by(rewrite Frame,Eq,Back;reflexivity).
assert(Tre:YaS end_arm top r1).
{ apply(YeU z end_arm top r1 Trz);[exact(f_equal memaddrs SF)|exact(f_equal be SF)|intros b len c _ _;exact(f_equal(fun q=>memory q c)SF)]. }
assert(We:Yl end_arm msg selected=Word(Yq r))by(change(Yl(Yj end_arm)msg selected=Word(Yq r));rewrite Frame,Eq,Back;exact Wz2).
assert(He:forall hp,Yn end_arm hp ->w2n top<=w2n hp)by(intros hp;change(Yn(Yj end_arm)hp ->w2n top<=w2n hp);rewrite Frame,Eq,Back;exact(Hz2 hp)).
exact(Finish end_arm top r1(reached_trans _ _ _ _ _ _ At Next)End Ge Tre E1 E2 We He).
Qed.
  Theorem Yhh0 input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first(h:word 64)r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaM en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(YaM,en))) ->Yd9 child ->YH child ->Yao en child 112 msg ->Ydu en child msg ->Ygt en msg bs ->Yc8 en bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->YgG en(child+n2w 168)%w ->evaluate(YaM,en)=(YdN false rv,ended) ->YaS en h r ->Yl en msg selected=Word(Yq r) ->Yn en h ->(selected=152 ->Yau r<=24) ->exists top r',YaS ended top r' /\Yq r'=Yq r/\Yau r'=Yau r/\ Yl ended msg selected=Word(Yq r) /\forall hp,Yn ended hp ->w2n top<=w2n hp.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs G Order Floor Ord Run Tr W Hen Bytes.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Entry))as Me.
destruct(YFq false _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YFX en msg bs Inputs)Run)as(site&last&target&Visit&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_);rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YHy),site)=(YdN false rv,last))in Eval.
destruct(YFY false YaM en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yis(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:Yc8 ex bs pl rows n bo arr tx log builder msg fence first)by(change(Yc8(Yj ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp&old&fresh&warm&Hp0&_&Hlim&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,YcM ptr 20 a ->exists b len,base b len/\YC b len a).
{ intros a Owned;destruct(Yyw bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b&len&Cover&Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
assert(SFx:Yj ex=Yj en)by(rewrite Frame,Eq;reflexivity).
assert(Trx:YaS ex h r).
{ apply(YeU en ex h r Tr);[exact(f_equal memaddrs SFx)|exact(f_equal be SFx)|intros b len c _ _;exact(f_equal(fun q=>memory q c)SFx)]. }
assert(Tx:tracked ex msg r)by(apply((YecR selected selected_access)ex h r msg Trx);change(Yl(Yj ex)msg selected=Word(Yq r));rewrite SFx;exact W).
pose proof(Yhgx input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)r D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call Tx)as Ks.
destruct(Yhgl input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Wrd).
pose proof(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
assert(Trf:YaS ef h r)by exact(YeU ex ef h r Trx Dom Byte Ks).
assert(Hx:YaK(w2n h)(globals ex)).
{ change(YaK(w2n h)(globals(Yj ex)));rewrite SFx;exists h;split;[exact Hen|].
unfold Yn in Hen,Hp0;rewrite Hen in Hp0;injection Hp0 as<-;lia. }
pose proof(path_mapped _ _ _ _ Me AtEx)as Mx.
pose proof(Yh2 _ ex ef(w2n h)val(proj1 Mx)YecZ Yeca Yy5 Hx Call)as Hf.
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaM en YfL gate/\Yj gate=Yj post/\evaluate(YfL,gate)=(YdN false rv,z) /\Yj end_post=Yj z).
{ destruct(YLf _ _ _ _ msg rv(YJ _ _(proj1 Me)_ _ Post)Post Mp Tail)as(gate&z&A&_&B&R&Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate&z&Site&Gp&R&Z).
assert(SFg:Yj gate=Yj ef)by(rewrite Gp,FramePost;reflexivity).
assert(Gg:Yc8 gate bs pl rows n bo arr tx log builder msg fence first)by(change(Yc8(Yj gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,Yll en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yj gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Wrd a Where);change(memory(Yj ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:Ydu gate child msg).
{ exists tab;split;[rewrite(proj2(Yai _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Site));exact Ev|split];unfold Yl;rewrite Obs;try assumption.
- right;split;[rewrite Yo by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
assert(Trg:YaS gate h r).
{ apply(YeU ef gate h r Trf);[exact(f_equal memaddrs SFg)|exact(f_equal be SFg)|intros b len c _ _;exact(f_equal(fun q=>memory q c)SFg)]. }
assert(Wg:Yl gate msg selected=Word(Yq r)).
{ unfold Yl;rewrite Obs;[exact W|left;unfold YC;rewrite Yeby by(pose proof(w2n_lt first);lia);lia]. }
assert(Hg:forall hq,Yn gate hq ->w2n h<=w2n hq).
{ intros hq Hq;change(Yn(Yj gate)hq)in Hq;rewrite SFg in Hq;change(Yn ef hq)in Hq.
destruct Hf as(hq' &Hq' &Lo&_);unfold Yn in Hq;rewrite Hq in Hq';injection Hq' as<-;exact Lo. }
destruct(Yhgz input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first h r D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor Handle R Trg Wg Hg Bytes)as(top&r' &Trz&E1&E2&Wz&Hz).
assert(SFe:Yj ended=Yj z)by(rewrite Final,Exit,Z;reflexivity).
exists top,r';split;[|split;[exact E1|split;[exact E2|split]]].
- apply(YeU z ended top r' Trz);[exact(f_equal memaddrs SFe)|exact(f_equal be SFe)|intros b len c _ _;exact(f_equal(fun q=>memory q c)SFe)].
- change(Yl(Yj ended)msg selected=Word(Yq r));rewrite SFe;exact Wz.
- intros hq Hq;change(Yn(Yj ended)hq)in Hq;rewrite SFe in Hq;exact(Hz hq Hq).
Qed.
End SelectedAccessTableLt.
  Theorem Yhh1 input ctxt s0 k sys en ended raised rv lower child bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaM en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(YaM,en))) ->Yd9 child ->YH child ->Yao en child 112 msg ->Ydu en child msg ->Ygt en msg bs ->Yc8 en bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->(forall f,f=168 \/f=176 ->YgG en(child+n2w f)%w) ->forall floor a b,Yfs en floor child a b ->Ybh en child msg ->w2n bs<=w2n(Yq a) ->w2n bs<=w2n(Yq b) ->evaluate(YaM,en)=(YdN raised rv,ended) ->exists gate z hp,reached YaM en YfL gate/\evaluate(YfL,gate)=(YdN raised rv,z) /\Yj ended=Yj z/\Yc8 gate bs pl rows n bo arr tx log builder msg fence first/\Yfs gate hp child a b/\Ybh gate child msg.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs G Order Floor Ord low a b Rows Links LA LB Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Entry))as Me.
destruct(YFq raised _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YFX en msg bs Inputs)Run)as(site&last&target&Visit&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_);rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YHy),site)=(YdN raised rv,last))in Eval.
destruct(YFY raised YaM en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yis(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:Yc8 ex bs pl rows n bo arr tx log builder msg fence first)by(change(Yc8(Yj ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,YcM ptr 20 a ->exists b len,base b len/\YC b len a).
{ intros cell Owned;destruct(Yyw bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit cell Owned)as(base0&len&Cover&Cell);exists base0,len;exact(conj(or_introl Cover)Cell). }
destruct(Yhgl input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Word).
assert(R0:Yfs ex low child a b)by(apply(Yi2 en ex);[now rewrite Frame,Eq|exact Rows]).
assert(L0:Ybh ex child msg)by(apply(Yox en ex);[change(memory(Yj ex)=memory en);rewrite Frame,Eq;reflexivity|exact Links]).
destruct(Yhgm input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)child low a b D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q R0 L0 Fr LA LB Ord Call)as(hp0&Re&Le).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaM en YfL gate/\Yj gate=Yj post/\evaluate(YfL,gate)=(YdN raised rv,z) /\Yj end_post=Yj z).
{ assert(Both:exists gate z,reached YaM en YfL gate/\Ya gate(strlit "msg")msg/\Yj gate=Yj post/\evaluate(YfL,gate)=(YdN raised rv,z) /\Yj end_post=Yj z).
{ destruct raised;[exact(Yd6j _ _ _ _ msg rv(YJ _ _(proj1 Me)_ _ Post)Post Mp Tail)|exact(YLf _ _ _ _ msg rv(YJ _ _(proj1 Me)_ _ Post)Post Mp Tail)]. }
destruct Both as(gate&z&A&_&B&R&Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate&z&Site&Gp&R&Z).
assert(Gg:Yc8 gate bs pl rows n bo arr tx log builder msg fence first)by(change(Yc8(Yj gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
exists gate,z,hp0;split;[exact Site|split;[exact R|split;[now rewrite Final,Exit,Z|split;[exact Gg|]]]].
assert(Eg:Yj gate=Yj ef)by(now rewrite Gp,FramePost).
exact(conj(Yi2 ef gate _ _ _ _ Eg Re)(Yox ef gate _ _(f_equal(@memory _ _)Eg)Le)).
Qed.
  Theorem Yhh2 input ctxt s0 k sys en ended raised rv lower child bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaM en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(YaM,en))) ->Yd9 child ->YH child ->Yao en child 112 msg ->Ydu en child msg ->Ygt en msg bs ->Yc8 en bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->YgG en(child+n2w 168)%w ->evaluate(YaM,en)=(YdN raised rv,ended) ->Yc8 ended bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs G Order Floor Ord Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Entry))as Me.
destruct(YFq raised _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YFX en msg bs Inputs)Run)as(site&last&target&Visit&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_);rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YHy),site)=(YdN raised rv,last))in Eval.
destruct(YFY raised YaM en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yis(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:Yc8 ex bs pl rows n bo arr tx log builder msg fence first)by(change(Yc8(Yj ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,YcM ptr 20 a ->exists b len,base b len/\YC b len a).
{ intros a Owned;destruct(Yyw bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b&len&Cover&Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(Yhgl input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Word).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaM en YfL gate/\Yj gate=Yj post/\evaluate(YfL,gate)=(YdN raised rv,z) /\Yj end_post=Yj z).
{ assert(Both:exists gate z,reached YaM en YfL gate/\Ya gate(strlit "msg")msg/\Yj gate=Yj post/\evaluate(YfL,gate)=(YdN raised rv,z) /\Yj end_post=Yj z).
{ destruct raised;[exact(Yd6j _ _ _ _ msg rv(YJ _ _(proj1 Me)_ _ Post)Post Mp Tail)|exact(YLf _ _ _ _ msg rv(YJ _ _(proj1 Me)_ _ Post)Post Mp Tail)]. }
destruct Both as(gate&z&A&_&B&R&Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate&z&Site&Gp&R&Z).
assert(Gg:Yc8 gate bs pl rows n bo arr tx log builder msg fence first)by(change(Yc8(Yj gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,Yll en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yj gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(Yj ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:Ydu gate child msg).
{ exists tab;split;[rewrite(proj2(Yai _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Site));exact Ev|split];unfold Yl;rewrite Obs;try assumption.
- right;split;[rewrite Yo by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
pose proof(Yhgu input ctxt s0 k sys en gate z raised rv lower child bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor(fun _=>Handle)R)as End.
change(Yc8(Yj ended)bs pl rows n bo arr tx log builder msg fence first);now rewrite Final,Exit,Z.
Qed.
  Theorem Yhh3 input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaM en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(YaM,en))) ->Yd9 child ->YH child ->Yao en child 112 msg ->Ydu en child msg ->Ygt en msg bs ->Yc8 en bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->YgG en(child+n2w 168)%w ->List.In j[8;16;232] ->YgG en(child+n2w j)%w ->evaluate(YaM,en)=(YdN false rv,ended) ->Yl ended child j=Yl en child j.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs G Order Floor Ord J OrdLink Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Entry))as Me.
destruct(YFq false _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YFX en msg bs Inputs)Run)as(site&last&target&Visit&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_);rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YHy),site)=(YdN false rv,last))in Eval.
destruct(YFY false YaM en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yis(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:Yc8 ex bs pl rows n bo arr tx log builder msg fence first)by(change(Yc8(Yj ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,YcM ptr 20 a ->exists b len,base b len/\YC b len a).
{ intros a Owned;destruct(Yyw bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b&len&Cover&Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(Yhgl input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Word).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaM en YfL gate/\Yj gate=Yj post/\evaluate(YfL,gate)=(YdN false rv,z) /\Yj end_post=Yj z).
{ assert(Both:exists gate z,reached YaM en YfL gate/\Ya gate(strlit "msg")msg/\Yj gate=Yj post/\evaluate(YfL,gate)=(YdN false rv,z) /\Yj end_post=Yj z).
{ exact(YLf _ _ _ _ msg rv(YJ _ _(proj1 Me)_ _ Post)Post Mp Tail). }
destruct Both as(gate&z&A&_&B&R&Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate&z&Site&Gp&R&Z).
assert(Gg:Yc8 gate bs pl rows n bo arr tx log builder msg fence first)by(change(Yc8(Yj gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,Yll en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yj gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(Yj ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:Ydu gate child msg).
{ exists tab;split;[rewrite(proj2(Yai _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Site));exact Ev|split];unfold Yl;rewrite Obs;try assumption.
- right;split;[rewrite Yo by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct(Yhgs input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first j D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor J OrdLink Handle R)as(_&Held).
change(Yl(Yj ended)child j=Yl en child j);rewrite Final,Exit,Z;change(Yl z child j=Yl en child j).
rewrite Held;unfold Yl;apply Obs;right;split;[assert(j<=232)by(destruct J as[<-|[<-|[<-|[]]]];lia);rewrite Yo by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact OrdLink].
Qed.
  Theorem Yhh4 input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first operand:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaM en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(YaM,en))) ->Yd9 child ->YH child ->Yao en child 112 msg ->Ydu en child msg ->Ygt en msg bs ->Yc8 en bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->YgG en(child+n2w 168)%w ->YgG en(child+n2w 112)%w ->evaluate(YaM,en)=(YdN false rv,ended) ->Ya sys(strlit "target")operand ->Yl en msg 104=panSem.Word operand ->Yl ended msg 168=panSem.Word(n2w 1) \/memory ended operand=memory en operand.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs G Order Floor Ord OrdLink Run Targ Op.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Entry))as Me.
destruct(YFq false _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YFX en msg bs Inputs)Run)as(site&last&target&Visit&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_&Field104&_);rewrite Field104 in Op;injection Op as<-;rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YHy),site)=(YdN false rv,last))in Eval.
destruct(YFY false YaM en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yis(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:Yc8 ex bs pl rows n bo arr tx log builder msg fence first)by(change(Yc8(Yj ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,YcM ptr 20 a ->exists b len,base b len/\YC b len a).
{ intros a Owned;destruct(Yyw bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b&len&Cover&Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(Yhgl input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Word).
pose proof(Yhgv input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call Targ ltac:(unfold sourceBase in Low;lia)High)as Hold.
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaM en YfL gate/\Yj gate=Yj post/\evaluate(YfL,gate)=(YdN false rv,z) /\Yj end_post=Yj z).
{ assert(Both:exists gate z,reached YaM en YfL gate/\Ya gate(strlit "msg")msg/\Yj gate=Yj post/\evaluate(YfL,gate)=(YdN false rv,z) /\Yj end_post=Yj z).
{ exact(YLf _ _ _ _ msg rv(YJ _ _(proj1 Me)_ _ Post)Post Mp Tail). }
destruct Both as(gate&z&A&_&B&R&Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate&z&Site&Gp&R&Z).
assert(Gg:Yc8 gate bs pl rows n bo arr tx log builder msg fence first)by(change(Yc8(Yj gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,Yll en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yj gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(Yj ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:Ydu gate child msg).
{ exists tab;split;[rewrite(proj2(Yai _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Site));exact Ev|split];unfold Yl;rewrite Obs;try assumption.
- right;split;[rewrite Yo by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct(Yhgt input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor Handle R)as[Disabled|Same].
all:change(Yl(Yj ended)msg 168=panSem.Word(n2w 1) \/memory(Yj ended)ptr=memory en ptr);rewrite Final,Exit,Z.
- left;exact Disabled.
- right;change(memory z ptr=memory en ptr);rewrite Same.
+change(memory(Yj gate)ptr=memory en ptr);rewrite Gp,FramePost;change(memory ef ptr=memory en ptr);rewrite Hold;change(memory(Yj ex)ptr=memory en ptr);now rewrite Frame,Eq.
+pose proof G as(hp0&o&f&w&_&_&Hi&Bf0&Tf0&Mf0&Top0&Hf&_);change(w2n Yy)with scratchStart in Hi;lia.
+intro E;pose proof(f_equal(@w2n 64)E)as V;rewrite Yo in V by(pose proof(w2n_lt hp);lia);lia.
+intro E;pose proof(f_equal(@w2n 64)E)as V;rewrite Yo in V by(pose proof(w2n_lt hp);lia);lia.
Qed.
  Theorem Yhh5 input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaM en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(YaM,en))) ->Yd9 child ->YH child ->Yao en child 112 msg ->Ydu en child msg ->Ygt en msg bs ->Yc8 en bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->YgG en(child+n2w 168)%w ->YgG en(child+n2w 112)%w ->evaluate(YaM,en)=(YdN false rv,ended) ->Yl ended child 112=panSem.Word msg/\Yl ended msg 136=Yl en msg 136/\(Yl ended msg 168=panSem.Word(n2w 1) \/Yl ended msg 104=Yl en msg 104).
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs G Order Floor Ord OrdLink Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Entry))as Me.
destruct(YFq false _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YFX en msg bs Inputs)Run)as(site&last&target&Visit&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_);rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YHy),site)=(YdN false rv,last))in Eval.
destruct(YFY false YaM en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yis(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:Yc8 ex bs pl rows n bo arr tx log builder msg fence first)by(change(Yc8(Yj ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,YcM ptr 20 a ->exists b len,base b len/\YC b len a).
{ intros a Owned;destruct(Yyw bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b&len&Cover&Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(Yhgl input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Word).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaM en YfL gate/\Yj gate=Yj post/\evaluate(YfL,gate)=(YdN false rv,z) /\Yj end_post=Yj z).
{ assert(Both:exists gate z,reached YaM en YfL gate/\Ya gate(strlit "msg")msg/\Yj gate=Yj post/\evaluate(YfL,gate)=(YdN false rv,z) /\Yj end_post=Yj z).
{ exact(YLf _ _ _ _ msg rv(YJ _ _(proj1 Me)_ _ Post)Post Mp Tail). }
destruct Both as(gate&z&A&_&B&R&Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate&z&Site&Gp&R&Z).
assert(Gg:Yc8 gate bs pl rows n bo arr tx log builder msg fence first)by(change(Yc8(Yj gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,Yll en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yj gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(Yj ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:Ydu gate child msg).
{ exists tab;split;[rewrite(proj2(Yai _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Site));exact Ev|split];unfold Yl;rewrite Obs;try assumption.
- right;split;[rewrite Yo by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct(Yhgr input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor OrdLink Handle R)as(Flag&Child).
destruct(Yhgt input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor Handle R)as[Disabled|Same].
all:change(Yl(Yj ended)child 112=panSem.Word msg/\Yl(Yj ended)msg 136=Yl en msg 136/\(Yl(Yj ended)msg 168=panSem.Word(n2w 1) \/Yl(Yj ended)msg 104=Yl en msg 104));rewrite Final,Exit,Z;change(Yl z child 112=panSem.Word msg/\Yl z msg 136=Yl en msg 136/\(Yl z msg 168=panSem.Word(n2w 1) \/Yl z msg 104=Yl en msg 104)).
all:rewrite Child,Flag;split;[unfold Yl;rewrite Obs;[exact(proj2 Link)|right;split;[rewrite Yo by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact OrdLink]]|split;[unfold Yl;apply Obs;left;unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia|]].
- left;exact Disabled.
- right;pose proof G as(h&_o&_f&_w&_&_&Hi&_&_&_&Room&Top' &_).
unfold Yl;rewrite Same;[apply Obs;left;unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia| | |].
+rewrite Yo by(pose proof(w2n_lt hp);lia);change(w2n Yy)with scratchStart in Hi;lia.
+intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad.
+intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad.
Qed.
End QcCn.
Module QcCo.
Import QDm Qbs QaC QaH Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qc7 QU ProtectedGlobal.
Import Parameters.
Import QG QQ QY Qgy QaX Qae Qad.
Import SourceSemantics.
Import Qac Qah QaT QaL.
Import lemmas.
Import Qaw QZ Qan Qhf QbY Qab Qau Qfw Qa8.
Import alignment.
Import QbL QsJ Qnh Qfv QfG QxQ Qdg QhA Qbm Qmm QA0 Qca QkG Qa9 QhN Qbj Qa2.
Import extra.
Import option.
Import Qap Qaz QbZ Qao QaP Qas Qt8.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcF QcN Qfk Q6P.
Import QcQ.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Import QQ QY Qgy QaX Qad Qah QaT QaL QG Qaw QZ QU Qan Qag QbY Qa8 QA0 QxQ QhN Qa2 Qac.
Import Qck.
Import Qap Qaz Qazp Qej Qaif Qas Qai1.
Import Qae QEC Qaa Qjm Qb0 Qbj QIR QxH QaC Qh7 Qyo.
Import QkG.
Import Qau Qg7 QDg Qa9 QhA Qbm Qmm Qca Qao Qoz QTO QaP Qhl Qeg Qhx Qj7 QBa QaH Qfv.
Import Qnh FrameIterationWork QfG Qdg.
Import QTP Qgb QbL Qrl Qbb.
Import ffi.
Import Qzk Qex Qap QvO Qa6 Qa3 Qa4 Qa2 QhS Qdu.
Import QF5 QxB QWM QaMt.
Import QcN Qfk QDm Qck QEC QkG Qjm Qb0 QxH.
Import Q6P QcCn QbM.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Theorem Yhh6 selected(Off:selected=152 \/selected=160)input ctxt s0 k sys s t1 lower child msg te bs pl rows n bo arr tx log builder fence first(h:word 64)r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaA s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock t1 ->opened_child_layout s child ->Yl s child 112=Word msg ->Yhv s msg te ->Ygt s msg bs ->Yc8 s bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->Ydu s child msg ->YaS s h r ->Yl s msg selected=Word(Yq r) ->Yn s h ->(selected=152 ->Yau r<=24) ->evaluate(preparation,s)=(None,t1) ->Yc8 t1 bs pl rows n bo arr tx log builder msg fence first/\ exists top r' hp,YaS t1 top r' /\Yq r'=Yq r/\Yau r'=Yau r/\ Yl t1 msg selected=Word(Yq r) /\Yn t1 hp/\w2n top<=w2n hp/\w2n hp<=w2n Yy.
Proof.
intros D start Sys Child U P Time Layout Link Empty Inputs Group Order Floor Handle Tr W Hs Bytes Prep.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Child)as Root;pose proof(path_mapped _ _ _ _ M0 Root)as M.
pose proof(YI _ _ _ _ Prep M)as M1.
pose proof(evaluate_invariants _ _ _ _ Prep)as(Dom1&_&Byte1&_).
pose proof Group as(hp&old&fresh&warm&H&Al&Hi&_).
unfold Yn in Hs,H;rewrite Hs in H;injection H as<-.
destruct(YaB YE preparation s)as(j&Wk).
destruct(YCC s t1 j(proj1 M)Prep Wk)as[(Same&_)|(depth&finish&value&i&Cde&Eq&PrepRun&_&End&_&Dd&Visit)].
- pose proof(f_equal fst Same:memory t1=memory s)as Mem;pose proof(f_equal snd Same:globals t1=globals s)as Gl.
split.
{ apply(Yd3Q s t1 bs pl rows n bo arr tx log builder msg fence first h h Group Hs);first[exact Al|lia|exact Dom1|exact Byte1|unfold Yn;now rewrite Gl|now rewrite Gl|intros;now rewrite Mem]. }
exists h,r,h;split;[exact(YeU s t1 h r Tr Dom1 Byte1(fun b len c _ _=>f_equal(fun m=>m c)Mem))|].
split;[reflexivity|split;[reflexivity|split;[unfold Yl;rewrite Mem;exact W|split;[unfold Yn;rewrite Gl;exact Hs|split;[lia|exact Hi]]]]].
- pose proof(Yea1 s)as PrepR.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ PrepR Visit))as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem;pose proof(f_equal snd Eq:globals depth=globals s)as Gl.
assert(L:opened_child_layout depth child)by(destruct Layout as(Fr&B&rec&G&E);split;[exact Fr|rewrite Gl;split;[exact B|exists rec;auto]]).
assert(K:Yl depth child 112=Word msg)by(unfold Yl;rewrite Mem;exact Link).
assert(Env:Yhv depth msg te)by(unfold Yhv,Yl in*;now rewrite Mem).
assert(Args:Ygt depth msg bs)by(unfold Ygt,Yl in*;now rewrite Mem).
assert(Fr:table_heap_frame s depth h h).
{ constructor;try assumption;try lia;try now rewrite Gl.
all:first[unfold Yn;rewrite Gl;exact Hs|now rewrite(proj2 Md),(proj2 M)|exact(YHw _ _ _ _(reached_trans _ _ _ _ _ _ PrepR Visit))|intros;now rewrite Mem]. }
pose proof(YDs s depth bs pl rows n bo arr tx log builder msg fence first h h Group Fr)as GD.
pose proof L as(Rec&Ev&_);pose proof Env as(Sized&_&Te&Zero).
assert(DomC:memaddrs depth(child+n2w 112)%w)by(apply(Ycn depth child 112 Md Rec);[lia|reflexivity]).
destruct(YRE false depth finish child msg te value(proj1 Md)Ev DomC K Te Zero PrepRun)as(dispatch&ended&val&At&Frame&Eval&EndF).
pose proof(path_mapped _ _ _ _ Md At)as Me.
assert(LinkE:Yao dispatch child 112 msg)by(change(Yao(Yj dispatch)child 112 msg);rewrite Frame;exact(conj DomC K)).
assert(InputsE:Ygt dispatch msg bs)by(change(Ygt(Yj dispatch)msg bs);now rewrite Frame).
assert(Ge:Yc8 dispatch bs pl rows n bo arr tx log builder msg fence first)by(change(Yc8(Yj dispatch)bs pl rows n bo arr tx log builder msg fence first);now rewrite Frame).
assert(HandleE:Ydu dispatch child msg).
{ change(Ydu(Yj dispatch)child msg);rewrite Frame;change(Ydu depth child msg);unfold Ydu,Yl in*;now rewrite Mem,Gl. }
assert(Cells:Yd9 child)by(apply Ylw;rewrite<-(proj2 Me);apply(Ycn dispatch child _ Me Rec);[lia|reflexivity|lia|reflexivity]).
assert(U':YB QG.entry_call start(lower+1))by(intros p a f args b ls sh Pair R Here Enter Cut Aren;exact(U p a f args b ls sh Pair R Here Enter ltac:(lia)Aren)).
assert(P':YA QG.entry_call start(lower+1))by(intros tag a sp fp R Cut;exact(P tag a sp fp R ltac:(lia))).
pose proof(evaluate_clock _ _ _ _ Prep)as T.
assert(TimeLoc:lower<=clock(snd(evaluate(YaM,dispatch))))by(pose proof(Ya8 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Visit At)Prep Eval)as C;rewrite Eval;cbn[snd];lia).
assert(Ord:YgG dispatch(child+n2w 168)%w)by(apply(Yu1 start s depth dispatch lower child _ M0(Yac _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root PrepR)ltac:(lia)Layout Visit Eq At);rewrite Yo by(pose proof(proj1 Cells);lia);lia).
assert(SFd:memory dispatch=memory s)by(rewrite<-Mem;exact(f_equal(@memory _ _)Frame)).
assert(Trd:YaS dispatch h r).
{ apply(YeU s dispatch h r Tr);[now rewrite(proj2 Me),(proj2 M)|rewrite(f_equal(@be _ _)Frame:be dispatch=be depth);exact(YHw _ _ _ _(reached_trans _ _ _ _ _ _ PrepR Visit))|intros b len c _ _;now rewrite SFd]. }
assert(Wd:Yl dispatch msg selected=Word(Yq r))by(unfold Yl;rewrite SFd;exact W).
assert(Hd:Yn dispatch h)by(unfold Yn;rewrite(f_equal(@globals _ _)Frame:globals dispatch=globals depth),Gl;exact Hs).
pose proof(reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ PrepR(reached_trans _ _ _ _ _ _ Visit At)))as SysD.
destruct(Yhh0 selected Off input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first h r D Sys SysD U P TimeLoc Cells Rec LinkE HandleE InputsE Ge Order Floor Ord Eval Trd Wd Hd Bytes)as(top&r' &Tre&E1&E2&We&He).
pose proof(Yhh2 input ctxt s0 k sys dispatch ended false val lower child bs pl rows n bo arr tx log builder msg fence first D Sys SysD U P TimeLoc Cells Rec LinkE HandleE InputsE Ge Order Floor Ord Eval)as Gend.
pose proof Gend as(he&_&_&_&He' &Ale&Hie&_).
pose proof(f_equal fst End:memory t1=memory finish)as MemT;pose proof(f_equal snd End:globals t1=globals finish)as GlT.
assert(MF:memory finish=memory ended)by exact(f_equal(@memory _ _)EndF).
assert(GF:globals finish=globals ended)by exact(f_equal(@globals _ _)EndF).
pose proof(evaluate_invariants _ _ _ _ Eval)as(_&_&ByteE&_).
assert(BeT:be t1=be ended).
{ rewrite Byte1,ByteE,(f_equal(@be _ _)Frame:be dispatch=be depth);exact(eq_sym(YHw _ _ _ _(reached_trans _ _ _ _ _ _ PrepR Visit))). }
pose proof(YI _ _ _ _ Eval Me)as Mend.
split.
{ apply(Yd3Q ended t1 bs pl rows n bo arr tx log builder msg fence first he he Gend He');first[exact Ale|lia|exact BeT|now rewrite(proj2 M1),(proj2 Mend)|unfold Yn;now rewrite GlT,GF|now rewrite GlT,GF|intros;now rewrite MemT,MF]. }
exists top,r',he;split;[apply(YeU ended t1 top r' Tre);[now rewrite(proj2 M1),(proj2 Mend)|exact BeT|intros b len c _ _;now rewrite MemT,MF]|].
split;[exact E1|split;[exact E2|split;[unfold Yl;rewrite MemT,MF;exact We|]]].
assert(Ht:Yn t1 he)by(unfold Yn in*;rewrite GlT,GF;exact He').
split;[exact Ht|split;[apply He;exact He'|exact Hie]].
Qed.
Theorem Yhh7 input ctxt s0 k sys s t lower child msg te bs pl rows n bo arr tx log builder fence first hp0 account storage:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaA s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock t ->opened_child_layout s child ->Yl s child 112=Word msg ->Yhv s msg te ->Ygt s msg bs ->Yc8 s bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->Ydu s child msg ->Yfs s hp0 child account storage ->Ybh s child msg ->w2n bs<=w2n(Yq account) ->w2n bs<=w2n(Yq storage) ->evaluate(preparation,s)=(None,t) -> (Yg8 s child ->Yg8 t child) /\exists hp acc,Yfs t hp child acc storage/\Ybh t child msg.
Proof.
intros D start Sys Child U P Time Layout Link Empty Inputs Group Order Floor Handle Rows Links LA LB Run.
pose proof(evaluate_invariants _ _ _ _ Run)as(Dt&_&Bt&_).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Child)as Root;pose proof(path_mapped _ _ _ _ M0 Root)as M.
destruct(YaB YE preparation s)as(work&Wk).
destruct(YCC s t work(proj1 M)Run Wk)as[(Same&_)|(depth&finish&rv&i&Cde&Eq&PrepRun&_&EndPrep&_&Dd&Visit)].
{ pose proof(f_equal fst Same:memory t=memory s)as Mem;split;[exact(Yd91 s t child Same)|exists hp0,account].
exact(conj(child_rows_data s t hp0 child account storage Mem Dt Bt Rows)(Yox s t child msg Mem Links)). }
pose proof(Yea1 s)as Prep.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Prep Visit))as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem;pose proof(f_equal snd Eq:globals depth=globals s)as Gl.
assert(L:opened_child_layout depth child)by(destruct Layout as(Fr&B&rec&G&E);split;[exact Fr|rewrite Gl;split;[exact B|exists rec;auto]]).
assert(K:Yl depth child 112=Word msg)by(unfold Yl;rewrite Mem;exact Link).
assert(Env:Yhv depth msg te)by(unfold Yhv,Yl in*;now rewrite Mem).
assert(Args:Ygt depth msg bs)by(unfold Ygt,Yl in*;now rewrite Mem).
pose proof Group as(hp&old&fresh&warm&H&Al&Hi&_).
assert(Fr:table_heap_frame s depth hp hp).
{ constructor;try assumption;try lia;try now rewrite Gl.
all:first[unfold Yn;rewrite Gl;exact H|now rewrite(proj2 Md),(proj2 M)|exact(Qbj.reached_byte_order _ _ _ _(reached_trans _ _ _ _ _ _ Prep Visit))|intros;now rewrite Mem]. }
pose proof(YDs s depth bs pl rows n bo arr tx log builder msg fence first hp hp Group Fr)as GD.
pose proof L as(Rec&Ev&_);pose proof Env as(Sized&_&Te&Zero).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(Ycn depth child 112 Md Rec);[lia|reflexivity]).
destruct(YRE false depth finish child msg te rv(proj1 Md)Ev Dom K Te Zero PrepRun)as(dispatch&ended&val&At&Frame&Eval&End).
pose proof(path_mapped _ _ _ _ Md At)as Me.
assert(LinkE:Yao dispatch child 112 msg)by(change(Yao(Yj dispatch)child 112 msg);rewrite Frame;exact(conj Dom K)).
assert(InputsE:Ygt dispatch msg bs)by(change(Ygt(Yj dispatch)msg bs);now rewrite Frame).
assert(Ge:Yc8 dispatch bs pl rows n bo arr tx log builder msg fence first)by(change(Yc8(Yj dispatch)bs pl rows n bo arr tx log builder msg fence first);now rewrite Frame).
assert(HandleE:Ydu dispatch child msg).
{ change(Ydu(Yj dispatch)child msg);rewrite Frame;change(Ydu depth child msg);unfold Ydu,Yl in*;now rewrite Mem,Gl. }
assert(Cells:Yd9 child)by(apply Ylw;rewrite<-(proj2 Me);apply(Ycn dispatch child _ Me Rec);[lia|reflexivity|lia|reflexivity]).
assert(U':YB QG.entry_call start(lower+1))by(intros p a f args b ls sh Pair R Here Enter Cut Aren;exact(U p a f args b ls sh Pair R Here Enter ltac:(lia)Aren)).
assert(P':YA QG.entry_call start(lower+1))by(intros tag a sp fp R Cut;exact(P tag a sp fp R ltac:(lia))).
pose proof(evaluate_clock _ _ _ _ Run)as T.
assert(TimeLoc:lower<=clock(snd(evaluate(YaM,dispatch))))by(pose proof(Ya8 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Visit At)Run Eval)as C;rewrite Eval;cbn[snd];lia).
assert(Ord:forall f,f=168 \/f=176 ->YgG dispatch(child+n2w f)%w).
{ intros f Choice;apply(Yu1 start s depth dispatch lower child _ M0(Yac _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At);rewrite Yo by(pose proof(proj1 Cells);destruct Choice as[->| ->];lia);lia. }
pose proof(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At))as From.
assert(Rd:Yfs depth hp0 child account storage)by(exact(child_rows_data s depth hp0 child account storage Mem ltac:(now rewrite(proj2 Md),(proj2 M))(Qbj.reached_byte_order _ _ _ _(reached_trans _ _ _ _ _ _ Prep Visit))Rows)).
pose proof(Yox s depth _ _ Mem Links)as Ld.
destruct(Yhh1 input ctxt s0 k sys dispatch ended false val lower child bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ Child From)U P TimeLoc Cells Rec LinkE HandleE InputsE Ge Order Floor Ord hp0 account storage(Yi2 depth dispatch _ _ _ _ Frame Rd)(Yox depth dispatch _ _(f_equal(@memory _ _)Frame)Ld)LA LB Eval)as(gate&z&hp1&Gate&Body&Same&G&Pair&WarmLinks).
assert(Edispatch:FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child))by(change(FLOOKUP(globals(Yj dispatch))(strlit "ev")=Some(ValWord child));rewrite Frame;exact Ev).
assert(Egate:FLOOKUP(globals gate)(strlit "ev")=Some(ValWord child))by(rewrite(proj2(Yai _ _(proj1 active_writer_table)_ dispatch _ _(proj1 Me)dispatch_keeps_ev Gate));exact Edispatch).
pose proof(reached_trans _ _ _ _ _ _ Child From)as Active.
destruct(Yhgq input ctxt s0 k sys dispatch gate z false val lower child bs pl rows n bo arr tx log builder msg fence first hp1 account storage D Sys Active Gate U P TimeLoc Edispatch Cells(proj2 LinkE)Egate Rec G Order Floor Pair WarmLinks LA LB Ord Body)as(top&acc&Rz&Lz).
assert(Fz:Yj finish=Yj z)by(now rewrite End,Same).
assert(MemZ:memory t=memory z).
{ rewrite(f_equal fst EndPrep:memory t=memory finish);exact(f_equal(@memory _ _)Fz). }
pose proof(path_mapped _ _ _ _ Me Gate)as Mg;pose proof(YI _ _ _ _ Body Mg)as Mz.
assert(DomZ:memaddrs t=memaddrs z)by(rewrite Dt,(proj2 M),(proj2 Mz);reflexivity).
assert(ByteZ:be t=be z).
{ rewrite Bt,(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Body)))).
symmetry;exact(Qbj.reached_byte_order _ _ _ _(reached_trans _ _ _ _ _ _ From Gate)). }
split.
{ intros Stack;apply(Yd91 finish t child EndPrep).
assert(Words:forall j,List.In j[8;16;232] ->Yl finish child j=Yl s child j).
{ intros j Member;assert(O:YgG dispatch(child+n2w j)%w).
{ apply(Yu1 start s depth dispatch lower child _ M0(Yac _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At).
assert(j<=232)by(destruct Member as[<-|[<-|[<-|[]]]];lia);rewrite Yo by(pose proof(proj1 Cells);lia);lia. }
pose proof(Yhh3 input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first j D Sys(reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At)))U P TimeLoc Cells Rec LinkE HandleE InputsE Ge Order Floor(Ord _(or_introl eq_refl))Member O Eval)as Held.
change(Yl(Yj finish)child j=Yl s child j);rewrite End;change(Yl ended child j=Yl s child j);rewrite Held.
change(Yl(Yj dispatch)child j=Yl s child j);rewrite Frame;change(Yl depth child j=Yl s child j);unfold Yl;now rewrite Mem. }
destruct Stack as(base&h&cap&fp&sp&Ptr&Ht&Cap&Size&Limit&Low&Fits&Sp&Fp&Floor0&Ordered&Upper).
assert(O:Yeq(w2n child)(globals depth))by(exists fp,sp;rewrite Gl;auto).
destruct(YdZk depth finish rv _(proj1 Md)O PrepRun)as(f&p&FpEnd&Sz&Both).
pose proof(YbN _ _(@YnJ _ _)_ depth_keeps_frame_floor depth finish _(proj1 Md)PrepRun)as Keep.
rewrite Gl,Fp in Keep;rewrite Keep in FpEnd;injection FpEnd as<-.
exists base,h,cap,fp,p;rewrite !Words by(cbn;auto);repeat first[assumption|split|lia]. }
exists top,acc;exact(conj(child_rows_data z t top child acc storage MemZ DomZ ByteZ Rz) (Yox z t child msg MemZ Lz)).
Qed.
Theorem Yhh8 input ctxt s0 k sys s t lower child msg te bs pl rows n bo arr tx log builder fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaA s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock t ->opened_child_layout s child ->Yl s child 112=Word msg ->Yhv s msg te ->Ygt s msg bs ->Yc8 s bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->Ydu s child msg ->evaluate(preparation,s)=(None,t) ->Yl t child 112=Word msg/\Yl t msg 136=Word(n2w 0) /\ (Yl t msg 168=Word(n2w 1) \/Yl t msg 104=Yl s msg 24) /\ forall operand,Ya sys(strlit "target")operand ->Yl s msg 104=Word operand ->Yl t msg 168=Word(n2w 1) \/memory t operand=memory s operand.
Proof.
intros D start Sys Child U P Time Layout Link Empty Inputs Group Order Floor Handle Run.
pose proof(evaluate_invariants _ _ _ _ Run)as(Dt&_&Bt&_).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Child)as Root;pose proof(path_mapped _ _ _ _ M0 Root)as M.
destruct(YaB YE preparation s)as(work&Wk).
destruct(YCC s t work(proj1 M)Run Wk)as[(Same&_)|(depth&finish&rv&i&Cde&Eq&PrepRun&_&EndPrep&_&Dd&Visit)].
{ pose proof(f_equal fst Same:memory t=memory s)as Mem.
destruct Inputs as(ptr&_&_&To&_&Code&Flag&_).
unfold Yl in*;rewrite Mem;split;[exact Link|split;[exact Flag|split;[right;congruence|auto]]]. }
pose proof(Yea1 s)as Prep.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Prep Visit))as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem;pose proof(f_equal snd Eq:globals depth=globals s)as Gl.
assert(L:opened_child_layout depth child)by(destruct Layout as(Fr&B&rec&G&E);split;[exact Fr|rewrite Gl;split;[exact B|exists rec;auto]]).
assert(K:Yl depth child 112=Word msg)by(unfold Yl;rewrite Mem;exact Link).
assert(Env:Yhv depth msg te)by(unfold Yhv,Yl in*;now rewrite Mem).
assert(Args:Ygt depth msg bs)by(unfold Ygt,Yl in*;now rewrite Mem).
pose proof Group as(hp&old&fresh&warm&H&Al&Hi&_).
assert(Fr:table_heap_frame s depth hp hp).
{ constructor;try assumption;try lia;try now rewrite Gl.
all:first[unfold Yn;rewrite Gl;exact H|now rewrite(proj2 Md),(proj2 M)|exact(Qbj.reached_byte_order _ _ _ _(reached_trans _ _ _ _ _ _ Prep Visit))|intros;now rewrite Mem]. }
pose proof(YDs s depth bs pl rows n bo arr tx log builder msg fence first hp hp Group Fr)as GD.
pose proof L as(Rec&Ev&_);pose proof Env as(Sized&_&Te&Zero).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(Ycn depth child 112 Md Rec);[lia|reflexivity]).
destruct(YRE false depth finish child msg te rv(proj1 Md)Ev Dom K Te Zero PrepRun)as(dispatch&ended&val&At&Frame&Eval&End).
pose proof(path_mapped _ _ _ _ Md At)as Me.
assert(LinkE:Yao dispatch child 112 msg)by(change(Yao(Yj dispatch)child 112 msg);rewrite Frame;exact(conj Dom K)).
assert(InputsE:Ygt dispatch msg bs)by(change(Ygt(Yj dispatch)msg bs);now rewrite Frame).
assert(Ge:Yc8 dispatch bs pl rows n bo arr tx log builder msg fence first)by(change(Yc8(Yj dispatch)bs pl rows n bo arr tx log builder msg fence first);now rewrite Frame).
assert(HandleE:Ydu dispatch child msg).
{ change(Ydu(Yj dispatch)child msg);rewrite Frame;change(Ydu depth child msg);unfold Ydu,Yl in*;now rewrite Mem,Gl. }
assert(Cells:Yd9 child)by(apply Ylw;rewrite<-(proj2 Me);apply(Ycn dispatch child _ Me Rec);[lia|reflexivity|lia|reflexivity]).
assert(U':YB QG.entry_call start(lower+1))by(intros p a f args b ls sh Pair R Here Enter Cut Aren;exact(U p a f args b ls sh Pair R Here Enter ltac:(lia)Aren)).
assert(P':YA QG.entry_call start(lower+1))by(intros tag a sp fp R Cut;exact(P tag a sp fp R ltac:(lia))).
pose proof(evaluate_clock _ _ _ _ Run)as T.
assert(TimeLoc:lower<=clock(snd(evaluate(YaM,dispatch))))by(pose proof(Ya8 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Visit At)Run Eval)as C;rewrite Eval;cbn[snd];lia).
assert(Ord:forall f,f=168 \/f=176 ->YgG dispatch(child+n2w f)%w).
{ intros f Choice;apply(Yu1 start s depth dispatch lower child _ M0(Yac _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At);rewrite Yo by(pose proof(proj1 Cells);destruct Choice as[->| ->];lia);lia. }
assert(O:YgG dispatch(child+n2w 112)%w)by(apply(Yu1 start s depth dispatch lower child _ M0(Yac _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At);rewrite Yo by(pose proof(proj1 Cells);lia);lia).
destruct(Yhh5 input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At)))U P TimeLoc Cells Rec LinkE HandleE InputsE Ge Order Floor(Ord _(or_introl eq_refl))O Eval)as(Lk&Transfer&Code).
assert(MEnd:memory t=memory finish)by exact(f_equal fst EndPrep).
assert(EndMem:memory finish=memory ended)by exact(f_equal(@memory _ _)End).
assert(DispatchMem:memory dispatch=memory depth)by exact(f_equal(@memory _ _)Frame).
pose proof InputsE as(ptr&_&_&To&_&CodeAddr&Flag&_).
unfold Yl in*;rewrite MEnd,EndMem.
split;[exact Lk|split;[exact(eq_trans Transfer Flag)|split]].
- destruct Code as[Off|Unchanged];[now left|right;rewrite<-Mem,<-DispatchMem;congruence].
- intros operand BoundTarget Operand.
assert(Oe:Yl dispatch msg 104=Word operand)by(unfold Yl;now rewrite DispatchMem,Mem).
destruct(Yhh4 input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first operand D Sys(reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At)))U P TimeLoc Cells Rec LinkE HandleE InputsE Ge Order Floor(Ord _(or_introl eq_refl))O Eval BoundTarget Oe)as[Off|Held].
+now left.
+right;now rewrite Held,DispatchMem,Mem.
Qed.
End QcCo.
Module QcCp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QCQ QaH Qag Qjv Qai Qf0 QJ Qaf QG Qaj QQ QN QT Qac Qfv QbL Qae Qad QU Q9Y Qbv Qpl QaX Qa5 QjV Qul Qgq QdV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QY Qbv Qyf QwG QHz QlD QbU Qb2 Qb3R QDX QZ3 Qfr Qg8 QaC Qhj Qas Qbs Qbj Qba QaT.
Definition Yhh9 {F}(s:state 64 F)msg:=exists bs pl rows n bo arr tx log buf ws dir floor(packet stop fence first:word 64)owns,registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\ YbI s msg/\88<=w2n bs/\w2n msg+176<=w2n packet/\ (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) /\ owns packet(w2n stop-w2n packet).
Theorem YhhA {F}(start sc e w o:state 64 F)msg lower bo arr pl rows n bs c protected:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YcQ sc ->lower<=clock sc ->Ya sc(strlit "m")msg ->YPf start sc bo arr pl rows n bs c protected ->reached YcQ sc YhK e ->Yx e=Yx sc ->follows_route Y0S YhK e(YrQ(strlit "process_message"))w ->Yx o=Yx w ->reached QG.entry_call start root_open o ->Yhh9 o msg.
Proof.
intros M B U P Rc Time Mc Cat Entry G0 Route Out Ro.
destruct Cat as(tx&log&buf&dir&floor&fence&anchor&_&_&_&_&_&_&_&_&Prior&Seed&Install&mv&first&Named&Warm&_).
unfold Ya in Named,Mc;rewrite Mc in Named;injection Named as<-.
destruct(Install msg first Warm)as(Tables&_);pose proof Tables as(top&old&fresh&warm&H&A&Cap&Bs&Tx&Fence&Msg&Top&_).
assert(Reg:YpK sc msg).
{ apply(YbeJ start sc msg M);[|exact Rc|exact Mc].
intros en R Before;eapply(YLY start lower M B U P);[right;reflexivity|exact R|lia]. }
destruct(Y2s sc e msg(f_equal snd G0)Reg)as(hp&fp&sp&Ptr&Ord&Ext).
assert(Me:memory e=memory sc)by exact(f_equal fst G0).
assert(Ge:globals e=globals sc)by exact(f_equal snd G0).
pose proof(proj1 Ptr)as He;unfold Yn in H;rewrite Ge,H in He;injection He as<-.
assert(C:code e=Yi)by exact(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Rc Entry)).
change(follows_route(Ypo++[seq_first;conditional_no])YhK e(YrQ(strlit "process_message"))w)in Route.
destruct(YHl _ _ _ _ _ _ Route)as(r&mid&Pre&Tail).
destruct(YVP e mid r C Pre)as(_& ->).
pose proof(Yecw _ _ _ Tail)as ->.
destruct(YMQ e mid YdR top fp sp C Ptr Ord Pre)as(New&OrdNew&Grow&Keep).
assert(Mo:memory o=memory mid)by exact(f_equal fst Out).
assert(Go:globals o=globals mid)by exact(f_equal snd Out).
set(stop:=Yab top(n2w 96))in*.
assert(Keys:forall k,In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals o)k=FLOOKUP(globals sc)k).
{ intros k I;rewrite Go,<-Ge;exact(YBi k(proj1(forallb_forall _ _)wrapper_catalog_globals k I)e mid YdR top fp sp C Ptr Ord Pre). }
assert(Frame:table_heap_frame sc o top stop).
{ constructor.
- exact H.
- unfold Yn;rewrite Go;exact(proj1 New).
- exact(proj1(proj2(proj2(proj2(proj2(proj2 OrdNew)))))).
- change(w2n top<=w2n stop<=scratchStart);pose proof(proj1(proj2 OrdNew));lia.
- apply Keys;cbn;auto.
- apply Keys;cbn;auto.
- rewrite(YbJ _ _ _ _ Ro),(YbJ _ _ _ _ Rc);reflexivity.
- rewrite(reached_byte_order _ _ _ _ Ro),(reached_byte_order _ _ _ _ Rc);reflexivity.
- intros a Hi;rewrite Mo,Keep by exact Hi;exact(f_equal(fun m=>m a)Me). }
pose proof(Y9q sc o top stop bs pl rows n bo arr tx log buf c dir floor fence first msg _(path_mapped _ _ _ _ M Rc)Tables Prior Frame Grow Keys)as(Runtime&_).
assert(Own:Yaj(YNi(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)protected arr)top stop top(w2n stop-w2n top))by(right;auto).
destruct(Seed o top stop msg first _ Warm Frame(fun k I=>Keys k(or_intror(or_intror I)))Runtime Own)as(Scan&Index&_).
pose proof Runtime as(h&os&fs&ws&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
assert(Low:88<=w2n bs)by(exact(proj1(Bounds bs 80 ltac:(left;left;left;left;left;split;reflexivity)))).
exists bs,pl,rows,n,bo,arr,tx,log,buf,c,dir,floor,top,stop,fence,first;eexists;split;[exact Scan|split;[exact Index|split;[exact Low|split;[lia|split;[|exact Own]]]]].
intros b len Reg0;left;left;exact Reg0.
Qed.
Example YeEI:forallb(fun k=>forallb(entry_ok k Yd21)(functions guestAst) &&keeps_key k Yd21 YfN) [strlit "bs";strlit "ts";strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
End QcCp.
Module QcCq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbIf QbIK QxB Qce QbIi QOE Qae Qad QnJ QG QJ SiteTracker QeL QU QFg Q8c QQ QT Qac Qaw Qah.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QaA Qh8 QRt Qawi Qag QbIL QaEf QbII QaP.
Lemma YhhB {F}(s t:state 64 F)tab body ls rt rv:mapped s ->Yn s tab ->w2n tab+88<=w2n Yy ->QJ.entry_call s(strlit "htab_new")YfgV body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return rv),t) ->YfgY s t/\ forall a,w2n a+8<=w2n tab \/w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros M H Fit Enter Run;destruct(YfgW s body ls rt(proj1 M)Enter)as(-> &K&C).
set(e:=set_locals ls(dec_clock s))in*;split.
- intros k I;pose proof(proj1(forallb_forall _ _)YeGH k I)as Q.
apply andb_true_iff in Q as[A B];exact(Yap k _ A(_,e)(proj1 M)B _ _ Run).
- intros a[Lo|Hi];[exact(Ybnd e t tab rv M H ltac:(lia)Run a Lo)|].
assert(After:w2n tab+88<=w2n a)by lia.
exact(YfgR e t tab _ _ rv(Yja a(memory s a)) (proj1 M)H ltac:(lia)K C Run(fun x Eq=>or_intror(eq_ind_r(fun y=>w2n tab+88<=w2n y)After Eq))eq_refl).
Qed.
Lemma YhhC {F}(s t:state 64 F)tab:mapped s ->Yfga s tab ->Ya s(strlit "written")tab -> (forall v,eval s Yfhj=Some v ->exists ptr,v=ValWord ptr/\sourceBase<=w2n ptr/\w2n ptr+27<=w2n tab) ->evaluate(Yfhk,s)=(None,t) ->YfgY s t/\ forall a,w2n a+8<=w2n tab \/w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros M State W Keys Opt;unfold Yfhk in Opt;rewrite evaluate_eqn in Opt;cbn[evaluate_body]in Opt.
destruct(eval s recipient_guard)as[[[b]| |]|];try discriminate;destruct(negb _).
- destruct(QaA.YbM _ _ _ _ _ Opt Logic.I)as(vs&p&ls&rt&rv&mid&Args&_).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "written");Yfhj;Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "written")))with(FLOOKUP(locals s)(strlit "written"))in Args;rewrite W in Args.
destruct(eval s Yfhj)as[v|]eqn:R in Args;[|discriminate Args].
destruct(Keys v R)as(ptr& -> &Lo&Hi).
destruct(Yfgc s t tab ptr _ M W R Lo Hi State Opt)as(_&Names&_&_&Keep).
exact(conj Names Keep).
- rewrite evaluate_eqn in Opt;injection Opt as<-;split;[intros k I|intros a Bound];reflexivity.
Qed.
Theorem YhhD input ctxt s0 k name q s body ls rt rv fin:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(DecCall name One(strlit "htab_new")YfgV q)s ->QJ.entry_call s(strlit "htab_new")YfgV body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return rv),fin) ->exists tab stop,rv=ValWord tab/\sourceBase<=w2n tab/\YyG fin tab stop 20 24/\Yn s tab/\YfgY s fin/\ forall a,w2n a+8<=w2n tab \/w2n Yy<=w2n a ->memory fin a=memory s a.
Proof.
intros D start At Enter Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct constructor_heap_checks as(W&I&B).
destruct(Ydb2 start s YfhT(DecCall name One(strlit "htab_new")YfgV q)M(Yac _ _ _ D)W I eq_refl eq_refl B eq_refl At)as(tab&Ptr&Base&High&Align).
pose proof Enter as E0.
destruct(YfgW _ _ _ _(proj1 Ms)Enter)as(-> &K&Cap).
destruct(Y4J(set_locals ls(dec_clock s))fin tab 20 24 4 rv Ms Ptr Base High Align ltac:(vm_compute;reflexivity)K Cap Run)as(Id&stop&New).
pose proof New as(_&_&Width&_).
exists tab,stop;split;[exact Id|split;[exact Base|split;[exact New|split;[exact Ptr|]]]].
exact(YhhB s fin tab _ ls rt rv Ms Ptr ltac:(lia)E0 Run).
Qed.
End QcCq.
Module QcCr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbIK Q2v QbIg QbIJ QxB QbIi QOE Qbc Qae QnJ QG QY QJ SiteTracker QeL QU QFg QEO Q8c QQ QT Qac Qah.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QbIm QHr QbIl Qba Qbj QcCq QbIn Qh8.
Theorem YhhE input ctxt s0 k en final:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YcA en ->lreach YcA en Ykc final ->Yfht en ->exists written second,sourceBase<=w2n written/\w2n written+88<=w2n second/\YiY final written second/\ Ya final(strlit "written")written/\Ya final(strlit "set_for")second/\ Yn en written/\YTG en final written.
Proof.
intros D start Root R Keys.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(YbJ _ _ _ _(Yaa _ _ _ _ R))as Domain.
pose proof(reached_byte_order _ _ _ _(Yaa _ _ _ _ R))as Endian.
pose proof(lr0 YcA en)as P.
rewrite written_prefix_shape in R.
change(lreach YcA en(Dec(strlit "msg")One Y9z(Dec(strlit "te")One(YfhY 8)(Dec(strlit "benv")One(YfhY 0) (DecCall(strlit "written")One(strlit "htab_new")YfgV YfhX))))en)in P.
destruct(tdecl _ _ _ _ _ _ _ _ _ P R)as[(Bad&_)|(v&V&P1&R1)];[discriminate Bad|].
destruct(tdecl _ _ _ _ _ _ _ _ _ P1 R1)as[(Bad&_)|(te&T&P2&R2)];[discriminate Bad|].
destruct(tdecl _ _ _ _ _ _ _ _ _ P2 R2)as[(Bad&_)|(ben&Bn&P3&R3)];[discriminate Bad|].
destruct(tdec _ _ _ _ _ _ _ _ _ _ P3 R3)as[(Bad&_)|(body0&ls0&rt0&rv&fin0&Enter0&Run0&_&P4&R4)];[discriminate Bad|].
destruct(YhhD input ctxt s0 k _ _ _ _ _ _ _ _ D(reached_trans _ _ _ _ _ _ Root(Yaa _ _ _ _ P3))Enter0 Run0)as(tab&stop& -> &Base&New&Initial&Names0&Keep0).
match type of P4 with lreach _ _ _ ?g=>set(gate:=g)in*end.
assert(Written:Ya gate(strlit "written")tab)by apply YqD.
clear P P1 P2 P3 R R1 R2 R3;rename P4 into P;rename R4 into R.
pose proof(path_mapped _ _ _ _ Me(Yaa _ _ _ _ P))as Mg.
rewrite written_first_site in P,R.
destruct(tseq _ _ _ _ _ _ _ P R)as[(Bad&_)|[At|(z&Run1&P2&R2)]];[discriminate Bad| |].
{ destruct(lreach_first _ _ _ _ At)as[(Bad&_)|(? & ? &L&_)];[discriminate Bad|inversion L]. }
destruct(YfgT _ _ _ _ _ Mg Written New Run1)as(Gl1&Loc&Ptr&Owned&Keep1).
pose proof New as(_&Al&Size&_).
pose proof(Yfgb z tab stop Ptr Al(proj2 Size)Base Owned)as State.
pose proof(YI _ _ _ _ Run1 Mg)as Mz.
rewrite recipient_prefix_shape in P2,R2.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P2 R2)as[(Bad&_)|(rd&rl&rr&rv&mid&Call&Read&_&P3&R3)];[discriminate Bad|].
set(cond:=set_var(strlit "vz")rv(set_locals(locals z)mid))in*.
destruct Call as(vs&Args&Look&_);rewrite(proj1 Mz)in Look.
pose proof(Yb3 2(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs rd rl rr Look(set_locals rl(dec_clock z))mid _(proj1 Mz)Read)as Data.
destruct(evaluate_invariants _ _ _ _ Read)as(Dom&_&Byte&_).
assert(Mem:memory cond=memory z)by exact(f_equal fst Data).
assert(Gl:globals cond=globals z)by exact(f_equal snd Data).
assert(Pc:Yn cond stop)by(unfold Yn;rewrite Gl;exact Ptr).
assert(Sc:Yfga cond tab).
{ apply(Yfhm z cond tab State Base Dom Byte).
intros h H;unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
exists stop;split;[exact Pc|split;[exact Al|split;[lia|intros;now rewrite Mem]]]. }
assert(Wc:Ya cond(strlit "written")tab).
{ unfold cond,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;exact Written. }
destruct(tseq _ _ _ _ _ _ _ P3 R3)as[(Bad&_)|[At|(u&Opt&P4&R4)]];[discriminate Bad| |].
{ unfold Yfhk in At;destruct(tif _ _ _ _ _ _ _ _(lr0 _ _)At)as[(Bad&_)|(w&_&_&In)];[discriminate Bad|].
destruct(negb(bool_decide(w=n2w 0)))in In;destruct(lreach_first _ _ _ _ In)as[(Bad&_)|(? & ? &L&_)];try solve[inversion L|discriminate Bad]. }
pose proof(path_mapped _ _ _ _ Me(Yaa _ _ _ _ P3))as Mc.
destruct(Yfhu cond u tab Mc Sc Wc(fun v E=>Keys cond tab v P3 Wc E)Opt)as(Wu&Su).
destruct(YhhC cond u tab Mc Sc Wc(fun v E=>Keys cond tab v P3 Wc E)Opt)as(NamesOpt&KeepOpt).
pose proof(reached_trans _ _ _ _ _ _ Root(Yaa _ _ _ _ P4))as Site.
rewrite second_binding_shape in P4,R4.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P4 R4)as[(Bad&_)|(body&ls&rt&bound_value&fin&Enter&Run&_&P5&R5)];[discriminate Bad|].
destruct(Yfhs input ctxt s0 k u body ls rt bound_value fin tab D Site Su Base Wu Enter Run)as(second&Id&Order&Pair&First&Second).
destruct(YhhD input ctxt s0 k _ _ _ _ _ _ _ _ D Site Enter Run)as(second' &endp&Id' &_&_&Before&Names2&Keep2).
rewrite Id in Id';injection Id' as<-.
pose proof(YfsQ Ykc _ _ ltac:(intros;discriminate)R5)as ->.
exists tab,second;split;[exact Base|split;[exact Order|split;[exact Pair|split;[exact First|split;[exact Second|split;[exact Initial|]]]]]].
split.
- intros name I;change(FLOOKUP(globals fin)name=FLOOKUP(globals en)name).
rewrite(Names2 name I),(NamesOpt name I),Gl,Gl1;exact(Names0 name I).
- split;[exact Domain|split;[exact Endian|split]].
+pose proof Pair as(h&a&d&H&_);exists tab,h;split;[exact Initial|split;[exact H|]].
pose proof(Yvh _ tab second h Pair H);lia.
+intros a Away;change(memory fin a=memory en a).
rewrite(Keep2 a ltac:(destruct Away;[left|right];lia)),(KeepOpt a Away),Mem.
rewrite(Keep1 a ltac:(destruct Away;[left|right];lia));exact(Keep0 a Away).
Qed.
Import QTe.
End QcCr.
Module Qt5.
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
Import QaH Qa4 FrameIterationWork.
Import QaR Qbq QjT Qdu QU.
Import Qnw SiteTracker QbM Qw5.
Import QwY QU1 QQa QhS QT Qao Qnr QJ Qab Qcd QN QG QiS Qjf QmG Qjz.
Import Base.
Import SourceSemantics.
Import QT QU QbM QJ QN QG Qao Qjz QcF.
Import Parameters.
Import extra.
Import Q1K QZT QcF QxB QF5 Qa6.
Import QbE5 QbB1 QbAy QAT QpC QbB0 Qcd Qab QbM.
Import QiS SiteTracker.
Import Qjf Qjz Qdu QG QJ QN QT QU1 Qao Q9d Qm3 QbQg QQa.
Import list.
Import QZj Q8p QbBU QbBV QbBX Q93 QAT Qko QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qjf.
Import QfG Qcd.
Import QbM.
Import QT QN QU Qbd QaP Qao QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import QaF Qa6 QDC Qub Qwi Qa3 Qbz QPj Qgz QjT Qbq QG QaR Qkt Qa4 Qex Q5O.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import QjT QgV QmJ.
Import Q1K QfG QZT QcF QG QT QN QJ QU Qab QF5 QxB.
Import Q8V FrameIterationWork Qex QaF Qgz QaH Qao Qbd.
Import Relations.
Import Qbq Qa4 FrameIterationWork QU Qex Qa3 QaR QaH.
Import panSem.
Import Qbz Qao Qa3 Qab.
Import lemmas.
Import QT QN QU QdL.
Import asm.
Import Qqo Qa6 Qmk.
Import Qj4 QfR.
Import alignment.
Import QsL QE6 Qtb Qcu.
Import QP8.
Import FrameIterationWork.
Import QzF.
Import QT QN QU Qao Qa3 Qoa Qa6 QG QJ.
Import ProtectedGlobal Qau Qa8.
Import Qab QLu QaM QIL QCI.
Import Qbq.
Import finite_map alist.
Import QN QT QJ QU QPa QG QPO Qoz Qtb QbL Qao QBG Qcu QsL Qkt QU5 QE6.
Import Qa4 FrameIterationWork.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmJ QG QuK Qi2 QbY Qe4 QSV.
Import Qa4 FrameIterationWork QvO Qzk QaR QfR.
Import Qa3 Qgz.
Import ProtectedGlobal.
Import QkC QiP QN QU QT QJ.
Import alist.
Import panProps.
Import Qgb.
Import ProtectedGlobal.
Import QaM QvB QkC QBW Qtb QzD Qa4 QBy QBX QCD Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import QIS QJk QG QaH QT QU Qao QN QuX Qbd QbZ QiP Qab.
Import FrameIterationWork.
Import QJ Qem QRI.
Import Qbs QaF QU2 Qub Qgz Qbz QAt Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import BBPc.
Import Qgk QV5.
Import BBCopy.
Import Qko Qdu QG QpN.
Import QRU ProtectedGlobal Qas.
Import Qb5d Q9P Q9F Qb5e Qb5f QaM QsL QCJ.
Import QT QN QU Qbd Qao QaH QaF FrameIterationWork QJ Qab.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import Qex Qcu QjJ QcB Qbs Q2I QQ2 QcF.
Import Qub.
Import QQ2.
Import QPP QTK QFg QsL QzF Qko QkC QT QN QU Qbd QaP Qao.
Import Qex QaH QaF FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QG QKY Qhx Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import words alignment.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNb QNT Qkt Qcd Qa3 QOa QNo QNU QOi.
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
Import Qeg.
Import Classical.
Import Qkm.
Import Qv8 QDD QL7 QCO.
Import Qw6 Qmx FirstDirectRows Qas Qg7.
Import Qit QSM QaT QjN QRz QRU Qbs.
Import QbZ QuX.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow QrD QwC Qo7 QpC CoreSites3 Qr0 Qko.
Import QIB LinDom LinRel.
Import QEw QbQz.
Import QRo.
Import Qeg.
Import Q7S QbRZ.
Import QadW.
Import Qo3 QaMd QCF QAx.
Import Qdu QcF Qaqm Qw5.
Import QPP SiteTracker QFg QeL QsL QzF.
Import Qau QkC Qh8 QTK Qbq Qoz QaX Qgv QG5.
Import Q4M.
Import Qzk Qbd.
Import FrameIterationWork Qex.
Import QvO.
Import ProtectedGlobal.
Import QaF QaH Qcd QG QPr QD7 QaP.
Import QDC Qwi Qa4 Qgz Qub Q8v QbL Qcu Qa3 Qkt Qbz Qab QdL Qmk.
Import QaR QfR Qqm QJ.
Import Qbb QU Qao Qa6 QN QT QnJ.
Import Qab Q2f QPr.
Import SourceAllocation.
Import QD7 Qa3.
Import Qbz.
Import QU2 Qkj.
Import ProtectedGlobal.
Import Qhz QAt QlD QeL Qi7 Qub Qo3 Ql8 Qwi QaF Qgz Qab.
Import Qbb SiteTracker.
Import QaM.
Import QeL QZO.
Import Qmk Qj4.
Import Qcd.
Import QaP Qa6.
Import QBG MessageFields.
Import QwY Qjf QiS Qjz.
Import QD7 Q2f Qkj QRI Qwi.
Import QAt Qbz QmG QQa.
Import Qub Qbq QbM.
Import Qfs Qgz Qa4 Q9c Q0J Qgk Ql8 QV5.
Import SiteTracker.
Import Qkt.
Import FrameIterationWork Qbd QaF.
Import Qa9F Qa3 Qao QE6 Qa3D.
Import QbF2 QbZ QSV.
Import Qh7 Qhx QbL Qbb Qg7.
Import Qas.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Import QaX QaT QG QU Qhf QbY Qab Qau Qfw Qa8 Qbs.
Import Ast HostMemory.
Import QIL Qadp.
Import Qg7.
Import QnJ Qau Qa8.
Import QaP Qh5 Qeg QmM Qhl Qgv Qj7 Qh7 QaT.
Import QG QaM Qab QbM.
Import QaH Qc7 QkC QU2 Qbs QlD QeL Ql8 Qo3.
Import QAt.
Import QPj.
Import ProtectedGlobal.
Import FrameIterationWork Qex.
Import Qdu Qkj Qfs Qwi QN QT QU Qao Qa6 Qgz Qub Qbb Qa3 Qard QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import QgV QmJ.
Import Q0J.
Import QbCU QbCY QbCX Qgk QbCP QbCe Qo7 QbCk Qi7 Qard Qem QeL QbDO Qo3.
Import QbDS QV5.
Import QnJ Qmk.
Import Qit.
Import QD7 QsL.
Import Qh5.
Import QXJ.
Import QadP Qwi Qgz QbC8.
Import QbD2 Qfs Qkj Qbz.
Import QiS Qjf Qaqq Qjz QAt QjT.
Import Qhf Qfw Qa8.
Import Qa3 Qoa QLu.
Import QSK Qub.
Import Q6N.
Import Qgv QiP.
Import QzD QaCq Qhz.
Import QacV QIL.
Import ReachReturning Q0h.
Import Qa6.
Import QLT.
Import Qgn Qzk.
Import ReachKey.
Import QkC QDL QaMl.
Import QzF.
Import QbS5 QCI.
Import QbS6 Qbq QaR.
Import QbC5 QbC4 Qcu.
Import Q9c QbCH.
Import BBCall QbC7 QbCV.
Import QgR.
Import Qbs.
Import Qc7 ProtectedGlobal.
Import QbY.
Import QbZ.
Import Qt8.
Import SiteTracker.
Import QcF.
Import Qh7.
Import Qg7.
Import Qao Qoz QTO QaP Qhl Qeg Qhx Qj7 QBa.
Import FrameIterationWork.
Import QTP Qgb Qrl Qbb QaF Qex Qbd QvO Qa4 Qdu.
Import QF5 QxB QWM QaMt.
Import QbM.
Import Qfv QfG.
Import QaX QaT.
Import Qab Qau.
Import QLe QNp.
Import Qas.
Import QN QT QJ Qcd QaH QU QhS QbL QaM QG Qb0z QcCk.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
    Definition YhhF(start:state 64 HostMemory.HostMemory)lower:=forall x y,reached QG.entry_call start Yce x ->evaluate(start_call,x)=(None,y) ->lower<=clock y ->forall bs pl rows n bo arr tx log builder msg fence first,YmQ bs pl rows n bo arr tx log builder msg fence first y ->forall head,reached QG.entry_call start driver head ->Yj head=Yj y ->lower<=clock head -> (forall s t,reached driver head Ybo s ->Ya s(strlit "done")(n2w 1) ->evaluate(Ybo,s)=(None,t) ->~Ya t(strlit "go")(n2w 0) ->lower<=clock t ->YmQ bs pl rows n bo arr tx log builder msg fence first s ->YmQ bs pl rows n bo arr tx log builder msg fence first t) /\ (forall s t(op:word 8),reached driver head Yz s ->eval s Yaq=Some(ValWord(w2w op)) ->List.In(N.to_nat(w2n op))YfIa ->~Yf6F s op ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->YmQ bs pl rows n bo arr tx log builder msg fence first s ->YmQ bs pl rows n bo arr tx log builder msg fence first t).
      End Qt5.
Module QcCs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QaH Qai Qf0 QJ Qaf QG Qaj QQ QN QT Qfv QbL Qae Qad QU Q9Y Qpl QaX Qa5 QjV Qul Qgq QdV QY Qbv Qyf QwG QHz Qb2 QDX QZ3 QaC Qas Qbj Qba QaT Qhv Qfk QcN Qj1 Qgm Qau Qbs Qbh QZ QlD QaK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma YhhG {F}(s:state 64 F)top(owns:word 64->N->Prop)msg old fresh warm:List.Forall2(YaV s msg)message_access_rows warm ->Yd6 s top owns((old++fresh)++warm) ->YbV s msg 152 ->YbV s msg 160 ->exists a b,Yl s msg 152=Word(Yq a) /\Yl s msg 160=Word(Yq b) /\YaS s top a/\YaS s top b.
Proof.
intros W G L1 L2.
inversion W as[|? a ? tl RA Rest];subst;inversion Rest as[|? b ? empty RB End];subst;inversion End;subst.
destruct RA as((Da&Sa) &Wa&Ta),RB as((Db&Sb) &Wb&Tb).
change(Yl s msg 152=Word(Yq a))in Sa;change(Yl s msg 160=Word(Yq b))in Sb.
assert(Ia:List.In a((old++fresh)++[a;b]))by(apply in_or_app;right;cbn;tauto).
assert(Ib:List.In b((old++fresh)++[a;b]))by(apply in_or_app;right;cbn;tauto).
destruct(proj1(proj1 G a Ia))as(Ba&Wia&Wda&Ca).
destruct(proj1(proj1 G b Ib))as(Bb&Wib&Wdb&Cb).
assert(Ra:Ybi s top a)by exact(conj Ba(conj Wia(conj Wda(YKU _ _ _ _ _ _ Ca)))).
assert(Rb:Ybi s top b)by exact(conj Bb(conj Wib(conj Wdb(YKU _ _ _ _ _ _ Cb)))).
exists a,b;split;[exact Sa|split;[exact Sb|split]].
- exact(conj Ra(Yf6J s msg 152 top a L1 Sa Ra)).
- exact(conj Rb(Yf6J s msg 160 top b L2 Sb Rb)).
Qed.
  Lemma YhhH {F}(s t:state 64 F)top r:YaS s top r ->memaddrs t=memaddrs s ->be t=be s -> (forall c:word 64,w2n c+8<=w2n top ->memory t c=memory s c) ->YaS t top r.
Proof.
intros T D B Keep;apply(YeU s t top r T D B).
intros b len cell Seg(C1&C2);pose proof(Yjm s top r b len T Seg);apply Keep;lia.
Qed.
  Theorem YhhI {F}(start sc e w o t p:state 64 F)msg lower bo arr pl rows n bs c protected child:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YcQ sc ->lower<=clock sc ->Ya sc(strlit "m")msg ->YPf start sc bo arr pl rows n bs c protected ->reached YcQ sc YhK e ->Yx e=Yx sc ->follows_route Y0S YhK e(YrQ(strlit "process_message"))w ->Yx o=Yx w ->reached QG.entry_call start root_open o ->YbV sc msg 152 ->YbV sc msg 160 ->memaddrs t=memaddrs o ->be t=be o ->(forall a,w2n a<scratchStart ->memory t a=memory o a) ->p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) ->YbV p msg 152/\YbV p msg 160.
Proof.
intros M B U P Rc Time Mc Cat Entry G0 Route Out Ro L152 L160 DomT ByteT MemT Ep;subst p.
destruct Cat as(tx&log&buf&dir&floor&fence&anchor&_&_&_&_&_&_&_&_&Prior&Seed&Install&mv&first&Named&Warm&_).
unfold Ya in Named,Mc;rewrite Mc in Named;injection Named as<-.
destruct(Install msg first Warm)as(Tables&_);pose proof Tables as(top&old&fresh&warm&H&A&Cap&Bs&Tx&Fence&Msg&Top&BsG&TsG&Bl0&Tr0&Wr&Gr&_).
assert(Reg:YpK sc msg).
{ apply(YbeJ start sc msg M);[|exact Rc|exact Mc].
intros en R Before;eapply(YLY start lower M B U P);[right;reflexivity|exact R|lia]. }
destruct(Y2s sc e msg(f_equal snd G0)Reg)as(hp&fp&sp&Ptr&Ord&Ext).
assert(Me:memory e=memory sc)by exact(f_equal fst G0).
assert(Ge:globals e=globals sc)by exact(f_equal snd G0).
pose proof(proj1 Ptr)as He;unfold Yn in H;rewrite Ge,H in He;injection He as<-.
assert(C:code e=Yi)by exact(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Rc Entry)).
change(follows_route(Ypo++[seq_first;conditional_no])YhK e(YrQ(strlit "process_message"))w)in Route.
destruct(YHl _ _ _ _ _ _ Route)as(r&mid&Pre&Tail).
destruct(YVP e mid r C Pre)as(_& ->).
pose proof(Yecw _ _ _ Tail)as ->.
destruct(YMQ e mid YdR top fp sp C Ptr Ord Pre)as(New&OrdNew&Grow&Keep).
assert(Mo:memory o=memory mid)by exact(f_equal fst Out).
assert(Go:globals o=globals mid)by exact(f_equal snd Out).
set(stop:=Yab top(n2w 96))in*.
assert(Keys:forall k,In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals o)k=FLOOKUP(globals sc)k).
{ intros k I;rewrite Go,<-Ge;exact(YBi k(proj1(forallb_forall _ _)wrapper_catalog_globals k I)e mid YdR top fp sp C Ptr Ord Pre). }
assert(Frame:table_heap_frame sc o top stop).
{ constructor.
- exact H.
- unfold Yn;rewrite Go;exact(proj1 New).
- exact(proj1(proj2(proj2(proj2(proj2(proj2 OrdNew)))))).
- change(w2n top<=w2n stop<=scratchStart);pose proof(proj1(proj2 OrdNew));lia.
- apply Keys;cbn;auto.
- apply Keys;cbn;auto.
- rewrite(YbJ _ _ _ _ Ro),(YbJ _ _ _ _ Rc);reflexivity.
- rewrite(reached_byte_order _ _ _ _ Ro),(reached_byte_order _ _ _ _ Rc);reflexivity.
- intros a Hi;rewrite Mo,Keep by exact Hi;exact(f_equal(fun m=>m a)Me). }
destruct(YhhG sc top _ msg old fresh warm Wr Gr L152 L160)as(ra&rb&Sa&Sb&Ta&Tb).
assert(Low:forall c0:word 64,w2n c0+8<=w2n top ->memory(set_var(strlit "child")(ValWord child)(set_locals(locals o)t))c0=memory sc c0).
{ intros c0 C0;change(memory t c0=memory sc c0);rewrite MemT by(change(w2n Yy)with 2952790016 in Cap;unfold scratchStart;lia).
exact(table_older_words _ _ _ _ Frame c0 C0). }
assert(Dp:memaddrs(set_var(strlit "child")(ValWord child)(set_locals(locals o)t))=memaddrs sc)by(change(memaddrs t=memaddrs sc);rewrite DomT;exact(table_memory_domain _ _ _ _ Frame)).
assert(Bp:be(set_var(strlit "child")(ValWord child)(set_locals(locals o)t))=be sc)by(change(be t=be sc);rewrite ByteT;exact(table_byte_order _ _ _ _ Frame)).
assert(Cell:forall off,off<=160 ->Yl(set_var(strlit "child")(ValWord child)(set_locals(locals o)t))msg off=Yl sc msg off).
{ intros off Off;unfold Yl;apply Low;rewrite Yyr by(pose proof(w2n_lt top);lia);lia. }
split;[exists top,ra|exists top,rb];(split;[rewrite Cell by lia;assumption|]).
- exact(YhhH sc _ top ra Ta Dp Bp Low).
- exact(YhhH sc _ top rb Tb Dp Bp Low).
Qed.
Import QaH Qai QZ Qf0 QJ Qaf QG Qaj QQ QN QT Qfv QbL Qae Qad QU QfG.
Import QY Qba Qbj QTe QxB SiteTracker.
Import QwG QdV Qgq Qa5 QaX QBa QbKQ Qao QaK Qhv Qas.
  Definition YhhJ {F}(start:state 64 F)lower:=forall sc msg,reached QG.entry_call start YcQ sc ->lower<=clock sc ->Ya sc(strlit "m")msg ->YbV sc msg 152/\YbV sc msg 160.
  End QcCs.
Module QcCt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q26 QaG Qab QV9 QaEl Qu2 Qbc Qaj QcZ Qdg Qrj Qdu QbD QWM Qca Qao Qd5 QaI QaN Qam QZ QU Qck Qag QJ Qaq Qac QQ QN QT Qdz Qc2 Qak.
Open Scope N_scope.
Local Opaque evaluate.
Import Qb3a.
Local Example gas_used_decl:FLOOKUP Yi(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(Yh guestFn_frame_state_gas_used,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
  Theorem YhhK {F}(en:state 64 F)ev msg(P:state 64 F->Prop):mapped en ->YF en ev ->YH ev ->Yd9 ev ->Yl en ev 112=Word msg -> (forall s t,mapped s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,a<>(msg+n2w 48)%w ->w2n a<w2n ev+192 ->memory t a=memory s a) ->P s ->P t) -> (forall site f args,YEv f=true ->YN site f args ->YcR Ya1 en P site f args) ->Yej Ya1 en P Ya1.
Proof.
intros M Active Rec Cells Link Move Calls.
set(Live:=fun s:state 64 F=>exists u,mapped u/\P u/\Yx s=Yx u/\memaddrs s=memaddrs u/\be s=be u).
assert(Get:forall s,Live s ->P s).
{ intros s(u&Mu&Pu&E&D&B);apply(Move u s Mu(f_equal snd E)D B);[intros a _ _;exact(f_equal(fun x=>fst x a)E)|exact Pu]. }
assert(Pack:forall s,mapped s ->P s ->Live s)by(intros;exists s;auto).
assert(Plan:Yej Ya1 en Live Ya1).
{ refine(YdC5 Ya1 en Live _ Y1n _ YbR7 _ M Ya1 direct_prepare_plan).
- intros x y E D B(u&Mu&Pu&H&A&O);exists u;exact(conj Mu(conj Pu(conj(eq_trans E H)(conj(eq_trans D A)(eq_trans B O))))).
- intros p Checked s r z At Prior Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(YI _ _ _ _ Run Ms)as Mz.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Pack z Mz);apply(Move s z Ms);try assumption.
all:try exact(Get s Prior).
all:unfold Y1n in Checked;apply orb_true_iff in Checked as[Pure|Stores].
+exact(f_equal snd(YdD no_reads YhH p Pure s z r(proj1 Ms)Run)).
+apply YbR6 in Stores;destruct Stores as[->|[->| ->]];pose proof(YLX _ _ _ _ _ Run Flow)as ->;exact(proj2(Ybm _ _ _ _ Run)).
+intros a _ _;exact(f_equal(fun x=>fst x a)(YdD no_reads YhH p Pure s z r(proj1 Ms)Run)).
+intros a Diff Low;pose proof(proj2(Yai _ _(proj1 active_writer_table)Ya1 en p s(proj1 M)depth_keeps_active At))as Current.
unfold YF in Active;rewrite Active in Current.
apply YbR6 in Stores;destruct Stores as[->|[->| ->]];pose proof(YLX _ _ _ _ _ Run Flow)as ->.
*exact(Ys6 s z _ _(ev+n2w 200)%w(w2n ev+192)Ms(YdJ s _ ev 200 Current)ltac:(rewrite YwQ by(destruct Cells;lia);lia)Run a Low).
*exact(Ys6 s z _ _(ev+n2w 192)%w(w2n ev+192)Ms(YdJ s _ ev 192 Current)ltac:(rewrite YwQ by(destruct Cells;lia);lia)Run a Low).
*assert(EnSlot:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 M);apply(proj2 Cells);[lia|reflexivity]).
pose proof(Ybp0 en s ev msg(proj1 M)Active EnSlot Link At)as LocalMsg.
destruct(Yl s ev 72)as[w]eqn:Read.
assert(Slot:memaddrs s(ev+n2w 72)%w)by(rewrite(proj2 Ms);apply(proj2 Cells);[lia|reflexivity]).
exact(proj2(proj2(YbQ s z _ _ _ _(Ybg s _ msg(n2w 48)LocalMsg) (Ye4 s ev 72 w Current Slot Read)Run))a Diff).
- intros p f args Checked Here s body ls rt r z At Prior Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Ms;apply(Pack z(YI _ _ _ _ Run(Ms:mapped(set_locals ls(dec_clock s))))).
apply orb_true_iff in Checked as[Helper|Reader].
+exact(Calls p f args Helper Here s body ls rt r z At(Get s Prior)Enter Run Flow).
+apply bool_decide_spec in Reader;subst f;destruct Enter as(vs&Args&Lookup&Tick).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)gas_used_decl Lookup)as ->.
pose proof(YdD _ YhH(Yh guestFn_frame_state_gas_used)eq_refl(set_locals ls(dec_clock s))z r(proj1 Ms)Run)as Eq.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Move s z Ms(f_equal snd Eq)Dom Byte(fun a _ _=>f_equal(fun x=>fst x a)Eq)(Get s Prior)). }
intros s r t At Prior Run Flow;apply Get;exact(Plan s r t At(Pack s(path_mapped _ _ _ _ M At)Prior)Run Flow).
Qed.
End QcCt.
Module QcCu.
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
Import QaH Qa4 FrameIterationWork.
Import QaR Qbq QjT Qdu.
Import Qnw Qaa SiteTracker QbM Qw5.
Import QwY QU1 QQa QhS QT Qao Qnr QJ Qab QN QiS Qjf QmG Qjz.
Import Base.
Import SourceSemantics.
Import QT QbM QJ QN Qao Qjz QcF.
Import Parameters.
Import extra.
Import Q1K QZT QcF QxB QF5 Qa6.
Import QbE5 QbB1 QbAy QAT QpC QbB0 Qab QbM.
Import QiS SiteTracker.
Import Qjf Qaa Qjz Qdu QJ QN QT QU1 Qao Q9d Qm3 QbQg QQa.
Import list.
Import QZj Q8p QbBU QbBV QbBX Q93 QAT Qko QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qjf.
Import QfG.
Import QbM.
Import QT QN Qbd QaP Qao QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae Qad.
Import Qaa Qa6 QDC Qub Qwi Qa3 Qbz QPj Qgz QjT Qbq QaR Qkt Qa4 Qex Q5O.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import QjT QgV QmJ Qpg.
Import Q1K QfG QZT QcF QT QN QJ Qaa Qab QF5 QxB.
Import Q8V FrameIterationWork Qex Qgz QaH Qao Qbd.
Import Relations.
Import Qbq Qa4 FrameIterationWork Qaa Qbu Qex Qa3 QaR QaH.
Import panSem.
Import Qbu Qbz Qao Qaa Qa3 Qab.
Import lemmas.
Import QT QN QaZ QdL.
Import asm.
Import Qqo Qa6 Qmk.
Import Qaa Qj4 QfR.
Import alignment.
Import QsL QE6 Qtb Qcu.
Import QP8.
Import FrameIterationWork.
Import QzF.
Import QT QN Qao Qa3 Qoa Qa6 QaZ Qbu Qaa QJ Qae.
Import Qb0 ProtectedGlobal Qau Qa8.
Import Qab QLu QaM QIL QCI.
Import Qbq.
Import finite_map alist.
Import QN QT QJ QPa QPO Qoz Qtb QbL Qao QBG Qcu QsL Qkt QU5 QE6.
Import Qa4 FrameIterationWork.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmJ QuK Qi2 QbY Qe4 QSV.
Import Qa4 FrameIterationWork QvO Qzk QaR QfR.
Import Qa3 Qgz.
Import ProtectedGlobal.
Import QkC QiP Qad QN QT QJ.
Import alist.
Import panProps.
Import Qgb QvB.
Import QBW Qtb QzD Qa4 QBy QBX QCD.
Import Qmk.
Import MessageFields.
Import QG5.
Import QIS QJk QuX QbZ.
Import Qem QRI.
Import QU2 Qgz Qbz QAt.
Import BBJump.
Import BBSwap.
Import BBPc.
Import Qgk QV5.
Import BBCopy.
Import Qdu QpN QRU Qb5d Q9P Q9F Qb5e Qb5f QCJ.
Import QaZ Qcu QjJ QcB Q2I QcF Qub.
Import QQ2.
Import QPP QTK QFg QsL QzF Qko QkC QT QN Qbd QaP Qao.
Import Qaa Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae Qad.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import Qbu QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import words alignment.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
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
Import Qae Qeg.
Import Classical.
Import Qkm.
Import Qv8 QDD Qb0 QL7 QCO.
Import Qw6 Qmx FirstDirectRows Qas Qg7.
Import Qit QSM QaT QjN QRz QRU Qbs.
Import QbZ QuX.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow QrD QwC Qo7 QpC CoreSites3 Qr0 Qko.
Import QIB LinDom LinRel.
Import QEw QbQz.
Import QRo.
Import Qeg.
Import Q7S QbRZ.
Import QadW.
Import Qo3 QaMd QCF QAx.
Import Qdu QcF Qaqm Qw5.
Import QPP SiteTracker QFg QeL QsL QzF.
Import Qau QkC Qh8 QTK Qbq Qoz QaX Qgv QG5.
Import Q4M.
Import Qzk Qbd.
Import FrameIterationWork Qex.
Import QvO.
Import ProtectedGlobal.
Import QaH QD7 Qbu QaP.
Import QDC Qwi Qa4 Qgz Qub Q8v QbL Qcu Qa3 Qkt Qbz QdL Qmk.
Import QaR QfR Qqm QJ.
Import Qae Qad Qbb Qao Qa6 Qaa QN QT QnJ QaZ Qab Q2f QPr.
Import SourceAllocation.
Import QU2.
Import Qhz QlD Qi7 Qo3.
Import QeL QZO.
Import Qmk Qj4.
Import QaP Qa6.
Import QBG MessageFields.
Import QwY Qjf QiS Qjz.
Import QD7 Q2f Qkj QRI Qwi Qbu.
Import QAt Qbz QmG QQa.
Import QaZ Qub Qbq QbM.
Import Qb0 Qfs Qgz Qa4 Q9c Q0J Qgk Ql8 QV5.
Import SiteTracker.
Import Qkt.
Import FrameIterationWork Qbd.
Import Qa9F Qa3 Qao QE6 Qa3D.
Import QbF2 QbZ QSV.
Import Qh7 Qhx QbL Qbb Qg7.
Import Qas.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Import QaX Qae Qad QaT Qaa Qhf QbY Qab Qau Qfw Qa8 Qbs.
Import Ast HostMemory.
Import QIL Qadp.
Import Qg7.
Import Qb0.
Import QnJ Qau Qa8.
Import QaP Qh5 Qeg QmM Qhl Qgv Qj7 Qh7 QaT.
Import QaM Qab QbM.
Import QaH Qae Qc7 QkC QU2 Qbs Qad QlD QeL Ql8 Qo3.
Import QAt.
Import QaZ QPj.
Import ProtectedGlobal.
Import FrameIterationWork Qex.
Import Qdu Qkj Qfs Qwi QN QT Qaa Qao Qbu Qa6 Qgz Qub Qbb Qa3 Qard QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import QgV QmJ Qpg.
Import Q0J.
Import QbCU QbCY QbCX Qgk QbCP QbCe Qo7 QbCk Qi7 Qard Qem QeL QbDO Qo3.
Import QbDS QV5.
Import QnJ Qmk.
Import Qit.
Import QD7 QsL.
Import Qh5.
Import QXJ.
Import QadP Qwi Qgz QbC8.
Import QbD2 Qfs Qkj Qbz.
Import QiS Qjf Qaqq.
Import Qjz QAt QjT.
Import Qhf Qfw.
Import Qoa QLu.
Import QSK Qub.
Import Q6N.
Import Qgv QiP.
Import QzD QaCq Qhz.
Import QacV QIL.
Import ReachReturning Q0h.
Import Qa6.
Import QLT.
Import Qgn Qzk.
Import ReachKey.
Import QkC QDL QaMl.
Import QzF.
Import QbS5 QCI.
Import QbS6 Qbq QaR.
Import QbC5 QbC4 Qcu.
Import Q9c QbCH.
Import BBCall QbC7.
Import Qc7 QbY.
Import QbZ.
Import Qt8.
Import Qh7.
Import Qg7.
Import Qoz QTO Qhl Qeg Qj7.
Import FrameIterationWork.
Import QTP Qgb QaZ Qrl Qbb Qex Qbd QvO Qa4.
Import QF5.
Import QLe QNp.
Import QhS Qb0z QcCk.
Import QTe QaX.
Import Qacu.
Import QaMt QZT QBa.
Import Qb0 Qbu Qa3.
Import QyC QO1 QQA QcB QbKQ Qj5 Qas QfG Qbs QaM QaH Qfv ProtectedGlobal.
Import Qhx QSN QWM.
Import Qdu QcF.
Import QpN SiteTracker.
Import Qau Qa8 Qae Qaa QaT QJ Qad QT QN QdB Qab QaP QxB QbL Qao QlD QUN QbIi QbM Q5B.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher YgP.
  Lemma YhhL {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev(w ht:word 64):Yvb s bs pl rows n bo arr tx log builder msg fence first ev ->YTG s t w ->Yn s w ->Yn t ht ->aligned 3 ht=true ->w2n ht<=w2n Yy ->YH ev ->Yvb t bs pl rows n bo arr tx log builder msg fence first ev.
Proof.
intros(G& (C1&C2) &L1&L2)(Names&Dom&Byte& (hs&top&Hs&Ht0&Le) &Keep)Hw Ht Al Lim Fr.
pose proof G as(hp&old&fresh&warm&H&Ah&Hi&_&_&_&Msg&Top&_).
assert(E1:hp=w)by(unfold Yn in H,Hw;rewrite H in Hw;injection Hw as ->;reflexivity);subst hp.
assert(E2:hs=w)by(unfold Yn in Hs,Hw;rewrite Hs in Hw;injection Hw as ->;reflexivity);subst hs.
assert(E3:top=ht)by(unfold Yn in Ht0,Ht;rewrite Ht0 in Ht;injection Ht as ->;reflexivity);subst top.
pose proof(proj1 Fr)as Low;change(w2n Yy<=w2n ev)in Low.
pose proof(proj1(proj2 Fr))as Up;change(w2n ev+280<=2965299200)in Up.
assert(Kl:forall a,w2n a+8<=w2n w ->a<>(msg+n2w 48)%w ->memory t a=memory s a)by(intros a A _;apply Keep;left;exact A).
assert(Hc:forall off,off<=176 ->memory t(ev+n2w off)%w=memory s(ev+n2w off)%w).
{ intros off O;apply Keep;right;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Hm:forall off,off<=160 ->memory t(msg+n2w off)%w=memory s(msg+n2w off)%w).
{ intros off O;apply Keep;left;rewrite Yo by(pose proof(w2n_lt w);lia);lia. }
split;[apply(Yfoz s t bs pl rows n bo arr tx log builder msg fence first w ht G H Ht Al(conj Le Lim)); [apply Names;cbn;auto|apply Names;cbn;auto|exact Dom|exact Byte|exact Kl]|].
split;[unfold Ybh,Y8 in*;split;[rewrite(Hc 168),(Hm 152)by lia;exact C1|rewrite(Hc 176),(Hm 160)by lia;exact C2]|].
exact(Yfp0 s t bs pl rows n bo arr tx log builder msg fence first w G H L1 L2 Dom Byte Kl).
Qed.
      End QcCu.
Module QcCv.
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
Import QaH Qa4 FrameIterationWork.
Import QaR Qbq QjT Qdu.
Import Qnw SiteTracker QbM Qw5.
Import QwY QU1 QQa QhS QT Qao Qnr QJ Qab QN QiS Qjf QmG Qjz.
Import Base.
Import SourceSemantics.
Import QT QbM QJ QN Qao Qjz QcF.
Import Parameters.
Import extra.
Import Q1K QZT QcF QxB QF5 Qa6.
Import QbE5 QbB1 QbAy QAT QpC QbB0 Qab QbM.
Import QiS SiteTracker.
Import Qjf Qjz Qdu QJ QN QT QU1 Qao Q9d Qm3 QbQg QQa.
Import list.
Import QZj Q8p QbBU QbBV QbBX Q93 QAT Qko QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qjf.
Import QfG.
Import QbM.
Import QT QN Qbd QaP Qao QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qa6 QDC Qub Qwi Qa3 Qbz QPj Qgz QjT Qbq QaR Qkt Qa4 Qex Q5O.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import QjT QgV QmJ.
Import Q1K QfG QZT QcF QT QN QJ Qab QF5 QxB.
Import Q8V FrameIterationWork Qex Qgz QaH Qao Qbd.
Import Relations.
Import Qbq Qa4 FrameIterationWork Qex Qa3 QaR QaH.
Import panSem.
Import Qbz Qao Qa3 Qab.
Import lemmas.
Import QT QN QdL.
Import asm.
Import Qqo Qa6 Qmk.
Import Qj4 QfR.
Import alignment.
Import QsL QE6 Qtb Qcu.
Import QP8.
Import FrameIterationWork.
Import QzF.
Import QT QN Qao Qa3 Qoa Qa6 QJ.
Import ProtectedGlobal Qau Qa8.
Import Qab QLu QaM QIL QCI.
Import Qbq.
Import finite_map alist.
Import QN QT QJ QPa QPO Qoz Qtb QbL Qao QBG Qcu QsL Qkt QU5 QE6.
Import Qa4 FrameIterationWork.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmJ QuK Qi2 QbY Qe4 QSV.
Import Qa4 FrameIterationWork QvO Qzk QaR QfR.
Import Qa3 Qgz.
Import ProtectedGlobal.
Import QkC QiP QN QT QJ.
Import alist.
Import panProps.
Import Qgb QvB.
Import QBW Qtb QzD Qa4 QBy QBX QCD.
Import Qmk.
Import MessageFields.
Import QG5.
Import QIS QJk QuX QbZ.
Import Qem QRI.
Import QU2 Qgz Qbz QAt.
Import BBJump.
Import BBSwap.
Import BBPc.
Import Qgk QV5.
Import BBCopy.
Import Qdu QpN QRU Qb5d Q9P Q9F Qb5e Qb5f QCJ.
Import Qcu QjJ QcB Q2I QcF Qub.
Import QQ2.
Import QPP QTK QFg QsL QzF Qko QkC QT QN Qbd QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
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
Import Qeg.
Import Classical.
Import Qkm.
Import Qv8 QDD QL7 QCO.
Import Qw6 Qmx FirstDirectRows Qas Qg7.
Import Qit QSM QaT QjN QRz QRU Qbs.
Import QbZ QuX.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow QrD QwC Qo7 QpC CoreSites3 Qr0 Qko.
Import QIB LinDom LinRel.
Import QEw QbQz.
Import QRo.
Import Qeg.
Import Q7S QbRZ.
Import QadW.
Import Qo3 QaMd QCF QAx.
Import Qdu QcF Qaqm Qw5.
Import QPP SiteTracker QFg QeL QsL QzF.
Import Qau QkC Qh8 QTK Qbq Qoz QaX Qgv QG5.
Import Q4M.
Import Qzk Qbd.
Import FrameIterationWork Qex.
Import QvO.
Import ProtectedGlobal.
Import QaH QD7 QaP.
Import QDC Qwi Qa4 Qgz Qub Q8v QbL Qcu Qa3 Qkt Qbz QdL Qmk.
Import QaR QfR Qqm QJ.
Import Qbb Qao Qa6 QN QT QnJ Qab Q2f QPr.
Import SourceAllocation.
Import QU2.
Import Qhz QlD Qi7 Qo3.
Import QeL QZO.
Import Qmk Qj4.
Import QaP Qa6.
Import QBG MessageFields.
Import QwY Qjf QiS Qjz.
Import QD7 Q2f Qkj QRI Qwi.
Import QAt Qbz QmG QQa.
Import Qub Qbq QbM.
Import Qfs Qgz Qa4 Q9c Q0J Qgk Ql8 QV5.
Import SiteTracker.
Import Qkt.
Import FrameIterationWork Qbd.
Import Qa9F Qa3 Qao QE6 Qa3D.
Import QbF2 QbZ QSV.
Import Qh7 Qhx QbL Qbb Qg7.
Import Qas.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Import QaX QaT Qhf QbY Qab Qau Qfw Qa8 Qbs.
Import Ast HostMemory.
Import QIL Qadp.
Import Qg7.
Import QnJ Qau Qa8.
Import QaP Qh5 Qeg QmM Qhl Qgv Qj7 Qh7 QaT.
Import QaM Qab QbM.
Import QaH Qc7 QkC QU2 Qbs QlD QeL Ql8 Qo3.
Import QAt.
Import QPj.
Import ProtectedGlobal.
Import FrameIterationWork Qex.
Import Qdu Qkj Qfs Qwi QN QT Qao Qa6 Qgz Qub Qbb Qa3 Qard QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import QgV QmJ.
Import Q0J.
Import QbCU QbCY QbCX Qgk QbCP QbCe Qo7 QbCk Qi7 Qard Qem QeL QbDO Qo3.
Import QbDS QV5.
Import QnJ Qmk.
Import Qit.
Import QD7 QsL.
Import Qh5.
Import QXJ.
Import QadP Qwi Qgz QbC8.
Import QbD2 Qfs Qkj Qbz.
Import QiS Qjf Qaqq.
Import Qjz QAt QjT.
Import Qhf Qfw.
Import Qoa QLu.
Import QSK Qub.
Import Q6N.
Import Qgv QiP.
Import QzD QaCq Qhz.
Import QacV QIL.
Import ReachReturning Q0h.
Import Qa6.
Import QLT.
Import Qgn Qzk.
Import ReachKey.
Import QkC QDL QaMl.
Import QzF.
Import QbS5 QCI.
Import QbS6 Qbq QaR.
Import QbC5 QbC4 Qcu.
Import Q9c QbCH.
Import BBCall QbC7.
Import Qc7 QbY.
Import QbZ.
Import Qt8.
Import Qh7.
Import Qg7.
Import Qoz QTO Qhl Qeg Qj7.
Import FrameIterationWork.
Import QTP Qgb Qrl Qbb Qex Qbd QvO Qa4.
Import QF5.
Import QLe QNp.
Import QhS Qb0z QcCk.
Import QTe QaX.
Import Qacu.
Import QaMt QZT QBa.
Import Qa3.
Import QyC QO1 QQA QcB QbKQ Qj5 Qas QfG Qbs QaM QaH Qfv ProtectedGlobal.
Import Qhx QSN QWM.
Import Qdu QcF.
Import QpN SiteTracker.
Import Qau Qa8 QaT QJ QT QN QdB Qab QaP Qfr QxB QbL Qao QlD QUN QbM QDi.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher YgP.
  Definition YhhM {F}(s:state 64 F)msg:=forall bs pl rows n bo arr tx log buf ws dir floor packet bytes fence first owns,registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns ->YsN s msg bs.
      End QcCv.
Module QcCw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdu QJ QT QcF QxB.
Import QpN SiteTracker.
Import Base.
Import words alignment.
Import lemmas.
Import QrD QeL SiteTracker QJ.
Import QaM QpN QlD QT Qab.
Import SourceSemantics Parameters.
Import QkC QcF QbJC.
Open Scope N_scope.
Definition YKw(f:funname):bool:=YfjK f&&negb(bool_decide(f=strlit "warm_address")).
  End QcCw.
Module QcCx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdu Qaj QQ QJ.
Open Scope N_scope.
Import QN QT QcF.
Local Opaque evaluate Yi guestAst.
Import QxB.
Import SourceSemantics Parameters.
Import QHr Qfr Qr7 Qg8 QlD Qae Qad.
Import QpN SiteTracker QTe.
Import QbKv Qbb Qas Qao.
  Section jointloop.
Context {F:Type}(start head:state 64 F) (lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet packet_end:word 64)(msg fence first:word 64)(owns:word 64->N->Prop) (written second:word 64)(watch:word 64->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR child:word 64).
Local Abbreviation bytes:=(w2n packet_end-w2n packet).
Local Definition layout(s:state 64 F):=YlO written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s(fun _ _=>False).
Local Definition scan(u:state 64 F):=registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\YbI u msg.
Definition authorization_invariant u:=layout u/\scan u/\YiY u written second/\forall a,watch a ->memory u a=memory head a.
Hypothesis owned:owns fence(w2n first-w2n fence).
Hypothesis ordered:w2n written+88<=w2n second.
Hypothesis outside:forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a.
Hypothesis child_record:YH child.
Lemma authorization_same_data s t:mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->authorization_invariant s ->authorization_invariant t.
Proof.
intros M E D B(Layout&Gr&Pair&Words);pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
pose proof Pair as(h0&a0&b0&Ptr&Al&Max&_).
assert(Top:Yn t h0)by(unfold Yn;rewrite Gl;exact Ptr).
split;[|split;[exact(Yzi s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns M Mem Gl D B owned Gr)|split]].
- refine(YRq written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s t h0 h0 _ Layout(proj2 Gr)M Ptr Top Al(conj(N.le_refl _)Max)_ D B _);[intros k _;rewrite Gl;reflexivity|intros c _;rewrite Mem;reflexivity].
- pose proof Pair as(hp&a&b&H&A&Cap&_);assert(T:Yn t hp)by(unfold Yn;rewrite Gl;exact H).
exact(Yvt s t written second hp hp Pair H T A ltac:(lia)D B(fun c _ _=>f_equal(fun m=>m c)Mem)ltac:(lia)).
- intros;rewrite Mem;auto.
Qed.
  End jointloop.
End QcCx.
Module QcCy.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QrD QeL SiteTracker QJ.
Import QaM Qaq QpN QlD QT Qab.
Import SourceSemantics Parameters.
Import QbF Q7C QbJi QcC QaW QcF QG.
Import Base Classical.
Import words.
Import Qdu QG QJ QfZ QT QcF QxB.
Import QpN SiteTracker.
Import Q7C Qau Qaq.
Import asm.
Import Parameters.
Import QPP SiteTracker QFg QeL QsL QzF Qao Qaq QT QJ.
Import QTK Qau.
Import SourceSemantics.
Import Qab QbJj QbLU Qh8 Q7C QbJi.
Open Scope N_scope.
Example capture_selector_quote:Ye8 Yme YfqB YmK=true.
Proof. vm_compute;reflexivity. Qed.
Example capture_warm_parents:collect_sites(Yjw Yfl9)YmK=[Seq YR7 Y7t] /\ collect_sites(Yjw YflA)YmK=[Yfkq] /\ collect_sites(Yjw warm_test)YmK=[YmK].
Proof. vm_compute;repeat split;reflexivity. Qed.
  Theorem YhhN {F}(s u:state 64 F)site xs:lreach YmK s site u ->YN site(strlit "warm_address")xs ->exists ls body rt rv z,QJ.entry_call s(strlit "recover_authority")[Yts]body ls rt/\ evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) /\ u=set_var(strlit "rec")rv(set_locals(locals s)z) /\ xs=[Var Local(strlit "rec")] /\rv<>ValWord(n2w 0).
Proof.
intros Path Here.
assert(Mark:Yfl9 site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];reflexivity. }
destruct capture_warm_parents as(P1&P2&P3).
destruct(ProofBatch0087.QbJi.Yfl8 Yfl9 YmK s site u _ eq_refl P1 Path Mark)as(mid&Path2&Edge).
destruct(seq_child_cases _ _ _ _ _(Ytz _ _ _ _ Edge))as[(-> & ->)|(-> &_)]; [|discriminate Mark].
destruct Here as[_ ->].
destruct(ProofBatch0087.QbJi.Yfl8 YflA YmK s _ mid _ eq_refl P2 Path2 eq_refl)as(test&Path3&Guard).
destruct(ProofBatch0087.QbJi.Yfl8 warm_test YmK s _ test _ eq_refl P3 Path3 eq_refl)as(before&Prefix&Bind).
pose proof(YfsQ YmK s before ltac:(intros g b0 Eq;rewrite(proj1(proj2(proj2 selection_ast)))in Eq;discriminate Eq)Prefix)as ->.
pose proof selection_ast as(_&_&Capture&Test&_).
rewrite Capture in Bind;inversion Bind;subst.
rewrite Test in Guard;inversion Guard;subst.
match goal with Eq:(if negb _ then _ else _)=_|- _=>destruct(negb _)eqn:Nz in Eq;[|discriminate Eq]end.
do 5 eexists;repeat first[eassumption|split|reflexivity].
intro Zero;subst.
set(mid:=set_var(strlit "rec")(ValWord(n2w 0))(set_locals(locals s)u))in H6.
assert(Z:FLOOKUP(locals mid)(strlit "rec")=Some(ValWord(n2w 0)))by(unfold mid;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
change(eval mid(Cmp asm.NotEqual(Var Local(strlit "rec"))(panLang.Const(n2w 0)))=Some(ValWord w))in H6.
cbn[eval]in H6;rewrite Z in H6;injection H6 as<-;discriminate Nz.
Qed.
End QcCy.
Module QcCz.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QrD QeL SiteTracker QJ.
Import QaM QpN QlD QT Qab.
Import SourceSemantics Parameters.
Import QcF.
Import Base Classical.
Import words.
Import Qdu QJ QT QcF QxB.
Import QpN SiteTracker.
Import Qau.
Import asm.
Import Parameters.
Import QPP SiteTracker QFg QeL QsL QzF Qao QT QJ.
Import QTK Qau.
Import SourceSemantics.
Import Qab Qh8 QxB QkC QcF.
Import QlD.
Import QpN SiteTracker QTe.
Import Qbb Qas Qao.
Import QbLU.
Open Scope N_scope.
Lemma YhhO f:YfqB f=true ->f=strlit "recover_authority" \/f=strlit "warm_address" \/f=strlit "validate_authorization_checks".
Proof.
intros S;unfold YfqB in S;cbn[map existsb]in S;repeat rewrite Bool.orb_true_iff in S;repeat rewrite bool_decide_spec in S.
destruct S as[E|[E|[E|E]]];[left;exact E|right;left;exact E|right;right;exact E|discriminate E].
Qed.
  End QcCz.
Module QcD0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QCQ QaH Qag Qjv Qai Qnh Qf0 QJ Qaf QG Qaj QQ QN QT Qac Qfv QbL Qae Qad Qah QU Q9Y Qpl QaX Qa5 QjV Qul Qgq QdV QY Qbv Qyf QwG QHz QlD QbU Qb2 Qb3R QDX QZ3 Qfr Qg8 QaC Qhj Qas Qbs Qbj Qba QaT QcCp.
  Definition YhhP {F}(s:state 64 F)msg:=exists bs pl rows n bo arr tx log buf ws dir floor(packet stop fence first:word 64)owns,registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\ YbI s msg/\88<=w2n bs/\w2n msg+176<=w2n packet/\ (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) /\ owns packet(w2n stop-w2n packet) /\w2n bs<=w2n arr+128/\w2n arr+128<=floor.
Theorem YhhQ {F}(start sc e w o:state 64 F)msg lower bo arr pl rows n bs c protected:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YcQ sc ->lower<=clock sc ->Ya sc(strlit "m")msg ->YPf start sc bo arr pl rows n bs c protected ->reached YcQ sc YhK e ->Yx e=Yx sc ->follows_route Y0S YhK e(YrQ(strlit "process_message"))w ->Yx o=Yx w ->reached QG.entry_call start root_open o ->w2n bs<=w2n arr+128 ->YhhP o msg.
Proof.
intros M B U P Rc Time Mc Cat Entry G0 Route Out Ro BsA.
destruct Cat as(tx&log&buf&dir&floor&fence&anchor&_&_&_&_&_&_&ArrF&_&Prior&Seed&Install&mv&first&Named&Warm&_).
unfold Ya in Named,Mc;rewrite Mc in Named;injection Named as<-.
destruct(Install msg first Warm)as(Tables&_);pose proof Tables as(top&old&fresh&warm&H&A&Cap&Bs&Tx&Fence&Msg&Top&_).
assert(Reg:YpK sc msg).
{ apply(YbeJ start sc msg M);[|exact Rc|exact Mc].
intros en R Before;eapply(YLY start lower M B U P);[right;reflexivity|exact R|lia]. }
destruct(Y2s sc e msg(f_equal snd G0)Reg)as(hp&fp&sp&Ptr&Ord&Ext).
assert(Me:memory e=memory sc)by exact(f_equal fst G0).
assert(Ge:globals e=globals sc)by exact(f_equal snd G0).
pose proof(proj1 Ptr)as He;unfold Yn in H;rewrite Ge,H in He;injection He as<-.
assert(C:code e=Yi)by exact(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Rc Entry)).
change(follows_route(Ypo++[seq_first;conditional_no])YhK e(YrQ(strlit "process_message"))w)in Route.
destruct(YHl _ _ _ _ _ _ Route)as(r&mid&Pre&Tail).
destruct(YVP e mid r C Pre)as(_& ->).
pose proof(Yecw _ _ _ Tail)as ->.
destruct(YMQ e mid YdR top fp sp C Ptr Ord Pre)as(New&OrdNew&Grow&Keep).
assert(Mo:memory o=memory mid)by exact(f_equal fst Out).
assert(Go:globals o=globals mid)by exact(f_equal snd Out).
set(stop:=Yab top(n2w 96))in*.
assert(Keys:forall k,In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals o)k=FLOOKUP(globals sc)k).
{ intros k I;rewrite Go,<-Ge;exact(YBi k(proj1(forallb_forall _ _)wrapper_catalog_globals k I)e mid YdR top fp sp C Ptr Ord Pre). }
assert(Frame:table_heap_frame sc o top stop).
{ constructor.
- exact H.
- unfold Yn;rewrite Go;exact(proj1 New).
- exact(proj1(proj2(proj2(proj2(proj2(proj2 OrdNew)))))).
- change(w2n top<=w2n stop<=scratchStart);pose proof(proj1(proj2 OrdNew));lia.
- apply Keys;cbn;auto.
- apply Keys;cbn;auto.
- rewrite(YbJ _ _ _ _ Ro),(YbJ _ _ _ _ Rc);reflexivity.
- rewrite(reached_byte_order _ _ _ _ Ro),(reached_byte_order _ _ _ _ Rc);reflexivity.
- intros a Hi;rewrite Mo,Keep by exact Hi;exact(f_equal(fun m=>m a)Me). }
pose proof(Y9q sc o top stop bs pl rows n bo arr tx log buf c dir floor fence first msg _(path_mapped _ _ _ _ M Rc)Tables Prior Frame Grow Keys)as(Runtime&_).
assert(Own:Yaj(YNi(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)protected arr)top stop top(w2n stop-w2n top))by(right;auto).
destruct(Seed o top stop msg first _ Warm Frame(fun k I=>Keys k(or_intror(or_intror I)))Runtime Own)as(Scan&Index&_).
pose proof Runtime as(h&os&fs&ws&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
assert(Low:88<=w2n bs)by(exact(proj1(Bounds bs 80 ltac:(left;left;left;left;left;split;reflexivity)))).
exists bs,pl,rows,n,bo,arr,tx,log,buf,c,dir,floor,top,stop,fence,first;eexists;split;[exact Scan|split;[exact Index|split;[exact Low|split;[lia|split;[|split;[exact Own|split;[exact BsA|exact ArrF]]]]]]].
intros b len Reg0;left;left;exact Reg0.
Qed.
Import Qr7 QbIL.
  Theorem YhhR input ctxt s0 k o ls rt t child lower msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->reached QG.entry_call start root_open o ->QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]YfN ls rt ->evaluate(YfN,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->Ya o(strlit "msg")msg ->YhhP o msg ->YhhP(set_var(strlit "child")(ValWord child)(set_locals(locals o)t))msg.
Proof.
intros D start U P Ro Enter Run Time Name(bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&packet&stop&fence&first&owns&Scan&Sep&Low&Room&Regions&Packet&BsA&ArrF).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Ro)as Mo.
pose proof(proj1 Scan)as(h&os&fs&warm&Ptr&A&Cap&_&_&_&Msg&Bound&_).
assert(Fit:w2n msg+176<=scratchStart)by(change(w2n h<=scratchStart)in Cap;lia).
destruct(YTc input ctxt s0 k o ls rt t child lower D U P Ro Enter Run Time msg Name Fit)as(_&Keep).
pose proof(Yap _ _ opening_heap_table(YfN,set_locals ls(dec_clock o))(proj1 Mo)opening_heap_check _ t Run)as Heap.
assert(Ht:Yn t h)by(unfold Yn;rewrite Heap;exact Ptr).
assert(Names:YfgY o t).
{ intros key I;pose proof(proj1(forallb_forall _ _)YeEI key I)as Q;apply andb_true_iff in Q as[C B].
exact(Yap key _ C(YfN,set_locals ls(dec_clock o))(proj1 Mo)B _ _ Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
set(prep:=set_var(strlit "child")(ValWord child)(set_locals(locals o)t)).
destruct(YHA o prep bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns h h Mo Scan Sep ltac:(apply Regions;right;auto)Ptr Ht A ltac:(lia)Names Dom Byte ltac:(intros a Old _;apply Keep;change(w2n h<=scratchStart)in Cap;lia))as(S&I).
exists bs,pl,rows,n,bo,arr,tx,log,buf,ws,dir,floor,packet,stop,fence,first,owns;auto 10.
Qed.
End QcD0.
Module Q2K.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QCQ QaH Qai QZ Qf0 QJ QG Qaj QQ QT Qfv QbL Qah QU QfG.
Import QTe QxB SiteTracker.
Import QBa Qbu QbKQ Qmm Qao Q6d Qkf QaK Qb0 Qil Qhv Qml Qaw QaX Qa5 Qgq QdV QaJ QwG QHz QlD Qas Qbs QaT QcD0 Qr1.
  Definition YhhS {F}(start:state 64 F)lower:=forall sc,reached QG.entry_call start YcQ sc ->lower<=clock sc ->exists bo arr pl rows n bs c protected,YPf start sc bo arr pl rows n bs c protected/\w2n bs<=w2n arr+128.
Lemma YhhT {F}(start:state 64 F)lower:YhhS start lower ->Yg3j start lower.
Proof.
intros W sc R L;destruct(W sc R L)as(bo&arr&pl&rows&n&bs&c&prot&Cat&_);exists bo,arr,pl,rows,n,bs,c,prot;exact Cat.
Qed.
Theorem YhhU input ctxt s0 k o ls rt(t:state 64 HostMemory.HostMemory)child msg p e sc w lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->YhhS start(lower+1) ->reached QG.entry_call start root_open o ->Ya o(strlit "msg")msg ->p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) ->QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]YfN ls rt ->evaluate(YfN,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) ->reached QG.entry_call start YcQ sc ->Ya sc(strlit "m")msg ->Yx e=Yx sc ->follows_route Y0S YhK e(YrQ(strlit "process_message"))w ->Yx w=Yx o ->reached YcQ sc YhK e ->reached(YrQ(strlit "process_message"))w YaA p ->lower+1<=clock p ->YhhP p msg/\ (exists bs pl rows n bo arr tx log buf fence first,Yam p bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first) /\ YH child/\Ydu t child msg/\Ybh p child msg/\YSb t child 168 264/\YSb t child 176 272.
Proof.
intros D start U P Warm Ro Name Ep Enter Run Rc Mc Gc Route Gw CE WP Tp.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Tt:clock p=clock t)by(rewrite Ep;reflexivity).
assert(T:lower<=clock t)by lia.
pose proof(Yay _ _ _ _ WP);pose proof(YOB _ _ _ _ _ Route);pose proof(Yay _ _ _ _ CE).
assert(Early:lower+1<=clock sc)by lia.
destruct(Warm sc Rc Early)as(bo&arr&pl&rows&n&bs&c&prot&Cat&BsA).
pose proof(YhhQ start sc e w o msg(lower+1)bo arr pl rows n bs c prot M(Yac _ _ _ D)U P Rc Early Mc Cat CE Gc Route(eq_sym Gw)Ro BsA)as Scan.
pose proof(YhhR input ctxt s0 k o ls rt t child lower msg D U P Ro Enter Run T Name Scan)as ScanP.
rewrite<-Ep in ScanP.
destruct(Y17 input ctxt s0 k o ls rt t child lower D U P Ro Enter Run T)as(_&Fr&_).
assert(Open:Ydu t child msg/\Y8(memory t)child 176=Y8(memory t)msg 160/\YSb t child 168 264/\YSb t child 176 272).
{ destruct Scan as(base&pl0&rows0&n0&bo0&arr0&tx&log&buf&ws&dir&floor&packet&stop&fence&first&owns&S&_).
pose proof(proj1 S)as(h&os&fs&ws0&Ptr&A&Cap&_&_&_&Bound&End&_).
pose proof(YfnJ o base tx msg fence first owns(proj1 S))as Handles.
destruct(Handles 152(or_introl eq_refl))as(tab&Slot&Fit).
assert(Tabs:forall i,i=152 \/i=160 ->w2n(Y8(memory o)msg i)+32<=scratchStart).
{ intros i I;destruct(Handles i I)as(q&Cell&Bounds);unfold Y8;unfold Yl in Cell;rewrite Cell;change(w2n q+32<=scratchStart);lia. }
assert(Sized:w2n msg+176<=scratchStart)by(change(w2n h<=scratchStart)in Cap;lia).
exact(YdDP input ctxt s0 k o ls rt t child lower D U P Ro Enter Run T msg tab Sized Name Slot Tabs). }
destruct Open as(Hd&L176&S168&S176).
assert(Mem:memory p=memory t)by(rewrite Ep;reflexivity).
split;[exact ScanP|split;[|split;[exact Fr|split;[exact Hd|split;[|exact(conj S168 S176)]]]]].
- destruct ScanP as(bs0&pl0&rows0&n0&bo0&arr0&tx&log&buf&ws&dir&floor&packet&stop&fence&first&owns&S&_&_&_&Cover&_).
exists bs0,pl0,rows0,n0,bo0,arr0,tx,log,buf,fence,first.
exact(Yd3 p bs0 tx msg fence first owns _ Cover(proj1 S)).
- unfold Ybh;rewrite Mem;split;[|exact L176].
destruct Hd as(tab&_&C1&C2);unfold Y8;unfold Yl in C1,C2;rewrite C1,C2;reflexivity.
Qed.
Theorem YhhV input ctxt s0 k o ls rt(t:state 64 HostMemory.HostMemory)child msg p e sc w lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->YhhS start(lower+1) ->reached QG.entry_call start root_open o ->Ya o(strlit "msg")msg ->p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) ->QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]YfN ls rt ->evaluate(YfN,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) ->reached QG.entry_call start YcQ sc ->Ya sc(strlit "m")msg ->Yx e=Yx sc ->follows_route Y0S YhK e(YrQ(strlit "process_message"))w ->Yx w=Yx o ->reached YcQ sc YhK e ->reached(YrQ(strlit "process_message"))w YaA p ->lower+1<=clock p ->YbV p msg 152 ->YbV p msg 160 ->YhhP p msg/\YH child/\Ydu t child msg/\ exists bs pl rows n bo arr tx log buf fence first,YkB p bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first child.
Proof.
intros D start U P Warm Ro Name Ep Enter Run Rc Mc Gc Route Gw CE WP Tp L152 L160.
destruct(YhhU input ctxt s0 k o ls rt t child msg p e sc w lower D U P Warm Ro Name Ep Enter Run Rc Mc Gc Route Gw CE WP Tp)as(Scan& (bs&pl&rows&n&bo&arr&tx&log&buf&fence&first&RM) &Fr&Hd&Links&_).
split;[exact Scan|split;[exact Fr|split;[exact Hd|]]].
exists bs,pl,rows,n,bo,arr,tx,log,buf,fence,first.
exact(Yf6K p child bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first RM Fr Links L152 L160).
Qed.
End Q2K.
Module QcD1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QaT Qau Qbs QlD QCQ QaH Qai Qf0 QJ QG Qaj QQ QT Qfv QbL Qah QU QfG QaJ QaG.
Import QTe QxB SiteTracker.
Import Qaw QwG QdV Qgq Qa5 QaX QBa QbKQ Qmm Qao Qhv Qnh Qml Qas QcCp QcCs Q2K QcD0.
Import QZ.
Import ffi.
Import Qaw QaH Qa4 FrameIterationWork.
Import QaR Qbq QjT Qaj Qdu QaJ QU.
Import Qnw QaG SiteTracker QbM Qw5.
Import QwY QU1 QQa QhS QZ QT Qao Qai Qnr QJ Qab QG QiS Qjf QQ Qah QmG Qjz.
Import Base.
Import SourceSemantics.
Import QT QU Qah QQ QbM Qai QJ QG QZ Qao QaG Qjz QcF Qaj.
Import Parameters.
Import extra.
Import Q1K QZT QcF QxB QF5 Qa6 Qaw.
Import QbE5 QbB1 QbAy QAT QpC QbB0 Qai Qab QbM.
Import QiS SiteTracker.
Import Qjf Qjz QaG QQ Qdu Qaj QG QJ QT QU1 Qao QZ Q9d Qm3 QbQg QQa.
Import list.
Import Qf2 QZj Q8p QbBU QbBV QbBX Q93 QAT Qko QpC SiteEm.
Import QU1 Qm3 QbQb QbQc QbQd QbQe QbQf Qnr Qnw Qol Qn3 Qjz Qjf.
Import QfG.
Import Qml.
Import QbM.
Import QT QU QaP Qao QaG QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import QZ Qaj Qa6 QDC Qub Qwi Qa3 Qbz QPj Qgz QjT Qbq QG Qaw QaR Qah Qkt Qa4 Qex QaJ QAU Q5O Qai.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import QjT QgV QmJ.
Import Q1K QfG QZT QcF QG QQ QT QJ Qaw Qah QU QZ Qab QF5 QxB Qai.
Import QaG Qaj Q8V FrameIterationWork Qex Qgz QaH Qao.
Import Relations.
Import Qbq Qai QaJ Qa4 FrameIterationWork QU QaG Qex Qa3 QZ QaR QaH.
Import panSem.
Import Qbz Qao QZ Qa3 Qab.
Import lemmas.
Import QT QU QQ QdL.
Import asm.
Import Qqo Qa6 Qmk.
Import QZ Qj4 QfR.
Import alignment.
Import QsL QE6 Qtb Qcu.
Import QP8 QaG.
Import FrameIterationWork.
Import QzF.
Import Qai QT QU QQ QZ Qao Qa3 Qoa Qa6 Qa5 Qah QG QJ.
Import ProtectedGlobal Qau Qa8.
Import Qml Qab Qaj QLu QaM QIL QCI.
Import Qbq.
Import finite_map alist.
Import QT QJ QU QPa QG QPO Qoz Qtb QbL QZ Qao QBG Qaj QQ Qcu QsL Qkt QU5 QE6.
Import Qa4 FrameIterationWork.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import QmJ QG QuK Qi2 QbY Qe4 QSV.
Import Qa4 FrameIterationWork QvO Qzk QZ QaR QfR.
Import Qa3 Qf0 Qgz.
Import ProtectedGlobal.
Import QaJ QkC QiP QU QQ QT QJ.
Import alist.
Import panProps.
Import Qgb QvB.
Import QBW Qtb QzD Qa4 QBy QBX QCD.
Import Qmk.
Import MessageFields.
Import QG5.
Import QIS QJk QuX QbZ.
Import Qem QRI.
Import QU2 Qgz Qbz QAt.
Import BBJump.
Import BBSwap.
Import BBPc.
Import Qgk QV5.
Import BBCopy.
Import Qdu QpN QRU Qzt Qb5d Q9P Q9F Qb5e Qb5f QCJ.
Import Qcu QjJ QcB Q2I QcF Qub.
Import QQ2.
Import QPP QTK QFg QsL QzF Qko QkC QT QU QaP Qao.
Import QZ QaG Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import Qaj Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QG QKY QdV Qhx Qah QaJ Qeg Qai Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import Qaw QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qa5 Qhf QbY Qa8 QLx QqP QKW.
Import words alignment.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qf0 Qa3 Qgq QwG QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import QZ Qeg.
Import Classical.
Import Qkm.
Import Qv8 QDD QL7 QCO.
Import Qw6 Qmx FirstDirectRows Qas Qg7.
Import Qit QSM QaT QjN QRz QRU Qbs.
Import QbZ QuX.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow QrD QwC Qo7 QpC CoreSites3 Qr0 Qko Qf2.
Import QIB LinDom LinRel.
Import QEw QbQz.
Import QRo.
Import Qeg.
Import Q7S QbRZ.
Import QadW.
Import Qo3 QaMd QCF QAx.
Import Qdu QcF Qaqm Qw5.
Import QPP SiteTracker QFg QeL QsL QzF.
Import Qau QkC Qh8 QTK Qai Qbq QdV Qoz QaX QaJ QaG Qgv QG5.
Import Q4M.
Import Qzk.
Import FrameIterationWork Qex Qf0.
Import QvO.
Import ProtectedGlobal.
Import Qaj QaH QG Qah QD7 QaP.
Import QDC Qwi Qa4 Qgz Qub Q8v QbL Qcu Qa3 Qkt Qbz Qaw QdL Qmk.
Import QaR QfR Qqm QJ.
Import Qbb QU Qao QZ Qa6 QT QnJ QQ Qab Q2f QPr.
Import SourceAllocation.
Import QU2.
Import Qhz QlD Qi7 Qo3.
Import QeL QZO.
Import Qmk Qj4.
Import QaP Qa6.
Import QBG MessageFields.
Import QwY Qjf QiS Qjz QaG.
Import QD7 Q2f Qkj QRI Qwi.
Import QAt Qbz QmG QQa.
Import Qub Qbq QbM.
Import Qfs Qgz Qa4 Q9c Q0J Qgk Ql8 QV5.
Import SiteTracker.
Import Qkt.
Import FrameIterationWork.
Import Qa9F Qa3 Qao QE6 Qa3D.
Import QbF2 QbZ QSV.
Import Qh7 Qhx Qgq QdV QbL Qbb Qg7.
Import Qas.
Import Qai.
Import QT QJ QaM Qc7 ProtectedGlobal.
Import QQ QaX Qa5 Qah QaT QG Qaw QZ QU Qaj Qhf QaJ QbY Qab Qau Qfw Qa8 Qbs.
Import Ast HostMemory.
Import QIL Qadp.
Import Qg7.
Import QnJ Qau Qa8.
Import QaP Qh5 Qeg QmM Qai Qhl Qgv Qj7 Qh7 QaT.
Import QG QaM Qab QbM.
Import QaH Qaj QaJ Qc7 QkC QU2 Qbs QlD QeL Ql8 Qo3.
Import QAt.
Import Qaw Qah QPj.
Import ProtectedGlobal.
Import FrameIterationWork Qex.
Import Qdu Qkj Qfs Qwi QT QU QZ Qao QQ Qa6 QaG Qgz Qub Qbb Qa3 Qard QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import QgV QmJ.
Import Q0J.
Import QbCU QbCY QbCX Qgk QbCP QbCe Qo7 QbCk Qi7 Qard Qem QeL QbDO Qo3.
Import QbDS QV5.
Import QnJ Qmk.
Import Qit.
Import QD7 QsL.
Import Qh5.
Import QXJ.
Import QadP Qwi Qgz QbC8.
Import QbD2 Qfs Qkj Qbz.
Import QiS Qjf Qaqq Qjz QAt QjT.
Import Qhf Qfw Qa8.
Import Qa3 Qoa QLu.
Import QSK Qub.
Import Q6N.
Import Qgv QiP.
Import QzD QaCq Qhz Qai.
Import QacV QIL.
Import ReachReturning Q0h.
Import Qa6.
Import QLT.
Import Qgn Qzk.
Import ReachKey.
Import QkC QDL QaMl.
Import QzF.
Import QbS5 QCI.
Import QbS6 Qml Qbq QaR.
Import QbC5 QbC4 Qcu.
Import Q9c QbCH.
Import BBCall QbC7.
Import Qbs.
Import Qc7 ProtectedGlobal.
Import QbY.
Import QbZ.
Import Qt8.
Import SiteTracker.
Import Qh7.
Import Qg7.
Import Qoz QTO QaP Qhl Qeg Qhx Qj7 QBa.
Import FrameIterationWork.
Import QTP Qgb Qrl Qbb Qex QvO Qa4.
Import QF5 QxB QaMt.
Import QbM.
Import Qgq.
Import Qmm.
Import QCQ.
Import QaX Qah QaT Qaw.
Import Qau.
Import Qnh Qfv QfG.
Import QLe QNp.
Import Qas.
Import QaH QhS Qf0 QbL QaM Qa5 QdV Qb0z QcCk QaJ.
Import Qab Qaj Qdu QWM QU QJ QQ QG QT QcF Qj5 QaG Qhv Qao QZ QcCs Q2K QcD0.
Theorem YhhW input ctxt s0 k o ls rt(t:state 64 HostMemory.HostMemory)child msg p e sc w lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->YhhS start(lower+1) ->YhhJ start(lower+1) ->reached QG.entry_call start root_open o ->Ya o(strlit "msg")msg ->p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) ->QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]YfN ls rt ->evaluate(YfN,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) ->reached QG.entry_call start YcQ sc ->Ya sc(strlit "m")msg ->Yx e=Yx sc ->follows_route Y0S YhK e(YrQ(strlit "process_message"))w ->Yx w=Yx o ->reached YcQ sc YhK e ->reached(YrQ(strlit "process_message"))w YaA p ->lower+1<=clock p ->YhhP p msg/\YH child/\Ydu t child msg/\ (exists bs pl rows n bo arr tx log buf fence first,YkB p bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first child) /\ YbV p msg 152/\YbV p msg 160/\YF p child/\Yl p child 112=Word msg.
Proof.
intros D start U P Warm Links Ro Name Ep Enter Run Rc Mc Gc Route Gw CE WP Tp.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Tt:clock p=clock t)by(rewrite Ep;reflexivity).
assert(T:lower<=clock t)by lia.
pose proof(Yay _ _ _ _ WP);pose proof(YOB _ _ _ _ _ Route);pose proof(Yay _ _ _ _ CE).
assert(Early:lower+1<=clock sc)by lia.
destruct(Warm sc Rc Early)as(bo&arr&pl&rows&n&bs&c&prot&Cat&BsA).
destruct(Links sc msg Rc Early Mc)as(L152&L160).
pose proof(YhhA start sc e w o msg(lower+1)bo arr pl rows n bs c prot M(Yac _ _ _ D)U P Rc Early Mc Cat CE Gc Route(eq_sym Gw)Ro)as Scan.
assert(Sized:w2n msg+176<=scratchStart).
{ destruct Scan as(base&pl0&rows0&n0&bo0&arr0&tx&log&buf&ws&dir&floor&packet&stop&fence&first&owns&S&_).
pose proof(proj1 S)as(h&os&fs&ws0&Ptr&A&Cap&_&_&_&Bound&End&_).
change(w2n h<=scratchStart)in Cap;lia. }
destruct(YTc input ctxt s0 k o ls rt t child lower D U P Ro Enter Run T msg Name Sized)as(K112&MemT).
destruct(Y17 input ctxt s0 k o ls rt t child lower D U P Ro Enter Run T)as(_&_&Ev&_).
destruct(evaluate_invariants _ _ _ _ Run)as(DomT&_&ByteT&_).
destruct(YhhI start sc e w o t p msg(lower+1)bo arr pl rows n bs c prot child M(Yac _ _ _ D)U P Rc Early Mc Cat CE Gc Route(eq_sym Gw)Ro L152 L160 DomT ByteT MemT Ep)as(P152&P160).
destruct(YhhV input ctxt s0 k o ls rt t child msg p e sc w lower D U P Warm Ro Name Ep Enter Run Rc Mc Gc Route Gw CE WP Tp P152 P160)as(S1&S2&S3&S4).
split;[exact S1|split;[exact S2|split;[exact S3|split;[exact S4|split;[exact P152|split;[exact P160|split]]]]]].
- unfold YF;rewrite Ep;exact Ev.
- rewrite Ep;exact K112.
Qed.
Import Qacu.
Import QaMt QZT QaJ QBa QCQ.
Import Qa3.
Import QyC QO1 QQA Qaw QcB QbKQ Qj5 Qas QfG Qmm Qbs QaM QaH Qfv Qah Qai ProtectedGlobal.
Import Qhx QaG QSN QWM.
Import Qdu Qaj QcF.
Import QpN SiteTracker.
Import Qau Qa8 QaT QZ QQ QG QJ QU QT QdB Qab QaP QxB QbL Qa5 Qao QlD QbM.
  End QcD1.
Module QcD2.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QP1 Qau Qa8 Qat QlD QU QaD Qad Qae QOE QZ QQ QJ QcN Qce Q6N QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qae Qad QQ Qaj Qab QJ Q7B QcN Qau Qat QqD QaD Qi7 QZ QU Qfk Qdi Qbl.
Import alignment.
Import Qce Qay.
Import words.
Import QT QJ QaM Qc7 QU ProtectedGlobal.
Import Parameters.
Import Qaj QQ Qg4 QaX Qae Qad.
Import SourceSemantics.
Import Qfc Qbl Qce QeK QaT Qc8 QZ QU Qdn Qaj Qhf QaD QbY Qab Qay Qau Qfw Qe6 Qa0 Qa8 QcN QaK Qae Qat Qao Qcy QP1.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QU QaP Qao.
Import QZ Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Qaj Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 QaD Qc7 QKY Qhx Qyn QjA Qeg Qgv Qoz QhS QaK QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas Qay QKF QcX QEU Qe3 QdB QjQ QDH QeF QGh Qj9 Qat Qa0 Qbl QaT Qau QLw QaM Qg4 QaX Qfc Qce QeK Qc8 Qdn Qhf QbY Qe6 Qa8 Qdi QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QsR QjY QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 QHW Qfc Qh5 QmM Qhl Qj7 QnD Qh7 Ql0 Qnx Qoi Qoj QnE Qd6 Qpc QjC Qqz QsK Qzl Qyr QmQ QxW QGC QGP QGQ QGV QA8 QAv QzP.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG QqD.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qwo Qae QZ Qeg.
Import Classical.
Import QJ QU Qad QbL Qkm QeL Qo3.
Import Qo7 Qbl QDD Qow QL7 Qbb QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qas Qg7.
Import SiteTracker.
Import Qab QaQ Qcy QAq QQ QaD.
Import QoK Qit QSM Qaj QaP QeK QaT Qc8 Qa0 QxW QjN QCF QRz Qau Qae Qv8.
Import Qat QaK QoL Qbs QZ Qfk QcN Qao.
Import ffi.
Import QBs Qc8 Qb12 Qb14 Q8c Qc7 QaM Qce Qiz QlD QjC Qfk QP1 Qas QDs Qa0 Qdi QaT Qbl QpS QjQ QJa Qe3.
Import Q6w QbKz QbL0 QbL1 Qawa QdB QD2 QFO Q0X Qau QoL Qa8 Qat Qae QJ QZ Qad Qab QQ QT QU QaP.
Import QAq QaQ QaK QIz Q8H Qd6 QYG QbL2 QcN QoK QbL3 QbL4 Qln QbL6 Q7B Qcy QVU.
Import pan_commonProps.
Import Qay Qe3 Qas QjQ Qau QoN Qe6 Qfw QUn QaP Qce QdB QZ QT QU Qit QQ Qab QJ QaK Qat Qae Qad Qbl Qdi Qa0 Qa8 QaQ Qln QBR QoL.
Import Qcy QaT QbLG QbL4 QVG.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
  Theorem YhhX {F}(s t:state 64 F)child r hp a ret bs tx msg fence first(owns:word 64->N->Prop):mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yl s child 168=Word(Yq r) ->Ya s(strlit "addr")a ->YaS s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Yau r<=24 ->aligned 3 a ->w2n a+24<=w2n hp ->Yav(fun b len=>b=a/\len=24)r ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->Yl s msg 152=Word(Yq r) ->Y7 s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Y7 t bs tx msg fence first owns/\(forall b len a0,owns b len ->YC b len a0 ->memory t a0=memory s a0).
Proof.
intros M Ev Slot Ha Tr H Al Lim Bytes Aa Ka Ap Run S152 RT Bo To Fo.
destruct warm_address_facts as(Bd&Tset).
rewrite Bd in Run.
pose proof(fun Hf=>YaE _ _ s t ret Hf Run)as RS;destruct(RS eq_refl)as(u&Call&Rt).
destruct(call_none _ _ s u Call)as(b&ls&rt&v&z&En&Body&Eu).
destruct(Ydv s(strlit "htab_set")_ b ls rt _ _ _ 0%nat(strlit "t") (panLang.Load One(Op asm.Add[Var Global(strlit "ev");panLang.Const(n2w 168)]))(proj1 M)En Tset eq_refl eq_refl)as(tab& -> &Etab&Ht).
destruct(Ydv s(strlit "htab_set")_ _ ls rt _ _ _ 1%nat(strlit "key")(Var Local(strlit "addr"))(proj1 M)En Tset eq_refl eq_refl)as(kw&_&Ek&Hk).
destruct(Ydv s(strlit "htab_set")_ _ ls rt _ _ _ 2%nat(strlit "value")(panLang.Const(n2w 1))(proj1 M)En Tset eq_refl eq_refl)as(vw&_&_&Hv).
cbn[eval lookup_kvar]in Ek;unfold Ya in Ha;rewrite Ha in Ek;injection Ek as<-.
assert(Etr:tab=Yq r).
{ pose proof(YecJ s _ child 168 tab Ev Etab)as Sl;rewrite Slot in Sl;injection Sl as E0;exact(eq_sym E0). }
subst tab.
set(e2:=set_locals ls(dec_clock s))in*.
assert(Me2:mapped e2)by exact M.
assert(Tr2:YaS e2 hp r)by exact(Yij s e2 hp r eq_refl eq_refl eq_refl Tr).
assert(H2:Yn e2 hp)by exact H.
pose proof(Ygp(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(panLang.Const(n2w 0)))eq_refl u t _ ltac:(rewrite Eu;exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)(proj1 M)))Rt)as Dt.
destruct(evaluate_invariants _ _ _ _ Body)as(Dz&_&Bz&_).
destruct(evaluate_invariants _ _ _ _ Rt)as(Dt' &_&Bt' &_).
assert(Mt:memory t=memory z)by(pose proof(f_equal fst Dt)as E0;cbn in E0;rewrite E0,Eu;reflexivity).
assert(Gt:globals t=globals z)by(pose proof(f_equal snd Dt)as E0;cbn in E0;rewrite E0,Eu;reflexivity).
assert(Dmt:memaddrs t=memaddrs s)by(rewrite Dt',Eu;exact Dz).
assert(Bmt:be t=be s)by(rewrite Bt',Eu;exact Bz).
assert(Strong:forall h target,Yn e2 h ->Ybi e2 h target ->Yq target=Yq r ->YaS e2 h target/\YpV(Yq target)h(array_keys(table_arrays_at target))(array_nodes(table_arrays_at target)) (array_order(table_arrays_at target))(Yc5(table_arrays_at target))(table_stride target)a(Yau target)).
{ intros h target Hh Rt0 Ad.
assert(Eh:h=hp)by(unfold Yn in Hh,H2;rewrite H2 in Hh;injection Hh as ->;reflexivity);subst h.
assert(Et:target=r)by exact(eq_sym(Ya9 e2 hp hp r target(proj1 Tr2)Rt0(eq_sym Ad)));subst target.
split;[exact Tr2|exact(YecI hp r a 3 Aa ltac:(cbn;lia)ltac:(cbn;lia)Ap)]. }
assert(RT2:Y7 e2 bs tx msg fence first owns).
{ destruct(YAr s bs tx msg fence first hp owns RT H)as(o0&f0&w0&_&_&_&_&Fr0).
exact(Fr0 e2 hp H2 Al(conj(N.le_refl _)Lim)eq_refl eq_refl eq_refl eq_refl(fun a0 _=>eq_refl)). }
destruct(YfpA e2 z bs tx msg fence first(Yq r)a vw v owns Bo To Fo Me2 RT2 S152 Strong Ht Hk Hv Body)as(Final&Frame&_).
pose proof Final as(hz&_&_&_&Hz&Az&Lz&_).
destruct(YAr z bs tx msg fence first hz owns Final Hz)as(o1&f1&w1&_&_&_&_&Fr1).
split.
- apply(Fr1 t hz);[unfold Yn;rewrite Gt;exact Hz|exact Az|split;[lia|exact Lz]|rewrite Gt;reflexivity|rewrite Gt;reflexivity|exact(eq_trans Dmt(eq_sym Dz))|exact(eq_trans Bmt(eq_sym Bz))|intros a0 _;rewrite Mt;reflexivity].
- intros b len a0 O C;rewrite Mt;exact(Frame b len a0 O C).
Qed.
End QcD2.
Module QcD3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qau Qa8 QlD QU Qae QZ QQ QJ QcN QaU Q6N QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qae QQ Qab QJ QcN Qau Qi7 QZ QU.
Import alignment.
Import words.
Import QT QJ QaM Qc7 QU ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae.
Import SourceSemantics.
Import QaT QZ QU Qhf QbY Qab Qau Qfw Qa8 QcN Qae Qao.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QU QaP Qao.
Import QZ Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae.
Import QaU.
Import Quw PlacedSites.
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
Import QJ QU QbL Qkm QeL Qo3.
Import Qo7 QDD Qow QL7 Qbb QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qas Qg7.
Import SiteTracker.
Import Qab QaQ QQ.
Import Qit QSM QaP QaT QjN QCF QRz Qau Qae Qv8.
Import Qbs QZ QcN Qao.
Import ffi.
Import QBs Qb12 Qb14 Q8c Qc7 QaM Qiz QlD Q5B Qas QaT.
Import QdB Qau Qa8 Qae QJ QZ Qab QQ QT QU QaP.
Import QaQ QcN Qln.
Import pan_commonProps.
Import Qas Qfw Qit Qab.
Import Qln QBR.
Import QdB Qae QaP.
Import SiteTracker ProtectedGlobal QlD QJ.
Import Q0d.
Import Qau QaQ QTe QcN.
Import QT QU QQ QdL Qqo Qa6 Qmk.
Import QZ Qj4 QfR Q5B QaU Qa8 Qao QbMy QbMx QaT QbMz QcD2.
Open Scope N_scope.
  Theorem YhhY {F}(s t:state 64 F)(child:word 64)o(bs tx msg fence first:word 64)(owns:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64):mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) -> (forall key r,Ya s(strlit "addr")key ->Yl s msg 152=Word(Yq r) ->(forall hp,Yn s hp ->YaS s hp r) ->aligned 3 key/\Yav(fun b len=>b=key/\len=24)r/\forall hp,Yn s hp ->w2n key+24<=w2n hp) ->evaluate(Yh guestFn_warm_address,s)=(o,t) ->Yah o ->Yvb s bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child ->Y7 s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Y7 t bs tx msg fence first owns.
Proof.
intros M Ev KeyP Run0 Fin PL RT Bo To Fo.
destruct(YfuX s t o(proj1 M)Run0 Fin)as(ret&Eo).
pose proof Run0 as Run;rewrite Eo in Run.
destruct(Yfua s t child ret bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR M Ev Run PL)as(r&S152&Slot&Bytes&TrR).
destruct(Yfub s t ret M Run)as(key&Ha).
destruct(KeyP key r Ha S152 TrR)as(Aa&Ap&Ka).
pose proof RT as(hp&_&_&_&H&Al&Lim&_).
exact(proj1(YhhX s t child r hp key ret bs tx msg fence first owns M Ev Slot Ha(TrR hp H)H Al Lim Bytes Aa(Ka hp H)Ap Run S152 RT Bo To Fo)).
Qed.
End QcD3.
Module QcD4.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import Qzk.
Open Scope N_scope.
Import QT.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import QQ Qab QbJ.
Local Opaque evaluate.
Import QaH Qaf QG.
Import SourceSemantics.
Import Qah QbA Qaq QbJ QhS Qdu Qao.
Import asm.
Import panLang.
Import Parameters.
Import QC4 QbJ Qah Qaw.
Import SourceSemantics Parameters.
Import QF5 QxB QWM QaP Qhx QaMl QeA QhJ.
  Theorem YT5 input ctxt s0 k(en z:state 64 HostMemory.HostMemory)addr v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_acct_empty)en ->scratchStart<=w2n addr ->evaluate(Yh guestFn_acct_empty,en)=(Some(panSem.Return v),z) ->memory z addr=memory en addr.
Proof.
intros D start At Floor Body.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(YLE _ _ _ _ _ _ _ _ _ _ At Body)as(vs&b&ls&rt&val&mid&last&A&L&Re&Make&_&Tail&Close).
lazymatch type of A with extra.OPT_MMAP _ ?xs=_=>assert(Site:YN(Yh guestFn_acct_empty)(strlit "acct_new")xs)by(split;reflexivity)end.
lazymatch type of Site with YN _ _ ?xs=>assert(Entry:QJ.entry_call en(strlit "acct_new")xs b ls rt)end.
{ exists vs;split;[exact A|split;[exact L|eapply Yaod;exact Body]]. }
assert(G:Yiq start(strlit "empty_trie_root"))by(change(Yiq s0(strlit "empty_trie_root"));eapply(Y3O _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]).
pose proof(Yboc start en _ _ b ls rt addr M(Yac _ _ _ D)G At Site Entry Floor)as Foot.
pose proof(YhE _(set_locals ls(dec_clock en))addr C Foot(_,_) (reached_root _ _) (QbA.checked_callee _ _ _ _ _ _ C Entry)_ _ Make)as Keep.
change(memory(Yj z)addr=memory en addr);rewrite Close,(Yke _ _ _ _ Tail);exact Keep.
Qed.
End QcD4.
Module QcD5.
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
Import QDs Qhk Qau Qa8 Qat Qae Qaa QcP QbG Qa0 Qdi QbC QaT Qbl QZ QQ QJ Qab QU Qad QT QN QpS QjQ Ql5 Q6f QdB Qb2 QFO.
Import alignment.
Import QAq QaK QaC QIo QbU QJa Qln Qqv Qe3 QIz QYG Qcw Q6w Qfr Qb49 Qd6 QeN Qb48 QbKz QbL0 QbL1.
Import words alignment.
Import Qawa Qhk Qau Qa8 Qat Ql5 QdB Q6f QD2 QFO QQ QN QT QJ QU Qae Qad Q0X QaK Qcw.
Import Parameters.
Import Qau QoL Qa8 Qat Qae QJ QZ Qad Qab QQ QN QT QU QaP.
Import QAq QaK QaC QIo QbU QIz Q8H Qcw Qd6 QYG Qqv QbL2 QbL3 QbL4 Qln Q3n QbL6 Qlt QRX.
Local Opaque evaluate Yi guestAst.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
  Theorem YhhZ {F}(s t:state 64 F)(X:word 64->N->Prop)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(owns:word 64->N->Prop):let regular:=YdF(YbC bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let base:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->YxB s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns X ->List.In spec tx_rows ->Yemm s spec dst ->Yl s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcM key(record_key_size spec)x ->exists b len,owns b len/\YC b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) -> (exists hp row,Yn t hp/\Yq row=dst/\YaD t hp row) /\ (forall h,Yn s h ->exists top,Yn t top/\aligned 3 top/\w2n h<=w2n top<=w2n Yy) /\ YxB t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns X/\ forall b len a,owns b len ->YC b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M Init Tin Supported D Fits Q Dst Key Value Run.
pose proof(proj1 Init)as Runtime.
assert(Cat:YzJ s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)).
{ exact(proj2(Y0v s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(Yed s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns _ Init))). }
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(Yemn s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns BsO TxO FenceO M(proj1 Init)Cat Tin Supported D Fits Q Dst Key Value Run)as(FinalRuntime&Protected&WarmRead).
destruct Init as[(h&os&fs&warm&Ptr&Al&Limit&BsFit&TxFit&MF&Fst&Top&Bs&Ts&Bl&Tr&Warm&Gr&ND&Bounds) (hp&parts&records&zones&old&fresh&index&H&Dir&Block&Tx&Group&Strong&SX&IndexName&IndexWidth&IndexOrder&IndexReady&IndexApart&IndexBuf&IndexCatalog&Floor&Bound&Regions&Extra&IndexGap)].
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(OS:old=os).
{ apply(YhY s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(YhY s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/YV index b len).
assert(WithIndex:Ydd s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy&Apart);split;[exact Rdy|intros b len p bytes[O|Ix]Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I)))b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YU in*;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[O|Part];[exact(Bounds b len O)|].
destruct IndexReady as(L&W&Wide&Live);exact(YhM _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Ybq s tx _ _ spec Tx Tin)as(pre&item&post&FreshEq& ((_&Slot) &Size&_)).
set(front:=old++pre);set(peers:=front++post).
assert(ListEq:old++fresh=front++item::post)by(unfold front;rewrite FreshEq,<-app_assoc;reflexivity).
assert(Item:List.In item fresh)by(rewrite FreshEq;apply in_elt).
assert(Rdy:YaD s hp item).
{ destruct Supported as[Offset|AtTarget].
- exact(Strong item(in_or_app _ _ _(or_intror Item))(or_intror(ex_intro _(record_offset spec)(conj Offset Slot)))).
- apply AtTarget;[exact H|congruence|exact(proj1(proj1 Group item(in_or_app _ _ _(or_intror Item))))]. }
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yq item<>Yq q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yq front)(map Yq post)(Yq item)Unique);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
assert(Query:forall x,YcM key(Yau item)x ->exists b len,YnU extended peers b len/\YC b len x).
{ rewrite Size;intros x W;destruct(Q x W)as(b&len&R&C);exists b,len;exact(conj(or_introl(or_introl R))C). }
assert(Fit:w2n key+Yau item<=dimword 64)by congruence.
destruct(Yep9 s t hp extended item peers key value directory parts records zones ret M ltac:(congruence)Key Value Query Fit Ne ExtBounds Dir Al Limit Rdy(YCd s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)as(top&arrays&P&Align&Span&FinalDir&Growth&New&GrNew&SepNew&ReadCells&Keep).
set(more:=Yw6 parts hp top)in*.
set(new:=YdP item arrays)in*.
set(freshNew:=pre++new::post).
assert(NewList:old++freshNew=front++new::post)by(unfold front,freshNew;rewrite<-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(old++freshNew) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _)I)).
pose proof(YCd t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->YC b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Bframe:YoL s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:YoL s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:YaD t top index).
{ destruct IndexReady as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yf8 s t hp top _ _ _(table_lanes index)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror Seg))Cell). }
split.
{ exists top,new;split;[exact P|split;[change(Yq item=dst);congruence|exact New]]. }
split.
{ intros h0 H0';unfold Yn in H0';rewrite H in H0';injection H0' as E0;subst h0;exists top;exact(conj P(conj Align Span)). }
split;[split;[exact FinalRuntime|]|exact Protected].
exists top,more,records,zones,old,freshNew,index;split;[exact P|split;[exact FinalDir|split]].
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(YWq t tx _ pre item post arrays);rewrite<-FreshEq.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready&Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl(Reg b len O))R)).
*split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR];[exact New|].
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i[8;24;40;56] /\Yl s tx i=Word(Yq r)).
{ destruct Which as[OldR|(i&Off&SlotAfter)].
- now left.
- right;exists i;split;[exact Off|]. unfold Yl in*;rewrite<-SlotAfter;symmetry;apply(proj2 Tframe);unfold YC;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yf8 s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(YDk s t ret M Run(Yag false)ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++intros b len p bytes[Prefix|[TxPart|(r&I&R)]]Part.
**exact(IndexApart b len p bytes(or_introl Prefix)Part).
**exact(IndexApart b len p bytes(or_intror(or_introl TxPart))Part).
**pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror Part)R);unfold YU in*;tauto.
++split;[exact IndexBuf|split;[exact(Y1b s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
**assert(Ext:forall b len,YcL parts records zones b len ->YcL more records zones b len).
{ intros b len((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B&T&C&K&S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
**split;[|exact IndexGap].
assert(MovePacket:YcL parts records zones packet(w2n stop-w2n packet) ->YcL more records zones packet(w2n stop-w2n packet)).
{ intros((p&size&Cover&L&R) &Sep);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep]. }
destruct Extra as((Packet&Heat) &Cov);split;[split;[now apply MovePacket|]|].
apply(YepA s t hp top directory parts records zones more records zones msg Dir Growth(proj1 Span)Dom Byte Heat);[|exact(WarmRead hp)].
intros a C;apply(Protected fence(w2n first-w2n fence)a);[exact FenceO|unfold YC in*;lia].
intros b0 l0 Piece;apply Cov;exact(YwP s t hp top directory parts more records zones Dir(fun b1 l1 P1 a1 C1=>ReadCells b1 l1 a1 P1 C1)b0 l0 Piece).
Qed.
End QcD5.
Module QcD6.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QJ Qo3.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Qau Qa8 Qat QlD QJ Q6N QT.
Import lemmas.
Import QT Qab QJ Qau Qat Qi7.
Import alignment.
Import QT QJ QaM Qc7 ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT Qhf QbY Qab Qau Qfw Qa8 Qat Qao.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH Qat QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 Qh5 QmM Qhl Qj7 QnD Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qeg.
Import Classical.
Import QbL Qkm QeL Qo3.
Import Qo7 QDD Qow QL7 Qbb QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qg7.
Import SiteTracker.
Import Qit QSM QjN QCF QRz Qv8.
Import Qbs.
Import Qao QBs Qb12 Qb15 Qb14 Qb1J Q8c Qc7 QaM Qiz QlD Qas QaT.
Import QdB Qau Qa8 Qat QJ Qab QT QaP.
Import QaQ QRX Qln.
Import pan_commonProps.
Import Qas Qau Qfw QaT QaP QdB QT Qit Qab QJ Qat Qa8 QaQ Qln QBR.
Import QRX.
Open Scope N_scope.
    Lemma Yhha {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns owns' X:Y7 s bs tx msg fence first owns' ->YxB s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->YxB s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns' X.
Proof. intros R(_&P);exact(conj R P). Qed.
Import Qat Qau Qa8.
  Lemma Yhhb r(base:word 64)(bytes:N):Yav(fun c k=>c=base/\k=bytes)r ->YoM base bytes(Yq r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r)) (Yc5(table_arrays_at r))(Qau.table_stride r).
Proof.
intros A;unfold YoM.
split;[exact(A base bytes _ _(conj eq_refl eq_refl)(or_introl(conj eq_refl eq_refl)))|].
split;[exact(A base bytes _ _(conj eq_refl eq_refl)(or_intror(or_introl(conj eq_refl eq_refl))))|].
split;[exact(A base bytes _ _(conj eq_refl eq_refl)(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))|].
exact(A base bytes _ _(conj eq_refl eq_refl)(or_intror(or_intror(or_intror(conj eq_refl eq_refl))))).
Qed.
End QcD6.
Module QcD7.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QJ Qo3.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Qau Qa8 QlD QZ QJ Q6N QT.
Import lemmas.
Import QT Qab QJ Qau Qi7 QZ.
Import alignment.
Import QT QJ QaM Qc7 ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT QZ Qhf QbY Qab Qau Qfw Qa8 Qbh QaC Qao.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QaP Qao.
Import QZ Qex QaH FrameIterationWork QJ Qab QaC.
Import Qbs ProtectedGlobal.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qbh Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU QaZ Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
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
Import QbL Qkm QeL Qo3.
Import Qo7 QDD Qow QL7 Qbb QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qg7.
Import SiteTracker.
Import Qit QSM QjN QCF QRz Qv8.
Import Qbs.
Import Qao QBs Qb12 Qb14 Q8c Qc7 QaM QaZ Qiz QlD Qas Qbh QaT.
Import QdB Qau Qa8 QJ QZ Qab QT QaP.
Import QaC Qln.
Import pan_commonProps.
Import Qas Qfw Qit.
Import Qln QBR.
Import QdB QaT QaP.
Import SiteTracker ProtectedGlobal QlD QJ.
Import Q0d.
Import QTe Qj5 QZ Qh5 QT Qa6 QaZ Qao Qbb Qgn Qab Qa8 Qau QXJ Qg7 QaC Qbh.
Open Scope N_scope.
  Lemma Yhhc {F}(s:state 64 F)(msg:word 64)wl:List.Forall2(YaV s msg)QaC.message_access_rows wl ->forall off r,(off=152 \/off=160) ->Yl s msg off=Word(Yq r) ->exists w,List.In w wl/\Yq w=Yq r.
Proof.
intros W off r Off S;unfold QaC.message_access_rows in W.
inversion W as[|? a1 ? tl RA Rest];subst;inversion Rest as[|? a2 ? e RB End];subst;inversion End;subst.
destruct RA as((Da&Sa) &_),RB as((Db&Sb) &_).
destruct Off as[-> | ->].
- exists a1;split;[left;reflexivity|];change(Yl s msg 152=Word(Yq a1))in Sa;rewrite S in Sa;injection Sa as E;exact(eq_sym E).
- exists a2;split;[right;left;reflexivity|];change(Yl s msg 160=Word(Yq a2))in Sb;rewrite S in Sb;injection Sb as E;exact(eq_sym E).
Qed.
  End QcD7.
Module QcD8.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qau Qa8 Qat QlD Qae QJ Q6N QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qae Qab QJ Qau Qat Qi7.
Import alignment.
Import words.
Import QT QJ QaM Qc7 ProtectedGlobal.
Import Parameters.
Import QaX Qae.
Import SourceSemantics.
Import QaT Qhf QbY Qab Qau Qfw Qa8 QaK Qae Qbi Qat Qao.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhS QaK QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH Qat QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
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
Import Qae Qeg.
Import Classical.
Import QJ QbL Qkm QeL Qo3.
Import Qo7 QDD Qow QL7 Qbb QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qas Qg7.
Import SiteTracker.
Import Qab QaQ.
Import Qit QSM QaP QaT QjN QCF QRz Qau Qae QeG Qv8.
Import Qat QaK Qbs Qbi Qao.
Import ffi.
Import QBs Qb12 Qb14 Q8c Qc7 QaM Qiz QlD QeG Qas QaT.
Import QdB Qau Qa8 Qbi Qat Qae QJ Qab QT QaP.
Import QaQ QaK Qln.
Import pan_commonProps.
Import Qas Qfw Qit.
Import Qln.
Import QaK QaQ QeG.
Import SiteTracker ProtectedGlobal QlD Qa8.
Import Q0d.
Import Qau QT Qa6 Qmk Qae Qbb Qrl QaP QJ Qab Qhl QaT.
Import Qat Qarr.
Import QatS QdB QBR Qbi QWO QbMu.
Open Scope N_scope.
  Definition Yhhd(X:word 64->N->Prop)(hp kb:word 64)(b:word 64)(n:N):Prop:=band_region X 0 hp b n/\(w2n b+n<=w2n kb \/w2n kb+52<=w2n b).
  Import QbMu Qbb QaK QeG Qbi QWO QaQ QT QJ Qae Qab Qh7 Qhx QaX Qat Qa8 QaT Qau QTe.
    Lemma Yhhe {F}(s:state 64 F)(bs tx msg fence first hp kb:word 64)owns old fresh warm:Y7 s bs tx msg fence first owns ->owns kb 64 ->w2n bs+80<=w2n kb ->w2n kb+64<=w2n tx ->Yn s hp ->Ydd s hp owns((old++fresh)++warm) ->forall a,YiJ bs tx msg((old++fresh)++warm)a ->w2n a+8<=w2n hp/\(w2n a+8<=w2n kb \/w2n kb+52<=w2n a).
Proof.
intros RT Own Lo Hi H G a At.
pose proof RT as(h&os&fs&ws&Ptr&_&Lim&L1&L2&L3&L4&L5&_).
pose proof(YmJ s h hp Ptr H)as E;subst h.
unfold YiJ in At;destruct At as[C|[C|[C|(r&b&len&I&Seg&C)]]];unfold YC in C;try solve[split;[lia|left;lia]|split;[lia|right;lia]].
destruct(proj1 G r I)as(R&Ap).
pose proof(Ap _ _ b len Own Seg)as Sa;unfold YU in Sa.
destruct R as(Bi&Wi&Si&Ri).
destruct(YcI s hp _ _ _ _ Ri Bi Si b len Seg)as(_&_&Hb).
split;[lia|destruct Sa;[right|left];lia].
Qed.
End QcD8.
Module QcD9.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QJ Qo3.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Qau Qa8 QlD Qae QJ Q6N QT.
Import lemmas.
Import QT Qae Qab QJ Qau Qi7.
Import alignment.
Import QT QJ QaM Qc7 ProtectedGlobal.
Import Parameters.
Import QaX Qae.
Import SourceSemantics.
Import QaT Qhf QbY Qab Qau Qfw Qa8 Qae Qao.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae.
Import Quw PlacedSites.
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
Import Qae Qeg.
Import Classical.
Import QbL Qkm QeL Qo3.
Import Qo7 QDD Qow QL7 Qbb QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qg7.
Import SiteTracker.
Import Qit QSM QjN QCF QRz Qv8.
Import Qbs.
Import Qao QBs Qb12 Qb15 Qb14 Qb1J Q8c Qc7 QaM Qiz QlD Qas QaT.
Import QdB Qau Qa8 Qae QJ Qab QT QaP.
Import QaQ Qln.
Import pan_commonProps.
Import Qas Qfw Qit.
Import Qln QBR.
Import QdB QaT QaP.
Import SiteTracker ProtectedGlobal QJ.
Import Q0d.
Import QaQ Qj5 Qae Qh5 QT Qa6 Qao Qbb Qgn Qab Qa8 Qau QXJ Qg7 QTe QlD.
Open Scope N_scope.
  Import QaQ.
  Lemma Yhhf {F}(s t:state 64 F)(bs tx msg f g f2 g2:word 64)(P Q:word 64->N->Prop):Y7 s bs tx msg f g P ->Y7 t bs tx msg f2 g2 Q -> (forall h1 h2,Yn s h1 ->Yn t h2 ->w2n h1<=w2n h2) ->Y7 t bs tx msg f g Q.
Proof.
intros(h1&_&_&_&H1&_&_&_&F1&F2&F3&F4&_)(h2&o&fr&w&H2&A&C&B1&_&_&_&_&Gb&Gt&Bl&Tl&Wl&G&N&Bd)Mono.
pose proof(Mono h1 h2 H1 H2)as Le.
exists h2,o,fr,w;split;[exact H2|split;[exact A|split;[exact C|split;[exact B1|split;[exact F1|split;[exact F2|split;[exact F3|split;[lia|]]]]]]]].
exact(conj Gb(conj Gt(conj Bl(conj Tl(conj Wl(conj G(conj N Bd))))))).
Qed.
Import QT Qh5 Qeg QJ QmM Qhl Qgv Qae Qj7 Qab Qh7 Qau QaP Qa8 Qao.
Import Parameters.
      End QcD9.
Module QcDA.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QIE QJC QdB QQ QN QJ Qae QbC QbG Qa0 QaT QcP Qau Qat Qay Qas QZ Qab QU QcX QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import Qa8.
Import QqP Qbb QJC.
Import panLang.
Import QT QeF Qcw.
Local Abbreviation body:=(Yh guestFn_get_code).
Import Q5r QVw Qb2h Qb2s Qb2r Qb2q Qhk QrE Qa0.
Section CodeSender.
Context {F:Type}(bs pl rows count bo arr tx log buf:word 64).
Variable extra:word 64->N->Prop.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Abbreviation regular:= (YdF(YbC bs pl rows count log bo arr builder tx)tx).
Local Abbreviation row:= (Build_record_table 40 52 56 8).
Lemma Yhhg(s t:state 64 F)tab key value ret:YcK bs pl rows count bo arr tx log buf extra s ->Yl s tx 40=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+52<=dimword 64 -> (forall x,YcM key 52 x ->exists b len,extra b len/\YC b len x) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall x,YelN bs pl rows count bo arr tx log buf extra s x ->memory t x=memory s x.
Proof.
intros((hp&old&fresh&H&Al&Limit&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Group&Bounds) &Ext&Apart)Slot M T K V Fit Covered Run x Peer.
set(combined:=fun b len=>regular b len \/extra b len).
assert(Full:Yd6 s hp combined(old++fresh)).
{ split;[|exact(proj2 Group)];intros r I;destruct(proj1 Group r I)as(R&A).
split;[exact R|intros b len c k[O|E]Seg;[exact(A b len c k O Seg)|exact(Apart hp old fresh H Block Tx Group r I b len c k E Seg)]]. }
assert(Range:forall b len,combined b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp)by(intros b len[B|E];[apply Bounds|apply(Ext hp H)];assumption).
destruct(Peer hp old fresh H Block Tx Group)as(b&len&Own&Contained).
assert(Member:List.In row tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(Ybq s tx _ fresh row Tx Member)as(pre&item&post&Eq& ([_ Field] &Size&Str)).
change(Yl s tx 40=Word(Yq item))in Field;rewrite Slot in Field;injection Field as Addr.
rewrite Eq,app_assoc in Unique,Full.
destruct(Ycxt s t hp combined(old++pre)item post key value ret Full Unique Range ltac:(rewrite Size;intros a Q;destruct(Covered a Q)as(c&n&E&C);exists c,n;split;[left;right;exact E|exact C])ltac:(rewrite Size;exact Fit)H Al Limit M ltac:(rewrite<-Addr;exact T)K V Run)as(_&_&_&_&_&_&Keep).
apply(Keep b len x);[|exact Contained].
destruct Own as[R|[E|(q&Q&Bytes&Seg)]];[left;left;right;exact R|left;right;exact E|right;exists q;split;[|exact Seg]].
rewrite Eq in Q;apply in_app_or in Q as[A|[Same|B]].
- apply in_or_app;left;apply in_or_app;right;exact A.
- subst q;change(Yau item=52)in Size;lia.
- apply in_or_app;right;exact B.
Qed.
Local Abbreviation layout:=(YcK bs pl rows count bo arr tx log buf extra(F:=F)).
Local Abbreviation addr:=(YD bs).
Lemma Yhhh(s t:state 64 F)sender:mapped s ->layout s ->extra addr 64 ->w2n addr+64<=w2n tx ->Ya s(strlit "k")addr ->evaluate(Yec 40 "k",s)=(None,t) ->query_owned extra sender ->YEg s tx sender ->YEg t tx sender.
Proof.
intros M Layout Own Bound Addr Run Q S.
pose proof Layout as((hp&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&_) &_).
assert(Member:List.In row tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(Ybq s tx tx_rows fresh row Tr Member)as(pre&item&post&Cut& (Slot&_)).
destruct(Yl4 s t 40 "k" tx(Yq item)addr(proj1 M)Ts Slot Addr Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Le:layout en)by(change(layout(Yj en));rewrite Entry;exact Layout).
assert(Se:Yl en tx(record_offset row)=Word(Yq item))by(change(Yl(Yj en)tx(record_offset row)=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Fit:w2n addr+record_key_size row<=dimword 64).
{ change(w2n addr+52<=dimword 64);pose proof(w2n_lt tx);lia. }
assert(Query:forall a,YcM addr(record_key_size row)a ->exists b len,extra b len/\YC b len a).
{ intros a(j&J& ->);change(j<52)in J;exists addr,64;split;[exact Own|].
unfold YC;rewrite(YoB addr 52 j ltac:(pose proof(w2n_lt tx);lia)J).
assert(Al:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in Al;change(w2n addr mod 8=0)in Al.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
assert(Pe:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&E&_).
refine(YelK s t tx sender _ D E _ S).
- change(FLOOKUP(globals(Yj t))(strlit "ts")=FLOOKUP(globals(Yj s))(strlit "ts")).
rewrite Exit,<-Entry;apply(proj1(YpY en fin hp rv Me Pe A Limit Body));right;left;reflexivity.
- intros r ks ns overlay R O View x Cell.
change(memory(Yj t)x=memory(Yj s)x);rewrite Exit,<-Entry.
apply(Yhhg en fin(Yq item)addr(n2w 1)rv Le Se Me T K V Fit Query Body x).
change(YelN bs pl rows count bo arr tx log buf extra(Yj en)x);rewrite Entry.
apply(YelP bs pl rows count bo arr tx log buf extra(Yj s)sender r ks ns overlay ltac:(pose proof(w2n_lt hp);lia)Q R O View x Cell).
Qed.
End CodeSender.
End QcDA.
Module QcDB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ Qaf QkC QiP QfG.
Import Parameters.
Import QT QJ Qaf QG QQ QDl QBI Qad Qc7 Qdr Qea.
Import alignment.
Import extra.
Import Qcr Qan Qaa QhS QaP QT QJ Qaf QG QQ QDl QBI Qad Qc7 Qdr Qea.
Import panSem.
Import Qad QQ QT QJ.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qaa Qgb QaM Qar QvB QG.
Import QkC.
Import QJ Qaf ProtectedGlobal.
Import Qad Qan Qcr QhS QDl QaP QaU.
Import list.
Import QT QJ Qaf QhS Qxq QG QQ Qbb QaP Qad QbJ QBI QyI Qgv QWM QaH Qar Qaa.
Import SourceSemantics.
Import Qar QaU.
Import Qgv QT QJ QG QQ QaT Qad Qab Qaa Qh7 Qhx QaX QWM Qdu Qaf QaCn QhS QbL Qc7 QaH Qxq.
Import Base.
Import QQ QG QJ Qaf QT Qar Qad Qan QDl.
Import ffi.
Import Qzk QT.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import QQ Qab QaH Qaf QG QaU QhS Qdu Qao Qaa QbJ.
Import SourceSemantics Parameters.
Import Qxq QF5 QxB QWM Qhx QaMl QyI QaP Qhf QaM QBI.
Import words alignment.
Import QhS QkC QbIM QbJ QDl QBI QaMl QaP QWM Qaqw Qaf Qgv QJ QaU QG Qad QyI QT QQ QdL Qqo Qa6 Qmk.
Import Qaa Qar Qj4 QfR.
Import QbKP Qao Qaa.
Open Scope N_scope.
Lemma Yhhi:w2n Yy<=scratchStart.
Proof. apply N.leb_le;vm_compute;reflexivity. Qed.
  Theorem Yhhj {F}(start en t:state 64 F)child buf out(low:N)(sp:word 64):mapped start ->base_addr start=n2w sourceBase ->(forall k,List.In k YAY ->Yiq start k) ->reached QG.entry_call start YwJ en ->YH child ->w2n buf+64<=w2n Yy ->w2n YG<=w2n Yy -> (forall p v,reached YwJ en p v ->FLOOKUP(globals v)YQQ=Some(ValWord buf)) ->Ykg(Ylf low)en -> (forall v,reached(Yh guestFn_ws_get_account_optional)en YLz v ->Yb6 v Yc1 Yc0 YG) ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n child -> (forall v,reached YwJ en Yws v ->YZ v) ->evaluate(YwJ,en)=(out,t) ->Yah out ->forall j,j=112 \/j=168 \/j=176 ->memory t(child+n2w j)%w=memory en(child+n2w j)%w.
Proof.
intros M B Roots Source(Lo&Hi&_)Lb Lf Nib Floor Lay Sp Cap Arenas Run Fin j Jj.
pose proof Yhhi as HS.
assert(Off:w2n(child+n2w j)%w=w2n child+j).
{ apply Yo;change(dimword 64)with 18446744073709551616;assert(SE:scratchEnd<=18446744073709551000)by(apply N.leb_le;vm_compute;reflexivity);destruct Jj as[->|[->| ->]];lia. }
pose proof(YJ _ _(proj1 M)_ _ Source)as C.
apply(YfnE en t _ buf out low C);[lia|lia|lia|exact Nib|exact Floor|exact Lay| |exact Run|exact Fin].
apply(witness_decoder_high start en _ sp M B Roots Source Sp);[lia|lia|exact Arenas].
Qed.
End QcDB.
Module QcDC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdu QJ QfZ QT QcF.
Import words alignment.
Import SourceSemantics Parameters.
Import QyC QcF QO1 QQA QcB QbKQ Qj5 Qas QfG Qbs QaM Qab QJ QT QaH Qfv ProtectedGlobal.
Import Qhx QSN QWM Qao QxB QlD QF5 QTe.
Import alignment.
Import QT QJ QaM Qc7 ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import Qhf QbY Qab Qau Qfw.
Import Qbs Qa8 Qao.
Import panSem.
Import Qau Qa8 QlD QJ Q6N QT.
Import extra.
Import QT Qab QJ Qau Qi7 Qao.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Quw PlacedSites.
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
Import Qeg.
Import Classical.
Import QJ QbL Qkm QeL Qo3.
Import Qo7 QDD Qao Qow QL7 Qbb QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qas Qg7.
Import SiteTracker.
Import Qab.
Import Qit QSM QaP QaT QjN QCF QRz Qau Qv8.
Import ffi.
Import QBs Qb12 Qb14 Q8c Qc7 QaM Qiz QlD Qas QaT.
Import QdB Qau Qa8 QJ Qab QT QaP.
Import Qln.
Import pan_commonProps.
Import Qas Qfw Qit.
Import Qln.
Import Q0d.
Import QWM Qj5 QcF Qb0j Qb3e QaM.
Import ProtectedGlobal.
Import Qa6 Qmk Qrl QaP Qhl.
Import Qarr.
Import QatS QdB QBR Qbb Qh7 Qhx.
Import QaT.
Import QTe QxB QnJ Q8c QlD Qau Qa8 QbJ9 QfZ Qab QF5 QaX QIJ Qb1c Qo7 Qb1f Qb1Y Qeg.
Import QT QJ SiteTracker.
Import QFg Qi7 QeL QEw Qkm Qao QHP Qc7 Qdu QpN QbJn QDU.
Import QbK5 QbJu QbJw QbEY QbEq Qi7 Q6N QkC QTe Qc7.
Import QdL Qqo.
Import Qmk.
Import Qj4 QfR.
Import QrD QeL SiteTracker.
Import QaM QpN QlD Q0d Qau Qa8 Qzk.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QaH.
Import QhS QfZ QF5 QxB QaMl Qdu Qj5 QWM Qb0j QaP Qab.
Import ProtectedGlobal.
Import Qao Q7L QcB Qas Qhx QaT QJ QT QcF Qb3q.
Open Scope N_scope.
Definition Yhhk f:=bool_decide(f=strlit "htab_set")||bool_decide(f=strlit "acct_empty")||bool_decide(f=strlit "ws_get_account_optional").
Example getter_tree_checked:Ye8 Yme(YeoZ Yhhk 7)(Yh guestFn_get_pre_state_account)=true.
Proof. vm_compute;reflexivity. Qed.
End QcDC.
Module QcDD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Q7L QcB Q3n Qb4B QYG Qd6 Qas Qhx Qdp Qyn QaT Qbl Qa0 QJ Qaf Qaq QU QN QT Qak QcF Qb3g QCx QjA QcC Qav Qb4C QcDC Qb3q Qdu QfZ.
Open Scope N_scope.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Local Abbreviation deploy:=(Yh guestFn_account_deployable).
Definition Yhhl(p:prog 64):=p=deploy \/p=Yh guestFn_get_account \/p=Yh guestFn_get_pre_state_account \/p=Yh guestFn_account_exists.
Lemma Yhhm p:YWY p ->Yhhl p.
Proof. intros[->|[->| ->]];[left|right;left|right;right;left];reflexivity. Qed.
Lemma Yhhn {F}(root:prog 64)(en u:state 64 F)key actual:Yhhl root ->code en=Yi ->Ya en(strlit "addr")key ->reached root en setter u ->Ya u(strlit "key")actual ->actual=key.
Proof.
intros Source C Addr At Local;destruct setter_incoming_checked as(Decl&Parents).
destruct(Ygi YGt(fun _=>false)YJr Decl Parents root en u setter C ltac:(destruct Source as[->|[->|[->| ->]]];reflexivity)ltac:(destruct Source as[->|[->|[->| ->]]];reflexivity)At eq_refl)as(site&x&Visit&_& [Bad|(fn&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(YaU _ _(proj1 deploy_reads_only)root en site x C ltac:(destruct Source as[->|[->|[->| ->]]];first[exact(proj2 deploy_reads_only)|vm_compute;reflexivity])Visit)as Allowed.
assert(Mark:read_mark site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];lazymatch goal with|- ?test=true=>change(negb test=false)in Allowed;now apply Bool.negb_false_iff in Allowed end. }
pose proof(Yeny root en key C ltac:(destruct Source as[->|[->|[->| ->]]];first[exact deploy_read_path|vm_compute;reflexivity])Addr site x Visit Mark)as Word.
unfold read_mark in Mark;apply orb_true_iff in Mark as[Mark|Mark].
all:unfold Yenj in Mark;destruct site;try discriminate Mark;repeat match type of Mark with context[match ?o with _=>_ end]=>destruct o;try discriminate Mark end;apply andb_true_iff in Mark as(_&Args);apply YcO2 in Args;cbn[YN]in Here;destruct Here as[->Eq];rewrite<-Eq,Args in Enter.
all:match type of Enter with context[table_arguments ?f]=>destruct(YBs x f _ _ _(YJ _ _ C _ _ Visit)Enter)as(_&holder&dst&k& (_&_&_&_&Key&_) &Arg)end;cbn[YWn]in Arg;unfold Ya in*;rewrite Key in Local;rewrite Arg in Word;injection Local as<-;now injection Word.
Qed.
Theorem Yhho {F}(root:prog 64)(s u:state 64 F):Yhhl root ->code s=Yi ->reached root s setter u ->exists field holder tab key,(field=Qhx.Ytp \/field=block_reads) /\ YEX u field holder tab key.
Proof.
intros Source C At;destruct setter_incoming_checked as(Decl&Parents).
destruct(Ygi YGt(fun _=>false)YJr Decl Parents root s u setter C ltac:(destruct Source as[->|[->|[->| ->]]];reflexivity)ltac:(destruct Source as[->|[->|[->| ->]]];reflexivity)At eq_refl)as(site&caller&Visit&_& [Bad|(fn&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(YaU _ _(proj1 deploy_set_sites_checked)root s site caller C ltac:(destruct Source as[->|[->|[->| ->]]];first[exact(proj2 deploy_set_sites_checked)|vm_compute;reflexivity])Visit)as Good.
assert(Mat:Ycv7 args=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];change(negb(Ycv7 args)=false)in Good;now apply Bool.negb_false_iff in Good. }
unfold Ycv7 in Mat;apply Bool.orb_true_iff in Mat as[Tx|Blk].
all:match goal with H:YcO0 ?f ?xs=true|- _=>rewrite(YcO2 f xs H)in Enter;destruct(YBs caller f setter ls rt(YJ _ _ C _ _ Visit)Enter)as(_&h&tab&key&Fields&_);exists f,h,tab,key;auto end.
Qed.
Example account_exists_tree_checked:Ye8 Yme(YeoZ Yhhk 7)(Yh guestFn_account_exists)=true.
Proof. vm_compute;reflexivity. Qed.
End QcDD.
Module QcDE.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QyC QcF QO1 QQA QcB QbKQ Qj5 Qas QfG Qbs QaM Qab QJ QT QaH Qfv ProtectedGlobal.
Import Qhx QSN QWM Qao QxB QlD QF5 QTe.
Import alignment.
Import words.
Import QT QJ QaM Qc7 ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import Qhf QbY Qab Qau Qfw.
Import Qbs Qa8 Qao.
Import panSem.
Import Qau Qa8 QlD QJ Q6N QT.
Import extra.
Import QT Qab QJ Qau Qi7 Qao.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Quw PlacedSites.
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
Import Qeg.
Import Classical.
Import QJ QbL Qkm QeL Qo3.
Import Qo7 QDD Qao Qow QL7 Qbb QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qas Qg7.
Import SiteTracker.
Import Qab.
Import Qit QSM QaP QaT QjN QCF QRz Qau Qv8.
Import ffi.
Import QBs Qb12 Qb14 Q8c Qc7 QaM Qiz QlD Qas QaT.
Import QdB Qau Qa8 QJ Qab QT QaP.
Import Qln.
Import pan_commonProps.
Import Qas Qfw Qit.
Import Qln.
Import Q0d.
Import QWM Qj5 QcF Qb0j Qb3e QaM.
Import ProtectedGlobal.
Import Qa6 Qmk Qrl QaP Qhl.
Import Qarr.
Import QatS QdB QBR Qbb Qh7 Qhx.
Import QaT.
Import QTe QxB QnJ Q8c QlD Qau Qa8 QbJ9 QfZ Qab QF5 QaX QIJ Qb1c Qo7 Qb1f Qb1Y Qeg.
Import QT QJ SiteTracker.
Import QFg Qi7 QeL QEw Qkm Qao QHP Qc7 Qdu QpN QbJn QDU.
Import QbK5 QbJu QbJw QbEY QbEq Qi7 QTe Qas.
Import QdL Qqo.
Import Qmk.
Import Qj4 QfR QrD QeL QpN QlD QcF Q0d Qau QaT Qa8 Q6N.
Import SiteTracker.
Import Qbb.
Import Qgb QvB.
Import QiP QfG.
Import QaCn QbL Qc7.
Import Qzk.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4.
Import ProtectedGlobal.
Import Qab QaH.
Import QfZ Qdu Qao QF5 QxB.
Import Qhx Qhf QaM QhS QT QkC QaMl QaP QWM Qaqw Qgv QJ.
Import Qo3.
Import Qa6 Qbb Qgn.
Import QXJ Qg7 QTe QlD Qh5 Qeg QmM Qhl Qgv Qj7 Qh7 Qa8 Qau.
Import Q7L Qas QaT QaP.
Import Qj5 QWM Qb0j.
Import Qao.
Import Qhx.
Import Qdu Qab QJ QfZ Qbs QcB QT ProtectedGlobal QcF.
Import QcDC Qb3q.
Open Scope N_scope.
  Example get_account_tree_checked:Ye8 Yme(YeoZ Yhhk 7)(Yh guestFn_get_account)=true.
Proof. vm_compute;reflexivity. Qed.
End QcDE.
Module QcDF.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QJ QgV QmJ.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import QG QT QQ QfG QaH QJ Qa4 QaR Qab.
Import Qao FrameIterationWork Qaj.
Import Parameters.
Import Qbq QaX Qcu Qeg.
Import SourceSemantics.
Import Q0J QQ QbCP QbCU QbCY QbCX Qgk.
Import HostMemory.
Import QbCe.
Import lemmas.
Import Qo7 QbCk Qi7 Qard Qem.
Import QeL SiteTracker.
Import QbCq Qa4 Qbn QT Qgn QfR QaM QQ Qrl Qbb.
Import ProtectedGlobal.
Import QaP.
Import alignment.
Import QeL.
Import ProtectedGlobal Qi7.
Import Ql8 Qo3 QT QJ QG QQ QaT Qab Qh7 Qhx QaX Qaj QbL Qbb.
Import extra.
Import QT QJ Qo3.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import QlD Q6N Qi7.
Import QT QJ QaM Qc7 ProtectedGlobal.
Import QQ QaX QaT QG Qaj Qhf QbY Qab Qau Qfw Qa8 Qao.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import QT QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import Qbn Qaj Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QG QKY Qhx Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import Qf2 QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qeg.
Import Classical.
Import QbL Qkm QeL Qo3.
Import Qo7 QDD Qow QL7 Qbb QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qg7.
Import SiteTracker.
Import Qit QSM Qaj QjN QCF QRz Qv8.
Import Qbs.
Import Qao QBs Qb12 Qb14 Q8c Qc7 QaM Qiz QlD Qas QaT.
Import QdB Qau Qa8 QJ Qab QQ QG QT QaP.
Import Qln.
Import pan_commonProps.
Import Qfw Qit.
Import Qln.
Import SiteTracker ProtectedGlobal.
Import Q0d.
Import Qj5 Qgn.
Import QXJ QlD.
Import Qh5 Qeg QmM Qgv Qj7 Qh7.
Import Qao.
Import Qas QqP Qb2s.
Import Qa6 Qmk Qrl QaP Qab Qhl.
Import Qarr.
Import QatS Qaj QdB QBR.
Import Qbb.
Import QTe Qg7.
Import Qa8 Qau QaT QQ QT QJ QG.
Import Ast HostMemory.
Import Qa3 Qoa.
Import QLu QIL Qadp.
Import Qg7.
Import Qau Qa8.
Import QaT.
Import Qbs.
Import QbM.
Import QaH.
Import Qaj.
Import Qgb QaM QvB QG.
Import ProtectedGlobal.
Import Qc7 QkC QdL Qmk.
Import QaR QfR Qqm QJ.
Import Qbb Qao Qa6 QT QnJ QQ Qab Q2f QPr.
Import SourceAllocation.
Import QU2.
Import QDC.
Import QRI.
Import QwY.
Import Q0J Qgk Ql8.
Import Q2f.
Import QmG QQa.
Import QZO.
Import QbF2.
Import QPa QPO Qoz Qtb QBG Qcu.
Import QU5.
Import Qkt.
Import Qa9F.
Import QE6 Qa3D.
Import QPj.
Import Qard QbCP QbCe Qrl QbDO Qo3.
Import QbDS QV5.
Import QdL Qqo.
Import QfR.
Import Q4M.
Import Qzk Qex QvO.
Import QPr.
Import QD7 QsL.
Import QaP QadP Qwi Qub Qgz QbC8.
Import QbD2 Q9c Qfs Qkj Qbz.
Import Qhz QiS Qjf Qaqq.
Import QhS Qjz QAt QjT Qhf QbY Qfw Qa3 Qoa QLu.
Import QIL.
Import Q0h.
Import FrameIterationWork.
Import QaR Qa4 QLT QCI.
Import Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import Qa6 QbZ QSV.
Import QbM Qbq QaT Qg7 QSK QyC QO1 QQA QcB QbKQ Qas QfG Qbs QaH Qfv Qhx QSN.
Import QTe QWM Qj5 QcF Qb0j Qb3e Qbb QaM.
Import ProtectedGlobal.
Import QxB QnJ Q8c QlD Qau Qa8 QbJ9 QfZ Qab QF5 QaX QIJ Qb1c Qo7 Qb1f Qb1Y Qeg.
Import QT QJ SiteTracker.
Import QFg Qi7 QeL QEw QQ Qkm Qao QHP Qf2 Qc7 QG Qdu QpN Qaj Qbn QbJn QDU.
Import QbK5 QbJu QbJw QbEY QbEq Qi7 QTe Qas QrD QeL QpN QlD Q0d Qau QaT Qa8.
Import QF5.
Import Qj5 Qb3q QcF Qb0j Qbn Qhx.
Import Qab.
Import Qao Qbb.
Import ProtectedGlobal.
Import Q6N.
Import SiteTracker QxB.
Import QiP QfG.
Import QfZ Qdu Qaj QaCn QbL Qc7 QaH.
Import Qhf QaM QhS QT QkC QaMl QaP QQ QWM Qaqw Qgv QJ QG.
Import Qao Q7L Qas QaT.
Import Qhx.
Import Qdu Qaj Qab QJ Qbn QfZ QQ QG Qbs QcB QT ProtectedGlobal QcF.
Import Qb3q.
Open Scope N_scope.
  Lemma Yhhp {F}(R:state 64 F->Prop)(RS:forall a b,mapped a ->Yx b=Yx a ->memaddrs b=memaddrs a ->be b=be a ->R a ->R b)root e0 key sh f args tail(s t:state 64 F)r:mapped s ->QJ.reached root e0(DecCall key sh f args tail)s -> (forall b ls rt,QJ.entry_call s f args b ls rt -> (forall v u z o,evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->QJ.reached root e0 tail(set_var key v(set_locals(locals s)u)) ->evaluate(tail,set_var key v(set_locals(locals s)u))=(o,z) ->YaZ o ->R z) /\ (forall ex u,evaluate(b,set_locals ls(dec_clock s))=(Some(Exception(strlit "EvmErr")ex),u) ->R u)) ->evaluate(DecCall key sh f args tail,s)=(r,t) ->YaZ r ->R t.
Proof.
intros Ms At Call E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)eqn:Tick in E;[injection E as<- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Enter:QJ.entry_call s f args b ls rt)by(exists vs;auto).
destruct(Call b ls rt Enter)as(Tail&Raised).
destruct(evaluate(b,_))as[[res|]u]eqn:B in E;[destruct res as[| | | |v|tag exn|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool eqn:Sh in E;[|injection E as<- <-;contradiction];apply andb_true_iff in Sh as(S&T);apply bool_decide_spec in S,T.
assert(AtT:QJ.reached root e0 tail(set_var key v(set_locals(locals s)u)))by(eapply QJ.reached_child;[exact At|eapply QJ.continuation_run;eassumption]).
pose proof(YI _ _ _ _ B Ms)as Mu.
destruct(evaluate(tail,_))as[o z]eqn:Z in E;injection E as<- <-.
pose proof(YI _ _ _ _ Z Mu)as Mz.
match goal with|-R ?endp=>exact(RS z endp Mz eq_refl eq_refl eq_refl(Tail v u z o B AtT Z Flow))end.
- pose proof(YI _ _ _ _ B Ms)as Mu.
injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag;match goal with|-R ?endp=>exact(RS u endp Mu eq_refl eq_refl eq_refl(Raised exn u B))end.
Qed.
Definition validate_tail:prog 64:=match Yh guestFn_validate_authorization_checks with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition Yhhq f:=bool_decide(f=strlit "get_code").
Example validate_shape:Yh guestFn_validate_authorization_checks=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "authority")]validate_tail.
Proof. reflexivity. Qed.
Example validate_tail_checked:Ye8 Yme(YeoZ Yhhq 7)validate_tail=true.
Proof. vm_compute;reflexivity. Qed.
  End QcDF.
Module QcDG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qag Qc7 Qa7 QQ Qaf QJ QG Qby.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QTe QlD QxB Qah Qay Qcg Qdh SiteTracker Qc7 QQ Qau Qas.
Open Scope N_scope.
  Lemma Yhhr input ctxt s0 k st p u bs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YeH st ->reached YeH st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs)).
Proof.
intros D start Visit Full Bs.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(base&BG&Key).
pose proof(YJ _ _(proj1 M)_ _ Visit)as C.
rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Full)),BG in Bs;injection Bs as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
rewrite(proj2(Yai _ _ Keeps _ _ _ _ C Stable Full));exact Key.
Qed.
End QcDG.
Module QcDH.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QyC QcF QO1 QQA QcB QbKQ Qj5 Qas QfG Qbs QaM Qab QJ QT QaH Qfv ProtectedGlobal.
Import Qhx QSN QWM Qao QxB QlD QF5 QTe.
Import alignment.
Import words.
Import QT QJ QaM Qc7 ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import Qhf QbY Qab Qau Qfw.
Import Qbs Qa8 Qao.
Import panSem.
Import Qau Qa8 QlD QJ Q6N QT.
Import extra.
Import QT Qab QJ Qau Qi7 Qao.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Quw PlacedSites.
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
Import Qeg.
Import Classical.
Import QJ QbL Qkm QeL Qo3.
Import Qo7 QDD Qao Qow QL7 Qbb QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qas Qg7.
Import SiteTracker.
Import Qab.
Import Qit QSM QaP QaT QjN QCF QRz Qau Qv8.
Import ffi.
Import QBs Qb12 Qb14 Q8c Qc7 QaM Qiz QlD Qas QaT.
Import QdB Qau Qa8 QJ Qab QT QaP.
Import Qln.
Import pan_commonProps.
Import Qas Qfw Qit.
Import Qln.
Import Q7C Q0d.
Import QWM Qj5 QcF Qb0j Qb3e QaM.
Import ProtectedGlobal.
Import Qa6 Qmk Qrl QaP Qhl.
Import Qarr.
Import QatS QdB QBR Qbb Qh7 Qhx.
Import QaT.
Import QTe QxB QnJ Q8c QlD Qau Qa8 QbJ9 Qab QF5 QaX QIJ Qb1c Qo7 Qb1f Qb1Y Qeg.
Import QT QJ SiteTracker.
Import QFg Qi7 QeL QEw Qkm Qao QHP Qc7 Qdu QpN QbJn QDU.
Import QbK5 QbJu QbJw QbEY QbEq Qi7 Q6N.
Import QTe Qc7 Qas.
Import QdL Qqo.
Import Qmk.
Import Qj4.
Import QrD QeL SiteTracker.
Import QpN Q0d QaT Qau Qa8 QlD Q8c QaM QfR Qzk.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QaH.
Import QhS QF5 QxB QaMl Qdu Qj5 QWM Qb0j Qhx QJ QaP QT Qab.
Import ProtectedGlobal.
Import Qao QkC QcF Q7C.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QgV QmJ.
Import QT QfG QaH QJ Qa4 QaR Qab.
Import Qao FrameIterationWork.
Import Qbq QaX Qcu Qeg.
Import Q0J QbCP QbCU QbCY QbCX Qgk.
Import HostMemory.
Import QbCe Qo7 QbCk Qard Qem.
Import SiteTracker.
Import QbCq Qa4 QfR QaM Qrl.
Import QeL.
Import ProtectedGlobal Qi7.
Import Ql8 QbL Qo3.
Import Qj5 Qa6 Qgn.
Import QXJ QTe QlD Qh5 Qeg QmM Qhl Qgv Qj7 Qh7 Qao.
Import QdB Qas Qab QaP QqP Qbb Qb2s.
Import Qg7.
Import Qa8 Qau QaT QT QJ.
Import Ast HostMemory.
Import Qa3 Qoa.
Import QLu QIL Qadp.
Import Qg7.
Import Qau Qa8.
Import QaT.
Import Qbs.
Import QbM.
Import QaH.
Import Qgb QaM QvB.
Import ProtectedGlobal.
Import Qc7 QkC QdL Qmk.
Import QaR QfR Qqm QJ.
Import Qbb Qao Qa6 QT QnJ Qab Q2f QPr.
Import SourceAllocation.
Import QU2.
Import QlD Qi7.
Import QDC.
Import QRI.
Import QwY.
Import Q0J Qgk Ql8.
Import Q2f.
Import QmG QQa.
Import QeL QZO.
Import QbF2.
Import QPa QPO Qoz Qtb QBG Qcu.
Import QU5.
Import Qkt.
Import Qa9F QE6 Qa3D.
Import QPj.
Import Qex.
Import Qard QbCP QbCe Qrl QbDO Qo3.
Import QbDS QV5.
Import Q4M.
Import QPr QnJ.
Import QD7 QsL.
Import Qbs QadP Qwi Qub Qgz QbC8.
Import QbD2 Q9c Qfs Qkj Qbz.
Import Qfv Qhz QiS Qjf Qaqq.
Import Qjz QAt QjT QaX QbY Qfw Qa8 Qa3 Qoa QLu.
Import QIL.
Import Q0h.
Import FrameIterationWork.
Import QaR Qa4 QLT QCI.
Import Qj4 QsC Qmk Qao.
Import MessageFields.
Import QG5.
Import Qab.
Import Qa6 QbZ QSV.
Import QbM Qbq QaT Qau Qg7 QSK Qbb.
Import ProtectedGlobal.
Import Q6N.
Import SiteTracker QxB.
Import QiP QfG.
Import Qdu QaCn QbL Qc7 QaH.
Import Qhf QaM QhS QT QkC QaMl QaP QWM Qaqw Qgv QJ.
Import Qao Q7L Qas QaT.
Import Qhx.
Import Qdu Qab Qbs QcB QT ProtectedGlobal QcF.
Import QsC QDL QDU QJ Q7C Qi7 QlD.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Open Scope N_scope.
Example rec_guard:Yfkn Yfkq=Cmp asm.NotEqual(Var Local(strlit "rec"))(panLang.Const(n2w 0)).
Proof. vm_compute;reflexivity. Qed.
  End QcDH.
Module QcDI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdu Qaj Qac QQ QJ QfZ Qbc QcZ QT QaV Qbn QcF QxB QUN.
Import QpN SiteTracker.
Import Base.
Import words alignment.
Import lemmas.
Import QrD Qcf QeL SiteTracker QJ.
Import QUN QaM QpN QbJd QlD QT QQ Qac Qab.
Import SourceSemantics Parameters.
Import QkC QcF QaV.
Import QbJd Qcf.
Open Scope N_scope.
Definition Yhhs(q:prog 64):bool:=Yfkh q||Yme q.
Example site_quote:Ye8 Yhhs(fun f=>arithmetic_reader 8 f)YgP=true.
Proof. vm_compute;reflexivity. Qed.
Example site_filter:List.filter Yfkh(Qcf.subs YgP)=[Y2K].
Proof. vm_compute;reflexivity. Qed.
Lemma Yhht q:List.In q(Qcf.subs YgP) ->Yfkh q=true ->q=Y2K.
Proof.
intros In0 B;assert(In1:List.In q(List.filter Yfkh(Qcf.subs YgP)))by(apply filter_In;auto).
rewrite site_filter in In1;destruct In1 as[<-|[]];reflexivity.
Qed.
  Theorem Yhhu {F}(head last:state 64 F)r(P:state 64 F->Prop)lower:mapped head ->evaluate(YgP,head)=(r,last) ->YaZ r ->lower<=clock last -> (forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t) -> (forall s o t,lreach YgP head Y2K s ->evaluate(Y2K,s)=(o,t) ->YaZ o ->lower<=clock t ->P s ->P t) ->P head ->P last.
Proof.
intros M Run Flow Cut Same Site Old.
refine(YEz YgP head P _ _ M Same _ _ site_quote r last Old Run Flow).
- intros q Ok s o t Lex Live E Out;pose proof(Yaa _ _ _ _ Lex)as At;unfold Yhhs in Ok;apply orb_true_iff in Ok as[Sel|Pure].
+pose proof(Yhht q(Qcf.lreach_sub _ _ _ _ Lex)Sel)as ->.
pose proof(YaP _ _ _ _ At)as Time;rewrite Run,E in Time;cbn[snd]in Time.
exact(Site s o t Lex E Out ltac:(lia)Live).
+pose proof(path_mapped _ _ _ _ M At)as Ms;destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
exact(Same s t Ms(YdD no_reads YhH q Pure s t o(proj1 Ms)E)D B Live).
- intros q f xs Read Here u b ls rt o t Lex Live Enter E Out;pose proof(Yaa _ _ _ _ Lex)as At.
set(call:=set_locals ls(dec_clock u))in*;pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Fund:P call)by exact(Same u call Mu eq_refl eq_refl eq_refl Live).
destruct Enter as(vs&Args&Look&Tick);rewrite(proj1 Mu)in Look.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
exact(Same call t Mu(Yb3 8 f Read _ _ _ _ Look call t o(proj1 Mu)E)D B Fund).
Qed.
End QcDI.
Module QcDJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdu QJ QN QT QcF QxB QUN.
Import QpN SiteTracker.
Import Base.
Import words alignment.
Import lemmas.
Import QU QrD Qam0 Qcf QeL SiteTracker QJ.
Import QUN QaM QbJc QpN QbJd QlD QT QN Qab.
Import SourceSemantics Parameters.
Import QkC Qav QcF.
Import QbJd Qcf QJ QaM Qav QN QT QWD Qgb QbJb.
Import alignment.
Import QaX.
Import alist.
Import extra.
Import option.
Import QN QT QU QaM QJ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7Z QWD Qa6 Qgn QfR QtJ QbL.
Import panSem.
Import SiteTracker.
Import QT QN QU QaP Qao Qex QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP Qav PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL Qo7 Qbb QpC CoreSites3.
Import list.
Import Qhf QbJc Qam0 QrD QbJd.
Open Scope N_scope.
  Fixpoint banned_closure(n:nat)(b:list funname):list funname:=match n with O=>b|S n=>let bad:=List.map fst(List.filter(fun d=>negb(YaF Yfkh(fun f=>negb(existsb(fun g=>bool_decide(f=g))b))d))(functions guestAst))in match bad with[]=>b|_=>banned_closure n(bad++b)end end.
Definition Yhhv:=banned_closure 64[strlit "set_delegation"].
Definition Yhhw(f:funname):bool:=negb(existsb(fun g=>bool_decide(f=g))Yhhv).
Example site_spine:checked_spine Yfkh Yhhw Yfki=true/\ forallb(YaF Yfkh Yhhw)(functions guestAst)=true/\ inside_mark Yfkf Yfkh YgP=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
  Lemma Yhhx {F}(head s:state 64 F):code head=Yi ->lreach YgP head Y2K s ->Ya s(strlit "authority")(n2w 0).
Proof.
intros C Site;destruct selection_shapes as(_&Names&_&Slots&Shape&_).
destruct site_spine as(Spine&Closed&Inside).
assert(Mark:Yfkh Y2K=true)by(vm_compute;reflexivity).
destruct(Y3X _ _ _ _ _ _ Inside Site Mark)as(node&t&I&Scope&Path).
assert(List.In node(List.filter Yfkf(subs YgP)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Scope)|exact I]).
rewrite Names in H;destruct H as[<-|[]].
destruct(lreach_dec _ _ _ _ _ _ _ Path)as[(Eq&_)|(v& [= <-] &Rest)].
{ rewrite Shape in Eq;discriminate Eq. }
pose proof(Ydb _ _ _ _ C Scope)as Ct.
assert(Cz:code(set_var(strlit "authority")(ValWord(n2w 0))t)=Yi)by exact Ct.
pose proof(YWj Yfkh Yhhw Closed Yfki Spine _ s Y2K Cz(Yaa _ _ _ _ Rest)Mark)as P.
pose proof(Yfka _ _ _ _ _ _ P Slots(strlit "authority")(or_introl eq_refl))as Z.
cbn[set_var set_locals locals]in Z;rewrite FLOOKUP_UPDATE in Z.
unfold Ya;rewrite Z;destruct(decide _)as[_|N];[reflexivity|exfalso;exact(N eq_refl)].
Qed.
End QcDJ.
Module QcDK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdu Qaj QQ QJ QT Qbn QcF QxB.
Import QpN SiteTracker.
Import Base.
Import words alignment.
Import lemmas.
Import QU QrD QeL SiteTracker QJ.
Import QaM QpN QbJd QlD QT QQ Qab.
Import SourceSemantics Parameters.
Import QkC QcF.
Import QbJd QJ QaM QT QWD Qgb QbJb.
Import alignment.
Import QaX.
Import alist.
Import extra.
Import option.
Import QT QU QaM QJ QQ Qaj.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7Z QWD Qa6 Qgn QfR QtJ QbL.
Import panSem.
Import SiteTracker.
Import QT QU QaP Qao Qex QaH FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qbn.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QvK Qaj QuY Qj4 Qow Qa6 QeL Qo7 Qbb QpC CoreSites3.
Import list.
Import Qhf QrD QbJd.
Import asm.
Import QQ QT QU QdL QaR Qab.
Import alignment byte.
Import SourceSemantics.
Import QT QU Qj4 QbL Qmk Qao Qa6.
Import MessageFields.
Import QG5 QQ QsC QDL QDU QJ.
Import combin.
Import Qi7.
Import QyC QcF QO1 QQA QcB QbKQ Qj5 QfG Qfv QSN QWM QxB QF5 QTe.
Import QlD Q6N.
Import Qko QkC QT QU QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import Qbn Qaj Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QvK QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi QwZ Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qeg.
Import Classical.
Import QJ QU QbL Qkm QeL Qo3.
Import Qo7 QDD Qao Qow QL7 Qbb QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qas Qg7.
Import SiteTracker.
Import Qab QQ.
Import Qit QSM Qaj QaP QaT QjN QCF QRz Qau Qv8.
Import ffi.
Import QBs Qb12 Qb15 Qb14 Qb1J Q8c Qc7 QaM Qiz QlD Qas QaT.
Import QdB Qau Qa8 QJ Qab QQ QT QU QaP.
Import Qln.
Import pan_commonProps.
Import Qfw Qit.
Import Qln.
Import Qb3e.
Import Qrl Qhl.
Import Qarr.
Import QatS QdB QBR Qbb Qh7.
Import QnJ QbJ9.
Import QaX QIJ Qb1c Qo7 Qb1f Qb1Y Qeg QFg QeL QEw Qkm QHP QpN QbJn QDU QbK5 QbJu QbJw QbEY QbEq Qi7 Q6N.
Import QTe SiteTracker Qc7 Qas.
Import QdL Qqo.
Import Qmk.
Import Qj4 Q0d QaT Qau Qa8 QlD Q8c QaM QfR QkC Qzk.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QaH.
Import QhS QF5 QxB QaMl QQ Qdu Qj5 QWM QcF Qb0j Qbn Qhx QJ QaP QU Qaj QT Qab.
Import ProtectedGlobal.
Import Qao.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QgV QmJ.
Import QT QfG QaH QJ Qa4 QaR Qab QU.
Import Qao FrameIterationWork Qaj.
Import Qbq QaX Qcu Qeg.
Import Q0J QQ QbCP QbCU QbCY QbCX Qgk.
Import HostMemory.
Import QbCe Qo7 QbCk Qard Qem.
Import SiteTracker.
Import QbCq Qa4 Qbn QfR QaM Qrl.
Import QvK QeL.
Import ProtectedGlobal Qi7.
Import Ql8 QbL Qo3.
Import Qj5 Qa6 Qgn.
Import QXJ QTe QlD Qaj Qh5 Qeg QmM Qhl Qgv Qj7 Qh7 Qao.
Import QdB Qas Qab QU QaP QqP Qbb Qb2s.
Import Qg7.
Import Qa8 Qau QaT QQ QT QJ.
Import Ast HostMemory.
Import Qa3 Qoa.
Import QLu QIL Qadp.
Import Qg7.
Import Qau Qa8.
Import QaT.
Import Qbs.
Import QbM.
Import QaH.
Import Qaj.
Import Qgb QaM QvB.
Import ProtectedGlobal.
Import Qc7 QkC QdL Qmk.
Import QaR QfR Qqm QJ.
Import Qbb QU Qao Qa6 QT QnJ QQ Qab Q2f QPr.
Import SourceAllocation.
Import QU2.
Import QDC.
Import QRI Qwf.
Import QwY.
Import Q0J Qgk Ql8.
Import MessageFields.
Import Q2f.
Import QmG QQa.
Import QeL QZO.
Import QbF2.
Import QPa QPO Qoz Qtb QBG Qcu.
Import QU5.
Import Qkt.
Import Qa9F QE6 Qa3D.
Import QPj.
Import Qex.
Import Qard QbCP QbCe Qrl QbDO Qo3.
Import QbDS QV5.
Import QG5.
Import Q4M.
Import QPr QnJ.
Import QD7 QsL.
Import Qmk Qj4 QadP Qwi Qub Qgz QbC8.
Import QbD2 Q9c Qfs Qkj Qbz.
Import Qfv Qhz QiS Qjf Qaqq.
Import Qjz QAt QjT QaX QbY Qfw Qa8 Qa3 Qoa QLu.
Import QIL.
Import Q0h.
Import FrameIterationWork.
Import QaR Qa4 QLT QCI.
Import Qa6 QbZ QSV.
Import QbM Qbq Qau Qg7 QSK Qbb Q6N.
Import SiteTracker QxB.
Import QiP QfG.
Import QaCn QbL Qc7 QaH.
Import Qhf QaM QhS QkC QaMl QaP QWM Qaqw Qgv Qao Q7L Qas QaT.
Import Qhx.
Import Qdu Qab QJ Qbn QQ Qbs QcB QU QT ProtectedGlobal QcF.
Import Qi7 Qaj QlD.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import QaB9 QvK Qaj QbJd.
Open Scope N_scope.
Example bump_read_only:Ymw(fun _=>false)Yfkk=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yhhy {F}(m:state 64 F)key:Ya m(strlit "authority")key ->eval m Yfkj=Some(ValWord(if negb(bool_decide(key=n2w 0))then n2w 1 else n2w 0)).
Proof. intros K;cbn[Yfkj eval];unfold Ya in K;rewrite K;reflexivity. Qed.
Lemma Yhhz {F}(m t:state 64 F)o:evaluate(Seq(If Yfkj Yi7 panLang.Skip)Yfkk,m)=(o,t) ->YaZ o ->exists key,Ya m(strlit "authority")key.
Proof.
intros Rest Flow;unfold Ya.
destruct(FLOOKUP(locals m)(strlit "authority"))as[[[key]|vs|nm fs]|]eqn:K;[exists key;reflexivity|..].
all:assert(V:eval m Yfkj=None)by(cbn[Yfkj eval];rewrite K;reflexivity).
all:exfalso;destruct(YdHp _ _ _ _ _ Rest)as[(r& -> &Br)|(u&Br&_)];rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite V in Br.
all:try discriminate Br.
all:injection Br as Er _;subst r;exact Flow.
Qed.
  Theorem Yhi0 {F}(s t:state 64 F)o(P:state 64 F->Prop)lower:mapped s -> (forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) -> (forall r m,evaluate(YEe,s)=(Some r,m) ->YaZ(Some r) ->lower<=clock m ->P s ->P m) -> (forall m,evaluate(YEe,s)=(None,m) ->lower<=clock m ->P s ->P m) -> (forall m key r last,evaluate(YEe,s)=(None,m) ->Ya m(strlit "authority")key ->key<>n2w 0 ->P m ->evaluate(Yi7,m)=(r,last) ->YaZ r ->lower<=clock last ->P last) ->evaluate(Y2K,s)=(o,t) ->YaZ o ->lower<=clock t ->P s ->P t.
Proof.
intros Ms Same SelAbn SelNorm Body Run Flow Cut Ps.
destruct selection_shapes as(_&_&_&_&Shape&_);rewrite Shape in Run.
destruct(YdHp _ _ _ _ _ Run)as[(r& -> &Sel)|(m&Sel&Rest)].
{ exact(SelAbn r t Sel Flow Cut Ps). }
pose proof(evaluate_clock _ _ _ _ Rest)as Cm;change(clock t<=clock m)in Cm.
pose proof(SelNorm m Sel ltac:(lia)Ps)as Pm.
pose proof(YI _ _ _ _ Sel Ms)as Mm.
destruct(Yhhz m t o Rest Flow)as(key&K).
pose proof(Yhhy m key K)as G.
destruct(YdHp _ _ _ _ _ Rest)as[(r& -> &Br)|(u&Br&Bump)].
- destruct(bool_decide(key=n2w 0))eqn:Z;cbn[negb]in G.
+rewrite(YW5 _ _ _ _ G)in Br;rewrite evaluate_eqn in Br;discriminate Br.
+rewrite(if_one _ _ _ _ G)in Br.
assert(Nz:key<>n2w 0)by(intros E;subst key;vm_compute in Z;discriminate Z).
exact(Body m key(Some r)t Sel K Nz Pm Br Flow Cut).
- pose proof(evaluate_clock _ _ _ _ Bump)as Cu;change(clock t<=clock u)in Cu.
assert(Pu:P u/\mapped u).
{ destruct(bool_decide(key=n2w 0))eqn:Z;cbn[negb]in G.
+rewrite(YW5 _ _ _ _ G)in Br;rewrite evaluate_eqn in Br;injection Br as<-;exact(conj Pm Mm).
+rewrite(if_one _ _ _ _ G)in Br.
assert(Nz:key<>n2w 0)by(intros E;subst key;vm_compute in Z;discriminate Z).
exact(conj(Body m key None u Sel K Nz Pm Br Logic.I ltac:(lia))(YI _ _ _ _ Br Mm)). }
destruct Pu as(Pu&Mu).
pose proof(Ygp(fun _=>false)ltac:(intros f Bad;discriminate Bad)Yfkk bump_read_only u t o(proj1 Mu)Bump)as Df.
destruct(evaluate_invariants _ _ _ _ Bump)as(Dm&_&Bm&_).
exact(Same u t Mu Df Dm Bm Pu).
Qed.
End QcDK.
Module QcDL.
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
Import alignment.
Import Qau Qbh Qa0 Qfw Qae QaK QaC QaT Qa8 QN QT QJ QaP QaQ Qit QdB Qbl Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaC QT Qit Qab QaK QN Qae Qad Qbh Qbl Qa0 QaQ Qln QBR Qfr QVG QeG Qg8.
Import SiteTracker ProtectedGlobal QlD QJ Qa8 Qau.
Import panLang.
Import QTe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section InsertRead.
Context {F:Type}(head u t:state 64 F) (ls:fmap mlstring(panSem.v 64)) (written second:word 64).
Context(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)(packet stop msg fence first:word 64) (owns:word 64->N->Prop).
Local Definition scan(s:state 64 F):=registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbI s msg.
Local Definition entry:=set_locals ls(dec_clock u).
Local Definition alayout(s:state 64 F)(extra:word 64->N->Prop):=YlO written second bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns s extra.
  End InsertRead.
Import QaT QVG.
  Lemma Yhi1 {F}(s t:state 64 F)bs tx msg fence first(owns P:word 64->N->Prop)hp stop:Y7 s bs tx msg fence first P ->(forall b len,owns b len ->P b len) ->Yn s hp -> (forall h old fresh warm,Yn s h ->List.Forall2(YaV s bs)(block_rows++[YaJ])old ->List.Forall2(YaV s tx)tx_rows fresh ->List.Forall2(YaV s msg)message_access_rows warm ->Ydd s h owns((old++fresh)++warm) ->forall a,YiJ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a) ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->Y7 t bs tx msg fence first P.
Proof.
intros RT Inc H Read Stop Al Span BG TG Dom Byte.
destruct(YAr s bs tx msg fence first hp P RT H)as(old&fresh&warm&Bl&Tl&Wl&G&Fr0).
apply(Fr0 t stop Stop Al Span BG TG Dom Byte).
apply(Read hp old fresh warm H Bl Tl Wl).
split;[|exact(proj2 G)].
intros r I;destruct(proj1 G r I)as(R&A);split;[exact R|intros b n0 c k O;exact(A b n0 c k(Inc b n0 O))].
Qed.
End QcDL.
Module QcDM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdu Qaj Qac QQ QG QJ Qaq QfZ Qbc QcZ QT QaV Qbn QaU QcF QxB.
Import QpN SiteTracker.
Import Base.
Import words alignment.
Import lemmas.
Import QrD QeL SiteTracker QJ.
Import QaM Qaq QpN QbJd QlD QT QQ Qac Qab.
Import SourceSemantics Parameters.
Import QG QkC QcF QaV QcCw QbJd.
Open Scope N_scope.
Definition Yhi2(q:prog 64):bool:=YbpF q||Yme q.
Example valid_body_quote:Ye8 Yhi2(fun f=>YKw f||arithmetic_reader 8 f)Yi7=true.
Proof. vm_compute;reflexivity. Qed.
  Theorem Yhi3 {F}(head last:state 64 F)r(P:state 64 F->Prop)lower:mapped head ->evaluate(Yi7,head)=(r,last) ->YaZ r ->lower<=clock last -> (forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t) -> (forall q s o t,YbpF q=true ->lreach Yi7 head q s ->evaluate(q,s)=(o,t) ->YaZ o ->lower<=clock t ->P s ->P t) -> (forall q f xs u b ls rt o t,YKw f=true ->lreach Yi7 head q u ->YN q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(o,t) ->Yah o ->lower<=clock t ->P call ->P t) ->P head ->P last.
Proof.
intros M Run Flow Cut Same Buffer Writer Old.
refine(YEz Yi7 head P _ _ M Same _ _ valid_body_quote r last Old Run Flow).
- intros q Ok s o t Lex Live E Out;pose proof(Yaa _ _ _ _ Lex)as At;unfold Yhi2 in Ok;apply orb_true_iff in Ok as[Code|Pure].
+pose proof(YaP _ _ _ _ At)as Time;rewrite Run,E in Time;cbn[snd]in Time.
exact(Buffer q s o t Code Lex E Out ltac:(lia)Live).
+pose proof(path_mapped _ _ _ _ M At)as Ms;destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
exact(Same s t Ms(YdD no_reads YhH q Pure s t o(proj1 Ms)E)D B Live).
- intros q f xs Ok Here u b ls rt o t Lex Live Enter E Out;pose proof(Yaa _ _ _ _ Lex)as At.
set(call:=set_locals ls(dec_clock u))in*;pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Fund:P call)by exact(Same u call Mu eq_refl eq_refl eq_refl Live).
apply orb_true_iff in Ok as[Write|Read].
+pose proof(YbD _ _ _ _ _ _ _ _ _ At Here Enter)as Visit;fold call in Visit.
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,E in Time;cbn[snd]in Time.
exact(Writer _ _ _ _ _ _ _ _ _ Write Lex Here Enter E Out ltac:(lia)Fund).
+destruct Enter as(vs&Args&Look&Tick);rewrite(proj1 Mu)in Look.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
exact(Same call t Mu(Yb3 8 f Read _ _ _ _ Look call t o(proj1 Mu)E)D B Fund).
Qed.
End QcDM.
Module QcDN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QJ Qaf QY QQ Qao QbLt QJi QcV Qsy QbB QU QaA QBA.
Import asm.
Import extra.
Import Q6o Q68 QbLv Qbs Qab QZ Qsy QU Qac Qad Qae.
Import Parameters.
Import QbLw.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Section UpdatesHigh.
Context {F:Type}(s:state 64 F)(P:state 64 F->Prop)(tx ptr n hash:word 64).
Local Abbreviation root:=Yjj.
Hypothesis M:mapped s.
Hypothesis Same:forall x y,mapped y ->Yj y=Yj x ->P x ->P y.
Hypothesis Heap:forall x,P x ->exists hp,Yn x hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yy.
Hypothesis Transfer:forall x y hp top,mapped x ->table_heap_frame x y hp top -> (forall k,List.In k[strlit "bal_accounts";strlit "bal_idx_accts"] ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) -> (forall a,scratchStart<=w2n a ->memory y a=memory x a) ->P x ->P y.
Hypothesis Publish:forall x y v tab desc,reached root s(Yh guestFn_jset)x ->Ya x(strlit "t")tab ->Ya x(strlit "key")hash ->Ya x(strlit "value")desc ->Yl x tx 48=Word tab ->P x ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),y) ->P y.
Hypothesis Account:forall b x y v,(b=Yh guestFn_get_account \/b=Yh guestFn_modify_state_commit) ->reached root s b x ->(forall key,Ya s(strlit "addr")key ->Ya x(strlit "addr")key) ->P x ->evaluate(b,x)=(Some(panSem.Return v),y) ->P y.
Theorem Yhi4 t ret:FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Ya s(strlit "h")hash ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")n ->evaluate(root,s)=(Some(panSem.Return ret),t) ->P s ->P t.
Proof.
intros Ts Hash Code Len Run Ps.
set(g:=If Y7w YI7 panLang.Skip).
set(q:=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]Yfr3).
change(evaluate(Seq g q,s)=(Some(panSem.Return ret),t))in Run.
assert(Exit:forall(u v:state 64 F)w,evaluate(g,u)<>(Some(panSem.Return w),v)).
{ intros u v w E;exact(no_return_sound(g,u)eq_refl _ _ E w eq_refl). }
destruct(YdA g q s t ret Exit Run)as(u&Test&Rest).
pose proof(reached_root Yjj s)as Root.
pose proof(reached_child _ _ _ _ _ _ Root(seq_left_run g q s))as Guard.
pose proof(reached_child _ _ _ _ _ _ Root(seq_right_run g q s u Test))as Next.
assert(Pu:P u).
{ destruct(Yq9 _ _ _ _ Test)as[(flag&V&NZ&Install)| ->];[|exact Ps].
assert(Site:reached root s YI7 s).
{ eapply reached_child;[exact Guard|];pose proof(branch_run Y7w YI7 panLang.Skip s flag V)as B.
destruct(bool_decide(flag=n2w 0))eqn:Is;[apply bool_decide_spec in Is;contradiction|exact B]. }
destruct(Heap s Ps)as(hp&H&Al&Max).
destruct(Yfr6 s u hp tx hash ptr n M H Max Ts Hash Code Len Install)as(x&fin&v&tab&Visit&T&K&Val&Slot&Fm&G&Ev&Back&Hi).
assert(HS:w2n Yy<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
apply(Same fin u(YI _ _ _ _ Test M)Back).
exact(Publish x fin v tab hp(reached_trans _ _ _ _ _ _ Site Visit)T K Val Slot(Transfer s x _ _ M Fm ltac:(intros k[<-|[<-|[]]];apply G;discriminate)(fun a0 A0=>Hi a0 ltac:(lia))Ps)Ev). }
assert(Address:forall key,Ya s(strlit "addr")key ->Ya u(strlit "addr")key)by(intros key K;unfold Ya;rewrite(Ymy(strlit "addr")g eq_refl _ _ _ Test I);exact K).
assert(Hu:Ya u(strlit "h")hash)by(unfold Ya;rewrite(Ymy(strlit "h")g eq_refl _ _ _ Test Logic.I);exact Hash).
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Next Rest)as(args&p&ls&sh&val&z&last&A&Look&Site&Ev&Body&E& ->).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof Look as Lookup.
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ Next),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Site with reached _ _ _ ?st=>set(en:=st)in*end.
assert(Key:forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key).
{ intros key Named;cbn[extra.OPT_MMAP eval]in A;rewrite(Address key Named)in A;injection A as<-;reflexivity. }
pose proof(Account _ en z val(or_introl eq_refl)Site Key(Same u en(path_mapped _ _ _ _ M Site)eq_refl Pu)Ev)as Pz.
lazymatch type of E with evaluate(_,?x)=_=>set(c:=x)in*end.
assert(Pc:P c)by(exact(Same z c(path_mapped _ _ _ _ M Body)eq_refl Pz)).
assert(Hc:Ya c(strlit "h")hash)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hu).
assert(Ac:forall key,Ya s(strlit "addr")key ->Ya c(strlit "addr")key)by(intros key K;unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact(Address key K)).
destruct(Heap c Pc)as(hp&Ptr&Al&Max).
destruct(Yfr4 c last hp hash ret(path_mapped _ _ _ _ M Body)Ptr Al Max Hc E)as(x&fin&v&Visit&Addr&Fresh&Frame&Keys&Exec&Back&Hi).
eapply(Same fin);[exact(YI _ _ _ _ Run M)|exact Back|].
exact(Account _ x fin v(or_intror eq_refl) (reached_trans _ _ _ _ _ _ Body Visit) (fun key K=>Addr key(Ac key K)) (Transfer c x _ _(path_mapped _ _ _ _ M Body)Frame Keys Hi Pc)Exec).
Qed.
End UpdatesHigh.
End QcDN.
Module QcDO.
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
Import QDs Qhk Qau Qa8 Qat Qae Qaa QcP QbG Qa0 Qdi QbC QaT Qbl QZ QQ QJ Qab QU QT QpS QjQ Ql5 Q6f QdB Qb2 QFO.
Import alignment.
Import QAq QaK QaC QIo QbU QJa Qln Qqv Qe3 QIz QYG Qcw Q6w Qfr Qb49 Qb8p Qb4i QcN Qd6 QeN QbKz QbL0 QbL1.
Import words alignment.
Import Qawa Qhk Qau Qa8 Qat Ql5 QdB Q6f QD2 QFO QQ QT QJ QU Qae Q0X QaK Qcw QcN.
Import Parameters.
Import Qau QoL Qa8 Qat Qae QJ QZ Qab QQ QT QU QaP Qb4i.
Import QAq QaK QaC QIo QbU QIz Q8H Qcw Qd6 QYG Qqv QbL2 QcN QbL3 QbL4 Qln Q3n QbL6 Qlt QRX Qb8q QcD5.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
  Theorem Yhi5 {F}(s t:state 64 F)(X:word 64->N->Prop)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(owns:word 64->N->Prop):let regular:=YdF(YbC bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let base:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->YxB s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns X ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->Yf1C s dst ->Yl s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcM key(record_key_size spec)x ->exists b len,owns b len/\YC b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) -> (exists hp row,Yn t hp/\Yq row=dst/\YaS t hp row) /\ YxB t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns X/\ forall b len a,owns b len ->YC b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M Init Tin Mut Supported D Fits Q Dst Key Value Run.
pose proof(proj1 Init)as Runtime.
assert(Cat:YzJ s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)).
{ exact(proj2(Y0v s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(Yed s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns _ Init))). }
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(Yf1D s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns BsO TxO FenceO M(proj1 Init)Cat Tin Supported D Fits Q Dst Key Value Run)as(FinalRuntime&Protected&WarmRead).
destruct Init as[(h&os&fs&warm&Ptr&Al&Limit&BsFit&TxFit&MF&Fst&Top&Bs&Ts&Bl&Tr&Warm&Gr&ND&Bounds) (hp&parts&records&zones&old&fresh&index&H&Dir&Block&Tx&Group&Strong&SX&IndexName&IndexWidth&IndexOrder&IndexReady&IndexApart&IndexBuf&IndexCatalog&Floor&Bound&Regions&Extra&IndexGap)].
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(OS:old=os).
{ apply(YhY s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(YhY s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/YV index b len).
assert(WithIndex:Ydd s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy&Apart);split;[exact Rdy|intros b len p bytes[O|Ix]Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I)))b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YU in*;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[O|Part];[exact(Bounds b len O)|].
destruct IndexReady as(L&W&Wide&Live);exact(YhM _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Ybq s tx _ _ spec Tx Tin)as(pre&item&post&FreshEq& ((_&Slot) &Size&_)).
set(front:=old++pre);set(peers:=front++post).
assert(ListEq:old++fresh=front++item::post)by(unfold front;rewrite FreshEq,<-app_assoc;reflexivity).
assert(Item:List.In item fresh)by(rewrite FreshEq;apply in_elt).
pose proof(proj1(proj1 Group item(in_or_app _ _ _(or_intror Item))))as RR.
assert(Rdy:YaS s hp item)by(exact(conj RR(Supported hp item H ltac:(congruence)RR))).
pose proof Unique as Unique0;rewrite map_app in Unique0;apply NoDup_app_remove_l in Unique0.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yq item<>Yq q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yq front)(map Yq post)(Yq item)Unique);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
assert(Query:forall x,YcM key(Yau item)x ->exists b len,YnU extended peers b len/\YC b len x).
{ rewrite Size;intros x W;destruct(Q x W)as(b&len&R&C);exists b,len;exact(conj(or_introl(or_introl R))C). }
assert(Fit:w2n key+Yau item<=dimword 64)by congruence.
destruct(YerY s t hp extended item peers key value directory parts records zones ret M ltac:(congruence)Key Value Query Fit Ne ExtBounds Dir Al Limit Rdy(YCd s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)as(top&arrays&P&Align&Span&FinalDir&Growth&New&GrNew&SepNew&ReadCells&Keep).
set(more:=Yw6 parts hp top)in*.
set(new:=YdP item arrays)in*.
set(freshNew:=pre++new::post).
assert(NewList:old++freshNew=front++new::post)by(unfold front,freshNew;rewrite<-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(old++freshNew) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _)I)).
pose proof(YCd t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->YC b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Bframe:YoL s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:YoL s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:YaD t top index).
{ destruct IndexReady as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yf8 s t hp top _ _ _(table_lanes index)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror Seg))Cell). }
split.
{ exists top,new;split;[exact P|split;[change(Yq item=dst);congruence|exact New]]. }
split;[split;[exact FinalRuntime|]|exact Protected].
exists top,more,records,zones,old,freshNew,index;split;[exact P|split;[exact FinalDir|split]].
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(YWq t tx _ pre item post arrays);rewrite<-FreshEq.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready&Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl(Reg b len O))R)).
*split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR].
{ exfalso;destruct Which as[OldR|(i&Off&Same)].
- assert(Peer:List.In new peers)by(unfold peers,front;apply in_or_app;left;apply in_or_app;left;exact OldR).
exact(Ne new Peer eq_refl).
- apply(Yf1E s tx fresh spec dst i Tx Unique0 Tin Mut D Off).
unfold Yl in Same|-*;rewrite(proj2 Tframe)in Same.
+change(memory s(tx+n2w i)%w=Word(Yq item))in Same;congruence.
+unfold YC;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i[8;24;40;56] /\Yl s tx i=Word(Yq r)).
{ destruct Which as[OldR|(i&Off&SlotAfter)].
- now left.
- right;exists i;split;[exact Off|]. unfold Yl in*;rewrite<-SlotAfter;symmetry;apply(proj2 Tframe);unfold YC;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yf8 s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(YDk s t ret M Run(Yag false)ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++intros b len p bytes[Prefix|[TxPart|(r&I&R)]]Part.
**exact(IndexApart b len p bytes(or_introl Prefix)Part).
**exact(IndexApart b len p bytes(or_intror(or_introl TxPart))Part).
**pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror Part)R);unfold YU in*;tauto.
++split;[exact IndexBuf|split;[exact(Y1b s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
**assert(Ext:forall b len,YcL parts records zones b len ->YcL more records zones b len).
{ intros b len((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B&T&C&K&S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
**split;[|exact IndexGap].
assert(MovePacket:YcL parts records zones packet(w2n stop-w2n packet) ->YcL more records zones packet(w2n stop-w2n packet)).
{ intros((p&size&Cover&L&R) &Sep);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep]. }
destruct Extra as((Packet&Heat) &Cov);split;[split;[now apply MovePacket|]|].
apply(YepA s t hp top directory parts records zones more records zones msg Dir Growth(proj1 Span)Dom Byte Heat);[|exact(WarmRead hp)].
intros a C;apply(Protected fence(w2n first-w2n fence)a);[exact FenceO|unfold YC in*;lia].
intros b0 l0 Piece;apply Cov;exact(YwP s t hp top directory parts more records zones Dir(fun b1 l1 P1 a1 C1=>ReadCells b1 l1 a1 P1 C1)b0 l0 Piece).
Qed.
End QcDO.
Module QcDP.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qau Qa8 QlD QJ Q6N QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qab QJ Qau Qi7.
Import alignment.
Import words.
Import QT QJ QaM Qc7 ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT Qhf QbY Qab Qau Qfw Qa8 Qao.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Quw PlacedSites.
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
Import Qeg.
Import Classical.
Import QJ QbL Qkm QeL Qo3.
Import Qo7 QDD Qow QL7 Qbb QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qas Qg7.
Import SiteTracker.
Import Qab.
Import Qit QSM QaP QaT QjN QCF QRz Qau Qv8.
Import Qbs Qao.
Import ffi.
Import QBs Qb12 Qb14 Q8c Qc7 QaM Qiz QlD Qas QaT.
Import QdB Qau Qa8 QJ Qab QT QaP.
Import Qln.
Import pan_commonProps.
Import Qas Qfw Qit.
Import Qln.
Import SiteTracker ProtectedGlobal QlD.
Import Q0d.
Import Qa6 Qmk Qrl QaP Qhl.
Import Qarr.
Import QatS QdB QBR.
Import QbMu Qbb QT QJ Qab Qh7 Qhx QaX Qa8 QaT Qau QTe.
Open Scope N_scope.
  Definition Yhi6(X:word 64->N->Prop)(hp kb:word 64)(sz:N)(b:word 64)(n:N):Prop:=band_region X 0 hp b n/\(w2n b+n<=w2n kb \/w2n kb+sz<=w2n b).
    End QcDP.
Module Q0K.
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
Import QZ.
Open Scope N_scope.
Import alignment.
Import Qas Qau Qa0 Qat Qfw Qae QaC QaT Qa8 QU QQ QT QJ QZ QaP QaE Qit QdB QbC QcB Qac Qab Qkq QIq QHR Qd6 QbU.
Import panLang.
Import Q5S QE7 Qbs.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Import QbLf Qb8p QNX Qdv QaV.
Open Scope N_scope.
Definition YZw:=Build_record_table 16 20 24 32.
Theorem Yhi7 {F}(en t:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word64->Prop)key ret:let base:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbE st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in mapped en ->Ya en(strlit "addr")key ->Yca 20 owns key -> (forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet -> (forall a,watch a ->exists b len,owns b len/\YC b len a) -> (forall a,watch a ->~(w2n log<=w2n a<w2n log+YP)) ->YbF en log ->YbX bs tx log bo arr floor -> (forall u v value tab,reached commit en jset u ->Yl u tx 16=Word tab ->reg u ->evaluate(jset,u)=(Some(panSem.Return value),v) ->lower<=clock v ->Yf1C u tab) -> (forall u v value,reached commit en clear_storage u ->reg u ->evaluate(clear_storage,u)=(Some(panSem.Return value),v) ->lower<=clock v ->reg v/\forall a,watch a ->memory v a=memory u a) ->reg en ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->reg t/\forall a,watch a ->memory t a=memory en a.
Proof.
intros base reg Map Key Q Base Room Cover Away(J&Cap)Geo Links Clear Init Run Cut.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
set(P:=fun s:state 64 F=>reg s/\forall a,watch a ->memory s a=memory en a).
refine(Y15 en t P ret Map Run _ _ _(conj Init(fun _ _=>eq_refl))).
- intros s z E(R&W);split;[exact(Ygz s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun st=>memory st a)E)(W a A)).
- intros s z Ms Data Dom Byte(R&W).
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[refine(Yhr s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl|].
intros a Wa;rewrite Mem;exact(W a Wa).
- intros b u v value Kind At Eval(R&W).
pose proof(YaP _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
destruct Kind as[->| ->].
+pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_).
destruct(Yzs en u tx Code At Ts)as(tab&arg&val&_&Slot&Tab&Key0&Value).
pose proof(YyN en u key Code Key At)as Ku.
change(Ya u(strlit "key")key)in Ku.
pose proof(YnC en u commit jset(or_introl eq_refl)Code At)as Bind.
assert(Names:YbF u log).
{ split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]. }
destruct(Yfqm u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns YZw tab key val value(path_mapped _ _ _ _ Map At)Base Names Geo ltac:(unfold tx_rows,YZw;cbn[List.In];tauto)ltac:(unfold YZw;cbn;lia)Slot ltac:(vm_compute;intuition discriminate) (Links u v value tab At Slot R Eval ltac:(lia))Q Tab Ku Value R Eval)as(Rt&Cells).
split;[exact Rt|intros a Wa;destruct(Cover a Wa)as(b&len&O&Fit);exact(eq_trans(Cells b len a O Fit(Away a Wa))(W a Wa))].
+destruct(Clear u v value At R Eval ltac:(lia))as(Rt&Cells).
exact(conj Rt(fun a Wa=>eq_trans(Cells a Wa)(W a Wa))).
Qed.
End Q0K.
Module QcDQ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QyC QcF QO1 QQA QcB QbKQ Qj5 Qas QfG Qbs QaM Qab QJ QN QT QaH Qfv ProtectedGlobal.
Import Qhx QSN QWM Qao QxB QlD QF5 QTe.
Import alignment.
Import words.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import Qhf QbY Qab Qau Qfw.
Import Qbs Qa8 Qao.
Import panSem.
Import Qau Qa8 QlD QJ Q6N QN QT.
Import extra.
Import QN QT Qab QJ Qau Qi7 Qao.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QN QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb QcV SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qey Qc7 QKY Qhx Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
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
Import Qko QcV SiteTracker Qey Qj0.
Import Qeg.
Import Classical.
Import QJ QbL Qkm QeL Qey QcV Qo3.
Import Qo7 QDD Qao Qow QL7 QN Qbb QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qas Qg7.
Import SiteTracker.
Import Qab.
Import Qit QSM QaP QaT QjN QCF QRz Qau Qv8.
Import ffi.
Import QBs Qb12 Qb14 Q8c QcV Qc7 QaM Qiz QlD Qas QaT.
Import QdB Qau Qa8 QJ Qab QN QT QaP.
Import Qln.
Import pan_commonProps.
Import Qas Qfw Qit.
Import Qln.
Import Q0d.
Import QWM Qj5 QcF Qb0j Qb3e QaM.
Import ProtectedGlobal.
Import Qa6 Qmk Qrl QaP Qhl.
Import Qarr.
Import QatS QdB QBR Qbb Qh7 Qhx.
Import QaT.
Import QTe QxB QnJ Q8c QlD Qau Qa8 QbJ9 Qab QF5 QaX QIJ Qb1c Qo7 Qb1f Qb1Y Qeg.
Import QN QT QJ SiteTracker.
Import QFg Qi7 QeL QEw Qkm Qao QHP Qey QcV Qc7 Qdu QpN QbJn QDU.
Import QbK5 QbJu QbJw QbEY QbEq Qi7 QTe Qas.
Import QdL Qqo.
Import Qmk.
Import Qj4 QfR QrD QcV QeL Qey QpN QbJd QlD QcF Q0d Qau QaT Qa8 Q6N.
Import SiteTracker.
Import Qbb.
Import Qgb QvB.
Import QiP QfG.
Import QaCn QbL Qc7.
Import Qzk.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4.
Import ProtectedGlobal.
Import Qab QaH.
Import Qdu Qao QF5 QxB.
Import Qhx Qhf QaM QhS QT QkC QaMl QaP QWM Qaqw Qgv QJ QN.
Import Qo3.
Import Qgn.
Import QXJ Qg7 QTe QlD Qh5 Qeg QmM Qhl Qgv Qj7 Qh7 Qa8 Qau.
Import Q7L Qas QaT.
Import Qj5 QWM Qb0j.
Import Qhx QcB QxB QpN QkC QcF QbJd.
Import QT QN Qao Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 QcV SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import Qdu.
Import list rich_list.
Import Qko QJ QN QT QbL QDL Qey.
Open Scope N_scope.
Example valid_body_authority_kept:keeps_local(strlit "authority")Yi7&&nobind(strlit "authority")Yi7=true.
Proof. vm_compute;reflexivity. Qed.
Example valid_body_getter_args:allcalls(strlit "account_exists")Yi7=[[Var Local(strlit "authority")]] /\ allcalls(strlit "get_pre_state_account")Yi7=[[Var Local(strlit "authority")]].
Proof. vm_compute;split;reflexivity. Qed.
Example getter_lookups:FLOOKUP Yi(strlit "account_exists")=Some([(strlit "addr",One)],(Yh guestFn_account_exists,One)) /\ FLOOKUP Yi(strlit "get_pre_state_account")=Some([(strlit "addr",One)],(Yh guestFn_get_pre_state_account,One)).
Proof. vm_compute;split;reflexivity. Qed.
  Import QbL QdB Qas Qab QaP QqP Qbb Qb2s.
Import Qg7.
Import Qa8 Qau QaT QT QJ QN.
Import Ast HostMemory.
Import Qa3 Qoa.
Import QLu QIL Qadp.
Import Qg7.
Import Qau Qa8.
Import QaT.
Import Qbs.
Import QaM QbM.
Import ProtectedGlobal QaH.
Import Qc7 QkC QdL Qmk.
Import QaR QfR Qqm QJ.
Import Qbb Qao Qa6 QN QT QnJ Qab Q2f QPr.
Import SourceAllocation.
Import QaH.
Import Qbs.
Import QU2.
Import Qhz QlD Qi7 Qo3.
Import QDC QjT QaR QRI.
Import Qbq.
Import QwY Qjf QiS Qjz.
Import Q9c Q0J Qgk Ql8 QV5.
Import SiteTracker.
Import QaP.
Import MessageFields.
Import QbM.
Import QD7 Q2f Qbz QmG QQa.
Import QaM QeL QZO.
Import QbF2.
Import QPa QPO Qoz Qtb QbL QBG Qcu QsL QU5 Qa4 Qab.
Import Qkt.
Import Qa9F QE6 Qa3D.
Import QAt.
Import QPj.
Import ProtectedGlobal.
Import FrameIterationWork Qex.
Import Qdu Qkj Qfs Qwi QN QT Qao Qa6 Qgz Qub Qbb Qa3 Qard QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QgV QmJ.
Import QfG.
Import Qcu Qeg.
Import Q0J QbCU QbCY QbCX Qgk QbCP QbCe Qo7 QbCk Qi7 Qard Qem.
Import QeL SiteTracker.
Import Qrl QbDO Qo3.
Import QbDS QV5.
Import Q4M.
Import QPr QnJ.
Import QD7 QsL.
Import Qbs QaP QadP Qwi Qub Qgz QbC8.
Import QbD2 Q9c Qfs Qkj Qbz.
Import Qfv Qhz QiS Qjf Qaqq.
Import QhS Qdu Qjz QAt QjT Qc7.
Import ProtectedGlobal.
Import QaX Qhf QbY Qfw Qa8 Qa3 Qoa QLu.
Import QIL.
Import Q0h.
Import QaH FrameIterationWork.
Import QaR Qa4 QLT QCI.
Import Qj4 QbL QsC Qmk Qao.
Import MessageFields.
Import QG5.
Import Qab.
Import Qa6 QT QaM QbZ QSV QN QJ.
Import QbM Qbq QaT Qau Qg7 QSK Qbb Q6N.
  End QcDQ.
Module QcDR.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QyC Qaq QcF QO1 QQA QcB QbKQ Qj5 Qas QfG Qbs QaM Qab QJ QG QN QT QaH Qfv QU ProtectedGlobal.
Import Qhx QSN QWM Qao QxB QlD QF5 QTe.
Import alignment.
Import words.
Import QN QT QJ QaM Qc7 QU ProtectedGlobal.
Import Parameters.
Import QaX QG Qaq.
Import SourceSemantics.
Import QaT QG.
Import lemmas.
Import QU Qhf QbY Qab Qau Qfw.
Import Qbs Qa8 Qaq Qao.
Import panSem.
Import Qau Qa8 QlD QU QJ Q6N QN QT.
Import extra.
Import QN QT Qab QJ Qau QqD Qi7 QU Qao.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QN QU QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qaq.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qey Qc7 QG QKY Qhx Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG QqD.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qey Qj0.
Import Qeg.
Import Classical.
Import QJ Qaq QU QbL Qkm QeL Qey Qo3.
Import Qo7 QDD Qao Qow QL7 QN Qbb QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qas Qg7.
Import SiteTracker.
Import Qab.
Import Qit QSM QaP QaT QjN QCF QRz Qau Qv8.
Import ffi.
Import QBs Qb12 Qb14 Q8c Qc7 QaM Qiz QlD Qas QaT.
Import QdB Qau Qa8 QJ Qab QG QN QT QU QaP.
Import Qln.
Import pan_commonProps.
Import Qas Qfw Qit.
Import Qln.
Import Q0d.
Import QWM Qj5 QcF Qb0j Qb3e QaM.
Import ProtectedGlobal.
Import Qa6 Qmk Qrl QaP Qhl.
Import Qarr.
Import QatS QdB QBR Qbb Qh7 Qhx.
Import QaT.
Import QTe QxB QnJ Q8c QlD Qau Qa8 QbJ9 Qab QF5 QaX QIJ Qb1c Qo7 Qb1f Qb1Y Qeg QqD.
Import QN QT QJ Qaq SiteTracker QU.
Import QFg Qi7 QeL QEw Qkm Qao QHP Qey Qc7 QG Qdu QpN QbJn QDU.
Import QbK5 QbJu QbJw QbEY QbEq Qi7 QTe Qas.
Import QdL Qqo.
Import Qmk.
Import Qj4 QfR QrD QeL Qey QpN QbJd QlD QcF QqD Q0d Qau QaT Qa8 Q6N.
Import SiteTracker.
Import Qbb.
Import Qgb QvB.
Import QiP QfG.
Import QaCn QbL Qc7.
Import Qzk.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4.
Import ProtectedGlobal.
Import Qab QaH.
Import Qdu Qao QF5 QxB.
Import Qhx Qhf QaM QhS QT QU QkC QaMl QaP QWM Qaqw Qgv Qaq QJ QN QG.
Import Qo3.
Import Qgn.
Import QXJ Qg7 QTe QlD Qh5 Qeg QmM Qhl Qgv Qj7 Qh7 Qa8 Qau.
Import Q7L Qas QaT.
Import Qj5 QWM Qb0j.
Import Qhx QcB QxB QpN QG QkC QcF QbJd.
Import QT QN QU Qao Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qaq.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import Qdu.
Import list rich_list.
Import Qko QDL Qey QqD QbL QdB Qas Qab QU QaP QqP Qbb Qb2s.
Import Qg7.
Import Qa8 Qau QaT Qaq QT QJ QN QG.
Import Ast HostMemory.
Import Qa3 Qoa.
Import QLu QIL Qaq Qadp.
Import Qg7.
Import Qau Qa8.
Import QaT.
Import Qbs.
Import QG QaM QbM.
Import ProtectedGlobal QaH.
Import Qc7 QkC QdL Qmk.
Import QaR QfR Qqm QJ.
Import Qbb QU Qao Qa6 QN QT QnJ Qab Q2f QPr.
Import SourceAllocation.
Import QaH.
Import Qbs.
Import QU2.
Import Qhz QlD Qi7 QqD Qo3.
Import QDC QjT QaR QRI.
Import Qbq.
Import QwY Qjf QiS Qjz.
Import Q9c Q0J Qgk Ql8 QV5.
Import SiteTracker.
Import QaP.
Import MessageFields.
Import QbM.
Import QD7 Q2f Qbz QmG QQa.
Import QaM QeL QZO.
Import QbF2.
Import QPa QG QPO Qoz Qaq Qtb QbL QBG Qcu QsL QU5 Qa4 Qab.
Import Qkt.
Import Qa9F QE6 Qa3D.
Import QAt.
Import QPj.
Import ProtectedGlobal.
Import FrameIterationWork Qex.
Import Qdu Qkj Qfs Qwi QN QT QU Qao Qa6 Qgz Qub Qbb Qa3 Qard QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QgV QmJ.
Import QfG.
Import Qcu Qeg.
Import Q0J QbCU QbCY QbCX Qgk QbCP QbCe Qo7 QbCk Qi7 Qard Qem.
Import QeL SiteTracker.
Import Qrl QbDO Qo3.
Import QbDS QV5.
Import Q4M.
Import QPr QnJ.
Import QD7 QsL.
Import Qbs QaP QadP Qwi Qub Qgz QbC8.
Import QbD2 Q9c Qfs Qkj Qbz.
Import Qfv Qhz QiS Qjf Qaqq.
Import QhS Qdu Qjz QAt QjT Qc7.
Import ProtectedGlobal.
Import QaX Qhf QbY Qfw Qa8 Qa3 Qoa QLu.
Import Qaq QIL.
Import Q0h.
Import QaH FrameIterationWork.
Import QaR Qa4 QLT QCI.
Import QU Qj4 QbL QsC Qmk Qao.
Import MessageFields.
Import QG5.
Import Qab.
Import QG Qa6 QT QaM QbZ QSV QN QJ.
Import QbM Qbq QaT Qau Qg7 QSK Qbb Q6N QcDQ Qey.
Open Scope N_scope.
Definition Yhi8(xs:list(exp 64)):bool:=match nth_error xs 0 with Some(Var Local k)=>bool_decide(k=strlit "authority")|_=>false end.
Example valid_body_mutation_args:forallb Yhi8(allcalls(strlit "set_code")Yi7)=true/\ forallb Yhi8(allcalls(strlit "increment_nonce")Yi7)=true.
Proof. vm_compute;split;reflexivity. Qed.
Import QqD.
Example mutation_lookups:FLOOKUP Yi(strlit "set_code")=Some([(strlit "addr",One);(strlit "code",One);(strlit "code_len",One)],(Yh guestFn_set_code,One)) /\ FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)).
Proof. vm_compute;split;reflexivity. Qed.
  Lemma Yhi9 {F}(hs u:state 64 F)q f xs b ls rt key:panSem.code u=Yi ->(f=strlit "set_code" \/f=strlit "increment_nonce") ->lreach Yi7 hs q u ->YN q f xs ->QJ.entry_call u f xs b ls rt ->Ya hs(strlit "authority")key ->Ya(set_locals ls(dec_clock u))(strlit "addr")key.
Proof.
intros C Which Path Here Enter Auth.
pose proof(Yjq _ _ _ _ _ valid_body_authority_kept Path)as Hu.
pose proof(Yf2 f _ _ _ _ xs Path Here)as InA.
destruct valid_body_mutation_args as(A1&A2);destruct mutation_lookups as(L1&L2).
assert(First:Yhi8 xs=true).
{ destruct Which as[->| ->];rewrite forallb_forall in A1,A2;[exact(A1 xs InA)|exact(A2 xs InA)]. }
unfold Yhi8 in First.
destruct(nth_error xs 0)as[e|]eqn:N0 in First;[|discriminate First].
destruct e;try discriminate First;destruct v;try discriminate First.
apply bool_decide_spec in First;subst.
destruct Which as[->| ->].
- destruct(Ydv u(strlit "set_code")xs b ls rt _ _ _ 0%nat(strlit "addr")(Var Local(strlit "authority"))C Enter L1 eq_refl N0)as(w&_&V&K).
cbn[eval lookup_kvar]in V;rewrite Hu in V;unfold Ya in Auth;rewrite Auth in V;injection V as<-;exact K.
- destruct(Ydv u(strlit "increment_nonce")xs b ls rt _ _ _ 0%nat(strlit "addr")(Var Local(strlit "authority"))C Enter L2 eq_refl N0)as(w&_&V&K).
cbn[eval lookup_kvar]in V;rewrite Hu in V;unfold Ya in Auth;rewrite Auth in V;injection V as<-;exact K.
Qed.
End QcDR.
Module QcDS.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD QT QU QaM QaWV QQ Qac QeR Qab Qaf QJ Qbk Qae Qbs Qak QaA Qcs Qad QN QajA.
Import Parameters.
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
Import Qa2 Qbw QaO.
Local Example nonce_copy_names:forallb(fun key=>call_global_check key(preserves_key key 5)nonce_copy) [strlit "bal_accounts";strlit "bal_idx_accts"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YhiA {F}(s t:state 64 F)ret(R Post:state 64 F->Prop):mapped s ->R s -> (forall u v,Yj v=Yj u ->R u ->R v) -> (forall u v,Yj v=Yj u ->Post u ->Post v) -> (forall en last v,reached nonce_body s getter en ->Yj en=Yj s ->(forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->R en ->evaluate(getter,en)=(Some(panSem.Return v),last) ->R last) -> (forall pre,reached nonce_body s nonce_copy_tail pre ->R pre ->exists hp,Yn pre hp/\aligned 3 hp/\w2n hp<=w2n Yy) -> (forall pre updated hp next,reached nonce_body s nonce_copy_tail pre ->R pre ->table_heap_frame pre updated hp next -> (forall key,List.In key[strlit "bal_accounts";strlit "bal_idx_accts"] ->FLOOKUP(globals updated)key=FLOOKUP(globals pre)key) -> (forall a,scratchStart<=w2n a ->memory updated a=memory pre a) ->R updated) -> (forall en last v,reached nonce_body s commit en -> (forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->R en ->evaluate(commit,en)=(Some(panSem.Return v),last) ->Post last) ->evaluate(nonce_body,s)=(Some(panSem.Return ret),t) ->Post t.
Proof.
intros Map Initial Same ReturnFrame Read Position Transfer Edit Run.
rewrite Y8v in Run.
destruct(YSa _ _ _ _ _ nonce_body s s t ret ltac:(rewrite<-Y8v;apply reached_root)Run)as(vs&body&ls&rt&value&loaded&finish&Args&Lookup&ReadAt&ReadRun&AtCopy&Tail& ->).
pose proof(Yak s _ _ _ _ _ _ _ _(proj1 Map)(proj1 nonce_callee_bindings)Lookup)as ->.
lazymatch type of Tail with evaluate(_,?pre)=_=>set(before:=pre)in*end.
assert(Arg:forall key,Ya s(strlit "addr")key ->Ya(set_locals ls(dec_clock s))(strlit "addr")key).
{ intros key LocalKey;rewrite(proj1 Map)in Lookup;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in LocalKey;rewrite LocalKey in Args;injection Args as<-.
destruct(Qbw.Yeb _ _ _ _ _ _ _ _(proj1 nonce_callee_bindings)Lookup)as(w&E&Name&_).
injection E as<-;exact Name. }
assert(Ready:R before).
{ exact(Same loaded before eq_refl(Read _ _ _ ReadAt eq_refl Arg(Same s(set_locals ls(dec_clock s))eq_refl Initial)ReadRun)). }
destruct(Position before AtCopy Ready)as(hp&Heap&Align&Cap).
destruct(YaE nonce_copy(Seq nonce_store nonce_finish)before finish ret eq_refl Tail)as(copied&Copy&Suffix).
destruct(YdbC before copied(strlit "a")hp(path_mapped _ _ _ _ Map AtCopy)Heap Align Cap Copy)as(Ptr&Fit&_&Frame&HighCopy).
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
assert(Updated:table_heap_frame before updated hp(Yab hp(n2w 56))).
{ constructor.
- exact OldPtr.
- unfold Yn;rewrite Names;exact Next.
- exact Al.
- exact Span.
- rewrite Names;exact Block.
- rewrite Names;exact Tx.
- exact(eq_trans D Domain).
- exact(eq_trans B Byte).
- intros a Below;rewrite Stable by exact Below;exact(Older a Below). }
assert(Keys:forall key,List.In key[strlit "bal_accounts";strlit "bal_idx_accts"] ->FLOOKUP(globals updated)key=FLOOKUP(globals before)key).
{ intros key In;rewrite Names;pose proof nonce_copy_names as Check;rewrite forallb_forall in Check.
exact(YbN key _(YbK key 5)nonce_copy(Check key In)before copied None(YJ _ _(proj1 Map)_ _ AtCopy)Copy). }
refine(ReturnFrame last _ _ _).
- change(Yj saved=Yj last);exact Exit.
- exact(Edit _ _ _ AtCommit CommitArg(Same updated(set_locals ls'(dec_clock updated))eq_refl(Transfer _ _ _ _ AtCopy Ready Updated Keys High))Body).
Qed.
Theorem YhiB {F}(s t:state 64 F)ret(R Post:state 64 F->Prop):mapped s ->R s -> (forall u v,Yj v=Yj u ->R u ->R v) -> (forall u v,Yj v=Yj u ->Post u ->Post v) -> (forall en last v,reached nonce_body s getter en ->(forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->R en ->evaluate(getter,en)=(Some(panSem.Return v),last) ->R last) -> (forall pre,reached nonce_body s nonce_copy_tail pre ->R pre ->exists hp,Yn pre hp/\aligned 3 hp/\w2n hp<=w2n Yy) -> (forall pre updated hp next,reached nonce_body s nonce_copy_tail pre ->R pre ->table_heap_frame pre updated hp next -> (forall key,List.In key[strlit "bal_accounts";strlit "bal_idx_accts"] ->FLOOKUP(globals updated)key=FLOOKUP(globals pre)key) -> (forall a,scratchStart<=w2n a ->memory updated a=memory pre a) ->R updated) -> (forall en last v,reached nonce_body s commit en -> (forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->R en ->evaluate(commit,en)=(Some(panSem.Return v),last) ->Post last) ->evaluate(nonce_body,s)=(Some(panSem.Return ret),t) ->Post t.
Proof.
intros Map Initial Same ReturnFrame Read Position Transfer Edit Run.
exact(YhiA s t ret R Post Map Initial Same ReturnFrame(fun en last v At _=>Read en last v At)Position Transfer Edit Run).
Qed.
End QcDS.
Module QcDT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdu QJ QT QcF QxB.
Import SourceSemantics Parameters.
Import QlD.
Import QpN SiteTracker QTe.
Import Qbb Qas Qao QcCw.
Import list.
Import pan_commonProps.
Import alignment.
Import Qau Qfw QaT Qa8 QT QJ QaP Qit QdB Qas.
Import Base.
Import words alignment.
Import QT Qit Qab Qln QBR.
Import SiteTracker ProtectedGlobal QlD QJ Qa8 Qau.
Import QTe QaT.
Import extra.
Import ffi.
Import QT QJ Qo3.
Import panSem.
Import Qau Qa8 QlD QJ Q6N QT.
Import lemmas.
Import Qab Qau Qi7.
Import QT QJ QaM Qc7 ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT Qhf QbY Qab Qau Qfw Qa8 Qao.
Import asm.
Import Qko QkC.
Import alist.
Import QT QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Quw PlacedSites.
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
Import Qeg.
Import Classical.
Import QbL Qkm Qo3.
Import Qo7 QDD Qow QL7 QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qas.
Import Qit QSM QjN QCF QRz Qv8.
Import Qbs.
Import QBs Qb12 Qb14 Qc7 Qiz.
Import Qln.
Import Q0d.
Import Qj5 Qgn.
Import QXJ.
Import QTe.
Import Qh5 Qeg QmM Qgv Qj7 Qh7.
Import Qa3 Qoa.
Import ProtectedGlobal.
Import QLu QIL Qg7 Qhx Q6N QcDL Qa6 Qmk Qhl.
Import Qarr.
Import QatS QdB QBR Qau QaT Qa8 Qb0j QaP Q8c QxB Qbb Qrl Qao.
Import QrD QeL SiteTracker QJ.
Import QaM QpN QlD QT Qab QkC QcF QcCw.
Open Scope N_scope.
Example publish_code_set_code_only:Ye8(fun _=>false)(fun f=>bool_decide(f=strlit "set_code"))YVX=true.
Proof. vm_compute;reflexivity. Qed.
Example set_code_writer_nowarm:YKw(strlit "set_code")=true.
Proof. vm_compute;reflexivity. Qed.
  End QcDT.
Module QcDU.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaU QyC QcF QO1 QQA QcB QbKQ Qj5 Qas QfG Qbs QaM Qab QJ QQ QT QaH Qfv ProtectedGlobal.
Import Qhx QSN QWM Qao QxB QlD QF5 QTe.
Import alignment.
Import words.
Import QT QJ QaM Qc7 ProtectedGlobal Qav.
Import Parameters.
Import QQ QaX.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import Qhf QbY Qab Qau Qfw.
Import Qbs Qa8 Qao.
Import panSem.
Import Qau Qa8 QlD QQ QJ QaU Qod Q6N Qav QT.
Import extra.
Import QT QQ Qab QJ Qau Qi7 Qao.
Import asm.
Import Qko QkC Qav.
Import list.
Import alist.
Import Base.
Import QT QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import QaU.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import QfP SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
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
Import Qeg Qav.
Import Classical.
Import QJ QbL Qkm QeL Qo3.
Import Qo7 QDD Qao Qow Qav QL7 Qbb QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qas Qg7.
Import SiteTracker.
Import Qab QQ.
Import Qit QSM QaP QaT QjN QCF QRz Qau Qv8.
Import ffi.
Import QBs Qav Qb12 Qb14 Q8c Qc7 QaM Qiz QlD Qas QaT.
Import QdB Qau Qa8 QJ Qab QQ QT QaP.
Import Qln.
Import pan_commonProps.
Import Qas Qfw Qit.
Import Qln.
Import Q0d.
Import QWM Qj5 QcF Qb0j Qb3e QaM.
Import ProtectedGlobal.
Import Qa6 Qmk Qrl QaP Qhl.
Import Qarr.
Import QatS QdB QBR Qbb Qh7 Qhx.
Import QaT.
Import QTe QxB QnJ Q8c QlD Qau Qa8 QbJ9 Qab QF5 QaX QIJ Qb1c Qo7 Qb1f Qb1Y Qeg.
Import QT QJ SiteTracker.
Import QFg Qi7 QeL QEw QQ Qkm Qao QHP Qc7 Qav Qdu QpN QaU QbJn QDU.
Import QbK5 QbJu QbJw QbEY QbEq Qi7 Q6N Qod QkC Qc7.
Import QdL Qqo.
Import Qmk.
Import Qj4 QfR.
Import QrD QeL SiteTracker.
Import QaM QpN Q0d Qzk Qex QvO Qa3.
Import QhS QF5 QxB QaMl Qdu QWM QcF Qb0j Qhx QfP.
Import QfG QaH Qa4 QaR.
Import FrameIterationWork.
Import Qbq Qav QaX Qcu.
Import ProtectedGlobal.
Import Qrl Qo3 QaU.
Import Qj5 Qa6 Qgn.
Import QXJ QTe QlD Qh5 Qeg QmM Qhl Qgv Qj7 Qh7 Qao.
Import QdB Qas Qab QaP QqP Qb2s.
Import QbL Qbb Qg7.
Import Qa8 Qau QaT QQ QT QJ.
Import Ast HostMemory.
Import Qa3 Qoa.
Import QLu QIL Qadp.
Import Qg7.
Import Qau Qa8.
Import QaT.
Import Qbs.
Import QbM.
Import QaH.
Import Qgb QaM QvB.
Import ProtectedGlobal.
Import Qav Qc7 QkC QdL Qmk.
Import QaR QfR Qqm QJ.
Import Qbb Qao Qa6 QT QnJ QQ Qab Q2f QPr.
Import SourceAllocation.
Import QaH.
Import Qbs.
Import QU2.
Import Qhz QlD Qi7 Qo3.
Import QDC QjT QaR QRI.
Import Qbq.
Import QwY Qjf QiS Qjz.
Import Q9c Q0J Qgk Ql8 QV5.
Import SiteTracker.
Import Qav.
Import QaP.
Import MessageFields.
Import QbM.
Import QD7 Q2f Qbz QmG QQa.
Import QaM QfP QeL QZO.
Import QbF2.
Import QPa QPO Qoz Qtb QbL QBG Qcu QsL QU5 Qa4 Qab.
Import QaU Qkt.
Import Qa9F QE6 Qa3D.
Import QAt.
Import QPj.
Import ProtectedGlobal.
Import FrameIterationWork Qex.
Import Qdu Qkj Qfs Qwi QT Qao QQ Qa6 Qgz Qub Qbb Qa3 Qard QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QgV QmJ.
Import Q0J QbCU QbCY QbCX Qgk QbCP QbCe Qo7 QbCk Qi7 Qard Qem.
Import QeL SiteTracker.
Import Qrl QbDO Qo3.
Import QbDS QV5.
Import Q4M.
Import QPr QnJ.
Import QD7 QsL.
Import QaP QadP Qwi Qub Qgz QbC8.
Import QbD2 Q9c Qfs Qkj Qbz.
Import Qfv Qhz QiS Qjf Qaqq.
Import QhS QaU Qdu Qjz QAt QjT Qc7.
Import ProtectedGlobal Qav.
Import QaX Qhf QbY Qfw Qa8 Qa3 Qoa QLu.
Import QIL.
Import Q0h.
Import QaH FrameIterationWork.
Import QaR Qa4 QLT QCI.
Import Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import Qod Qa6 QaM QbZ QSV.
Import QbM Qbq QaT Qau Qg7 QSK Qbb QlD QT QJ QQ Qao Qbs Qab.
Import Parameters.
Import Qbs Qbb.
Import ProtectedGlobal.
Import Qod Q6N.
Import SiteTracker QxB.
Import QiP QfG.
Import Qdu QaCn QbL Qc7 QaH.
Import Qhf QaM QhS Qav QT QkC QaMl QaP QQ QWM Qaqw Qgv QJ QaU.
Import Q7L QaT.
Import ProtectedGlobal.
Import Qgv QcB QHR Qbs Qas.
Import Qhx Q6N QcDL QQ QaM QaX Qo3 Qrl.
Import Qit QbL QxB QpN QkC QcF.
Import QT Qao Qex QaH FrameIterationWork QJ Qab.
Import RunInvCont.
Import SiteEm QiP Qav PlacedSites Qr0 HandlerFam3 Quw CoreSites2 QfP QaU SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import Qdu.
Import list rich_list.
Import Qko QbL QDL.
Import Qod QaU QbEn Q6N QxB Qav Qe7 QiP Qc7 QT QaM QQ Qab QJ QcDS Qbs QbLc.
Open Scope N_scope.
Lemma nonce_finish {F}(s t:state 64 F)o:mapped s ->evaluate(Yh guestFn_increment_nonce,s)=(o,t) ->Yah o ->exists ret,o=Some(panSem.Return ret).
Proof.
intros Ms Run Good;destruct o as[[| | | |rv|tag err|ev]|];try contradiction;[eauto|].
change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YcDM(strlit "EvmErr")err(Yh guestFn_increment_nonce,s)t Run)as(label&ex&v&At& -> &_).
pose proof(YaU Y8N Yfqj(proj1 nonce_avoids_evm)(Yh guestFn_increment_nonce)s(Raise(strlit "EvmErr")ex)v(proj1 Ms)(proj2 nonce_avoids_evm)At)as Bad;discriminate Bad.
Qed.
  End QcDU.
Module QcDV.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QyC QcF QO1 QQA QcB QbKQ Qj5 Qas QfG Qbs QaM Qab QJ QT QaH Qfv ProtectedGlobal.
Import Qhx QSN QWM Qao QxB QlD Qbn QF5 QTe.
Import alignment.
Import words.
Import QT QJ QaM Qc7 ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import Qhf QbY Qab Qau Qfw.
Import Qbs Qa8 Qao.
Import panSem.
Import Qau Qa8 QlD QJ Q6N QT.
Import extra.
Import QT Qab QJ Qau Qi7 Qao.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import Base.
Import QT QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qbn Quw PlacedSites.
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
Import Qeg.
Import Classical.
Import QJ QbL Qkm QeL Qo3.
Import Qo7 QDD Qao Qow QL7 Qbb QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qas Qg7.
Import SiteTracker.
Import Qab.
Import Qit QSM QaP QaT QjN QCF QRz Qau Qv8.
Import ffi.
Import QBs Qb12 Qb14 Q8c Qc7 QaM Qiz QlD Qas QaT.
Import QdB Qau Qa8 QJ Qab QT QaP.
Import Qln.
Import pan_commonProps.
Import Qas Qfw Qit.
Import Qln.
Import Q7C Q0d.
Import QWM Qj5 QcF Qb0j Qb3e QaM.
Import ProtectedGlobal.
Import Qa6 Qmk Qrl QaP Qhl.
Import Qarr.
Import QatS QdB QBR Qbb Qh7 Qhx.
Import QaT.
Import QTe QxB QnJ Q8c QlD Qau Qa8 QbJ9 Qab QF5 QaX QIJ Qb1c Qo7 Qb1f Qb1Y Qeg Qq0 QAp.
Import QT QJ SiteTracker.
Import QFg Qi7 QeL QEw Qkm Qao QHP Qc7 Qdu QpN Qbn QbJn QDU.
Import QbK5 QbJu QbJw QbEY QbEq Qi7 Q6N.
Import QTe Qc7 Qas.
Import QdL Qqo.
Import Qmk.
Import Qj4.
Import QrD QeL SiteTracker.
Import QpN Q0d QaT Qau Qa8 QlD Q8c QaM QfR Qzk.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QaH.
Import QhS QF5 QxB QaMl QAp QuM Qdu Qj5 QWM Qb0j Qbn Qhx QJ QaP QT Qab.
Import ProtectedGlobal.
Import Qao QkC QcF Q7C.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QgV QmJ.
Import QT QfG QaH QJ Qa4 QaR Qab.
Import Qao FrameIterationWork.
Import Qbq QaX Qcu Qeg.
Import Q0J QbCP QbCU QbCY QbCX Qgk.
Import HostMemory.
Import QbCe Qo7 QbCk Qard Qem.
Import SiteTracker.
Import QbCq Qa4 Qbn QfR QaM Qrl.
Import QeL.
Import ProtectedGlobal Qi7.
Import Ql8 QbL Qo3 Qq0 QAp QuM.
Import Qj5 Qa6 Qgn.
Import QXJ QTe QlD Qh5 Qeg QmM Qhl Qgv Qj7 Qh7 Qao.
Import QdB Qas Qab QaP QqP Qbb Qb2s.
Import Qg7.
Import Qa8 Qau QaT QT QJ.
Import Ast HostMemory.
Import Qa3 Qoa.
Import QLu QIL Qadp.
Import Qg7.
Import Qau Qa8.
Import QaT.
Import Qbs.
Import QbM.
Import QaH.
Import Qgb QaM QvB.
Import ProtectedGlobal.
Import Qc7 QkC QdL Qmk.
Import QaR QfR Qqm QJ.
Import Qbb Qao Qa6 QT QnJ Qab Q2f QPr.
Import SourceAllocation.
Import QU2.
Import QlD Qi7.
Import QDC.
Import QRI.
Import QwY.
Import Q0J Qgk Ql8.
Import Q2f.
Import QmG QQa.
Import QeL QZO.
Import QbF2.
Import QPa QPO Qoz Qtb QBG Qcu.
Import QU5.
Import Qkt.
Import Qa9F QE6 Qa3D.
Import QPj.
Import Qex.
Import Qard QbCP QbCe Qrl QbDO Qo3.
Import QbDS QV5.
Import Q4M.
Import QPr QnJ.
Import QD7 QsL.
Import Qbs QadP Qwi Qub Qgz QbC8.
Import QbD2 Q9c Qfs Qkj Qbz.
Import Qfv Qhz QiS Qjf Qaqq.
Import Qbn Qjz QAt QjT QaX QbY Qfw Qa8 Qa3 Qoa QLu.
Import QIL.
Import Q0h.
Import FrameIterationWork.
Import QaR Qa4 QLT QCI.
Import Qj4 QsC Qmk Qao.
Import MessageFields.
Import QG5.
Import Qab.
Import Qa6 QbZ QSV.
Import QbM Qbq QaT Qau Qg7 QSK Qq0 Qbb.
Import ProtectedGlobal.
Import Q6N.
Import SiteTracker QxB.
Import QuM QAp.
Import QiP QfG.
Import Qdu QaCn QbL Qc7 QaH.
Import Qhf QaM QhS QT QkC QaMl QaP QWM Qaqw Qgv QJ.
Import Qao Q7L Qas QaT.
Import Qhx.
Import Qdu Qab Qbn Qbs QcB QT ProtectedGlobal QAp QcF.
Import QsC QDL QDU QJ Q7C Qi7 QlD.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import QAp Qq0 QbIU.
Open Scope N_scope.
  Lemma YhiC {F} g b(s t:state 64 F)o:evaluate(If g b panLang.Skip,s)=(o,t) ->YaZ o -> (o=None/\t=s) \/exists w,eval s g=Some(ValWord w) /\w<>n2w 0/\lchild(If g b panLang.Skip)s b s/\evaluate(b,s)=(o,t).
Proof.
intros E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]|vs|nm fs]|]eqn:V.
2-4:injection E as<- _;contradiction Flow.
match type of E with context[negb ?c]=>destruct c eqn:Z end;cbn[negb]in E.
- left;rewrite evaluate_eqn in E;injection E as<- <-;split;reflexivity.
- right;exists w;split;[reflexivity|split;[intros ->;vm_compute in Z;discriminate Z|split;[|exact E]]].
pose proof(l_branch g b panLang.Skip s w V)as Br;rewrite Z in Br;exact Br.
Qed.
Lemma warm_safe {F}:@YEo F YR7.
Proof.
unfold YR7;apply QAp.YbOD;apply(Qq0.YkF 12).
vm_compute;reflexivity.
Qed.
  End QcDV.
Module QcDW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdu QJ QT QcF QxB.
Import SourceSemantics Parameters.
Import QbJC QlD.
Import QpN SiteTracker QTe.
Import Qbb Qas Qao QcCw.
Import list.
Import pan_commonProps.
Import alignment.
Import Qau Qfw QaT Qa8 QT QJ QaP Qit QdB Qas.
Import Base.
Import words alignment.
Import QT Qit Qab Qln QBR.
Import SiteTracker ProtectedGlobal QlD QJ Qa8 Qau.
Import QTe QaT.
Import extra.
Import ffi.
Import QT QJ Qo3.
Import panSem.
Import Qau Qa8 QlD QJ Q6N QT.
Import lemmas.
Import Qab Qau Qi7.
Import QT QJ QaM Qc7 ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT Qhf QbY Qab Qau Qfw Qa8 Qao.
Import asm.
Import Qko QkC.
Import alist.
Import QT QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qey Qc7 QKY Qhx Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY Qa8 QLx QqP QKW.
Import panProps.
Import finite_map alist.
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
Import Qko SiteTracker Qey Qj0.
Import Qeg.
Import Classical.
Import QbL Qo3.
Import QDD Qow QL7 QCO.
Import Qw6 Qmx FirstDirectRows.
Import Qit QSM QjN QCF QRz Qv8.
Import QBs Qb12 Qb14 Qiz.
Import Qln.
Import Q0d.
Import Qgn.
Import QXJ.
Import Qh5 QmM Qgv Qj7.
Import Qa3 Qoa.
Import QLu QIL Qg7 Q6N QcDL Qa6 Qmk Qhl.
Import Qarr.
Import QatS QdB QBR QaP Qrl.
Import QrD QkC QcCw QbJd.
Import QyC QO1 QQA QcB QbKQ Qas QfG Qbs QaH Qfv QSN.
Import QWM Qj5 QcF Qb0j Qb3e Qbb QaM.
Import ProtectedGlobal.
Import Qh7 Qhx.
Import QaT.
Import QTe QxB QnJ Q8c QlD Qau Qa8 QbJ9 QbJC Qab Qv5 QF5 QaX QIJ Qb1c Qo7 Qb1f Qb1Y Qeg.
Import QT QJ SiteTracker.
Import QFg Qi7 QeL QEw Qkm Qao QHP Qey Qc7 Qdu QpN QbJn QDU.
Import QbK5 QbJu QbJw QbEY QbEq Qi7 Q6N QkC.
Import QTe SiteTracker Qc7.
Import Qey.
Import QdL Qqo.
Import Qmk.
Import Qj4 QfR Q0d Qzk Qex QvO Qa6 Qa3.
Import QhS QF5 QxB QaMl Qdu Qj5 QWM Qv5 QcF Qb0j Qhx.
Import QlD QfG QaH Qa4 QaR.
Import Qao FrameIterationWork.
Import Qbq QaX Qcu Qeg.
Import ProtectedGlobal.
Import Qrl QdB Qas Qab QaP QqP Qb2s.
Import QbL Qbb Qg7.
Import Qa8 Qau QaT QT QJ.
Import Ast HostMemory.
Import Qadp.
Import Qg7.
Import Qau Qa8.
Import QaT.
Import Qbs.
Import QbM.
Import QaH.
Import Qgb QaM QvB.
Import ProtectedGlobal.
Import Qc7 QkC QdL Qmk.
Import QaR QfR Qqm QJ.
Import Qbb Qao Qa6 QT QnJ Qab Q2f QPr.
Import SourceAllocation.
Import QaH.
Import Qbs.
Import QU2.
Import Qhz QlD Qi7 Qo3.
Import QDC QjT QaR QRI.
Import Qbq.
Import QwY Qjf QiS Qjz.
Import Qos.
Import Q9c Q0J Qgk Ql8 QV5.
Import SiteTracker.
Import QaP.
Import MessageFields.
Import QbM.
Import QD7 Q2f Qbz QmG QQa.
Import QaM QeL QZO.
Import QbF2.
Import QPa QPO Qoz Qtb QbL QBG Qcu QsL QU5 Qa4 Qab.
Import Qkt.
Import Qa9F QE6 Qa3D.
Import QAt.
Import QPj.
Import ProtectedGlobal.
Import FrameIterationWork Qex.
Import Qdu Qkj Qfs Qwi QT Qao Qa6 Qgz Qub Qbb Qa3 Qard QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QgV QmJ.
Import Q0J QbCU QbCY QbCX Qgk QbCP QbCe Qo7 QbCk Qi7 Qard Qem.
Import QeL SiteTracker.
Import Qrl QbDO Qo3.
Import QbDS QV5.
Import Q4M.
Import QPr QnJ.
Import QD7 QsL.
Import QaP QadP Qwi Qub Qgz QbC8.
Import QbD2 Q9c Qfs Qkj Qbz.
Import Qfv Qhz QiS Qjf Qaqq.
Import QhS Qdu Qjz QAt QjT Qc7.
Import ProtectedGlobal.
Import QaX Qhf QbY Qfw Qa8 Qa3 Qoa QLu.
Import QIL.
Import Q0h.
Import QaH FrameIterationWork.
Import QaR Qa4 QLT QCI.
Import Qj4 QbL QsC Qmk.
Import MessageFields.
Import QG5.
Import Qa6 QaM QbZ QSV.
Import QbM Qbq QbA6 Qos QaT Qau Qg7 QSK Qbb QlD QT QJ Qao Qbs Qab.
Import Parameters.
Import Qbs Qbb.
Import ProtectedGlobal.
Import Q6N.
Import SiteTracker QxB.
Import Qv5.
Import QiP QfG.
Import Qdu QaCn QbL Qc7 QaH.
Import Qhf QaM QhS QT QkC QaMl QaP QWM Qaqw Qgv QJ.
Import Q7L QaT.
Import Qhx.
Import ProtectedGlobal QcF.
Import Qgv QcB QHR Qbs Qas QcDL QaM QaX Qo3 Qrl.
Import Qit QbL.
Import QT Qao Qex QaH FrameIterationWork QJ Qab.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3.
Import Qdu.
Import list rich_list.
Import Qko QbL QDL.
Import Q6N QxB Qe7 QiP Qc7 QT QaM Qab QJ Qbs.
Import QbJC Qey.
Open Scope N_scope.
Lemma YhiD f:YKw f=true ->f=strlit "recover_authority" \/f=strlit "validate_authorization_checks" \/f=strlit "account_exists" \/f=strlit "charge_state_gas" \/f=strlit "charge_gas" \/f=strlit "htab_set" \/f=strlit "get_pre_state_account" \/f=strlit "get_code" \/f=strlit "set_code" \/f=strlit "increment_nonce".
Proof.
intros W;unfold YKw,YfjK in W;apply andb_true_iff in W as(A&B).
cbn[map existsb]in A;repeat rewrite Bool.orb_true_iff in A;repeat rewrite bool_decide_spec in A.
destruct A as[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|E]]]]]]]]]]];[left;exact E|exfalso;subst f;vm_compute in B;discriminate B|do 1 right;left;exact E|do 2 right;left;exact E|do 3 right;left;exact E|do 4 right;left;exact E|do 5 right;left;exact E|do 6 right;left;exact E|do 7 right;left;exact E|do 8 right;left;exact E|do 9 right;exact E|discriminate E].
Qed.
Example no_selection_calls_in_body:allcalls(strlit "recover_authority")Yi7=[] /\allcalls(strlit "validate_authorization_checks")Yi7=[].
Proof. vm_compute;split;reflexivity. Qed.
Example fee_entries:Yp3(strlit "charge_gas")=true/\Yp3(strlit "charge_state_gas")=true.
Proof. vm_compute;split;reflexivity. Qed.
  End QcDW.
Module QcDX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdu QQ QJ QT QcF QxB QU.
Import QpN SiteTracker.
Import Q7H Q7C QbJd Qau.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import alignment.
Import Qau QbO Qat Qfw QaT Qa8 QU QQ QT QJ QaP Qit QdB Qas.
Import Base.
Import words alignment.
Import Qit Qln QBR.
Import Q7C SiteTracker ProtectedGlobal QlD Qa8 Qau.
Import QT QJ QQ QaT Qab QU Qat Qh7 Qhx.
Import lemmas.
Import Parameters.
Import QaX Qat Qa8 Qau QaT.
Import QrD QeL SiteTracker.
Import QpN QbJd QlD Qat QkC QcF QaM.
Import ProtectedGlobal QU Qab QQ.
Import QT QJ QWO QTe QbO Q7C Q7H.
Open Scope N_scope.
  Lemma YhiE {F}(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop) (s chosen:state 64 F)key:mapped s ->YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s(fun _ _=>False) ->Ya s(strlit "authority")(n2w 0) ->evaluate(YEe,s)=(None,chosen) ->Ya chosen(strlit "authority")key ->key<>n2w 0 ->YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s(fun b len=>b=key/\len=24).
Proof.
intros M Lay Zero Run K NZ.
destruct(Yfku s chosen key M Zero Run K NZ)as(ls&z&_&_&Recover&_).
pose proof Lay as(hp&a&b&X&Ptr&A&Cap&_).
assert(Nonzero:ValWord key<>ValWord(n2w 0))by(intros Eq;injection Eq as Eq;contradiction).
destruct(YfWI(set_locals ls(dec_clock s))z hp _ M Ptr A Cap Recover Nonzero)as(Eq&_);injection Eq as Eq;subst key.
apply(Yfov written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s hp Lay).
intros hp' row H' R _ b0 len Seg.
rewrite(YmJ s hp' hp H' Ptr)in R.
destruct(Ydo s hp row b0 len R Seg)as(_&Le).
unfold YU;right;exact Le.
Qed.
End QcDX.
Module QcDY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QaH Qag Qjv QJ QT Qfv QbL QaX QlD QDX Qas Qbs QaT.
Import panSem.
Import QaT Qau Qbs Qab.
Import finite_map alist.
Import QT QJ QaH.
Import asm.
Import QhS QaM QaX Qa3 Qa6 Qbb QbL.
Import Parameters.
Import lemmas.
Import Qag QIy QDX Qjv.
Open Scope N_scope.
  Example journal_alloc_key:YdML(strlit "journal").
Proof. unfold YdML;vm_compute;reflexivity. Qed.
Example opening_journal_table:List.forallb(entry_ok(strlit "journal")Yd21)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example opening_journal_check:keeps_key(strlit "journal")Yd21(Yh guestFn_frame_open)=true.
Proof. vm_compute;reflexivity. Qed.
End QcDY.
