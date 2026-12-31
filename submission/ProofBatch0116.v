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
Import Qbf QbaH QbmZ Qah QaW Qb0 Qaj QnA QC9 QbcE QY8 Qbyf Qfk Qbbt Qyx Q7r QbcD QbcS Qbna QbmU QC8 QFh Qat QT QU Qfb QbZ Qan Qao QaE QQ Qa9 QYh Qac Qai QJ Qab QY QaQ QN QG Qa6 Qc2V Qc1w Qbmx QLm QcBZ QcAf Qc9y Qc3h QcAL Qay.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Theorem YheA head region tab ws input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let C:=Yfy o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_is_account_alive)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->YeN ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yal bs tx ->Ya en(strlit "addr")target ->aligned 3 target ->let Held:=fun st:state 64 HostMemory.HostMemory=>exists owns,YZ st bs tx msg fence first owns/\owns target 24 in 88<=w2n ws ->w2n ws+40<=w2n bs ->Ya5 start ws ->Held en ->C en ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->Yf7 head bs tab ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf en ->band_state head bs tx msg fence first region tab log buf z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held Low End Work(owns&R&Own)Live Run Outer KeyGap LogBuf EndBuf Prior.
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
pose proof(optional_band input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first head region tab buf D(reached_trans _ _ _ _ _ _ Sys At)U P B ltac:(lia)Sponge target(or_intror(conj Tk Bk))eq_refl(proj1 Ix)Outer KeyGap LogBuf EndBuf(band_state_frame head en x bs tx msg fence first region tab log buf eq_refl Prior))as Keep.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YI _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdA _(Yb2 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
refine(YhcW head y _ bs tx msg fence first region tab log buf Outer(proj2 Order)EndBuf _ Keep).
refine(conj(f_equal snd Data)(conj Dom(conj Byte _)));intros;exact(f_equal(fun mem=>mem _) (f_equal fst Data:memory last=memory u)).
Qed.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Context(head:S)(region:word 64->N->Prop)(tab:word 64).
Definition YheB(start:S)kb(post last:S)ev rec ca o:Prop:=exists v final,reached after_sender post YUQ v/\Ya v(strlit "contract_address")ca/\ Live ev rec(ev+n2w 112)%w v/\ (storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb/\band_state head bs tx msg fence first region tab log buf v) /\ (forall q,w2n rec<=w2n q ->memory v q=memory post q) /\ (exists owns,YZ v bs tx msg fence first owns/\owns ca 24) /\ evaluate(YUQ,v)=(o,final) /\Yl last=Yl final.
Theorem YheC input ctxt s0 k sys lower kb post last ev rec ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys after_sender post ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->aligned 3 ca -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->Yf7 head bs tab ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->Yhe8 s bs pl rows n bo arr tx log buf address msg fence first lo head region tab start kb post last ev rec ca o ->YheB start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow Outer KeyGap LogBuf EndBuf(u&w&fin&_&_&_&At&Key&L& (LayoutX&Res) &_&High& (owns&R&Own) &Run&Exit).
destruct(YgY4 w fin o ca(path_mapped _ _ _ _ M At)Key Flow Run)as(ls&z&val&final&Visit&Addr&Read&Tail&Arg&Eval&End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "alive")val(set_locals(locals w)z)).
destruct(YkJ s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:YeN ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa6.Ydy in E;change(dimword 64)with 18446744073709551616 in*;lia. }
pose proof(Ylz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(YgYP input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al(ex_intro _ owns(conj(YhI w en bs tx msg fence first owns eq_refl R)Own))Le Read)as((more&Rz&Oz) &Lz&Keep).
exists v,final;refine(conj(reached_trans _ _ _ _ _ _ At Tail)(conj Arg(conj _(conj _(conj _(conj _(conj Eval(eq_trans Exit End)))))))).
- exact(Ylz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ z v Fr Gap Cls Before After eq_refl eq_refl eq_refl Lz).
- destruct LayoutX as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Ylq w ws bs item(proj1 Cx)Placed)as(Low&Top).
pose proof Layout as(w0&q&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof L as((_& ((_&C) &_) &_) &_).
destruct(live_cache_unique w ws item w0 q(proj1 Cx)(proj1(C w0 q kb Cache)))as(-> & ->).
assert(Band:Yr1 en z ws bs).
{ exact(Ygxo ws input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al Low Top Work(ex_intro _ owns(conj(YhI w en bs tx msg fence first owns eq_refl R)Own))Le Read). }
split.
2:{ refine(band_state_frame head z v bs tx msg fence first region tab log buf eq_refl _).
exact(YheA head region tab ws input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al Low Top Work(ex_intro _ owns(conj(YhI w en bs tx msg fence first owns eq_refl R)Own))Le Read Outer KeyGap LogBuf EndBuf(band_state_frame head w en bs tx msg fence first region tab log buf eq_refl Res)). }
change(storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb).
pose proof(Ylz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ z v Fr Gap Cls Before After eq_refl eq_refl eq_refl Lz)as((_& ((Rv&Cv) &_) &_) &_).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cv ws item kb Cache)(conj Gap0(Rv rows0 Alive))))))).
apply(Yhn w v ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
intros q0 Low0 High0;exact(Band q0 ltac:(lia)High0).
- intros q Q;exact(eq_trans(Keep q Q)(High q(N.le_trans _ _ _(YcS s ev rec St)Q))).
- exists more;exact(conj(YhI z v bs tx msg fence first more eq_refl Rz)Oz).
Qed.
End Loss.
End QcBa.
Module QcBb.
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
Import QbcU QHE QY8 Qbyg QJb Qbbv Q7r Qbmx QLm QC8 Qat QZ QU Qao Q6L QaE QQ Qac QJ Qab QY QaQ QN Qc2W Qbyh Qc1w Qc9y Qc3h QcB1 Qay QcBa.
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
Definition YheD(start:S)kb(post last:S)ev rec ca o:Prop:=exists v final,reached after_sender post YG7 v/\Ya v(strlit "contract_address")ca/\ Live ev rec(ev+n2w 112)%w v/\(storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb/\band_state head bs tx msg fence first region tab log buf v) /\ (forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj v ev i=Yj post ev i) /\ (exists owns,YZ v bs tx msg fence first owns/\owns ca 24) /\ evaluate(YG7,v)=(o,final) /\Yl last=Yl final.
Theorem YheE start kb post last ev rec ca o:mapped post ->YH ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->Yf7 head bs tab ->w2n(YD bs)+64<=w2n tx ->w2n buf<=w2n tx ->YheB s bs pl rows n bo arr tx log buf address msg fence first lo head region tab start kb post last ev rec ca o -> (exists v,Live ev rec(ev+n2w 112)%w v/\(storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb/\band_state head bs tx msg fence first region tab log buf v) /\(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj v ev i=Yj post ev i) /\YwK ev rec v last/\refund_path v last) \/YheD start kb post last ev rec ca o.
Proof.
intros M Fr Gap Before After F Outer Order EndBuf(v&final&At&Key&L&Lv&High& (owns&R&Own) &Run&Exit).
pose proof(proj1(proj2(proj1(proj1 L))))as St.
assert(Self:gas_step v v ev)by(repeat split;intros;reflexivity).
destruct(YgYf ev v v final o(path_mapped _ _ _ _ M At)(proj1(proj1 St)) (reached_root _ _)Self(fun _ _=>eq_refl)F Run)as[(G&D&B&W)|(u&stop&Site&Move&Loc&Tail&End)].
- left;exists v.
destruct(YSx post v v ev rec Fr Gap High Self)as(Rec&Fields).
refine(conj L(conj Lv(conj Rec(conj Fields _)))).
assert(Back:YwK ev rec v final).
{ refine(YgWn ev rec Fr Gap v final G D B _ St).
intros a Away;apply W;intros i I;apply Away;cbn[Ykb List.In]in*;tauto. }
split;[|exact(refund_trans v final last(YhIW v final ev Fr(conj G(conj D(conj B W))))(YC1 final last Exit))].
exact(Yxp ev rec v final last Back(YKZ ev rec final last Exit(proj1(proj1 Back)))).
- right;exists u,stop.
destruct(YgYT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec v u Fr Gap Before After Move L)as(Lu&_&Hold).
destruct(YSx post v u ev rec Fr Gap High Move)as(Rec&Fields).
pose proof(Y0a start v u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(YhIW v u ev Fr Move) (proj1 Lv))as StoredU.
pose proof(YhdR head v u bs tx msg fence first region tab log buf Outer Order EndBuf(YhIW v u ev Fr Move) (proj2 Lv))as Held.
refine(conj(reached_trans _ _ _ _ _ _ At Site)(conj _(conj Lu(conj(conj StoredU Held)(conj Rec(conj Fields(conj _(conj Tail(eq_trans Exit End))))))))).
+unfold Ya;rewrite Loc by(left;reflexivity);exact Key.
+exists owns;exact(conj(Hold owns R)Own).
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
Import alignment.
Import QbaH Qfk Qyx QbcZ QbmZ QFh Qah QaW Qaj Qfn QC9 QbcU QHE QY8 Qbyh Qbyi Qbcb Qbbt Q7r QbcD QC8 QbWV Qat QZ QT QU QkL QbZ Qan Qao QaE QQ Qa9 QYh Qac Qai QJ Qab QY QaQ QN QG Qa6 Qc2X Qc9y Qc3h QcB1 Qay QcBb QcA3 Qc9z Qc9w.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Definition deploy_checks:=match Yh guestFn_account_deployable with|DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Local Lemma deploy_entry:Yh guestFn_account_deployable=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.
Theorem YheF head region tab input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let C:=Yfy o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_account_deployable)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->YeN ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yal bs tx ->Ya en(strlit "addr")target ->aligned 3 target ->let Held:=fun st:state 64 HostMemory.HostMemory=>exists owns,YZ st bs tx msg fence first owns/\owns target 24 in storage_layout start en bs pl rows n bo arr tx log buf address msg fence first lo kb ->Held en ->C en ->evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->Yf7 head bs tab ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf en ->exists x last,reached(Yh guestFn_account_deployable)en deploy_checks x/\Ya x(strlit "addr")target/\ Held x/\C x/\(storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb/\band_state head bs tx msg fence first region tab log buf x) /\(forall q,w2n rec<=w2n q ->memory x q=memory en q) /\ evaluate(deploy_checks,x)=(Some(panSem.Return ret),last) /\Yl z=Yl last.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Fr Fit Clear Layout Order Addr Al Held Stored(owns&R&Own)Live Run Outer KeyGap LogBuf EndBuf Prior.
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
destruct(YgYr input ctxt s0 k sys e mid value lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target D Sys(reached_trans _ _ _ _ _ _ Visit ReadSite)U P Time Sponge Before After Fr Fit Clear Layout Order eq_refl Al(ex_intro _ owns(conj(YhI en e bs tx msg fence first owns eq_refl R)Own))Le Get)as((more&Rm&Om) &Lm&High).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
exists x,last;refine(conj Post(conj _(conj _(conj _(conj _(conj High(conj Tail Frame))))))).
- unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr.
- exists more;exact(conj(YhI mid x bs tx msg fence first more eq_refl Rm)Om).
- exact(Move mid x eq_refl eq_refl eq_refl Lm).
- destruct Stored as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Ylq en ws bs item(proj1 Cx)Placed)as(Low&Top).
pose proof Le as((_&_& ((Ix&_) &_) &_) &_).
destruct(YWf e bs tx msg fence first target(ex_intro _ owns(conj(YhI en e bs tx msg fence first owns eq_refl R)Own))Al(proj2(proj2 Ix)))as(Tk&Bk).
pose proof(reached_trans _ _ _ _ _ _ Visit ReadSite)as At.
pose proof(YaP _ _ _ _ At)as T;rewrite Get in T;cbn[snd]in T.
split.
2:{ destruct(band_state_frame head en e bs tx msg fence first region tab log buf eq_refl Prior)as(Re&Old).
destruct(Yhc1 input ctxt s0 k e mid value lower tab buf log region bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys At)U P Get(N.le_trans _ _ _ Time T) (proj1 Ix)Sponge target Tk Bk eq_refl Re(YyG _ _ _ _ _ _ Outer Old)KeyGap LogBuf EndBuf)as(Rmid&Band).
exact(band_state_frame head mid x bs tx msg fence first region tab log buf eq_refl(conj Rmid(YIg _ _ _ _ _ _ _ Old Band))). }
pose proof Layout as(w0&q&rows0&_&_&_&_&Cache&Gap0&Alive).
pose proof Live as((_& ((_&Src) &_) &_) &_).
destruct(live_cache_unique en ws item w0 q(proj1 Cx)(proj1(Src w0 q kb Cache)))as(-> & ->).
pose proof(Move mid x eq_refl eq_refl eq_refl Lm)as((_& ((Rv&Cv) &_) &_) &_).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(Cv ws item kb Cache)(conj Gap0(Rv rows0 Alive))))))).
apply(Yhn en x ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
pose proof(YgvX input ctxt s0 k lower sys e mid ws bs pl rows n bo arr tx log builder msg fence first target value D M0 Sys At U P Low Top(proj1 Ix)Work Sponge Tk Bk eq_refl Get(N.le_trans _ _ _ Time T))as Band.
intros q0 Low0 High0;exact(Band q0 ltac:(lia)High0).
Qed.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Context(head:S)(region:word 64->N->Prop)(tab:word 64).
Definition YheG(start:S)kb(post last:S)ev rec ca o:Prop:=exists x exit z v final,reached after_sender post deploy_checks x/\Ya x(strlit "addr")ca/\ Live ev rec(ev+n2w 112)%w x/\(storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb/\band_state head bs tx msg fence first region tab log buf x) /\ (forall q,w2n rec<=w2n q<w2n ev ->memory x q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj x ev i=Yj post ev i) /\ (exists owns,YZ x bs tx msg fence first owns/\owns ca 24) /\ evaluate(deploy_checks,x)=(Some(panSem.Return v),exit) /\ Yl z=Yl exit/\reached after_sender post gc_t2 z/\ Ya z(strlit "contract_address")ca/\FLOOKUP(locals z)(strlit "deployable")=Some v/\ evaluate(gc_t2,z)=(o,final) /\Yl last=Yl final.
Theorem YheH input ctxt s0 k sys lower kb post last ev rec ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys after_sender post ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->aligned 3 ca -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->Yf7 head bs tab ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->YheD s bs pl rows n bo arr tx log buf address msg fence first lo head region tab start kb post last ev rec ca o ->YheG start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Order Before After Layout M Fr Gap St Al Flow Outer KeyGap LogBuf EndBuf(w&fin&At&Key&L& (Stored&Res) &Rec&Fields& (owns&R&Own) &Run&Exit).
destruct(YgYu w fin o ca(path_mapped _ _ _ _ M At)Key Flow Run)as(ls&z&val&final&Visit&Addr&Read&Tail&Arg&Eval&End).
set(en:=set_locals ls(dec_clock w)).
set(v:=set_var(strlit "deployable")val(set_locals(locals w)z)).
destruct(YkJ s ev rec 112 Fr Gap St eq_refl)as(K&_&Unt&Lev&_).
assert(Cls:YeN ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro E;apply Qa6.Ydy in E;change(dimword 64)with 18446744073709551616 in*;lia. }
pose proof(Ylz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ w en Fr Gap Cls Before After eq_refl eq_refl eq_refl L)as Le.
destruct(YheF head region tab input ctxt s0 k sys en z val lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo ca D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit))U P Time Floor Before After Fr Gap Cls Layout Order Addr Al(QbWV.YjF start w en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Stored) (ex_intro _ owns(conj(YhI w en bs tx msg fence first owns eq_refl R)Own))Le Read Outer KeyGap LogBuf EndBuf(band_state_frame head w en bs tx msg fence first region tab log buf eq_refl Res))as(x&exit&SiteX&KeyX&Held&Lx& (Sx&Rx0) &Keep&Rest&Done).
pose proof(conj Sx Rx0)as StoredX.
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
End QcBc.
Module QcBd.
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
Import Qjn Qbcd Qbcl Qbck Qm0 QaW QnN QkG QC9 QbcU QHE QY8 QbaH Qbyj Qbci Qfk Qbbt Qyx Q7r QbcD Qbcm QbmU QC8 Qbcp QFh Qat QZ QT QU QkL QbZ Qan Qao QaE QQ QYh Qac Qai QJ Qab Qaj QY QaQ QN QG Qa6 Qc2Y Qb3 Qbnc Qc9y Qc3h QcB1 Qay QcBY QcBc Qaa.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Theorem YheI head region tab ws item input ctxt s0 k sys en z ret lower o ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let C:=Yfy o bs pl rows n bo arr tx log buf address msg fence first lo ev rec a in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_ws_storage_root_of)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->YeN ev rec a ->storage_layout start o bs pl rows n bo arr tx log buf address msg fence first lo kb ->YbQ o ws item kb bs pl rows n bo arr tx log builder msg fence first ->C en ->evaluate(Yh guestFn_ws_storage_root_of,en)=(Some(panSem.Return ret),z) ->Ycc en z bs tx msg fence first ->Yf7 head bs tab ->w2n(YD bs)+64<=w2n log ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf en ->band_state head bs tx msg fence first region tab log buf z.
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
Definition YheJ(start:S)kb(post last:S)ev rec ca o:Prop:=exists z v final,reached after_sender post gc_t2 z/\Ya z(strlit "contract_address")ca/\ FLOOKUP(locals z)(strlit "deployable")=Some v/\ Live ev rec(ev+n2w 112)%w z/\(storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb/\band_state head bs tx msg fence first region tab log buf z) /\ (forall q,w2n rec<=w2n q<w2n ev ->memory z q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj z ev i=Yj post ev i) /\ (exists owns,YZ z bs tx msg fence first owns/\owns ca 24) /\ evaluate(gc_t2,z)=(o,final) /\Yl last=Yl final.
Theorem YheK input ctxt s0 k sys lower kb post last ev rec ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys after_sender post ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->aligned 3 ca ->Yf7 head bs tab ->w2n(YD bs)+64<=w2n log ->128<=w2n buf ->w2n buf<=w2n tx ->YheG s bs pl rows n bo arr tx log buf address msg fence first lo head region tab start kb post last ev rec ca o ->YheJ start kb post last ev rec ca o.
Proof.
intros D start main Sys Site U P Time Floor Before After Layout M Fr Gap St Al Seed KeyGap B128 EndBuf(x&exit&z&v&final&At&Key&L& (Stored&Res0) &Rec&Fields& (owns&R&Own) &Run&Ez&To&LocalKey&Val&Tail&End).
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
set(Ok:=fun u:S=>C u/\Hold u/\band_state head bs tx msg fence first region tab log buf u/\Yr1 x u ws bs/\forall q,w2n rec<=w2n q ->memory u q=memory x q).
assert(Move:forall a b:S,Yl b=Yl a ->Ok a ->Ok b).
{ intros a b E(I&H&Px&Band&Keep).
refine(conj(Ylz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ a b Fr Gap Cls Before After(f_equal(@Yx HostMemory.HostMemory)E)(f_equal(@memaddrs 64 HostMemory.HostMemory)E)(f_equal(@be 64 HostMemory.HostMemory)E)I) (conj(YhI a b _ _ _ _ _ _ E H)(conj(band_state_frame head a b bs tx msg fence first region tab log buf E Px)(conj _ _)))).
{ intros q LB HB;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Band q LB HB)). }
intros q Q;exact(eq_trans(f_equal(fun st:S=>memory st q)E)(Keep q Q)). }
assert(Initial:Ok x)by exact(conj L(conj R(conj Res0(conj(fun _ _ _=>eq_refl)(fun _ _=>eq_refl))))).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Result:Ok exit).
{ destruct(YgZS _ _ _ _ _ _(reached_root _ _) (proj1 Mx)Key Run)as[Same|(m&y&a&b&r&q&Mark&Em&Km&Write&Root&Ea&Read&Eb)].
- exact(Move x exit Same Initial).
- destruct(Move x m Em Initial)as(Lm&Rm&Pm&Bm&High).
pose proof Lm as((_&_& ((Ix&_) &_) &_) &_).
destruct(YWf m bs tx msg fence first ca(ex_intro _ owns(conj Rm Own))Al(proj2(proj2 Ix)))as(_&Kb).
destruct(deploy_mark m y r s ev rec _ bs pl rows n bo arr tx log buf address msg fence first lo ca(path_mapped _ _ _ _ Mx Mark)Before After Fr Gap Cls Km Kb Lm Write)as(Res&Hy&Ly).
pose proof(Ygxz ws m y ca r bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ Mx Mark)(proj1 Ix)Kb Km Write Low Top)as By.
pose proof(Yhe6 m y ca r bs pl rows n bo arr tx log builder msg fence first head region tab buf(path_mapped _ _ _ _ Mx Mark)(proj1 Ix)Kb Km Write Seed KeyGap B128 Pm)as Py.
assert(Oy:Ok y)by exact(conj Ly(conj(Res owns Rm)(conj Py(conj(fun c l h=>eq_trans(By c l h)(Bm c l h))(fun c Q=>eq_trans(Hy c Q)(High c Q)))))).
destruct(Move y a Ea Oy)as(La&Ra&Pa&Ba&Ha).
destruct(root_paid input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Root))U P Time Floor Before After Fr Gap Cls Layout La Read)as(Held&Hb&Lb).
pose proof(Ygxy ws item input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Root))U P Time Floor Before After Fr Gap Cls Layout Cache La Read)as Bb.
pose proof(YheI head region tab ws item input ctxt s0 k sys a b q lower s ev rec _ kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Root))U P Time Floor Before After Fr Gap Cls Layout Cache La Read Held Seed KeyGap EndBuf Pa)as Pb.
exact(Move b exit Eb(conj Lb(conj(Held owns Ra)(conj Pb(conj(fun c l h=>eq_trans(Bb c l h)(Ba c l h))(fun c Q=>eq_trans(Hb c Q)(Ha c Q))))))). }
destruct(Move exit z Ez Result)as(Lz&Rz&Pz&Bz&Keep).
assert(Self:gas_step z z ev)by(repeat split;intros;reflexivity).
destruct(YSx x z z ev rec Fr Gap Keep Self)as(Rx&Fx).
exists z,v,final;refine(conj To(conj LocalKey(conj Val(conj Lz(conj _(conj _(conj _(conj(ex_intro _ owns(conj Rz Own))(conj Tail End))))))))).
- split;[|exact Pz]. pose proof Lz as((_& ((R1&C1) &_) &_) &_).
exists ws,item,rows0;refine(conj Work(conj PW(conj _(conj LL(conj(C1 ws item kb Cache)(conj Gap0(R1 rows0 Alive))))))).
apply(Yhn x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cx Placed).
intros q Low0 High0;exact(Bz q ltac:(lia)High0).
- intros i I;exact(eq_trans(Rx i I)(Rec i I)).
- intros i I;exact(eq_trans(Fx i I)(Fields i I)).
Qed.
End Loss.
End QcBd.
Module QcBe.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbf5 Qbyk QbcU QHE Qbyh Qbmx QDI QY8 Qbyq Qbkl Qbkm QA3 QAB Qbys Qbyt Q7r QbgO QdU QbWV Qat QT QU Qao QaE QQ Qac QJ Qab QY QN QG Qc2Z Qc1w Qc2a Qc2b Qc9y Qc3h QcB1 Qay QcBX QcBd.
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
Theorem YheL start kb(x z last:S)ls rt val addr ev rec ca o:code x=Yi ->QJ.entry_call x(strlit "get_account")sender_args(Yh guestFn_get_account)ls rt ->Ya(set_locals ls(dec_clock x))(strlit "addr")addr ->Ycv bs tx msg fence first s addr ->let post:=set_var(strlit "sender")val(set_locals(locals x)z)in mapped post ->YH ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->Yf7 head bs tab ->w2n(YD bs)+64<=w2n tx ->w2n buf<=w2n tx ->YheJ s bs pl rows n bo arr tx log buf address msg fence first lo head region tab start kb post last ev rec ca o ->Yhe3 s bs pl rows n bo arr tx log buf address msg fence first lo head region tab start kb post last ev rec ca o.
Proof.
intros C Ent A Key post M Fr Gap Before After F Outer KeyGap EndBuf(p&v&final&At&CA&Val&L& (Stored&Res) &Rec&Fields& (owns&R&Own) &Run&End).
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
pose proof(Y0a start p en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(YhIW p en ev Fr G)Stored)as Storage.
pose proof(YhdR head p en bs tx msg fence first region tab log buf Outer KeyGap EndBuf(YhIW p en ev Fr G)Res)as ResE.
exists hit,en,fin,rv,after,stop,addr.
split;[exact(reached_trans _ _ _ _ _ _ Here Site)|].
refine(conj Arg(conj(Ymg bs tx msg fence first s en addr(proj1(proj1(proj1 Le)))Key)(conj Le(conj ResE(conj Storage(conj _(conj _(conj(ex_intro _ owns(conj(Hold owns R)Own)) (conj Body(conj Out(conj _(conj _(conj(reached_trans _ _ _ _ _ _ Here Next)(conj Tail(eq_trans End Exit))))))))))))))).
- intros i I;exact(eq_trans(Re i I)(Rec i I)).
- intros i I;exact(eq_trans(Fe i I)(Fields i I)).
- unfold Ya;rewrite Names,Loc by(left;reflexivity);exact CA.
- unfold Ya;rewrite Names;exact K.
Qed.
End Loss.
End QcBe.
Module QcBf.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjC QC9 Qbdr QbcA QgW Qbbt QGC Q7r QbcD QbgN QdU QC8 QFh Qat QT QU QkL QbZ Qan Qao Qah QaE Qgy QQ Qa9 Qi0 Qai QJ QaW Qab QY QnA QN QG Qa6 Qc1w QLm QcA3 QcA2 QcB1 Qc9y Qc9z Qc9w Qc3h Qay.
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
Theorem YheM head region tab input ctxt s0 k sys lower kb ev rec pre en x ls z val target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let a:=(ev+n2w 112)%w in let g:=set_locals ls(dec_clock x)in reached QG.entry_call start main sys ->reached main sys YbT en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yl pre=Yl en ->Live ev rec a pre ->YJE en x ev ->reached YbT en(Yh guestFn_get_account)g ->Ya g(strlit "addr")target ->Ycv bs tx msg fence first en target ->evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb ->let post:=set_var(strlit "sender")val(set_locals(locals x)z)in Yf7 head bs tab ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf pre ->band_state head bs tx msg fence first region tab log buf post.
Proof.
intros D start main a g Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run LayoutX post Outer KeyGap LogBuf EndBuf Prior.
pose proof(proj1(YgiW s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec pre en x ls z val target D Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run))as((_& ((Rz&Cz) &_) &_) &_).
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
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(YaP _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
destruct Le as((_&_& (Ix&_) &_) &_).
refine(band_state_frame head z post bs tx msg fence first region tab log buf eq_refl _).
assert(Initial:band_state head bs tx msg fence first region tab log buf g).
{ refine(YhdR head pre g bs tx msg fence first region tab log buf Outer(proj2 Order)EndBuf(refund_memory pre g _)Prior).
destruct Frame as(Gl&Dom&Byte&Words).
refine(conj Gl(conj Dom(conj Byte _)));intros q B;apply Words;intros i I;apply YqX;[exact Fr|cbn in I;lia|lia]. }
destruct Initial as(Rg&Old).
pose proof(YyG _ _ _ _ _ _ Outer Old)as Seed.
enough(Held:band_state g bs tx msg fence first region tab log buf z)by exact(conj(proj1 Held)(YIg _ _ _ _ _ _ _ Old(proj2 Held))).
destruct Mode as[Mode|Mode].
+assert(KeyArg:Yec g bs tx target).
{ destruct Mode as[Lo|Hi];[exact(YpH g bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(Ygl g bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp&Kb).
exact(Yhby input ctxt s0 k g z val lower tab buf log region bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Path)U P Run(N.le_trans _ _ _ Time T) (proj1(proj1 Ix))Floor target Kp Kb Addr Rg Seed KeyGap LogBuf EndBuf).
+assert(Key:Yci g bs tx msg fence first target).
{ refine(Ycf en g _ _ _ _ _ _ _ Mode).
intros owns R.
refine(Yjg en g _ _ _ _ _ _ R(proj1(proj2 ClearStep)) (proj1(proj2(proj2 ClearStep)))_ _).
- intros key _;rewrite<-(proj1 ClearStep);reflexivity.
- intros q B;apply(proj2(proj2(proj2 ClearStep)));intros i I;apply YqX;[exact Fr|cbn in I;lia|lia]. }
destruct(YlT g bs tx msg fence first target Key(proj2(proj2(proj1 Ix))))as(Kp&Kb).
exact(Yhc1 input ctxt s0 k g z val lower tab buf log region bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Path)U P Run(N.le_trans _ _ _ Time T) (proj1(proj1 Ix))Floor target Kp Kb Addr Rg Seed KeyGap LogBuf EndBuf).
Qed.
End Loss.
End QcBf.
Module QcBg.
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
Import QbfA QbnY Qbyk Qbcu QbdQ Qbyp QbdS QgW Qbyg Qbyh QbfN Qbyq QbnZ Qbyr QbdU Qbyf Qbyj QAB Qbyu QbgN Qbmx QZ Qaw Qhv QvH Qaa QbEz Qcm Qa9 QiA Qc2T Qc2N Qc2U Qc2c Qc2V Qc2W Qc2X Qc2Y Qc2Z Qc1w QnS Qbc7 QBJ QZZ Qbyl Qbym Qbyo Qbbt Q7r QQx QbgH Qbfw QGb QC8 QbWV QbdV Qat QT QkL QbZ Qan QaF QbL Qao QaG QfE QaE QaU Q4F QaN QQ QaI Qbd Qac Qai Qb9 QJ Qab QY QN QG Qay Qa6 QdU Q4j QbF QbR Qc2M Qc1u Qbcs Qbm Qc9y QcB1 Qc3h QcBU QcBe QcBX QcBf QcBZ QcBa QcBb QcBc QcBd.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YheN head region tab(start s t:S)op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in forall second h y r ev rec pre u ls rt mid o,let en:=set_locals ls(dec_clock u)in Yh(Yax op)=creation_body second ->reached Yz s(creation_body second)h ->Yl h=Yl s ->evaluate(creation_body second,h)=(r,y) ->Yah r -> (forall v,r=Some(panSem.Return v) ->Yl t=Yl y) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YaB s ev rec ->YcD bs tx msg fence first s ev ->Ypu s ev rec -> (exists tail root stack,YaI s ev rec tail/\nested_frames root stack((ev,rec)::tail)) -> (forall prior,evaluate(creation_cut true second,h)=(None,prior) ->Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w prior) ->evaluate(creation_prefix second,h)=(None,pre) ->Yl pre=Yl en ->caller_path Yjy(YDi second)u(creation_body second)h ->QJ.entry_call u(strlit "generic_create")(creation_args second)YbT ls rt ->reached(creation_body second)h YbT en ->Y21 u en mid y r ->Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->YBJ s pre ev rec ->YeW bs tx msg fence first pre ->Q pre ->evaluate(YbT,en)=(o,mid) -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YgiH en mid ev bs tx msg fence first o ->band_state head bs tx msg fence first region tab log buf pre ->band_state head bs tx msg fence first region tab log buf y/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycp y).
Theorem YheO head region tab op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n(YD bs)+64<=w2n log ->Yf7 head bs tab ->128<=w2n buf ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->Yhdz head region tab start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->YheN head region tab start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap Outer B128 AboveBuf EndBuf Next. unfold YheN.
intros second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep Stack Target Logs(tail&root&stack&Chain&Nest)Early Exec Eq Path0 Enter At0 Out Live Keep Up Read LP Body Flow(x&ls' &rt' &z&val&last&addr&Caller&Xsite&Clear&Xentry&Visit&A&Key&Got&Post&Tail&Exit)Initial.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Site LocalHit)At0)as At.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Me.
pose proof(path_mapped _ _ _ _ Me Post)as Mp.
pose proof(YheM s bs pl rows n bo arr tx log buf address msg fence first lo head region tab input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got LP Outer KeyGap ltac:(lia)EndBuf Initial)as Wpost.
pose proof(YhIl s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got LP)as Fresh.
destruct(YgiW s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got)as(LivePost&Record&Fields&Zero&Preserve&Transfer).
destruct(Ygxm _ _ ev rec o Mp Fr Sep(proj1(proj2(proj1(proj1 LivePost))))Flow Tail)as[(Refund&Steps)|Warm].
- assert(F:YaZ r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(Ygxn u en mid y _ last ev rec r Me Fr Sep F Out Exit Refund Steps)as(St&Back).
split;[exact(YhdR head _ y bs tx msg fence first region tab log buf Outer(proj2 Order)EndBuf Back Wpost)|].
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
pose proof(YheC s bs pl rows n bo arr tx log buf address msg fence first lo head region tab input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ At Post)U P Time Floor Order Before After Layout Mp Fr Sep Stack Align Flow Outer KeyGap ltac:(lia)EndBuf(Yhe9 s bs pl rows n bo arr tx log buf address msg fence first lo head region tab start kb _ last ev rec ca o Mp Fr Sep Stack Before After LocalKey(Transfer ca Safe)LivePost Flow(ex_intro _ more(conj Rp(Ext ca 24 Own)))Fresh Wpost Outer KeyGap B128 Warm))as Alive.
destruct(YheE s bs pl rows n bo arr tx log buf address msg fence first lo head region tab start kb _ last ev rec ca o Mp Fr Sep Before After Flow Outer(proj2 Order)EndBuf Alive)as[(v&Lv&Sv&Rec&Handles&Reject&Path)|Deploy].
{ assert(F:YaZ r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(Ygxn u en mid y v last ev rec r Me Fr Sep F Out Exit Reject Path)as(St&Back).
split;[exact(YhdR head _ y bs tx msg fence first region tab log buf Outer(proj2 Order)EndBuf Back(proj2 Sv))|].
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
pose proof(YheH s bs pl rows n bo arr tx log buf address msg fence first lo head region tab input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ At Post)U P Time Floor Order Before After Layout Mp Fr Sep Stack Align Flow Outer KeyGap ltac:(lia)EndBuf Deploy)as Checks.
pose proof(YheK s bs pl rows n bo arr tx log buf address msg fence first lo head region tab input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ At Post)U P Time Floor Before After Layout Mp Fr Sep Stack Align Outer KeyGap B128 EndBuf Checks)as Collision.
pose proof(YheL s bs pl rows n bo arr tx log buf address msg fence first lo head region tab start kb x z last ls' rt' val addr ev rec ca o(proj1(path_mapped _ _ _ _ Me Xsite))Xentry A OriginKey Mp Fr Sep Before After Flow Outer(proj2 Order)EndBuf Collision)as Nonce.
destruct(Yhe5 s bs pl rows n bo arr tx log buf address msg fence first lo head region tab input ctxt s0 k sys lower kb ev rec _ last s ca o D Sys Site(reached_trans _ _ _ _ _ _ LocalHit(reached_trans _ _ _ _ _ _ At0 Post))U P Time Floor Order Before After Layout M KeyGap Mp Fr Sep Stack Outer AboveBuf EndBuf Nonce)as(hit&entry&after&stop&sender&LiveU&Band&Slots&Held&Tables&St&Wafter&Stored&Step&High&Heap&CA&Sender&KeyA&NextA&RunA&Final).
destruct hit.
{ pose proof(path_mapped _ _ _ _ Mp NextA)as Ma.
pose proof(YgfY after stop ev rec o Ma Fr Sep St Flow RunA)as Rf.
pose proof(Ygxl after stop ev rec o Ma Fr Sep St Flow RunA)as Pf.
assert(F:YaZ r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(Ygxn u en mid y after stop ev rec r Me Fr Sep F Out(eq_trans Exit Final)Rf Pf)as(Sy&Back).
split;[exact(YhdR head _ y bs tx msg fence first region tab log buf Outer(proj2 Order)EndBuf Back Wafter)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 Sy)))). }
pose proof(Early prior Cut)as((_&_& (((RM&_) &_) &_) &_) &_).
pose proof(YgTc prior after bs tx msg fence first ca pl rows n bo arr log(BuilderKeyBuffer buf)RM Hp Align Held)as Owner.
assert(Hi:forall i,i<=216 ->Yj after ev i=Yj entry ev i).
{ intros i Small;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Next second h y r ev rec after stop o ca sender K LocalHit H Run Fl End(Ygg4 _ _ _ _ _ _ _ Out Body(eq_trans Exit Final)) (reached_trans _ _ _ _ _ _ At0(reached_trans _ _ _ _ _ _ Post NextA))RunA Flow Fr Lo Sep St Tables Sender KeyA CA Owner _ _ _ Stored Step Wafter).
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
End QcBg.
Module QcBh.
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
Import QC9 QnS Qbc7 QBJ QZZ Qbyl Qbym Qb8T Qbyo QbWZ Qbbt Q7r QQx QbgH Qbfw QGb QC8 QbWV QbdV QRU Qat QT QkL Qan QaF QbL Qao QaG QfE QyX QaE Qn2 Qmf QaN QQ QaI Qbd Qac Qai Qcp QJ Qab Qaj QY QN QG Qay Qa6 QdU Q4j QbF QbTl Qbmu Qc2M Qc1u Qbcs Qbm Qc9y QcBN QcBg QcBU QcBP QcB3 Qc3h.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YheP anchor region tab op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yve start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->(op=240 \/op=245) ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->Yr6 msg tx s ->YeW bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfW s bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n pl ->Yf7 anchor bs tab ->88<=w2n bs ->128<=w2n buf ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->band_state anchor bs tx msg fence first region tab log buf s ->band_state anchor bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_&Fields)Old Layout Good SP Outer BaseBS B128 AboveBuf EndBuf Prior.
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
pose proof(Yhdu anchor region tab input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf address msg fence first lo kb D U P Root Site Time Floor SP Before After Layout Good ltac:(exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1(proj1 X))))))Outer BaseBS AboveBuf EndBuf KeyGap)as Launch.
pose proof(Yhe0 anchor region tab op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M U P Root Site Time Floor Order Before After Layout KeyGap Outer AboveBuf EndBuf Launch)as Opened.
pose proof(YheO anchor region tab op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M U P Root Site Time Floor Order Before After Layout KeyGap Outer B128 AboveBuf EndBuf Opened)as Next.
refine(YhdU s t anchor region tab op bs tx log buf msg fence first Ms Outer(proj2 Order)EndBuf ltac:(tauto)Fetch Call _).
intros h y r LocalHit H Run Fl End.
assert(K:exists second,Yh(Yax op)=creation_body second)by(destruct Op as[->| ->];[exists false|exists true];reflexivity).
destruct K as(second&K);rewrite K in LocalHit,Run.
pose proof(ex_intro _ aa(ex_intro _ ak L):Ykx s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):YkL bs pl rows n bo arr tx log buf msg fence first s)as Seed.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Ms).
pose proof(YhIf s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys s lower h)as Setup.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Fl]. }
assert(Write:forall pre rr,evaluate(creation_prefix second,h)=(rr,pre) ->YaZ rr ->band_state anchor bs tx msg fence first region tab log buf pre).
{ intros pre rr Prefix Fl0.
destruct(YkJ s ev rec 112 Fr Sep(proj1 X)eq_refl)as(Slot&Hand&Unt&Lev&Cell).
assert(Cls:YeN ev rec(ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qa6.Ydy in Equal;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(Yhds s bs pl rows n bo arr tx log buf address msg fence first lo anchor region tab input ctxt s0 k sys s lower h pre false second rr ev rec kb(ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Prefix Fl0 Before After Buf Arena Fr Sep(proj1 X)Cls Hand Cell Layout Init Seed(Target0 ev E)Outer KeyGap ltac:(lia)EndBuf Prior)as(_&_&Held);exact Held. }
destruct(YRe h y second r Mh Shape Run)as[(ex&Early)|(pre&u&ls&rt&mid&Exec&Data&Path0&Enter&At0&Out)].
{ destruct(Setup y second _ ev rec kb tail root stack l hp D Root Site LocalHit U P Time Floor Order H Early eq_refl Before After Buf Arena Fr Sep(proj1 X)N X Chain Hp Hi Layout Init Seed Old)as((((_&St&_) &_) &_) &_&_&_&Y).
split;[exact(Write y _ Early eq_refl)|intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St))))]. }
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
split;[exact(band_state_frame anchor pre y bs tx msg fence first region tab log buf Y(Write pre _ Exec Logic.I))|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(YiC pre y ev rec(f_equal(@Yx _)Y)(proj1 St))))).
- assert(Early:forall prior,evaluate(creation_cut true second,h)=(None,prior) ->Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w prior).
{ intros prior Cut.
destruct(YkJ s ev rec 112 Fr Sep(proj1 X)eq_refl)as(Slot&Hand&Unt&Lev&Cell).
assert(Cls:YeN ev rec(ev+n2w 112)%w).
{ refine(conj Slot(conj Unt(conj Lev _)));split;intro Equal;apply Qa6.Ydy in Equal;change(dimword 64)with 18446744073709551616 in*;lia. }
exact(proj1(YhIe s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys s lower h prior true second None ev rec kb(ev+n2w 112)%w D Root Site LocalHit U P Time Floor Order H Cut Logic.I Before After Buf Arena Fr Sep(proj1 X)Cls Hand Cell Layout Init Seed(Target0 ev E))). }
refine(Next second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep(proj1 X) (Target0 ev E) (YQo _ _ _(proj1(proj1(proj2 X)))) (ex_intro _ tail(ex_intro _ root(ex_intro _ stack(conj Chain N))))Early Exec Eq Path0 Enter At0 Out Live Keep Up Read LP Body Flow _(Write pre _ Exec Logic.I)).
change(w2n hp<=scratchStart)in Hi.
exact(YgiI en mid ev msg bs tx fence first o Me Fr A B(proj1 Le ev A)ltac:(lia)Flow Sender). }
destruct Out as[(ex& -> &Body&Back)|(v&w&Body&_)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.
End QcBh.
Module QcBi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcBh Qc9y QcAE Qb8T QbTl QbWa QbWZ Qc3h Qnf Qe5 Qbfw QC8 QbWV QcM Qat QT QU Qan FrameIterationWork QaJ QaE Qn2 QQ QaI Qbd Qai QJ Qab QY QN QG Qay.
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
Definition YheQ {F}(head x y:state 64 F)bs tx msg fence first owns tab log buf:=let I:=band_state head bs tx msg fence first owns tab log buf in(forall mid fin,reached YR(dec_clock x)Ybq mid ->Yl mid=Yl x ->Ya mid(strlit "done")(n2w 1) ->evaluate(Ybq,mid)=(None,fin) ->Yl y=Yl fin ->I mid ->I fin).
Lemma YheR n:List.In n YfP ->n=240 \/n=245 \/List.In n[241;242;244;250;255;85;84;60;49;63;59;71;93;160;161;162;163;164].
Proof.
assert(Check:forallb(fun x=>existsb(N.eqb x)[240;245;241;242;244;250;255;85;84;60;49;63;59;71;93;160;161;162;163;164])YfP=true)by(vm_compute;reflexivity).
intro I;pose proof(proj1(forallb_forall _ _)Check n I)as Found.
apply existsb_exists in Found as(v&In&Eq);apply N.eqb_eq in Eq;subst v.
destruct In as[<-|[<-|In]];auto.
Qed.
Theorem YheS input ctxt s0 k sys lower(x t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:let s:=dec_clock x in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YR s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yr6 msg tx x ->w2n YG<=w2n pl ->Yve start head x lower bs pl rows n bo arr tx log buf address msg fence first lo ->YfW x bs pl rows n bo arr tx log buf address msg fence first lo ->88<=w2n bs ->YeW bs tx msg fence first x ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbX start x ->Yfh bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->128<=w2n buf ->Yf7 head bs tab ->w2n(YD bs)+64<=w2n log ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->YheQ head x t bs tx msg fence first region tab log buf ->YhcK[241;242;244;250;255;85;84;60;49;63;59;71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf.
Proof.
intros s D start main M Base Sys Path At U P Time Floor Orders SP Funding Good BaseBS Read Before After Layout Sep Bank Live Low Seed KeyGap LogBuf EndBuf Fin.
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
assert(Kind:w2n op=240 \/w2n op=245).
{ destruct(YheR _ Writers)as[H|[H|H]];[auto|auto|contradiction]. }
assert(Eq:Yl en=Yl x)by reflexivity.
assert(Le:clock en<=clock x)by(pose proof(Yay _ _ _ _ Site)as Hc;change(clock en<=clock x-1)in Hc;lia).
refine(YheP head region tab(w2n op)input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M Base U P Sys Path(reached_trans _ _ _ _ _ _ At Site)Time _ Floor KeyGap Kind Fetch Call After Before(YpD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live) (Y8a msg tx x en eq_refl Orders) (Yn6 bs tx msg fence first x en Eq Read) (YjF start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout) (Ywm bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Good)SP Seed BaseBS Low LogBuf EndBuf Ia).
- destruct Funding as(cut&pre&A&B&C&L&E&Rest).
exists cut,pre;exact(conj A(conj B(conj C(conj L(conj(eq_trans Eq E)Rest))))).
Qed.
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
Import lemmas.
Import Qb4m Qb99 Qc3h Qc9w Qb8h QZ QT QQm Qy9 Qaa QaE QwT QaQ Qar Qau Qay Qae QdS QbA.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
  Lemma journal_before_transaction {F}(x:state 64 F)bs pl rows n bo arr tx log address builder msg fence first lo:Yj7 x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->Yb6 x tx ->w2n tx<=lo ->w2n bs<=w2n tx ->YerC x log bs(w2n tx-w2n bs).
Proof.
intros(prior&State&Floor)Fields End Low.
destruct State as(count&inners&N&_& (_&outer&_&_&_&Id& (_& (_&Slot) &_) &_) &Hist& (hp&old&fresh&warm&Lay) &_&Ext&Cv).
pose proof Lay as(H&Al&Lim&_&_&_&_&_&_&_&_&Bind&_).
destruct(Ext hp old fresh warm Lay)as(Group&_).
set(allrows:=inners++(old++fresh)++warm).
set(P:=fun tab=>exists i,w2n i<w2n count/\Yj x(YhA log i)0=Word tab).
destruct(Yf1e P allrows)as(items&ND&Sub&Cover).
exists hp,items,count;refine(conj H(conj Al(conj Lim(conj N(conj _(conj ND _)))))).
- split.
+intros r I;destruct(Sub r I)as(J&Q).
destruct(proj1 Group r J)as(R&Apart);split;[exact R|].
intros d l c k[[-> ->]|[-> ->]]Seg.
*destruct Q as(i&Lt&T).
destruct(Hist i Lt)as(t&key&val&Sl&_&_&Known);rewrite T in Sl;injection Sl as<-.
assert(Bound:forall off,List.In off[16;32;48;64] ->Yj x tx off=Word(Yq r) ->w2n tx<=w2n(Yq r)).
{ intros off Io S;destruct(YYl off Io)as(spec&Tin&_&Eq);subst off.
pose proof(Fields spec _ Tin S);lia. }
pose proof(Yue x hp r c k R Seg).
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
assert(SlotMember:forall off,List.In off[16;32;48;64] ->Yj x tx off=Word tab ->exists r,Yq r=tab/\List.In r allrows).
{ intros off Io S;destruct(YYl off Io)as(spec&Tin&_&Eq);subst off.
destruct(Ybo x tx _ _ spec Bind Tin)as(pre&q&post&E& ((_&Sq) &_)).
exists q;split;[congruence|unfold allrows;apply in_or_app;right;apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt]. }
destruct Known as[(off&Io&_&S)|[Eq|Reg]].
+apply(SlotMember off);[cbn in Io|-*;tauto|exact S].
+apply(SlotMember 32);[cbn;auto|congruence].
+destruct(Cv tab Reg)as(q&I&E);exists q;split;[exact E|unfold allrows;apply in_or_app;now left].
Qed.
Lemma YheT {F}(x y:state 64 F)bs pl rows n bo arr tx log address builder msg fence first lo owns tab buf:Yj7 x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->Yb6 x tx ->w2n tx<=lo ->88<=w2n bs ->w2n(YD bs)<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->Yf7 x bs tab ->YZ x bs tx msg fence first owns ->YJK x y log ->Ypc x y bs tab log buf.
Proof.
intros Live Fields End Low Key LogHi Hi Seed Rt Pass.
destruct Rt as(h&os&fs&ws&Hp&_&_&Bt&Tx&Fm&M&H&_).
assert(Fit:forall u,Yn x u ->w2n bs+(w2n tx-w2n bs)<=w2n u).
{ intros u Hu;unfold Yn in Hp,Hu;rewrite Hu in Hp;injection Hp as<-;lia. }
destruct(Pass bs(w2n tx-w2n bs) (fun _=>False)Low ltac:(lia)Fit(journal_before_transaction x bs pl rows n bo arr tx log address builder msg fence first lo Live Fields End ltac:(lia)))as(_&Words).
destruct Seed as(_&_&L&R).
intros a P;apply Words;unfold YA.
destruct P as[A|[-> | -> ]];try rewrite Yo by(pose proof(w2n_lt log);lia);lia.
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
Import QaC Qc9z QcBj Qc9x QoD Qc3h Qzw Qc9w Qt4 Qat QbS FrameIterationWork Qa5 QaE Qbr QaR QQ QaI Qab Qn6 QaQ QN Qau Qay.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QaQ QbRd Qt4 QoD QaE Qab QJ QAm QcK QgB FrameIterationWork QdQ Quv Qn6 Qag Qge Ql3.
Import QcBi Qc9y QnA.
Section Driver.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address tab:word 64).
Let X:=band_owns(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)bs buf.
Let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let L:=@YhG F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Let I:=(fun x:state 64 F=>YZ x bs tx msg fence first X/\Ypc head x bs tab log buf).
Definition YheU(x y:state 64 F):Prop:=forall mid ep fin,reached YR(dec_clock x)Ybq mid ->Yl mid=Yl x ->evaluate(epilogue_call,mid)=(None,ep) ->eval ep YlE=Some(ValWord(n2w 0)) ->reached Ybq mid Yf8 ep ->evaluate(Yf8,ep)=(None,fin) ->Yl y=Yl fin ->G ep ->I ep ->I fin.
Theorem YheV x y:mapped x ->G x ->L x ->w2n msg+176<=w2n packet ->88<=w2n bs ->w2n bs+80<=w2n log ->w2n(YD bs)<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->w2n log+YP<=w2n tx ->w2n tx+72<=w2n address ->Yf7 head bs tab ->YheU x y ->YheQ head x y bs tx msg fence first(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab log buf.
Proof.
intros Mx Gx Live Fit Low Before Key Hi Bt After Addr Seed Child mid fin Site Frame Done Run End(Rm&Km).
destruct(YetV mid fin Done Run)as(ep&_&Epi&Branch).
assert(M:mapped mid)by(change(mapped(Yl mid));rewrite Frame;exact Mx).
pose proof(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Frame Gx)as Gm.
assert(Lm:L mid)by(eapply YyH;[exact Frame|exact Live]).
pose proof(YyG _ _ _ _ _ _ Seed Km)as Em.
destruct(Yf17 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address mid ep M Gm Lm Fit Before After ltac:(lia)Addr Epi)as((Ge&Pres) &_&_&_&Pass).
assert(Order:w2n tx<=w2n packet+96)by(edestruct Rm as(_&_&_&_&_&_&_&_&Tx&Gap&_);lia).
pose proof(YheT mid ep bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)X tab buf Lm(proj2(proj1(proj2 Gm)))Order Low Key Hi Bt Em Rm Pass)as K.
pose proof(conj(Pres X Rm)(YIg _ _ _ _ _ _ _ Km K):I ep)as Ie.
destruct Branch as[(Stop&Root)|(Test&At&Arm)].
- destruct(evaluate_invariants _ _ _ _ Root)as(D&_&B&_).
pose proof(YI _ _ _ _ Epi M)as Me.
split.
+refine(Yjg ep fin _ _ _ _ _ X(proj1 Ie)D B _ _).
*intros k InK;refine(Yap k(fun _=>false)_(YoN,ep)(proj1 Me)_ _ _ Root).
-- apply forallb_forall;intros item _;reflexivity.
-- destruct InK as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
*intros;now rewrite(YNJ _ _ Root).
+intros q InQ;rewrite(YNJ _ _ Root);exact(proj2 Ie q InQ).
- exact(Child mid ep fin Site Frame Epi Test At Arm End Ge Ie).
Qed.
End Driver.
End QcBk.
Module QcBl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QgB Qaz QfX Qhj QbL Qb9 QN QQ QrL Qag.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qzw QbW QaG Qat.
  Import QcA4 Qc9y Qc3h Qay.
Theorem YheW {F}(head s t:state 64 F)bs tx log buf msg fence first region tab:Yf7 head bs tab ->w2n(YD bs)+64<=w2n tx ->w2n buf<=w2n tx ->mapped s ->band_state head bs tx msg fence first region tab log buf s ->Ycp t ->evaluate(YxA,s)=(None,t) ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros Seed KeyGap EndBuf Ms Old Stack Run.
destruct(YbM _ _ s t None Run Logic.I)as(vs&b&ls&sh&rv&u&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(Ynl,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(YayM _ _ Shape)as(err& ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
destruct Stack as(ev&rec&Fr&Lo&Gap&Ev&Cur& (ew&Empty) &_).
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty";Yaf true] ->FLOOKUP(globals u)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap k allow _(Ynl,en)(proj1 Ms)_ _ _ Body);destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
assert(A:YE en ev)by(unfold YE;rewrite<-K by(now left);exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite<-K by(right;now left);exact Cur).
assert(E:empty_word en)by(exists ew;rewrite<-K by(do 2 right;now left);exact Empty).
destruct(Yup en u ev rec err rv Ms E A Fr C Lo Gap eq_refl Body)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(Y6V head s _ bs tx msg fence first region tab log buf Seed KeyGap EndBuf D B Keys _ Old).
intros q Q;apply Words;lia.
Qed.
End QcBl.
Module QcBm.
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
Import QaC Qc9x QoD Qc3h Qzw Qc9w Qt4 Qat QbS FrameIterationWork Qa5 QaE Qbr QaR QQ QaI Qab Qn6 QaQ QN Qau Qay.
Import QcBk QcBl QbRs.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QaQ QbRd Qt4 QoD QaE Qab QJ QAm QcK QgB FrameIterationWork QdQ Qn6 Qb9 Qge Ql3.
Import QcBi Qc9y.
Section Driver.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address tab:word 64).
Let X:=band_owns(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)bs buf.
Let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let L:=@YhG F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Let I:=(fun x:state 64 F=>YZ x bs tx msg fence first X/\Ypc head x bs tab log buf).
Definition YheX(x y:state 64 F):Prop:=forall mid ep fin en z result,reached YR(dec_clock x)Ybq mid ->Yl mid=Yl x ->evaluate(epilogue_call,mid)=(None,ep) ->eval ep YlE=Some(ValWord(n2w 0)) ->reached Ybq mid Yf8 ep ->evaluate(Yf8,ep)=(None,fin) ->Yl y=Yl fin ->Yl en=Yl ep ->reached Yf8 ep Qcw.finish_body en -> ((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->evaluate(Qcw.finish_body,en)=(Some result,z) ->G en ->I en ->I z.
Theorem YheY x y:mapped x ->G x ->L x ->Ycp y ->w2n msg+176<=w2n packet ->88<=w2n bs ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->w2n log+YP<=w2n tx ->w2n tx+72<=w2n address ->Yf7 head bs tab ->YheX x y ->YheQ head x y bs tx msg fence first(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab log buf.
Proof.
intros Mx Gx Live Stack Fit Low Before Key Hi Bt After Addr Seed Child.
refine(YheV head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address tab x y Mx Gx Live Fit Low Before ltac:(lia)Hi Bt After Addr Seed _).
intros mid ep fin Site Frame Epi Test At Arm End Ge Ie.
assert(M:mapped mid)by(change(mapped(Yl mid));rewrite Frame;exact Mx).
pose proof(YI _ _ _ _ Epi M)as Me.
destruct(Yg8T ep fin Me Arm)as(en&z&Same&Visit&Exit).
pose proof(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(Pass:forall a b,Yl b=Yl a ->I a ->I b).
{ intros a b E;exact(band_state_frame head a b _ _ _ _ _ _ _ _ _ E). }
specialize(Child mid ep fin en z).
destruct Exit as[(rv&Return&FrameZ)|(exn&Throw&h&u&H&Catch&U)].
- exact(Pass z fin FrameZ(Child _ Site Frame Epi Test At Arm End Same Visit(or_introl(ex_intro _ rv eq_refl))Return Gen(Pass ep en Same Ie))).
- pose proof(Child _ Site Frame Epi Test At Arm End Same Visit(or_intror(ex_intro _ exn eq_refl))Throw Gen(Pass ep en Same Ie))as Iz.
assert(Men:mapped en)by(change(mapped(Yl en));rewrite Same;exact Me).
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact(YI _ _ _ _ Throw Men)).
apply(Pass u fin U).
refine(YheW head h u bs tx log buf msg fence first _ tab Seed ltac:(lia)Bt Mh(Pass z h H Iz)_ Catch).
change(Ycp(Yl y))in Stack;rewrite End,U in Stack;exact Stack.
Qed.
End Driver.
End QcBm.
Module QcBn.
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
Import QbY Qaa Qf1 Qae QA9 Qbs.
Import alignment.
Import Qql.
Import Q7x QnV QJ QR9 QaP Qau QbEB QbEC Q2M Qzw Qat QbOT QcA4 Qc9y Qc3h Qay Qb3.
Theorem YheZ {F}(head s t:state 64 F)ev rec bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop region tab:let builder:=BuilderKeyBuffer buf in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped s ->YH ev ->Yer s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yy8 s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(Ypv,s)=(None,t) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YfyI s ev fence ->G s ->Yf7 head bs tab ->w2n(YD bs)+64<=w2n tx ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf s ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros builder G M Fr Ix Valid Run Pl Bo Floor(Inv& (Warm&Fields) &Old) (_&_&Bt&Tk)High EndBuf(R0&Old0).
destruct(YfyJ s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix Valid Run Floor)as(Early&Accounts&Names&FT).
destruct(YfRA s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix Valid Run)as(_& (hp&old&fresh&warm&Lay&LK)).
destruct(YfRC s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix Valid Run)as(hs&top&Hs&Hst&Al&Span&BG&TG).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
pose proof(proj1 Lay)as(H&_&_&_&Tx&_&MF&_).
assert(hs=hp)by(unfold Yn in H,Hs;rewrite H in Hs;now injection Hs);subst hs.
split.
- exact(Y1t s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm(proj1 Lay)Hst Al Span BG TG D B LK _ R0).
- intros q Iq;rewrite Early;[exact(Old0 q Iq)|].
destruct Iq as[Range|[->| ->]];try rewrite Yo by(pose proof(w2n_lt tx);lia);lia.
Qed.
Import QKH Quz Qzs Qbm QC0 Qye.
Theorem Yhea {F}(head s t:state 64 F)p ev rec r bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop region tab:let builder:=BuilderKeyBuffer buf in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in(p=YA1 \/p=YuQ) ->mapped s ->YH ev ->Yer s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yy8 s ev bs pl rows n bo arr tx log builder msg fence first ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YfyI s ev fence ->G s ->evaluate(p,s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Yf7 head bs tab ->w2n(YD bs)+64<=w2n tx ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf s ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros builder G Q M Fr Ix Valid Pl Bo Floor Inv Run Flow Seed High EndBuf B0.
assert(Shape:p=Seq Ypv(Yz6 p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(Yqs Ypv(Yz6 p)s t r ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (proj1 M)Run Flow)as(u&SetData&Push).
destruct(YfyK head s u ev rec bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop M Fr Ix Valid SetData Pl Bo Floor Inv)as(GU&_).
pose proof(YI _ _ _ _ SetData M)as Mu.
destruct(Yder s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix Valid SetData)as(Iu&Vu).
assert(Flow':YaZ r)by(destruct Flow as[->|(exn& ->)];[exact Logic.I|reflexivity]).
destruct(Yt1(Yz6 p)u t ev rec 1 r(Ydea p Q)Mu Fr(proj1 Iu)Push Flow')as(_&Keys&Low).
destruct(evaluate_invariants _ _ _ _ Push)as(D&_&B&_).
refine(Y6V head u t bs tx msg fence first region tab log buf Seed High EndBuf D B _ Low _).
- intros k In;apply Keys;apply in_or_app;now right.
- exact(YheZ head s u ev rec bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop region tab M Fr Ix Valid SetData Pl Bo Floor Inv Seed High EndBuf B0).
Qed.
End QcBn.
Module QcBo.
Import Qb8Y Qcq Qb1.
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
Import Qb8R Qb8f QDO Qcq Qla Qab.
Import Qb8g Qc9y Qc9x Qc3h Qb3 Qay QaC Q9c Qat Qi5 Qb1 QHU QT QU Qxm Qaa Qao QQ Qzs Quz QbDq QaA QN Qap Qae.
Theorem Yheb {F}(head s t:state 64 F)child bs pl rows n bo arr tx log buf cell dir msg fence first floor owns bound account storage tab region:mapped s ->Ya s(strlit "child")child -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YDe bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->driver_orders bs pl bo msg tx head s ->Yfp s bound child account storage ->Ybi s child msg ->YH child ->evaluate(Yir,s)=(None,t) ->Yf7 head bs tab ->w2n(YD bs)+64<=w2n tx ->w2n buf<=w2n tx -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->region b len) ->band_state head bs tx msg fence first region tab log buf s ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros M Ch Cover Inv Orders Access Links Fr Call(_&_&Bt&Tk)High EndBuf IncludeR(Rt&Old).
pose proof(proj1 Inv)as(hp&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&_&_&W&Gr&_).
destruct(YVR s hp bound child msg old fresh warm account storage owns W Gr Access Links)as(_&A&K).
pose proof Access as(AT&KT&_);pose proof Links as(LA&LK).
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(YXs s t _ _ _ child _ Fn Arg Call)as(ret&last&Body& ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:Ya en(strlit "child")child)by(unfold Ya,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(AA:Ykv s msg 152).
{ intros h P;unfold Yn in H,P;rewrite H in P;injection P as<-.
exists account;split;[rewrite AT,LA;apply Ybs|exact A]. }
assert(AK:Ykv s msg 160).
{ intros h P;unfold Yn in H,P;rewrite H in P;injection P as<-.
exists storage;split;[rewrite KT,LK;apply Ybs|exact K]. }
destruct(Yf0C en last child ret bs pl rows n bo arr tx log buf cell dir msg fence first floor owns M Name Cover(YezQ s en bs pl rows n bo arr tx log buf cell dir msg fence first floor owns eq_refl Inv) (proj1(proj1 Orders)) (Yf0E s en msg 152 eq_refl AA)(Yf0E s en msg 160 eq_refl AK)Links Fr Body)as(_&_&_&_&Early&_).
destruct(YaD YF(Yh guestFn_rollback_child_access)en)as(k&Debit).
split.
- destruct(YfQJ en last bs tx msg fence first(band_owns region bs buf)child bound account storage ret k M Name Fr(YiU s en bound child account storage eq_refl Access)Links(Ya3 s en _ _ _ _ _ eq_refl _ Rt)ltac:(left;apply IncludeR;left;left;left;split;reflexivity)ltac:(left;apply IncludeR;left;right;split;reflexivity)ltac:(left;apply IncludeR;right;split;reflexivity)Body Debit)as(_&Post&_).
exact(Ya3 last(set_locals(locals s)last)_ _ _ _ _ eq_refl _ Post).
- pose proof Rt as(_&_&_&_&_&_&_&_&Tf&Fm&_).
intros q Iq;change(memory last q=memory head q);rewrite Early;[exact(Old q Iq)|].
destruct Iq as[Range|[->| ->]];try rewrite Yo by(pose proof(w2n_lt tx);lia);lia.
Qed.
End QcBo.
Module QcBp.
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
Import QN QT QQ QaT QU Qaa QZ Qql Qey QaP Qao QUA QbAD QbAE QPw Ql8 Q84 QbAN Q85 QBW QRs Qzw Qat.
Open Scope N_scope.
Local Opaque Yi evaluate.
  Import QbOW Qc9y Qc3h Qb3 Qay.
Theorem Yhec {F}(head s t:state 64 F)child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop region tab:let builder:=BuilderKeyBuffer buf in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped s ->YH parent ->w2n child+280<=w2n parent ->Ya s(strlit "child")child ->Yer s parent previous bs pl rows n bo arr tx log builder msg fence first ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->G s -> (forall hp old fresh warm,YYf s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->let P:=YfyT bs tx msg((old++fresh)++warm)parent fence in Yje s parent P/\Yvy s P) ->evaluate(Ydl,s)=(None,t) ->Yf7 head bs tab ->w2n(YD bs)+64<=w2n tx ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf s ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros builder G M Fr Gap Ch(Stack&Handles)Pl Bo(Inv& (Warm&Fields0) &Old)Sites E(_&_&Bt&Tk)High EndBuf(R0&Old0).
destruct(YBT s _ _ _ _ _ _ _ _ _ _ _ _ Handles)as(hp&old&fresh&warm&L).
destruct(Sites hp old fresh warm L)as(Own&Union).
pose proof(proj1 L)as Layout;pose proof Layout as(Ptr&Al&Limit&_&Tx&FM&MF&FH&_).
destruct(Yf66 s t hp M Ptr Al Limit E)as(top&P&A&Span).
pose proof(Yf68 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr)as Apart.
set(R:=YfyT bs tx msg((old++fresh)++warm)parent fence).
assert(Band:forall a,R a ->w2n a+8<=w2n hp \/w2n parent<=w2n a).
{ intros a[B|B];[exact(Yf6G s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr a B)|left;lia]. }
assert(Away:forall a,R a ->YBX parent a/\a<>(parent+n2w 96)%w).
{ intros a[[Read| ->]|Low].
- exact(Apart a Read).
- split;[intros i I Eq|intro Eq];apply WORD_EQ_ADD_LCANCEL in Eq;try destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate.
- pose proof Fr as(Pf&Roof&_).
change(w2n parent+280<=2965299200)in Roof;change(scratchStart<=w2n parent)in Pf.
change(w2n hp<=scratchStart)in Limit.
assert(Off:forall i,i<=192 ->a<>(parent+n2w i)%w).
{ intros i Bound Eq;rewrite Eq,Yo in Low by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[intros i I;apply Off;cbn in I;intuition lia|apply Off;lia]. }
pose proof(Yf6c s t parent child hp R M Fr Gap(proj1 Stack)Ch Ptr Limit Band(or_introl(or_intror eq_refl))Away Own Union E)as All.
assert(Early:forall a,w2n a+8<=w2n fence ->memory t a=memory s a)by(intros;apply All;now right).
assert(Keep:forall a,Yf67 bs tx msg((old++fresh)++warm)parent a ->memory t a=memory s a)by(intros a Read;apply All;left;now left).
assert(Fields:forall i,List.In i YBe ->Yj t parent i=Yj s parent i)by(intros i I;apply Keep;right;exists i;auto).
pose proof(fun key I=>Yf62 s t None key I(proj1 M)E)as Keys.
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
assert(LK:forall a,YiD bs tx msg((old++fresh)++warm)a ->memory t a=memory s a)by(intros;apply Keep;now left).
split.
- refine(Y1t s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Layout P A Span _ _ Dom Byte LK _ R0);apply Keys;cbn;auto.
- intros q Iq;rewrite Early;[exact(Old0 q Iq)|].
destruct Iq as[Range|[->| ->]];try rewrite Yo by(pose proof(w2n_lt tx);lia);lia.
Qed.
End QcBp.
Module QcBq.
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
Import QT QN QU QZ Qao QaG QQ Qap QaA Qbb.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QbY Qaa Qf1 QA9 Qbs.
Import alignment.
Import Qql.
Import QnV QJ QR9 QbI QaP Qau Q2M Qzw Qat QbS.
Import Qn2 QUV QbOT Qb8g Quz Qzs Qi5 Qb1 QVa QC0 QcI QcA4 Qc9y Qc3h Qay QcBn QcBo QaC.
Theorem Yhed {F}(head s u t:state 64 F)child parent previous r bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop tab:let builder:=BuilderKeyBuffer buf in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in Yfh bs pl rows n bo arr tx log builder msg fence first s ->YE s child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybi s parent msg ->mapped u ->Ya u(strlit "child")child ->Yer u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yad u parent ->Yy8 u parent bs pl rows n bo arr tx log builder msg fence first -> (memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YfyI u parent fence ->G u ->evaluate(Yke,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Yf7 head bs tab ->w2n(YD bs)+64<=w2n tx ->w2n buf<=w2n tx ->band_state head bs tx msg fence first(Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop)tab log buf u ->band_state head bs tx msg fence first(Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop)tab log buf t.
Proof.
intros builder G Joint Ch Fr Low Gap Parent M Name Active Buf Valid View Pl Bo Floor(Inv&Ord)Run Flow Seed KeyEnd EndBuf B0.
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
assert(FC:YfyI c parent fence).
{ pose proof Fr as(Pf&Roof&_).
change(w2n parent+280<=2965299200)in Roof.
assert(Keep:forall i,i=144 \/i=216 ->Yj c parent i=Yj u parent i).
{ intros i I;unfold Yj;rewrite(YNn a c parent None(proj1 Ma)Act Account).
- rewrite High;[now rewrite Mem|rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros j J Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct I as[->| ->];destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
unfold YfyI;rewrite(Keep 144 ltac:(tauto)),(Keep 216 ltac:(tauto));exact Floor. }
destruct Joint as(_& (ev&rec&x&y&Fc&_&_& (Ev&_) &_& (bound&Rows) &Links) &_).
unfold YE in Ev,Ch;rewrite Ch in Ev;injection Ev as<-.
assert(Ru:Yfp u bound child x y).
{ destruct Rows as(A&B&Wa&Wb&Ra&Rb&Sep).
unfold Yfp;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb(conj(Yid s u bound x Mem Dom Be Ra)(conj(Yid s u bound y Mem Dom Be Rb)Sep)))))). }
destruct(Yf0F head u a child bs pl rows n bo arr tx log buf cell dir msg fence first floor(Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop)bound x y M Name(fun _ _ W=>or_introl W)Inv Ord Ru(Yoq s u child msg Mem Links)Fc Roll)as(Ta&Oa&_).
pose proof(Yf0G head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop a c parent None Ma Act Fr Account(conj Ta Oa))as GC.
pose proof(Yheb head u a child bs pl rows n bo arr tx log buf cell dir msg fence first floor(Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop)bound x y tab _ M Name(fun _ _ W=>or_introl W)Inv Ord Ru(Yoq s u child msg Mem Links)Fc Roll Seed KeyEnd EndBuf(fun _ _ W=>or_introl W)B0)as Ba.
destruct(evaluate_invariants _ _ _ _ Account)as(D&_&B&_).
refine(Yhea head c t YA1 parent previous r bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop _ tab(or_introl eq_refl)Mc Fr Ic Vc Pl Bo FC GC End Flow Seed KeyEnd EndBuf _).
refine(Y6V head a c _ _ _ _ _ _ _ _ _ Seed KeyEnd EndBuf D B(fun k _=>Y9I a c None k(proj1 Ma)Account)_ Ba).
destruct Fr as(Pf&Roof&_).
intros z Bound;apply(YNn a c parent None(proj1 Ma)Act Account z).
intros i I E;subst z;unfold accounting_slots in I;cbn in I.
change(w2n parent+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616 in*.
rewrite Yo in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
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
Import QN QU Qao QQ QJ Qaa QaG QaP Qco Quz Qa2 Qye QSd Qcd Qbz Qzw QrL QbW Qat.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QcA4 Qc9y Qc3h Qay.
Section Suffix.
Context {F:Type}(head:state 64 F)(bs tx msg fence first tab log buf:word 64)(region:word 64 ->N ->Prop).
Context(Seed:Yf7 head bs tab)(High:w2n(YD bs)+64<=w2n tx)(EndBuf:w2n buf<=w2n tx).
Let Good:=band_state head bs tx msg fence first region tab log buf.
Local Example copy_registered:forallb(fun k=>call_global_check k(preserves_key k 8)Ys8)(Yaf true::Yi7)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_registered:forallb(fun k=>call_global_check k(preserves_key k 8)Yjx)(Yaf true::Yi7)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yhee(s t:state 64 F)hi:mapped s ->hi+32<dimword 64 ->YxJ s scratchStart hi ->evaluate(Ys8,s)=(None,t) ->Good s ->Good t.
Proof.
intros M End Range Run Gi.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
pose proof(Yddk s t scratchStart hi(proj1 M)End Range Run)as K.
assert(Keys:forall k,List.In k(Yaf true::Yi7) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(YbP _ _(YbL _ 8)_((proj1(forallb_forall _ _))copy_registered _ Kk)s t _(proj1 M)Run). }
refine(Y6V head s t bs tx msg fence first region tab log buf Seed High EndBuf Dom Be _ _ Gi);[intros;apply Keys;now right|intros;apply K;now left].
Qed.
Local Example release_writes_checked:Yqk Yjx=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yhef(s t:state 64 F) (ev:word 64)r:mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->evaluate(Yjx,s)=(r,t) ->Good s ->Good t.
Proof.
intros M Fe Ev Run Gi.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n ev ->memory t a=memory s a).
{ intros a A.
assert(Safe:Yfs Yjx s a).
{ destruct Yax7 as(Calls&Glob&Body).
apply(YCR _ _ _ _ _ _(proj1 M)Ev(YzP _ _ Glob)(Yw9 _ _ Calls)Body).
intros i[<-|[]]E;apply A;rewrite E,Off by lia;lia. }
exact(YhB Yjx s a(proj1 M)Safe(Yjx,s)(reached_root _ _)release_writes_checked r t Run). }
assert(Keys:forall k,List.In k(Yaf true::Yi7) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(YbP _ _(YbL _ 8)_((proj1(forallb_forall _ _))release_registered _ Kk)s t _(proj1 M)Run). }
refine(Y6V head s t bs tx msg fence first region tab log buf Seed High EndBuf Dom Be _ _ Gi);[intros;apply Keys;now right|intros;apply HK;lia].
Qed.
Import Qr6 QKU Ql8 QcE QA9 Qzs QBl Qag Qcl QaG.
Lemma Yheg root(start s t:state 64 F)kind r hi:mapped s ->Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached root start Yef s ->hi+32<dimword 64 -> (forall p u o,(p=Yke \/p=YlQ) ->reached root start p s ->evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u/\(o=None ->YxJ u scratchStart hi)) ->evaluate(Yjz,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Good t.
Proof.
intros M K NC At End Arms Run Flow.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity. }
unfold Yjz in Run;apply(Yawy _ _ _ _ _ _ G)in Run.
pose proof(YbNZ _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in*end.
assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u/\ (o=None ->YxJ u scratchStart hi)).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn& ->)];discriminate Pick];pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm;[apply(Arms Yke u o(or_introl eq_refl)Arm Pick OK)|apply(Arms YlQ u o(or_intror eq_refl)Arm Pick OK)]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
- injection Run as<- <-;exact(proj1(Transfer u(Some q)Pick Flow)).
- destruct(Transfer u None Pick(or_introl eq_refl))as(Gu&Imp).
destruct Flow as[->|(exn& ->)].
+exact(Yhee u t hi(YI _ _ _ _ Pick M)End(Imp eq_refl)Run Gu).
+exfalso;exact(Yni Ys8 ltac:(unfold Ym5;cbn[List.In];tauto)u t exn(eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M))Run).
Qed.
Theorem Yheh root(start s t:state 64 F)kind ev r hi:mapped s ->Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached root start Yef s ->YH ev ->YE s ev ->hi+32<dimword 64 -> (forall p u o,(p=Yke \/p=YlQ) ->reached root start p s ->evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u/\(o=None ->YxJ u scratchStart hi)) -> ((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->evaluate(Yef,s)=(Some r,t) ->Good t.
Proof.
intros M K NC At Fr Act End Arms Flow Run.
pose proof(fun u o=>Yheg root start s u kind o hi M K NC At End Arms)as Keep.
change(evaluate(Seq Yjz Yjx,s)=(Some r,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Yjz,s))as[[q|]u]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv& ->)|(exn& ->)].
+exfalso;exact(YiI Yjz eq_refl _ _ _ Prefix).
+exact(Keep t _ Prefix(or_intror(ex_intro _ exn eq_refl))).
- pose proof(YI _ _ _ _ Prefix M)as Mu.
assert(Ev:YE u ev).
{ unfold YE;rewrite(Yap _ _(proj1 active_writer_table)(Yjz,s)(proj1 M)dispatch_before_release_check None u Prefix);exact Act. }
exact(Yhef u t ev _ Mu Fr Ev Run(Keep u None Prefix(or_introl eq_refl))).
Qed.
End Suffix.
End QcBr.
Module QcBs.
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
Import QN QT QQ QaT QU QZ Qql QaG QaP Qao QUA Ql8 Q84 QBW QRs Qzw Qat.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qc9y Qc3h Qay QcBn QaC Qye QcBp QbOW QcBq QcBr QbS QC0 QA9 QbOV Quz QJ Qn2 Qb1 QbI QzM QaP Qr6 QSd Qzs.
Section Dispatch.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop:word 64).
Let Good:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Theorem Yhei root(start s u t:state 64 F)kind child parent previous rec r hi tab:let builder:=BuilderKeyBuffer buf in Yfh bs pl rows n bo arr tx log builder msg fence first s ->YE s child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybi s parent msg ->mapped u ->Ya u(strlit "child")child ->YE u parent ->Yer u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yad u parent ->holds(suspended_output parent rec)(memory s) -> (memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Good u ->Ya u(strlit "kind")kind ->kind<>n2w 2 ->reached root start Yef u ->hi+32<dimword 64 -> (forall p v,(p=Yke \/p=YlQ) ->reached root start p u ->evaluate(p,u)=(None,v) ->YxJ v scratchStart hi) ->w2n child+280<=w2n parent -> (forall hp old fresh warm,YYf u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->let P:=YfyT bs tx msg((old++fresh)++warm)parent fence in Yje u parent P/\Yvy u P) -> ((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->evaluate(Yef,u)=(Some r,t) ->Yf7 head bs tab ->w2n(YD bs)+64<=w2n tx ->w2n buf<=w2n tx ->band_state head bs tx msg fence first(Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop)tab log buf u ->band_state head bs tx msg fence first(Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop)tab log buf t.
Proof.
intros builder Joint Ch Fr Low Gap Parent M Name Ev Active Buf SO View Pl Bo Gu K NC At High Range Above Sites Flow Run Seed KeyEnd EndBuf B0.
apply(Yheh head bs tx msg fence first tab log buf _ Seed KeyEnd EndBuf root start u t kind parent r hi M K NC At Fr Ev High);[|exact Flow|exact Run].
intros p v o Which Site Arm OK;split;[|intros ->;exact(Range p v Which Site Arm)].
destruct Which as[->| ->].
- pose proof View as V;injection V as Mem Dom Be.
assert(Su:holds(suspended_output parent rec)(memory u))by(now rewrite Mem).
exact(Yhed head s u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop tab Joint Ch Fr Low Gap Parent M Name Active Buf(Ydes u parent rec _ _ _ _ _ _ _ _ _ _ _ _ Su)View Pl Bo(or_introl(proj1 Su))Gu Arm OK Seed KeyEnd EndBuf B0).
- unfold YlQ in Arm,Site.
destruct(Yqs Ydl YuQ _ _ _ ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (proj1 M)Arm OK)as(c&Succ&End).
destruct(YfyU head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop M Fr Above Name Active Pl Bo Gu Sites Succ)as(Gc&Ic&Fields).
injection View as Mem Dom Be.
assert(Zero:Yj c parent 216=Word(n2w 0)).
{ rewrite Fields by(unfold YBe;cbn;tauto).
unfold Yj;rewrite Mem;exact(proj1 SO). }
refine(Yhea head c v YuQ parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop _ tab(or_intror eq_refl) (YI _ _ _ _ Succ M)Fr Ic(or_introl Zero)Pl Bo(or_introl Zero)Gc End OK Seed KeyEnd EndBuf _).
exact(Yhec head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop _ tab M Fr Above Name Active Pl Bo Gu Sites Succ Seed KeyEnd EndBuf B0).
Qed.
End Dispatch.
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
Import QN Qao QQ QaP Qb1 Qn2 Qql QbI Qzw QzM Qat QbOW QdY QZ QT QbRg Q95 QbRh QP5 Qc1 QK4 Qcw QeK QfI QXV Qcp Q2M QrL Qds QbW.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QcA4 Qc9y Qc3h Qay QaC QcBs QbS.
Theorem Yhej {F}(head s t:state 64 F)child rec parent previous kind message result bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop tab:let builder:=BuilderKeyBuffer buf in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped s ->G s ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->Ya6 s child rec ->Yjd s rec parent previous kind message ->kind<>n2w 2 ->w2n child+280<=w2n parent ->YV5 s parent ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybi s parent msg ->Yad s parent ->holds(suspended_output parent rec)(memory s) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ycx s bs tx msg fence first[(parent,previous)] ->YcC s parent previous ->YJV s parent bs pl rows n bo arr tx log builder msg fence first ->Yvf s parent fence -> ((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->evaluate(Yh guestFn_finish_child,s)=(Some result,t) ->Yf7 head bs tab ->w2n(YD bs)+64<=w2n tx ->w2n buf<=w2n tx ->band_state head bs tx msg fence first(Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop)tab log buf s ->band_state head bs tx msg fence first(Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop)tab log buf t.
Proof.
intros builder G M Gs Joint Stack Link Kind Above Saved Fr Low Gap Parent Buf SO Pl Bo C Pk Logs Floor Flow Run Seed KeyEnd EndBuf B0.
assert(OK:result<>Error)by(destruct Flow as[(v& ->)|(v& ->)];discriminate).
destruct(Yg83 s t child rec parent previous kind message result OK(proj1(proj2 Stack))(proj1 Stack)Link Kind Run)as(u&last&At&Ev&Cur&Ch&Ki&Ms&Frame&Dispatch&End&Code&Dom&Mark&MemMark&Off&Size&_).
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
- intros p r[E|[]];injection E as<- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:YcC u parent previous).
{ apply(Yoi s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h&H&B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:Yvf u parent fence)by(unfold Yvf,Yj;rewrite Mem;exact Floor).
pose proof(Y9e u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu(YVC s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu)as Sites.
pose proof Fr as(_&Roof&_);change(w2n parent+280<=2965299200)in Roof.
set(I:=band_state head bs tx msg fence first(Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop)tab log buf).
assert(Iu0:I u).
{ refine(Y6V head s u _ _ _ _ _ _ _ _ _ Seed KeyEnd EndBuf Dom Byte _ _ B0).
- intros;apply Keys;now right.
- intros;now rewrite Mem. }
assert(Gl:I last).
{ refine(Yhei head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop finish_body s s u last kind child parent previous rec result(w2n parent)tab Joint(proj1 Stack)Fr Low Gap Parent Mu Ch Ev Iu Bu SO View Pl Bo Gu Ki Kind At ltac:(change(dimword 64)with 18446744073709551616;lia)_ Above Sites Flow Dispatch Seed KeyEnd EndBuf Iu0).
intros p v Which _ Arm.
exact(Yg82 head s u v child parent previous rec p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Joint(proj1 Stack)Fr Low Gap Parent Mu Ch Iu Bu SO View Pl Bo Gu Above Sites Off Size Which Arm). }
exact(band_state_frame head last t _ _ _ _ _ _ _ _ _(eq_sym End)Gl).
Qed.
End QcBt.
Module QcBu.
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
Import QaC Qc9x QoD Qc3h Qzw Qc9w Qt4 Qat QZ QbS FrameIterationWork Qa5 QaE Qbr QaR QQ QaI Qab Qn6 QaQ QN Qau Qay.
Import QcBk QbRs.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QJ QAm QcK QgB FrameIterationWork QdQ Qn6.
Import Qc9y QoD QbRx Qnf Qzw QbRd Qbfw Qt4 QcM QZ Qge Ql3 QaE Qn2 QQ Qab QaQ QN QbmG QaC Qat QcBm QbmH QcBt Qb1L.
Section Driver.
Local Abbreviation F:=HostMemory.HostMemory.
Context(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address tab:word 64).
Let X:=band_owns(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)bs buf.
Let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let L:=@YhG F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Let I:=(fun x:state 64 F=>YZ x bs tx msg fence first X/\Ypc head x bs tab log buf).
Definition Yhek(x y:state 64 F):Prop:=forall mid ep fin en z result,reached YR(dec_clock x)Ybq mid ->Yl mid=Yl x ->evaluate(epilogue_call,mid)=(None,ep) ->eval ep YlE=Some(ValWord(n2w 0)) ->reached Ybq mid Yf8 ep ->evaluate(Yf8,ep)=(None,fin) ->Yl y=Yl fin ->Yl en=Yl ep ->reached Yf8 ep Qcw.finish_body en -> ((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->evaluate(Qcw.finish_body,en)=(Some result,z) ->G en ->I en ->(exists ptr,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord ptr) /\Yj en ptr 16=panSem.Word(n2w 2)) ->I z.
Theorem Yhel start x y:mapped x ->G x ->L x ->w2n msg+176<=w2n packet ->88<=w2n bs ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->w2n log+YP<=w2n tx ->w2n tx+72<=w2n address ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yf7 head bs tab ->YfY start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x ->YbX start x ->Yfh bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->YeW bs tx msg fence first x ->Yhek x y ->YheX head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop tab x y.
Proof.
intros Mx Gx Live Fit Low Before Key Hi Bt After Addr Pl Bo Seed Sep Bank Joint Read Create mid ep fin en z result Site Frame Epi Test At Arm End Same Visit Flow Eval Gen Ien.
assert(M:mapped mid)by(change(mapped(Yl mid));rewrite Frame;exact Mx).
pose proof(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Frame Gx)as Gm.
assert(Lm:L mid)by(eapply YyH;[exact Frame|exact Live]).
assert(Cut:clock mid<=clock x)by(pose proof(Y55 _ _ _ _ Site)as Hcut;change(clock mid<=clock x-1)in Hcut;lia).
destruct(Ygv3 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x mid ep en M Gm Gen Lm Fit Before After ltac:(lia)Addr Frame Cut Sep Bank Joint Read Epi Test Same)as[(Entry&_)|Tag].
- assert(Men:mapped en)by(change(mapped(Yl en));rewrite Same;exact(YI _ _ _ _ Epi M)).
destruct Entry as(J&child&rec&parent&prev&kind&message&St&Link&Kind&Above&Saved&Fr&Lo&Gap&Parent&Buf&SO&C&Pk&Logs&Floor&Rlog).
exact(Yhej head en z child rec parent prev kind message _ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop tab Men Gen J St Link Kind Above Saved Fr Lo Gap Parent Buf SO Pl Bo C Pk Logs Floor Flow Eval Seed ltac:(lia)Bt Ien).
- exact(Create mid ep fin en z result Site Frame Epi Test At Arm End Same Visit Flow Eval Gen Ien Tag).
Qed.
End Driver.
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
Import Qbm7 Qbxq Q3W Qzw Qbge QbQw Q5H Q7c Qt4 Qbxh QbmL Qbxl Qbxi QbxT Qc7Q Qbgd Q9c Qbiu QXe QbWW Qbm9 QbW Qat QZ QU Qaa QaG QbI Qql Qn2 QQ QK4 QP5 Quz Qcp Qab QrL QaQ QN Qds QdY QbbS.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcA4 Qc9y Qc3h Qay QaC QcBq QbS.
Lemma Yhem(head mid x:S)bs tx msg fence first tab log buf region parent prev:Yl x=Yl(YfL mid parent prev) ->Yf7 head bs tab ->w2n(YD bs)+64<=w2n tx ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf mid ->band_state head bs tx msg fence first region tab log buf x.
Proof.
intros X Seed KeyEnd EndBuf B0.
assert(MemX:memory x=memory mid)by exact(f_equal(@memory _ _)X).
assert(Dom:memaddrs x=memaddrs mid)by exact(f_equal(@memaddrs _ _)X).
assert(Byte:be x=be mid)by exact(f_equal(@be _ _)X).
assert(Names:forall name,List.In name(Yaf true::Yi7) ->FLOOKUP(globals x)name=FLOOKUP(globals mid)name).
{ intros name InK;rewrite(f_equal(@globals _ _)X:globals x=globals(YfL mid parent prev)).
unfold YfL;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yi7,YmO in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
refine(Y6V head mid x _ _ _ _ _ _ _ _ _ Seed KeyEnd EndBuf Dom Byte _ _ B0).
- intros;apply Names;now right.
- intros;now rewrite MemX.
Qed.
Lemma Yhen(before s mid x v:S)o head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first tab child rec parent prev message rest:let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in mapped s ->mapped mid ->G mid ->YrN s mid bs tx msg ->Ygjx s mid child ->YDw bs pl rows n bo arr tx log buf msg fence first s ->Ysr before s child rec parent prev(n2w 2)message rest -> (forall a,w2n rec<=w2n a ->Ygjl child a ->memory mid a=memory s a) ->Yl x=Yl(YfL mid parent prev) ->mapped x ->Ya x(strlit "child")child ->evaluate(Yke,x)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yf7 head bs tab ->w2n(YD bs)+64<=w2n tx ->w2n buf<=w2n tx ->band_state head bs tx msg fence first(Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop)tab log buf mid ->band_state head bs tx msg fence first(Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop)tab log buf v.
Proof.
intros G builder M Mid Gm Replay Safe Parked Return High X Mx Name Arm Flow PlF BoF Seed KeyEnd EndBuf B0.
destruct Parked as(Joint&ev&r&p&pr&tag&m&Stack&Link&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&Chain&Pk&Logs&FloorL&Rlog).
destruct Return as(_&_&_&Fc&Rlo&Rhi&Ahead&Fp&Top&A&R&EnLink).
pose proof Stack as(Ev0&Cur0& (ew&Empty) &Pl);unfold YE in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&_).
pose proof EnLink as(L0&L8&_).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)by(intros a H L;exact(High a ltac:(lia)(YMJ child a Fc(or_intror L)))).
pose proof Safe as(Keep&Keys).
assert(St:Ya6 mid child rec).
{ split;[unfold YE;rewrite Keys by(cbn;tauto);exact A|split;[rewrite Keys by(cbn;tauto);exact R|split]].
- exists ew;rewrite Keys by(cbn;tauto);exact Empty.
- exact(Ygk6 s mid child child Safe Fc(or_introl eq_refl)Pl). }
destruct(Replay(YRv s bs pl rows n bo arr tx log builder msg fence first Joint))as(Reads&Cells).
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
assert(Slot:forall i,i<=232 ->Yj mid parent i=Yj s parent i).
{ intros i L;unfold Yj;apply Hi;destruct Fr as(H&EndP&_);rewrite Yo by(assert(DimBound:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:YV5 mid parent).
{ apply(YdeW s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(YRH mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first St ltac:(lia)Placed(proj1 Jm))as Idx.
assert(MemX:memory x=memory mid)by exact(f_equal(@memory _ _)X).
assert(Ix:Yer x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Dom:memaddrs x=memaddrs mid)by exact(f_equal(@memaddrs _ _)X).
assert(Byte:be x=be mid)by exact(f_equal(@be _ _)X).
assert(Names:forall name,List.In name(Yaf true::Yi7) ->FLOOKUP(globals x)name=FLOOKUP(globals mid)name).
{ intros name InK;rewrite(f_equal(@globals _ _)X:globals x=globals(YfL mid parent prev)).
unfold YfL;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yi7,YmO in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(BufferX:Yad x parent).
{ apply(Yjm mid x parent);[rewrite(f_equal(@globals _ _)X:globals x=globals(YfL mid parent prev));unfold YfL;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yj;rewrite MemX;reflexivity|].
exact(recovery_buffer s mid child parent Safe Fr(or_intror Above)Buf). }
assert(Zero:Yj x parent 216=panSem.Word(n2w 0)).
{ unfold Yj;rewrite MemX;exact(eq_trans(Slot 216 ltac:(lia))(proj1 SO)). }
assert(View:(memory x,memaddrs x,be x)=(memory mid,memaddrs mid,be mid)).
{ rewrite MemX,(f_equal(@memaddrs _ _)X:memaddrs x=memaddrs mid),(f_equal(@be _ _)X:be x=be mid);reflexivity. }
assert(Gx:G x).
{ eapply YvS;[exact Mid|exact Dom|exact Byte|intros;apply Names;now right|apply Names;now left|intros;now rewrite MemX|exact Gm]. }
refine(Yhed head mid x v child parent prev o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop tab Jm(proj1 St)Fr Low Gap Pm Mx Name Ix BufferX(or_introl Zero)View PlF BoF(or_introl Zero)Gx Arm Flow Seed KeyEnd EndBuf _).
exact(Yhem head mid x _ _ _ _ _ _ _ _ _ parent prev X Seed KeyEnd EndBuf B0).
Qed.
End QcBv.
Module QcBw.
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
Import Qbc9 Qbxq Qbxi Q9c Qbiu QbWW QbOW Q95 Qat QZ QA9 Qa2 QU QC0 QXn Ql8 Qaa Qao QaG Qql Qbm QQ QP5 Qcp Qab QN QKH Q84 Qbc8 Qzw QrL QbW.
Open Scope N_scope.
Local Example tail_registered:forallb(fun k=>call_global_check k(preserves_key k 8)push_address)(Yaf true::Yi7)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcA4 Qc9y QcBp Qay Qc3h.
Theorem Yheo(head s t:S)ev rec r bs pl rows n bo arr tx log buf msg fence first region tab:let builder:=BuilderKeyBuffer buf in mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YlW s ev rec ->Yer s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(YJG,s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Yf7 head bs tab ->w2n(YD bs)+64<=w2n tx ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf s ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros builder M Fr Low Gap Bank Ix Run Flow Seed KeyEnd EndBuf B0.
pose proof(proj1 Ix)as(Act&Cur& (empty&Emp) &Stack).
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
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
refine(Y6V head s t _ _ _ _ _ _ _ _ _ Seed KeyEnd EndBuf Dom Be _ _ B0).
- intros k InK;rewrite(f_equal(@globals _ _)End:globals t=globals z),<-G.
apply Keys;apply in_or_app;now right.
- intros;rewrite(f_equal(@memory _ _)End:memory t=memory z);apply W;assumption.
Qed.
Theorem Yhep(head u v:S)child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop region tab:let builder:=BuilderKeyBuffer buf in mapped u ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YhHF head u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first parent previous ->evaluate(YAi,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Yf7 head bs tab ->w2n(YD bs)+64<=w2n tx ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf u ->band_state head bs tx msg fence first region tab log buf v.
Proof.
intros builder Mu Fr Low Gap Above Ch Pl Bo(Gu&Iu&Bank&Cu&Pu&Logs&Fu&ReservedLog&Clear&Capacity)Arm Ok Seed KeyEnd EndBuf B0.
pose proof(Y9e u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu)as Sites.
rewrite create_success_structure in Arm.
destruct(Yqs Ydl YJG _ _ _ ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (proj1 Mu)Arm Ok)as(c&Succ&Tail).
destruct(YfyU head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(Gc&Ic&Fields).
assert(Bc:YlW c parent previous).
{ apply(YAb u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold YBe;cbn in Hit|- *;tauto. }
pose proof(YI _ _ _ _ Succ Mu)as Mc.
refine(Yheo head c v parent previous o bs pl rows n bo arr tx log buf msg fence first region tab Mc Fr Low Gap Bc Ic Tail Ok Seed KeyEnd EndBuf _).
exact(Yhec head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop region tab Mu Fr Above Ch Iu Pl Bo Gu Sites Succ Seed KeyEnd EndBuf B0).
Qed.
End QcBw.
Module QcBx.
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
Import QcC Qjn Qc7S Qbm7 Qbx9 Qc70 Qbxq Qbgj Qhb QoD Qbge Q7c Qc7R Qbgd QXe QbOJ QC8 QbWV QbWW Qbm9 Qat QZ Qag Qjk Qcl Qcw Qye Qvk QbQy QaG QaE QbK QKU QQ Qac QJ Qab QaS QY QN QG QcE QbOV Qt4 Qzw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QU QcBr Qc9y QcBv QcBw Qc3h Qay QaC QbS.
Lemma Yheq input ctxt s0 k start before rest kb head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result tab:w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YBB bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start before ->YkO before en ->YxN before msg -> (exists ws item,Yaz before ws item/\Yaz en ws item) ->YDw bs pl rows n bo arr tx log buf msg fence first en ->Ysr before en child rec parent prev(n2w 2)message rest ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en ->YhG bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)en ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->storage_layout start en bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb ->packet_live en en parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96) ->mapped en ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->reached QG.entry_call start Qcw.finish_body en -> ((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) -> (forall sn mid,Yl sn=Yl en ->evaluate(YcA,sn)=(None,mid) ->returned_deposit en sn mid child message ->Yj mid child 160=panSem.Word(n2w 0) /\ (forall low,YaK low(globals en) ->YaK low(globals mid)) /\ ((exists L,YbK en bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L/\ ~YbK mid bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L) ->False) /\ (exists ws item,Yaz en ws item/\Ych mid ws bs/\Yk9 pl bs msg item/\ YbQ mid ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)) ->YhVr head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result ->Yf7 head bs tab ->w2n(YD bs)+64<=w2n tx ->w2n buf<=w2n tx ->let I:=band_state head bs tx msg fence first(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab log buf in(forall sn mid,reached Qcw.finish_body en YcA sn ->Yl sn=Yl en ->Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->Ya sn(strlit "msg")message ->evaluate(YcA,sn)=(None,mid) ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop mid ->I en ->I mid) ->I en ->I z.
Proof.
intros Pl Bo Bx Prot Safe Caches Parked Target Ge Le Fit Before After Low Ord Layout ParentLive M D Boot Root Result Cache(sn&mid&u&last&Site&Frame&K&Ch&Ms&Pre&Gm&Mm&Records&Replay&High&Keys&Choice&At&Child&Kind&Msg&Shift&Dispatch&End&Mark&Mem&Saved)Outer KeyEnd EndBuf I ProtectPrefix Ie.
pose proof(ProtectPrefix sn mid Site Frame K Ch Ms Pre Gm Ie)as Im.
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(reached_trans _ _ _ _ _ _ Root At)as StartU;rewrite Boot in StartU.
destruct(YeQ input ctxt s0 k _ _ u(strlit "evm_empty")D StartU(or_introl eq_refl))as(e0&Empty0).
pose proof Target as(_&_&_&_&_&_&_&ParentFrame&_).
assert(Arms:forall t o,evaluate(Yjz,u)=(o,t) -> (o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->I t).
{ intros t o PrefixRun Flow.
destruct(YhFy _ en u t child e0 o At Kind Child Empty0 PrefixRun Flow)as(p&v&Name&Which&Seen&Run&FrameV).
set(x:=set_var(strlit "empty")(ValWord e0)u)in*.
assert(Eq:Yl x=Yl u)by reflexivity.
enough(BothEnd:I v)by exact(band_state_frame head v t _ _ _ _ _ _ _ _ _ FrameV BothEnd).
assert(Cell:Yj u child 160=Yj mid child 160).
{ unfold Yj;rewrite(f_equal memory Shift:memory u=memory mid);reflexivity. }
rewrite Cell in Which.
{ destruct Choice as[F|(Z&Ret&Rest)],Which as[(F' &P)|(Z' &P)];try contradiction.
- subst p.
pose proof Parked as(_&ev&r&par&pr&tag&m& (_&_& (empty&Empty) &_) &_).
pose proof Target as(_&_&_&Fr&_&_&_&_&_&Act&_).
assert(Me:mapped sn)by(change(mapped(Yl sn));rewrite Frame;exact M).
assert(Ae:YE sn child)by(change(YE(Yl sn)child);rewrite Frame;exact Act).
assert(Ee:FLOOKUP(globals sn)(strlit "evm_empty")=Some(ValWord empty))by(rewrite(f_equal globals Frame:globals sn=globals en);exact Empty).
destruct(Ygk3 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address en sn mid child message empty(proj1 M)Me(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en sn Frame Ge) (YyH bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)en sn Frame Le)Fit Before After Low Ord Fr Ae Ee Site K Ch Ms Pre)as[Returned|(_&Protect&_)];[exfalso;exact(F(proj1(Cache sn mid Frame Pre Returned)))|].
exact(Yhen before en mid x v o head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first tab child rec parent prev message rest M Mm Gm Replay(Ygk4 en sn mid child Frame Protect)Parked Target High(eq_trans Eq Shift) (path_mapped _ _ _ _ M Seen)Name Run Flow Pl Bo Outer KeyEnd EndBuf Im).
- destruct(Cache sn mid Frame Pre Ret)as(_&Grow&Reduce&Prefix).
destruct Rest as(Live&Setter&Words).
pose proof Prefix as(ws&item&Old&_&_&New).
pose proof(YhHG start before en mid x head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest Bx Prot Safe Caches(ex_intro _ ws(ex_intro _ item(conj Old(proj1 New))))M Mm Gm Setter Parked Target High Words Grow(eq_trans Eq Shift)(YgjT en u x parent prev bs tx msg fence first Eq Saved))as Ready.
pose proof Target as(_&_&_&_&Bottom&Room&Ahead&Fr&Gap&_).
subst p.
refine(Yhep head x v child parent prev o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop _ tab(path_mapped _ _ _ _ M Seen)Fr ltac:(lia)Gap ltac:(lia)Name Pl Bo Ready Run Flow Outer KeyEnd EndBuf _).
exact(Yhem head mid x _ _ _ _ _ _ _ _ _ parent prev(eq_trans Eq Shift)Outer KeyEnd EndBuf Im).
} }
enough(BothEnd:I last)by exact(band_state_frame head last z _ _ _ _ _ _ _ _ _(eq_sym End)BothEnd).
change(evaluate(Seq Yjz Yjx,u)=(Some result,last))in Dispatch;rewrite evaluate_eqn in Dispatch;cbn[evaluate_body]in Dispatch;rewrite fix_clock_evaluate in Dispatch.
destruct(evaluate(Yjz,u))as[[q|]t]eqn:Body in Dispatch.
- injection Dispatch as -> ->;destruct Result as[(rv& ->)|(exn& ->)].
+exfalso;exact(YiI Yjz eq_refl _ _ _ Body).
+exact(Arms last _ Body(or_intror(ex_intro _ exn eq_refl))).
- pose proof(YI _ _ _ _ Body Mu)as Mt.
assert(Ev:YE t parent).
{ unfold YE;rewrite(Yap _ _(proj1 active_writer_table)(Yjz,u)(proj1 Mu)dispatch_before_release_check None t Body);exact(proj1 Saved). }
exact(Yhef head bs tx msg fence first tab log buf _ Outer KeyEnd EndBuf t last parent _ Mt ParentFrame Ev Dispatch(Arms t None Body(or_introl eq_refl))).
Qed.
End QcBx.
Module QcBy.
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
Import QLn Qbm7 QbmF Qc6x QbmI Qc70 Qbbq Qc6z Qbjw Qc7q QoD QbWa QbWZ Qzw Qbfw Qt4 Qc7V QXe QC8 QbWV Qbm9 QZ QT Qaw Qan FrameIterationWork QaE QQ Qa9 Qac Qai QJ Qab QY QN QG Qd2.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QgB Qtn QdU QcBx Qc9y Qc3h Qay QaC QbS QU Qcw Qge Ql3 Qjk Qbge QXe Qbxi Qat.
Definition Yher(start sys head:S)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb tab:Prop:=let I:=band_state head bs tx msg fence first(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab log buf in forall x en child rec parent prev message rest,YBB bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start x ->YDw bs pl rows n bo arr tx log buf msg fence first en ->Ysr x en child rec parent prev(n2w 2)message rest ->reached(Yh guestFn_process_unchecked_system_transaction)sys Qcw.finish_body en ->YcD bs tx msg fence first en child ->Yj en child 112=panSem.Word message ->Yu8 en child rec ->mapped en ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en ->YhG bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)en ->storage_layout start en bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb ->forall sn post,reached Qcw.finish_body en YcA sn ->Yl sn=Yl en ->Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->Ya sn(strlit "msg")message ->evaluate(YcA,sn)=(None,post) ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop post ->I en ->I post.
Theorem Yhes input ctxt s0 k lower sys head x mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let lo:=w2n packet+96 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys Ybq mid ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->Yal bs tx ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->Yl mid=Yl(dec_clock x) ->clock mid<=clock x ->G mid ->YhG bs pl rows n bo arr tx log buf address msg fence first lo mid ->storage_layout start mid bs pl rows n bo arr tx log buf address msg fence first lo kb ->YBB bs pl rows n bo arr tx log buf address msg fence first lo start x ->YeW bs tx msg fence first mid ->YxN mid msg ->YfW mid bs pl rows n bo arr tx log buf address msg fence first lo ->Yf7 head bs tab ->w2n(YD bs)+64<=w2n tx ->w2n buf<=w2n tx ->Yher start sys head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb tab ->let I:=band_state head bs tx msg fence first(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab log buf in forall y ep en z result,evaluate(epilogue_call,mid)=(None,ep) ->eval ep YlE=Some(ValWord(n2w 0)) ->reached Ybq mid Yf8 ep ->evaluate(Yf8,ep)=(None,y) ->Yl en=Yl ep ->reached Yf8 ep Qcw.finish_body en -> ((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->evaluate(Qcw.finish_body,en)=(Some result,z) ->forall ptr,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord ptr) ->Yj en ptr 16=panSem.Word(n2w 2) ->I en ->I z.
Proof.
intros D start G lo main Mstart Sys Path Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib OriginHead OrderK Pl Bo Fit Low Addr X Cut Gmid L Cmid Bx Rmid Clear Logs Outer KeyEnd EndBuf Deposit I y ep en z result Epi Test ArmPath Arm Same Visit Flow Run ptr Ptr Two Ien.
pose proof(path_mapped _ _ _ _ Mstart(reached_trans _ _ _ _ _ _ Sys Path))as Mm.
change(Yl mid=Yl x)in X.
assert(Mx:mapped x)by(change(mapped(Yl x));rewrite<-X;exact Mm).
pose proof(Yn6 bs tx msg fence first mid x(eq_sym X)Rmid)as Ready.
pose proof(YhXB mid x msg(eq_sym X)Clear)as Safe.
destruct(Ygv1 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb x mid ep en Mx(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop mid x(eq_sym X)Gmid) (YjF start mid x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(eq_sym X)Cmid)Bx(Ywm bs pl rows n bo arr tx log buf address msg fence first lo mid(dec_clock x) (eq_sym X)Logs)Fit Before After Low Addr X Epi Test Same)as(M&Ge&Ce&H&R&Cache&_).
pose proof Bx as(Sep&Bank&Joint).
destruct(Y0n start x ep en Bank Test Same H)as(child&rec&parent&prev&kind&message&rest&Target).
pose proof Target as(Chain&Link&_&_&_&_&_&_&_&_&Cur&_&_&Tag&_).
rewrite Cur in Ptr;injection Ptr as<-;rewrite Tag in Two;injection Two as ->.
pose proof(Ygv4 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x mid ep en Mm Gmid Ge L Fit Before After Low Addr X Cut Sep Bank Joint Ready Epi Test Same)as Parked.
pose proof(YhVn start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x mid ep en child rec parent prev(n2w 2)message rest Mm Gmid Ge L Fit Before After Low Addr X Cut Sep Bank Joint Ready Epi Test Same Target)as ParentLive.
pose proof(YgqQ bs pl rows n bo arr tx log buf msg fence first address lo mid ep Mm L Before After Low Addr Epi)as Restore.
pose proof(Yhg x mid en tx msg(YgP x mid tx msg X) (Yhg mid ep en tx msg Restore(YgP ep en tx msg Same)))as Calls.
pose proof(reached_trans _ _ _ _ _ _ Path(reached_trans _ _ _ _ _ _ ArmPath Visit))as Here.
assert(Matched:Yj x child 112=panSem.Word message).
{ apply NNPP;intro Mismatch;apply(YgWV x(proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto. }
assert(Live:YhG bs pl rows n bo arr tx log buf address msg fence first lo en).
{ destruct Ce as(ws&item&L0&_&_&_&_&_&_&prior& (rn&Data) &Base).
exists prior;split;[now exists rn,L0|exact Base]. }
destruct(YhVq x en(set_clock k s0)bs tx msg fence first child rec parent prev message rest(proj1(proj2 Bx))H Calls R(proj1 Ready child(proj1 Chain))Matched Target)as(Loc&Match0&Ex).
refine(Yheq input ctxt s0 k start x rest kb head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result tab Pl Bo Bx H Safe Cache Parked Target Ge Live Fit Before After Low Addr Ce ParentLive M D eq_refl(reached_trans _ _ _ _ _ _ Sys Here)Flow _ _ Outer KeyEnd EndBuf(Deposit x en child rec parent prev message rest Bx Parked Target Here Loc Match0 Ex M Ge Live Ce)Ien).
{ intros sn post Frame Pre Ret.
destruct(YhVq x en(set_clock k s0)bs tx msg fence first child rec parent prev message rest(proj1(proj2 Bx))H Calls R(proj1 Ready child(proj1 Chain))Matched Target)as(LocS&MatchS&ExS).
exact(YhWc kb input ctxt s0 k lower sys head x en sn post bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest D Mstart(Yab guestAst _ s0 D)Sys Here Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib OriginHead OrderK LocS MatchS ExS Parked Target Frame Pre Ge Live Ret Ce). }
exact(YhVs input ctxt s0 k lower sys head x en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest D Mstart(Yab guestAst _ s0 D)Sys Here Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib OriginHead OrderK(proj1(proj2 Bx))H Calls R(proj1 Ready child(proj1 Chain))Matched Parked Target M Ge Live Fit Low Addr Flow Run).
Qed.
End QcBy.
Module QcBz.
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
Import Qbm7 QbmF Qc6x QbmI Qbbq Qbjw Qc7q QoD QbWa QbWZ Qzw Qbfw Qt4 QC8 QbWV Qbm9 QT Qan FrameIterationWork QaE QQ Qa9 Qai QJ Qab QY QN QG Qd2.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QdU Qc9y Qc3h Qay Qcw Qbge Qbxi Qat QcBy QcBu Qb1L.
Theorem Yhet input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let lo:=w2n packet+96 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys YR(dec_clock x) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->Yal bs tx ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->G x ->YhG bs pl rows n bo arr tx log buf address msg fence first lo x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YBB bs pl rows n bo arr tx log buf address msg fence first lo start x ->YeW bs tx msg fence first x ->YxN x msg ->YfW x bs pl rows n bo arr tx log buf address msg fence first lo ->Yf7 head bs tab ->w2n(YD bs)+64<=w2n tx ->w2n buf<=w2n tx ->Yher start sys head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb tab ->Yhek head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop tab x y.
Proof.
intros D start G lo main Mstart Sys Path Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib OriginHead OrderK Pl Bo Fit Low Addr Gx L Cx Bx Rx Clear Logs Outer KeyEnd EndBuf Deposit mid ep fin en z result Site Frame Epi Test At Arm End Same Visit Flow Eval Gen Ien(ptr&Cur&Tag).
assert(Cut:clock mid<=clock x)by(pose proof(Y55 _ _ _ _ Site)as Hcut;change(clock mid<=clock x-1)in Hcut;lia).
exact(Yhes input ctxt s0 k lower sys head x mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb tab D Mstart Sys(reached_trans _ _ _ _ _ _ Path Site)Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib OriginHead OrderK Pl Bo Fit Low Addr Frame Cut(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Frame Gx) (YyH bs pl rows n bo arr tx log buf address msg fence first lo x mid Frame L) (YjF start x mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Cx)Bx(Yn6 bs tx msg fence first x mid Frame Rx) (YhXB x mid msg Frame Clear) (Ywm bs pl rows n bo arr tx log buf address msg fence first lo x mid Frame Logs)Outer KeyEnd EndBuf Deposit fin ep en z result Epi Test At Arm Same Visit Flow Eval ptr Cur Tag Ien).
Qed.
End QcBz.
Module QcC0.
Import Qan Qb8X.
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
Import Qaa Qc9y Qc3h Qc9w Qay QaC QbS.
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
Theorem Yheu(s t:state 64 F)ptr len key st pad frontier ret:mapped s ->G s ->Live s ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->Yb5 s st pad frontier ->w2n frontier<=w2n pl/\w2n frontier<=w2n YG ->evaluate(Yh guestFn_set_code,s)=(Some(panSem.Return ret),t) ->exists en fin hp,reached(Yh guestFn_set_code)s Yjc en/\ mapped en/\G en/\Live en/\ Ya en(strlit "h")hp/\Ya en(strlit "code_len")len/\ Ya en(strlit "code")ptr/\Ya en(strlit "addr")key/\ (forall a,YcJ hp 32 a ->YA hp 32 a) /\ YgpI s en bs tx msg fence first hp/\YfV s en tx msg/\YrN s en bs tx msg/\ YkO s en/\Yr1 s en pl tx/\ evaluate(Yjc,en)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin.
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
exists en,fin,hp;refine(conj Visit(conj(path_mapped _ _ _ _ M Visit)(conj Ge(conj Le(conj Hash(conj Narg(conj _(conj _(conj _(conj P(conj C(conj R(conj _(conj(fun q L(U:w2n q+8<=w2n tx)=>Band q L ltac:(lia))(conj Updates End))))))))))))))).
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
Context(outer:word 64)(Seed:Yf7 head bs outer)(KeyEnd:w2n(YD bs)+64<=w2n log)(Hi:w2n log<=w2n buf)(Bt:w2n buf<=w2n tx).
Let Q:=(fun x y:state 64 F=>Ypc x y bs outer log buf).
Let B:=band_state head bs tx msg fence first(Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop)outer log buf.
Lemma Yhev x y:Yr1 x y pl tx ->Q x y.
Proof.
intros R a W;apply R;destruct Seed as(_&_&Bt0&Tk);destruct W as[H|[->| ->]];try rewrite Yo by(pose proof(w2n_lt tx);lia);lia.
Qed.
Theorem Yhew(s t:state 64 F)ptr len key st pad frontier ret lower:mapped s ->G s ->Live s ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->Yb5 s st pad frontier ->w2n frontier<=w2n pl/\w2n frontier<=w2n YG ->evaluate(root,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->B s -> (forall x y v tab desc hash,reached root s(Yh guestFn_jset)x ->mapped x ->Progress s x hash ->B x ->(forall a,YcJ hash 32 a ->YA hash 32 a) ->Ya x(strlit "t")tab ->Ya x(strlit "key")hash ->Ya x(strlit "value")desc ->Yj x tx 48=panSem.Word tab ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Step x y/\Q x y) -> (forall b x y v hash,(b=Yh guestFn_get_account \/b=Yh guestFn_modify_state_commit) ->reached root s b x ->mapped x ->Progress s x hash ->B x ->Ya x(strlit "addr")key ->evaluate(b,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Step x y/\Q x y) ->Step s t/\B t.
Proof.
intros M Gs Ls Code Len Addr Scratch Low Run Time Bs0 Publish Account.
destruct(Yheu head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor s t ptr len key st pad frontier ret M Gs Ls Code Len Addr Scratch Low Run)as(en&fin&hp&Visit&Me&Ge&Le&Hash&Narg&Ptr&Key&Words&Own&C&R&High&Preserved&Updates&Back).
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
exact(conj(YgpV head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s x y hp Px E)(YIg _ _ _ _ _ _ _ X Y)). }
assert(Move:forall x y,mapped y ->Yl y=Yl x ->I x ->I y).
{ intros x y My E Px;pose proof Px as(((Gx&Lx&_) &_) &_).
apply(Next x y Px);split.
- exact(YgpR head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y E Gx Lx).
- intros a W;exact(f_equal(fun z:state 64 F=>memory z a)E). }
assert(Here:forall x,I x ->B x).
{ intros x(((_&_&_&Pass&_) &_) &W);destruct Bs0 as(Rt&BW).
exact(conj(Pass _ Rt)(YIg _ _ _ _ _ _ _ BW W)). }
assert(Pfin:I fin).
{ refine(Ygpm en I tx ptr len hp Me Move _ _ _ _ fin ret Ts Hash Ptr Narg Updates(conj Initial(Yhev _ _ Preserved))).
- intros x(((Gx&_) &_) &_);destruct(proj1(proj1 Gx))as(h&_&_&_&H&A&Cap&_);exists h;auto.
- intros x y p top Mx Frame Keys Keep Px;pose proof Px as(((Gx&Lx&_) &_) &_).
apply(Next x y Px);split.
+exact(YgpT head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor x y p top Mx Gx Lx Frame Keys Keep).
+apply Yhev;intros q _ Bound;apply(table_older_words _ _ _ _ Frame).
destruct(proj1(proj1 Gx))as(h&_&_&_&H&_&_&BT&TF&FM&MF&FH&_).
pose proof(table_heap_before _ _ _ _ Frame)as PtrHeap.
rewrite(Yde x h p H PtrHeap);lia.
- intros x y v tab desc Hit T K V Slot Px Body.
destruct(AfterCall _ x y v Hit Body)as(Site&Mx&Ty).
exact(Next x y Px(Publish x y v tab desc hp Site Mx(proj1 Px) (Here x Px)Words T K V Slot Body Ty)).
- intros b x y v Which Hit Inh Px Body.
destruct(AfterCall _ x y v Hit Body)as(Site&Mx&Ty).
exact(Next x y Px(Account b x y v hp Which Site Mx(proj1 Px) (Here x Px) (Inh key Key)Body Ty)). }
pose proof(Move fin t(YI _ _ _ _ Run M)Back Pfin)as Last;exact(conj(proj1(proj1 Last))(Here t Last)).
Qed.
End Rule.
End QcC0.
Module QcC1.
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
Import Qct QgW QoD Qzw QbjW Qbmb Qbj7 QbjG Qat QZ QT QU Qan Qao Qni QaE Qcm QQ Qa9 Qac Qai QJ QaW QY QaQ QN Qar QG Qd2 QcC0 QcA2 QcA3 Qc9y Qc3h Qc9z Qc9w Qay QaC QbS QjC QGC Qgy.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation root:=(Yh guestFn_set_code).
Theorem Yhex outer input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhG HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in let Step:=YRW head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in let Progress:=YgpU head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in let region:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let B:=band_state head bs tx msg fence first region outer log buf in Yf7 head bs outer ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->B s ->mapped start ->reached QG.entry_call start main sys ->reached main sys root s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->G s ->Live s ->YCz s child rec bs tx msg ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->Yal bs tx -> (YcL bs key \/Yci s bs tx msg fence first key) ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->Yb5 s st pad frontier ->w2n frontier<=w2n pl/\w2n frontier<=w2n YG ->evaluate(root,s)=(Some(panSem.Return ret),t) -> (forall x y v tab desc hash,reached main sys(Yh guestFn_jset)x ->mapped x ->Progress s x hash ->B x ->YCz x child rec bs tx msg -> (forall a,YcJ hash 32 a ->YA hash 32 a) ->Ya x(strlit "t")tab ->Ya x(strlit "key")hash ->Ya x(strlit "value")desc ->Yj x tx 48=panSem.Word tab ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Step x y/\Ypc x y bs outer log buf) -> (forall x y v hash,reached main sys(Yh guestFn_modify_state_commit)x ->mapped x ->Progress s x hash ->B x ->YCz x child rec bs tx msg ->Ya x(strlit "addr")key ->evaluate(Yh guestFn_modify_state_commit,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Step x y/\Ypc x y bs outer log buf) ->Step s t/\B t.
Proof.
intros D start G Live main Step Progress region B Seed KeyEnd Hi Bt B0 Map Sys Path U P Time Gs Ls Child PL Before After Output Array Floor Sponge Nibble OriginHead Order Sep Fr Rlo Gap Code Len Addr Scratch Low Body Publish Commit.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Path))as M.
pose proof(YaP _ _ _ _ Path)as End;rewrite Body in End;cbn[snd]in End.
assert(Keep:forall x h,Progress s x h ->YCz x child rec bs tx msg).
{ intros x h((_&_&Safe&_&_&Replay) &_);exact(YgpF s x child rec bs tx msg Fr Safe Replay Child). }
refine(Yhew head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor outer Seed KeyEnd Hi Bt s t ptr len key st pad frontier ret lower M Gs Ls Code Len Addr Scratch Low Body(N.le_trans _ _ _ Time End)B0 _ _).
- intros x y v tab desc h Hit Mx Px Bx.
exact(Publish x y v tab desc h(reached_trans _ _ _ _ _ _ Path Hit)Mx Px Bx(Keep x h Px)).
- intros b x y v h Which Hit Mx Px Bx Key Run Ty.
pose proof(reached_trans _ _ _ _ _ _ Path Hit)as Site.
pose proof(Keep x h Px)as Cx.
destruct Which as[->| ->];[|exact(Commit x y v h Site Mx Px Bx Cx Key Run Ty)].
destruct Cx as(St&Buf&Links&Reads);destruct Px as((Gx&Lx&_&Pass&_) &_).
assert(Ready:YcL bs key \/Yci x bs tx msg fence first key).
{ destruct Sep as[K|K];[now left|right;exact(Ycf s x bs tx msg fence first key Pass K)]. }
split;[exact(proj1(Ygpp input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec key v D Map Sys Site U P Time Gx Lx Reads PL Before After Output Array Floor Sponge Nibble OriginHead Order Ready Key Fr Rlo Gap St Buf Links Run))|].
pose proof(Yqa x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop(proj1(proj1 Gx)))as RM.
destruct Bx as(Rt&W);pose proof(YyG _ _ _ _ _ _ Seed W)as Ox.
assert(SB:w2n YG<=w2n bs)by lia.
destruct Ready as[LowKey|Held].
+destruct Reads as(Cache&Idx&_).
assert(Mode:Yec x bs tx key).
{ destruct LowKey as[L|H];[exact(YpH x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first key(conj RM(conj Cache Idx))L)|now left]. }
destruct(Ygl x bs tx key Idx Mode)as(Kp&Kb).
exact(proj2(Yhby input ctxt s0 k x y v lower outer buf log region bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D(reached_trans _ _ _ _ _ _ Sys Site)U P Run Ty RM SB key Kp Kb Key Rt Ox KeyEnd Hi Bt)).
+destruct(YlT x bs tx msg fence first key Held(proj1(proj2 Reads)))as(Tk&Bk).
exact(proj2(Yhc1 input ctxt s0 k x y v lower outer buf log region bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D(reached_trans _ _ _ _ _ _ Sys Site)U P Run Ty RM SB key Tk Bk Key Rt Ox KeyEnd Hi Bt)).
Qed.
End QcC1.
Module QcC2.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QoD Qb8w Qat QZ QT QU QaE QQ Qac QJ Qab Qcv QkQ QjI Qajg QN Qar QCj Qau QG Qae Qfj QcI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb8h Qc3h Qc9w QQm QdS Qay Qaa.
Theorem Yhey {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first(packet:word 64)address off tab key value ret outer:let builder:=BuilderKeyBuffer buf in mapped start ->YhG bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->List.In off[16;48;64] ->Yj s tx off=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->reached QG.entry_call start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->Yb6 s tx ->Yf7 s bs outer ->88<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n buf<=w2n tx ->Ypc s t bs outer log buf.
Proof.
intros builder Ms(prior& (rn&L&N&_&D&_& (hp&old&fresh&warm&Lay) &O&Ext&Cv) &_)Before After Field Slot T K V At Run Fields(_&_&Bt&Tk)Low KeyEnd EndBuf.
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
assert(Above:w2n tx+72<=w2n(Yq r)).
{ rewrite Addr;destruct(YYl off ltac:(cbn in Field|-*;tauto))as(spec&Tin&_&Eq);subst off.
exact(Fields spec _ Tin Slot). }
set(X:=fun(b:word 64)n=>b=bs/\n=w2n tx-w2n bs).
assert(Sep:Yau X r).
{ intros b len0 c k[-> ->]Seg;pose proof(Yue s hp r c k Ready Seg).
unfold YU;lia. }
intros a W.
assert(Bounds:w2n bs<=w2n a/\w2n a+8<=w2n tx/\(w2n a+8<=w2n log \/w2n log+YP<=w2n a)).
{ destruct W as[Hq|[->| ->]];try rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
change(memory(Yl t)a=memory s a);rewrite Ft;change(memory fin a=memory s a).
transitivity(memory en a).
- apply(YIa en fin next r key value rv a(proj1 Rs)Hen(proj2 Span)Me Te Ke Ve Ev).
exists bs,(w2n tx-w2n bs).
refine(conj Low(conj _(conj _(conj(proj1(YfH _ r)Sep _ _(conj eq_refl eq_refl))_))));unfold YA;lia.
- apply Jf;lia.
Qed.
End QcC2.
Module QcC3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QWX Qez QaC Qbjj QoD Qzw Qb8w Qat QZ QT QU Qd8 QvH QaE QQ Qa9 Qac QJ Qab Qcv Qmk QbLm QjI Qajg QN Qar QCj Qau QG Qay QDl Qbx QaT Qae QbA Qa0 Qfj QcI Qc3h Qc9w QQm Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yhez(root:word 64) {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address ret:let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhG F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in mapped s ->G s ->Live s ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->Yal bs tx ->w2n(YD bs)+64<=w2n log ->FLOOKUP(globals s)sk_key=Some(ValWord(YD bs)) ->evaluate(Yh guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->Yf7 head bs root ->w2n(YD bs)+64<=w2n log ->w2n buf<=w2n tx ->88<=w2n bs ->Ypc s t bs root log buf.
Proof.
intros G Live M Gs(prior& (rn&L&Facts) &Pf)PL After Bo Arr Floor(Lo&Hi)Gap Key Run.
pose proof Facts as(_&_&_&_&R&_).
pose proof R as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&Al&Lim&BaseTx&TF&FM&Top&Fit&_&_&_&_&_&Gr&_).
pose proof(w2n_lt hp)as Dim.
destruct(YjL s t(YD bs)ret(proj1 M)Key ltac:(lia)Run)as(Gl&W).
intros(_&_&Bt&Tk)KeyEnd EndBuf Base a Aw;apply W.
destruct Aw as[A|[->| ->]];try rewrite Yo by lia;lia.
Qed.
Theorem Yhf0(root:word 64) {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address:let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhG F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in mapped s ->G s ->Live s ->w2n log+YP<=w2n tx ->Yal bs tx ->Ya s(strlit "k")(YD bs) ->evaluate(Yd5 24 "k",s)=(None,t) ->Yf7 head bs root ->w2n(YD bs)+64<=w2n log ->w2n buf<=w2n tx ->88<=w2n bs ->Ypc s t bs root log buf.
Proof.
intros G Live M Gs(prior& (rn&L&Facts) &Pf)After Order K Run.
pose proof Facts as(_&_&_&_&R&_).
pose proof R as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&Al&Lim&BaseTx&TF&FM&Top&Fit&_&Ts&_&Tx&_).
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
intros(_&_&Bt&Tk)Gap EndBuf Base a Aw.
pose proof(proj2(proj1(proj2 Gs))spec(Yq item)Member(proj2 Slot))as Up.
assert(Above:w2n tx<=w2n(Yq r))by(rewrite Addr;lia).
set(X:=fun(b:word 64)n=>b=bs/\n=w2n tx-w2n bs).
assert(Sep:Yau X r).
{ intros b len c k[-> ->]Seg;pose proof(Yue s hp r c k Ready Seg).
unfold YU;lia. }
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
apply(YIa en fin hp r key(n2w 1)ret a Re Hen Lim Me T Key V Body).
exists bs,(w2n tx-w2n bs).
subst key;destruct Order as(Lo&Hi).
refine(conj Base(conj _(conj _(conj(proj1(YfH _ r)Sep _ _(conj eq_refl eq_refl))_))));[lia|lia|].
unfold YA;destruct Aw as[A|[->| ->]];try rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
Theorem Yhf1(root:word 64) {F}(start head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key ret:let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhG F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in mapped start ->G s ->Live s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Yj s tx 32=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->reached QG.entry_call start(Yh guestFn_jdel)s ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->Yf7 head bs root ->w2n(YD bs)+64<=w2n log ->w2n buf<=w2n tx ->88<=w2n bs ->Ypc s t bs root log buf.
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
pose proof(Yde s hp h0 H H0)as Eq;subst h0.
pose proof(proj2 Sl)as S0;rewrite Slot in S0;injection S0 as Eq;subst tab.
assert(Bound:w2n tx+72<=w2n address)by congruence.
assert(FitLog:w2n log+YP<=dimword 64)by(pose proof(w2n_lt tx);lia).
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct(YfqN QG.entry_call start s t hp log(Yq outer)key rn ret M H Lim FitLog J Cap T K N At Run)as[Same|(en&fin&rv&next&AtE&Ev&Ft&Te&Ke&Aln&Span&Ge&De&Be&Jf)].
{ intros _ _ _ _ q _;now rewrite(f_equal fst Same:memory t=memory s). }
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
intros(_&_&Bt&Tk)KeyEnd EndBuf Base a A.
assert(BoundsA:w2n a+8<=w2n tx/\(w2n a+8<=w2n log \/w2n log+YP<=w2n a)).
{ destruct A as[In0|[->| ->]];try rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
change(memory(Yl t)a=memory s a);rewrite Ft;change(memory fin a=memory s a).
transitivity(memory en a).
- apply W;intros(c&k&Hit&Aw).
pose proof(Yue s hp outer c k Ready Hit).
unfold YA in Aw;lia.
- apply Jf;lia.
Qed.
End QcC3.
Module QcC4.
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
Import QcC3 Qc3h Qc9w Qez Qbjh Qbjn Qbje Qbjk Qbjf QbjH QoD Qzw QbjG QZ QT QU QaE QQ Qa9 QJ Qaj QY QN QG Qay Qbx.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation clear:= (Yh guestFn_destroy_storage).
Theorem Yhf2(root:word 64)input ctxt s0 k head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhG HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let Step:=YRW head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in let Write:=fun x y=>Step x y/\Yj y tx 32=Yj x tx 32/\Ypc x y bs root log buf in mapped start ->mapped s ->reached QG.entry_call start clear s ->G s ->Live s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Yal bs tx ->evaluate(clear,s)=(Some(panSem.Return ret),t) ->Yf7 head bs root ->w2n(YD bs)+64<=w2n log ->w2n buf<=w2n tx ->88<=w2n bs ->Step s t/\Ypc s t bs root log buf.
Proof.
intros D start G Live Step Write Map M Site Gs Ls PL Before After Output Array Floor Order Body Seed KeyEnd EndBuf Base.
assert(Buf:forall x y v,mapped x ->G x ->Live x ->FLOOKUP(globals x)sk_key=Some(ValWord(YD bs)) ->evaluate(Yh guestFn_sk_make,x)=(Some(panSem.Return v),y) ->w2n(YD bs)+64<=w2n log ->Write x y).
{ intros x y v Mx Gx Lx Key Run Gap.
destruct(Ygq3 head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address v Mx Gx Lx PL After ltac:(lia)Array ltac:(lia)Order Gap Key Run)as(A&B&_).
exact(conj A(conj B(Yhez root head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address v Mx Gx Lx PL After ltac:(lia)Array ltac:(lia)Order Gap Key Run Seed KeyEnd EndBuf Base))). }
assert(Mark:forall x y,mapped x ->G x ->Live x ->Ya x(strlit "k")(YD bs) ->evaluate(Yd5 24 "k",x)=(None,y) ->Write x y).
{ intros x y Mx Gx Lx K Run.
destruct(clear_mark head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address Mx Gx Lx After Order K Run)as(A&B&_).
exact(conj A(conj B(Yhf0 root head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address Mx Gx Lx After Order K Run Seed KeyEnd EndBuf Base))). }
assert(Delete:forall x y v tab key,reached QG.entry_call start(Yh guestFn_jdel)x ->mapped x ->G x ->Live x ->Yj x tx 32=Word tab ->Ya x(strlit "t")tab ->Ya x(strlit "key")key ->evaluate(Yh guestFn_jdel,x)=(Some(panSem.Return v),y) ->Write x y).
{ intros x y v tab key Hit Mx Gx Lx Slot T K Run.
destruct(YgqI start head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key v Map Gx Lx PL Before After Output Array Floor Slot T K Hit Run)as(A&B&_).
exact(conj A(conj B(Yhf1 root start head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key v Map Gx Lx PL Before After Output Array Floor Slot T K Hit Run Seed KeyEnd EndBuf Base))). }
pose proof(proj1(proj1 Gs))as(_&_&_&_&_&_&_&BT&_&_&_&_&Bs&Ts&_).
pose proof Ls as(_& (_&_&_&_& (_&_&_&_&_&_& (_&_&_&_&_&_&J&_) &_) &_) &_).
destruct(Ygq0 input ctxt s0 k s clear s bs tx log D Site(reached_root _ _)Bs Ts J BT)as(Key&Gap).
set(P:=fun x:state 64 HostMemory=>forall y:state 64 HostMemory,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Write s y).
assert(Join:forall x y,Write s x ->Write x y ->Write s y).
{ intros x y(A&I&Wx)(B&K&Wy);exact(conj(YgpS head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s x y A B)(conj(eq_trans K I)(fun a C=>eq_trans(Wy a C)(Wx a C)))). }
assert(Lift:forall x,mapped x ->Write s x ->P x).
{ intros x Mx W y E Dom B;pose proof W as((Gx&Lx&_) &_).
apply(Join x y W);split.
- exact(YgpX head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After ltac:(lia)Array ltac:(lia)x y Mx Gx Lx E Dom B).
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
- exact(Lift s M(conj(YgpR head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s s eq_refl Gs Ls)(conj eq_refl(fun _ _=>eq_refl)))). }
destruct(Pt t eq_refl eq_refl eq_refl)as(S&_&W);exact(conj S W).
Qed.
End QcC4.
Module QcC5.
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
Import QbjH QoD Qzw QbjG Qat QZ QT QHZ QHn QU QaE QQ Qac QJ Qab Qaj QbMW QN Qc9w.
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
Theorem Yhf3(outer:word 64) (s t:state 64 F)key ret:mapped s ->G s ->Live s ->Ya s(strlit "addr")key ->evaluate(commit,s)=(Some(panSem.Return ret),t) -> (forall x y v tab value,reached commit s jset x ->mapped x ->Step s x ->Ypc s x bs outer log buf ->Yj x tx 16=Word tab ->Ya x(strlit "t")tab ->Ya x(strlit "key")key ->Ya x(strlit "value")value ->evaluate(jset,x)=(Some(panSem.Return v),y) ->Step x y/\Ypc x y bs outer log buf) -> (forall x y v,reached commit s clear_storage x ->mapped x ->Step s x ->evaluate(clear_storage,x)=(Some(panSem.Return v),y) ->Step x y/\Ypc x y bs outer log buf) ->Step s t/\Ypc s t bs outer log buf.
Proof.
intros M Gs Ls Addr Run Journal Destroy.
set(P:=fun x:state 64 F=>forall y:state 64 F,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Step s y/\Ypc s y bs outer log buf).
assert(Lift:forall x,mapped x ->Step s x ->Ypc s x bs outer log buf ->P x).
{ intros x Mx Sx Wx y E D B;pose proof Sx as(Gx&Lx&_).
split;[|intros a C;rewrite(f_equal fst E:memory y=memory x);exact(Wx a C)].
exact(YgpS head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s x y Sx(YgpX head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor x y Mx Gx Lx E D B)). }
assert(Pt:P t).
{ refine(Y18 s t ret P(proj1 M)_ _ Run _).
- intros x y E D B Px z E' D' B';exact(Px z(eq_trans E' E)(eq_trans D' D)(eq_trans B' B)).
- intros f vs p ls rt Check Lookup x y v Site Eval Inv.
pose proof(path_mapped _ _ _ _ M Site)as Mx.
pose proof(Inv x eq_refl eq_refl eq_refl)as(Sx&Wx).
assert(Next:Step x y/\Ypc x y bs outer log buf ->P(Yl y)).
{ intros(Sy&Wy).
pose proof(YgpS head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s x y Sx Sy)as St.
exact(Lift y(YI _ _ _ _ Eval Mx)St(fun a C=>eq_trans(Wy a C)(Wx a C))). }
apply Next.
change((bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage"))=true)in Check.
apply orb_true_iff in Check as[W|W];apply bool_decide_spec in W;subst f;unfold lookup_code in Lookup.
+rewrite(proj1 lookups)in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
pose proof Sx as(Gx&_);destruct(proj1(proj1 Gx))as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(Yzb s x tx(proj1 M)Site Ts)as(tab&k&value&_&Slot&T&_&V).
exact(Journal x y v tab value Site Mx Sx Wx Slot T(Yyw s x key(proj1 M)Addr Site)V Eval).
+rewrite(proj2 lookups)in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
exact(Destroy x y v Site Mx Sx Eval).
- intros y E D B;split;[|intros a C;now rewrite(f_equal fst E:memory y=memory s)];exact(YgpX head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor s y M Gs Ls E D B). }
exact(Pt t eq_refl eq_refl eq_refl).
Qed.
End Effects.
End QcC5.
Module QcC6.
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
Import Qbjc QbmX QgW QbjJ QbjL QoD Qbj6 Qzw Qbmc Qbj7 QbjG QbgK QT QU Qan Qao Qni QaE Qcm QQ Qa9 Qai QJ QY QN QG Qd2 QcC1 Qc9y Qc3h Qc9z Qay QaC QbS Qat QcC2 QcC4 QcC5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation root:=(Yh guestFn_set_code).
Theorem Yhf4 outer input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhG HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in let Step:=YRW head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in let Progress:=YgpU head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in let region:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let B:=band_state head bs tx msg fence first region outer log buf in Yf7 head bs outer ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->B s ->88<=w2n bs ->mapped start ->reached QG.entry_call start main sys ->reached main sys root s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->G s ->Live s ->YCz s child rec bs tx msg ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->Yal bs tx -> (YcL bs key \/Yci s bs tx msg fence first key) ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->Yb5 s st pad frontier ->w2n frontier<=w2n pl/\w2n frontier<=w2n YG ->evaluate(root,s)=(Some(panSem.Return ret),t) ->Step s t/\B t.
Proof.
intros D start G Live main Step Progress region B Seed KeyEnd Hi Bt B0 Base Map Sys Path U P Time Gs Ls Child PL Before After Output Array Floor Sponge Nibble OriginHead Order Sep Fr Rlo Gap Code Len Addr Scratch Low Body.
refine(Yhex outer input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret D Seed KeyEnd Hi Bt B0 Map Sys Path U P Time Gs Ls Child PL Before After ltac:(lia)Array ltac:(lia)Sponge Nibble OriginHead Order Sep Fr Rlo Gap Code Len Addr Scratch Low Body _ _).
{ intros x y v tab desc hash Site Mx((Gx&Lx&_) &Hash)Bx _ Q T K V Slot Run _.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as At.
destruct(Ygpc start head s x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab hash desc v Map Ls Gx Lx Hash Q PL Before After Output Array Floor Slot T K V At Run)as(Gy&Regions&Records).
pose proof(Ygpa start head s x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab hash desc v Map Ls Gx Lx Hash Q Before After Slot T K V At Run)as Ly.
destruct(YgpE start x y bs pl rows n bo arr tx log buf msg fence first packet address 48 tab hash desc v Map Lx Before After ltac:(cbn;tauto)Slot T K V At Run)as(Safe&Replay&Preserved).
split;[|exact(Yhey start x y bs pl rows n bo arr tx log buf msg fence first packet address 48 tab hash desc v outer Map Lx Before After ltac:(cbn;tauto)Slot T K V At Run(proj2(proj1(proj2 Gx))) (YyG _ _ _ _ _ _ Seed(proj2 Bx))Base KeyEnd Bt)].
exact(conj Gy(conj Ly(conj(YMS x y Safe)(conj Regions(conj Records Replay))))).
}
intros en fin rv hash Site Me((Ge&Le&_&ToEntry&_) &_)Ben Ce Ke Run _.
assert(Keep:forall x,Step en x ->YCz x child rec bs tx msg).
{ intros x(_&_&Safe&_&_&Replay);exact(YgpF en x child rec bs tx msg Fr Safe Replay Ce). }
refine(Yhf3 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After ltac:(lia)Array ltac:(lia)outer en fin key rv Me Ge Le Ke Run _ _).
- intros x y v tab value Hit Mx Sx Wx Slot T K V Eval.
pose proof Sx as(Gx&Lx&_&ToJournal&_).
assert(Ready:YcL bs key \/Yci x bs tx msg fence first key).
{ destruct Sep as[K0|K0];[now left|right].
exact(Ycf en x bs tx msg fence first key ToJournal(Ycf s en bs tx msg fence first key ToEntry K0)). }
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Here.
destruct(Ygpy start head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key value v Map Gx Lx Ready PL Before After Output Array Floor Slot T K V(reached_trans _ _ _ _ _ _ Sys Here)Eval)as(Gy&Ly&Regions&Records).
destruct(YgpE start x y bs pl rows n bo arr tx log buf msg fence first packet address 16 tab key value v Map Lx Before After ltac:(cbn;tauto)Slot T K V(reached_trans _ _ _ _ _ _ Sys Here)Eval)as(Safe&Replay&Preserved).
split;[|exact(Yhey start x y bs pl rows n bo arr tx log buf msg fence first packet address 16 tab key value v outer Map Lx Before After ltac:(cbn;tauto)Slot T K V(reached_trans _ _ _ _ _ _ Sys Here)Eval(proj2(proj1(proj2 Gx))) (YyG _ _ _ _ _ _(YyG _ _ _ _ _ _ Seed(proj2 Ben))Wx)Base KeyEnd Bt)].
exact(conj Gy(conj Ly(conj(YMS x y Safe)(conj Regions(conj Records Replay))))).
- intros x y v Hit Mx Sx Eval;pose proof Sx as(Gx&Lx&_).
exact(Yhf2 outer input ctxt s0 k head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address v D Map Mx(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Site Hit))Gx Lx PL Before After Output Array Floor Order Eval Seed KeyEnd Bt Base).
Qed.
End QcC6.
Module QcC7.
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
Import QgW Qbjq Qbgj QoD Qzw QdU Q7c Qbj7 Qbjp QZ QT Qcw Qan Qao QaE QQ Qa9 Qai QJ QY QN QG Qae Qbs Qd2.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcC6 Qc9y QcA4 Qc3h Qay QaC QbS Qat Qaa.
Theorem Yhf5 outer input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhG HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in let B:=band_state head bs tx msg fence first(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)outer log buf in Yf7 head bs outer ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->B en ->88<=w2n bs ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->mapped en ->G en ->Live en ->YCz en child rec bs tx msg ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->Yal bs tx ->YcD bs tx msg fence first en child ->Yj en child 112=panSem.Word message ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->returned_deposit s en mid child message ->B mid.
Proof.
intros D start G Live main B Seed KeyEnd Hi Bt B0 Low Map Base Sys Path U P Time M Ge Le Child PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg Fr Rlo Gap Ret.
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
assert(Bx:B x).
{ destruct B0 as(Rt&W);split;[exact(Res _ Rt)|].
intros q A0;rewrite<-(W q A0);apply(table_older_words _ _ _ _ Heap).
destruct(proj1(proj1 Ge))as(h&_&_&_&Ptr&_&_&BT&TF&FM&MF&FH&_).
pose proof(table_heap_before _ _ _ _ Heap)as H0.
unfold Yn in Ptr,H0;rewrite Ptr in H0;injection H0 as<-.
destruct Seed as(_&_&Bt0&Tk);destruct A0 as[Inside|[->| ->]];try rewrite Yo by(pose proof(w2n_lt tx);lia);lia. }
destruct(Yhf4 outer input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec hp len key Yc2 Yc1 YG rv D Seed KeyEnd Hi Bt Bx Low Map Sys Hit U P Time Gx Lx Cx PL Before After Output Array Floor Sponge Nibble OriginHead Order Sep Fr Rlo Gap Code Len Addr Scratch(conj Sponge(N.le_refl _))Body)as(_&By).
refine(Y6V head y mid bs tx msg fence first _ outer log buf Seed ltac:(lia)Bt Dom Byte _ _ By).
- intros;now rewrite(f_equal snd Back:globals mid=globals y).
- intros;now rewrite(f_equal fst Back:memory mid=memory y).
Qed.
End QcC7.
Module QcC8.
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
Import QbXJ Qxk Q3W QoD Qzw Qb3 Qt4 Qat QT QU QPZ Q71 QDL QW7 Qao QaG QrP QaE QQ Qab QjZ QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcA4 Qc9y Qc9z QcBj Qc3h Qbgh Qb4m Qc9w Qay QaC QbS.
Section Handler.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@YhG F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Context(tab:word 64)(Seed:Yf7 head bs tab)(Bs:88<=w2n bs)(Key:w2n(YD bs)+64<=w2n log) (Hi:w2n log<=w2n buf)(Bt:w2n buf<=w2n tx).
Let region:=Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop.
Let I:=band_state head bs tx msg fence first region tab log buf.
Lemma Yhf6(s t:state 64 F)child:YH child ->YOA s t child ->I s ->I t.
Proof.
intros Fr C B0;pose proof C as(Keys&D&B&_).
refine(Y6V head s t bs tx msg fence first region tab log buf Seed ltac:(lia)Bt D B _(Ygjr s t child Fr C)B0).
intros;now rewrite Keys.
Qed.
Lemma Yhf7(s t:state 64 F):w2n msg+176<=w2n packet ->G s ->Live s ->Ycc s t bs tx msg fence first ->YJK s t log ->I s ->I t.
Proof.
intros Fit Gs Ls Pres Pass(Rm&Km).
pose proof(YyG _ _ _ _ _ _ Seed Km)as Em.
assert(Order:w2n tx<=w2n packet+96)by(edestruct Rm as(_&_&_&_&_&_&_&_&Tx&Gap&_);lia).
pose proof(YheT s t bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96)_ tab buf Ls(proj2(proj1(proj2 Gs)))Order Bs ltac:(lia)Hi Bt Em Rm Pass)as K.
exact(conj(Pres _ Rm)(YIg _ _ _ _ _ _ _ Km K)).
Qed.
Theorem Yhf8(s en z h last t:state 64 F)child err empty:mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YH child ->YE s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->Yl en=Yl s ->evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->Yl h=Yl z ->Ya h(strlit "err")err ->evaluate(Yf1B,h)=(None,last) ->Yl t=Yl last ->I s ->I t.
Proof.
intros M Gs Ls Fit Before After Low Ord Fr Act Empty Pre Run Caught Err Handler End Is.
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
exact(Yhf6 u t child Fr Change(Yhf7 h u Fit Gh Lh Pres Pass(Yhf6 s h child Fr Fee Is))).
Qed.
End Handler.
End QcC8.
Module QcC9.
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
Import Qbgh QbXK Qbgi QoD Qzw Qt4 Qat QZ QT QU Qjk Qcw Qao QaG QaE QQ QJ Qab QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition returned_deposit {F}(s en mid:state 64 F)child message:Prop:=Yj en child 160=panSem.Word(n2w 0) /\ exists d done rv,reached finish_body s(Yh guestFn_create_finish)d/\ Ya d(strlit "child")child/\Ya d(strlit "msg")message/\Yl d=Yl en/\ evaluate(Yh guestFn_create_finish,d)=(Some(panSem.Return rv),done) /\Yl mid=Yl done.
Import QcC8 Qc9y Qc3h Qay QaC QbS.
Section Prefix.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@YhG F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Context(tab:word 64)(Seed:Yf7 head bs tab)(Bs:88<=w2n bs)(Key:w2n(YD bs)+64<=w2n log) (Hi:w2n log<=w2n buf)(Bt:w2n buf<=w2n tx).
Let region:=Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop.
Let I:=band_state head bs tx msg fence first region tab log buf.
Theorem Yhf9(s en mid:state 64 F)child message empty:code s=Yi ->mapped en ->G en ->Live en ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YH child ->YE en child ->FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->reached finish_body s YcA en ->Ya en(strlit "kind")(n2w 2) ->Ya en(strlit "child")child ->Ya en(strlit "msg")message ->evaluate(YcA,en)=(None,mid) ->I en ->returned_deposit s en mid child message \/I mid.
Proof.
intros Code Me Ge Le Fit Before After Low Ord Fr A E Path K Ch Ms Pre Ien.
destruct(classic(Yj en child 160=panSem.Word(n2w 0)))as[Zero|Fail].
2:{ right;destruct(YgMZ head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address en mid child Me Ge Le Fit Before After Low Ord K Ch Fail Pre)as((Gm&Pres) & (High&Keys&_) &Replay&Records&Pass).
exact(Yhf7 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address tab Seed Bs Key Hi Bt en mid Fit Ge Le Pres Pass Ien). }
destruct(Ygk1 _ _ _ _ _ _ Path Code K Ch Ms Zero Pre)as(d&done&Site&C&M&Same& [(rv&Run&End)|(err&h&last&Run&_&Err&H&Handler&End)]).
- left;split;[exact Zero|exists d,done,rv;exact(conj Site(conj C(conj M(conj Same(conj Run End))))) ].
- right;exact(Yhf8 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address tab Seed Bs Key Hi Bt en d done h last mid child err empty Me Ge Le Fit Before After Low Ord Fr A E Same Run H Err Handler End Ien).
Qed.
End Prefix.
End QcC9.
Module QcCA.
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
Import Qbgj QoD Qzw Qbge QbQw QdU Qt4 Qbj7 QbgK Qat QZ QT Qcw Qan QaG QaE QQ Qa9 Qai QJ Qab QN QG Qd2.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcC7 QcBy QcC9 Qc9y Qc3h Qay.
Theorem YhfA input ctxt s0 k lower sys head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhG HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->Yal bs tx ->Yf7 head bs tab ->88<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->w2n msg+176<=w2n packet ->w2n tx+72<=w2n address ->Yher start sys head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb tab.
Proof.
intros D start G Live main Map Base Sys Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Seed Bs KeyEnd Hi Bt Fit Addr before s child rec parent prev message rest Bx(J&ev&r&p&pr&kind&m&Stack&_) (_&_&_&Fc&Rlo&Rhi&Above&Fp&Top&A&Cur&Link)Path Loc Msg _ M Gs Ls _ en mid Site Frame K Ch Ms Pre Gm Is.
pose proof(YyH bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)s en Frame Ls)as Le.
pose proof(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Frame Gs)as Ge.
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
pose proof(band_state_frame head s en _ _ _ _ _ _ _ _ _ Frame Is)as Ie.
pose proof Stack as(_&_& (empty&Empty) &_).
assert(Ae:YE en child)by(unfold YE;now rewrite Gl).
destruct(Yhf9 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address tab Seed Bs KeyEnd Hi Bt s en mid child message empty(proj1 M)Me Ge Le Fit Before After ltac:(lia)Addr Fc Ae ltac:(now rewrite Gl)Site K Ch Ms Pre Ie)as[Ret|Done];[|exact Done].
exact(Yhf5 tab input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message D Seed KeyEnd Hi Bt Ie Bs Map Base Sys Path Unp P Time Me Ge Le Ce PL Before After Output Array Floor Sponge Nibble OriginHead Order Loce ltac:(unfold Yj;rewrite Mem;exact Msg)Fc Rlo Rhi Ret).
Qed.
End QcCA.
Module QcCB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qbkl QblH QbiY Qbbt Qy7 QbRx Qnf QbiF QbiL Qbfw Qbie Qbis Qbig Qbip Qbik Qbbp Qbii QC8 QbWV QbmA QcM Qat QT Qgi Qan QaF FrameIterationWork QaG QyX QaE Qn2 QfJ QsP Qbd Qai QJ Qab QY QN QG Qay QdS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Import Parameters SourceSemantics.
Import QcA5 QcAE Qc9y Qc3h Qay QaJ.
Import ListNotations.
Theorem YhfB input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yb6 s tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->eval s Yar=Some(ValWord(n2w 71)) ->evaluate(Yz,s)=(None,t) ->YeW bs tx msg fence first s ->Yf7 head bs tab ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf s ->band_state head bs tx msg fence first region tab log buf t.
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
intros Seed KeyGap LogBuf EndBuf Old.
exact(Yhc3 input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak first(n2w 0)address lo L0 head region tab buf D Root Site U P Time Floor Order Before After N Lim Ptr Tgt TK Fields Lo J Ix L Seed KeyGap LogBuf EndBuf Old LiveRows Fetch Call).
Qed.
Theorem YhfC input ctxt s0 k sys lower(x t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:let s:=dec_clock x in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yb6 x tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbX start x ->Yfh bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->YeW bs tx msg fence first x ->Yf7 head bs tab ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->YhcK[71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf ->YhcK[93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf.
Proof.
intros s D start main Sys At U P Time Floor Fields Before After Layout Sep Bank Live Read Seed KeyGap LogBuf EndBuf(Fin&Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
destruct(N.eq_dec(w2n op)71)as[Hit|Ne].
2:{ refine(Disp pc u op Site Fetch Cheap Arith Writers _ Call End Ia).
intros[E|Bad];[congruence|contradiction]. }
assert(Eq:Yl en=Yl x)by reflexivity.
pose proof(Yay _ _ _ _ Site)as Clock.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(YhfB input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab D Sys(reached_trans _ _ _ _ _ _ At Site)U P Time Floor _ Before After(YjF start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout) (YAR start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq(YtZ start x en Eq Le Bank)Sep) (YpD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live)Fetch Call(Yn6 bs tx msg fence first x en Eq Read)Seed KeyGap LogBuf EndBuf Ia).
change(Yb6(Yl en)tx);rewrite Eq;exact Fields.
Qed.
End QcCB.
Module QcCC.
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
Import QeK QfI QaQ Qau QaL QJN QbSt QbB6 QaT.
Import ListNotations.
Import BBCopy QnS QbTl QbSt Qat QT Qcq QaF QQ QaI Qac Qai QJ QY QN QG Qae.
Import Qay QbDV Q2D Qc9y Qc9w Qc3h Qp7.
Lemma YhfD {F}(s:state 64 F)ev rec l bs tx msg fence first hp region:YcC s ev rec ->Yj s ev 88=panSem.Word l ->Ykp s bs tx msg fence first ev ->YZ s bs tx msg fence first region ->Yn s hp ->YHa s ev l hp(fun a=>w2n a+8<=w2n tx \/YfOL s hp bs tx msg region a).
Proof.
intros(tab&keys&nodes&ord&max&size&stride&_&_&_& (l0&data&count&cap&Slot&Vec&Low&Top&Pos&Fit&Gap&_) &_)L Res Lay Hs.
rewrite L in Slot;injection Slot as<-.
pose proof(YfOM s hp bs tx msg fence first region Lay Hs)as Below.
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
destruct(YfGI s bs tx msg fence first owns data _ Rt O Above)as(h&old' &fresh' &warm' &H&B1&B2&B3&Ready&Apart).
assert(Rl:forall r,List.In r((old++fresh)++warm) ->Ybj s hp r)by(intros r I;exact(proj1(proj1 Gr r I))).
assert(E1:old=old').
{ apply(Y3b s s hp h bs _ _ _ eq_refl L1 B1);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;left;exact I. }
assert(E2:fresh=fresh').
{ apply(Y3b s s hp h tx _ _ _ eq_refl L2 B2);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;right;exact I. }
assert(E3:warm=warm').
{ apply(Y3b s s hp h msg _ _ _ eq_refl L3 B3);intros r I;[apply Rl|apply Ready];apply in_or_app;right;exact I. }
subst old' fresh' warm'.
exact(Apart a A).
Qed.
Theorem YhfE start sys head s t lower op bs pl rows n bo arr tx log buf address msg fence first lo owns tab:let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yve start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->160<=op<=164 ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->w2n(YD bs)+64<=w2n tx ->log_ready s bs tx msg fence first ->Yf7 head bs tab ->w2n buf<=w2n tx ->band_state head bs tx msg fence first owns tab log buf s ->band_state head bs tx msg fence first owns tab log buf t.
Proof.
intros main builder M Base U P Root Path At Time Funding Range Fetch Call After Ready Seed EndBuf(Group&Old).
pose proof Group as(hp&os&fs&wm&H&_&_&Bt&_).
destruct(YYo start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time Funding)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(proj1(proj1(proj1 X)))as E.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Path At))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(YhfD s ev rec l bs tx msg fence first hp _(proj1(proj1(proj2 X))) (proj2(proj2(proj2 X))) (Ready ev E)Group H)as Storage.
destruct(Yvr s ev Buf Arena(Copy ev E))as(H32&H64&Gas&Align&_).
pose proof(Y7R start s t root stack ev rec tail l op _ _ hp _ Storage M Site Range Fetch Ms N X Buf Arena(Ybs _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call)as Foot.
pose proof Foot as(St&Bs&Ts&Keep&High&top&Pt&Al&Span).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
split.
- apply(YewI s t bs tx msg fence first hp top _ Group H Pt Al Span Bs Ts Dom Byte).
intros o f w O F0 W G a A;apply Keep;right;exists o,f,w;auto.
- apply(YIg head s t bs tab log buf Old).
intros a A;apply Keep;left.
destruct Seed as(_&_&BaseTab&Key).
destruct A as[Inside|[-> | -> ]];try rewrite Yo by(pose proof(w2n_lt tx);lia);lia.
Qed.
Import QbbH QcAE FrameIterationWork Qab.
Lemma YhfF start sys head x y lower bs pl rows n bo arr tx log buf address msg fence first lo owns tab:let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YR(dec_clock x) ->lower<=clock(snd(evaluate(main,sys))) ->Yve start head x lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n(YD bs)+64<=w2n tx ->log_ready x bs tx msg fence first ->Yf7 head bs tab ->w2n buf<=w2n tx ->YhcK[93;160;161;162;163;164]head x y bs tx msg fence first owns tab log buf ->YhcK[93]head x y bs tx msg fence first owns tab log buf.
Proof.
intros main M Base U P Root Path At Time Funding Low Ready Seed EndBuf(Fin&Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
destruct(N.le_gt_cases 160(w2n op))as[L|L];[destruct(N.le_gt_cases(w2n op)164)as[R|R]|].
- assert(Rdy:log_ready en bs tx msg fence first).
{ intros ev E l data cap Slot Data Cap Small LowD.
destruct(Ready ev E l data cap Slot Data Cap Small LowD)as(Away&region&Rt&O).
split;[exact Away|exists region;split;[exact(YTu x en bs tx msg fence first region eq_refl Rt)|exact O]]. }
exact(YhfE start sys head en u lower(w2n op)bs pl rows n bo arr tx log buf address msg fence first lo owns tab M Base U P Root Path(reached_trans _ _ _ _ _ _ At Site)Time Funding(conj L R)Fetch Call Low Rdy Seed EndBuf Ia).
- exact(Disp pc u op Site Fetch Cheap Arith Writers ltac:(cbn[List.In]in Other|- *;intuition lia)Call End Ia).
- exact(Disp pc u op Site Fetch Cheap Arith Writers ltac:(cbn[List.In]in Other|- *;intuition lia)Call End Ia).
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
Import QaC Qc9z QcBj Qc9x QcC QoD Qc3h Qzw Qc9w Qb3 Qt4 Qbpw Qat QZ QbS FrameIterationWork Qa5 Qcs QaE Qbr QaR QQ QaI Qb8 Qac Qab Qcv Qdi Qn6 QaQ QN Qau Qay Quu Qb6T Qcy.
Open Scope N_scope.
Local Opaque Yi evaluate.
Definition cache_safe_row {F}(last:state 64 F)row:=forall ws item,Yaz last ws item ->Yau(YV row)item.
Lemma YhfG {F}(s t:state 64 F)bs tx msg fence first owns buf:YZ s bs tx msg fence first(band_owns owns bs buf) ->memory t=memory s ->YeZ t bs(YCH buf).
Proof.
intros(h&os&fs&ws&_&_&_&_&_&_&_&_&_&_&O&_&_&G&_)Mem hp items B Ready q I b n Seg.
destruct(Yevw s t bs _ _ _(fun _ _=>ltac:(unfold Yj;now rewrite Mem))B O q I)as(r&Ir&E).
assert(J:List.In r((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;exact Ir).
destruct(proj1 G r J)as(R&Apart).
assert(r=q).
{ rewrite<-(Yrl s h r R),<-(Yrl t hp q(YaQ t hp q(Ready q I))),E.
unfold YC0,YPF,Yj;now rewrite Mem. }
subst r;exact(Apart _ _ b n(or_intror(conj eq_refl eq_refl))Seg).
Qed.
Section Driver.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address tab:word 64).
Let X:=band_owns(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)bs buf.
Let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let L:=@YhG F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Let I:=(fun x:state 64 F=>YZ x bs tx msg fence first X/\Ypc head x bs tab log buf).
Theorem YhfH endrun ret lower:mapped head ->evaluate(driver,head)=(Some(panSem.Return ret),endrun) ->lower<=clock endrun ->w2n msg+176<=w2n packet ->88<=w2n bs ->w2n(YD bs)<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->w2n log+YP<=w2n tx ->w2n tx+72<=w2n address ->Yf7 head bs tab ->YaV head bs tx msg fence first X -> (forall x,Qbr.driver_prefix head x ->Yan Yaq x=true ->lower<clock x ->G x/\L x) -> (forall x y,Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<clock y ->I x ->I y) ->Ypc head endrun bs tab log buf/\YeZ endrun bs(YCH buf).
Proof.
intros Mh Run Time Fit Low Key Hi Bt After Addr Seed Tables Ready Step.
assert(Prefix:forall x,Qbr.driver_prefix head x ->Yan Yaq x=true ->lower<clock x ->I x).
{ intros x P;induction P as[|a b P IH On Iter];intros Again Lt.
- split;[exact(Ya3 head(Yc8 head)bs tx msg fence first eq_refl X(YAe head bs tx msg fence first X Tables))|intros u _;reflexivity].
- pose proof(evaluate_clock _ _ _ _ Iter)as T;change(clock b<=clock a-1)in T.
exact(Step a b P On Iter Again Lt(IH On ltac:(lia))). }
destruct(Yh2M head endrun ret(proj1 Mh)Run)as(x&mid&ep&fin&Pr&On&Lt&Frame&Epi&Root&End).
destruct(Ready x Pr On ltac:(lia))as(Gx&Live).
destruct(Prefix x Pr On ltac:(lia))as(Rt&Words).
pose proof(path_mapped _ _ _ _ Mh(Yck head x Pr))as Mx.
assert(M:mapped mid)by(change(mapped(Yl mid));rewrite Frame;exact Mx).
pose proof(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Frame Gx)as Gm.
assert(Lm:L mid)by(eapply YyH;[exact Frame|exact Live]).
assert(Rm:YZ mid bs tx msg fence first X)by exact(Ya3 x mid bs tx msg fence first Frame X Rt).
assert(Km:Ypc head mid bs tab log buf)by(change(Ypc head(Yl mid)bs tab log buf);rewrite Frame;exact Words).
pose proof(YyG _ _ _ _ _ _ Seed Km)as Em.
pose proof Em as(_&_&Td&Tk).
destruct(Yf17 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address mid ep M Gm Lm Fit ltac:(lia)After ltac:(lia)Addr Epi)as((_&Pres) &_&_&_&Pass).
assert(Order:w2n tx<=w2n packet+96)by(destruct Rt as(_&_&_&_&_&_&_&_&Tx&Gap&_);lia).
pose proof(YheT mid ep bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)X tab buf Lm(proj2(proj1(proj2 Gm)))Order Low Key Hi Bt Em Rm Pass)as K.
assert(Mem:memory endrun=memory ep)by exact(eq_trans(f_equal(@memory _ _)End)(YNJ ep fin Root)).
split.
- intros u H;rewrite Mem,(K u H);exact(Km u H).
- exact(YhfG ep endrun bs tx msg fence first _ buf(Pres X Rm)Mem).
Qed.
End Driver.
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
Import Qc6V QT Qb1L QaG QawN QaN Qbo6 QaI Qai QawM Qee Qaf Qbo7 QJ Qcf Qfp QY QN QG Q1u.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import panLang.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Lemma YhfI input ctxt s0 k lower sys after tailfin launch launched child head:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start body sys ->reached body sys YaA after ->evaluate(YaA,after)=(Some(panSem.Return(ValWord child)),tailfin) ->reached YaA after Yce launch ->evaluate(Yce,launch)=(Some(panSem.Return(ValWord child)),launched) ->YE launch child ->Yko launch child ->reached Yce launch driver head ->lower<=clock launch ->exists post,evaluate(preparation,after)=(None,post) /\reached YaA after prepared post/\ lower<=clock post/\(forall a,w2n a<scratchStart ->memory head a=memory post a).
Proof.
intros D start U P Root At Run Visit Call Active Quiet Head Time.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YJ _ _ C _ _ Root)as Cs.
pose proof(YJ _ _ Cs _ _ At)as Ca.
destruct(YhVJ after head Ca(reached_trans _ _ _ _ _ _ Visit Head))as(x&Site).
destruct(Ygyp after x Ca Site)as(post&E).
assert(R:reached YaA after prepared post).
{ change(reached(Seq panLang.Skip(Seq preparation prepared))after prepared post).
eapply reached_child;[|apply seq_right_run;exact E].
eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
change(evaluate(Seq panLang.Skip(Seq preparation prepared),after)=(Some(panSem.Return(ValWord child)),tailfin))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Run.
change(evaluate(Seq preparation prepared,after)=(Some(panSem.Return(ValWord child)),tailfin))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,E in Run.
destruct(Yg9 _ _ _ _ root_frame_launch_path _ _ _ _ _(reached_root prepared post)Run)as(u&z&Path&V&_&Actual).
assert(u=launch)by exact(Ygyn sys u launch Cs(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ R V))(reached_trans _ _ _ _ _ _ At Visit)).
subst u.
assert(Un:YC QG.entry_call start(lower+1))by(intros p y f args prog0 ls sh C0 S0 A0 E0 B0 Arenas;exact(U p y f args prog0 ls sh C0 S0 A0 E0 ltac:(lia)Arenas)).
assert(Pn:YB QG.entry_call start(lower+1))by(intros tag y sp fp S0 B0;exact(P tag y sp fp S0 ltac:(lia))).
pose proof(reached_trans _ _ _ _ _ _ Root At)as G.
assert(T:lower<=clock post)by(pose proof(Y55 _ _ _ _ V);lia).
destruct(YeFA input ctxt s0 k lower post launch D Un Pn(reached_trans _ _ _ _ _ _ G R)T Path)as(_&Words).
destruct(YeFB input ctxt s0 k lower launch launched child D Un Pn(reached_trans _ _ _ _ _ _ G Visit)Time Active Call)as(en&mid&rv&h&last&out&Entry&In&Init&H&From&Drive&End&Saved).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as L.
assert(h=head)by exact(YXt sys h head Cs(reached_trans _ _ _ _ _ _ L H)(reached_trans _ _ _ _ _ _ L Head)).
subst h;exists post;split;[exact E|split;[exact R|split;[exact T|]]].
intros a A;exact(eq_trans(Saved Quiet a A)(Words a A)).
Qed.
End QcCE.
Module QcCF.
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
Import Qb7z Qc9x Qc9w Qbk QZ Qaa Qcv QaQ QN Qau QaT Quu Qb6T Qcy Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Definition YhfJ {F}(s:state 64 F)bs buf:=forall t:state 64 F,(forall x,w2n x<scratchStart ->memory t x=memory s x) ->YeZ t bs(YCH buf).
Lemma YhfK {F}(s:state 64 F)bs tx msg fence first owns buf:YZ s bs tx msg fence first(band_owns owns bs buf) ->YhfJ s bs buf.
Proof.
intros(h&os&fs&ws&_&_&Lim&Bf&Tf&Fm&Mf&Top&_&_&O&_&_&G&_)t Mem hp items B Ready q I b n Seg.
change(w2n Yy)with scratchStart in Lim.
assert(Same:forall spec,List.In spec(block_rows++[YaJ]) ->Yj t bs(record_offset spec)=Yj s bs(record_offset spec)).
{ intros spec J;pose proof(Yevv spec J).
unfold Yj;apply Mem;rewrite Yo by(pose proof(w2n_lt h);lia);lia. }
destruct(Yevw s t bs _ _ _ Same B O q I)as(r&Ir&E).
assert(J:List.In r((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;exact Ir).
destruct(proj1 G r J)as(R&Apart).
assert(Hi:w2n(Yq r)+88<=w2n Yy).
{ destruct R as(_&_&_&_&_&_&_&_&pos&next&live&slots& ((HR&NR&OR) &_) &_);lia. }
assert(q=r).
{ rewrite<-(Yrl t hp q(YaQ t hp q(Ready q I))),<-E.
rewrite(YeyJ s t 0 Yy(Yq r)ltac:(lia)Hi).
- exact(Yrl s h r R).
- intros x _ L;change(w2n Yy)with scratchStart in L;apply Mem;lia. }
subst q;exact(Apart _ _ b n(or_intror(conj eq_refl eq_refl))Seg).
Qed.
End QcCF.
Module QcCG.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qc9z QcCE QcCF Qc3h Qc9w QT Qaa QaG QaI Qai Qee QJ Qab Qcf Qfp QN QG Qay Quu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import panLang.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem YhfL input ctxt s0 k lower sys after tailfin launch launched child head endrun bs tab log buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start body sys ->reached body sys YaA after ->evaluate(YaA,after)=(Some(panSem.Return(ValWord child)),tailfin) ->reached YaA after Yce launch ->evaluate(Yce,launch)=(Some(panSem.Return(ValWord child)),launched) ->YE launch child ->Yko launch child ->reached Yce launch driver head ->lower<=clock launch ->Yl tailfin=Yl endrun ->w2n(YD bs)<=w2n buf ->w2n buf<=scratchStart ->Yf7 after bs tab -> (forall post,evaluate(preparation,after)=(None,post) ->lower<=clock post ->Ypc after post bs tab log buf/\YhfJ post bs buf) -> (Yf7 head bs tab ->YeZ head bs(YCH buf) ->Ypc head endrun bs tab log buf/\YeZ endrun bs(YCH buf)) ->Ypc after tailfin bs tab log buf/\YeZ tailfin bs(YCH buf).
Proof.
intros D start U P Root At Run Visit Call Active Quiet Head Time Back Key Hi Seed Prep Drive.
destruct(YhfI input ctxt s0 k lower sys after tailfin launch launched child head D U P Root At Run Visit Call Active Quiet Head Time)as(post&E&R&T&Keep).
destruct(Prep post E T)as(K&S).
assert(H:Ypc after head bs tab log buf).
{ apply(YIg after post head bs tab log buf K).
destruct Seed as(_&_&Bt&Tk).
intros x W;apply Keep;destruct W as[A|[-> | -> ]];try rewrite Yo by(pose proof(w2n_lt buf);lia);lia. }
pose proof(S head Keep)as Snap.
destruct(Drive(YyG _ _ _ _ _ _ Seed H)Snap)as(End&Rows).
change(Ypc after(Yl tailfin)bs tab log buf/\YeZ(Yl tailfin)bs(YCH buf)).
rewrite Back;exact(conj(YIg after head endrun bs tab log buf H End)Rows).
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
Import QaYS Qez Qyi Qck QcQ QT Qag QU Qaw Qah QaK QaRM QQ QMH QDx Qai QbC QJ QaW QAn Qab QaS Qg9 Qxq Qbl QyB QN QG Qay QaT Qfl QjB Qae Qd0 Qa0 Q6r.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst.
Local Transparent Yi.
Import lemmas.
Import alignment.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Theorem YhfM input ctxt s0 k sys fin lower bs pl rows n bo arr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YGD sys bs pl rows n bo arr ->exists st last rv target tx log builder,reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st/\ evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) /\lower<=clock last/\ Ya st(strlit "addr")target/\w2n(YD bs)+64<=w2n tx/\96<=w2n target/\w2n target+24<=w2n bs/\Ya2 st bs pl rows n bo arr tx log builder/\ Ya sys(strlit "target")target/\Yn sys tx/\(112<=w2n tx ->block_prefix_frame sys st tx) /\ (exists ct lim,Yto st tx ct lim/\w2n tx+72<=w2n ct/\YaK(w2n lim)(globals st)) /\ exists result,Yl result=Yl last/\Yd5j sys result fin target ret.
Proof.
intros D start At U P Cut Run Base Bs Init;assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]. }
destruct(Yd5k input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)Run Base Bs Init)as(mid&mark&after&target&tx&log&builder&Fresh&Target&Frame&Addr&Mark&Group&_&KeyEnd&Low&High&AfterAt&result&value&Tail&Cont).
destruct(ProofBatch0049.Qxq.YcaQ start sys mid mark after target M(Yab _ _ _ D)At Fresh Frame Addr Mark)as(owner&hp&src&frontier&Ma&OwnerLo&Span&Span' &Hi&Ts&H&Src&Live&Later).
set(wr:=Build_record_table 16 20 24 32).
destruct(Later wr ltac:(unfold wr;cbn[tx_rows List.tl List.In];tauto)ltac:(reflexivity|| (vm_compute;discriminate)))as(tab&stop& (Field&Fit&ks&ns&ord&half&Lay&Head&Empty&_) &_).
assert(AddrA:Ya after(strlit "addr")target).
{ destruct(Ydi mark after None _ _ Mark)as(pc&l&sh&v&m&Ent&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr. }
destruct(Ycu2 _ _ after result owner tab target value AfterAt(proj1 Ma)Ts Field Empty AddrA Tail)as(second&st&last&rv&SecondAddr&Entry&Second&St&Read&Final).
assert(Ms:mapped second)by(change(mapped(Yl second));rewrite Entry;exact Ma).
assert(Gs:Ya2 second bs pl rows n bo arr tx log builder)by(change(Ya2(Yl second)bs pl rows n bo arr tx log builder);rewrite Entry;exact Group).
destruct(Yd5h second st bs pl rows n bo arr tx log builder target Ms Gs Low ltac:(lia)SecondAddr Second)as(Post&Keep).
assert(AddrS:Ya st(strlit "addr")target).
{ destruct(Ydi second st None _ _ Second)as(pc&l&sh&v&m&Ent&Ev&Eq&Names);unfold Ya;rewrite Names;exact SecondAddr. }
pose proof(YaP _ _ _ _ St)as End;rewrite Run,Read in End;cbn[snd]in End.
assert(Enough:lower<=clock last)by lia.
assert(SecondOwner:FLOOKUP(globals second)(strlit "ts")=Some(ValWord owner)).
{ change(FLOOKUP(globals(Yl second))(strlit "ts")=Some(ValWord owner));now rewrite Entry. }
assert(SecondHeap:Yn second hp).
{ change(Yn(Yl second)hp);now rewrite Entry. }
pose proof(YcuD start sys mid mark after second st target lower owner hp M(Yab _ _ _ D)At Fresh Frame Addr Mark Entry SecondAddr Second SecondOwner SecondHeap U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia))as Old.
pose proof SecondOwner as Ts2;pose proof SecondHeap as Hp2.
destruct(Later code_row ltac:(cbn[tx_rows List.tl List.In];tauto)ltac:(change(48<=72);lia))as(ct&limit&Row&Gap&Bound).
assert(TsS:FLOOKUP(globals st)(strlit "ts")=Some(ValWord owner)).
{ rewrite(Yap(strlit "ts")setter_member(proj1(YcR4 _(or_introl eq_refl))) (Yd5 8 "addr",second) (proj1 Ms)eq_refl _ _ Second);exact Ts2. }
assert(Rs:YBE st owner ct limit code_row).
{ apply(YcaO second st owner hp src frontier ct limit 20 24 code_row "addr" target);try assumption;try lia.
all:first[change(48<=72);lia|unfold Ylf;lia|change(Yao(Yl second)owner 8 src);rewrite Entry;exact Src|change(YIs(Yl second)frontier src 20 24);rewrite Entry;exact Live|change(YBE(Yl second)owner ct limit code_row);rewrite Entry;exact Row]. }
assert(Credit:YaK(w2n limit)(globals st)).
{ apply(Ycu5(w2n limit)_(proj1 mark_heap_checks)second st _ Ms ltac:(exists hp;split;[exact Hp2|lia])Second Logic.I). }
exists st,last,rv,target,tx,log,builder;split;[exact St|split;[exact Read|split;[exact Enough|]]].
split;[exact AddrS|split;[exact KeyEnd|split;[exact Low|split;[exact High|split;[exact Post|]]]]].
pose proof Gs as(h0&os&fs&_&_&_&_&_&_&T0&_).
rewrite SecondOwner in T0;injection T0 as<-.
split;[exact Target|split;[exact(proj1 Old)|split;[exact(proj2 Old)|split]]].
- exists ct,limit;split;[exact(conj TsS Rs)|split;[lia|exact Credit]].
- exists result;exact(conj Final Cont).
Qed.
End QcCH.
Module QcCI.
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
Import Qct Qc3h Qc9w Qbk QZ QT QU Qaa QQ Qbh Qcv Qg2 QN Qar Qau Qg0 Qay QaT Quu Qb6T Qae QbA Qcy Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Theorem YhfN {F}(s t:state 64 F)hp(owns:word 64->N->Prop)bs tab log buf pre r key value ret:List.Forall2(YaU s bs)block_rows pre ->YaU s bs YaJ r ->Yd1 s hp owns(pre++[r]) ->List.NoDup(map Yq(pre++[r])) -> (forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->owns bs 80 ->Yf7 s bs tab ->YeZ s bs(YCH buf) ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n hp -> (forall cell,YcJ key(Yav r)cell ->exists b n,owns b n/\YA b n cell) ->w2n key+Yav r<=dimword 64 ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Ypc s t bs tab log buf/\YeZ t bs(YCH buf).
Proof.
intros Pre R Gr ND Bounds Bs Seed R0 Key Log End Query Fit Ptr Al Hi M T K V Run.
pose proof Seed as(Slot&_&Bt&Tk).
destruct(Bounds _ _ Bs)as(L&_&H).
pose proof(w2n_lt hp)as Cap.
pose proof(Yhbg buf ltac:(lia))as Eq.
assert(Bind:List.Forall2(YaU s bs)(block_rows++[YaJ])(pre++[r])).
{ apply List.Forall2_app;[exact Pre|constructor;[exact R|constructor]]. }
pose proof(R0 hp _ Bind(fun q I=>proj1(proj1 Gr q I)))as Gap.
set(X:=YM1 owns(YD bs)(YCH buf)).
assert(Bx:forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp).
{ intros b n[O|[-> ->]];[exact(Bounds b n O)|unfold Ydk;lia]. }
destruct(YcxU s t hp X pre r[]key value ret(Yeh5 s hp _ _ _ _ Gr Gap)ND Bx ltac:(intros a Q;destruct(Query a Q)as(b&n&O&C);exists b,n;split;[left;left;exact O|exact C])Fit Ptr Al Hi M T K V Run)as(top&arrays&_&_&_&Gt&Keep).
split.
- intros a[Inside|[Handle|Root]].
+apply(Keep(YD bs)(Ydk(YD bs)(YCH buf))); [left;right;auto|unfold YA,Ydk;lia].
+subst a;apply(Keep bs 80);[left;left;exact Bs|unfold YA;rewrite Yo by lia;lia].
+destruct(Ybo s bs block_rows pre(Build_record_table 32 20 24 32)Pre ltac:(right;right;right;left;reflexivity))as(l&q&u&P& ((_&Q) &_)).
change(Yj s bs 32=Word(Yq q))in Q.
rewrite Slot in Q;injection Q as A.
subst a;apply(Keep tab 88).
*right;exists q;split;[rewrite P,List.app_nil_r;apply in_elt|left;auto].
*unfold YA;rewrite Yo by lia;lia.
- assert(Same:forall spec,List.In spec(block_rows++[YaJ]) ->Yj t bs(record_offset spec)=Yj s bs(record_offset spec)).
{ intros spec In;pose proof(Yevv spec In)as O.
unfold Yj;apply(Keep bs 80);[left;left;exact Bs|].
unfold YA;rewrite Yo by lia;lia. }
intros h xs BindT Ready q I c k Seg.
destruct(Yevw s t bs _ xs _ Same BindT Bind q I)as(i&Ii&Ai).
assert(Member:exists m,List.In m(pre++[YdN r arrays]) /\Yq m=Yq q).
{ apply in_app_or in Ii as[Ip|[<-|[]]].
- exists i;split;[apply in_or_app;left;exact Ip|exact Ai].
- exists(YdN r arrays);split;[apply in_or_app;right;left;reflexivity|exact Ai]. }
destruct Member as(m&Im&Am).
destruct(proj1 Gt m Im)as(Rm&Apart).
assert(E:q=m)by exact(Ya8 t h top q m(YaQ t h q(Ready q I)) (YaQ t top m Rm)(eq_sym Am)).
subst q;exact(Apart _ _ c k(or_intror(conj eq_refl eq_refl))Seg).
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
Import Qck QcCI Qc3h Qc9w Qbk QT QU Qqa QcJ QQ Qvu Qbh QbC Qab QN Qau Qay Quu Qae QbA.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Lemma YhfO {F}(s t:state 64 F)bs pl rows n bo arr tx ownerLog builder addr ret tab log buf:mapped s ->Ya2 s bs pl rows n bo arr tx ownerLog builder ->96<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->Yf7 s bs tab ->YeZ s bs(YCH buf) ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->Ya2 t bs pl rows n bo arr tx ownerLog builder/\ Ypc s t bs tab log buf/\YeZ t bs(YCH buf).
Proof.
intros M G Low High Addr Run Seed R0 Key Log End.
split;[exact(proj1(Yd3M s t bs pl rows n bo arr tx ownerLog builder addr ret M G Low High Addr Run))|].
destruct G as(hp&old&fresh&H&Al&Max&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
destruct(List.Forall2_app_inv_l _ _ Block)as(pre&tail&Pre&Last& ->).
inversion Last as[|spec r sl ol Br Bnil];subst.
inversion Bnil;subst.
destruct(YpK s t bs(Yq r)ret(proj1 M)Bs(proj1 Br)Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
set(X:=YdC(Ybz bs pl rows n ownerLog bo arr builder tx)tx).
assert(Sub:Yd1 s hp X(pre++[r])).
{ split.
- intros q I;exact(proj1 Gr q(in_or_app _ _ _(or_introl I))).
- intros q p I J;exact(proj2 Gr q p(in_or_app _ _ _(or_introl I))(in_or_app _ _ _(or_introl J))). }
rewrite map_app in Unique;apply NoDup_app_remove_r in Unique.
assert(Bx:X bs 80)by(left;left;auto).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
pose proof(proj1(proj2 Br))as W;change(Yav r=20)in W.
assert(Call:forall x:state 64 F,Yl x=Yl s ->Ya x(strlit "t")(Yq r) ->Ya x(strlit "key")addr ->Ya x(strlit "value")(n2w 1) ->evaluate(Yh guestFn_htab_set,x)=(Some(panSem.Return rv),fin) ->Ypc x fin bs tab log buf/\YeZ fin bs(YCH buf)).
{ intros x E A B C D.
refine(YhfN x fin hp X bs tab log buf pre r addr(n2w 1)rv _ _ _ Unique Bounds Bx _ _ Key Log ltac:(lia)_ ltac:(rewrite W;lia)_ Al Max _ A B C D).
- change(List.Forall2(YaU(Yl x)bs)block_rows pre);rewrite E;exact Pre.
- change(YaU(Yl x)bs YaJ r);rewrite E;exact Br.
- change(Yd1(Yl x)hp X(pre++[r]));rewrite E;exact Sub.
- change(Yf7(Yl x)bs tab);rewrite E;exact Seed.
- change(YeZ(Yl x)bs(YCH buf));rewrite E;exact R0.
- rewrite W;exact(Yyk bs pl rows n ownerLog bo arr builder tx addr 20 Low High Fit).
- change(Yn(Yl x)hp);rewrite E;exact H.
- change(mapped(Yl x));rewrite E;exact M. }
destruct(Call en Entry T K V Body)as(Fr&R).
split.
- intros a P;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;exact(Fr a P).
- change(YeZ(Yl t)bs(YCH buf));rewrite Exit;exact R.
Qed.
End QcCJ.
Module QcCK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qck QbpW Qc3h Qc9w QcQ Qbk Qde Qan Qaa QcJ Qah QQ QcR Qai QbC Qaf QJ QN Qar Qau QG Qay Quu Qa7 QdC QbA Qg5 Qhu.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
  Theorem YhfP input ctxt s0 k en last lower bs pl rows n bo arr tx ownerLog builder buf tab log nib rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya2 en bs pl rows n bo arr tx ownerLog builder ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->Yf7 en bs tab ->YeZ en bs(YCH buf) ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->Ypc en last bs tab log buf/\YeZ last bs(YCH buf).
Proof.
intros D start At Nib lo L U P Inv Run Time Seed R0 Key Log Btx.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct Inv as(hp&os&fs&Hp&Al&Hi&BsFit&TxFit&Bg&Tg&Br&Tr&ND&Gr&Bounds).
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End;apply(YkD en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in*;try assumption;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(w2n_lt hp)as Cap.
split.
- destruct Seed as(_&_&Bt&Tk).
intros x P0;apply Old;destruct P0 as[A|[-> | -> ]];try rewrite Yo by lia;lia.
- set(X:=YdC(Ybz bs pl rows n ownerLog bo arr builder tx)tx).
assert(Prefix:X(n2w 88)(w2n bs+80-88))by(left;unfold Ybz;right;right;right;right;right;auto).
assert(Gt:Yd1 last hp X(os++fs)).
{ apply(YxZ en last hp hp X _ Gr(N.le_refl _)Dom Byte).
intros r b len x I S Cell.
destruct(proj1 Gr r I)as((V&Wd&Wide&Live) &Apart).
destruct(YhH en hp _ _ _ _ Live V Wide _ _ S)as(Lb&Min&End).
pose proof(Apart _ _ _ _ Prefix S)as Clear;unfold YU in Clear;change(w2n(n2w 88:word 64))with 88 in Clear.
unfold YA in Cell;apply Old;lia. }
refine(rows_transfer_same_old en last hp hp bs _ os Br _(fun r I=>proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))) (fun r I=>proj1(proj1 Gt r(in_or_app _ _ _(or_introl I))))R0).
apply(transfer_table_bindings en last bs _ _ 80 ltac:(lia));[|split;[exact Dom|]|exact Br].
+intros row Ir;apply in_app_or in Ir as[Ir|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ Ir)|reflexivity].
+intros x Cx;apply Old;unfold YA in Cx;lia.
Qed.
End QcCK.
Module QcCL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qck Qai5 Qc9z QcCJ QcCK Qc3h Qc9w QcQ QT Qag QU Qaw Qan Qah QQ QcR Qac Qai Qut QjH Qaf QJ QaW Qab Qa4 QY QN QG Qay Quu QiT.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Theorem band_lookup input ctxt s0 k sys st last lower bs pl rows n bo arr tx ownerLog builder target rv tab log buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya2 st bs pl rows n bo arr tx ownerLog builder ->w2n YG<=w2n bs ->Ya st(strlit "addr")target ->96<=w2n target ->w2n target+20<=w2n bs ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->Ya sys(strlit "target")target ->Yf7 st bs tab ->YeZ st bs(YCH buf) ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->Ypc st last bs tab log buf/\YeZ last bs(YCH buf).
Proof.
intros D start Sys Site U P G Floor Addr Low High Run Time Target Seed R0 B Log Bt.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(Yqj _ _ st last target rv Site(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- change(Ypc st(Yl last)bs tab log buf/\YeZ(Yl last)bs(YCH buf)).
rewrite Eq;exact(conj(fun a _=>eq_refl)R0).
- assert(MarkG:Ya2 en bs pl rows n bo arr tx ownerLog builder)by(change(Ya2(Yl en)bs pl rows n bo arr tx ownerLog builder);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
assert(S0:Yf7 en bs tab)by(change(Yf7(Yl en)bs tab);rewrite Entry;exact Seed).
assert(B0:YeZ en bs(YCH buf))by(change(YeZ(Yl en)bs(YCH buf));rewrite Entry;exact R0).
destruct(YhfO en fin bs pl rows n bo arr tx ownerLog builder target v tab log buf Me MarkG Low High Key Mark S0 B0 B Log Bt)as(Fin&Kept&R1).
assert(Gw:Ya2 before bs pl rows n bo arr tx ownerLog builder)by(change(Ya2(Yl before)bs pl rows n bo arr tx ownerLog builder);rewrite Next;exact Fin).
pose proof(YaP _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
destruct(Y6N start sys target M(Yab _ _ _ D)Sys Target)as(post&nib&_&Nib&Nlo&Sp&_&Post&_).
pose proof(YJ _ _(proj1 M)_ _ Sys)as Cs.
assert(Cp:code post=Yi)by(rewrite<-(Ymf _ _ _ _ Post);exact Cs).
assert(N:FLOOKUP(globals before)YaF=Some(ValWord nib)).
{ rewrite(proj2(Yaj _ _(proj1 nibble_key_checked) (Yh guestFn_process_unchecked_system_transaction)sys after_block_read before Cs ltac:(vm_compute;reflexivity)AtW)), (proj2(Yaj _ _(proj1 nibble_key_checked)YD0 post _ _ Cp ltac:(vm_compute;reflexivity)Post));exact Nib. }
pose proof(YyG _ _ _ _ _ _ S0 Kept)as S1.
assert(S2:Yf7 before bs tab)by(change(Yf7(Yl before)bs tab);rewrite Next;exact S1).
assert(R2:YeZ before bs(YCH buf))by(change(YeZ(Yl before)bs(YCH buf));rewrite Next;exact R1).
destruct(YhfP input ctxt s0 k before done_ lower bs pl rows n bo arr tx ownerLog builder buf tab log nib rv D(reached_trans _ _ _ _ _ _ Sys AtW)N ltac:(lia)U P Gw Read ltac:(lia)S2 R2 B Log Bt)as(W&R3).
split.
+intros a P0;change(memory(Yl last)a=memory st a);rewrite Exit;change(memory done_ a=memory st a);rewrite(W a P0).
change(memory(Yl before)a=memory(Yl st)a);rewrite Next,<-Entry;exact(Kept a P0).
+change(YeZ(Yl last)bs(YCH buf));rewrite Exit;exact R3.
Qed.
End QcCL.
Module QcCM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaT Qay Qaa Qc3h Qc9w QjB QtL QJ QN QT Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YhfQ {F}(s t:state 64 F)bs tab log buf hp:sourceBase<=w2n bs ->Yf7 s bs tab ->88<=w2n log ->w2n(YD bs)<=w2n buf ->w2n buf<=w2n hp ->block_prefix_frame s t hp ->Ypc s t bs tab log buf.
Proof.
intros Low(_&_&Bt&Tk)L K B(_&_&_&Keep)a P.
change sourceBase with 2701131776 in Low.
pose proof(w2n_lt hp).
apply Keep;destruct P as[A|[-> | -> ]];try rewrite Yo by lia;lia.
Qed.
End QcCM.
Module QcCN.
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
Import Qb7z Qc9w Qbk QZ Qaa Qgd Qbh Qcv QN Qar Qau Qay QaT Quu Qd9 Qb6T Qcy.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition YhfR {F}(s:state 64 F)bs:=forall spec,List.In spec(block_rows++[YaJ]) ->exists h,Yj s bs(record_offset spec)=Word h/\w2n bs+80<=w2n h/\w2n h+88<=w2n(YD bs).
Lemma YhfS {F}(s:state 64 F)bs:Ysy s bs ->YhfR s bs.
Proof.
intros(L&_&Ordered)spec I.
destruct(YcR1 s bs _ _ _ spec I Ordered)as(h&stop&A& ((_&Slot) &Size&_) &B).
exists h;split;[exact Slot|lia].
Qed.
Lemma YhfT {F}(s t:state 64 F)bs:w2n bs+80<=w2n(YD bs) ->YhfR s bs -> (forall x,YA bs 80 x ->memory t x=memory s x) ->YhfR t bs.
Proof.
intros B H W spec I;destruct(H spec I)as(h&Slot&Range).
exists h;split;[|exact Range].
unfold Yj in*;rewrite W;[exact Slot|].
pose proof(Yevv spec I);unfold YA.
rewrite Yo by(pose proof(w2n_lt(YD bs));lia);lia.
Qed.
Lemma YhfU {F}(s:state 64 F)bs specs items:YhfR s bs ->List.Forall2(YaU s bs)specs items -> (forall q,List.In q specs ->List.In q(block_rows++[YaJ])) ->forall m,List.In m items ->w2n bs+80<=w2n(Yq m) /\w2n(Yq m)+88<=w2n(YD bs).
Proof.
intros H P;induction P as[|q r qs rs B P IH];intros Sub m Im;[contradiction|].
destruct Im as[<-|J].
- destruct(H q(Sub _(or_introl eq_refl)))as(h&Slot&Size).
rewrite(proj2(proj1 B))in Slot;injection Slot as<-;exact Size.
- apply IH;[intros i I;apply Sub;right;exact I|exact J].
Qed.
Theorem YhfV {F}(s t:state 64 F)bs buf hp items:w2n bs+80<=w2n(YD bs) ->YhfR s bs ->YeZ s bs(YCH buf) ->List.Forall2(YaU s bs)(block_rows++[YaJ])items -> (forall q,List.In q items ->YaC s hp q) -> (forall x,w2n bs<=w2n x ->w2n x+8<=w2n(YD bs) ->memory t x=memory s x) ->YhfR t bs/\YeZ t bs(YCH buf).
Proof.
intros B H R Br Ready W;split.
- apply(YhfT s t bs B H);intros x C;unfold YA in C;apply W;lia.
- intros h xs Bt Rt q I c k Seg.
assert(Same:forall spec,List.In spec(block_rows++[YaJ]) ->Yj t bs(record_offset spec)=Yj s bs(record_offset spec)).
{ intros spec J;pose proof(Yevv spec J).
unfold Yj;apply W;rewrite Yo by(pose proof(w2n_lt(YD bs));lia);lia. }
destruct(Yevw s t bs _ xs items Same Bt Br q I)as(m&Im&Addr).
destruct(YhfU s bs _ _ H Br(fun _ i=>i)m Im)as(A&C).
assert(E:q=m).
{ rewrite<-(Yrl t h q(YaQ t h q(Rt q I))),<-Addr.
rewrite(YeyJ s t(w2n bs)(YD bs)(Yq m)ltac:(lia)C W).
exact(Yrl s hp m(YaQ s hp m(Ready m Im))). }
subst q;exact(R hp items Br Ready m Im c k Seg).
Qed.
End QcCN.
Module QcCO.
Import Qat QaW Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qc4 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgj QgK QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qac QgU Qan QbX Qab Qau Qfq Qa7 Qar.
Import alignment.
Import QcJ QbC Qck Qg5 Qhu QcQ QlB.
Import alignment.
Import Qvu QjH.
Theorem YhfW input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv b len a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya2 st bs pl rows n bo arr tx log builder ->w2n YG<=w2n bs ->Ya st(strlit "addr")target ->96<=w2n target ->w2n target+20<=w2n bs ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->YdC(Ybz bs pl rows n log bo arr builder tx)tx b len ->YA b len a ->w2n bs<=w2n a ->memory last a=memory st a.
Proof.
intros D start Sys Site U P G Floor Addr Low High Run Time Owned Cell Above.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(Yqj _ _ st last target rv Site(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- change(memory(Yl last)a=memory st a);now rewrite Eq.
- assert(MarkG:Ya2 en bs pl rows n bo arr tx log builder)by(change(Ya2(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
destruct(Yd3M en fin bs pl rows n bo arr tx log builder target v Me MarkG Low High Key Mark)as(Fin&Kept).
assert(Gw:Ya2 before bs pl rows n bo arr tx log builder)by(change(Ya2(Yl before)bs pl rows n bo arr tx log builder);rewrite Next;exact Fin).
pose proof(YaP _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
pose proof Gw as(hp&old&fresh&Hp&_&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
destruct(Ycv6 input ctxt s0 k sys after_block_read before D Sys AtW)as(owner&nib&B&Nib&Nlo);rewrite Bs in B;injection B as<-.
destruct(Bounds _ _ Owned)as(_&_&Top).
pose proof(reached_trans _ _ _ _ _ _ Sys AtW)as Root.
assert(W:memory done_ a=memory before a).
{ apply(YkD before done_ a rv(YJ _ _(proj1 M)_ _ Root));[|exact Read].
apply(initialized_witness_word input ctxt s0 k before done_ hp nib a lower rv D Root Hp Hi ltac:(unfold YA in Cell;lia)Nib ltac:(lia)ltac:(lia)U P Read ltac:(lia)). }
change(memory(Yl last)a=memory st a);rewrite Exit;change(memory done_ a=memory st a);rewrite W.
change(memory(Yl before)a=memory st a);rewrite Next;change(memory fin a=memory st a).
rewrite(Kept b len a Owned Cell);change(memory(Yl en)a=memory st a);now rewrite Entry.
Qed.
End QcCO.
Module QcCP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qck QcQ QT QU Qah QQ Qai QbC QJ Qab QyB QN QG Qay QaT Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst.
Local Transparent Yi.
Import lemmas.
Import alignment.
Import QcCH QcCL QcCM Qc3h Qc9w Qc9z Quu QH3 Qgd Qan.
Local Opaque Yi.
Import Qfl QaS Qc32 Qcr Q66 Qd9 Qaf Qca QaK Qc5 Qbk QcCN QcCO.
Definition YhfX {F}(s:state 64 F)bs(buf:word 64):=YhfR s bs/\exists tx ct lim,w2n buf<=w2n tx/\w2n tx+72<=w2n ct/\Yto s tx ct lim/\ YaK(w2n lim)(globals s) /\ exists pl rows n bo arr j builder,Ya2 s bs pl rows n bo arr tx j builder.
Theorem YhfY log buf tab out input ctxt s0 k sys fin lower bs pl rows n bo arr ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YGD sys bs pl rows n bo arr ->Ysy sys bs ->Yf7 sys bs tab ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) ->FLOOKUP(globals sys)(strlit "bo")=Some(ValWord out) ->w2n out+88<=w2n buf ->w2n(YD bs)<=w2n out ->exists result target,Ya sys(strlit "target")target/\Ypc sys result bs tab log buf/\ YeZ result bs(YCH buf) /\YhfX result bs buf/\Yd5j sys result fin target ret.
Proof.
intros D start Sys U P Time Run Low Bs Prep Init Seed Sp Key L Buf Name OldOut OutKey.
destruct(YhfM input ctxt s0 k sys fin lower bs pl rows n bo arr ret D Sys U P Time Run Low Bs Prep)as(st&last&rv&target&tx&j&builder&Site&Read&Cut&Addr&Order&Lo&Hi&Group&Target&Tx&Prefix& (ct&lim&Code&Gap&Credit) &result&Exit&Next).
destruct Prep as(h&jl&base&b&items&H&_&B&_&_&Bound&_).
rewrite Buf in B;injection B as<-.
unfold Yn in H,Tx;rewrite Tx in H;injection H as<-.
pose proof Seed as(_&_&Bt&Tk).
specialize(Prefix ltac:(lia)).
pose proof(YhfQ sys st bs tab log buf tx Low Seed ltac:(lia)ltac:(lia)ltac:(lia)Prefix)as W.
destruct Prefix as(_&Dom&_&Old).
assert(I:Ysy st bs).
{ apply(YclJ sys st bs Init Dom).
intros x A C;apply Old;lia. }
destruct(band_lookup input ctxt s0 k sys st last lower bs pl rows n bo arr tx j builder target rv tab log buf D Sys Site U P Group Sp Addr Lo ltac:(lia)Read ltac:(rewrite Run;exact Time)Target(YyG _ _ _ _ _ _ Seed W) (YevO st bs _ _ Low I(N.le_refl _))Key L ltac:(lia))as(Keep&Rows).
pose proof(Yd5p input ctxt s0 k sys st last lower bs pl rows n bo arr tx j builder target rv D Sys Site U P Group Sp Addr Lo ltac:(lia)Read ltac:(rewrite Run;exact Time))as G.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YhV block_lookup_tail st last(w2n lim)rv(YJ _ _(YJ _ _(proj1 M)_ _ Sys)_ _ Site)eq_refl eq_refl eq_refl Credit Read)as Limit.
destruct(YhPj input ctxt s0 k sys st last lower out 24 target tx ct lim rv D Sys Site U P ltac:(rewrite Run;exact Time)Name ltac:(lia)ltac:(lia)Gap Credit Code Addr Read)as(Rlast&_).
{ intros en Visit Frame Input;left.
destruct I as(_&_&Ordered).
destruct(YcR1 st bs _ _(block_rows++[YaJ])YaJ ltac:(apply in_or_app;right;left;reflexivity)Ordered)as(br&frontier&_& (Slot&_&Empty) &Top).
destruct Group as(h&os&fs&_&_&_&_&_&Bst&_).
exists bs,br,frontier.
split;[change(FLOOKUP(globals(Yl en))(strlit "bs")=Some(ValWord bs));rewrite Frame;exact Bst|].
change(Yao(Yl en)bs 72 br/\YAD(Yl en)frontier br 20 24 YA5/\w2n frontier<=w2n out).
rewrite Frame;exact(conj Slot(conj Empty(N.le_trans _ _ _ Top OutKey))). }
exists result,target;split;[exact Target|split;[|split;[|split;[|exact Next]]]].
- change(Ypc sys(Yl result)bs tab log buf);rewrite Exit;exact(YIg _ _ _ _ _ _ _ W Keep).
- change(YeZ(Yl result)bs(YCH buf));rewrite Exit;exact Rows.
- change(YhfX(Yl result)bs buf);rewrite Exit.
split.
{ apply(YhfT st(Yl last)bs ltac:(lia) (YhfS st bs I)).
intros x Cx;exact(YhfW input ctxt s0 k sys st last lower bs pl rows n bo arr tx j builder target rv bs 80 x D Sys Site U P Group Sp Addr Lo ltac:(lia)Read ltac:(rewrite Run;exact Time) (or_introl(or_introl(conj eq_refl eq_refl)))Cx(proj1 Cx)). }
exists tx,ct,lim;split;[lia|split;[exact Gap|split;[exact Rlast|split;[exact Limit|]]]].
exists pl,rows,n,bo,arr,j,builder;exact G.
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
Import QT QU Qah QQ Qai QJ Qab QyB QN QG QaT.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst.
Local Transparent Yi.
Import lemmas.
Import alignment.
Import Qc3h Qc9w Quu Qgd.
Local Opaque Yi.
Import Qac QcCP QbSL Qk4 QTp QdT Qc3i Qb8E Qb2 Qb5E QtL.
Theorem YhfZ input ctxt s0 k b sys fin lower bs bo arr pl rows n cell tx log buf tab floor ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO b ->YxO Yk3 b sys ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->Y8l sys bo arr pl rows n bs cell ->Ysy sys bs ->Yf7 sys bs tab ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->system_builder_geometry sys bs tx arr buf floor ->exists result target,Ya sys(strlit "target")target/\Ypc sys result bs tab log buf/\ YeZ result bs(YCH buf) /\YhfX result bs buf/\Yd5j sys result fin target ret.
Proof.
intros D start At Entry Sys U P Time Run Pair Init Seed J Geo.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Cut:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(Yeyp input ctxt s0 k sys lower D Sys Cut U P)as(b2&first&owner&p&rs&n0&o&a&lo&buf2&hp&At2&First&Same&Which&Low&Bs&Prepared&Front&_).
pose proof(Yfl start b2 b(proj1 M)At2 At)as ->.
destruct Which as[Eq|Later];[subst first|exfalso;exact(YhRQ b first sys(path_mapped _ _ _ _ M At)Entry First Later)].
destruct Pair as((B&_) & (idx&h&key&j&hdr&t0&_&_&J0&_&_&_&LogEnd&BA& (Name&_) &_) &_).
rewrite B in Bs;injection Bs as<-.
rewrite J in J0;injection J0 as<-.
destruct Geo as[Buf _ _ Bound _ _ _].
pose proof(YgA1 input ctxt s0 k sys lower bs log D Sys Cut U P B J)as Key.
exact(YhfY log buf tab bo input ctxt s0 k sys fin lower bs p rs n0 o a ret D Sys U P Time Run Low B Prepared Init Seed Front Key ltac:(lia)Buf Name ltac:(lia)ltac:(lia)).
Qed.
End QcCQ.
Module QcCR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ Qez QaT Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import QaD Qax.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl Qbc Qak Q6h QPP Qbf Qaj Qac Qd8 QcW QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb QaYY.
Theorem Yhfa {F}(s t:state 64 F)owner tab stop buf ret a:mapped s ->Yto s owner tab stop ->w2n owner+72<=w2n tab ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n owner ->evaluate(getcode,s)=(Some(panSem.Return ret),t) -> (w2n a+8<=w2n buf \/w2n buf+52<=w2n a) -> (w2n a+8<=w2n tab \/w2n tab+(w2n stop-w2n tab)<=w2n a) ->memory t a=memory s a.
Proof.
intros M R Gap Buf Floor Run Outside KeyTab.
destruct(YPE _(Yb2 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- exact(f_equal(fun pair=>fst pair a)Data).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
pose proof(YcaT _ _ _ _ _ R Before De)as Re.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfC val(Ypw _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(YcaV entry z owner tab stop buf(ValWord key)Me Re Sk Floor Gap Make)as Rz;destruct(YjL entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt owner);lia)Make)as(_&Keep)end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaE(Yd5 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&End).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")key)by(unfold u;apply YaT).
change(Yto u owner tab stop)in Rz;destruct Rz as(Ts&Row).
pose proof(YcuV u mid code_row "k" owner tab stop key Mu Ts Row Key Write)as Fr.
pose proof(YI _ _ _ _ Write Mu)as Mm.
pose proof(YdA _(Yb2 8)YIR(proj2 code_insert_suffix)_ _ _(proj1 Mm)End)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
rewrite(f_equal(fun pair=>fst pair a)All:memory t a=memory mid a).
rewrite(Fr a KeyTab).
change(memory z a=memory s a);rewrite(Keep a Outside);exact(f_equal(fun pair=>fst pair a)Before).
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
Import SourceSemantics Parameters.
Import QKw.
Import lemmas.
Import SourceSemantics.
Import asm.
Import Parameters.
Import alignment.
Import Base.
Import Qhl QT QU Qc4 QaP Qeg Qbb Qgq QJ Qab Qof QhK QbT QIc QKG QKo QjF QbJ QrT QDB Qao QwG Qn5 Qro QDv.
Import QGM ProtectedGlobal QCH.
Import Qkq LowCells QJn.
Import QJ9 Qul QLd Qfq Qat QKk QEz Qdr QDu QaT Qbs Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Open Scope N_scope.
Theorem Yhfb {F}(x y:state 64 F)lo floor rv:88<=w2n lo ->YGR x lo floor x ->evaluate(YeMv,x)=(Some(panSem.Return rv),y) ->exists c q z msg,q=YbfL/\reached YeMv x q c/\YGR x lo floor c/\ evaluate(q,c)=(Some(panSem.Return rv),z) /\Yl y=Yl z/\Ya c(strlit "m")msg/\w2n floor<=w2n msg.
Proof.
intros Lo88 I Run.
pose proof(reached_root YeMv x)as At.
assert(Fy:Yl y=Yl y)by reflexivity.
unfold YeMv in At,Run;cbn[Yh guestFn_process_unchecked_system_transaction body]in At,Run.
repeat setup_step x lo floor Lo88.
lazymatch goal with Run:evaluate(?q,?c)=(_,?zz),At:reached _ _ ?q ?c,I:YGR x lo floor ?c,Fy:Yl y=Yl ?zz,Wm:Ya ?c(strlit "m")?mm|- _=>exists c,q,zz,mm;split;[vm_compute;reflexivity|split;[exact At|split;[exact I|split;[exact Run|split;[exact Fy|split;[exact Wm|lia]]]]]]end.
Qed.
End QcCS.
Module QcCT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcCN Qc3h Qc9w QT Qaa QQ QJ QjD Qab QN Qay Quu.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst.
Local Transparent Yi.
Import lemmas.
Import alignment.
Local Opaque Yi.
Import QU QcCS QKw QdR QAf QaS.
Definition Yhfc {F}(s:state 64 F)bs buf:=forall t:state 64 F,(forall x,w2n bs<=w2n x ->w2n x+8<=w2n(YD bs) ->memory t x=memory s x) ->YhfR t bs/\YeZ t bs(YCH buf).
Lemma Yhfd {F}(sys ready last:state 64 F)bs tab log buf rv:mapped ready ->88<=w2n bs ->Yf7 sys bs tab ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->YaK(w2n buf)(globals ready) ->Ypc sys ready bs tab log buf ->Yhfc ready bs buf ->evaluate(YlY,ready)=(Some(panSem.Return rv),last) ->exists c z msg,reached YlY ready YhN c/\Ya c(strlit "m")msg/\ evaluate(YhN,c)=(Some(panSem.Return rv),z) /\Yl last=Yl z/\ w2n buf<=w2n msg/\YaK(w2n buf)(globals c) /\Ypc sys c bs tab log buf/\Yhfc c bs buf.
Proof.
intros M Low Seed L B Floor Prefix Rows Tail.
assert(I:YGR ready bs buf ready)by(exact(conj M(conj eq_refl(conj(fun a _ _=>eq_refl)Floor)))).
destruct(Yhfb ready last bs buf rv Low I Tail)as(c&q&z&msg& -> &At& (_&_&Cells&Heap) &Run&Exit&Name&MsgFloor).
rewrite(proj1 actual_system_out_bind)in At,Run.
exists c,z,msg;split;[exact At|split;[exact Name|split;[exact Run|split;[exact Exit|split;[exact MsgFloor|split;[exact Heap|split]]]]]].
- apply(YIg sys ready c bs tab log buf Prefix).
destruct Seed as(_&_&Bt&Tk).
intros x P;pose proof(w2n_lt buf);apply Cells;destruct P as[A|[-> | -> ]];try rewrite Yo by lia;lia.
- intros t W;apply Rows;intros x A C;rewrite(W x A C);apply Cells;lia.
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
Import QcCN QcCP Qc3h Qc9w QZ QT Qag QPP QcCR QHw Qaa Qah Qa8 Qce QQ Qac QJ QjD Qab QyB QN QG Qay Qfl Quu.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst.
Local Transparent Yi.
Import lemmas.
Import alignment.
Local Opaque Yi.
Import QcCT Qcr QaS.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem Yhfe input ctxt s0 k sys result fin bs tab log buf target ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start body sys ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->Yf7 sys bs tab ->Ypc sys result bs tab log buf ->YeZ result bs(YCH buf) ->YhfX result bs buf ->Yd5j sys result fin target ret ->exists ready last,reached body sys YlY ready/\evaluate(YlY,ready)=(Some(panSem.Return ret),last) /\ Yl fin=Yl last/\clock fin=clock last/\ Ypc sys ready bs tab log buf/\YaK(w2n buf)(globals ready) /\Yhfc ready bs buf.
Proof.
intros D start Sys Bs L B Seed Prefix R0(Headers&tx&ct&lim&Fit&Gap&Row& (hp&H&Bound&Cap) &pl&rows&n&bo&arr&j&builder&Group) (lookup&codefin&cv&At&Code&_& (ready&last&Visit&Eq&Tail&Frame&Clock) &Carry).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
destruct(YmX input ctxt s0 k sys _ lookup D Sys At)as(owner&G&Sk).
destruct location_keys_checked as(_&_&CBs&_).
rewrite(proj2(Yaj _ _ CBs _ _ _ _(proj1 Ms) (eq_refl:keeps_key(strlit "bs")Ydu body=true)At)),Bs in G;injection G as<-.
destruct(Carry hp H Cap)as(next&New&Sizes&Ts&Dom&_&Cells).
pose proof(proj1(proj2(proj2 Row)))as Size.
pose proof Seed as(_&_&Bt&Tk).
assert(Look:Yto lookup tx ct lim).
{ apply(YcaS result lookup tx ct lim Row Ts Dom);unfold Yj.
- apply Cells;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros i Sm;apply Cells;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
assert(Keep:forall a,w2n a+8<=w2n buf -> (w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a) ->memory ready a=memory result a).
{ intros a A Apart.
change(memory(Yl ready)a=memory result a);rewrite Eq;change(memory codefin a=memory result a).
rewrite(Yhfa lookup codefin tx ct lim(YD bs)cv a(path_mapped _ _ _ _ Ms At)Look Gap Sk ltac:(lia)Code Apart ltac:(left;lia)).
apply Cells;lia. }
exists ready,last;split;[exact Visit|split;[exact Tail|split;[exact Frame|split;[exact Clock|split]]]].
- apply(YIg sys result ready bs tab log buf Prefix).
intros x P;pose proof(w2n_lt hp);apply Keep;destruct P as[A|[-> | -> ]];try rewrite Yo by lia;lia.
- split.
+change(YaK(w2n buf)(globals(Yl ready)));rewrite Eq.
refine(YhV(Yh guestFn_get_code)lookup codefin(w2n buf)cv(proj1(path_mapped _ _ _ _ Ms At))eq_refl eq_refl eq_refl _ Code).
exists next;split;[exact New|lia].
+intros t Stable.
destruct Group as(h&os&fs&_&_&_&_&_&_&_&Br&_&_&Gr&_).
apply(YhfV result t bs buf h os ltac:(lia)Headers R0 Br).
*intros q I;exact(proj1(proj1 Gr q(in_or_app _ _ _(or_introl I)))).
*intros x A C;rewrite(Stable x A C);apply Keep;lia.
Qed.
End QcCU.
Module QcCV.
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
Import QaC Qb7 QDf Qat QZ QT QU QfF Qaw QbS QKQ Qaa Qah QQ QcW QdR QmW Qac Qai Qb5E Qbql QbJ Qaf Qbo7 QJ QaW QKi Qqk Qfn Qfp QY QN QG QAf Qbs QXw Qb50 Qbqg Qbqi.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
  Theorem Yhff input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->Y8l sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->forall c actual m,reached body sys YhN c ->Ya c(strlit "m")m ->reached body sys YaA actual ->forall x,w2n x+8<=w2n m ->memory actual x=memory c x.
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(Yh3K input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as(call&end_&msg&tx&log&buf&directory&floor&fence&first& (address&AddrFit&LogFit&FZero&FJ&FCap&FSlot&FLeaf&FRoots) &JournalName&TxW&HdMsg&CallSite&Wrap&Frame&Clock&Time&Msg&Front&Order&Floor&ArrBuf&Align&BufFit&G&Warm&C&First&Builder&target&Target&TargetLow&TargetNear&TargetWord&TargetRead).
pose proof(reached_trans _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
intros c actual m Csite Mc Here.
assert(Cs:code sys=Yi)by exact(YJ _ _(proj1 M)_ _ At).
assert(c=call)by exact(Yech sys c call Cs Csite CallSite);subst c.
unfold Ya in Mc;rewrite Msg in Mc;injection Mc as<-.
destruct(YJs start call msg lower M Base Full U P Time Msg)as(ptr&Lo&Region&Field).
destruct(Yd1g input ctxt s0 k call msg lower D Full U P Time Msg)as(te&_&Gap&Sized&Link&Zero).
pose proof G as(h&old&fresh&_&_&_&_&_&Bs&_).
pose proof(Yd65 input ctxt s0 k call msg lower bs D Full U P Time Msg Bs)as Inputs.
rewrite<-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in CallSite,Wrap.
destruct(Yfc _ _ _ _ _ _ _ _ _ _ CallSite Wrap)as(vs&pc&ls&rt&val&returned&last&Args&Lookup&E&R&Post&Tail&Exit&Cl).
assert(EvalArgs:extra.OPT_MMAP(eval call)[Var Local(strlit "m")]=Some[ValWord msg])by(cbn[extra.OPT_MMAP eval];unfold Ya in Msg;rewrite Msg;reflexivity).
rewrite EvalArgs in Args;injection Args as<-.
pose proof(Ypw _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap EvalArgs Lookup R)as Shape.
unfold lookup_code in Lookup;rewrite(proj1 Mw),output_wrapper_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
destruct(YfC val Shape)as(packet& ->).
lazymatch type of R with evaluate(_,?st)=_=>set(wrapper:=st)in*end.
assert(Message:Ya wrapper(strlit "msg")msg)by reflexivity.
set(owns:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
destruct(Yh3M wrapper returned msg ptr packet bs pl rows n bo arr tx log buf cell directory floor fence first owns address(fun _ _ Own=>Own)Mw Message Region Field Lo Warm(Yert call wrapper bs pl rows n bo arr tx log buf cell directory floor _ eq_refl C) (conj AddrFit(conj LogFit(conj FZero(conj FJ(conj FCap(conj FSlot(conj FLeaf FRoots)))))))R)as(process&mid&frame&top&Preserved&Process&Body&Name&Prefix&Span96&Reservation&Pc&Finish&TxKeep).
pose proof(YQs wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as Fit.
pose proof(Y2B wrapper process msg bs packet top Inputs Prefix Fit)as Recipients.
assert(Empty:Yht process msg te).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
split;[exact Sized|split;[exact Gap|]].
split;unfold Yj in*;rewrite Keep;first[assumption|rewrite Yo by(pose proof(w2n_lt packet);lia);lia]. }
pose proof(reached_trans _ _ _ _ _ _ E Process)as Psite.
assert(BodyTime:lower<=clock mid).
{ pose proof(YaP _ _ _ _ Psite)as T;rewrite Run,Body in T;cbn[snd]in T;lia. }
assert(Un:YC QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S0 A E0 B0 Arenas;exact(U p x f args b ls sh C0 S0 A E0 ltac:(lia)Arenas)).
assert(Pn:YB QG.entry_call start(lower+1))by(intros tag x sp fp S0 B0;exact(P tag x sp fp S0 ltac:(lia))).
destruct(Yh3Q input ctxt s0 k lower process mid frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence) (Yai owns packet top)address D Un Pn(fun b len Own=>or_introl Own) (reached_trans _ _ _ _ _ _ At Psite)Name Empty Reservation Recipients Pc Preserved Body BodyTime)as(after&tailfin&_&TailAt&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Below).
assert(actual=after)by(eapply YOO;[exact Cs|eapply reached_trans;[exact Here|apply Yrf]|exact(reached_trans _ _ _ _ _ _ Psite(reached_trans _ _ _ _ _ _ TailAt(Yrf after)))]).
subst actual;intros x End;rewrite(Below x End);exact(table_older_words _ _ _ _ Prefix x ltac:(lia)).
Qed.
End QcCV.
Module QcCW.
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
Import Qc3h Qc9w Qgd.
Local Opaque Yi.
Import Qac QbSL QTp QdT Qb2 Qb5E QtL QcCQ QcCU QcCT QdR QaS QY.
Theorem Yhfg input ctxt s0 k b sys fin lower bs bo arr pl rows n cell tx log buf tab floor ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO b ->YxO Yk3 b sys ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->Y8l sys bo arr pl rows n bs cell ->Ysy sys bs ->Yf7 sys bs tab ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->system_builder_geometry sys bs tx arr buf floor ->exists c z msg,reached(Yh guestFn_process_unchecked_system_transaction)sys YhN c/\ Ya c(strlit "m")msg/\evaluate(YhN,c)=(Some(panSem.Return ret),z) /\ w2n buf<=w2n msg/\YaK(w2n buf)(globals c) /\Ypc sys c bs tab log buf/\Yhfc c bs buf.
Proof.
intros D start At Entry Sys U P Time Run Pair Init Seed J Geo.
destruct(YhfZ input ctxt s0 k b sys fin lower bs bo arr pl rows n cell tx log buf tab floor ret D At Entry Sys U P Time Run Pair Init Seed J Geo)as(result&target&_&Prefix&R0&Tables&Cont).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Cut:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct Pair as((B&_&PL&Base&Width&_) & (idx&h&key&j&hdr&t0&_&_&J0&_&_&_&LogEnd&BA&_) &_).
rewrite J in J0;injection J0 as<-.
destruct Geo as[_ _ _ Bound _ _ _].
pose proof(YgA1 input ctxt s0 k sys lower bs log D Sys Cut U P B J)as Key.
assert(L:w2n log<=w2n buf)by lia.
destruct(Yhfe input ctxt s0 k sys result fin bs tab log buf target ret D Sys B Key L Seed Prefix R0 Tables Cont)as(ready&last&Visit&Tail&Frame&Clock&Through&H&Snap).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Sys)Visit)as Mr.
change sourceBase with 2701131776 in Base.
destruct(Yhfd sys ready last bs tab log buf ret Mr ltac:(lia)Seed Key L H Through Snap Tail)as(c&z&msg&Path&Name&Route&_&End).
exists c,z,msg;exact(conj(reached_trans _ _ _ _ _ _ Visit Path)(conj Name(conj Route End))).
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
Import QT Qai QJ Qab QN QG QaT.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst.
Local Transparent Yi.
Import lemmas.
Import alignment.
Import Qc3h Qc9w Qgd.
Local Opaque Yi.
Import QTp QdT Qb2 Qb5E QtL QcCT QcCV QcCW Q6D Qfp Qaa.
Theorem Yhfh after input ctxt s0 k b sys fin lower bs bo arr pl rows n cell tx log buf tab floor ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO b ->YxO Yk3 b sys ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->Y8l sys bo arr pl rows n bs cell ->Ysy sys bs ->Yf7 sys bs tab ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->system_builder_geometry sys bs tx arr buf floor ->w2n cell+8<=w2n bs ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaA after ->Ypc sys after bs tab log buf/\Yhfc after bs buf.
Proof.
intros D start At Entry Sys U P Time Run Pair Init Seed J Geo Cell Here.
destruct(Yhfg input ctxt s0 k b sys fin lower bs bo arr pl rows n cell tx log buf tab floor ret D At Entry Sys U P Time Run Pair Init Seed J Geo)as(c&z&msg&Visit&Name&_&End&_&Prefix&Snap).
destruct(YUI start sys(Yh guestFn_process_unchecked_system_transaction) (evaluate_decls_functions _ guestAst s0 D)eq_refl eq_refl Sys)as(out&Out&Site).
pose proof(Yhff input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret D Out Site U P Time Run Pair Cell c after msg Visit Name Here)as Keep.
destruct Geo as[_ _ Key Bound _ _ _].
destruct Seed as(_&_&Bt&Tk).
split.
- apply(YIg sys c after bs tab log buf Prefix).
intros x P0;pose proof(w2n_lt msg);apply Keep;destruct P0 as[A|[-> | -> ]];try rewrite Yo by lia;lia.
- intros t W;apply Snap;intros x A C;rewrite(W x A C);apply Keep;lia.
Qed.
End QcCX.
Module QcCY.
Import QaJ Qac Q9q QHw Qcb Qah Qaw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qat Qai Qfp QaI Qab QN QT QJ QQ QG Qag Qa8 Qb2 QaD QTp QaE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Yhfi args sys log input ctxt s0 k b lower bo arr pl rows n bs cell be:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaO b ->lower<=clock b ->YbR b bo arr pl rows n bs cell ->FLOOKUP(globals b)(strlit "be")=Some(ValWord be) ->YxO args b sys ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->w2n log+YP<=w2n(be+n2w 32)%w.
Proof.
intros D start U P Rb Tb Cat Name.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
destruct(YXN start b lower M(Yab _ _ _ D)U P Rb Tb)as(before&Rbefore&ToB&BeB&Entry).
pose proof(Yay _ _ _ _ ToB)as Tbb.
destruct(YX5 input ctxt s0 k lower D U P before Rbefore ltac:(lia))as(env&hpE&Be&Hp&Room&_&Loc).
rewrite BeB,Be in Name;injection Name as<-.
intros(vs&fn&ls&rt&_&_&Es)Root.
intros J.
assert(Gsys:globals sys=globals b)by(rewrite Es;reflexivity).
rewrite Gsys in J.
destruct location_keys_checked as(_&CJ&_).
rewrite(proj2(Yaj _ _ CJ _ _ _ _(proj1(path_mapped _ _ _ _ M Rbefore))(eq_refl:keeps_key(strlit "journal")Ydu YoY=true)ToB))in J.
exact(proj1(proj2(proj2(proj2(proj2 Loc))))_ J).
Qed.
End QcCY.
Module QcCZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC QcB9 Qc9x Qc9y Qc3h Qc9w QT QU QY5 QacR Q5R QbS Qan Qah QaE Qgy QEZ QQ Qa9 Qe8 Qac Qai Qhk Q67 QacG QJ QaW Qab Qdi QY QaQ QN QG QEv Qay.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import alignment.
Theorem Yhfj input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first outer buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL dispatch ->reached YaL dispatch YjM warmed ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->let base:=YS bs pl rows n bo arr tx log builder fence first in let owns:=Yai(band_owns base bs buf)key stop in YaV warmed bs tx msg fence first owns ->YeT warmed bs pl rows n bo arr tx log builder msg fence first ->Yec warmed bs tx key ->Yal bs tx ->w2n YG<=w2n bs ->Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->Yf7 warmed bs outer ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n buf ->w2n buf<=w2n tx ->evaluate(YjM,warmed)=(None,fin) ->exists post last,reached YjM warmed Yo6 post/\evaluate(Yo6,post)=(None,last) /\Yl fin=Yl last/\YaV post bs tx msg fence first owns/\Ypc warmed post bs outer log buf.
Proof.
intros D start Sys Active At U P Time base owns G(Ix&Oh)Mode Order Floor K Al Gap Seed Low Bound EndBuf Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Active At)))as Mw.
pose proof(reached_root YjM warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YBo _ _ _ _ _ _ _ _ _ Self Run)as(vs&b&ls&sh&val&ef&last&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>pose proof(Yd7c input ctxt s0 k sys dispatch ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns(fun b n O=>or_introl(or_introl O))D Sys Active(reached_trans _ _ _ _ _ _ At Entry)U P Time G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (YsO key stop(band_owns base bs buf)Al Gap)Call)as(End&Keep)end.
lazymatch type of Call with evaluate(_,?st)=_=>set(ex:=st)in*end.
pose proof(reached_trans _ _ _ _ _ _ Active(reached_trans _ _ _ _ _ _ At Entry))as V.
assert(Te:lower<=clock ef).
{ pose proof(YaP _ _ _ _ V)as T;rewrite Call in T;cbn[snd]in T;lia. }
pose proof(YiT warmed ex bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
assert(Pre:band_state warmed bs tx msg fence first base outer log buf ex).
{ split;[apply YAe;exact(YBW ex bs tx msg fence first owns _(fun b n O=>or_introl O)G)|intros x _;reflexivity]. }
pose proof(Yhdc input ctxt s0 k sys ex ef val lower warmed base outer buf bs pl rows n bo arr tx log builder msg fence first key D Sys V U P Te Floor Low ltac:(lia)Seed ltac:(lia)EndBuf Pre(proj1 I)(proj1(proj2 I))(proj2(proj2 I))Order eq_refl(YCn warmed ex bs tx key Mode eq_refl eq_refl eq_refl)Call)as Kept.
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[exact End|exact(proj2 Kept)]]]].
Qed.
End QcCZ.
Module QcCa.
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
Import Qbf Qc3h Qc9w QZ Qcc QacO Q12 Qac6 QacQ Qaa Qao QQ QWs Qac Qai Qhk Qaf QacG QJ QbD Qdu Qdi QcY QY QN QG Qay Qae.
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
Lemma Yhfk {F}(s:state 64 F)bs tx msg fence first owns outer log buf a:YaV s bs tx msg fence first owns ->Yf7 s bs outer ->w2n(YD bs)<=w2n buf ->w2n buf<=w2n tx ->Yhbe bs outer log buf a ->forall hp,Yn s hp ->w2n a+8<=w2n hp/\forall off,List.In off[104;112;120;168] ->a<>(msg+n2w off)%w.
Proof.
intros(h&os&fs&ws&H&_&_&B&T&Fm&M&Top&_) (_&_&Bt&Tk)L U W hp P.
unfold Yn in H,P;rewrite H in P;injection P as<-.
pose proof(w2n_lt h).
assert(Fit:w2n a+8<=w2n tx)by(destruct W as[C|[-> | -> ]];try rewrite Yo by lia;lia).
split;[lia|intros off I Eq;apply(f_equal w2n)in Eq].
assert(off<=168)by(destruct I as[<-|[<-|[<-|[<-|[]]]]];lia).
rewrite Yo in Eq by lia;lia.
Qed.
Theorem Yhfl {F}(en s t:state 64 F)child bs tx msg fence first owns outer log buf:mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yd4 child ->YH child ->Yj en child 112=Word msg ->reached YaL en Yo6 s ->owns fence(w2n first-w2n fence) ->YaV s bs tx msg fence first owns ->evaluate(Yo6,s)=(None,t) ->Yf7 s bs outer ->w2n(YD bs)<=w2n buf ->w2n buf<=w2n tx ->Ypc s t bs outer log buf.
Proof.
intros M Ev Cells Fr Link At Reg G Run;pose proof G as(hp&old&fresh&warm&Ptr&Al&Hi&_).
intros Seed Low High a W.
destruct(Yhfk s bs tx msg fence first owns outer log buf a G Seed Low High W hp Ptr)as(Fit&Away).
assert(Below:forall i,i<=192 ->a<>(child+n2w i)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia. }
exact(delegated_result_away en child msg a(memory s a)M Ev Cells Link Away Below s _ t At eq_refl Run Logic.I).
Qed.
Theorem Yhfm {F}(start en s t:state 64 F)lower child bs tx msg fence first owns rv outer log buf:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaL en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yd4 child ->YH child ->Yj en child 112=Word msg ->reached YaL en YfZ s ->owns fence(w2n first-w2n fence) ->YaV s bs tx msg fence first owns ->evaluate(YfZ,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yf7 s bs outer ->w2n(YD bs)<=w2n buf ->w2n buf<=w2n tx ->Ypc s t bs outer log buf.
Proof.
intros M B U P Root Ev Cells Fr Link At Reg G Run Time.
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof G as(hp&old&fresh&warm&Ptr&Al&Hi&_).
intros Seed Low High a W.
destruct(Yhfk s bs tx msg fence first owns outer log buf a G Seed Low High W hp Ptr)as(Fit&Away).
assert(Below:forall i,i<=192 ->a<>(child+n2w i)%w)by(intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia).
assert(Kept:Yea YfZ s(Ynj a(memory s a))YfZ).
{ refine(Yzj _ _ _(YxQ a(memory s a))Y25 _ _ _ _ dispatch_final_check).
- intros p H u o z Visit Val E Good;unfold Y25 in H;apply Bool.orb_true_iff in H as[Pure|Direct].
+exact(YxQ _ _ _ _(YdA _(@YhD _)p Pure u z o(YJ _ _(proj1 Me)_ _(reached_trans _ _ _ _ _ _ At Visit))E)Val).
+destruct p;try discriminate Direct;unfold Ynj in*;rewrite(Yd6M en u z child msg a _ _ o Me Ev Cells Link Away Below(reached_trans _ _ _ _ _ _ At Visit)Direct E);exact Val.
- intros site f args Name Here;apply bool_decide_spec in Name;subst f;apply(bitmap_keeps_heap_word start s lower a M B U P(reached_trans _ _ _ _ _ _ Root At));[now rewrite Run|change(w2n hp<=scratchStart)in Hi;lia|exact Here]. }
exact(Kept s _ t(reached_root _ _)eq_refl Run Logic.I).
Qed.
End QcCa.
Module QcCb.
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
Import QaD Qc3h Qbk QZ QT QU QY5 Qaa QaK QQ Qab Qdi Qbl QrW Qb8e Qbi QaQ QN Qar Qau QaT Qc2 QiN QbA Q5V.
Open Scope N_scope.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Local Opaque evaluate Yi guestAst.
Lemma Yhfn {F}(s t:state 64 F)bs tx msg fence first addr key value ret tab owns:mapped s ->YZ s bs tx msg fence first owns ->Yj s msg 152=Word addr ->Ya s(strlit "t")addr ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->Yf7 s bs tab ->Yj t tab 56=Yj s tab 56.
Proof.
intros M(hp&old&fresh&warm&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Slot ArgD Key Val Run(Outer&_&Bt&Tk).
destruct(Ybo s msg _ _(Build_record_table 152 20 24 4)Warm(or_introl eq_refl))as(pre&r&post&WarmEq& ((_&Dptr) &_)).
change(Yj s msg 152=Word(Yq r))in Dptr;rewrite Slot in Dptr;injection Dptr as ->.
assert(Iw:List.In r warm)by(rewrite WarmEq;apply in_elt).
assert(It:List.In r((old++fresh)++warm))by(apply in_or_app;now right).
pose proof(Yk7 s t hp r key value ret(proj1(proj1 Gr r It))H Max M ArgD Key Val Run)as Keep.
destruct(List.Forall2_app_inv_l _ _ Block)as(prefix&tail&Pre&Last&Eold).
destruct(Ybo s bs block_rows prefix(Build_record_table 32 20 24 32)Pre ltac:(right;right;right;left;reflexivity))as(l&q&u&Eq0& ((_&Qs) &_)).
change(Yj s bs 32=Word(Yq q))in Qs.
assert(Addr:Yq q=tab)by congruence.
assert(Iq:List.In q(old++fresh))by(apply in_or_app;left;rewrite Eold;apply in_or_app;left;rewrite Eq0;apply in_elt).
assert(Im:List.In q((old++fresh)++warm))by(apply in_or_app;now left).
assert(Ne:Yq r<>Yq q)by(intro Bad;exact(Yf0A(old++fresh)warm q r ND Iq Iw(eq_sym Bad))).
pose proof(proj2 Gr r q It Im Ne)as Peer.
destruct(proj1(proj1 Gr q Im))as(Base&_&Str&Rep).
assert(Seg:YV q tab 88)by(left;auto).
destruct(YcF s hp _ _ _ _ Rep Base Str tab 88 Seg)as(Low&Size&End).
exact(Keep tab 88(tab+n2w 56)%w Low Size End(proj1(YfH _ _)Peer tab 88 Seg)ltac:(unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia)).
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
Definition warm_mark_args:list(exp 64):=[YgT 168;Var Local(strlit "addr");Const(n2w 1)].
Definition warm_mark:=Call(Some(None,None))(strlit "htab_set")warm_mark_args.
Theorem Yhfo {F}(s t:state 64 F)child tab key bs tx msg fence first owns outer:mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yao s child 168 tab ->Yj s msg 152=Word tab ->YaV s bs tx msg fence first owns ->evaluate(delegated_warm,s)=(None,t) ->Yf7 s bs outer ->Yj t outer 56=Yj s outer 56.
Proof.
intros M K Ev(D&Slot)MsgSlot G Run Seed.
destruct(Ydi s t None _ _ Run)as(b&ls&sh&ret&z& (vs&Args&Look&_) &Call&Outer&Names).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
change(evaluate(Seq warm_mark(panLang.Return(Const(n2w 0))),entry)=(Some(panSem.Return ret),z))in Call;destruct(YaE warm_mark _ entry z ret eq_refl Call)as(mid&Write&End).
assert(EndFrame:Yl z=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Ydi entry mid None _ _ Write)as(pc&l&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval entry)[YgT 168;Var Local(strlit "addr");Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(Ye1 entry child 168 tab Ev D Slot)in Read.
change(eval entry(Var Local(strlit "addr")))with(Some(ValWord key))in Read;injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code entry)with(code s)in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(setter_entry:=st)in*end.
change(Yj(Yl t)outer 56=Yj s outer 56);rewrite Outer,EndFrame,Inner.
exact(Yhfn setter_entry fin bs tx msg fence first tab key(n2w 1)rv outer owns M(YAe setter_entry _ _ _ _ _ _ G)MsgSlot eq_refl eq_refl eq_refl SetCall Seed).
Qed.
End QcCb.
Module QcCc.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaC Qct Qc9z QcCb Qc3h Qc9w QZ QT QU QY5 QakR Qxi Qac7 QakP Qaa Qao Qgy QaK QEZ QyO QQ QC7 Qe8 Qac Qain QacH QaZ Q67 QJ Qab Qg2 Qdi Qbl QaL QN Qar QEv Qay Qae Qacm.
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
Lemma guard_word {F}(s:state 64 F)bs outer log buf child:Yf7 s bs outer ->w2n(YD bs)+64<=w2n log ->w2n buf<=scratchStart ->w2n log<=w2n buf ->YH child ->forall x,Yhbe bs outer log buf x ->x<>(child+n2w 64)%w/\x<>(child+n2w 184)%w.
Proof.
intros(_&_&Bt&Tk)L B Lb(Lo&Hi&_)x W.
change scratchEnd with 2965299200 in Hi.
assert(Fit:w2n x+8<=scratchStart).
{ destruct W as[C|[-> | -> ]];try rewrite Yo by(pose proof(w2n_lt buf);lia);lia. }
split;intros E;rewrite E,Yo in Fit by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem Yhfp {F}(copied last:state 64 F)child tab key bs pl rows n bo arr tx log builder msg fence first owns outer buf:mapped copied ->YH child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->Yao copied child 168 tab ->Yj copied msg 152=Word tab ->YaV copied bs tx msg fence first owns -> (forall base len,YS bs pl rows n bo arr tx log builder fence first base len ->owns base len) ->YeT copied bs pl rows n bo arr tx log builder msg fence first ->Yec copied bs tx key ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 -> (forall a,YcJ key 20 a ->exists b len,owns b len/\YA b len a) ->Yf7 copied bs outer ->w2n(YD bs)+64<=w2n log ->128<=w2n buf ->w2n log<=w2n buf ->w2n buf<=scratchStart ->owns(YD bs)(Ydk(YD bs)(YCH buf)) ->evaluate(Yla,copied)=(None,last) ->exists warmed fin,reached Yla copied YjM warmed/\evaluate(YjM,warmed)=(None,fin) /\Yl last=Yl fin/\ Ya warmed(strlit "daddr")key/\(YeT warmed bs pl rows n bo arr tx log builder msg fence first/\Yec warmed bs tx key) /\YaV warmed bs tx msg fence first owns/\Ypc copied warmed bs outer log buf.
Proof.
intros M Fr K Ev Slot Msg G Cover I0 Mode Bs Tx Reg Fit Query Seed Gap B Lb Bh Band Run;pose proof(reached_root Yla copied)as At.
rewrite(proj1 cold_access_shape)in At,Run.
destruct(YBo _ _ _ _ _ _ _ _ _ At Run)as(vs&b&ls&rt&val&z&fin&Args&Look&_&Test&_&Site&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "is_warm_address")=Some([(strlit "addr",One)],(Yh guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Test with evaluate(_,?c)=_=>pose proof(Yd6P c z _(proj1 M)Test)as Data end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in*end.
pose proof(path_mapped _ _ _ _ M Site)as Mm.
pose proof(f_equal fst Data:memory mid=memory copied)as Mem;pose proof(f_equal snd Data:globals mid=globals copied)as Gl.
pose proof(evaluate_invariants _ _ _ _ Test)as(Dom&_&Byte&_).
pose proof(lookup_handles_data copied mid bs pl rows n bo arr tx log builder msg fence first I0 Data Dom Byte)as Im.
pose proof(YCn copied mid bs tx key Mode Data Dom Byte)as Km0.
assert(Km:Ya mid(strlit "daddr")key)by(unfold mid,YEY,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
assert(Sm:Yao mid child 168 tab)by(split;[rewrite(Dom:memaddrs mid=memaddrs copied);exact(proj1 Slot)|unfold Yj;rewrite Mem;exact(proj2 Slot)]).
assert(Vm:Yj mid msg 152=Word tab)by(unfold Yj;rewrite Mem;exact Msg).
assert(Em:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord child))by(now rewrite Gl).
pose proof G as(h&o&f&w&Ptr&Al&Hi&_).
assert(Gm:YaV mid bs tx msg fence first owns).
{ refine(YIw copied mid bs tx msg fence first owns h h G Ptr _ Al(conj(N.le_refl _)Hi) (f_equal(fun g=>FLOOKUP g(strlit "bs"))Gl) (f_equal(fun g=>FLOOKUP g(strlit "ts"))Gl)Dom Byte _).
- unfold Yn;now rewrite Gl.
- intros;now rewrite Mem. }
rewrite(proj2 cold_access_shape)in Site,Tail;destruct(Ya1 _ _ _ _ Tail)as(warmed&Branch&End).
exists warmed,fin;split;[eapply reached_child;[exact Site|apply seq_right_run;exact Branch]|split;[exact End|split;[reflexivity|]]].
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;destruct(eval mid warm_test)as[[[flag]| |]|]eqn:V;try discriminate Branch.
destruct(negb _)in Branch.
- destruct(Yd6k mid warmed child 100 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Branch)as(Gw&Nm&_).
split;[unfold Ya;rewrite Nm;exact Km|split;[exact(YddG mid warmed child 100 bs pl rows n bo arr tx log builder msg fence first key Mm Fr Em Im Km0 Branch)|split;[exact Gw|]]].
intros x W;destruct(guard_word copied bs outer log buf child Seed Gap Bh Lb Fr x W)as(X&Y).
destruct(returning_delegation_fee mid warmed child 100 Mm Em Branch)as(_&_&Paid);now rewrite(Paid x X Y),Mem.
- destruct(Ya1 _ _ _ _ Branch)as(paid&Fee&Warm).
destruct(Yd6k mid paid child 3000 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Fee)as(Gp&Np&GpGl&Sp&Vp).
assert(Kp:Ya paid(strlit "daddr")key)by(unfold Ya;rewrite Np;exact Km).
destruct(Yd7u paid warmed child tab key bs tx msg fence first owns(YI _ _ _ _ Fee Mm)Kp ltac:(now rewrite GpGl)Sp Vp Gp Bs Tx Reg Fit Query Warm)as(Nw&Gw&Keep).
split;[unfold Ya;rewrite Nw;exact Kp|split;[|split;[exact Gw|]]].
{ destruct(YddG mid paid child 3000 bs pl rows n bo arr tx log builder msg fence first key Mm Fr Em Im Km0 Fee)as(Ip&Mp).
exact(YddJ paid warmed child tab key bs pl rows n bo arr tx log builder msg fence first(YI _ _ _ _ Fee Mm)Kp ltac:(now rewrite GpGl)Sp Vp Ip Mp(Ycxd warmed bs pl rows n bo arr tx log builder msg fence first(YBW warmed bs tx msg fence first owns _ Cover Gw))Warm). }
assert(Ep:FLOOKUP(globals paid)(strlit "ev")=Some(ValWord child))by(now rewrite GpGl).
assert(Bp:Ypc copied paid bs outer log buf).
{ intros x W;destruct(guard_word copied bs outer log buf child Seed Gap Bh Lb Fr x W)as(X&Y).
destruct(returning_delegation_fee mid paid child 3000 Mm Em Fee)as(_&_&Paid);now rewrite(Paid x X Y),Mem. }
apply(YIg copied paid warmed bs outer log buf Bp).
pose proof(Yhfo paid warmed child tab key bs tx msg fence first owns outer(YI _ _ _ _ Fee Mm)Kp Ep Sp Vp Gp Warm(YyG _ _ _ _ _ _ Seed Bp))as Peer.
intros x[W|[-> | -> ]].
+apply Keep;left;exists(YD bs),(Ydk(YD bs)(YCH buf)).
split;[exact Band|unfold YA,Ydk;pose proof(Yhbg buf B);lia].
+apply Keep;left;exists bs,80;split;[exact Bs|].
destruct Seed as(_&_&Bt&Tk);unfold YA;rewrite Yo by(pose proof(w2n_lt buf);lia);lia.
+exact Peer.
Qed.
End QcCc.
Module QcCd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC Qc9z QcCZ QcCa QcCc Qc9x Qc3h Qc9w QZ QT Qcc QakO QlZ QacR QacO Q12 Qaw QbS QacL QacQ Qan Qao Qbj Qah QaE QaK QQ Qa9 Qe8 Qac Qai Qbn QkV Qhk Q67 QJ QaW Qab Qdi QNC QY QN QG Qay Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import alignment.
Theorem Yhfq input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first outer buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL en ->reached YaL en YfI gate ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yd4 child ->Yj en child 112=Word msg ->Ydq gate child msg ->YH child ->let base:=YS bs pl rows n bo arr tx log builder fence first in let band:=band_owns base bs buf in YaV gate bs tx msg fence first band ->YeT gate bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->Yf7 gate bs outer ->w2n(YD bs)+64<=w2n log ->128<=w2n buf ->w2n log+YP<=w2n buf ->w2n buf<=w2n tx ->evaluate(YfI,gate)=(YdK false rv,ended) ->YaV ended bs tx msg fence first band/\Ypc gate ended bs outer log buf.
Proof.
intros D start Sys Entry Guard U P Time Ev0 Cells Link Handle Fr base band G Ig Order Floor Seed Low Big Bound High Run.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Ms(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Entry Guard)))as M.
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ Ms Root)as Me.
assert(Reg:band fence(w2n first-w2n fence))by(left;right;auto).
assert(Tm:lower<=clock ended)by(pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ Entry Guard))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Finish:forall u,reached YaL en YfZ u ->evaluate(YfZ,u)=(Some(panSem.Return rv),ended) ->YaV u bs tx msg fence first band ->Ypc gate u bs outer log buf ->YaV ended bs tx msg fence first band/\Ypc gate ended bs outer log buf).
{ intros u V E Gu Bu;split.
- exact(Yd71 start en u ended lower child bs tx msg fence first band rv Ms(Yab _ _ _ D)U P Root Ev0 Cells Fr Link V Reg Gu E Tm).
- apply(YIg gate u ended bs outer log buf Bu).
exact(Yhfm start en u ended lower child bs tx msg fence first band rv outer log buf Ms(Yab _ _ _ D)U P Root Ev0 Cells Fr Link V Reg Gu E Tm(YyG _ _ _ _ _ _ Seed Bu)ltac:(lia)High). }
destruct(YIm gate ended false rv bs tx msg fence first band M G Run)as[Skip|(end_arm&key&stop&copied&last&At&Tail&Exit&Key& (Al&Gap&Obs) &Gc&Same)].
{ destruct Skip as(_&Next&End);exact(Finish gate(reached_trans _ _ _ _ _ _ Guard Next)End G(fun _ _=>eq_refl)). }
pose proof(path_mapped _ _ _ _ M At)as Mc.
set(owns:=Yai band key stop).
assert(Cover:forall b n,base b n ->owns b n)by(intros;left;now left).
destruct(YddF gate copied bs pl rows n bo arr tx log builder msg fence first key stop Ig(YBW copied bs tx msg fence first owns base Cover Gc)Obs Al Gap ltac:(now rewrite(proj2 Mc),(proj2 M))(Qbj.reached_byte_order _ _ _ _ At))as(Ic&Mode).
pose proof Obs as(Ptr&_&Keep).
assert(Bc:Ypc gate copied bs outer log buf).
{ intros x W;apply Keep;left;exact(proj1(Yhfk gate bs tx msg fence first band outer log buf x G Seed ltac:(lia)High W key Ptr)). }
pose proof(YyG _ _ _ _ _ _ Seed Bc)as Sc.
destruct(YMg gate copied child bs tx msg fence first band key stop Fr G Handle Obs)as(tab&Ec&Slot&Msg).
assert(Sl:Yao copied child 168 tab)by(split;[apply(Ycm copied child 168 Mc Fr);[lia|reflexivity]|exact Slot]).
pose proof G as(h&_&_&_&H&_&Hi&_&T&Fm&Fst&Top&_).
change(w2n Yy)with scratchStart in Hi.
destruct(Yhfp copied last child tab key bs pl rows n bo arr tx log builder msg fence first owns outer buf Mc Fr Key Ec Sl Msg Gc Cover Ic Mode ltac:(apply Cover;left;left;left;auto)ltac:(apply Cover;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (YsO key stop band Al Gap)Sc Low Big ltac:(lia)ltac:(lia)ltac:(left;right;auto)Tail)as(warmed&fin&W&End&Back&Kw& (Iw&Mw) &Gw&Bw).
pose proof(reached_trans _ _ _ _ _ _ At W)as Path.
destruct(Yhfj input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first outer buf D Sys Entry(reached_trans _ _ _ _ _ _ Guard Path)U P Time Gw Iw Mw Order Floor Kw Al Gap(YyG _ _ _ _ _ _ Sc Bw)Low Bound High End)as(post&z&Stores&Done&Eq&Gz&Bp).
pose proof(reached_trans _ _ _ _ _ _ Guard(reached_trans _ _ _ _ _ _ Path Stores))as Pub.
pose proof(YyG _ _ _ _ _ _(YyG _ _ _ _ _ _ Sc Bw)Bp)as Sp.
pose proof(Yd6y en post z child bs tx msg fence first owns Me Ev0 Cells Fr Link Pub(or_introl Reg)Gz Done)as Gend.
pose proof(Yhfl en post z child bs tx msg fence first owns outer log buf Me Ev0 Cells Fr Link Pub(or_introl Reg)Gz Done Sp ltac:(lia)High)as Bz.
destruct Same as(Next&EndArm).
assert(Fz:Yl end_arm=Yl z)by(now rewrite Exit,Back,Eq).
apply(Finish end_arm(reached_trans _ _ _ _ _ _ Guard Next)EndArm).
- change(YaV(Yl end_arm)bs tx msg fence first band);rewrite Fz.
exact(YBW z bs tx msg fence first owns band(fun b l O=>or_introl O)Gend).
- change(Ypc gate(Yl end_arm)bs outer log buf);rewrite Fz.
exact(YIg _ _ _ _ _ _ _ Bc(YIg _ _ _ _ _ _ _ Bw(YIg _ _ _ _ _ _ _ Bp Bz))).
Qed.
End QcCd.
Module QcCe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbWu Qb2 QT QtX Qa9 Qai Qaf Qbo7 QJ Qeq Qab Qdi Qfp QY QN QG Qay QXw.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem Yhfr input ctxt s0 k b sys fin lower rv after bs0 tx0 msg0 fence0 first0 owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO b ->reached YaO b body sys ->Yl sys=Yl b ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->reached body sys YaA after ->YaV after bs0 tx0 msg0 fence0 first0 owns ->Yal bs0 tx0/\Yf5 after tx0(YD bs0) /\Yb1 after bs0 tx0.
Proof.
intros D start At Entry Frame U P Ord SysRun After G0.
pose proof(evaluate_clock _ _ _ _ SysRun)as Clock.
destruct(YgLo input ctxt s0 k b sys lower D At Entry Frame ltac:(lia)U P)as(bo&arr&pl&rows&n&bs&Input&Journal&Rows).
destruct(Rows fin rv SysRun Ord)as(en&last&child&m&te&before&returned&out&tx&log&builder&operand&InitialGas&Credit&Target&CodeAtOpen&Test&Site&Run& (Ch&Name) &Layout&Packet&Link&Empty& (Order&Floor) &Block& (fence&first&G&Ix&hp&other&Hp&Linked&Links& (a&z&Both&LA&LB) &Sa&Sb) & (Inputs&Handle) &Inc).
pose proof(reached_trans _ _ _ _ _ _ At Entry)as Sys.
pose proof(YJ _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Sys)as C.
assert(en=after)by(eapply YOO;[exact C|eapply reached_trans;[exact Site|apply Yrf]|eapply reached_trans;[exact After|apply Yrf]]).
subst en.
destruct Block as(_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct G0 as(_&_&_&_&_&_&_&_&_&_&_&_&Bs0&Ts0&_).
rewrite Bs in Bs0;injection Bs0 as<-.
rewrite Ts in Ts0;injection Ts0 as<-.
destruct Ix as((_&Cache&Idx) &_);exact(conj Order(conj Cache Idx)).
Qed.
End QcCe.
Module QcCf.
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
Import QaC Qb7 QDf Qat QZ QT QU QfF Qaw QbS QKQ Qaa Qah QQ QcW QmW Qac Qai Qb5E Qbql QbJ Qaf Qbo7 QJ QaW QKi Qqk Qfn Qfp QY QN QG QAf Qbs QXw Qb50 Qbqg Qbqi.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
  Import QtL Qfx QlZ Qayx QaD Q0b Qc0 Qc66 QdS QwS Qar.
Theorem Yhfs input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->Y8l sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->forall actual,reached body sys YaA actual ->exists frame msg te tx log buf fence first floor,Ya actual(strlit "msg")msg/\opened_child_layout actual frame/\Yj actual frame 112=panSem.Word msg/\ Yht actual msg te/\Ydq actual frame msg/\Ygk actual msg bs/\ Yc7 actual bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ Yb6 actual tx/\system_builder_geometry sys bs tx arr buf floor/\ FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log).
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(Yh3K input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as(call&end_&msg&tx&log&buf&directory&floor&fence&first& (address&AddrFit&LogFit&FZero&FJ&FCap&FSlot&FLeaf&FRoots) &JournalName&TxW&HdMsg&CallSite&Wrap&Frame&Clock&Time&Msg&Front&Order&Floor&ArrBuf&Align&BufFit&G&Warm&C&First&Builder&target&Target&TargetLow&TargetNear&TargetWord&TargetRead).
pose proof(reached_trans _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
intros actual Here.
assert(Cs:code sys=Yi)by exact(YJ _ _(proj1 M)_ _ At).
destruct(YJs start call msg lower M Base Full U P Time Msg)as(ptr&Lo&Region&Field).
destruct(Yd1g input ctxt s0 k call msg lower D Full U P Time Msg)as(te&_&Gap&Sized&Link&Zero).
pose proof G as(h&old&fresh&_&_&_&_&_&Bs&_).
pose proof(Yd65 input ctxt s0 k call msg lower bs D Full U P Time Msg Bs)as Inputs.
rewrite<-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in CallSite,Wrap.
destruct(Yfc _ _ _ _ _ _ _ _ _ _ CallSite Wrap)as(vs&pc&ls&rt&val&returned&last&Args&Lookup&E&R&Post&Tail&Exit&Cl).
assert(EvalArgs:extra.OPT_MMAP(eval call)[Var Local(strlit "m")]=Some[ValWord msg])by(cbn[extra.OPT_MMAP eval];unfold Ya in Msg;rewrite Msg;reflexivity).
rewrite EvalArgs in Args;injection Args as<-.
pose proof(Ypw _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap EvalArgs Lookup R)as Shape.
unfold lookup_code in Lookup;rewrite(proj1 Mw),output_wrapper_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
destruct(YfC val Shape)as(packet& ->).
lazymatch type of R with evaluate(_,?st)=_=>set(wrapper:=st)in*end.
assert(Message:Ya wrapper(strlit "msg")msg)by reflexivity.
set(owns:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
destruct(Yh3M wrapper returned msg ptr packet bs pl rows n bo arr tx log buf cell directory floor fence first owns address(fun _ _ Own=>Own)Mw Message Region Field Lo Warm(Yert call wrapper bs pl rows n bo arr tx log buf cell directory floor _ eq_refl C) (conj AddrFit(conj LogFit(conj FZero(conj FJ(conj FCap(conj FSlot(conj FLeaf FRoots)))))))R)as(process&mid&frame&top&Preserved&Process&Body&Name&Prefix&Span96&Reservation&Pc&Finish&TxKeep).
pose proof(YQs wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as Fit.
pose proof(Y2B wrapper process msg bs packet top Inputs Prefix Fit)as Recipients.
assert(Empty:Yht process msg te).
{ destruct Prefix as[_ _ _ _ _ _ _ _ Keep].
split;[exact Sized|split;[exact Gap|]].
split;unfold Yj in*;rewrite Keep;first[assumption|rewrite Yo by(pose proof(w2n_lt packet);lia);lia]. }
pose proof(reached_trans _ _ _ _ _ _ E Process)as Psite.
assert(BodyTime:lower<=clock mid).
{ pose proof(YaP _ _ _ _ Psite)as T;rewrite Run,Body in T;cbn[snd]in T;lia. }
assert(Un:YC QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S0 A E0 B0 Arenas;exact(U p x f args b ls sh C0 S0 A E0 ltac:(lia)Arenas)).
assert(Pn:YB QG.entry_call start(lower+1))by(intros tag x sp fp S0 B0;exact(P tag x sp fp S0 ltac:(lia))).
destruct(Yh3Q input ctxt s0 k lower process mid frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence) (Yai owns packet top)address D Un Pn(fun b len Own=>or_introl Own) (reached_trans _ _ _ _ _ _ At Psite)Name Empty Reservation Recipients Pc Preserved Body BodyTime)as(after&tailfin&_&TailAt&_&_&_&_&NameA&Layout&_&LinkOpened&EnvOpened&HandleOpened&RecipientOpened&_&Owned&_&_&_&Below).
assert(actual=after)by(eapply YOO;[exact Cs|eapply reached_trans;[exact Here|apply Yrf]|exact(reached_trans _ _ _ _ _ _ Psite(reached_trans _ _ _ _ _ _ TailAt(Yrf after)))]).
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
rewrite YGg in Run,At.
destruct(YaE Qc0.fresh_tx_call YeVs sys fin rv eq_refl Run)as(mO&FreshO&_).
assert(VisitOpened:reached QG.entry_call start Qc0.fresh_tx_call sys).
{ eapply reached_child;[exact At|apply seq_left_run]. }
destruct(YeVr start sys mO M Base VisitOpened FreshO)as(tx0&Ts0Opened&FieldsO).
destruct ts_checks as(_&_&_&_&_&_&Mt&Mb&_).
rewrite(proj2(YhUo sys mO after YaA Cs FreshO(reached_trans _ _ _ _ _ _ Psite TailAt)(or_intror(conj Mt Mb)))),Ts0Opened in Ts;injection Ts as<-.
apply(Yh7 mO after tx0 FieldsO);intros spec IO;pose proof(YC9 spec IO).
unfold Yj;pose proof(w2n_lt hp);rewrite Below by(rewrite Yo by lia;lia).
rewrite(table_older_words _ _ _ _ Prefix)by(rewrite Yo by lia;lia).
apply(TxW mO FreshO);left;unfold YA;rewrite Yo by lia;lia.
Qed.
End QcCf.
Module QcCg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QDf QZ Qcc QlZ QxD Qaa Qao Qn5 QT2 QaK QQ QaI QC7 Qdj Qfx QAL QmW Qac Qai QaA Qbn QkV Qhk Qbo7 QJ Qab Qdi Qfp QY QN Qkk QG Qap Qae Qba.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Lemma Yhft {F}(start s post:state 64 F)lower child msg te bs tx fence first owns:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start YaA s ->lower<=clock post ->opened_child_layout s child ->Yj s child 112=Word msg ->Yht s msg te ->Ygk s msg bs ->Ydq s child msg ->YaV s bs tx msg fence first owns ->evaluate(preparation,s)=(None,post) ->memory post=memory s \/exists dispatch ended val,reached YaA s YaL dispatch/\ evaluate(YaL,dispatch)=(YdK false val,ended) /\ memory dispatch=memory s/\globals dispatch=globals s/\memory post=memory ended/\ Yd4 child/\YH child/\Yao dispatch child 112 msg/\ Ydq dispatch child msg/\Ygk dispatch msg bs/\ YaV dispatch bs tx msg fence first owns/\YgA dispatch(child+n2w 168)%w.
Proof.
intros M0 Base U P Here Time Layout Link(Size&Gap&Env&Zero)Inputs Handle Warm Run.
pose proof Layout as(Rec&Ev&_).
pose proof(path_mapped _ _ _ _ M0 Here)as M.
destruct(YaD YF preparation s)as(work&W).
destruct(YCs s post work(proj1 M)Run W)as[(Data&_)|(depth&finish&rv&j&_&Eq&PrepRun&_&Data&_&_&Visit)].
{ left;exact(f_equal fst Data). }
right;pose proof(Yrf s)as Prep.
pose proof(reached_trans _ _ _ _ _ _ Prep Visit)as Depth.
pose proof(path_mapped _ _ _ _ M Depth)as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem.
pose proof(f_equal snd Eq:globals depth=globals s)as Globals.
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(Ycm depth child 112 Md Rec);[lia|reflexivity]).
assert(Ed:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by(now rewrite Globals).
assert(L:Yj depth child 112=Word msg)by(unfold Yj;now rewrite Mem).
assert(E:Yj depth msg 8=Word te)by(unfold Yj;now rewrite Mem).
assert(Z:Yj depth te 152=Word(n2w 0))by(unfold Yj;now rewrite Mem).
destruct(YRl false depth finish child msg te rv(proj1 Md)Ed Dom L E Z PrepRun)as(dispatch&ended&val&At&Frame&Eval&End).
pose proof Warm as(hp&old&fresh&warm&Ptr&Align&Hi&_).
assert(Top:Yn depth hp)by(unfold Yn;now rewrite Globals).
pose proof(YbJ _ _ _ _ Depth)as Domain.
pose proof(QT2.reached_byte_order _ _ _ _ Depth)as Byte.
assert(WarmE:YaV dispatch bs tx msg fence first owns).
{ change(YaV(Yl dispatch)bs tx msg fence first owns);rewrite Frame.
change(YaV depth bs tx msg fence first owns).
apply(YIw s depth bs tx msg fence first owns hp hp Warm Ptr Top Align(conj(N.le_refl _)Hi));[now rewrite Globals|now rewrite Globals|exact Domain|exact Byte|intros;now rewrite Mem]. }
assert(Ready:Ygk dispatch msg bs).
{ change(Ygk(Yl dispatch)msg bs);rewrite Frame;change(Ygk depth msg bs).
unfold Ygk,Yj in*;now rewrite Mem. }
assert(WarmHandle:Ydq dispatch child msg).
{ change(Ydq(Yl dispatch)child msg);rewrite Frame;change(Ydq depth child msg).
unfold Ydq,Yj in*;now rewrite Globals,Mem. }
assert(DepthSlots:Yd4 child).
{ apply Ylw;rewrite<-(proj2 Md);apply(Ycm depth child _ Md Rec);[lia|reflexivity|lia|reflexivity]. }
exists dispatch,ended,val;split;[exact(reached_trans _ _ _ _ _ _ Depth At)|].
split;[exact Eval|].
split;[change(memory(Yl dispatch)=memory s);now rewrite Frame|].
split;[change(globals(Yl dispatch)=globals s);now rewrite Frame|].
split;[rewrite(f_equal fst Data:memory post=memory finish);change(memory(Yl finish)=memory ended);now rewrite End|].
split;[exact DepthSlots|split;[exact Rec|]].
split.
{ change(Yao(Yl dispatch)child 112 msg);rewrite Frame;exact(conj Dom L). }
split;[exact WarmHandle|split;[exact Ready|split;[exact WarmE|]]].
pose proof(evaluate_clock _ _ _ _ Run)as Tick.
apply(YuR start s depth dispatch lower child _ M0 Base U P(reached_trans _ _ _ _ _ _ Here Prep)ltac:(lia)Layout Visit Eq At).
destruct(YtE child Rec)as(High&Low);change scratchEnd with 2965299200 in High.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QcCg.
Module QcCh.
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
Import QaC Qct QcB9 Qc9x Qc9y Qc3h Qc9w QDf QZ QT Qag Qcc QlZ QU QZf Q5R Qoo QEj Qcl Q7l Qan Qaa Qao Qah Qaji QaE Qgy QaK QyO QQ Qa9 Qe8 Qac Qai QkV Qhk Qaf QJ QaW Qab Qaj Qbv Qdi QNC QY QaQ QN Qar Qkk QG Qay Qo4 QNP QbA.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Theorem Yhfu input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first outer buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->Yd4 child ->YH child ->Yao en child 112 msg ->Ydq en child msg ->Ygk en msg bs ->YeT en bs pl rows n bo arr tx log builder msg fence first ->YaV en bs tx msg fence first(band_owns(YS bs pl rows n bo arr tx log builder fence first)bs buf) ->Yal bs tx ->w2n YG<=w2n bs ->YgA en(child+n2w 168)%w ->Yf7 en bs outer ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n buf ->w2n buf<=w2n tx ->evaluate(YaL,en)=(YdK false rv,ended) ->exists gate z,reached YaL en YfI gate/\evaluate(YfI,gate)=(YdK false rv,z) /\ Yl ended=Yl z/\ YaV gate bs tx msg fence first(band_owns(YS bs pl rows n bo arr tx log builder fence first)bs buf) /\ YeT gate bs pl rows n bo arr tx log builder msg fence first/\Ydq gate child msg/\ Ypc en gate bs outer log buf.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs Handles G Order Floor Ord Seed Gap Bound EndBuf Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Entry))as Me.
destruct(YFg false _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YFI en msg bs Inputs)Run)as(site&last&target&Visit&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_);rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YHn),site)=(YdK false rv,last))in Eval.
destruct(YFJ false YaL en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yin(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(owns:=band_owns base bs buf).
assert(Gx:YaV ex bs tx msg fence first owns)by(change(YaV(Yl ex)bs tx msg fence first owns);rewrite Frame,Eq;exact G).
pose proof G as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,YcJ ptr 20 a ->exists b len,base b len/\YA b len a).
{ intros cell Owned;destruct(Yyk bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit cell Owned)as(base0&len&Cover&Cell);exists base0,len;exact(conj(or_introl Cover)Cell). }
destruct(Yd7c input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first owns(fun _ _ O=>or_introl O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)ltac:(intros x H;destruct(Q x H)as(d&l&O&C);exists d,l;exact(conj(or_introl O)C))Call)as(Ge&Word).
assert(Fex:Yl ex=Yl en)by(now rewrite Frame,Eq).
destruct(lookup_handles_data en ex bs pl rows n bo arr tx log builder msg fence first Handles(f_equal(@Yx _)Fex)(f_equal(@memaddrs _ _)Fex)(f_equal(@be _ _)Fex))as(Ix&Ox).
pose proof(YdbW input ctxt s0 k sys ex ef lower ptr val bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ Entry AtEx)U P Time Floor Ix Order Arg(YddD ex bs pl rows n bo arr tx log builder msg fence first ptr Ix ltac:(lia))Call)as Iy.
assert(Oy:ordered_message_handles ef bs msg).
{ assert(Keep:forall j,j+8<=176 ->Y8(memory ef)msg j=Y8(memory ex)msg j).
{ intros j Off;unfold Y8;rewrite Word;[reflexivity|left;unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia]. }
unfold ordered_message_handles in*;rewrite !Keep by lia;exact Ox. }
assert(Te:lower<=clock ef).
{ pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ Entry AtEx))as T;rewrite Call in T;cbn[snd]in T;lia. }
assert(Pre:band_state en bs tx msg fence first base outer log buf ex).
{ split;[apply YAe;exact Gx|intros x _;exact(f_equal(fun f=>memory f x)Fex)]. }
pose proof(Yhdc input ctxt s0 k sys ex ef val lower en base outer buf bs pl rows n bo arr tx log builder msg fence first ptr D Sys(reached_trans _ _ _ _ _ _ Entry AtEx)U P Te Floor Gap ltac:(lia)Seed ltac:(lia)EndBuf Pre(proj1 Ix)(proj1(proj2 Ix))(proj2(proj2 Ix))Order Arg(YddD ex bs pl rows n bo arr tx log builder msg fence first ptr Ix ltac:(lia))Call)as Kept.
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
destruct(YK1 _ _ _ _ msg rv(YJ _ _(proj1 Me)_ _ Post)Post Mp Tail)as(gate&z&Gate&_&Gp&R&Z).
assert(Obs:forall a,Ylg en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yl gate)a=memory en a);rewrite Gp,FramePost.
change(memory ef a=memory en a);rewrite(Word a Where).
change(memory(Yl ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:Ydq gate child msg).
{ exists tab;split.
- rewrite(proj2(Yaj _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Gate));exact Ev.
- split;unfold Yj;rewrite Obs;try assumption.
+right;split;[rewrite Yo by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
+left;unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
assert(Eg:Yl gate=Yl ef)by(now rewrite Gp,FramePost).
exists gate,z;split;[exact Gate|split;[exact R|split;[now rewrite Final,Exit,Z|]]].
split;[change(YaV(Yl gate)bs tx msg fence first owns);rewrite Eg;exact Ge|].
split;[exact(lookup_handles_data ef gate bs pl rows n bo arr tx log builder msg fence first(conj Iy Oy)(f_equal(@Yx _)Eg)(f_equal(@memaddrs _ _)Eg)(f_equal(@be _ _)Eg))|].
split;[exact Handle|exact(proj2(band_state_frame en ef gate bs tx msg fence first base outer log buf Eg Kept))].
Qed.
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
Import QaC Qc9z QcCd QcCF QcCe QcCf Qc9x QcCg QcCh QcCT Qc3h Qc9w Qb2 Qat Q6D QT QU Qaw Qan Qah Qaji QaE QT2 QtX QQ QaI Qno Qe8 Qai Qb5E Q67 QJ Qeq Qab Qfp QY QaL QaQ QN QG Qay QtL Qba.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import alignment.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem Yhfv input ctxt s0 k b sys fin lower bs pl rows n bo arr cell rv after msg tx0 log buf floor0 tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO b ->reached YaO b body sys ->Yl sys=Yl b ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->Y8l sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys YaA after ->Ya after(strlit "msg")msg ->YbD after msg ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->system_builder_geometry sys bs tx0 arr buf floor0 ->w2n YG<=w2n bs ->88<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n buf ->Yf7 after bs tab ->Yhfc after bs buf ->forall post,evaluate(preparation,after)=(None,post) ->lower<=clock post ->Ypc after post bs tab log buf/\YhfJ post bs buf.
Proof.
intros D start Beacon Entry Frame U P Cut Run S Cell Here Name Warm J Geo Sponge Low Gap Bound Seed Snap post Eval Time.
pose proof(reached_trans _ _ _ _ _ _ Beacon Entry)as Sys.
destruct(YUI start sys body(evaluate_decls_functions _ guestAst s0 D)eq_refl eq_refl Sys)as(out&Out&Site).
destruct(Yhfs input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S Cell after Here)as(child&m&te&tx&j&buf1&fence&first&floor&Nm&Layout&Link&Empty&Handle&Input&G&Fields&Geo1&J1).
unfold Ya in Name,Nm;rewrite Name in Nm;injection Nm as<-.
rewrite J in J1;injection J1 as<-.
pose proof(system_builder_key _ _ _ _ _ _ Geo1)as K1;rewrite(system_builder_key _ _ _ _ _ _ Geo)in K1;injection K1 as<-.
pose proof(system_builder_buffer_bound _ _ _ _ _ _ Geo1)as Bt.
pose proof(system_builder_buffer_order _ _ _ _ _ _ Geo1)as Ab.
destruct(Yhfr input ctxt s0 k b sys fin lower rv after bs tx msg fence first _ D Beacon Entry Frame U P Cut Run Here G)as(Order&Cache&Idx).
set(base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
pose proof(Yhbj after bs tx msg fence first base buf G(conj Warm Fields)ltac:(pose proof(proj1 Order);lia)ltac:(lia)ltac:(lia) (proj2(Snap after(fun _ _ _=>eq_refl))))as Plus.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
assert(Un:YC QG.entry_call start(lower+1))by(intros p x f args bd ls sh C0 S0 A E0 B0 Arenas;exact(U p x f args bd ls sh C0 S0 A E0 ltac:(lia)Arenas)).
assert(Pn:YB QG.entry_call start(lower+1))by(intros tag x sp fp S0 B0;exact(P tag x sp fp S0 ltac:(lia))).
destruct(Yhft start after post lower child msg te bs tx fence first _ M(Yab _ _ _ D)Un Pn(reached_trans _ _ _ _ _ _ Sys Here)Time Layout Link Empty Input Handle Plus Eval)as[Skip|(en&ended&val&V&Call&Mem&Gl&Exit&Cells&Fr&Slot&Wh&Inputs&Ge&Ord)].
{ split;[intros x _;now rewrite Skip|].
intros t Keep;apply(YhfK after bs tx msg fence first base buf(YAe after _ _ _ _ _ _ Plus)t);intros x H;now rewrite(Keep x H),Skip. }
pose proof(YbJ _ _ _ _ V)as Dom;pose proof(QT2.reached_byte_order _ _ _ _ V)as Byte.
assert(Ix:YeT en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ split.
- split;[apply Ycxd;exact(YBW en bs tx msg fence first(band_owns base bs buf)base(fun b n O=>or_introl O)Ge)|].
exact(conj(Yw0 after en _ _ Cache Gl Dom Byte Mem)(YFt after en _ _ Idx Gl Dom Byte Mem)).
- destruct G as(h&os&fs&ws&_&_&_&B&T&Fm&_).
destruct Warm as(W1&W2);unfold ordered_message_handles;rewrite Mem;split;lia. }
pose proof(reached_trans _ _ _ _ _ _ Here V)as Visit.
assert(T:lower<=clock(snd(evaluate(body,sys))))by(rewrite Run;exact Cut).
assert(Be:Ypc after en bs tab log buf)by(intros x _;now rewrite Mem).
destruct(Yhfu input ctxt s0 k sys en ended val lower child bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first tab buf D Sys Visit U P T Cells Fr Slot Wh Inputs Ix Ge Order Sponge Ord(YyG _ _ _ _ _ _ Seed Be)Gap Bound ltac:(lia)Call)as(gate&z&At&R&Back&Gg&Ig&Hg&Bg).
pose proof(YIg _ _ _ _ _ _ _ Be Bg)as Before.
pose proof Wh as(_&Ev&_).
destruct(Yhfq input ctxt s0 k sys en gate z val lower child bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first tab buf D Sys Visit At U P T Ev Cells(proj2 Slot)Hg Fr Gg Ig Order Sponge(YyG _ _ _ _ _ _ Seed Before)Gap ltac:(lia)Bound ltac:(lia)R)as(Gz&Bz).
assert(End:memory post=memory z)by(rewrite Exit;exact(f_equal(@memory _ _)Back)).
split.
- intros x W;rewrite End,(Bz x W);exact(Before x W).
- intros t Keep;apply(YhfK z bs tx msg fence first base buf(YAe z _ _ _ _ _ _ Gz)t);intros x H;now rewrite(Keep x H),End.
Qed.
End QcCi.
Module QcCj.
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
Import QcC QoD Qzw QbQw Qb8x Qt4 Qbpw Qat QZ Qag Ql3 Qa5 QgN Qcs QaE Qn2 Qbr QaR QQ QaI Qac Qab Qn6 QN Qau Qae QcI.
Open Scope N_scope.
Local Opaque Yi evaluate.
Definition cache_safe_row {F}(last:state 64 F)row:=forall ws item,Yaz last ws item ->Yau(YV row)item.
Section Exit.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Theorem Yhfw endrun tailfin ret lower:mapped head ->evaluate(driver,head)=(Some(panSem.Return ret),endrun) ->Yl tailfin=Yl endrun ->lower<=clock endrun ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address -> (forall x,Qbr.driver_prefix head x ->Yan Yaq x=true ->lower<clock x ->G x/\YhG bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x/\Yfh bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)) ->YcM tailfin bs.
Proof.
intros Mh Run Exit Time Fit Before After Low Addr Ready.
destruct(Yh2M head endrun ret(proj1 Mh)Run)as(x&mid&ep&fin&Pr&On&Lt&Frame&Epi&Root&End).
destruct(Ready x Pr On ltac:(lia))as(Gx&Live&J).
pose proof(path_mapped _ _ _ _ Mh(Yck head x Pr))as Mx.
assert(M:mapped mid)by(change(mapped(Yl mid));rewrite Frame;exact Mx).
pose proof(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Frame Gx)as Gm.
assert(Lm:YhG bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)mid).
{ eapply YyH;[exact Frame|exact Live]. }
destruct(Yf17 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address mid ep M Gm Lm Fit Before After Low Addr Epi)as(_&_&Replay&_).
pose proof(YRv(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ J)as Rx.
destruct(proj1(Replay(Yf13(dec_clock x)mid bs tx msg Frame Rx)))as(_& (_&hp&item&P& (D&Cell) &R&W) &_).
pose proof(YI _ _ _ _ Epi M)as Me.
apply(YnZ fin tailfin bs(eq_trans Exit End)).
pose proof(YNJ ep fin Root)as Mem.
destruct(evaluate_invariants _ _ _ _ Root)as(Dom&_&Byte&_).
exists hp,item;split.
- unfold Yn.
assert(Key:FLOOKUP(globals fin)(strlit "heap_ptr")=FLOOKUP(globals ep)(strlit "heap_ptr")).
{ refine(Yap(strlit "heap_ptr")(fun _=>false)_(YoN,ep)(proj1 Me)_ _ _ Root).
- apply forallb_forall;intros row _;reflexivity.
- reflexivity. }
rewrite Key;exact P.
- split;[split;[now rewrite Dom|unfold Yj;now rewrite Mem]|exact(conj(Yid ep fin hp item Mem Dom Byte R)W)].
Qed.
End Exit.
End QcCj.
Module QcCk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaC Qbk Qat QZ QbS Qaa QgN QJI Qcv QaQ Qar QaT Qae QbA Qfj.
Open Scope N_scope.
Import list.
Import extra.
Lemma Yhfx {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet(stop:word 64):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in YZ s bs tx msg fence first owns ->88<=w2n pl ->w2n buf+64<=w2n tx ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->memaddrs t=memaddrs s ->be t=be s -> (forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory t a=memory s a) -> (forall k,List.In k YrQ ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->YcM s bs ->YcM t bs.
Proof.
intros owns(hp&os&fs&ws&H&Al&Max&BH&TH&Fence&MH&First&_&_&Block&Tx&Warm&Group&_)L B Packet End D Byte Keep Keys(h&item&P0& (Domain&Cell) &R&W).
unfold Yn in H,P0;rewrite H in P0;injection P0 as<-.
assert(In:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybo s bs _ _ _ Block In)as(pre&q&post&ListEq&Sq&_).
assert(Member:List.In q os)by(rewrite ListEq;apply in_elt).
assert(I:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;auto).
destruct(proj1 Group q I)as(Ready&Apart).
assert(E:item=q).
{ apply(Ya8 s hp hp item q(proj1 R)Ready).
pose proof(proj2 Sq)as Q;cbn[YaJ record_offset]in Q;congruence. }
subst item.
exists hp,q;split;[unfold Yn;rewrite(Keys(strlit "heap_ptr")ltac:(cbn;tauto));exact H|split].
- split;[now rewrite D|].
unfold Yj;rewrite Keep;[exact Cell|].
intros i Hi Eq;apply(f_equal(@w2n 64))in Eq;pose proof(w2n_lt stop).
rewrite !Yo in Eq by lia;lia.
- split;[|exact W].
apply(YeM s t hp q R D Byte).
intros b len x Seg C;apply Keep;intros i Hi Eq;subst x.
pose proof(Apart packet(w2n stop-w2n packet)b len(or_intror(conj eq_refl eq_refl))Seg)as Gap.
unfold YA in C;unfold YU in Gap.
rewrite Yo in C by(pose proof(w2n_lt stop);lia);lia.
Qed.
End QcCk.
Module QcCl.
Import Qm0 QbY2 Q1u Qb8Y Qb8X Qb8W Qan Qbnm QaxO Qbmq Qbmr Qbo8 Qbq3 Qbpq Qbqp Qbqq Qbpn Qaa QOP QnX QayP Qc2e Qbbk QaJ QA6 QbY1 QgG Qbrp QnS QbSV Qn2 QbQw QaR Qjv Qc2f Q8L Qe5 QbSU QbST QbSS QbSR QcM QbQx QbSP QbSL QbSO QbSN Qb8 Qb5s QbRx Qnf Qa5 QbRu Qc2g Qb8R QE1 Qag QbW Q6D Qc3f Qc3e Q2M Qc3h QH3 Qc3j Qb5E.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC QbS Qat Qai QbT Qfp QaI QU Qab QN QT QJ QG QtL QbXB Qc3o Qc3p Qbyp Qbyv Qc3q Qc3r Qc3s Qc3v.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaI.
Import Qc2g Qy9 FrameIterationWork QaF Ql3 Qb5k.
Import QN Qb5E Qfp Qb2.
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
Import QaC Qat QbS QU QbT QfA QJ.
Import alignment.
Import Qai.
Import panLang.
Import Qae.
  Import QtL Qai.
Import list.
Import pan_commonProps.
Import Qae QaC QU QT QJ Qat.
Import Base.
Import words alignment.
Import QT QU Qab QJ Qae.
Import QbS QaC QG QfA Qat.
Import Quu Qy9 Ql3 QKZ QbT QtL.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qc6E.
  Import Qc3j Qaf QTp QdT Qcb Qan QQ QG QY Qab Qac Qah Qb9 QpW Qaw Qbqp Qbqq QaT Qaa Qc6H Qb8F QbRs Qc2g.
  Import QbTk Qe4 BBCopy Qc6I Qg6 QAM QbVk Qc6J QbVd Qb4n QrL QbW.
Import Qc6K QbSy Qc6R QAy QgG QU.
Import Qbbb QZy Qc6W Qc6a QC8 QbWV Qzw Qjv Qt4 Qfk QbWb QbiP QbiQ QbiR QbiT QbiW QbiX QbiY Qc6s Qbbq Qc6t QbWc Qbm6 Qc6u Qbm7 Qc6y Qc7n Qc7o Qc7p QbWY Qbfw QbWa QbWZ Qbyw QMD Qc7q Qbm9 Qa9 Qgf Qc7t Qbuw Qbvn Qc84 Qbux Qbv8 Qc87 Qbuv Qpu Qbmu QbTl.
Definition dispatch_snapshot(start:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo(a:state 64 HostMemory.HostMemory):Prop:=YeW bs tx msg fence first a/\ YfW a bs pl rows n bo arr tx log buf address msg fence first lo/\ exists kb,w2n kb+128<=w2n pl/\FLOOKUP(globals a)Yeo=Some(ValWord kb) /\ storage_layout start a bs pl rows n bo arr tx log buf address msg fence first lo kb.
Import Qc89 Qbpt Qbra Qc8C Qc8I Qby2 Qc8J QbzM QbzA QbzG Qc86 Qc8K Qbrz QbsD QbsE Qbsk Qbsl Qbuu.
Lemma after_storage_cases n:List.In n YhVL ->~(160<=n<=164) ->n<>71 ->n<>84 ->n<>85 ->n<>255 ->~(n=244 \/n=250) ->~(n=241 \/n=242) ->(n=240 \/n=245).
Proof.
intros I No NS NL NW ND NQ NP;unfold YhVL in I;cbn[List.In]in*.
repeat destruct I as[<-|I];try contradiction;first[tauto|lia].
Qed.
Import Qbuv QbvU Qc8L QbvT QbvS Qc8n Qbvo Qc6X QbpN Q6V Qc9l Qc9v Qc8p Qbq2 Ql3 QhH QcAK QcAQ QcAa QcAl QcB0 QcBB QcBK QcBi QcBm QcBu QcBz QcCA QcCB QcCC QcAE QcA7 Qb8 QcA6 QcCD Qc9x QcCG Qb1L QcCX Qay Qc9w Qc9z QaE Qc6V QcCi Qc9k QcCj QcCk QgN Qc9i.
Definition Yhfy(start sys:state 64 HostMemory.HostMemory)bs arr:=exists before mark packet,reached sys_body sys YeH before/\ Ya before(strlit "out")packet/\evaluate(Yba,before)=(None,mark) /\ YhbM start sys mark bs arr packet.
Theorem Yhfz input ctxt s0 k beacon sys fin lower bs pl rows n bo arr cell env rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO beacon ->Ya beacon(strlit "pl")pl ->YxO Yk3 beacon sys ->reached QG.entry_call start sys_body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(sys_body,sys)=(Some(panSem.Return rv),fin) ->YbR beacon bo arr pl rows n bs cell ->w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->w2n(YD bs)+64<=w2n env ->w2n env+8<=w2n bo -> (forall j,FLOOKUP(globals sys)(strlit "journal")=Some(ValWord j) ->w2n j+YP<=w2n env) ->YezV sys lower pl bo/\ (forall h z r,reached sys_body sys driver h ->evaluate(driver,h)=(Some(panSem.Return r),z) ->forall a,Yezo h bs pl bo a ->memory z a=memory h a) /\ (Yhfy start sys bs arr/\YNt sys fin rv bs pl rows n bo arr cell/\YcM fin bs/\ exists before mark,reached sys_body sys YeH before/\ evaluate(Yba,before)=(None,mark) /\ (forall a,scan_words start pl bo a ->memory mark a=memory before a)) /\ (YOu start sys lower(bo+n2w 24)%w/\YOu start sys lower(bo+n2w 32)%w) /\YOu start sys lower env.
Proof.
intros D start Beacon Local Entry Root U P Time Run Prior Sp Cell Band Room JournalBound.
destruct(YhbR input ctxt s0 k beacon sys fin lower bs pl rows n bo arr cell rv D Beacon Local Entry Root U P Time Run Prior Sp Cell)as(after&tailfin&child&msg&before&mark&last&packet&tx&log&buf&dir&floor&fence&first&target&stop&address&AF&TA&Msg&Warm&Journal&At&Child&Tail&Name&Inc&Mark&End&Clock&Target&Geo&Fit&Len&Cases).
assert(Cut:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(YhRR input ctxt s0 k beacon sys lower bo arr pl rows n bs cell D Beacon Local Root Entry Cut U P Prior Sp Cell)as(First&EntryFrame&Pair).
destruct(Y9d input ctxt s0 k sys lower beacon sys bs pl rows n bo arr cell D Root Cut U P Beacon EntryFrame(YesH sys bo arr pl rows n bs cell Pair))as(Low&Initial&_).
destruct(YhRL sys bs arr Low Initial)as(Rows&tab&Empty).
destruct(Yhfh after input ctxt s0 k beacon sys fin lower bs bo arr pl rows n cell tx log buf tab floor rv D Beacon Entry Root U P Time Run Pair Initial Empty Journal Geo Cell At)as(InitBand&BandSnap).
destruct Cases as(launch&launched&head&endrun&ret&Visit&Call&Quiet&Active&Group&Head&Drive&E&Seed&HeadGroup&Joint& (Placed&BufHead&Place& (Aligned&RootFields) &SlotHead) &Orders&Marks&TimeH&Packets&Restore&Build).
pose proof(YhPA input ctxt s0 k beacon sys fin rv lower bs tx msg fence first _ head D Beacon First EntryFrame U P Run Time(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)) (proj1 Joint)BufHead SlotHead)as ReadSeed.
assert(Mstart:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ Mstart Root)as Msys.
pose proof(path_mapped _ _ _ _ Msys At)as Ma.
pose proof(path_mapped _ _ _ _ Ma Visit)as Ml.
pose proof(path_mapped _ _ _ _ Ml Head)as Mh.
pose proof(Yg8z head lower bs pl rows n bo arr tx log buf msg fence first packet address Mh Placed(proj1 Orders)BufHead Packets ReadSeed)as SeededReads.
pose proof(YgAm bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first input ctxt s0 k head lower D(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))))as ToSteps.
pose(ReadHead:=fun residual=>SeededReads(ToSteps residual)).
assert(Fences:w2n pl+64<=w2n fence/\w2n bo+72<=w2n fence).
{ pose proof Prior as((_&_&PL&_) & (idx&h&key&j&hdr&t0&_&_&_&_&_&_&_&BA&_) &_).
pose proof(proj1 Joint)as(_&_&_&_&_&_&_&BT&TX&_).
pose proof(system_builder_buffer_bound _ _ _ _ _ _ Geo).
pose proof(system_builder_buffer_order _ _ _ _ _ _ Geo);lia. }
destruct(YUI start sys sys_body(evaluate_decls_functions _ guestAst s0 D)eq_refl eq_refl Root)as(out&Out&Site).
assert(B80:w2n bs+80<=w2n log)by exact(YhPC input ctxt s0 k out sys lower bs pl rows n bo arr cell tx buf floor log D Out Site Cut U P Pair Geo Journal).
pose proof Seed as(_&Addr&AfterLog&_).
assert(LogLow:88<=w2n log)by(pose proof Prior as((_&PLow&PL&_) &_);lia).
pose(Inv:=YDe bs pl rows n bo arr tx log buf cell dir msg fence first floor(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) (F:=HostMemory.HostMemory)).
pose(Live:=fun x:state 64 HostMemory.HostMemory=>Yj7 x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)).
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)))as Seen.
pose proof(YesH _ _ _ _ _ _ _ _ Pair)as((SysBs&_) &_).
pose proof(YgA1 input ctxt s0 k sys lower bs log D Root Cut U P SysBs Journal)as KeyGap.
assert(Sponge:w2n YG<=w2n bs)by lia.
pose proof(Yfyv input ctxt s0 k beacon sys fin lower rv head D Beacon Entry Root U P Time Run(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)))as Meter.
assert(CutHead:lower<=clock head)by(pose proof(evaluate_clock _ _ _ _ Drive);lia).
pose proof(Yfyx input ctxt s0 k lower head bs tx msg fence first _ D U P Seen CutHead Meter Place(proj1 Joint)RootFields)as Base.
pose proof(Yfyw start head Meter BufHead(proj1(proj1 Base)))as SeedB.
assert(PathAt:forall cut,lower<=cut ->YgAc start head cut bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) ->forall pre,Qbr.driver_prefix head pre ->Yan Yaq pre=true ->cut<=clock pre ->YfY start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre/\YbX start pre).
{ intros cut Le WriterSteps.
assert(Uc:YC QG.entry_call start cut)by(intros p u f args q ls sh Full R0 Here E0 T A;exact(U p u f args q ls sh Full R0 Here E0 ltac:(lia)A)).
assert(Pc:YB QG.entry_call start cut)by(intros tag u sp fp R0 T;exact(P tag u sp fp R0 ltac:(lia))).
pose proof(YgAd input ctxt s0 k cut head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)D B80 AfterLog Seen WriterSteps)as ShortSteps.
pose proof(YgAV input ctxt s0 k cut head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)D Uc Pc B80 AfterLog Seen ShortSteps)as CopySteps.
pose proof(YgAR input ctxt s0 k cut head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)D Uc Pc Sponge B80 AfterLog Seen CopySteps)as OutSteps.
pose proof(YgAN input ctxt s0 k cut head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)D Uc Pc B80 AfterLog Seen OutSteps)as MemSteps.
pose proof(YgAJ input ctxt s0 k cut head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)D Uc Pc B80 AfterLog Seen MemSteps)as Steps.
pose proof(YgAB input ctxt s0 k cut head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)D B80 AfterLog KeyGap Seen(fun a z j H On Run Next Cut Bh Bx W Rest=>proj1(Steps a z j H On Run Next Cut Bh Bx W Rest)))as Div.
pose proof(Yg8k input ctxt s0 k cut bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)D Uc Pc B80 AfterLog head Seen Base Packets SeedB(fun a z j H On Run Next Cut Bh Bx W Short=>proj2(Steps a z j H On Run Next Cut Bh Bx W(Yg5N _ _ _ Short))Short) (YgA5 input ctxt s0 k cut head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)D B80 AfterLog Seen(YgA7 input ctxt s0 k cut head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)D B80 AfterLog Seen Div)) )as PrefixesAt.
exact PrefixesAt. }
pose proof(YgCZ start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)lower PathAt(fun cut _ RR=>Yg8z head cut bs pl rows n bo arr tx log buf msg fence first packet address Mh Placed(proj1 Orders)BufHead Packets ReadSeed(YgAm bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first input ctxt s0 k head cut D Seen RR)))as CoupledAt.
pose proof(YgDd start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)lower input ctxt s0 k sys D eq_refl Sponge Mstart(Qaw.Yab guestAst _ s0 D)Seen U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))ltac:(rewrite Run;exact Time))as Memory.
pose proof(YhVK input ctxt s0 k lower beacon sys fin rv after launch launched head endrun ret child bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop D U P Beacon First EntryFrame Time Run At Visit Call Head Drive Active Quiet Group)as CacheBase.
pose(Coupled:=fun Steps0=>CoupledAt(Memory(Yh5W start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)lower input ctxt s0 k sys D eq_refl Mstart(Qaw.Yab guestAst _ s0 D)Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))ltac:(rewrite Run;exact Time)U P Meter Aligned Journal AfterLog B80 KeyGap Sponge CacheBase Steps0))).
pose(Funded:=Yh5T start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)lower).
assert(FundedPast:Funded ->YAZ start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)lower/\Yq6 head lower).
{ intro Steps.
destruct(Coupled(or_intror Steps))as(Pack&Reads).
assert(Past:YAZ start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)lower).
{ intros pre Prefix On High.
destruct(PathAt lower(N.le_refl _)Pack pre Prefix On ltac:(lia))as(Sep&Bank).
exact(conj Sep(conj Bank(Yg90 start pre bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(ReadHead Reads pre Prefix On ltac:(lia))Bank))). }
split;[exact Past|].
exact(Yh5V start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)lower input ctxt s0 k sys D eq_refl Mstart(Qaw.Yab guestAst _ s0 D)Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))ltac:(rewrite Run;exact Time)U P Meter Aligned Journal AfterLog B80 KeyGap Sponge CacheBase Steps lower(N.le_refl _)Past). }
pose(Snapshot:=dispatch_snapshot start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
pose(LocalDispatch:=fun x y:state 64 HostMemory.HostMemory=>Yve start head x lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) /\ Yfh bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first y).
assert(FullLocal:forall x y,reached driver head Yz x ->evaluate(Yz,x)=(None,y) ->Funded ->LocalDispatch x y).
{ intros x y Hit RunD Steps.
destruct(FundedPast Steps)as(Past&Credit).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))as SelfPath.
destruct(Yh2E start sys head x y endrun ret(proj1 Mstart)Root SelfPath Drive Hit RunD)as(z&Trace&On&Eq&ClockY).
pose proof(Yh2F head z lower ltac:(rewrite Drive;exact TimeH)Trace On)as Strict.
pose proof(YpD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock z)y(eq_sym Eq) (proj2(proj2(Past z Trace On Strict))))as JointY.
split;[|exact JointY].
destruct(YgGM start sys head x lower Mstart Root SelfPath Hit ltac:(rewrite Run;exact Time))as(pre&Prefix&OnPre&Before&FramePre).
exists lower,pre;exact(conj(N.le_refl _)(conj Prefix(conj OnPre(conj Before(conj FramePre(conj Past Credit)))))). }
assert(FullDispatch:(forall x y(op:word 8),reached driver head Yz x ->eval x Yar=Some(ValWord(w2w op)) ->~Ye5 x op ->evaluate(Yz,x)=(None,y) ->lower<=clock y ->Inv x ->Ycp x ->driver_orders bs pl bo msg tx head x ->Live x ->LocalDispatch x y ->Snapshot x ->Inv y/\driver_orders bs pl bo msg tx head y)).
{ intros x y op Hit Fetch No RunD TimeD Ix Sx Ox Lx LocalAt SnapshotAt.
destruct(classic((w2n op=71 \/w2n op=49 \/w2n op=63 \/w2n op=59 \/w2n op=60)))as[Kind|NotSelf].
{ pose proof(proj1 LocalAt)as AtHead.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))as SelfPath.
destruct(Y7P start head x lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)AtHead)as(JointX&Copy&Safe).
destruct(YnR input ctxt s0 k beacon lower D U P ltac:(pose proof(Yay _ _ _ _ First);lia)Beacon)as(payload&hdr0&out0&cnt&_&Nib&SP&LocalPl&_).
unfold Ya in LocalPl,Local;rewrite Local in LocalPl;injection LocalPl as<-.
pose proof Pair as((_&_&PL&_) & (idx&hp&key&j&hdr&tab0&_&_&J&_&_&_&LogEnd&BA&_) &_).
rewrite Journal in J;injection J as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
unfold w2w in Fetch.
destruct Kind as[Code|Kind].
- rewrite Code in Fetch.
destruct(YhXh input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address(w2n packet+96)D Mstart(Qaw.Yab guestAst _ s0 D)U P Root SelfPath Hit ltac:(rewrite Run;exact Time)AtHead JointX SP Nib PL B80 AfterLog ltac:(lia)BA ltac:(lia)Fetch RunD(conj Ix Ox)Lx(proj1 SnapshotAt))as(Post&Sy&Ly).
exact Post.
- destruct(YhVF input ctxt s0 k(w2n op)lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address(w2n packet+96)D Mstart(Qaw.Yab guestAst _ s0 D)U P Root SelfPath Hit ltac:(rewrite Run;exact Time)AtHead JointX SP Nib PL B80 AfterLog ltac:(lia)BA ltac:(lia)KeyGap Kind Fetch RunD(conj Ix Ox)Lx)as(Post&Sy&Ly).
exact Post. }
destruct(classic(w2n op=84))as[Code|NotStorage].
{ pose proof(proj1 LocalAt)as AtHead.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))as SelfPath.
destruct(Y7P start head x lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)AtHead)as(JointX&Copy&Safe).
destruct(YnR input ctxt s0 k beacon lower D U P ltac:(pose proof(Yay _ _ _ _ First);lia)Beacon)as(payload&hdr0&out0&cnt&_&Nib&SP&LocalPl&_).
unfold Ya in LocalPl,Local;rewrite Local in LocalPl;injection LocalPl as<-.
pose proof Pair as((_&_&PL&_) & (idx&hp&key&j&hdr&tab0&_&_&J&_&_&_&LogEnd&BA&_) &_).
rewrite Journal in J;injection J as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
unfold w2w in Fetch.
rewrite Code in Fetch.
destruct SnapshotAt as(ReadX&_&kb&Kpl&StableX&LayoutX).
destruct(YhRW input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address(w2n packet+96)kb D Mstart(Qaw.Yab guestAst _ s0 D)U P Root SelfPath Hit ltac:(rewrite Run;exact Time)AtHead JointX SP Nib PL B80 AfterLog ltac:(lia)BA ltac:(lia)KeyGap Kpl Fetch RunD(conj Ix Ox)StableX ReadX LayoutX)as(Post&Sy&Ly&_).
exact Post. }
destruct(classic(w2n op=85))as[Code|NotWrite].
{ pose proof(proj1 LocalAt)as AtHead.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))as SelfPath.
destruct(Y7P start head x lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)AtHead)as(JointX&Copy&Safe).
destruct(YnR input ctxt s0 k beacon lower D U P ltac:(pose proof(Yay _ _ _ _ First);lia)Beacon)as(payload&hdr0&out0&cnt&_&Nib&SP&LocalPl&_).
unfold Ya in LocalPl,Local;rewrite Local in LocalPl;injection LocalPl as<-.
pose proof Pair as((_&_&PL&_) & (idx&hp&key&j&hdr&tab0&_&_&J&_&_&_&LogEnd&BA&_) &_).
rewrite Journal in J;injection J as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
unfold w2w in Fetch.
rewrite Code in Fetch.
destruct SnapshotAt as(ReadX&_&kb&Kpl&StableX&LayoutX).
destruct(YhRX input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address(w2n packet+96)kb D Mstart(Qaw.Yab guestAst _ s0 D)U P Root SelfPath Hit ltac:(rewrite Run;exact Time)AtHead JointX SP Nib PL B80 AfterLog ltac:(lia)BA ltac:(lia)KeyGap Kpl Fetch RunD(conj Ix Ox)StableX Addr ltac:(lia)Len ReadX LayoutX)as(Post&Sy&Ly&_).
exact Post. }
destruct(classic(w2n op=255))as[Code|Not255].
{ pose proof(proj1 LocalAt)as AtHead.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))as SelfPath.
destruct(Y7P start head x lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)AtHead)as(JointX&Copy&Safe).
destruct(YnR input ctxt s0 k beacon lower D U P ltac:(pose proof(Yay _ _ _ _ First);lia)Beacon)as(payload&hdr0&out0&cnt&_&Nib&SP&LocalPl&_).
unfold Ya in LocalPl,Local;rewrite Local in LocalPl;injection LocalPl as<-.
pose proof Pair as((_&_&PL&_) & (idx&hp&key&j&hdr&tab0&_&_&J&_&_&_&LogEnd&BA&_) &_).
rewrite Journal in J;injection J as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
unfold w2w in Fetch.
rewrite Code in Fetch.
destruct SnapshotAt as(ReadX&LogsX&kb&Kpl&StableX&LayoutX).
exact(Yh4q cell dir floor packet stop input ctxt s0 k sys head x y lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart(Qaw.Yab guestAst _ s0 D)U P Root SelfPath Hit ltac:(rewrite Run;exact Time)AtHead Sponge Fetch RunD AfterLog B80 JointX(proj1 Ox)ReadX LogsX LayoutX eq_refl PL LogEnd BA ltac:(lia)SP Nib(proj1 Fences) (proj2 Fences) (conj Ix Ox)). }
destruct(classic((w2n op=240 \/w2n op=245)))as[Code|NotCreateLaunch].
{ pose proof(proj1 LocalAt)as AtHead.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))as SelfPath.
destruct(Y7P start head x lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)AtHead)as(JointX&Copy&Safe).
destruct(YnR input ctxt s0 k beacon lower D U P ltac:(pose proof(Yay _ _ _ _ First);lia)Beacon)as(payload&hdr0&out0&cnt&_&Nib&SP&LocalPl&_).
pose proof(proj2(YhHW input ctxt s0 k beacon lower pl D U P Beacon ltac:(pose proof(Yay _ _ _ _ First);lia)Local))as InputFloor.
unfold Ya in LocalPl,Local;rewrite Local in LocalPl;injection LocalPl as<-.
pose proof Pair as((_&_&PL&_) & (idx&hp&key&j&hdr&tab0&_&_&J&_&_&_&LogEnd&BA&_) &_).
rewrite Journal in J;injection J as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
unfold w2w in Fetch.
destruct SnapshotAt as(ReadX&LogsX&kb&Kpl&StableX&LayoutX).
refine(YhJY cell dir floor packet stop(w2n op)input ctxt s0 k sys head x y lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart(Qaw.Yab guestAst _ s0 D)U P Root SelfPath Hit ltac:(rewrite Run;exact Time)AtHead Sponge KeyGap Code Fetch RunD AfterLog B80 JointX(proj1 Ox)ReadX LayoutX LogsX SP PL ltac:(lia)ltac:(lia)BA(proj2 Fences)Nib(conj Ix Ox)_).
pose proof(proj1 Ix)as(hpX&_&_&_&_&_&LimX&BtX&TfX&FmX&MfX&FhX&_).
assert(DispatchOrder:Yal bs tx)by(split;[apply YlJ|];lia).
pose proof(reached_trans _ _ _ _ _ _ SelfPath Hit)as PathX.
refine(YhXs head cell dir floor packet stop(w2n op)input ctxt s0 k sys x y lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart U P Root PathX ltac:(rewrite Run;exact Time)Sponge DispatchOrder B80 AfterLog LayoutX KeyGap eq_refl PL LogEnd BA ltac:(lia)Nib(Yj3 input ctxt s0 k sys _ head D Root SelfPath)SP(proj2 Fences)_).
refine(YhJQ head cell dir floor packet stop(w2n op)input ctxt s0 k sys x y lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart U P Root PathX ltac:(rewrite Run;exact Time)Sponge DispatchOrder B80 AfterLog LayoutX KeyGap eq_refl PL LogEnd BA ltac:(lia)Nib(Yj3 input ctxt s0 k sys _ head D Root SelfPath)SP(proj2 Fences)_).
exact(YhJJ head cell dir floor packet stop input ctxt s0 k sys x lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D U P Root PathX ltac:(rewrite Run;exact Time)Sponge SP B80 AfterLog LayoutX LogsX Sx eq_refl PL LogEnd BA ltac:(lia)Nib(Yj3 input ctxt s0 k sys _ head D Root SelfPath) (ex_intro _ _ SelfPath)InputFloor(proj1 Fences) (proj2 Fences)). }
destruct(classic((w2n op=241 \/w2n op=242)))as[Code|NotPaidLaunch].
{ pose proof(proj1 LocalAt)as AtHead.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))as SelfPath.
destruct(Y7P start head x lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)AtHead)as(JointX&Copy&Safe).
destruct(YnR input ctxt s0 k beacon lower D U P ltac:(pose proof(Yay _ _ _ _ First);lia)Beacon)as(payload&hdr0&out0&cnt&_&Nib&SP&LocalPl&_).
pose proof(proj2(YhHW input ctxt s0 k beacon lower pl D U P Beacon ltac:(pose proof(Yay _ _ _ _ First);lia)Local))as InputFloor.
unfold Ya in LocalPl,Local;rewrite Local in LocalPl;injection LocalPl as<-.
pose proof Pair as((_&_&PL&_) & (idx&hp&key&j&hdr&tab0&_&_&J&_&_&_&LogEnd&BA&_) &_).
rewrite Journal in J;injection J as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
unfold w2w in Fetch.
destruct SnapshotAt as(ReadX&LogsX&kb&Kpl&StableX&LayoutX).
exact(YhXk cell dir floor packet stop(w2n op)input ctxt s0 k sys head x y lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart(Qaw.Yab guestAst _ s0 D)U P Root SelfPath Hit ltac:(rewrite Run;exact Time)AtHead Sponge KeyGap Code Fetch RunD AfterLog B80 JointX(proj1 Ox)ReadX LayoutX LogsX SP eq_refl PL LogEnd BA ltac:(lia)Nib InputFloor(proj1 Fences) (proj2 Fences) (conj Ix Ox)). }
destruct(classic((w2n op=244 \/w2n op=250)))as[Code|NotQuietLaunch].
{ pose proof(proj1 LocalAt)as AtHead.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))as SelfPath.
destruct(Y7P start head x lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)AtHead)as(JointX&Copy&Safe).
destruct(YnR input ctxt s0 k beacon lower D U P ltac:(pose proof(Yay _ _ _ _ First);lia)Beacon)as(payload&hdr0&out0&cnt&_&Nib&SP&LocalPl&_).
pose proof(proj2(YhHW input ctxt s0 k beacon lower pl D U P Beacon ltac:(pose proof(Yay _ _ _ _ First);lia)Local))as InputFloor.
unfold Ya in LocalPl,Local;rewrite Local in LocalPl;injection LocalPl as<-.
pose proof Pair as((_&_&PL&_) & (idx&hp&key&j&hdr&tab0&_&_&J&_&_&_&LogEnd&BA&_) &_).
rewrite Journal in J;injection J as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
unfold w2w in Fetch.
destruct SnapshotAt as(ReadX&LogsX&kb&Kpl&StableX&LayoutX).
pose proof(proj2 LocalAt)as JointY.
destruct JointY as(_& (evY&rY&aaY&akY&_&_&_&_&LY) &_).
destruct(proj1 LY)as(stopB&_&_&_&HpB&AlB&LimB&_).
exact(YhXr cell dir floor packet stop(w2n op)input ctxt s0 k sys head x y lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart(Qaw.Yab guestAst _ s0 D)U P Root SelfPath Hit ltac:(rewrite Run;exact Time)AtHead Sponge KeyGap Code Fetch RunD AfterLog B80 JointX(proj1 Ox)ReadX LayoutX SP(ex_intro _ stopB(conj HpB(conj AlB LimB)))PL InputFloor ltac:(lia)ltac:(lia)BA(proj2 Fences)Nib(conj Ix Ox)). }
destruct(classic(160<=w2n op<=164/\ YgCn x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)))as[(Range&LogReady)|NotLog].
{ pose proof(proj1 LocalAt)as AtHead.
destruct(YhV3 start sys head x y lower(w2n op)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address(w2n packet+96)Mstart(Qaw.Yab guestAst _ s0 D)U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))Hit ltac:(rewrite Run;exact Time)AtHead Range Fetch RunD AfterLog(proj1 Fences)(proj2 Fences)Ix Sx Ox Lx LogReady)as(Post&Sy&Ly).
exact Post. }
destruct(N.eq_dec(w2n op)64)as[Hash|NotHash].
{ unfold w2w in Fetch;rewrite Hash in Fetch.
pose proof Pair as((_&_&PL&_) & (idx&hp&key&j&hdr&tab0&_&_&J&_&_&_&LogEnd&BA&_) &_).
rewrite Journal in J;injection J as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
destruct(YhV1 start head x y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address(w2n packet+96) (path_mapped _ _ _ _ Mh Hit)PL B80 AfterLog LogEnd BA ltac:(lia)Mstart(reached_trans _ _ _ _ _ _ Seen Hit)Fetch RunD Ix Sx Ox Lx)as(Post&Sy&Ly).
exact Post. }
destruct(N.eq_dec(w2n op)93)as[Code|Other].
2:{ destruct(classic((Yk0 op \/w2n op=92) \/Ym8 x(w2n op)))as[Kind|Rest].
2:{ assert(Case:YH2(w2n op))by exact(YgAk x op ltac:(tauto)NotHash ltac:(tauto)No).
exfalso.
pose proof(proj1 LocalAt)as AtHead.
destruct(Y7P start head x lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)AtHead)as(JointX&Copy&Safe).
assert(NoMem:~Ym8 x(w2n op))by(intro Rmem;exact(Rest(or_intror Rmem))).
assert(NoLog:~(160<=w2n op<=164)).
{ intro Range;apply NotLog;refine(conj Range _).
exact(YgKw x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) (proj1(proj1(proj2 SnapshotAt)))). }
apply NotCreateLaunch.
exact(after_storage_cases _(YhVM _(YgGO x _ Other(YgDa x _ NoMem Case)Safe) (fun Kind=>NotSelf(or_intror Kind)))NoLog(fun Self=>NotSelf(or_introl Self)) (fun LoadOp=>NotStorage LoadOp) (fun StoreOp=>NotWrite StoreOp) (fun SD=>Not255 SD) (fun Qop=>NotQuietLaunch Qop) (fun Pop=>NotPaidLaunch Pop)). }
pose proof(YzT input ctxt s0 k beacon lower pl D U P Beacon ltac:(pose proof(Yay _ _ _ _ First);lia)Local)as Digits.
destruct(Yezj input ctxt s0 k beacon lower pl D U P Beacon ltac:(pose proof(Yay _ _ _ _ First);lia)Local)as(Payload&KeyFloor).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit(reached_trans _ _ _ _ _ _ Head Hit)))as PathX.
pose proof Pair as((_&_&PL&_) & (idx&hp&key&j&hdr&tab0&_&_&J&_&_&_&LogEnd&BA&_) &_).
assert(Interval:Ycp y/\ (forall key,List.In key Yi7 ->FLOOKUP(globals y)key=FLOOKUP(globals x)key) /\ FLOOKUP(globals y)(Yaf true)=FLOOKUP(globals x)(Yaf true) /\ (forall key,List.In key Qb4n.rollback_counter_keys ->FLOOKUP(globals y)key=FLOOKUP(globals x)key) /\ forall top a,Yn x top ->(w2n pl<=w2n a \/(w2n a+16<=w2n pl/\w2n YG<=w2n a/\Yezk head a)) ->w2n a+8<=w2n top ->YgJF bs log a ->memory y a=memory x a).
{ pose proof(proj1 Ix)as(top&_&_&_&Ptr&_&Max&_).
destruct Kind as[Ar|MemoryCode].
- destruct(YgJT input ctxt s0 k sys x y op bs pl tx msg fence first _ log D Mstart Root PathX Ar Fetch RunD Digits KeyFloor PL KeyGap(proj1 Ix)Sx)as(Sy&Keys&Index&Counters&Mem).
refine(conj Sy(conj Keys(conj Index(conj Counters _)))).
intros h a H L Z Safe;unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
destruct L as[L|(Gap&Frontier&Work)];[exact(Mem a L(N.le_trans _ _ _ Z Max)Safe)|].
destruct(proj1(Yezm input ctxt s0 k sys driver head a D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)))Work)as(Da&Ka).
destruct(YgJT input ctxt s0 k sys x y op bs a tx msg fence first _ log D Mstart Root PathX Ar Fetch RunD Da Ka ltac:(lia)KeyGap(proj1 Ix)Sx)as(_&_&_&_&MemA).
exact(MemA a(N.le_refl _) (N.le_trans _ _ _ Z Max)Safe).
- destruct(YhXe input ctxt s0 k sys head x y lower(w2n op)top bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)D Mstart U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))Hit ltac:(rewrite Run;exact Time) (proj1 LocalAt)Ptr Max Sx MemoryCode Fetch RunD)as(Sy&Keys&Index&Counters&Mem).
refine(conj Sy(conj Keys(conj Index(conj Counters _)))).
intros h a H L Z Safe;unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
destruct L as[L|(_&L&_)];apply Mem;lia. }
destruct Interval as(Sy&Keys&Index&Counters&Mem).
rewrite Journal in J;injection J as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
destruct(evaluate_invariants _ _ _ _ RunD)as(Dom&_&Byte&_).
destruct(YhV2 head x y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address(w2n packet+96) (path_mapped _ _ _ _ Msys PathX)PL B80 AfterLog LogEnd BA ltac:(lia)Keys Index Counters Dom Byte Mem Ix Ox Lx)as(Post&Ly).
exact Post. }
unfold w2w in Fetch;rewrite Code in Fetch.
destruct(YgOk input ctxt s0 k sys x y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first lower first(n2w 0)address(w2n packet+96)D Mstart(Qaw.Yab guestAst _ s0 D)Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit(reached_trans _ _ _ _ _ _ Head Hit)))Cut U P AfterLog Sx(proj2(proj1 Ox)) (proj1(proj1 Ox))Lx Fetch RunD)as(Ly&PairD&Saved&Sy&Fy&Wy).
assert(Iy:Inv y).
{ pose proof Pair as(_& (idx&hp&key&j&hdr&tab0&_&_&J&_&_&_&LogEnd&BA&_) &_).
rewrite Journal in J;injection J as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
exact(PairD buf cell dir floor packet stop eq_refl ltac:(lia)ltac:(lia)Ix). }
destruct(Yezj input ctxt s0 k beacon lower pl D U P Beacon ltac:(pose proof(Yay _ _ _ _ First);lia)Local)as(Payload&KeyFloor).
pose proof(YgOl input ctxt s0 k driver sys head x y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first cell D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))KeyFloor Pair Journal(proj2 Ox)Saved)as Ky.
exact(conj Iy(conj(conj Wy Fy)Ky)). }
assert(PrefixReady:forall edge,lower<=edge ->YAZ start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)edge ->Yq6 head edge -> (forall z,Qbr.driver_prefix head z ->Yan Yaq z=true ->edge<clock z ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z/\ Snapshot z/\ YOG start(Yl z)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first) /\ (edge=lower ->((forall x,reached driver head Yz x ->Snapshot x) /\ (forall z,Qbr.driver_prefix head z ->Yan Yaq z=true ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z/\Live z)) /\ (forall x y,reached driver head Yz x ->evaluate(Yz,x)=(None,y) ->Ycp y/\Live y))).
{ intros edge LeEdge Past Credit.
destruct(YgMD input ctxt s0 k beacon sys fin rv lower bs head msg D Beacon First EntryFrame SysBs U P Run Time(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))SlotHead)as(dst&ToDst&DstEnd&MsgFit).
assert(L0:Live head).
{ destruct(Packets child)as(prior&R&Fl&_);exists prior;exact(conj R Fl). }
pose proof(YzT input ctxt s0 k beacon lower pl D U P Beacon ltac:(pose proof(Yay _ _ _ _ First);lia)Local)as Digits.
destruct(YnR input ctxt s0 k beacon lower D U P ltac:(pose proof(Yay _ _ _ _ First);lia)Beacon)as(payload&hdr0&out0&cnt&_&Nib&SP&LocalPl&_).
pose proof Local as Lpl;unfold Ya in LocalPl,Lpl;rewrite Lpl in LocalPl;injection LocalPl as<-.
pose proof Pair as((_&_&PL&_) & (idx&hp&key&j&hdr&tab0&_&_&J&_&_&_&LogEnd&BA&_) &_).
rewrite Journal in J;injection J as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
refine(YhVQ input ctxt s0 k lower edge beacon sys fin rv after launch launched head endrun ret child bs pl rows n bo arr tx log buf msg fence first packet stop address cell dir floor dst Snapshot D U P Beacon First EntryFrame Time Run At Visit Call Head Drive Active Quiet Group Local PL B80 AfterLog ltac:(lia) (proj2 Fences)L0 ToDst DstEnd MsgFit LeEdge Past Credit SP Nib Digits ltac:(lia)BA ltac:(lia)Addr ltac:(lia)Len KeyGap(conj Joint(conj Orders(fun _ _=>eq_refl)))_).
intros kb Kpl Stable C A SeedC.
assert(Recovered:forall a b,edge<=clock b ->YgKi head(fun x=>C x/\Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x)a b ->C a ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop a ->Yal bs tx/\YeW bs tx msg fence first a/\ YfW a bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) /\ Yfh bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a/\(edge<clock b ->YxN a msg)).
{ intros a b Later History Ca Ga.
pose proof Ca as(_&_&_&_&_&_&_&_&_&_& (_&_&_&_&_& (hpL&_&_&_&_&_&Limit&Bt&Tf&Fm&Mf&Fh&BsL&TsL&_) &_) &_).
assert(DispatchOrder:Yal bs tx)by(split;[apply YlJ|];lia).
destruct(YhX9 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)head a b C(Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop) (fun x y Frame Cx Gx=>conj(YjF start x y bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb B80 AfterLog Frame Cx) (Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Frame Gx))Ca Ga(YgL1 head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Placed RootFields L0)History)as[(pre&PathPre&OnPre&FramePre&LtPre&All)|(traceCut&TraceBound&PriorStates&PriorLogs&Loss)].
{ pose proof(YhXA bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k sys head lower edge(clock pre)kb(Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop)dst D U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))ltac:(rewrite Run;exact Time)Sponge KeyGap Seen LeEdge ltac:(lia)Credit B80 AfterLog Past(fun z Pz Lz=>proj1(All z Pz Lz)) (fun z Pz Lz=>proj2(All z Pz Lz)) (fun x Gx=>proj2(proj1(proj2 Gx))) (fun x Gx=>proj1(proj1(proj2 Gx))) (proj1 Fences) (proj2 Fences)ltac:(intros z Gz;exists cell,dir,floor,packet,stop;split;[reflexivity|split;[exact Fit|]];split;[exact Len|];split;[lia|split;[exact BA|split;[lia|exact(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z(dec_clock z)eq_refl Gz)]]])ltac:(intros z Gz;exists head,cell,dir,floor,packet,stop;split; [exact(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z(dec_clock z)eq_refl Gz)|split;[lia|split;[exact BA|split;[lia|exact Addr]]]])SP Nib Kpl PL Stable ToDst DstEnd SlotHead Marks(match Meter with ex_intro _ depth Hdepth=>YgWW head depth(proj1 Hdepth)end) (match Meter with ex_intro _ depth Hdepth=>YgWC bs tx msg fence first head depth(proj1 Hdepth)end)DispatchOrder)as ReadAll.
pose proof(ReadAll pre PathPre OnPre(N.le_refl _))as ReadPre.
pose proof(Yn6 bs tx msg fence first(dec_clock pre)a FramePre ReadPre)as ReadA.
pose proof(Ywm bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre a FramePre(proj2(All pre PathPre(N.le_refl _))))as GoodA.
destruct(Past pre PathPre OnPre ltac:(lia))as(_&_&JointPre).
pose proof(YpD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock pre)a FramePre JointPre)as JointA.
refine(conj DispatchOrder(conj ReadA(conj GoodA(conj JointA _)))).
intro StrictAfter.
refine(YhXB pre a msg FramePre _).
refine(YhX7 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb(clock pre-1)input ctxt s0 k sys lower Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)KeyGap D eq_refl Seen Mh Mstart Digits PL SP Kpl Nib ltac:(lia)BA ltac:(lia)DispatchOrder Len ltac:(lia) (match Meter with ex_intro _ depth Hdepth=>ex_intro _ depth(proj1 Hdepth)end)_(proj1 Fences) (proj2 Fences)Fit B80 AfterLog LogLow Addr pre PathPre OnPre ltac:(lia)).
{ intros z Pz Onz Tz;destruct(All z Pz ltac:(lia))as((Cz&Gz) &GoodZ).
refine(conj Cz(conj Gz(conj GoodZ(conj(Past z Pz Onz ltac:(lia)) (conj(Yn6 bs tx msg fence first(dec_clock z)z eq_refl(ReadAll z Pz Onz ltac:(lia)))_))))).
pose proof(Qcs.Yck head z Pz)as LoopZ.
split;[|exact(conj(Credit z Pz Onz ltac:(lia)) (Stable _ _ LoopZ))].
exact(Qcj.Yma start z Yb7 lower Mstart(Qaw.Yab guestAst _ s0 D)U P eq_refl(reached_trans _ _ _ _ _ _ Seen LoopZ)ltac:(lia)). }
}
exfalso.
assert(EarlierBound:edge<traceCut)by lia.
assert(Filtered:Ygo6 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)head traceCut C(YhVh bs pl tx msg head)).
2:{ destruct(Ygug bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k sys head lower edge traceCut traceCut kb(Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop) (YhVh bs pl tx msg head)dst D U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))ltac:(rewrite Run;exact Time)Sponge KeyGap Seen LeEdge EarlierBound(N.le_refl _)Credit B80 AfterLog Past PriorStates PriorLogs(fun x Gx=>proj2(proj1(proj2 Gx))) (fun x Gx=>proj1(proj1(proj2 Gx))) (proj1 Fences) (proj2 Fences)ltac:(intros z Gz;exists cell,dir,floor,packet,stop;split;[reflexivity|split;[exact Fit|]];split;[exact Len|];split;[lia|split;[exact BA|split;[lia|exact(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z(dec_clock z)eq_refl Gz)]]])ltac:(intros z Gz;exists head,cell,dir,floor,packet,stop;split; [exact(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z(dec_clock z)eq_refl Gz)|split;[lia|split;[exact BA|split;[lia|exact Addr]]]])SP Nib Kpl PL Stable ToDst DstEnd SlotHead Marks(match Meter with ex_intro _ depth Hdepth=>YgWW head depth(proj1 Hdepth)end) (match Meter with ex_intro _ depth Hdepth=>YgWC bs tx msg fence first head depth(proj1 Hdepth)end)DispatchOrder Filtered)as(ReadAll&Between).
refine(YhX8 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb(clock b)traceCut input ctxt s0 k sys lower Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)KeyGap D eq_refl Seen Mh Mstart Digits PL SP Kpl Nib ltac:(lia)BA ltac:(lia)DispatchOrder Len ltac:(lia) (N.lt_le_incl _ _ TraceBound) (match Meter with ex_intro _ depth Hdepth=>ex_intro _ depth(proj1 Hdepth)end)_(proj1 Fences) (proj2 Fences)Fit B80 AfterLog LogLow Addr _).
{ intros z Pz Onz Tz;destruct(PriorStates z Pz ltac:(lia))as(Cz&Gz).
refine(conj Cz(conj Gz(conj(PriorLogs z Pz Tz) (conj(Past z Pz Onz ltac:(lia)) (conj(ReadAll z Pz Onz Tz)_))))).
pose proof(Qcs.Yck head z Pz)as LoopZ.
split;[|exact(conj(Credit z Pz Onz ltac:(lia)) (Stable _ _ LoopZ))].
exact(Qcj.Yma start z Yb7 lower Mstart(Qaw.Yab guestAst _ s0 D)U P eq_refl(reached_trans _ _ _ _ _ _ Seen LoopZ)ltac:(lia)). }
refine(YhVp start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb traceCut Mh Fit B80 AfterLog LogLow Addr _).
refine(Ygui bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start head traceCut edge C _ Mh EarlierBound Past _).
apply YhVk;exact Between. }
refine(YhVi bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k sys head lower edge traceCut kb cell dir floor packet stop dst D U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))ltac:(rewrite Run;exact Time)ltac:(lia)KeyGap B80 AfterLog LeEdge EarlierBound Past Credit Kpl PL Stable SP Nib(proj2(Yezj input ctxt s0 k beacon lower pl D U P Beacon ltac:(pose proof(Yay _ _ _ _ First);lia)Local))ltac:(lia)BA ltac:(lia)Addr ltac:(lia)Len ToDst DstEnd MsgFit(fun x Px E=>proj2(PriorStates x Px(N.lt_le_incl _ _ E)))_).
refine(YgoM bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k head lower edge traceCut kb D U P Seen SP PL B80 AfterLog LeEdge EarlierBound Past Credit _).
refine(YgoH bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k head lower edge traceCut kb YgoE YgoI D U P Seen B80 AfterLog LeEdge EarlierBound Past(YgoJ input ctxt s0 k D)_).
refine(YgoF bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k head edge traceCut kb D Seen Stable KeyGap B80 AfterLog EarlierBound(fun x Pr On Lt=>proj1(Past x Pr On Lt))_).
refine(YgoA bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k head edge traceCut kb D Seen Digits PL Mh B80 AfterLog EarlierBound(fun x Pr On Lt=>proj1(Past x Pr On Lt))_).
exact Loss. }
split.
{ intros a b q SiteA Later History Ca Ga.
destruct(Recovered a b Later History Ca Ga)as(_&ReadA&GoodA&_).
exact(conj ReadA(conj GoodA(ex_intro _ kb(conj Kpl(conj(Stable _ _ SiteA)Ca))))). }
split;[|split].
3:{ intros a b op LogDispatchSite Fetch LogDispatchBody LogDispatchBound Orig Test Pending LogDispatchSelf Missing History Ca Ga.
pose proof(YgwX start head a b lower edge bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)LeEdge(N.lt_le_incl _ _ LogDispatchBound)Orig Past Credit)as AtHead.
destruct(Recovered a b(N.lt_le_incl _ _ LogDispatchBound)History Ca Ga)as(DispatchOrder&ReadA&GoodA&JointA&_).
destruct(classic(w2n op=255))as[SelfDestruct|OtherOpcode].
{ intros _ _ _ _ _.
unfold w2w in Fetch;rewrite SelfDestruct in Fetch.
exact(YhRY input ctxt s0 k sys head a b lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart(Qaw.Yab guestAst _ s0 D)U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))LogDispatchSite ltac:(rewrite Run;exact Time)AtHead Sponge Fetch LogDispatchBody AfterLog B80 JointA(proj1(proj2 Ga))ReadA GoodA Ca). }
destruct(classic(w2n op=71))as[SelfBalance|NotSelf].
{ intros _ _ _ _ _.
unfold w2w in Fetch;rewrite SelfBalance in Fetch.
exact(YhRb input ctxt s0 k sys head a b lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart(Qaw.Yab guestAst _ s0 D)U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))LogDispatchSite ltac:(rewrite Run;exact Time)AtHead Sponge Fetch LogDispatchBody AfterLog B80 JointA(proj1(proj2 Ga))ReadA Ca). }
destruct(classic(w2n op=84))as[Code84|Not84].
{ intros _ _ _ _ _.
unfold w2w in Fetch;rewrite Code84 in Fetch.
exact(proj2(proj2(proj2(YhRW input ctxt s0 k lower sys head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address(w2n packet+96)kb D Mstart(Qaw.Yab guestAst _ s0 D)U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))LogDispatchSite ltac:(rewrite Run;exact Time)AtHead JointA SP Nib PL B80 AfterLog ltac:(lia)BA ltac:(lia)KeyGap Kpl Fetch LogDispatchBody Ga(Stable _ _ LogDispatchSite)ReadA Ca)))). }
destruct(classic(w2n op=85))as[Code85|Not85].
{ intros _ _ _ _ _.
unfold w2w in Fetch;rewrite Code85 in Fetch.
exact(proj2(proj2(proj2(YhRX input ctxt s0 k lower sys head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address(w2n packet+96)kb D Mstart(Qaw.Yab guestAst _ s0 D)U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))LogDispatchSite ltac:(rewrite Run;exact Time)AtHead JointA SP Nib PL B80 AfterLog ltac:(lia)BA ltac:(lia)KeyGap Kpl Fetch LogDispatchBody Ga(Stable _ _ LogDispatchSite)Addr ltac:(lia)Len ReadA Ca)))). }
intros ActiveA Gb Not93 _ _.
destruct(classic(w2n op=244 \/w2n op=250))as[QuietOp|NotQuiet].
{ destruct(proj1(proj1 Gb))as(stopB&_&_&_&HpB&AlB&LimB&_).
exact(YhRU(w2n op)input ctxt s0 k sys head a b lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart(Qaw.Yab guestAst _ s0 D)U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))LogDispatchSite ltac:(rewrite Run;exact Time)AtHead Sponge KeyGap QuietOp Fetch LogDispatchBody AfterLog B80 JointA(proj1(proj2 Ga))ReadA Ca SP(ex_intro _ stopB(conj HpB(conj AlB LimB)))). }
destruct(classic(w2n op=241 \/w2n op=242))as[PaidOp|NotPaid].
{ exact(YhRV(w2n op)input ctxt s0 k sys head a b lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart(Qaw.Yab guestAst _ s0 D)U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))LogDispatchSite ltac:(rewrite Run;exact Time)AtHead Sponge KeyGap PaidOp Fetch LogDispatchBody AfterLog B80 JointA(proj1(proj2 Ga))ReadA Ca GoodA SP). }
enough(Cases:w2n op=240 \/w2n op=245).
{ refine(YhIi(w2n op)input ctxt s0 k sys head a b lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart(Qaw.Yab guestAst _ s0 D)U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))LogDispatchSite ltac:(rewrite Run;exact Time)AtHead Sponge KeyGap Cases Fetch LogDispatchBody AfterLog B80 JointA(proj1(proj2 Ga))ReadA Ca GoodA SP _).
refine(YhIr(w2n op)input ctxt s0 k sys a b lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart U P Root(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))LogDispatchSite)ltac:(rewrite Run;exact Time)Sponge DispatchOrder B80 AfterLog Ca KeyGap _).
refine(YhIt(w2n op)input ctxt s0 k sys a b lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart U P Root(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))LogDispatchSite)ltac:(rewrite Run;exact Time)Sponge DispatchOrder B80 AfterLog Ca KeyGap _).
exact(YhIu input ctxt s0 k sys a lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D U P Root(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))LogDispatchSite)ltac:(rewrite Run;exact Time)Sponge SP B80 AfterLog Ca GoodA(proj1 ActiveA)). }
assert(NoLog:~(160<=w2n op<=164)).
{
intro Range;destruct(Missing Range)as[Heap Bad].
pose proof(YgKu start a bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb Ca Heap Bad)as Obs.
exact(YgKy a bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) (proj1 GoodA)(proj1(proj2 GoodA))Obs). }
pose proof(proj2 Pending)as Bytes.
clear - Bytes Not84 Not85 Not93 NotSelf OtherOpcode NoLog NotQuiet NotPaid.
change(List.In(w2n op) (71::84::85::93::160::161::162::163::164::240::241::242::244::245::250::255::nil)%list)in Bytes.
cbn[List.In]in Bytes;repeat destruct Bytes as[CodeByte|Bytes];try contradiction;lia. }
- intros x y Ax Done R T Orig FOrigin Other Go History Cx(Ix&Ox) (Sx&Lx).
destruct(Recovered x y(N.lt_le_incl _ _ T)History Cx(conj Ix Ox))as(KeyOrderX&ReadX&LogsX&_&ClearX).
pose proof FOrigin as(pre&Pr&On&FrameFin&CutFin&BeforeFin).
pose proof(Past pre Pr On ltac:(lia))as Earlier.
pose proof(YhXI input ctxt s0 k lower sys head pre x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb D Mstart Root(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))Ax)U P ltac:(rewrite Run;exact Time)PL B80 AfterLog ltac:(lia)BA ltac:(lia)SP Nib(Yj3 input ctxt s0 k sys _ head D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)))KeyOrderX(proj1 Fences) (proj2 Fences)Fit LogLow Addr FrameFin BeforeFin(conj Ix Ox)Lx Cx Earlier ReadX(ClearX T)LogsX y)as Create.
assert(RetSites:YhXc head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start x y).
{ destruct(Yg8w bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first x start(Y39 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock pre)x FrameFin(conj(proj1(proj2(proj2 Earlier))) (proj1(proj2(proj2(proj2 Earlier)))))) (YtZ start pre x FrameFin BeforeFin(proj1(proj2 Earlier))))as(J&Links).
exact(YhXu head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start x y ReadX(YRv x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first J)Links(YhXv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start kb x y Create)). }
destruct Orig as(z0&z&Pz0&Oz0&IterZ&Oz&_&ZFrame&ZTime&_).
pose proof(Qbr.prefix_next head z0 z Pz0 Oz0 IterZ)as Pz.
destruct(Past z Pz Oz ltac:(lia))as(SepZ&BankZ&_).
pose proof(YtZ start pre x FrameFin BeforeFin(proj1(proj2 Earlier)))as SelX.
destruct(Yg8Y head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y(path_mapped _ _ _ _ Mh Ax)Sx Lx Fit B80 AfterLog LogLow Addr(proj1 Fences)(proj2 Fences)(conj Ix Ox)Done R(Yg8p head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start pre x y FrameFin SelX Sx(proj1(proj1 Ox))Lx(proj1 Earlier) (YhXf head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start x y z Pz Oz ZFrame ZTime SepZ BankZ RetSites)))as((Gy&_) & [Stop|Ay]).
{ contradiction. }
split;[|exact Gy].
exact(YgVn start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb x y(path_mapped _ _ _ _ Mh Ax)(conj Ix Ox)Lx Fit B80 AfterLog LogLow Addr Done R Go(proj1 Fences)(proj2 Fences) (ex_intro _ pre(conj FrameFin(conj BeforeFin Earlier))) (proj1 Ay)Cx(YhXD start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb x y ReadX(ClearX T)Create)).
- intros x y op Hit Fetch RunD TimeD Origin No SnapshotX Cx(Ix&Ox) (Sx&Lx).
assert(LocalXY:LocalDispatch x y).
{ split.
- exact(YgwX start head x y lower edge bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)LeEdge ltac:(lia)Origin Past Credit).
- destruct Origin as(pre&next&Pr&On&Iter&OnNext&_&FrameY&ClockY&_).
exact(YpD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock next)y FrameY(proj2(proj2(Past next(Qbr.prefix_next head pre next Pr On Iter)OnNext ltac:(lia))))). }
exact(FullDispatch x y op Hit Fetch No RunD ltac:(lia)Ix Sx Ox Lx LocalXY SnapshotX). }
  assert(ByCut:YhC9 start head bs pl rows n bo arr tx log buf msg fence first packet address(fun z=>Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z/\ Snapshot z)lower).
{ intros edge LeEdge Past Credit;split.
2:{ intro Snap.
assert(OrderX:Yal bs tx).
{ pose proof(proj1 Joint)as(hpX&_&_&_&_&_&LimX&BtX&TfX&FmX&MfX&FhX&_).
split;[apply YlJ|];lia. }
destruct(YnR input ctxt s0 k beacon lower D U P ltac:(pose proof(Yay _ _ _ _ First);lia)Beacon)as(payload&hdr0&out0&cnt&_&Nib&SP&LocalPl&_).
pose proof Local as Lpl;unfold Ya in LocalPl,Lpl;rewrite Lpl in LocalPl;injection LocalPl as<-.
pose proof Pair as((_&_&PL&_) & (idx&hp&key&j&hdr&tab0&_&_&J&_&_&_&LogEnd&BA&_) &_).
rewrite Journal in J;injection J as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
pose proof(YzT input ctxt s0 k beacon lower pl D U P Beacon ltac:(pose proof(Yay _ _ _ _ First);lia)Local)as Digits.
assert(L0:Live head).
{ destruct(Packets child)as(prior&R&Fl&_);exists prior;exact(conj R Fl). }
destruct(YhVN input ctxt s0 k lower beacon sys fin rv after launch launched head endrun ret child bs pl rows n bo arr tx log buf msg fence first packet stop address D U P Beacon First EntryFrame Time Run At Visit Call Head Drive Active Quiet Group Local PL B80 AfterLog ltac:(lia) (proj2 Fences)L0)as(kb&Kpl&Stable&_).
pose proof(proj2(YhHW input ctxt s0 k beacon lower pl D U P Beacon ltac:(pose proof(Yay _ _ _ _ First);lia)Local))as InputFloor.
  assert(BothSteps:YhDR start head edge bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)YhCw/\ YhCB bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first YhCw head edge).
{ refine(YhP9 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address edge input ctxt s0 k sys lower D eq_refl Mstart Mh U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))ltac:(rewrite Run;exact Time)SP Nib(Yj3 input ctxt s0 k sys _ head D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)))PL B80 AfterLog LogEnd BA ltac:(lia)KeyGap Addr ltac:(lia)Len OrderX Fit LogLow(proj1 Fences) (proj2 Fences)LeEdge InputFloor Past Credit(match Meter with ex_intro _ depth Hdepth=>ex_intro _ depth(proj1 Hdepth)end)_).
intros z Pz Onz Tz;destruct(Snap z Pz Onz Tz)as(Gz&ReadZ&GoodZ&KeysZ).
refine(conj Gz(conj(Past z Pz Onz Tz)(conj ReadZ(conj _(conj(Credit z Pz Onz Tz)(conj GoodZ KeysZ)))))).
exact(Qcj.Yma start z Yb7 lower Mstart(Qaw.Yab guestAst _ s0 D)U P eq_refl(reached_trans _ _ _ _ _ _ Seen(Qcs.Yck head z Pz))ltac:(lia)). }
destruct BothSteps as(PacketStep&Reads).
pose proof(YhDS start head edge bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k sys lower cell dir floor packet stop D eq_refl Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)SP Nib LogEnd BA ltac:(lia)KeyGap B80 AfterLog eq_refl(proj1 Fences) (proj2 Fences)LeEdge Past Credit Snap PL PacketStep)as Post255.
assert(Packet84:YhDO start head edge bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)YhCQ).
{ refine(YhYZ start head edge bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k sys lower cell dir floor packet stop D eq_refl Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)SP Nib ltac:(lia)BA ltac:(lia)KeyGap B80 AfterLog Addr ltac:(lia)Len LeEdge Past Credit _ PL Post255).
intros x Pr On Lt;destruct(Snap x Pr On Lt)as(Gx&Targets&Pack&KeysX).
refine(conj Gx(conj Targets(conj Pack(conj _ KeysX)))).
intro Tick.
refine(YhX7 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb(clock x-1)input ctxt s0 k sys lower Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)KeyGap D eq_refl Seen Mh Mstart Digits PL SP Kpl Nib ltac:(lia)BA ltac:(lia)OrderX Len ltac:(lia) (match Meter with ex_intro _ depth Hdepth=>ex_intro _ depth(proj1 Hdepth)end)_(proj1 Fences) (proj2 Fences)Fit B80 AfterLog LogLow Addr x Pr On ltac:(lia)).
intros z Pz Onz Tz;destruct(Snap z Pz Onz ltac:(lia))as(Gz&ReadZ&GoodZ&kbZ&_&KeyZ&Cz).
pose proof(Qcs.Yck head z Pz)as LoopZ.
rewrite(Stable _ _ LoopZ)in KeyZ;injection KeyZ as<-.
refine(conj Cz(conj Gz(conj GoodZ(conj(Past z Pz Onz ltac:(lia)) (conj ReadZ _))))).
split;[|exact(conj(Credit z Pz Onz ltac:(lia)) (Stable _ _ LoopZ))].
exact(Qcj.Yma start z Yb7 lower Mstart(Qaw.Yab guestAst _ s0 D)U P eq_refl(reached_trans _ _ _ _ _ _ Seen LoopZ)ltac:(lia)). }
clear kb Kpl Stable.
assert(PacketsAt:YhC6 start head edge bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
{ pose proof(YhXa start head edge bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k sys lower D eq_refl Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)Sponge B80 AfterLog LeEdge Past Credit ltac:(intros x Pr On Lt;destruct(Snap x Pr On Lt)as(Gx&Targets&_&KeysX);exact(conj(proj2(proj1(proj2 Gx)))KeysX)) (proj1(proj2(proj2(proj1 Pair))))Packet84)as PacketRest.
refine(YhDP start head edge bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k sys lower D eq_refl Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)Sponge B80 AfterLog LeEdge Past Credit _ PacketRest).
intros x Pr On Lt;destruct(Snap x Pr On Lt)as(Gx&Targets&_&kb&_&_&Layout).
exact(conj(proj2(proj1(proj2 Gx))) (conj Targets(ex_intro _ kb Layout))). }
split;[exact PacketsAt|].
pose proof(YhXx start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)lower input ctxt s0 k sys edge D eq_refl Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))ltac:(rewrite Run;exact Time)U P AfterLog B80 KeyGap Sponge LeEdge Past Credit(fun x Pr On Lt=>proj1(proj2(proj2(Snap x Pr On Lt))))PacketsAt)as WritersAt.
pose proof(YhCy input ctxt s0 k sys head lower edge bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)cell dir floor packet stop D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)B80 AfterLog SP Nib PL LogEnd BA ltac:(lia)eq_refl(proj1 Fences) (proj2 Fences) (fun y Pr On T=>proj2(PathAt edge LeEdge WritersAt y Pr On T))LeEdge Past Credit Snap Reads)as Read255.
pose proof(YhCv input ctxt s0 k sys head lower edge bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)cell dir floor packet stop D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)B80 AfterLog SP Nib PL ltac:(lia)BA ltac:(lia)Addr ltac:(lia)Len KeyGap LeEdge Past Credit ltac:(intros x Pr On Lt;destruct(Snap x Pr On Lt)as(Gx&Targets&_&KeysX);exact(conj Gx(conj Targets KeysX)))Read255)as Read85.
pose proof(YhCs input ctxt s0 k sys head lower edge bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)cell dir floor packet stop D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)B80 AfterLog SP Nib PL ltac:(lia)BA ltac:(lia)KeyGap LeEdge Past Credit ltac:(intros x Pr On Lt;destruct(Snap x Pr On Lt)as(Gx&Targets&_&KeysX);exact(conj Gx(conj Targets KeysX)))Read85)as Read84.
pose proof(YhCS input ctxt s0 k sys head lower edge bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)B80 AfterLog LeEdge Past Credit ltac:(intros x Pr On Lt;destruct(Snap x Pr On Lt)as(Gx&Targets&_&kb&_&_&Layout);exact(conj(proj2(proj1(proj2 Gx))) (ex_intro _ kb Layout)))Read84)as ReadRest.
refine(YhCD input ctxt s0 k sys head lower edge bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)Sponge OrderX LeEdge Past Credit _ ReadRest).
intros x Pr On Lt;destruct(Snap x Pr On Lt)as(Gx&Targets&_).
exact(conj(proj2(proj1(proj2 Gx)))Targets). }
intros z Pr On Lt.
destruct(proj1(PrefixReady edge LeEdge Past Credit)z Pr On Lt)as(Gz&Sn&_).
exact(conj Gz Sn). }
assert(Paid:Funded).
{
destruct(YnR input ctxt s0 k beacon lower D U P ltac:(pose proof(Yay _ _ _ _ First);lia)Beacon)as(payload&hdr0&out0&cnt&_&Nib&SP&LocalPl&_).
pose proof Local as Lpl;unfold Ya in LocalPl,Lpl;rewrite Lpl in LocalPl;injection LocalPl as<-.
pose proof Pair as((_&_&PL&_) & (idx&hp&key&j&hdr&tab0&_&_&J&_&_&_&LogEnd&BA&_) &_).
rewrite Journal in J;injection J as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
assert(MsgLow:w2n msg+176<=scratchStart).
{ destruct(proj1 Joint)as(h&o&f&w&_&_&Cap&_&_&_&MF&FH&_).
change(w2n h<=scratchStart)in Cap;lia. }
pose proof(proj1 Joint)as(hpX&_&_&_&_&_&LimX&BtX&TfX&FmX&MfX&FhX&_).
assert(DispatchOrder:Yal bs tx)by(split;[apply YlJ|];lia).
pose proof(YhCA start head bs pl rows n bo arr tx log buf msg fence first packet address(fun z=>Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z/\ dispatch_snapshot start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)z)lower cell dir floor stop(fun z Data=>Data)ByCut)as PaidCut.
pose proof(YhC2 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address(fun z=>Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z/\ dispatch_snapshot start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)z)lower input ctxt s0 k sys D eq_refl Mstart Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)PL B80 AfterLog SP KeyGap DispatchOrder ltac:(intros z(Gz&ReadZ&LogZ&keyZ&_&_&LayoutZ);exact(conj Gz(conj ReadZ(conj LogZ(ex_intro _ keyZ LayoutZ)))))PaidCut)as LaunchSteps.
pose proof(Yh7C start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address(fun z=>Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z/\ dispatch_snapshot start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)z)lower input ctxt s0 k sys D eq_refl Mstart Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)PL B80 AfterLog SP DispatchOrder ltac:(intros z(Gz&ReadZ&LogZ&keyZ&_&_&LayoutZ);exact(conj Gz(conj ReadZ(conj LogZ(ex_intro _ keyZ LayoutZ)))))LaunchSteps)as WriterSteps.
pose proof(Yh79 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address(fun z=>Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z/\ dispatch_snapshot start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)z)lower input ctxt s0 k sys D eq_refl Mstart Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)PL B80 AfterLog ltac:(lia)BA ltac:(lia)SP Nib DispatchOrder Fit LogLow Addr(proj1 Fences)(proj2 Fences) (fun z Data=>conj(proj1 Data)(conj(proj1(proj2 Data))(proj1(proj2(proj2 Data)))))WriterSteps)as CleanupSteps.
pose proof(Yh6D start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address(fun z=>Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z/\ dispatch_snapshot start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)z)lower Fit MsgLow B80 AfterLog LogLow Addr(fun z Pr Data=>conj(path_mapped _ _ _ _ Mstart(reached_trans _ _ _ _ _ _ Seen(Qcs.Yck head z Pr))) (conj(proj1 Data)(proj1(proj2(proj2 Data)))))CleanupSteps)as StoreSteps.
refine(Yh67 start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)_ lower input ctxt s0 k sys D eq_refl Mstart Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))ltac:(rewrite Run;exact Time)SP Nib PL B80 KeyGap AfterLog ltac:(lia)BA U P _ StoreSteps).
intros z(Gz&Readable&_&Layout).
split;[exact(proj1(proj2 Readable))|split;[|exact Layout]].
exists cell,dir,floor,packet,stop;split;[exact Gz|lia]. }
assert(Resolve:(forall x y,reached driver head Ybq x ->Ya x(strlit "done")(n2w 1) ->evaluate(Ybq,x)=(None,y) ->lower<=clock y ->Yetm head x y ->~Yeu3 x ->Inv x ->Ycp x ->driver_orders bs pl bo msg tx head x ->Live x ->(Funded ->YhXc head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start x y) ->Yg8X head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y)).
{ intros x y Ax Done R TimeY Origin Other Ix Sx Ox Lx SnapshotAt.
destruct(Coupled(or_intror Paid))as(Pack&_).
pose proof(PathAt lower(N.le_refl _)Pack)as Prefixes.
pose proof Origin as(pre&Prefix&On&Frame&Cl&CutX).
destruct(Prefixes pre Prefix On(N.le_trans _ _ _ TimeY Cl))as(Sep&Bank).
pose proof(YtZ start pre x Frame CutX Bank)as Selected.
exact(Yg8p head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start pre x y Frame Selected Sx(proj1(proj1 Ox))Lx Sep(YhXd head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start x y endrun ret lower(proj1 Mh)Drive Ax Done R TimeH Prefixes(SnapshotAt Paid))). }
assert(Ready:Funded ->((forall x,reached driver head Yz x ->Snapshot x) /\ (forall z,Qbr.driver_prefix head z ->Yan Yaq z=true ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z/\Live z)) /\ (forall x y,reached driver head Yz x ->evaluate(Yz,x)=(None,y) ->Ycp y/\Live y)).
{ intro Steps;destruct(FundedPast Steps)as(Past&Credit).
exact(proj2(PrefixReady lower(N.le_refl _)Past Credit)eq_refl). }
assert(Complete:forall x y(op:word 8),reached driver head Yz x ->eval x Yar=Some(ValWord(w2w op)) ->~Ye5 x op ->evaluate(Yz,x)=(None,y) ->lower<=clock y ->Inv x ->Ycp x ->driver_orders bs pl bo msg tx head x ->Live x -> (Inv y/\driver_orders bs pl bo msg tx head y) /\Ycp y/\(~YetU x ->Live y)).
{ intros x y op Hit Fetch No RunD TimeD Ix Sx Ox Lx.
split;[exact(FullDispatch x y op Hit Fetch No RunD TimeD Ix Sx Ox Lx(FullLocal x y Hit RunD Paid) (proj1(proj1(Ready Paid))x Hit))|].
destruct(proj2(Ready Paid)x y Hit RunD)as(Sy&Ly);exact(conj Sy(fun _=>Ly)). }
destruct(Restore(fun x y Ax Done R TimeY Origin Other Ix Sx Ox Lx=>Yg8Y head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y(path_mapped _ _ _ _ Mh Ax)Sx Lx Fit B80 AfterLog LogLow Addr(proj1 Fences)(proj2 Fences)(conj Ix Ox)Done R(Resolve x y Ax Done R TimeY Origin Other Ix Sx Ox Lx(fun Steps=>YhXw head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start x y(proj2(proj1(Ready Steps))))))Complete)as(EndInv&Pub& (Order&Fields) &Early&Observed&Returned).
split;[exact Early|split].
{ intros h z r SeenH CallH.
assert(h=head)by exact(YXt sys h head(proj1 Msys)SeenH(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))).
subst h;rewrite Drive in CallH;injection CallH as _<-;exact Observed. }
pose proof(system_builder_buffer_order _ _ _ _ _ _ Geo)as ArrBufPrep.
pose proof Prior as(_& (iP&hP&kP&jP&hdP&tP&_&_&_&_&_&_&_&BAP&_) &_).
pose proof(JournalBound log Journal)as EnvLogPrep.
pose proof(Yhfv input ctxt s0 k beacon sys fin lower bs pl rows n bo arr cell rv after msg tx log buf floor tab D Beacon First EntryFrame U P Time Run Pair Cell At Msg Warm Journal Geo Sponge ltac:(pose proof Prior as((_&PLow&PL&_) &_);lia)KeyGap ltac:(lia) (YyG _ _ _ _ _ _ Empty InitBand)BandSnap)as PrepBand.
assert(Below:w2n buf<=scratchStart).
{ destruct Group as(h&os&fs&ws&_&_&Max&_&TxEnd&Gap&MsgEnd&FEnd&_).
change(w2n h<=scratchStart)in Max;pose proof(system_builder_buffer_bound _ _ _ _ _ _ Geo);lia. }
assert(Tlaunch:lower<=clock launch)by(pose proof(Y55 _ _ _ _ Head);pose proof(evaluate_clock _ _ _ _ Drive);lia).
destruct(FundedPast Paid)as(ScanPast&ScanCredit).
pose proof(proj1(PrefixReady lower(N.le_refl _)ScanPast ScanCredit))as ScanReady.
assert(BandReady:Yf7 head bs tab ->YeZ head bs(YCH buf) ->Ypc head endrun bs tab log buf/\YeZ endrun bs(YCH buf)).
{ intros Em Snap.
pose proof(system_builder_buffer_order _ _ _ _ _ _ Geo)as ArrBuf.
pose proof(system_builder_buffer_bound _ _ _ _ _ _ Geo)as BufTx.
pose proof Prior as(_& (i0&h0&k0&j0&hd0&t0&_&_&_&_&_&_&_&BA&_) &_).
pose proof(JournalBound log Journal)as EnvLog.
assert(BsLow:88<=w2n bs)by(pose proof Prior as((_&PLow&PL&_) &_);lia).
pose proof(Yhbj head bs tx msg fence first _ buf HeadGroup Orders ltac:(pose proof Em as(_&_&Bt&Tk);lia)ltac:(lia)ltac:(lia)Snap)as Extra.
apply(YhfH head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address tab endrun ret lower Mh Drive TimeH Fit BsLow ltac:(lia)ltac:(lia)ltac:(lia)AfterLog Addr Em Extra).
- intros x Pr On Lt;exact(proj2(proj1(Ready Paid))x Pr On).
- intros x y Pr On Step Again Lt Ix.
pose proof(evaluate_clock _ _ _ _ Step)as Txy;change(clock y<=clock x-1)in Txy.
destruct(ScanPast x Pr On ltac:(lia))as(_&_&JointX).
destruct JointX as(_& (ev&rec&_&_&Fr&Bound&Gap&St&_) &_).
assert(Plx:Ycp x)by(exists ev,rec;exact(conj Fr(conj Bound(conj Gap St)))).
destruct(Ye8 x On)as(w&Enter&Pos&Cl).
pose proof(Qcs.Yck head x Pr)as Loop.
pose proof(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Seen Loop) (while_body_run _ _ _ w Enter Pos Cl))as Inside.
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Enter Pos Cl))as InDriver.
pose proof(YzT input ctxt s0 k beacon lower pl D U P Beacon ltac:(pose proof(Yay _ _ _ _ First);lia)Local)as DigitsBand.
destruct(Yezj input ctxt s0 k beacon lower pl D U P Beacon ltac:(pose proof(Yay _ _ _ _ First);lia)Local)as(_&KeyFloorBand).
pose proof Pair as((_&_&PLBand&_) &_).
assert(FundingBand:Yve start head x lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
{ exists lower,x;split;[lia|split;[exact Pr|split;[exact On|split;[lia|exact(conj eq_refl(conj ScanPast ScanCredit))]]]]. }
destruct(ScanReady x Pr On ltac:(lia))as((_& (WarmX&FieldsX) &_) & (ReadBandX&GoodLogX&kbX&LowX&KeyX&LayoutX) &_).
destruct(ScanPast x Pr On ltac:(lia))as(SepX&BankX&LiveX).
destruct(YnR input ctxt s0 k beacon lower D U P ltac:(pose proof(Yay _ _ _ _ First);lia)Beacon)as(payload&hdr0&out0&cnt&_&NibBand&SPBand&LocalPl&_).
unfold Ya in LocalPl,Local;rewrite Local in LocalPl;injection LocalPl as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
pose proof(proj1(ScanReady y(Qbr.prefix_next _ _ _ Pr On Step)Again Lt))as PostBand.
destruct(proj1(proj1 PostBand))as(stopB&_&_&_&HpB&AlB&LimB&_).
destruct(ScanPast y(Qbr.prefix_next _ _ _ Pr On Step)Again Lt)as(_&_&JointY).
destruct JointY as(_& (evY&recY&_&_&FrY&BoundY&GapY&StY&_) &_).
assert(Ply:Ycp y)by(exists evY,recY;exact(conj FrY(conj BoundY(conj GapY StY)))).
destruct(proj2(proj1(Ready Paid))x Pr On)as(GxBand&LiveBand).
assert(OrderBand:Yal bs tx)by(pose proof(proj1(proj1 GxBand))as(hpX&_&_&_&_&_&MaxBand&LimX&BtX&TfX&FmX&MfX&FhX&_);split;[apply YlJ|];lia).
assert(SafeBand:YxN x msg).
{ assert(L0:Live head).
{ destruct(Packets child)as(prior&R&Fl&_);exists prior;exact(conj R Fl). }
destruct(YhVN input ctxt s0 k lower beacon sys fin rv after launch launched head endrun ret child bs pl rows n bo arr tx log buf msg fence first packet stop address D U P Beacon First EntryFrame Time Run At Visit Call Head Drive Active Quiet Group Local PLBand B80 AfterLog ltac:(lia) (proj2 Fences)L0)as(kb0&Kpl&Stable&_).
rewrite(Stable _ _ Loop)in KeyX;injection KeyX as<-.
refine(YhX7 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb0(clock x-1)input ctxt s0 k sys lower Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)KeyGap D eq_refl Seen Mh Mstart DigitsBand PLBand SPBand Kpl NibBand ltac:(lia)BA ltac:(lia)OrderBand Len ltac:(lia) (match Meter with ex_intro _ depth Hdepth=>ex_intro _ depth(proj1 Hdepth)end)_(proj1 Fences) (proj2 Fences)Fit B80 AfterLog LogLow Addr x Pr On ltac:(lia)).
intros z Pz Onz Tz;destruct(ScanReady z Pz Onz ltac:(lia))as(Gz& (ReadZ&GoodZ&kbZ&_&KeyZ&Cz) &_).
pose proof(Qcs.Yck head z Pz)as LoopZ.
rewrite(Stable _ _ LoopZ)in KeyZ;injection KeyZ as<-.
refine(conj Cz(conj Gz(conj GoodZ(conj(ScanPast z Pz Onz ltac:(lia)) (conj ReadZ _))))).
split;[|exact(conj(ScanCredit z Pz Onz ltac:(lia)) (Stable _ _ LoopZ))].
exact(Qcj.Yma start z Yb7 lower Mstart(Qaw.Yab guestAst _ s0 D)U P eq_refl(reached_trans _ _ _ _ _ _ Seen LoopZ)ltac:(lia)). }
pose proof(Yhet input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kbX tab D Mstart Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit(reached_trans _ _ _ _ _ _ Head InDriver)))U P ltac:(rewrite Run;exact Time)PLBand B80 AfterLog ltac:(lia)BA ltac:(lia)SPBand NibBand(Yj3 input ctxt s0 k sys _ head D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)))OrderBand(proj1 Fences) (proj2 Fences)Fit LogLow Addr GxBand LiveBand LayoutX(ScanPast x Pr On ltac:(lia))ReadBandX SafeBand GoodLogX Em ltac:(lia)ltac:(lia) (YhfA input ctxt s0 k lower sys head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kbX tab D Mstart(Qaw.Yab guestAst _ s0 D)Root U P ltac:(rewrite Run;exact Time)PLBand B80 AfterLog ltac:(lia)BA ltac:(lia)SPBand NibBand(Yj3 input ctxt s0 k sys _ head D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)))OrderBand Em BsLow KeyGap ltac:(lia)ltac:(lia)Fit Addr))as FinishBand.
pose proof(YheY head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address tab x y(path_mapped _ _ _ _ Mh Loop)GxBand LiveBand Ply Fit BsLow ltac:(lia)KeyGap ltac:(lia)ltac:(lia)AfterLog Addr Em(Yhel head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address tab start x y(path_mapped _ _ _ _ Mh Loop)GxBand LiveBand Fit BsLow ltac:(lia)KeyGap ltac:(lia)ltac:(lia)AfterLog Addr(proj1 Fences) (proj2 Fences)Em SepX BankX LiveX ReadBandX FinishBand))as CleanupBand.
pose proof(YheS input ctxt s0 k sys lower x y bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kbX head(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab D Mstart(Qaw.Yab guestAst _ s0 D)Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))InDriver U P ltac:(rewrite Run;exact Time)Sponge(conj WarmX FieldsX)SPBand FundingBand GoodLogX ltac:(lia)ReadBandX ltac:(lia)AfterLog LayoutX SepX BankX LiveX ltac:(lia)Em KeyGap ltac:(lia)ltac:(lia)CleanupBand)as NoCreate.
pose proof(Yhdq input ctxt s0 k sys lower x y bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kbX head(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab D Mstart(Qaw.Yab guestAst _ s0 D)Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))InDriver U P ltac:(rewrite Run;exact Time)Sponge(conj WarmX FieldsX)SPBand FundingBand GoodLogX ltac:(lia)ReadBandX ltac:(lia)AfterLog LayoutX SepX BankX LiveX ltac:(lia)Em KeyGap ltac:(lia)ltac:(lia)NoCreate)as NoPaid.
pose proof(Yhdf input ctxt s0 k sys lower x y bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kbX head(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab D Mstart(Qaw.Yab guestAst _ s0 D)Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))InDriver U P ltac:(rewrite Run;exact Time)Sponge(conj WarmX FieldsX)SPBand FundingBand(ex_intro _ stopB(conj HpB(conj AlB LimB)))ReadBandX ltac:(lia)AfterLog LayoutX SepX BankX LiveX ltac:(lia)Em KeyGap ltac:(lia)ltac:(lia)NoPaid)as NoQuiet.
pose proof(YhdQ input ctxt s0 k sys lower x y bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kbX head(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit(reached_trans _ _ _ _ _ _ Head InDriver)))U P ltac:(rewrite Run;exact Time)Sponge(conj WarmX FieldsX)GoodLogX ReadBandX ltac:(lia)AfterLog LayoutX SepX BankX LiveX BsLow Em KeyGap ltac:(lia)ltac:(lia)NoQuiet)as NoDestruct.
pose proof(Yhd6 input ctxt s0 k sys lower x y bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kbX head(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab cell dir floor packet stop D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit(reached_trans _ _ _ _ _ _ Head InDriver)))U P ltac:(rewrite Run;exact Time)SPBand NibBand(ex_intro _ _(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))) (proj1(ScanReady x Pr On ltac:(lia)))ltac:(lia)BA ltac:(lia)Addr ltac:(lia)Len KeyX LowX PLBand ReadBandX ltac:(lia)AfterLog LayoutX SepX BankX LiveX(ScanCredit x Pr On ltac:(lia))Em KeyGap ltac:(lia)ltac:(lia)NoDestruct)as NoSstore.
pose proof(Yhcs input ctxt s0 k sys lower x y bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kbX head(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab cell dir floor packet stop D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit(reached_trans _ _ _ _ _ _ Head InDriver)))U P ltac:(rewrite Run;exact Time)SPBand NibBand(ex_intro _ _(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))) (proj1(ScanReady x Pr On ltac:(lia)))ltac:(lia)BA ltac:(lia)KeyX LowX PLBand ReadBandX ltac:(lia)AfterLog LayoutX SepX BankX LiveX(ScanCredit x Pr On ltac:(lia))Em KeyGap ltac:(lia)ltac:(lia)NoSstore)as NoSload.
pose proof(Yhcg input ctxt s0 k sys lower x y bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kbX head(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit(reached_trans _ _ _ _ _ _ Head InDriver)))U P ltac:(rewrite Run;exact Time)Sponge WarmX ltac:(lia)AfterLog LayoutX SepX BankX LiveX(ScanCredit x Pr On ltac:(lia))BsLow Em KeyGap ltac:(lia)ltac:(lia)NoSload)as NoCopy.
pose proof(YhcV input ctxt s0 k sys lower x y bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kbX head(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit(reached_trans _ _ _ _ _ _ Head InDriver)))U P ltac:(rewrite Run;exact Time)Sponge WarmX ltac:(lia)AfterLog LayoutX SepX BankX LiveX BsLow Em KeyGap ltac:(lia)ltac:(lia)NoCopy)as NoBalance.
pose proof(YhfC input ctxt s0 k sys lower x y bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kbX head(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit(reached_trans _ _ _ _ _ _ Head InDriver)))U P ltac:(rewrite Run;exact Time)Sponge FieldsX ltac:(lia)AfterLog LayoutX SepX BankX LiveX ReadBandX Em KeyGap ltac:(lia)ltac:(lia)NoBalance)as NoSelf.
pose proof(YhfF start sys head x y lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) (Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab Mstart(Qaw.Yab guestAst _ s0 D)U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))InDriver ltac:(rewrite Run;exact Time)FundingBand ltac:(lia) (proj1(proj1 GoodLogX))Em ltac:(lia)NoSelf)as NoLogs.
pose proof(YhcL input ctxt s0 k sys head x y lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) (Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab kbX D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit(reached_trans _ _ _ _ _ _ Head InDriver)))U P Cut ltac:(lia)AfterLog FieldsX KeyX LowX PLBand LayoutX SepX BankX LiveX(ScanCredit x Pr On ltac:(lia))Em ltac:(lia)NoLogs)as RestBand.
pose proof(YhcC input ctxt s0 k sys head x y lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) (Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab D Mstart U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))InDriver ltac:(rewrite Run;exact Time)FundingBand DigitsBand KeyFloorBand PLBand Sponge Plx Em KeyGap ltac:(lia)ltac:(lia)ltac:(left;left;left;right;right;right;right;right;split;reflexivity)ltac:(left;left;apply active_key_region)RestBand)as WritersBand.
exact(Yhc7 input ctxt s0 k head x y bs tx msg fence first(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab log buf D Inside(path_mapped _ _ _ _ Mh Loop)Plx Em ltac:(lia)ltac:(lia)ltac:(lia)ltac:(left;left;left;right;right;right;right;right;split;reflexivity)Step Ix WritersBand). }
destruct(YhfL input ctxt s0 k lower sys after tailfin launch launched child head endrun bs tab log buf D U P Root At Child Visit Call Active Quiet Head Tlaunch E ltac:(pose proof(system_builder_buffer_order _ _ _ _ _ _ Geo);destruct Prior as(_& (i0&h0&k0&j0&hd0&t0&_&_&_&_&_&_&_&BA&_) &_);lia)Below(YyG _ _ _ _ _ _ Empty InitBand)PrepBand BandReady)as(KeptBand&RowBand).
pose proof Pair as(_& (idxB&hpB&kbB&jB&hdrB&tabB&_&_&_&_&_&_&_&BAend&_) &_).
destruct(Yhbm sys after tailfin bs pl rows n bo arr tx log buf cell dir floor msg fence first _ env tab Geo BAend(JournalBound log Journal)Room Empty EndInv InitBand KeptBand RowBand)as(K24&Kenv&Slab&Bound&Em).
pose proof(YhRC input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after tailfin child msg D Out Site U P Time Run Pair Cell At Msg Child)as PM.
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
assert(Clear:forall x,Qbr.driver_prefix head x ->Yan Yaq x=true ->lower<clock x ->YgwK x packet).
{ apply(YgwN start head bs pl rows n bo arr tx log buf address msg fence first(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop lower);[|exact Len| |].
- destruct(YhVJ after head(proj1 Ma)(reached_trans _ _ _ _ _ _ Visit Head))as(post&Prepared).
destruct(Ygyq input ctxt s0 k lower beacon sys fin rv after post launch launched head endrun ret child bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop D U P Beacon First EntryFrame Time Run At Prepared Visit Call Head Drive Active Quiet Group)as(ws&lo&hi&item&_&_&_&_&Cache&_).
pose proof(proj1 Joint)as(_&_&_&_&_&_&_&BT&TF&FM&_).
exact(YgwL head bs packet ws item Cache ltac:(lia)).
- intros x Pr On Lt;destruct(ScanReady x Pr On Lt)as(Gx& (_&_&kb&_&_&Layout) &_).
exact(conj(path_mapped _ _ _ _ Mh(Qcs.Yck head x Pr)) (conj(proj1(proj1 Gx))(ex_intro _ kb Layout))).
- intros x y Pr On Step Again Lt.
pose proof(evaluate_clock _ _ _ _ Step)as Ck;change(clock y<=clock x-1)in Ck.
destruct(ScanReady x Pr On ltac:(lia))as(Gx&Sx&_).
destruct(ScanReady y(Qbr.prefix_next _ _ _ Pr On Step)Again Lt)as(Gy&Sy&_).
intros ClearX Header NoCache.
destruct Sx as(ReadX&GoodX&kb&Kpl&KeyX&LayoutX).
destruct Sy as(_&_&kb2&_&KeyY&LayoutY).
pose proof(Yap _ _(proj1(proj2(proj2 evm_startup_checks))) (YR,dec_clock x) (YJ _ _(proj1 Mh)_ _(Qcs.Yck head x Pr))eq_refl _ _ Step)as StableKey.
change(FLOOKUP(globals y)Yeo=FLOOKUP(globals x)Yeo)in StableKey.
rewrite StableKey,KeyX in KeyY;injection KeyY as<-.
pose proof(YzT input ctxt s0 k beacon lower pl D U P Beacon ltac:(pose proof(Yay _ _ _ _ First);lia)Local)as Digits.
destruct(YnR input ctxt s0 k beacon lower D U P ltac:(pose proof(Yay _ _ _ _ First);lia)Beacon)as(payload&hdr0&out0&cnt&_&Nib&SP&LocalPl&_).
pose proof Local as Lpl;unfold Ya in LocalPl,Lpl;rewrite Lpl in LocalPl;injection LocalPl as<-.
pose proof Pair as((_&_&PL&_) & (idx&hpScan&key&j&hdr&tab0&_&_&J&_&_&_&LogEnd&BA&_) &_).
rewrite Journal in J;injection J as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
pose proof(proj1 Joint)as(hpX&_&_&_&_&_&LimX&BtX&TfX&FmX&MfX&FhX&_).
assert(OrderScan:Yal bs tx)by(split;[apply YlJ|];lia).
refine(YgyO start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb input ctxt s0 k sys lower x y Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)KeyGap D eq_refl Seen Mh Mstart Digits PL SP Kpl Nib LogEnd BA ltac:(lia)OrderScan Len Fit B80 AfterLog Addr Pr On Step Again _ LayoutY(ScanPast y(Qbr.prefix_next _ _ _ Pr On Step)Again Lt)LogLow(proj1 Fences)(proj2 Fences)ltac:(lia)ScanPast ScanCredit Gy ClearX NoCache).
refine(conj LayoutX(conj Gx(conj GoodX(conj(ScanPast x Pr On ltac:(lia))(conj ReadX(conj _(conj(ScanCredit x Pr On ltac:(lia))KeyX))))))).
exact(Qcj.Yma start x Yb7 lower Mstart(Qaw.Yab guestAst _ s0 D)U P eq_refl(reached_trans _ _ _ _ _ _ Seen(Qcs.Yck head x Pr))ltac:(lia)). }
assert(BothExit:Yh24 tailfin bs pl rows n bo arr tx log buf msg fence first packet/\ exists ep fin0,mapped ep/\Yh2S bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(cache_safe_row tailfin)ep(w2n packet+96) /\ evaluate(YoN,ep)=(None,fin0) /\Yl tailfin=Yl fin0).
{ apply(Yh2W start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address endrun tailfin ret lower Mh Drive E TimeH Fit B80 AfterLog LogLow Addr);[|intros x Pr On Lt ws item C b0 len(Seg&_);exact(Clear x Pr On Lt ws item C b0 len Seg)].
intros x Pr On Lt;destruct(FundedPast Paid)as(Past&Credit).
destruct(proj1(PrefixReady lower(N.le_refl _)Past Credit)x Pr On Lt)as(Gx& (_&_&kb&_&_&Layout) &_).
exact(conj Gx(conj(proj2(proj2(proj1(Ready Paid))x Pr On))(ex_intro _ kb Layout))). }
destruct BothExit as(ExitCache&Selected).
destruct(Build Selected EndInv Pub(conj(conj(or_intror Slab)(conj Bound Em))Order)Fields)as(b&final&hp&outer&sources&R&Done&Frame&Dir&Nil&SafeRows&Close).
destruct(Yh3W input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Time Run Pair Cell)as(a2&f2&c2&b2&p2&A2&T2&B2&O2&D2&E2&K2&G2).
destruct(Yh3Z sys after tailfin before a2 f2 b2 child c2 packet p2(proj1 Msys)At Child Tail Name A2 T2 B2 O2 D2 E2 K2 G2)as(DomPub&BytePub&KeepPub&KeysPub).
assert(ExitIndex:YcM tailfin bs).
{ apply(Yhfw head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address endrun tailfin ret lower Mh Drive E TimeH Fit B80 AfterLog LogLow Addr).
intros x Pr On Lt.
exact(conj(proj1(ScanReady x Pr On Lt))(conj(proj2(proj2(proj1(Ready Paid))x Pr On))(proj2(proj2(ScanPast x Pr On Lt))))). }
pose proof(Yhfx tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop(proj1 EndInv) (proj1(proj2(proj1 Prior))) (system_builder_buffer_bound _ _ _ _ _ _ Geo)Fit Len DomPub BytePub KeepPub KeysPub ExitIndex)as AtBuilder.
enough(Joined:YhbM start sys mark bs arr packet/\YNt sys fin rv bs pl rows n bo arr cell/\YhbP before fin bs/\(forall a,scan_words start pl bo a ->memory mark a=memory before a))by(split;[exists before,mark,packet;exact(conj Tail(conj Name(conj Inc(proj1 Joined))))|split;[exact(proj1(proj2 Joined))|split;[exact(proj1(proj2(proj2 Joined))Sponge AtBuilder)|exists before,mark;exact(conj Tail(conj Inc(proj2(proj2(proj2 Joined)))))]]]).
apply Close.
pose proof(Yh25 tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop dir(proj1 EndInv) (proj1(proj2(proj1 Prior))) (system_builder_buffer_bound _ _ _ _ _ _ Geo)Fit Len DomPub BytePub KeepPub KeysPub(Yh26 sys after tailfin before child Msys At Child Tail)ExitCache)as SeedData.
split;[left;left;reflexivity|].
split;[exact(Yh1y before b bs pl tx msg fence first _ Frame SeedData)|].
intros Registered.
split;[exact(YhYe tailfin before b bs pl rows n bo arr tx log buf msg fence first packet sources ExitCache SafeRows(proj1(proj2(proj1 Prior)))ltac:(pose proof(proj1 EndInv)as(h0&_&_&_&_&_&_&Bt&Tf&Fm&_);lia)ltac:(pose proof(w2n_lt stop);lia)DomPub BytePub KeepPub(Yh26 sys after tailfin before child Msys At Child Tail)Frame)|].
intros mid Mid Loop Good.
intros u X Hit State Headers LoopU Workspace Cache ScanKB ScanIx.
assert(Here:reached sys_body sys Yba before).
{ eapply reached_child;[exact Tail|rewrite system_incorporate_shape;apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Here(reached_trans _ _ _ _ _ _ R Mid)))as ToMid.
destruct(proj1(proj1 State))as(Y&_&_&_&SourcePeers&Prot).
destruct(YnR input ctxt s0 k beacon lower D U P ltac:(pose proof(Yay _ _ _ _ First);lia)Beacon)as(payload&hdr0&out0&cnt&_&Nib&SP&LocalPl&_).
pose proof Local as Lpl;unfold Ya in LocalPl,Lpl;rewrite Lpl in LocalPl;injection LocalPl as<-.
pose proof(YesH sys bo arr pl rows n bs cell Pair)as((_&_&PL&_) & (idx2&h2&key2&j2&hdr2&tab2&_&_&J2&_&_&_&EndLog&BA&_) &_).
rewrite Journal in J2;injection J2 as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
destruct(YeMF start mid u(proj1 Mstart)ToMid Hit)as(call0&addr0&slot0&_&_&_&Addr0&_).
destruct Cache as(LowPl&ws&item&W&Data&High).
assert(World:FLOOKUP(globals u)(strlit "ws")=Some(ValWord ws)).
{ rewrite(proj2(Yaj _ _(proj1 decoder_keeps_ws)YbH mid _ _(YJ _ _(proj1 Mstart)_ _ ToMid)ltac:(vm_compute;reflexivity)Hit));exact W. }
pose proof(Yh3b u ws bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item LoopU Data World(fun _=>High))as BodyData.
split.
2:{ intros dst val RunIdx Post Wt RowsT.
exact(Yhbd input ctxt s0 k sys u lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item val dst D Root(reached_trans _ _ _ _ _ _ Here(reached_trans _ _ _ _ _ _ R(reached_trans _ _ _ _ _ _ Mid Hit)))ltac:(rewrite Run;exact Time)U P Nib SP PL ltac:(lia)ltac:(lia) (system_builder_buffer_order _ _ _ _ _ _ Geo) (system_builder_buffer_bound _ _ _ _ _ _ Geo)ltac:(lia) (system_builder_storage_key _ _ _ _ _ _ Geo) (system_builder_buffer_alignment _ _ _ _ _ _ Geo)Workspace ScanKB(ex_intro _ addr0(conj Addr0(ScanIx addr0 Addr0)))Prot SourcePeers LoopU Headers Data World BodyData RunIdx High Post mid W). }
refine(Yh13 start mid u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(scan_words start pl bo)X sources(proj1 Mstart)ToMid Hit ltac:(change(w2n YG)with 2701132496 in Sp;lia)LoopU Prot _).
exact(Yh1A input ctxt s0 k sys u lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources D Root(reached_trans _ _ _ _ _ _ Here(reached_trans _ _ _ _ _ _ R(reached_trans _ _ _ _ _ _ Mid Hit)))ltac:(rewrite Run;exact Time)U P Nib SP PL ltac:(lia)ltac:(lia) (system_builder_buffer_order _ _ _ _ _ _ Geo) (system_builder_buffer_bound _ _ _ _ _ _ Geo)ltac:(lia) (system_builder_storage_key _ _ _ _ _ _ Geo) (system_builder_storage_key_bound _ _ _ _ _ _ Geo)Workspace ScanKB(ex_intro _ addr0(conj Addr0(ScanIx addr0 Addr0)))Prot SourcePeers LoopU(conj Headers BodyData)).
Qed.
Theorem Yhg0 input ctxt s0 k beacon sys fin lower bs pl rows n bo arr cell env rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO beacon ->Ya beacon(strlit "pl")pl ->YxO Yk3 beacon sys ->reached QG.entry_call start sys_body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(sys_body,sys)=(Some(panSem.Return rv),fin) ->YbR beacon bo arr pl rows n bs cell ->w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->w2n(YD bs)+64<=w2n env ->w2n env+8<=w2n bo -> (forall j,FLOOKUP(globals sys)(strlit "journal")=Some(ValWord j) ->w2n j+YP<=w2n env) ->YezV sys lower pl bo/\(Yhfy start sys bs arr/\YNt sys fin rv bs pl rows n bo arr cell/\YcM fin bs) /\ (YOu start sys lower(bo+n2w 24)%w/\YOu start sys lower(bo+n2w 32)%w) /\YOu start sys lower env.
Proof.
intros D start Beacon Local Entry Root U P Time Run Prior Sp Cell Band Room JournalBound.
destruct(Yhfz input ctxt s0 k beacon sys fin lower bs pl rows n bo arr cell env rv D Beacon Local Entry Root U P Time Run Prior Sp Cell Band Room JournalBound)as(A&_& (M&J&L&_) &Rest).
exact(conj A(conj(conj M(conj J L))Rest)).
Qed.
Theorem Yhg1 input ctxt s0 k beacon sys fin lower bs pl rows n bo arr cell env rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO beacon ->Ya beacon(strlit "pl")pl ->YxO Yk3 beacon sys ->reached QG.entry_call start sys_body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(sys_body,sys)=(Some(panSem.Return rv),fin) ->YbR beacon bo arr pl rows n bs cell ->w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->w2n(YD bs)+64<=w2n env ->w2n env+8<=w2n bo -> (forall j,FLOOKUP(globals sys)(strlit "journal")=Some(ValWord j) ->w2n j+YP<=w2n env) ->YezV sys lower pl bo/\(YNt sys fin rv bs pl rows n bo arr cell/\YcM fin bs) /\ (YOu start sys lower(bo+n2w 24)%w/\YOu start sys lower(bo+n2w 32)%w) /\YOu start sys lower env.
Proof.
intros D start Beacon Local Entry Root U P Time Run Prior Sp Cell Band Room JournalBound.
destruct(Yhg0 input ctxt s0 k beacon sys fin lower bs pl rows n bo arr cell env rv D Beacon Local Entry Root U P Time Run Prior Sp Cell Band Room JournalBound)as(A& (_&J) &Rest).
exact(conj A(conj J Rest)).
Qed.
Theorem Yhg2 input ctxt s0 k beacon sys fin lower bs pl rows n bo arr cell env rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO beacon ->Ya beacon(strlit "pl")pl ->YxO Yk3 beacon sys ->reached QG.entry_call start sys_body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(sys_body,sys)=(Some(panSem.Return rv),fin) ->YbR beacon bo arr pl rows n bs cell ->w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->w2n(YD bs)+64<=w2n env ->w2n env+8<=w2n bo -> (forall j,FLOOKUP(globals sys)(strlit "journal")=Some(ValWord j) ->w2n j+YP<=w2n env) ->YezV sys lower pl bo/\YNt sys fin rv bs pl rows n bo arr cell/\ YOu start sys lower(bo+n2w 24)%w/\YOu start sys lower env.
Proof.
intros D start Beacon Local Entry Root U P Time Run Prior Sp Cell Band Room JournalBound.
destruct(Yhg1 input ctxt s0 k beacon sys fin lower bs pl rows n bo arr cell env rv D Beacon Local Entry Root U P Time Run Prior Sp Cell Band Room JournalBound)as(A& (C&_) & (P24&_) &E).
exact(conj A(conj C(conj P24 E))).
Qed.
End QcCl.
Module QcCm.
Import QaI.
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
Import Qfp.
Import extra.
Import option.
Import Qcb Qat.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKQ.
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
Import Qb11.
Local Opaque Yi guestAst.
Strategy opaque[Yrc sys_allowed].
    Lemma catalog_same_frame {F}(s t:state 64 F)bo arr pl rows n bs cell:mapped s ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall hp,Yn s hp ->w2n hp<=w2n Yy) ->YbR s bo arr pl rows n bs cell ->YbR t bo arr pl rows n bs cell.
Proof.
intros Ms Me Ge De Be Hb Ct.
pose proof Ct as(_&_& (hp&_&_&_&_&H&_) &_).
apply(Ye9v s t bo arr pl rows n bs cell hp hp Ms H); [unfold Yn in*;rewrite Ge;exact H|split;[lia|exact(Hb hp H)]|exact De|exact Be|intros a _ _ _;now rewrite Me|intros k _;now rewrite Ge|exact Ct].
Qed.
  End QcCm.
Module QcCn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaC Qi5 Qb1 Qb6Q QaL QbA9 Qbv Qdg QZ Qaa Qao Qau Qab QJ QT Qef.
Open Scope N_scope.
Lemma Yhg3 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ak child:Yc7 s bs pl rows n bo arr tx log builder msg fence first ->YH child ->Ybi s child msg ->Yj s msg 152=Word first ->Yj s msg 160=Word ak ->Yej s first ->Yej s ak ->w2n first+88<=w2n ak ->exists hp a b,Yfp s hp child a b/\w2n bs<=w2n(Yq a) /\w2n bs<=w2n(Yq b).
Proof.
intros Group Fr Links AA AK Ea Ek Order.
pose proof Group as(hp&old&fresh&warm&H&Al&Limit&Bs&Tx&Fence&Top&First&_).
assert(A:Y8(memory s)msg 152=first)by(unfold Y8;unfold Yj in AA;now rewrite AA).
assert(K:Y8(memory s)msg 160=ak)by(unfold Y8;unfold Yj in AK;now rewrite AK).
destruct(YevJ s bs pl rows n bo arr tx log builder msg fence first hp(Ycxd _ _ _ _ _ _ _ _ _ _ _ _ _ Group)H ltac:(now rewrite A)ltac:(now rewrite K))as(other&G).
destruct(Yf5s s hp msg child other G Fr Limit(proj1 Links)(proj2 Links))as(a&b&R).
exists hp,a,b;split;[exact R|];pose proof R as(Pa&Pb&_).
rewrite Pa,Pb,(proj1 Links),(proj2 Links),A,K;lia.
Qed.
Lemma Yhg4 {F}(s x:state 64 F)child rec:Yg1 s child ->YH child ->w2n rec+104<=w2n child ->globals x=globals s -> (forall addr,addr<>(rec+n2w 24)%w ->memory x addr=memory s addr) ->Yg1 x child.
Proof.
intros(base&height&cap&fp&top&Ptr&Height&Cap&Rest)Fr Gap Gl Keep.
pose proof(proj1(proj2 Fr))as Top;change(w2n child+280<=2965299200)in Top.
assert(W:forall off,off<=232 ->Yj x child off=Yj s child off).
{ intros off Bound;unfold Yj;apply Keep;intro E;apply(f_equal w2n)in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
exists base,height,cap,fp,top;rewrite !W by lia;rewrite Gl;auto 8.
Qed.
End QcCn.
Module QcCo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaqu Qjt Qjd Qdj QFK QZE Qxe Qcc Qao QZ QG QJ QT.
Import QcP Qas QcK Q1p.
Open Scope N_scope.
Import Q1p.
Definition Yhg5 {F}(start en:state 64 F):Prop:=forall ev msg a,reached QG.entry_call start Ya0 en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yj en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->YH ev ->Yd4 ev ->scratchStart<=w2n a ->Yhu en ev a ->Y7 en ->Yek(w2n a)(globals en) ->forall cell,w2n a<w2n cell ->Ydxi ev cell ->Ydxl en cell.
End QcCo.
Module QcCp.
Import Qat QaW Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qag Qc4 QU QaS ProtectedGlobal.
Import Parameters.
Import QQ QY Qgj QgK QaX QG Qa4 Qae Qad.
Import SourceSemantics.
Import Qac Qah QaT QaK Qaa QG.
Import lemmas.
Import Qaw QZ QU Qaa Qdh Qac QgU Qan Qcr Qgb Qag QbX Qab Qau Qce Qfq Qa7 Qct Qar.
Import alignment.
Import QbC QbA Qck Qcr Qg5 Qhu QcR QcQ.
Import alignment.
Import Qvu QjH Qai5 QiT Qut.
Import Qce.
Import QbS QY5 QacG QEv.
Import QgS QadF.
Import Qaiv Qaiw Q5A QadG Qaix QEj QFo Qaa QacK Qaip QzY Qi5 Qb1 Qbv Qbj Qcq QacM QIv QaL Qxm Qaiq Qair Qais Qait Qacj Qaci Qacl Qacn Qaig QHY QbC QaC.
Import QN QT QJ Qaf QaN Qag Qc4 QU QaS ProtectedGlobal.
Import QG QQ QY Qgj QgK QaX Qa4 Qae Qad Qac Qah QaT QaK Qaw QZ Qan Qdh QbX.
Import Qg5 Qhu QcR QcQ Qh8 Qbl QjD QbJ Qyj.
Import QP2 QVV Qkk.
Import QZf QacU Qacf QDg Qacg.
Import Qau Qdi Qha QbA Qbb Qb0q Qct Qar QUq QC7 Qa9 QQb QD5 QA5 Qhk Qbn QlZ QacL Q67 QacO QacQ QacR Qcc Qao QkV Q12 QNC Qof QUp QaP Qhi Qeg Qhl Qj0 QBb QaI Qfp.
Import FrameIterationWork Qfx.
Import QTO Qf1.
Import asm.
Import QbJ QNP Qo4 QjD QqB Qbb.
Import ffi.
Import QyQ Qer Qvv Qa6 Qa3 Qa5 QhK Qdu.
Import QFK Qxe QWs QaMx.
Import QcI Qfj QjI Qcr QaS QbS Qb0q Q7l QNP QDf QNC Q9A Qcl QEj Qoo Qkk Qi5 Qb1 Qxm Qbv.
Import QacR QZf Qaiv Qb0r Q6O QaW.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Theorem Yhg6 input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya2 st bs pl rows n bo arr tx log builder ->w2n YG<=w2n bs ->Ya st(strlit "addr")target ->96<=w2n target ->w2n target+20<=w2n bs ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(block_lookup_tail,st))) ->Ya sys(strlit "target")target ->memory last target=memory st target.
Proof.
intros D start Sys Site U P G Floor Addr Low High Run Time Target.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(Yqj _ _ st last target rv(reached_root _ _) (proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtL&Read&Exit)].
- change(memory(Yl last)target=memory st target);now rewrite Eq.
- assert(MarkG:Ya2 en bs pl rows n bo arr tx log builder)by(change(Ya2(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
destruct(Yd3M en fin bs pl rows n bo arr tx log builder target v Me MarkG Low High Key Mark)as(Fin&Kept).
assert(Gw:Ya2 before bs pl rows n bo arr tx log builder)by(change(Ya2(Yl before)bs pl rows n bo arr tx log builder);rewrite Next;exact Fin).
pose proof(reached_trans _ _ _ _ _ _ Site AtL)as AtW;pose proof(YaP _ _ _ _ AtL)as End;rewrite Read in End;cbn[snd]in End.
destruct(Y6N start sys target M(Yab _ _ _ D)Sys Target)as(post&nib&_&Nib&Nlo&Sp&_&Post&_).
pose proof(YJ _ _(proj1 M)_ _ Sys)as Cs.
assert(Cp:code post=Yi)by(rewrite<-(Ymf _ _ _ _ Post);exact Cs).
assert(N:FLOOKUP(globals before)YaF=Some(ValWord nib)).
{ rewrite(proj2(Yaj _ _(proj1 nibble_key_checked) (Yh guestFn_process_unchecked_system_transaction)sys after_block_read before Cs ltac:(vm_compute;reflexivity)AtW)), (proj2(Yaj _ _(proj1 nibble_key_checked)YD0 post _ _ Cp ltac:(vm_compute;reflexivity)Post));exact Nib. }
destruct Gw as(hp&old&fresh&Hp&_&Hi&BsFit&TxFit&_).
pose proof(reached_trans _ _ _ _ _ _ Sys AtW)as Root.
assert(W:memory done_ target=memory before target).
{ apply(YkD before done_ target rv(YJ _ _(proj1 M)_ _ Root));[|exact Read].
apply(initialized_witness_word input ctxt s0 k before done_ hp nib target lower rv D Root Hp Hi ltac:(lia)N Nlo Sp U P Read ltac:(lia)). }
change(memory(Yl last)target=memory st target);rewrite Exit;change(memory done_ target=memory st target);rewrite W.
change(memory(Yl before)target=memory st target);rewrite Next;change(memory fin target=memory st target).
rewrite(Kept(n2w 88)(w2n bs+80-88)target);[change(memory(Yl en)target=memory st target);now rewrite Entry|left;unfold Ybz;right;right;right;right;right;auto|unfold YA;change(w2n(n2w 88:word 64))with 88;lia].
Qed.
  Theorem Yhg7 input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)target rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YaV st bs tx msg fence first owns ->w2n YG<=w2n bs ->Ya st(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcJ target 20 a ->exists b len,owns b len/\YA b len a) ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(block_lookup_tail,st))) ->YaV last bs tx msg fence first owns.
Proof.
intros D start Sys Site U P G Floor Addr Fit Query Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(Yqj _ _ st last target rv(reached_root _ _) (proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtL&Read&Exit)].
- change(YaV(Yl last)bs tx msg fence first owns);rewrite Eq;exact G.
- assert(MarkG:YaV en bs tx msg fence first owns)by(change(YaV(Yl en)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
destruct(Yd3T en fin bs pl rows n bo arr tx log builder msg fence first owns Cover target v Me MarkG Fit Query Key Mark)as(Fin&Kept).
assert(Gw:YaV before bs tx msg fence first owns)by(change(YaV(Yl before)bs tx msg fence first owns);rewrite Next;exact Fin).
pose proof(reached_trans _ _ _ _ _ _ Site AtL)as AtW;pose proof(YaP _ _ _ _ AtL)as End;rewrite Read in End;cbn[snd]in End.
pose proof(Yd6f input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder msg fence first owns Cover rv D Sys AtW U P Gw Floor Read ltac:(lia))as Gt.
change(YaV(Yl last)bs tx msg fence first owns);rewrite Exit;exact Gt.
Qed.
  Theorem Yhg8 input ctxt s0 k sys ex ef target value lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate((Yh guestFn_ext_code_of),ex))) ->YaV ex bs tx msg fence first owns ->Yal bs tx ->w2n YG<=w2n bs ->Ya ex(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcJ target 20 a ->exists b len,owns b len/\YA b len a) ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->YaV ef bs tx msg fence first owns.
Proof.
intros D start Sys Site U P Time G Order Floor Key Fit Query Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
destruct(YctP _ _ ex ef target value(reached_root _ _) (proj1 Me)Key Run)as(mark&after&result&rv&lookup&codefin&cv&Addr&Entry&Mark&After&Tail&Visit&Code&CodeAddr&Exit&_&_&Memory&_).
assert(Gm:YaV mark bs tx msg fence first owns)by(change(YaV(Yl mark)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Me).
set(row:=Build_record_table 8 20 24 32).
destruct(Yd3R mark after bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" Mm Gm(or_introl eq_refl)Addr Fit Query Mark)as(Ga&_).
assert(Ka:Ya after(strlit "addr")target)by(destruct(Ydi mark after None _ _ Mark)as(pc&l&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Gr:YaV result bs tx msg fence first owns).
{ destruct(YyX _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&A&Fm&W&Where&Read&Final)].
- change(YaV(Yl result)bs tx msg fence first owns);rewrite Hit;exact Ga.
- assert(G2:YaV m bs tx msg fence first owns)by(change(YaV(Yl m)bs tx msg fence first owns);rewrite Fm;exact Ga).
assert(M2:mapped m)by(change(mapped(Yl m));rewrite Fm;exact Ma).
destruct(Yd3R m z bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" M2 G2(or_introl eq_refl)A Fit Query W)as(G3&_).
assert(K3:Ya z(strlit "addr")target)by(destruct(Ydi m z None _ _ W)as(pc&l&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact A).
pose proof(Yhg7 input ctxt s0 k sys z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v D Sys(reached_trans _ _ _ _ _ _ Site Where)U P G3 Floor K3 Fit Query Read(N.le_trans _ _ _ Time(YaP _ _ _ _ Where)))as End.
change(YaV(Yl result)bs tx msg fence first owns);rewrite Final;exact End. }
pose proof Gr as(hp&old&fresh&warm&H&Al&Hi&_&_&_&_&_&BG&_).
destruct(Memory hp Me H Hi)as(next&Hn&Span&Ts&Dom&Byte&Old).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Lookup;pose proof(reached_trans _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(YZX start lookup next M(Yab _ _ _ D)Root Hn)as An.
destruct(YmX input ctxt s0 k sys _ lookup D Sys Lookup)as(owner&BsL&Buf).
pose proof G as(h&o&f&warm0&_&_&_&_&_&_&_&_&B0&_).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(Yaj _ _(proj1 Qdh.block_pointer_after_init) (Yh guestFn_ext_code_of)ex _ lookup(proj1 Me)eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as<-.
assert(Gl:YaV lookup bs tx msg fence first owns).
{ apply(YIw result lookup bs tx msg fence first owns hp next);try assumption;now rewrite B,B0,BG. }
pose proof(Yd6i lookup codefin bs pl rows n bo arr tx log builder msg fence first owns Cover cv(path_mapped _ _ _ _ M Root)Gl Buf(proj1 Order)(proj2 Order)Code)as End.
change(YaV(Yl ef)bs tx msg fence first owns);rewrite Exit;exact End.
Qed.
  Theorem Yhg9 input ctxt s0 k sys warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YjM warmed ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(YjM,warmed))) ->let base:=YS bs pl rows n bo arr tx log builder fence first in let owns:=Yai base key stop in YaV warmed bs tx msg fence first owns ->Yal bs tx ->w2n YG<=w2n bs ->Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(YjM,warmed)=(None,fin) ->exists post last,reached YjM warmed Yo6 post/\evaluate(Yo6,post)=(None,last) /\Yl fin=Yl last/\YaV post bs tx msg fence first owns.
Proof.
intros D start Sys At U P Time base owns G Order Floor K Al Gap Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Mw.
pose proof(reached_root YjM warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YBo _ _ _ _ _ _ _ _ _ Self Run)as(vs&b&ls&sh&val&ef&last&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>pose proof(Yhg8 input ctxt s0 k sys ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns(fun b n O=>or_introl O)D Sys(reached_trans _ _ _ _ _ _ At Entry)U P(N.le_trans _ _ _ Time(YaP _ _ _ _ Entry))G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (YsO key stop base Al Gap)Call)as End end.
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|exact End]]].
Qed.
  Theorem YhgA input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)target rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL dispatch ->reached YaL dispatch block_lookup_tail st ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YaV st bs tx msg fence first owns ->w2n YG<=w2n bs ->Ya st(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcJ target 20 a ->exists b len,owns b len/\YA b len a) ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(YaL,dispatch))) ->YaV last bs tx msg fence first owns/\ (forall a,Ylg dispatch msg a ->memory last a=memory st a) /\ (forall a,YOp start bs a ->memory last a=memory st a).
Proof.
intros D start Sys EntryD LocalSite U P G Floor Addr Fit Query Run Time.
pose proof(reached_trans _ _ _ _ _ _ EntryD LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(Yqj _ _ st last target rv LocalSite(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- split;[|split;intros a _;change(memory(Yl last)a=memory st a);now rewrite Eq].
change(YaV(Yl last)bs tx msg fence first owns);rewrite Eq;exact G.
- assert(MarkG:YaV en bs tx msg fence first owns)by(change(YaV(Yl en)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
destruct(Yd3S en fin bs pl rows n bo arr tx log builder msg fence first owns Cover target v Me MarkG Fit Query Key Mark)as(Fin&Kept).
assert(Gw:YaV before bs tx msg fence first owns)by(change(YaV(Yl before)bs tx msg fence first owns);rewrite Next;exact Fin).
pose proof(reached_trans _ _ _ _ _ _ EntryD AtW)as SysW;pose proof(YaP _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
pose proof(Yd6f input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder msg fence first owns Cover rv D Sys SysW U P Gw Floor Read ltac:(lia))as Gt.
split;[change(YaV(Yl last)bs tx msg fence first owns);rewrite Exit;exact Gt|].
assert(Chain:forall a,YIp owns a ->memory done_ a=memory before a ->memory last a=memory st a).
{ intros a Owned W.
change(memory(Yl last)a=memory st a);rewrite Exit;change(memory done_ a=memory st a);rewrite W.
change(memory(Yl before)a=memory st a);rewrite Next;change(memory fin a=memory st a).
rewrite(Kept a Owned);change(memory(Yl en)a=memory st a);now rewrite Entry. }
split.
+intros a Obs;apply Chain.
*exact(proj1(message_external_region en bs tx msg fence first owns a MarkG(Cover _ _(or_intror(conj eq_refl eq_refl))) (YTV _ _ _ Obs))).
*exact(Yd7E input ctxt s0 k sys dispatch before done_ lower bs tx msg fence first owns rv a D Sys EntryD AtW U P Gw Floor Obs Read ltac:(lia)).
+intros a Older;apply Chain.
*left;exists(n2w 88),(w2n bs+80-88);split.
-- apply Cover;left;left;unfold Ybz;right;right;right;right;right;auto.
-- unfold YA;change(w2n(n2w 88:word 64))with 88.
pose proof(Yd78 _ _ _ Older);pose proof(proj1(proj2 Older));lia.
*pose proof Gw as(hp&old&fresh&warm&Hp&_&Max&BsFit&TxFit&Fence&Message&Header&_).
exact(Yd79 input ctxt s0 k sys before done_ lower hp bs a rv D Sys SysW U P Hp Max ltac:(lia)Older Read ltac:(lia)).
Qed.
  Theorem YhgB input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)target rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL dispatch ->reached YaL dispatch block_lookup_tail st ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YaV st bs tx msg fence first owns ->w2n YG<=w2n bs ->Ya st(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcJ target 20 a ->exists b len,owns b len/\YA b len a) ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(YaL,dispatch))) ->YaV last bs tx msg fence first owns/\forall a,Ylg dispatch msg a ->memory last a=memory st a.
Proof.
intros D start Sys At Visit U P Group Floor Addr Fit Query Run Time.
destruct(YhgA input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target rv D Sys At Visit U P Group Floor Addr Fit Query Run Time)as(Post&Keep&_).
exact(conj Post Keep).
Qed.
  Theorem YhgC input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)target rv child floor a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL dispatch ->reached YaL dispatch block_lookup_tail st ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YaV st bs tx msg fence first owns ->w2n YG<=w2n bs ->Ya st(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcJ target 20 a ->exists b len,owns b len/\YA b len a) ->Yfp st floor child a b ->Ybi st child msg ->YH child ->w2n bs<=w2n(Yq a) ->w2n bs<=w2n(Yq b) ->(forall f,f=168 \/f=176 ->YgA dispatch(child+n2w f)%w) ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(YaL,dispatch))) ->exists hp,Yfp last hp child a b/\Ybi last child msg.
Proof.
intros D start Sys EntryD LocalSite U P G Floor Addr Fit Query R Links Fr LA LB Order Run Time.
pose proof(reached_trans _ _ _ _ _ _ EntryD LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(YhgB input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target rv D Sys EntryD LocalSite U P G Floor Addr Fit Query Run Time)as(EndG&Changed).
pose proof G as(h0&o0&f0&w0&_&_&_&_&_&_&MsgEnd&First&_).
assert(LinksT:Ybi last child msg)by(apply(YdZg st last dispatch child msg Fr ltac:(pose proof(w2n_lt h0);lia)Order Changed Links)).
destruct(Yqj _ _ st last target rv LocalSite(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- exists floor;split;[exact(YiU st last _ _ _ _ Eq R)|exact LinksT].
- assert(MarkG:YaV en bs tx msg fence first owns)by(change(YaV(Yl en)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
pose proof(YiU st en _ _ _ _ Entry R)as Ren.
pose proof(Yoq st en _ _(f_equal(@memory _ _)Entry)Links)as Le.
pose proof(YdBA en bs pl rows n bo arr tx log builder msg fence first owns MarkG Cover)as Runtime.
destruct(YFu en bs pl rows n bo arr tx log builder msg fence first child floor a b Runtime Ren(proj1 Le)(proj2 Le))as(hp&Ptr&Al&Hi&Reb).
pose proof(YdB8 en fin bs pl rows n bo arr tx log builder msg fence first hp child a b target v Me Runtime Ptr Fr Reb(proj1 Le)(proj2 Le)Key Mark)as RowsF.
destruct(Yd3S en fin bs pl rows n bo arr tx log builder msg fence first owns Cover target v Me MarkG Fit Query Key Mark)as(Fin&Kept).
pose proof(YdAt en fin bs tx msg fence first owns child MarkG(Cover _ _(or_intror(conj eq_refl eq_refl)))Fr Kept Le)as Lf.
pose proof(Yoq fin before _ _(f_equal(@memory _ _)Next)Lf)as Lw.
pose proof(YiU fin before _ _ _ _ Next RowsF)as Rw.
assert(Gw:YaV before bs tx msg fence first owns)by(change(YaV(Yl before)bs tx msg fence first owns);rewrite Next;exact Fin).
pose proof(YdBA before bs pl rows n bo arr tx log builder msg fence first owns Gw Cover)as Rt.
destruct(YFu before bs pl rows n bo arr tx log builder msg fence first child hp a b Rt Rw(proj1 Lw)(proj2 Lw))as(next&Hn&An&Roof&Rn).
pose proof Gw as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&_).
pose proof(YaP _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
pose proof(YdB9 input ctxt s0 k sys dispatch before done_ lower bs child next a b rv D Sys EntryD AtW U P Bs Hn Roof Floor LA LB Fr Order Rn Read ltac:(lia))as Finished.
exists next;exact(conj(YiU done_ last _ _ _ _ Exit Finished)LinksT).
Qed.
  Theorem YhgD input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL dispatch ->reached YaL dispatch(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(YaL,dispatch))) ->YaV ex bs tx msg fence first owns ->Yal bs tx ->w2n YG<=w2n bs ->Ya ex(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcJ target 20 a ->exists b len,owns b len/\YA b len a) ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->YaV ef bs tx msg fence first owns/\ (forall a,Ylg dispatch msg a ->memory ef a=memory ex a) /\ (forall a,YOp start bs a ->memory ef a=memory ex a).
Proof.
intros D start Sys Active LocalSite U P Time G Order Floor Key Fit Query Run.
pose proof(reached_trans _ _ _ _ _ _ Active LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
destruct(Yd7I _ _ ex ef target value(reached_root _ _) (proj1 Me)Key Run)as(mark&after&result&rv&lookup&codefin&cv&Addr&Entry&Mark&After&Tail&Visit&Code&CodeAddr&Exit&Matched&_&_&Memory&_).
assert(Gm:YaV mark bs tx msg fence first owns)by(change(YaV(Yl mark)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Me).
set(row:=Build_record_table 8 20 24 32).
destruct(Yd3Q mark after bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" Mm Gm(or_introl eq_refl)Addr Fit Query Mark)as(Ga&Wa).
assert(Ka:Ya after(strlit "addr")target)by(destruct(Ydi mark after None _ _ Mark)as(pc&l&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
pose proof(path_mapped _ _ _ _ Me After)as Ma.
set(protected:=fun a=>Ylg dispatch msg a \/YOp start bs a).
assert(Obs:forall a,protected a ->YIp owns a).
{ intros a[Dispatch|Older].
- exact(proj1(message_external_region ex bs tx msg fence first owns a G(Cover _ _(or_intror(conj eq_refl eq_refl))) (YTV _ _ _ Dispatch))).
- left;exists(n2w 88),(w2n bs+80-88);split.
+apply Cover;left;left;unfold Ybz;right;right;right;right;right;auto.
+unfold YA;change(w2n(n2w 88:word 64))with 88.
pose proof(Yd78 _ _ _ Older);pose proof(proj1(proj2 Older));lia. }
assert(Rpair:YaV result bs tx msg fence first owns/\forall a,protected a ->memory result a=memory after a).
{ destruct(YyX _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&A&Fm&W&Where&Read&Final)].
- split;[|intros a _;change(memory(Yl result)a=memory after a);now rewrite Hit].
change(YaV(Yl result)bs tx msg fence first owns);rewrite Hit;exact Ga.
- assert(G2:YaV m bs tx msg fence first owns)by(change(YaV(Yl m)bs tx msg fence first owns);rewrite Fm;exact Ga).
assert(M2:mapped m)by(change(mapped(Yl m));rewrite Fm;exact Ma).
destruct(Yd3Q m z bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" M2 G2(or_introl eq_refl)A Fit Query W)as(G3&Wz).
assert(K3:Ya z(strlit "addr")target)by(destruct(Ydi m z None _ _ W)as(pc&l&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact A).
destruct(YhgA input ctxt s0 k sys dispatch z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v D Sys Active(reached_trans _ _ _ _ _ _ LocalSite Where)U P G3 Floor K3 Fit Query Read Time)as(End&Wb&Earlier).
split;[change(YaV(Yl result)bs tx msg fence first owns);rewrite Final;exact End|].
intros a O;change(memory(Yl result)a=memory after a);rewrite Final;change(memory last a=memory after a).
assert(Preserved:memory last a=memory z a)by(destruct O as[Legacy|Old];[exact(Wb a Legacy)|exact(Earlier a Old)]).
rewrite Preserved,(Wz a(Obs a O)).
change(memory(Yl m)a=memory after a);now rewrite Fm. }
destruct Rpair as(Gr&Wr).
pose proof Gr as(hp&old&fresh&warm&H&Al&Hi&BsFit&TxFit&MsgBase&MsgTop&FirstBound&BG&_).
destruct(Memory hp Me H Hi)as(next&Hn&Span&Ts&Dom&Byte&Old).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Lookup;pose proof(reached_trans _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(YZX start lookup next M(Yab _ _ _ D)Root Hn)as An.
destruct(YmX input ctxt s0 k sys _ lookup D Sys Lookup)as(owner&BsL&Buf).
pose proof G as(h&o&f&warm0&_&_&_&_&_&_&_&_&B0&_).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(Yaj _ _(proj1 Qdh.block_pointer_after_init) (Yh guestFn_ext_code_of)ex _ lookup(proj1 Me)eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as<-.
assert(Gl:YaV lookup bs tx msg fence first owns).
{ apply(YIw result lookup bs tx msg fence first owns hp next);try assumption;now rewrite B,B0,BG. }
destruct(Yd6h lookup codefin bs pl rows n bo arr tx log builder msg fence first owns Cover cv(path_mapped _ _ _ _ M Root)Gl Buf(proj1 Order)(proj2 Order)Code)as(End&Wc).
pose proof(proj2(Yd5y lookup codefin bs pl rows n bo arr tx log builder cv(path_mapped _ _ _ _ M Root) (Yo9 lookup bs pl rows n bo arr tx log builder msg fence first owns Cover Gl)Buf(proj1 Order)(proj2 Order)Code))as CodeOlder.
split;[change(YaV(Yl ef)bs tx msg fence first owns);rewrite Exit;exact End|].
assert(Chain:forall a,protected a ->memory codefin a=memory lookup a ->memory lookup a=memory result a ->memory ef a=memory ex a).
{ intros a KeptWord CodeKeep Keep;change(memory(Yl ef)a=memory ex a);rewrite Exit;change(memory codefin a=memory ex a).
rewrite CodeKeep,Keep,(Wr a KeptWord),(Wa a(Obs a KeptWord));change(memory(Yl mark)a=memory ex a);now rewrite Entry. }
split.
- intros a O;apply Chain;[now left|exact(Wc a(YTV _ _ _ O))|].
destruct O as[(_&Limit)|(High&_)];[apply Old;lia|].
exact(Yd7a input ctxt s0 k(Yh guestFn_ext_code_of)ex result lookup a D(reached_trans _ _ _ _ _ _ Sys Site)Matched High).
- intros a Earlier;apply Chain;[now right| |].
+exact(CodeOlder a(Yd78 _ _ _ Earlier) (proj1(proj2 Earlier))).
+apply Old;pose proof(proj1(proj2 Earlier));lia.
Qed.
  Theorem YhgE input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL dispatch ->reached YaL dispatch(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(YaL,dispatch))) ->YaV ex bs tx msg fence first owns ->Yal bs tx ->w2n YG<=w2n bs ->Ya ex(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcJ target 20 a ->exists b len,owns b len/\YA b len a) ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->YaV ef bs tx msg fence first owns/\forall a,Ylg dispatch msg a ->memory ef a=memory ex a.
Proof.
intros D start Sys At Site U P Time Group Order Floor Key Fit Query Run.
destruct(YhgD input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first owns Cover D Sys At Site U P Time Group Order Floor Key Fit Query Run)as(Final&Keep&_).
exact(conj Final Keep).
Qed.
  Theorem YhgF input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)child floor account storage:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL dispatch ->reached YaL dispatch(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(YaL,dispatch))) ->YaV ex bs tx msg fence first owns ->Yal bs tx ->w2n YG<=w2n bs ->Ya ex(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcJ target 20 a ->exists b len,owns b len/\YA b len a) ->Yfp ex floor child account storage ->Ybi ex child msg ->YH child ->w2n bs<=w2n(Yq account) ->w2n bs<=w2n(Yq storage) ->(forall f,f=168 \/f=176 ->YgA dispatch(child+n2w f)%w) ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->exists top,Yfp ef top child account storage/\Ybi ef child msg.
Proof.
intros D start Sys Active LocalSite U P Time G Order Floor Key Fit Query R Links Fr LA LB Ord Run.
pose proof(reached_trans _ _ _ _ _ _ Active LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
destruct(YhgE input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first owns Cover D Sys Active LocalSite U P Time G Order Floor Key Fit Query Run)as(Gef&We).
pose proof G as(h0&o0&f0&w0&_&_&_&_&_&_&MsgEnd&First&_).
assert(Lef:Ybi ef child msg)by(exact(YdZg ex ef dispatch child msg Fr ltac:(pose proof(w2n_lt h0);lia)Ord We Links)).
destruct(Yd7I _ _ ex ef target value(reached_root _ _) (proj1 Me)Key Run)as(mark&after&result&rv&lookup&codefin&cv&Addr&Entry&Mark&After&Tail&Visit&Code&CodeAddr&Exit&Matched&_&_&Memory&_).
assert(Gm:YaV mark bs tx msg fence first owns)by(change(YaV(Yl mark)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Me).
set(row:=Build_record_table 8 20 24 32).
pose proof(YiU ex mark _ _ _ _ Entry R)as Rm;pose proof(Yoq ex mark _ _(f_equal(@memory _ _)Entry)Links)as Lm.
destruct(YdZi mark after bs pl rows n bo arr tx log builder msg fence first owns child floor account storage row target "addr" Cover Mm Gm Fr Rm Lm(or_introl eq_refl)Addr Fit Query Mark)as(Ga&La&ha&Ra).
assert(Ka:Ya after(strlit "addr")target)by(destruct(Ydi mark after None _ _ Mark)as(pc&l&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Rpair:YaV result bs tx msg fence first owns/\Ybi result child msg/\exists h,Yfp result h child account storage).
{ destruct(YyX _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&A&Fm&W&Where&Read&Final)].
- split;[change(YaV(Yl result)bs tx msg fence first owns);rewrite Hit;exact Ga|].
exact(conj(Yoq after result _ _(f_equal(@memory _ _)Hit)La)(ex_intro _ ha(YiU after result _ _ _ _ Hit Ra))).
- assert(G2:YaV m bs tx msg fence first owns)by(change(YaV(Yl m)bs tx msg fence first owns);rewrite Fm;exact Ga).
assert(M2:mapped m)by(change(mapped(Yl m));rewrite Fm;exact Ma).
destruct(YdZi m z bs pl rows n bo arr tx log builder msg fence first owns child ha account storage row target "addr" Cover M2 G2 Fr(YiU after m _ _ _ _ Fm Ra)(Yoq after m _ _(f_equal(@memory _ _)Fm)La)(or_introl eq_refl)A Fit Query W)as(G3&Lz&hz&Rz).
assert(K3:Ya z(strlit "addr")target)by(destruct(Ydi m z None _ _ W)as(pc&l&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact A).
pose proof(reached_trans _ _ _ _ _ _ LocalSite Where)as At.
destruct(YhgC input ctxt s0 k sys dispatch z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v child hz account storage D Sys Active At U P G3 Floor K3 Fit Query Rz Lz Fr LA LB Ord Read Time)as(hl&Rl&Ll).
pose proof(proj1(YhgB input ctxt s0 k sys dispatch z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v D Sys Active At U P G3 Floor K3 Fit Query Read Time))as End.
split;[change(YaV(Yl result)bs tx msg fence first owns);rewrite Final;exact End|].
exact(conj(Yoq last result _ _(f_equal(@memory _ _)Final)Ll)(ex_intro _ hl(YiU last result _ _ _ _ Final Rl))). }
destruct Rpair as(Gr&Lr&hr&Rr).
pose proof Gr as(hp&old&fresh&warm&H&Al&Hi&_&_&_&MsgTop&FirstBound&BG&_).
destruct(Memory hp Me H Hi)as(next&Hn&Span&Ts&Dom&Byte&Old).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Lookup;pose proof(reached_trans _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(YZX start lookup next M(Yab _ _ _ D)Root Hn)as An.
destruct(YmX input ctxt s0 k sys _ lookup D Sys Lookup)as(owner&BsL&Buf).
pose proof G as(h&o&f&warm0&_&_&_&_&_&_&_&_&B0&_).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(Yaj _ _(proj1 Qdh.block_pointer_after_init) (Yh guestFn_ext_code_of)ex _ lookup(proj1 Me)eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as<-.
assert(Gl:YaV lookup bs tx msg fence first owns).
{ apply(YIw result lookup bs tx msg fence first owns hp next);try assumption;now rewrite B,B0,BG. }
pose proof(YdBA result bs pl rows n bo arr tx log builder msg fence first owns Gr Cover)as Rt.
destruct(YFu result bs pl rows n bo arr tx log builder msg fence first child hr account storage Rt Rr(proj1 Lr)(proj2 Lr))as(h' &H' &_&_&R').
assert(Eq:hp=h')by(change(Yn result hp)in H;unfold Yn in H,H';rewrite H in H';now injection H');subst h'.
assert(High:forall addr,scratchStart<=w2n addr ->memory lookup addr=memory result addr)by(intros addr Above;exact(Yd7a input ctxt s0 k(Yh guestFn_ext_code_of)ex result lookup addr D(reached_trans _ _ _ _ _ _ Sys Site)Matched Above)).
pose proof(YdZQ result lookup hp child account storage R' Fr Dom Byte Old High)as Rk.
assert(Lk:Ybi lookup child msg).
{ refine(YdZg result lookup dispatch child msg Fr ltac:(pose proof(w2n_lt h0);lia)Ord _ Lr).
intros addr[(Low&End)|(Above&_)];[apply Old;lia|exact(High addr Above)]. }
destruct(YdZj lookup codefin bs pl rows n bo arr tx log builder msg fence first owns Cover cv hp child account storage(path_mapped _ _ _ _ M Root)Gl Buf(proj1 Order)(proj2 Order)Fr Rk Lk Code)as(top&Rc).
exists top;exact(conj(YiU codefin ef _ _ _ _ Exit Rc)Lef).
Qed.
  Theorem YhgG input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first child floor account storage:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL dispatch ->reached YaL dispatch YjM warmed ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(YaL,dispatch))) ->let base:=YS bs pl rows n bo arr tx log builder fence first in let owns:=Yai base key stop in YaV warmed bs tx msg fence first owns ->Yal bs tx ->w2n YG<=w2n bs ->Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->Yfp warmed floor child account storage ->Ybi warmed child msg ->YH child ->w2n bs<=w2n(Yq account) ->w2n bs<=w2n(Yq storage) ->(forall f,f=168 \/f=176 ->YgA dispatch(child+n2w f)%w) ->evaluate(YjM,warmed)=(None,fin) ->exists post last,reached YjM warmed Yo6 post/\evaluate(Yo6,post)=(None,last) /\Yl fin=Yl last/\YaV post bs tx msg fence first owns/\exists top,Yfp post top child account storage/\Ybi post child msg.
Proof.
intros D start Sys Active At U P Time base owns G Order Floor K Al Gap Rows Links Fr Fa Fb Ord Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Active At)))as Mw.
pose proof(reached_root YjM warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YBo _ _ _ _ _ _ _ _ _ Self Run)as(vs&b&ls&sh&val&ef&last&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>pose proof(YhgE input ctxt s0 k sys dispatch ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns(fun b n O=>or_introl O)D Sys Active(reached_trans _ _ _ _ _ _ At Entry)U P Time G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (YsO key stop base Al Gap)Call)as(End&Keep)end.
lazymatch type of Call with evaluate(_,?ex)=_=>destruct(YhgF input ctxt s0 k sys dispatch ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns(fun b n O=>or_introl O)child floor account storage D Sys Active(reached_trans _ _ _ _ _ _ At Entry)U P Time G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (YsO key stop base Al Gap) (YiU warmed ex _ _ _ _ eq_refl Rows)Links Fr Fa Fb Ord Call)as(top&R&L)end.
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[exact End|exists top;split;[eapply(YiU ef);[reflexivity|exact R]|exact L]]]]].
Qed.
  Theorem YhgH input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL dispatch ->reached YaL dispatch YjM warmed ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(YaL,dispatch))) ->let base:=YS bs pl rows n bo arr tx log builder fence first in let owns:=Yai base key stop in YaV warmed bs tx msg fence first owns ->Yal bs tx ->w2n YG<=w2n bs ->Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(YjM,warmed)=(None,fin) ->exists post last,reached YjM warmed Yo6 post/\evaluate(Yo6,post)=(None,last) /\Yl fin=Yl last/\YaV post bs tx msg fence first owns/\ (forall a,Ylg dispatch msg a ->memory post a=memory warmed a) /\ (forall a,YOp start bs a ->memory post a=memory warmed a).
Proof.
intros D start Sys Active At U P Time base owns G Order Floor K Al Gap Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Active At)))as Mw.
pose proof(reached_root YjM warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YBo _ _ _ _ _ _ _ _ _ Self Run)as(vs&b&ls&sh&val&ef&last&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>pose proof(YhgD input ctxt s0 k sys dispatch ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns(fun b n O=>or_introl O)D Sys Active(reached_trans _ _ _ _ _ _ At Entry)U P Time G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (YsO key stop base Al Gap)Call)as(End&Keep&Older)end.
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|exact(conj End(conj Keep Older))]]].
Qed.
  Theorem YhgI input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL dispatch ->reached YaL dispatch YjM warmed ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(YaL,dispatch))) ->let base:=YS bs pl rows n bo arr tx log builder fence first in let owns:=Yai base key stop in YaV warmed bs tx msg fence first owns ->Yal bs tx ->w2n YG<=w2n bs ->Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(YjM,warmed)=(None,fin) ->exists post last,reached YjM warmed Yo6 post/\evaluate(Yo6,post)=(None,last) /\Yl fin=Yl last/\YaV post bs tx msg fence first owns/\forall a,Ylg dispatch msg a ->memory post a=memory warmed a.
Proof.
intros D start Sys At Warm U P Time base owns G Order Floor Key Align Room Run.
destruct(YhgH input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys At Warm U P Time G Order Floor Key Align Room Run)as(post&last&Visit&Return&Frame&Ready&Keep&_).
exists post,last;exact(conj Visit(conj Return(conj Frame(conj Ready Keep)))).
Qed.
  Theorem YhgJ input ctxt s0 k sys en gate ended raised rv lower child bs pl rows n bo arr tx log builder msg fence first floor a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL en ->reached YaL en YfI gate ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(YaL,en))) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yd4 child ->Yj en child 112=Word msg ->FLOOKUP(globals gate)(strlit "ev")=Some(ValWord child) ->YH child ->Yc7 gate bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->Yfp gate floor child a b ->Ybi gate child msg ->w2n bs<=w2n(Yq a) ->w2n bs<=w2n(Yq b) ->(forall f,f=168 \/f=176 ->YgA en(child+n2w f)%w) ->evaluate(YfI,gate)=(YdK raised rv,ended) ->exists hp acc,Yfp ended hp child acc b/\Ybi ended child msg.
Proof.
intros D start Sys Entry Guard U P Time Ev0 Cells Link Ev Fr G Order Floor Rows Links Fa Fb Ord Run.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Ms(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Entry Guard)))as M.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ Ms Root)as Me.
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Tm:lower<=clock ended)by(pose proof(YaP _ _ _ _ Guard)as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Finish:forall u h acc,reached YaL en YfZ u ->evaluate(YfZ,u)=(Some(panSem.Return rv),ended) ->Yc7 u bs pl rows n bo arr tx log builder msg fence first ->Yfp u h child acc b ->Ybi u child msg ->exists hp,Yfp ended hp child acc b/\Ybi ended child msg).
{ intros u h acc At End Gu Ru Lu;exact(YdZT start en u ended lower child bs tx msg fence first base rv pl rows n bo arr log builder h acc b Ms(Yab _ _ _ D)U P Root Ev0 Cells Fr Link At Reg Gu End Tm(Ycxd _ _ _ _ _ _ _ _ _ _ _ _ _ Gu)Ru Lu Ord). }
destruct(YIm gate ended raised rv bs tx msg fence first base M G Run)as[Skip|(end_arm&key&stop&copied&last&At&Tail&Exit&Key& (Al&Gap&Obs) &Gc&Same)].
{ destruct Skip as(-> &Next&End);destruct(Finish gate floor a(reached_trans _ _ _ _ _ _ Guard Next)End G Rows Links)as(h&R&L);exists h,a;auto. }
pose proof(path_mapped _ _ _ _ M At)as Mc.
destruct(YFu gate bs pl rows n bo arr tx log builder msg fence first child floor a b(Ycxd _ _ _ _ _ _ _ _ _ _ _ _ _ G)Rows(proj1 Links)(proj2 Links))as(h&H&_&Lim&Rh).
pose proof Obs as(Ptr&GcGl&_);assert(E:h=key)by(unfold Yn in H,Ptr;rewrite H in Ptr;now injection Ptr);subst h.
pose proof G as(h&_&_&_&Ph&_&_&_&_&_&MsgEnd&Bound&_).
assert(E:h=key)by(change(Yn gate h)in Ph;unfold Yn in Ph,Ptr;rewrite Ph in Ptr;now injection Ptr);subst h.
pose proof Gc as(h&_&_&_&Hp&Ah&Hi&_).
assert(Hc:Yn copied stop)by(unfold Yn;rewrite GcGl,FLOOKUP_UPDATE;reflexivity).
assert(E:h=stop)by(change(Yn copied h)in Hp;unfold Yn in Hp,Hc;rewrite Hp in Hc;now injection Hc);subst h.
assert(Rc:Yfp copied key child a b)by(exact(YdZR gate copied key key stop child a b Rh(N.le_refl _)Fr ltac:(lia)Obs ltac:(now rewrite(proj2 Mc),(proj2 M))(Qbj.reached_byte_order _ _ _ _ At))).
pose proof(YdZS gate copied msg child key stop Links Fr ltac:(lia)ltac:(lia)Obs)as Lc.
destruct raised.
- change(end_arm=ended)in Same;subst end_arm.
pose proof(Yd6u copied last rv(proj1 Mc)Tail)as Data.
pose proof(evaluate_invariants _ _ _ _ Tail)as(Dom&_&Byte&_).
pose proof(f_equal fst Data:memory last=memory copied)as Mem.
exists key,a;exact(conj(YiU last ended _ _ _ _ Exit(child_rows_data copied last _ _ _ _ Mem Dom Byte Rc))(Yoq last ended _ _(f_equal(@memory _ _)Exit)(Yoq copied last _ _ Mem Lc))).
- change(reached YfI gate YfZ end_arm/\evaluate(YfZ,end_arm)=(Some(panSem.Return rv),ended))in Same;destruct Same as(Next&EndArm).
assert(Ec:FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child))by(rewrite GcGl,FLOOKUP_UPDATE;exact Ev).
set(tab:=Y8(memory copied)child 168).
assert(Slot:Yao copied child 168 tab)by(split;[apply(Ycm copied child 168 Mc Fr);[lia|reflexivity]|apply Ybs]).
pose proof(proj1 Lc)as Field;change(tab=Y8(memory copied)msg 152)in Field.
assert(Msg:Yj copied msg 152=Word tab)by(rewrite Field;apply Ybs).
set(owns:=Yai base key stop).
destruct(YdZV copied last child tab key bs tx msg fence first owns key stop a b Mc Fr Key Ec Slot Msg Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (YsO key stop base Al Gap)Rc(N.le_refl _)Al Hc Ah Hi ltac:(lia)Tail)as(warmed&fin&W&End&Back&Kw&Gw& (top&acc&Span&New) &Keep).
destruct(YdZW copied warmed bs tx msg fence first owns child Gc(or_introl Reg)Fr Keep Lc)as(Lw&Pc).
assert(Ea:Yq acc=Yq a)by(rewrite(proj1 New),Pc;exact(eq_sym(proj1 Rc))).
pose proof(reached_trans _ _ _ _ _ _ At W)as Path.
destruct(YhgG input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first child top acc b D Sys Entry(reached_trans _ _ _ _ _ _ Guard Path)U P Time Gw Order Floor Kw Al Gap New Lw Fr ltac:(now rewrite Ea)Fb Ord End)as(post&z&Stores&Done&Eq&Gz&t&Rz&Lz).
pose proof(reached_trans _ _ _ _ _ _ Guard(reached_trans _ _ _ _ _ _ Path Stores))as Pub.
assert(BasePost:Yc7 post bs pl rows n bo arr tx log builder msg fence first)by(exact(YBW post bs tx msg fence first owns base(fun b l O=>or_introl O)Gz)).
destruct(YdZU en post z child bs tx msg fence first base pl rows n bo arr log builder t acc b Me Ev0 Cells Fr Link Pub Reg BasePost Done(Ycxd _ _ _ _ _ _ _ _ _ _ _ _ _ BasePost)Rz Lz)as(h&Res&Lres).
pose proof(Yd6y en post z child bs tx msg fence first base Me Ev0 Cells Fr Link Pub Reg BasePost Done)as BaseZ.
assert(Fz:Yl end_arm=Yl z)by(now rewrite Exit,Back,Eq).
assert(BaseArm:Yc7 end_arm bs pl rows n bo arr tx log builder msg fence first)by(change(YaV(Yl end_arm)bs tx msg fence first base);now rewrite Fz).
destruct(Finish end_arm h acc(reached_trans _ _ _ _ _ _ Guard Next)EndArm BaseArm(YiU z end_arm _ _ _ _ Fz Res)(Yoq z end_arm _ _(f_equal(@memory _ _)Fz)Lres))as(final&Rfin&Lfin).
exists final,acc;auto.
Qed.
  Theorem YhgK input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL en ->reached YaL en YfI gate ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(YaL,en))) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yd4 child ->YH child ->Yj en child 112=Word msg ->Yc7 gate bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->YgA en(child+n2w 112)%w ->Ydq gate child msg ->evaluate(YfI,gate)=(Some(panSem.Return rv),ended) -> (Yj ended msg 136=Yj gate msg 136/\Yj ended child 112=Yj gate child 112).
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor Ord Handle Run.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(YaP _ _ _ _ At)as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached YaL en YfZ u ->evaluate(YfZ,u)=(Some(panSem.Return rv),ended) ->forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory u a).
{ intros u Visit End a Low X Y;exact(YTS start en u ended lower child msg rv a M(Yab _ _ _ D)U P Root Ev Cells Fr Link Visit Low X Y End Tm). }
pose proof G as(hp&old&fresh&warm&Hptr&Alb&Hi&_&_&F0&F1&F2&_).
assert(Size:w2n msg+176<=scratchStart)by(change(w2n Yy)with scratchStart in Hi;lia).
set(x:=(msg+n2w 136)%w);set(y:=(child+n2w 112)%w).
assert(X:w2n x=w2n msg+136)by(unfold x;rewrite Yo by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Y:w2n y=w2n child+112)by(unfold y;rewrite Yo by(pose proof(proj1 Cells);lia);reflexivity).
assert(Old:Ylg en msg x/\Ylg en msg y).
{ split;[left;unfold YA;lia|right;split;[pose proof(proj1 Fr);lia|exact Ord]]. }
assert(Away:forall a,a=x \/a=y ->a<>(child+n2w 64)%w/\a<>(child+n2w 184)%w).
{ intros a[->| ->];split;intro Bad;apply(f_equal w2n)in Bad;rewrite Yo in Bad by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
assert(Fin:forall u,reached YaL en YfZ u ->evaluate(YfZ,u)=(Some(panSem.Return rv),ended) ->memory ended x=memory u x/\memory ended y=memory u y).
{ intros u AtF End;split.
- apply(Finish u AtF End x);[lia|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad].
- exact(Yd7s en u ended child msg rv Me Ev Cells Fr Link Size Ord AtF End). }
destruct(YIm gate ended false rv bs tx msg fence first base Mg G Run)as[(_&Visit&End)|(end_arm&key&stop&copied&last&Where&Rest&Frame&K& (Al&Gap&Obs) &Gc&Exit)].
- exact(Fin gate(reached_trans _ _ _ _ _ _ At Visit)End).
- change(reached YfI gate YfZ end_arm/\evaluate(YfZ,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next&End).
destruct(Fin end_arm(reached_trans _ _ _ _ _ _ At Next)End)as(Fx&Fy).
set(owns:=Yai base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YMg gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab&Ec&Wc&Field).
assert(Slot:Yao copied child 168 tab)by(split;[exact(Ycm copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
destruct(Yd7v copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (YsO key stop base Al Gap)Rest)as(warmed&fin&Warm&Tail&Eq&Kw&Gw&Wwarm).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
destruct(YhgI input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Gw Order Floor Kw Al Gap Tail)as(post&z&Stores&Done&Back&Gz&Wcode).
pose proof(reached_trans _ _ _ _ _ _ Site Stores)as AtStores.
assert(Miss:forall i,List.In i[104;112;120;168] ->x<>(msg+n2w i)%w).
{ intros i I EqX;unfold x in EqX;apply WORD_EQ_ADD_LCANCEL in EqX;destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate EqX. }
assert(Upper:forall i,i<=192 ->x<>(child+n2w i)%w).
{ intros i I EqX;apply(f_equal w2n)in EqX;rewrite Yo in EqX by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
pose proof(delegated_result_away en child msg x(memory post x)Me Ev Cells Link Miss Upper post None z AtStores eq_refl Done Logic.I)as Dx.
pose proof(Yd7t en post z child msg Me Ev Cells Fr Link Size AtStores Done)as Dy.
destruct Obs as(Ptr&_&Wcopy);unfold Yn in Hptr,Ptr;rewrite Ptr in Hptr;injection Hptr as ->.
assert(Copy:forall a,a=x \/a=y ->memory copied a=memory gate a).
{ intros a[->| ->];apply Wcopy;[left;lia|right;change(w2n Yy)with scratchStart in Hi;pose proof(proj1 Fr);pose proof Gc as(hh&_o&_f&_w&_&_&Limit&_&_&_&_&_&_&_&_&_&_&_&Bounds);destruct(proj2 Bounds hp(w2n stop-w2n hp)(or_intror(conj eq_refl eq_refl)))as(_&_&EndKey);change(w2n Yy)with scratchStart in Limit;lia]. }
assert(Kept:forall a,a=x \/a=y ->memory end_arm a=memory gate a).
{ intros a Sel;assert(O:Ylg en msg a)by(destruct Sel as[->| ->];apply Old).
assert(Observed:YIp owns a)by(exact(proj1(message_external_region copied bs tx msg fence first owns a Gc(or_introl Reg)(YTV en msg a O)))).
change(memory(Yl end_arm)a=memory gate a);rewrite Frame,Eq,Back;change(memory z a=memory gate a).
assert(Dz:memory z a=memory post a)by(destruct Sel as[->| ->];assumption).
rewrite Dz,(Wcode a O),(Wwarm a Observed(proj1(Away a Sel))(proj2(Away a Sel)));exact(Copy a Sel). }
change(memory ended x=memory gate x/\memory ended y=memory gate y);rewrite Fx,Fy;split;apply Kept;auto.
Qed.
  Theorem YhgL input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL en ->reached YaL en YfI gate ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(YaL,en))) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yd4 child ->YH child ->Yj en child 112=Word msg ->Yc7 gate bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->List.In j[8;16;232] ->YgA en(child+n2w j)%w ->Ydq gate child msg ->evaluate(YfI,gate)=(Some(panSem.Return rv),ended) -> (Yj ended msg 136=Yj gate msg 136/\Yj ended child j=Yj gate child j).
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor J Ord Handle Run.
assert(Safe:YYU j/\ j<>64/\ j<>184)by(destruct J as[<-|[<-|[<-|[]]]];unfold YYU;cbn;intuition lia).
destruct Safe as(Safe&D64&D184);pose proof(proj1 Safe)as Max.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(YaP _ _ _ _ At)as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached YaL en YfZ u ->evaluate(YfZ,u)=(Some(panSem.Return rv),ended) ->forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory u a).
{ intros u Visit End a Low X Y;exact(YTS start en u ended lower child msg rv a M(Yab _ _ _ D)U P Root Ev Cells Fr Link Visit Low X Y End Tm). }
pose proof G as(hp&old&fresh&warm&Hptr&Alb&Hi&_&_&F0&F1&F2&_).
assert(Size:w2n msg+176<=scratchStart)by(change(w2n Yy)with scratchStart in Hi;lia).
set(x:=(msg+n2w 136)%w);set(y:=(child+n2w j)%w).
assert(X:w2n x=w2n msg+136)by(unfold x;rewrite Yo by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Y:w2n y=w2n child+j)by(unfold y;rewrite Yo by(pose proof(proj1 Cells);lia);reflexivity).
assert(Old:Ylg en msg x/\Ylg en msg y).
{ split;[left;unfold YA;lia|right;split;[pose proof(proj1 Fr);lia|exact Ord]]. }
assert(Away:forall a,a=x \/a=y ->a<>(child+n2w 64)%w/\a<>(child+n2w 184)%w).
{ intros a[->| ->];split;intro Bad;apply(f_equal w2n)in Bad;rewrite Yo in Bad by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
assert(Fin:forall u,reached YaL en YfZ u ->evaluate(YfZ,u)=(Some(panSem.Return rv),ended) ->memory ended x=memory u x/\memory ended y=memory u y).
{ intros u AtF End;split.
- apply(Finish u AtF End x);[lia|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad].
- exact(YdZI en u ended child msg rv j Me Ev Cells Fr Link Size Safe Ord AtF End). }
destruct(YIm gate ended false rv bs tx msg fence first base Mg G Run)as[(_&Visit&End)|(end_arm&key&stop&copied&last&Where&Rest&Frame&K& (Al&Gap&Obs) &Gc&Exit)].
- exact(Fin gate(reached_trans _ _ _ _ _ _ At Visit)End).
- change(reached YfI gate YfZ end_arm/\evaluate(YfZ,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next&End).
destruct(Fin end_arm(reached_trans _ _ _ _ _ _ At Next)End)as(Fx&Fy).
set(owns:=Yai base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YMg gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab&Ec&Wc&Field).
assert(Slot:Yao copied child 168 tab)by(split;[exact(Ycm copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
destruct(Yd7v copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (YsO key stop base Al Gap)Rest)as(warmed&fin&Warm&Tail&Eq&Kw&Gw&Wwarm).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
destruct(YhgI input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Gw Order Floor Kw Al Gap Tail)as(post&z&Stores&Done&Back&Gz&Wcode).
pose proof(reached_trans _ _ _ _ _ _ Site Stores)as AtStores.
assert(Miss:forall i,List.In i[104;112;120;168] ->x<>(msg+n2w i)%w).
{ intros i I EqX;unfold x in EqX;apply WORD_EQ_ADD_LCANCEL in EqX;destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate EqX. }
assert(Upper:forall i,i<=192 ->x<>(child+n2w i)%w).
{ intros i I EqX;apply(f_equal w2n)in EqX;rewrite Yo in EqX by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
pose proof(delegated_result_away en child msg x(memory post x)Me Ev Cells Link Miss Upper post None z AtStores eq_refl Done Logic.I)as Dx.
pose proof(YdZJ en post z child msg j Me Ev Cells Fr Link Size Safe AtStores Done)as Dy.
destruct Obs as(Ptr&_&Wcopy);unfold Yn in Hptr,Ptr;rewrite Ptr in Hptr;injection Hptr as ->.
assert(Copy:forall a,a=x \/a=y ->memory copied a=memory gate a).
{ intros a[->| ->];apply Wcopy;[left;lia|right;change(w2n Yy)with scratchStart in Hi;pose proof(proj1 Fr);pose proof Gc as(hh&_o&_f&_w&_&_&Limit&_&_&_&_&_&_&_&_&_&_&_&Bounds);destruct(proj2 Bounds hp(w2n stop-w2n hp)(or_intror(conj eq_refl eq_refl)))as(_&_&EndKey);change(w2n Yy)with scratchStart in Limit;lia]. }
assert(Kept:forall a,a=x \/a=y ->memory end_arm a=memory gate a).
{ intros a Sel;assert(O:Ylg en msg a)by(destruct Sel as[->| ->];apply Old).
assert(Observed:YIp owns a)by(exact(proj1(message_external_region copied bs tx msg fence first owns a Gc(or_introl Reg)(YTV en msg a O)))).
change(memory(Yl end_arm)a=memory gate a);rewrite Frame,Eq,Back;change(memory z a=memory gate a).
assert(Dz:memory z a=memory post a)by(destruct Sel as[->| ->];assumption).
rewrite Dz,(Wcode a O),(Wwarm a Observed(proj1(Away a Sel))(proj2(Away a Sel)));exact(Copy a Sel). }
change(memory ended x=memory gate x/\memory ended y=memory gate y);rewrite Fx,Fy;split;apply Kept;auto.
Qed.
  Theorem YhgM input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL en ->reached YaL en YfI gate ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(YaL,en))) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yd4 child ->YH child ->Yj en child 112=Word msg ->Yc7 gate bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->Ydq gate child msg ->evaluate(YfI,gate)=(Some(panSem.Return rv),ended) -> (Yj ended msg 168=Word(n2w 1) \/forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory gate a).
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor Handle Run.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(YaP _ _ _ _ At)as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached YaL en YfZ u ->evaluate(YfZ,u)=(Some(panSem.Return rv),ended) ->forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory u a).
{ intros u Visit End a Low X Y;exact(YTS start en u ended lower child msg rv a M(Yab _ _ _ D)U P Root Ev Cells Fr Link Visit Low X Y End Tm). }
destruct(YIm gate ended false rv bs tx msg fence first base Mg G Run)as[(_&Visit&End)|(end_arm&key&stop&copied&last&Where&Rest&Frame&K& (Al&Gap&Obs) &Gc&Exit)].
- right;apply(Finish gate(reached_trans _ _ _ _ _ _ At Visit)End).
- change(reached YfI gate YfZ end_arm/\evaluate(YfZ,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next&End).
left.
set(owns:=Yai base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YMg gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab&Ec&Wc&Field).
assert(Slot:Yao copied child 168 tab)by(split;[exact(Ycm copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
destruct(Yd6p copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (YsO key stop base Al Gap)Rest)as(warmed&fin&Warm&Tail&Eq&Kw&Gw).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
destruct(Yhg9 input ctxt s0 k sys warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ Entry Site)U P(N.le_trans _ _ _ Time(YaP _ _ _ _ Site))Gw Order Floor Kw Al Gap Tail)as(post&z&Stores&Done&Back&Gz).
pose proof(Yd7n en post z child msg Me Ev Cells Link(reached_trans _ _ _ _ _ _ Site Stores)Done)as Disabled.
assert(ArmFlag:Yj end_arm msg 168=Word(n2w 1))by(change(Yj(Yl end_arm)msg 168=Word(n2w 1));rewrite Frame,Eq,Back;exact Disabled).
pose proof G as(hp&old&fresh&warm&Ptr&Alh&Hi&_&_&_&MF&FT&_).
unfold Yj;rewrite(Finish end_arm(reached_trans _ _ _ _ _ _ At Next)End);[exact ArmFlag| | |].
+rewrite Yo by(pose proof(w2n_lt hp);lia);change(w2n Yy)with scratchStart in Hi;lia.
+intro X;apply WORD_EQ_ADD_LCANCEL in X;discriminate X.
+intro X;apply WORD_EQ_ADD_LCANCEL in X;discriminate X.
Qed.
  Theorem YhgN input ctxt s0 k sys en gate ended raised rv lower child bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL en ->reached YaL en YfI gate ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(YaL,en))) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yd4 child ->YH child ->Yj en child 112=Word msg ->Yc7 gate bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs -> (raised=false ->Ydq gate child msg) ->evaluate(YfI,gate)=(YdK raised rv,ended) ->Yc7 ended bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor Handle Run.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
destruct raised;[exact(Yd6v gate ended rv bs tx msg fence first base Mg G Run)|].
assert(Tm:lower<=clock ended)by(pose proof(YaP _ _ _ _ At)as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached YaL en YfZ u ->evaluate(YfZ,u)=(Some(panSem.Return rv),ended) ->YaV u bs tx msg fence first base ->YaV ended bs tx msg fence first base).
{ intros u Visit End Gu;exact(Yd71 start en u ended lower child bs tx msg fence first base rv M(Yab _ _ _ D)U P Root Ev Cells Fr Link Visit Reg Gu End Tm). }
destruct(YIm gate ended false rv bs tx msg fence first base Mg G Run)as[(_&Visit&End)|(end_arm&key&stop&copied&last&Where&Rest&Frame&K& (Al&Gap&Obs) &Gc&Exit)].
- apply(Finish gate(reached_trans _ _ _ _ _ _ At Visit)End G).
- change(reached YfI gate YfZ end_arm/\evaluate(YfZ,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next&End).
apply(Finish end_arm(reached_trans _ _ _ _ _ _ At Next)End).
set(owns:=Yai base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YMg gate copied child bs tx msg fence first base key stop Fr G(Handle eq_refl)Obs)as(tab&Ec&Wc&Field).
assert(Slot:Yao copied child 168 tab)by(split;[exact(Ycm copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
destruct(Yd6p copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (YsO key stop base Al Gap)Rest)as(warmed&fin&Warm&Tail&Eq&Kw&Gw).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
destruct(Yhg9 input ctxt s0 k sys warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ Entry Site)U P(N.le_trans _ _ _ Time(YaP _ _ _ _ Site))Gw Order Floor Kw Al Gap Tail)as(post&z&Stores&Done&Back&Gz).
pose proof(Yd6y en post z child bs tx msg fence first owns Me Ev Cells Fr Link(reached_trans _ _ _ _ _ _ Site Stores) (or_introl Reg)Gz Done)as Good.
change(YaV(Yl end_arm)bs tx msg fence first base);rewrite Frame,Eq,Back.
exact(YBW z bs tx msg fence first owns base(fun b l O=>or_introl O)Good).
Qed.
  Theorem YhgO input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL dispatch ->reached YaL dispatch(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(YaL,dispatch))) ->YaV ex bs tx msg fence first owns ->Yal bs tx ->w2n YG<=w2n bs ->Ya ex(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcJ target 20 a ->exists b len,owns b len/\YA b len a) ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->Ya sys(strlit "target")target ->96<=w2n target ->w2n target+24<=w2n bs ->memory ef target=memory ex target.
Proof.
intros D start Sys Active LocalSite U P Time G Order Floor Key Fit Query Run Target Low High.
pose proof(reached_trans _ _ _ _ _ _ Active LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
destruct(Yd7I _ _ ex ef target value(reached_root _ _) (proj1 Me)Key Run)as(mark&after&result&rv&lookup&codefin&cv&Addr&Entry&Mark&After&Tail&Visit&Code&CodeAddr&Exit&Matched&_&_&Memory&_).
assert(Gm:YaV mark bs tx msg fence first owns)by(change(YaV(Yl mark)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Me).
set(row:=Build_record_table 8 20 24 32).
destruct(Yd3Q mark after bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" Mm Gm(or_introl eq_refl)Addr Fit Query Mark)as(Ga&Wa).
assert(Ka:Ya after(strlit "addr")target)by(destruct(Ydi mark after None _ _ Mark)as(pc&l&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Obs:YIp owns target).
{ left;exists(n2w 88),(w2n bs+80-88);split;[apply Cover;left;left;unfold Ybz;right;right;right;right;right;auto|unfold YA;change(w2n(n2w 88:word 64))with 88;lia]. }
assert(Rpair:YaV result bs tx msg fence first owns/\memory result target=memory after target).
{ destruct(YyX _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&A&Fm&W&Where&Read&Final)].
- split;[|change(memory(Yl result)target=memory after target);now rewrite Hit].
change(YaV(Yl result)bs tx msg fence first owns);rewrite Hit;exact Ga.
- assert(G2:YaV m bs tx msg fence first owns)by(change(YaV(Yl m)bs tx msg fence first owns);rewrite Fm;exact Ga).
assert(M2:mapped m)by(change(mapped(Yl m));rewrite Fm;exact Ma).
destruct(Yd3Q m z bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" M2 G2(or_introl eq_refl)A Fit Query W)as(G3&Wz).
assert(K3:Ya z(strlit "addr")target)by(destruct(Ydi m z None _ _ W)as(pc&l&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact A).
destruct(YhgB input ctxt s0 k sys dispatch z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v D Sys Active(reached_trans _ _ _ _ _ _ LocalSite Where)U P G3 Floor K3 Fit Query Read Time)as(End&Wb).
split;[change(YaV(Yl result)bs tx msg fence first owns);rewrite Final;exact End|].
change(memory(Yl result)target=memory after target);rewrite Final;change(memory last target=memory after target).
pose proof(reached_trans _ _ _ _ _ _ Site Where)as ReadAt.
rewrite(Yhg6 input ctxt s0 k sys z last lower bs pl rows n bo arr tx log builder target v D Sys ReadAt U P(Yo9 z bs pl rows n bo arr tx log builder msg fence first owns Cover G3)Floor K3 Low ltac:(lia)Read(N.le_trans _ _ _ Time(YaP _ _ _ _(reached_trans _ _ _ _ _ _ LocalSite Where)))Target),(Wz target Obs).
change(memory(Yl m)target=memory after target);now rewrite Fm. }
destruct Rpair as(Gr&Wr).
pose proof Gr as(hp&old&fresh&warm&H&Al&Hi&_&_&_&MsgTop&FirstBound&BG&_).
destruct(Memory hp Me H Hi)as(next&Hn&Span&Ts&Dom&Byte&Old).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Lookup;pose proof(reached_trans _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(YZX start lookup next M(Yab _ _ _ D)Root Hn)as An.
destruct(YmX input ctxt s0 k sys _ lookup D Sys Lookup)as(owner&BsL&Buf).
pose proof G as(h&o&f&warm0&_&_&_&_&_&_&_&_&B0&_).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(Yaj _ _(proj1 Qdh.block_pointer_after_init) (Yh guestFn_ext_code_of)ex _ lookup(proj1 Me)eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as<-.
assert(Gl:YaV lookup bs tx msg fence first owns).
{ apply(YIw result lookup bs tx msg fence first owns hp next);try assumption;now rewrite B,B0,BG. }
change(memory(Yl ef)target=memory ex target);rewrite Exit;change(memory codefin target=memory ex target).
rewrite(YdZ2 lookup codefin bs pl rows n bo arr tx log builder cv target(path_mapped _ _ _ _ M Root) (Yo9 lookup bs pl rows n bo arr tx log builder msg fence first owns Cover Gl)Buf(proj1 Order)(proj2 Order)Code ltac:(lia)ltac:(lia)).
pose proof Gr as(h2&_o&_f&_w&H2&_&_&Bf&Tf&Mf&Mt&End&_);unfold Yn in H,H2;rewrite H in H2;injection H2 as<-.
rewrite(Old target ltac:(lia)),Wr,(Wa target Obs);change(memory(Yl mark)target=memory ex target);now rewrite Entry.
Qed.
  Theorem YhgP input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)target rv r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL dispatch ->reached YaL dispatch block_lookup_tail st ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YaV st bs tx msg fence first owns ->w2n YG<=w2n bs ->Ya st(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcJ target 20 a ->exists b len,owns b len/\YA b len a) ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(YaL,dispatch))) ->tracked st msg r ->YUC st last r.
Proof.
intros D start Sys EntryD LocalSite U P G Floor Addr Fit Query Run Time Tr.
pose proof(reached_trans _ _ _ _ _ _ EntryD LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(Yqj _ _ st last target rv LocalSite(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- intros b len x _ _;change(memory(Yl last)x=memory st x);now rewrite Eq.
- assert(MarkG:YaV en bs tx msg fence first owns)by(change(YaV(Yl en)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
assert(Te:tracked en msg r)by(change(tracked(Yl en)msg r);rewrite Entry;exact Tr).
pose proof(Yebj en fin bs tx msg fence first owns target v r Me MarkG Fit Query Key Te Mark)as K1.
destruct(Yd3S en fin bs pl rows n bo arr tx log builder msg fence first owns Cover target v Me MarkG Fit Query Key Mark)as(Fin&Kept).
pose proof(Yebp en fin bs tx msg fence first owns r MarkG(Cover _ _(or_intror(conj eq_refl eq_refl)))Te K1 Kept)as Tf.
assert(Gw:YaV before bs tx msg fence first owns)by(change(YaV(Yl before)bs tx msg fence first owns);rewrite Next;exact Fin).
assert(Tb:tracked before msg r)by(change(tracked(Yl before)msg r);rewrite Next;exact Tf).
pose proof(reached_trans _ _ _ _ _ _ EntryD AtW)as SysW;pose proof(YaP _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
pose proof(Yebn input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder msg fence first owns Cover rv r D Sys SysW U P Gw Floor Read ltac:(lia)Tb)as K2.
intros b len x Sg C;change(memory(Yl last)x=memory st x);rewrite Exit;change(memory done_ x=memory st x);rewrite(K2 b len x Sg C).
change(memory(Yl before)x=memory st x);rewrite Next;change(memory fin x=memory st x);rewrite(K1 b len x Sg C);change(memory(Yl en)x=memory st x);now rewrite Entry.
Qed.
  Theorem YhgQ input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL dispatch ->reached YaL dispatch(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(YaL,dispatch))) ->YaV ex bs tx msg fence first owns ->Yal bs tx ->w2n YG<=w2n bs ->Ya ex(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcJ target 20 a ->exists b len,owns b len/\YA b len a) ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->tracked ex msg r ->YUC ex ef r.
Proof.
intros D start Sys Active LocalSite U P Time G Order Floor Key Fit Query Run Tr.
pose proof(reached_trans _ _ _ _ _ _ Active LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
pose proof(Cover _ _(or_intror(conj eq_refl eq_refl)))as Reg.
destruct(Yd7I _ _ ex ef target value(reached_root _ _) (proj1 Me)Key Run)as(mark&after&result&rv&lookup&codefin&cv&Addr&Entry&Mark&After&Tail&Visit&Code&CodeAddr&Exit&Matched&_&_&Memory&_).
assert(Gm:YaV mark bs tx msg fence first owns)by(change(YaV(Yl mark)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Me).
assert(Tm:tracked mark msg r)by(change(tracked(Yl mark)msg r);rewrite Entry;exact Tr).
set(row:=Build_record_table 8 20 24 32).
pose proof(Yebi mark after bs tx msg fence first owns row target "addr" r Mm Gm(or_introl eq_refl)Addr Fit Query Tm Mark)as K1.
destruct(Yd3Q mark after bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" Mm Gm(or_introl eq_refl)Addr Fit Query Mark)as(Ga&Wa).
pose proof(Yebp mark after bs tx msg fence first owns r Gm Reg Tm K1 Wa)as Ta.
assert(Ka:Ya after(strlit "addr")target)by(destruct(Ydi mark after None _ _ Mark)as(pc&l&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
pose proof(path_mapped _ _ _ _ Me After)as Ma.
set(protected:=fun a=>Ylg dispatch msg a \/YOp start bs a).
assert(Obs:forall a,protected a ->YIp owns a).
{ intros a[Dispatch|Older].
- exact(proj1(message_external_region ex bs tx msg fence first owns a G(Cover _ _(or_intror(conj eq_refl eq_refl))) (YTV _ _ _ Dispatch))).
- left;exists(n2w 88),(w2n bs+80-88);split.
+apply Cover;left;left;unfold Ybz;right;right;right;right;right;auto.
+unfold YA;change(w2n(n2w 88:word 64))with 88.
pose proof(Yd78 _ _ _ Older);pose proof(proj1(proj2 Older));lia. }
assert(Rpair:YaV result bs tx msg fence first owns/\(forall a,protected a ->memory result a=memory after a) /\YUC after result r).
{ destruct(YyX _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&A&Fm&W&Where&Read&Final)].
- split;[|split;[intros a _;change(memory(Yl result)a=memory after a);now rewrite Hit|intros b len x _ _;change(memory(Yl result)x=memory after x);now rewrite Hit]].
change(YaV(Yl result)bs tx msg fence first owns);rewrite Hit;exact Ga.
- assert(G2:YaV m bs tx msg fence first owns)by(change(YaV(Yl m)bs tx msg fence first owns);rewrite Fm;exact Ga).
assert(M2:mapped m)by(change(mapped(Yl m));rewrite Fm;exact Ma).
assert(T2:tracked m msg r)by(change(tracked(Yl m)msg r);rewrite Fm;exact Ta).
pose proof(Yebi m z bs tx msg fence first owns row target "addr" r M2 G2(or_introl eq_refl)A Fit Query T2 W)as K2.
destruct(Yd3Q m z bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" M2 G2(or_introl eq_refl)A Fit Query W)as(G3&Wz).
pose proof(Yebp m z bs tx msg fence first owns r G2 Reg T2 K2 Wz)as T3.
assert(K3:Ya z(strlit "addr")target)by(destruct(Ydi m z None _ _ W)as(pc&l&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact A).
pose proof(YhgP input ctxt s0 k sys dispatch z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v r D Sys Active(reached_trans _ _ _ _ _ _ LocalSite Where)U P G3 Floor K3 Fit Query Read Time T3)as K4.
destruct(YhgA input ctxt s0 k sys dispatch z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v D Sys Active(reached_trans _ _ _ _ _ _ LocalSite Where)U P G3 Floor K3 Fit Query Read Time)as(End&Wb&Earlier).
split;[change(YaV(Yl result)bs tx msg fence first owns);rewrite Final;exact End|split].
+intros a O;change(memory(Yl result)a=memory after a);rewrite Final;change(memory last a=memory after a).
assert(Preserved:memory last a=memory z a)by(destruct O as[Legacy|Old];[exact(Wb a Legacy)|exact(Earlier a Old)]).
rewrite Preserved,(Wz a(Obs a O)).
change(memory(Yl m)a=memory after a);now rewrite Fm.
+intros b len x Sg C;change(memory(Yl result)x=memory after x);rewrite Final;change(memory last x=memory after x).
rewrite(K4 b len x Sg C),(K2 b len x Sg C);change(memory(Yl m)x=memory after x);now rewrite Fm. }
destruct Rpair as(Gr&Wr&K5).
assert(Tr5:tracked result msg r).
{ apply(Yebg after result msg r Ta K5(proj1(Yebh _ _ _ _ _ _ _ Ga)));intros a C;apply Wr;left;left;exact C. }
pose proof Gr as(hp&old&fresh&warm&H&Al&Hi&BsFit&TxFit&MsgBase&MsgTop&FirstBound&BG&_).
destruct(Memory hp Me H Hi)as(next&Hn&Span&Ts&Dom&Byte&Old).
assert(K6:YUC result lookup r).
{ apply(Yebo result lookup bs tx msg fence first owns r Gr Tr5);intros h Hh x Lx.
unfold Yn in H,Hh;rewrite H in Hh;injection Hh as<-;exact(Old x Lx). }
assert(Tl:tracked lookup msg r).
{ apply(Yebg result lookup msg r Tr5 K6(proj1(Yebh _ _ _ _ _ _ _ Gr)));intros a C;unfold YA in C;exact(Old a ltac:(lia)). }
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Lookup;pose proof(reached_trans _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(YZX start lookup next M(Yab _ _ _ D)Root Hn)as An.
destruct(YmX input ctxt s0 k sys _ lookup D Sys Lookup)as(owner&BsL&Buf).
pose proof G as(h&o&f&warm0&_&_&_&_&_&_&_&_&B0&_).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(Yaj _ _(proj1 Qdh.block_pointer_after_init) (Yh guestFn_ext_code_of)ex _ lookup(proj1 Me)eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as<-.
assert(Gl:YaV lookup bs tx msg fence first owns).
{ apply(YIw result lookup bs tx msg fence first owns hp next);try assumption;now rewrite B,B0,BG. }
pose proof(Yebl lookup codefin bs pl rows n bo arr tx log builder msg fence first owns Cover cv r(path_mapped _ _ _ _ M Root)Gl Buf(proj1 Order)(proj2 Order)Tl Code)as K7.
intros b len x Sg C;change(memory(Yl ef)x=memory ex x);rewrite Exit;change(memory codefin x=memory ex x).
rewrite(K7 b len x Sg C),(K6 b len x Sg C),(K5 b len x Sg C),(K1 b len x Sg C);change(memory(Yl mark)x=memory ex x);now rewrite Entry.
Qed.
Section SelectedAccessTableLt.
Variable selected:N.
Hypothesis selected_access:selected=152 \/selected=160.
  Theorem YhgR input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL dispatch ->reached YaL dispatch YjM warmed ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(YaL,dispatch))) ->let base:=YS bs pl rows n bo arr tx log builder fence first in let owns:=Yai base key stop in YaV warmed bs tx msg fence first owns ->Yal bs tx ->w2n YG<=w2n bs ->Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(YjM,warmed)=(None,fin) ->tracked warmed msg r ->exists post last,reached YjM warmed Yo6 post/\evaluate(Yo6,post)=(None,last) /\Yl fin=Yl last/\ YaV post bs tx msg fence first owns/\YUC warmed post r/\Yj post msg selected=Yj warmed msg selected/\ (forall low,YaK low(globals warmed) ->YaK low(globals post)) /\be post=be warmed.
Proof.
intros D start Sys Active Local U P Time base owns G Order Floor K Al Gap Run Tr.
pose proof(reached_trans _ _ _ _ _ _ Active Local)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Mw.
pose proof(Yebh warmed bs tx msg fence first owns G)as(MF&_).
pose proof(reached_root YjM warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YBo _ _ _ _ _ _ _ _ _ Self Run)as(vs&b&ls&sh&val&ef&last&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>pose proof(YhgQ input ctxt s0 k sys dispatch ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns(fun b n O=>or_introl O)r D Sys Active(reached_trans _ _ _ _ _ _ Local Entry)U P Time G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (YsO key stop base Al Gap)Call Tr)as Ks;destruct(YhgD input ctxt s0 k sys dispatch ex ef key val lower bs pl rows n bo arr tx log builder msg fence first owns(fun b n O=>or_introl O)D Sys Active(reached_trans _ _ _ _ _ _ Local Entry)U P Time G Order Floor eq_refl ltac:(pose proof(w2n_lt stop);lia) (YsO key stop base Al Gap)Call)as(Ge&Wd&_);assert(Floor':forall low,YaK low(globals ex) ->YaK low(globals ef))by(intros low L;exact(YhV _ ex ef low val(proj1 Mw)Yec9 YecA YyP L Call))end.
pose proof(evaluate_invariants _ _ _ _ Call)as(_&_&Byte&_).
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[exact Ge|split;[exact Ks|split;[|split;[exact Floor'|exact Byte]]]]]]].
unfold Yj;apply Wd;left;unfold YA;rewrite YebY by lia;lia.
Qed.
  Theorem YhgS input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first(h:word 64)r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL en ->reached YaL en YfI gate ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(YaL,en))) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yd4 child ->YH child ->Yj en child 112=Word msg ->Yc7 gate bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->Ydq gate child msg ->evaluate(YfI,gate)=(YdK false rv,ended) ->YaR gate h r ->Yj gate msg selected=Word(Yq r) ->(forall hp,Yn gate hp ->w2n h<=w2n hp) ->(selected=152 ->Yav r<=24) ->exists top r',YaR ended top r' /\Yq r'=Yq r/\Yav r'=Yav r/\ Yj ended msg selected=Word(Yq r) /\forall hp,Yn ended hp ->w2n top<=w2n hp.
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor Handle Run Trg Wg Hg Bytes.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(YaP _ _ _ _ At)as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u top r',reached YaL en YfZ u ->evaluate(YfZ,u)=(Some(panSem.Return rv),ended) ->YaV u bs tx msg fence first base ->YaR u top r' ->Yq r'=Yq r ->Yav r'=Yav r ->Yj u msg selected=Word(Yq r) ->(forall hp,Yn u hp ->w2n top<=w2n hp) ->exists top r',YaR ended top r' /\Yq r'=Yq r/\Yav r'=Yav r/\ Yj ended msg selected=Word(Yq r) /\forall hp,Yn ended hp ->w2n top<=w2n hp).
{ intros u top r' Visit End Gu Tu E1 E2 Wu Hu.
assert(Tk:tracked u msg r')by(apply((Yec1 selected selected_access)u top r' msg Tu);rewrite E1;exact Wu).
destruct((Yec6 selected selected_access)start en u ended lower child bs tx msg fence first base rv r' M(Yab _ _ _ D)U P Root Ev Cells Fr Link Visit Reg Gu End Tm Tk)as(Ks&W152&Hp&Be).
pose proof(path_mapped _ _ _ _ Me Visit)as Mu;pose proof(YI _ _ _ _ End Mu)as Mend.
assert(Dom:memaddrs ended=memaddrs u)by(rewrite(proj2 Mend),(proj2 Mu);reflexivity).
exists top,r';split;[exact(YeM u ended top r' Tu Dom Be Ks)|split;[exact E1|split;[exact E2|split]]].
- rewrite W152;exact Wu.
- intros hp H;apply Hu;unfold Yn in*;rewrite<-Hp;exact H. }
destruct(YIm gate ended false rv bs tx msg fence first base Mg G Run)as[(_&Visit&End)|(end_arm&key&stop&copied&last&Where&Rest&Frame&K& (Al&Gap&Obs) &Gc&Exit)].
- exact(Finish gate h r(reached_trans _ _ _ _ _ _ At Visit)End G Trg eq_refl eq_refl Wg Hg).
- change(reached YfI gate YfZ end_arm/\evaluate(YfZ,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next&End).
set(owns:=Yai base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
pose proof Obs as(Hkey&Gcop&Around).
destruct(YMg gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab&Ec&Wc&Field).
assert(Slot:Yao copied child 168 tab)by(split;[exact(Ycm copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
pose proof(Hg key Hkey)as Hk.
pose proof G as(hg&o&f&w&Hgp&Alg&Lg&BsFit&TxFit&Fence&Top&First&_).
unfold Yn in Hkey,Hgp;rewrite Hkey in Hgp;injection Hgp as<-.
pose proof(Yebh gate bs tx msg fence first base G)as(MF&_).
assert(Dc:memaddrs copied=memaddrs gate)by(rewrite(proj2 Mc),(proj2 Mg);reflexivity).
pose proof(YHk _ _ _ _ Where)as Bc.
assert(Trc:YaR copied h r).
{ apply(YeM gate copied h r Trg Dc Bc);intros b len c Sg C;apply Around;left.
pose proof(Yjf gate h r b len Trg Sg);unfold YA in C;lia. }
assert(Wc2:Yj copied msg selected=Word(Yq r)).
{ unfold Yj;rewrite Around;[exact Wg|left;rewrite YebY by lia;lia]. }
destruct((Yec8 selected selected_access)copied last child tab key stop bs tx msg fence first owns h r Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (YsO key stop base Al Gap) (or_intror(conj eq_refl eq_refl))Al Gap Trc Wc2 Hk Bytes Rest)as(warmed&fin&Warm&Tail&Eq&Kw&Gw&top&r1&Tr1&E1&E2&W1&H1).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
assert(Tw:tracked warmed msg r1)by(apply((Yec1 selected selected_access)warmed top r1 msg Tr1);rewrite E1;exact W1).
destruct(YhgR input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first r1 D Sys Entry Site U P Time Gw Order Floor Kw Al Gap Tail Tw)as(post&z&Stores&Done&Back&Gz&Kz&Wz&Hz&Bz).
pose proof(path_mapped _ _ _ _ Me Site)as Mw;pose proof(path_mapped _ _ _ _ Mw Stores)as Mp;pose proof(YI _ _ _ _ Done Mp)as Mz.
assert(Trp:YaR post top r1)by(apply(YeM warmed post top r1 Tr1 ltac:(rewrite(proj2 Mp),(proj2 Mw);reflexivity)Bz Kz)).
assert(Wp:Yj post msg selected=Word(Yq r))by(rewrite Wz;exact W1).
assert(Hp:forall hp,Yn post hp ->w2n top<=w2n hp).
{ pose proof Gw as(hw&_&_&_&Hw&_&Lw&_).
destruct(Hz(w2n top)(ex_intro _ hw(conj Hw(conj(H1 hw Hw)Lw))))as(hp' &Hp' &Lo&_).
intros hp Hh;unfold Yn in Hh;rewrite Hh in Hp';injection Hp' as<-;exact Lo. }
assert(Tp:tracked post msg r1)by(apply((Yec1 selected selected_access)post top r1 msg Trp);rewrite E1;exact Wp).
destruct((Yec5 selected selected_access)en post z child bs tx msg fence first owns r1 Me Ev Cells Fr Link(reached_trans _ _ _ _ _ _ Site Stores) (or_introl Reg)Gz Done Tp)as(Kr&Wr&Hr&Br).
assert(Trz:YaR z top r1)by(apply(YeM post z top r1 Trp ltac:(rewrite(proj2 Mz),(proj2 Mp);reflexivity)Br Kr)).
assert(Wz2:Yj z msg selected=Word(Yq r))by(rewrite Wr;exact Wp).
assert(Hz2:forall hp,Yn z hp ->w2n top<=w2n hp)by(intros hp Hh;apply Hp;unfold Yn in*;rewrite<-Hr;exact Hh).
pose proof(Yd6y en post z child bs tx msg fence first owns Me Ev Cells Fr Link(reached_trans _ _ _ _ _ _ Site Stores) (or_introl Reg)Gz Done)as Good.
assert(Ge:YaV end_arm bs tx msg fence first base).
{ change(YaV(Yl end_arm)bs tx msg fence first base);rewrite Frame,Eq,Back.
exact(YBW z bs tx msg fence first owns base(fun b l O=>or_introl O)Good). }
assert(SF:Yl end_arm=Yl z)by(rewrite Frame,Eq,Back;reflexivity).
assert(Tre:YaR end_arm top r1).
{ apply(YeM z end_arm top r1 Trz);[exact(f_equal memaddrs SF)|exact(f_equal be SF)|intros b len c _ _;exact(f_equal(fun q=>memory q c)SF)]. }
assert(We:Yj end_arm msg selected=Word(Yq r))by(change(Yj(Yl end_arm)msg selected=Word(Yq r));rewrite Frame,Eq,Back;exact Wz2).
assert(He:forall hp,Yn end_arm hp ->w2n top<=w2n hp)by(intros hp;change(Yn(Yl end_arm)hp ->w2n top<=w2n hp);rewrite Frame,Eq,Back;exact(Hz2 hp)).
exact(Finish end_arm top r1(reached_trans _ _ _ _ _ _ At Next)End Ge Tre E1 E2 We He).
Qed.
  Theorem YhgT input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first(h:word 64)r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(YaL,en))) ->Yd4 child ->YH child ->Yao en child 112 msg ->Ydq en child msg ->Ygk en msg bs ->Yc7 en bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->YgA en(child+n2w 168)%w ->evaluate(YaL,en)=(YdK false rv,ended) ->YaR en h r ->Yj en msg selected=Word(Yq r) ->Yn en h ->(selected=152 ->Yav r<=24) ->exists top r',YaR ended top r' /\Yq r'=Yq r/\Yav r'=Yav r/\ Yj ended msg selected=Word(Yq r) /\forall hp,Yn ended hp ->w2n top<=w2n hp.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs G Order Floor Ord Run Tr W Hen Bytes.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Entry))as Me.
destruct(YFg false _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YFI en msg bs Inputs)Run)as(site&last&target&Visit&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_);rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YHn),site)=(YdK false rv,last))in Eval.
destruct(YFJ false YaL en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yin(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:Yc7 ex bs pl rows n bo arr tx log builder msg fence first)by(change(Yc7(Yl ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp&old&fresh&warm&Hp0&_&Hlim&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,YcJ ptr 20 a ->exists b len,base b len/\YA b len a).
{ intros a Owned;destruct(Yyk bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b&len&Cover&Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
assert(SFx:Yl ex=Yl en)by(rewrite Frame,Eq;reflexivity).
assert(Trx:YaR ex h r).
{ apply(YeM en ex h r Tr);[exact(f_equal memaddrs SFx)|exact(f_equal be SFx)|intros b len c _ _;exact(f_equal(fun q=>memory q c)SFx)]. }
assert(Tx:tracked ex msg r)by(apply((Yec1 selected selected_access)ex h r msg Trx);change(Yj(Yl ex)msg selected=Word(Yq r));rewrite SFx;exact W).
pose proof(YhgQ input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)r D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call Tx)as Ks.
destruct(YhgE input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Wrd).
pose proof(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
assert(Trf:YaR ef h r)by exact(YeM ex ef h r Trx Dom Byte Ks).
assert(Hx:YaK(w2n h)(globals ex)).
{ change(YaK(w2n h)(globals(Yl ex)));rewrite SFx;exists h;split;[exact Hen|].
unfold Yn in Hen,Hp0;rewrite Hen in Hp0;injection Hp0 as<-;lia. }
pose proof(path_mapped _ _ _ _ Me AtEx)as Mx.
pose proof(YhV _ ex ef(w2n h)val(proj1 Mx)Yec9 YecA YyP Hx Call)as Hf.
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaL en YfI gate/\Yl gate=Yl post/\evaluate(YfI,gate)=(YdK false rv,z) /\Yl end_post=Yl z).
{ destruct(YK1 _ _ _ _ msg rv(YJ _ _(proj1 Me)_ _ Post)Post Mp Tail)as(gate&z&A&_&B&R&Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate&z&Site&Gp&R&Z).
assert(SFg:Yl gate=Yl ef)by(rewrite Gp,FramePost;reflexivity).
assert(Gg:Yc7 gate bs pl rows n bo arr tx log builder msg fence first)by(change(Yc7(Yl gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,Ylg en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yl gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Wrd a Where);change(memory(Yl ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:Ydq gate child msg).
{ exists tab;split;[rewrite(proj2(Yaj _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Site));exact Ev|split];unfold Yj;rewrite Obs;try assumption.
- right;split;[rewrite Yo by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
assert(Trg:YaR gate h r).
{ apply(YeM ef gate h r Trf);[exact(f_equal memaddrs SFg)|exact(f_equal be SFg)|intros b len c _ _;exact(f_equal(fun q=>memory q c)SFg)]. }
assert(Wg:Yj gate msg selected=Word(Yq r)).
{ unfold Yj;rewrite Obs;[exact W|left;unfold YA;rewrite YebY by(pose proof(w2n_lt first);lia);lia]. }
assert(Hg:forall hq,Yn gate hq ->w2n h<=w2n hq).
{ intros hq Hq;change(Yn(Yl gate)hq)in Hq;rewrite SFg in Hq;change(Yn ef hq)in Hq.
destruct Hf as(hq' &Hq' &Lo&_);unfold Yn in Hq;rewrite Hq in Hq';injection Hq' as<-;exact Lo. }
destruct(YhgS input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first h r D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor Handle R Trg Wg Hg Bytes)as(top&r' &Trz&E1&E2&Wz&Hz).
assert(SFe:Yl ended=Yl z)by(rewrite Final,Exit,Z;reflexivity).
exists top,r';split;[|split;[exact E1|split;[exact E2|split]]].
- apply(YeM z ended top r' Trz);[exact(f_equal memaddrs SFe)|exact(f_equal be SFe)|intros b len c _ _;exact(f_equal(fun q=>memory q c)SFe)].
- change(Yj(Yl ended)msg selected=Word(Yq r));rewrite SFe;exact Wz.
- intros hq Hq;change(Yn(Yl ended)hq)in Hq;rewrite SFe in Hq;exact(Hz hq Hq).
Qed.
End SelectedAccessTableLt.
  Theorem YhgU input ctxt s0 k sys en ended raised rv lower child bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(YaL,en))) ->Yd4 child ->YH child ->Yao en child 112 msg ->Ydq en child msg ->Ygk en msg bs ->Yc7 en bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->(forall f,f=168 \/f=176 ->YgA en(child+n2w f)%w) ->forall floor a b,Yfp en floor child a b ->Ybi en child msg ->w2n bs<=w2n(Yq a) ->w2n bs<=w2n(Yq b) ->evaluate(YaL,en)=(YdK raised rv,ended) ->exists gate z hp,reached YaL en YfI gate/\evaluate(YfI,gate)=(YdK raised rv,z) /\Yl ended=Yl z/\Yc7 gate bs pl rows n bo arr tx log builder msg fence first/\Yfp gate hp child a b/\Ybi gate child msg.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs G Order Floor Ord low a b Rows Links LA LB Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Entry))as Me.
destruct(YFg raised _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YFI en msg bs Inputs)Run)as(site&last&target&Visit&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_);rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YHn),site)=(YdK raised rv,last))in Eval.
destruct(YFJ raised YaL en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yin(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:Yc7 ex bs pl rows n bo arr tx log builder msg fence first)by(change(Yc7(Yl ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,YcJ ptr 20 a ->exists b len,base b len/\YA b len a).
{ intros cell Owned;destruct(Yyk bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit cell Owned)as(base0&len&Cover&Cell);exists base0,len;exact(conj(or_introl Cover)Cell). }
destruct(YhgE input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Word).
assert(R0:Yfp ex low child a b)by(apply(YiU en ex);[now rewrite Frame,Eq|exact Rows]).
assert(L0:Ybi ex child msg)by(apply(Yoq en ex);[change(memory(Yl ex)=memory en);rewrite Frame,Eq;reflexivity|exact Links]).
destruct(YhgF input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)child low a b D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q R0 L0 Fr LA LB Ord Call)as(hp0&Re&Le).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaL en YfI gate/\Yl gate=Yl post/\evaluate(YfI,gate)=(YdK raised rv,z) /\Yl end_post=Yl z).
{ assert(Both:exists gate z,reached YaL en YfI gate/\Ya gate(strlit "msg")msg/\Yl gate=Yl post/\evaluate(YfI,gate)=(YdK raised rv,z) /\Yl end_post=Yl z).
{ destruct raised;[exact(Yd6K _ _ _ _ msg rv(YJ _ _(proj1 Me)_ _ Post)Post Mp Tail)|exact(YK1 _ _ _ _ msg rv(YJ _ _(proj1 Me)_ _ Post)Post Mp Tail)]. }
destruct Both as(gate&z&A&_&B&R&Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate&z&Site&Gp&R&Z).
assert(Gg:Yc7 gate bs pl rows n bo arr tx log builder msg fence first)by(change(Yc7(Yl gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
exists gate,z,hp0;split;[exact Site|split;[exact R|split;[now rewrite Final,Exit,Z|split;[exact Gg|]]]].
assert(Eg:Yl gate=Yl ef)by(now rewrite Gp,FramePost).
exact(conj(YiU ef gate _ _ _ _ Eg Re)(Yoq ef gate _ _(f_equal(@memory _ _)Eg)Le)).
Qed.
  Theorem YhgV input ctxt s0 k sys en ended raised rv lower child bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(YaL,en))) ->Yd4 child ->YH child ->Yao en child 112 msg ->Ydq en child msg ->Ygk en msg bs ->Yc7 en bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->YgA en(child+n2w 168)%w ->evaluate(YaL,en)=(YdK raised rv,ended) ->Yc7 ended bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs G Order Floor Ord Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Entry))as Me.
destruct(YFg raised _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YFI en msg bs Inputs)Run)as(site&last&target&Visit&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_);rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YHn),site)=(YdK raised rv,last))in Eval.
destruct(YFJ raised YaL en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yin(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:Yc7 ex bs pl rows n bo arr tx log builder msg fence first)by(change(Yc7(Yl ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,YcJ ptr 20 a ->exists b len,base b len/\YA b len a).
{ intros a Owned;destruct(Yyk bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b&len&Cover&Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(YhgE input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Word).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaL en YfI gate/\Yl gate=Yl post/\evaluate(YfI,gate)=(YdK raised rv,z) /\Yl end_post=Yl z).
{ assert(Both:exists gate z,reached YaL en YfI gate/\Ya gate(strlit "msg")msg/\Yl gate=Yl post/\evaluate(YfI,gate)=(YdK raised rv,z) /\Yl end_post=Yl z).
{ destruct raised;[exact(Yd6K _ _ _ _ msg rv(YJ _ _(proj1 Me)_ _ Post)Post Mp Tail)|exact(YK1 _ _ _ _ msg rv(YJ _ _(proj1 Me)_ _ Post)Post Mp Tail)]. }
destruct Both as(gate&z&A&_&B&R&Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate&z&Site&Gp&R&Z).
assert(Gg:Yc7 gate bs pl rows n bo arr tx log builder msg fence first)by(change(Yc7(Yl gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,Ylg en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yl gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(Yl ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:Ydq gate child msg).
{ exists tab;split;[rewrite(proj2(Yaj _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Site));exact Ev|split];unfold Yj;rewrite Obs;try assumption.
- right;split;[rewrite Yo by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
pose proof(YhgN input ctxt s0 k sys en gate z raised rv lower child bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor(fun _=>Handle)R)as End.
change(Yc7(Yl ended)bs pl rows n bo arr tx log builder msg fence first);now rewrite Final,Exit,Z.
Qed.
  Theorem YhgW input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(YaL,en))) ->Yd4 child ->YH child ->Yao en child 112 msg ->Ydq en child msg ->Ygk en msg bs ->Yc7 en bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->YgA en(child+n2w 168)%w ->List.In j[8;16;232] ->YgA en(child+n2w j)%w ->evaluate(YaL,en)=(YdK false rv,ended) ->Yj ended child j=Yj en child j.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs G Order Floor Ord J OrdLink Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Entry))as Me.
destruct(YFg false _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YFI en msg bs Inputs)Run)as(site&last&target&Visit&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_);rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YHn),site)=(YdK false rv,last))in Eval.
destruct(YFJ false YaL en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yin(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:Yc7 ex bs pl rows n bo arr tx log builder msg fence first)by(change(Yc7(Yl ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,YcJ ptr 20 a ->exists b len,base b len/\YA b len a).
{ intros a Owned;destruct(Yyk bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b&len&Cover&Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(YhgE input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Word).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaL en YfI gate/\Yl gate=Yl post/\evaluate(YfI,gate)=(YdK false rv,z) /\Yl end_post=Yl z).
{ assert(Both:exists gate z,reached YaL en YfI gate/\Ya gate(strlit "msg")msg/\Yl gate=Yl post/\evaluate(YfI,gate)=(YdK false rv,z) /\Yl end_post=Yl z).
{ exact(YK1 _ _ _ _ msg rv(YJ _ _(proj1 Me)_ _ Post)Post Mp Tail). }
destruct Both as(gate&z&A&_&B&R&Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate&z&Site&Gp&R&Z).
assert(Gg:Yc7 gate bs pl rows n bo arr tx log builder msg fence first)by(change(Yc7(Yl gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,Ylg en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yl gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(Yl ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:Ydq gate child msg).
{ exists tab;split;[rewrite(proj2(Yaj _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Site));exact Ev|split];unfold Yj;rewrite Obs;try assumption.
- right;split;[rewrite Yo by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct(YhgL input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first j D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor J OrdLink Handle R)as(_&Held).
change(Yj(Yl ended)child j=Yj en child j);rewrite Final,Exit,Z;change(Yj z child j=Yj en child j).
rewrite Held;unfold Yj;apply Obs;right;split;[assert(j<=232)by(destruct J as[<-|[<-|[<-|[]]]];lia);rewrite Yo by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact OrdLink].
Qed.
  Theorem YhgX input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first operand:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(YaL,en))) ->Yd4 child ->YH child ->Yao en child 112 msg ->Ydq en child msg ->Ygk en msg bs ->Yc7 en bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->YgA en(child+n2w 168)%w ->YgA en(child+n2w 112)%w ->evaluate(YaL,en)=(YdK false rv,ended) ->Ya sys(strlit "target")operand ->Yj en msg 104=panSem.Word operand ->Yj ended msg 168=panSem.Word(n2w 1) \/memory ended operand=memory en operand.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs G Order Floor Ord OrdLink Run Targ Op.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Entry))as Me.
destruct(YFg false _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YFI en msg bs Inputs)Run)as(site&last&target&Visit&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_&Field104&_);rewrite Field104 in Op;injection Op as<-;rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YHn),site)=(YdK false rv,last))in Eval.
destruct(YFJ false YaL en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yin(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:Yc7 ex bs pl rows n bo arr tx log builder msg fence first)by(change(Yc7(Yl ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,YcJ ptr 20 a ->exists b len,base b len/\YA b len a).
{ intros a Owned;destruct(Yyk bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b&len&Cover&Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(YhgE input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Word).
pose proof(YhgO input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call Targ ltac:(unfold sourceBase in Low;lia)High)as Hold.
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaL en YfI gate/\Yl gate=Yl post/\evaluate(YfI,gate)=(YdK false rv,z) /\Yl end_post=Yl z).
{ assert(Both:exists gate z,reached YaL en YfI gate/\Ya gate(strlit "msg")msg/\Yl gate=Yl post/\evaluate(YfI,gate)=(YdK false rv,z) /\Yl end_post=Yl z).
{ exact(YK1 _ _ _ _ msg rv(YJ _ _(proj1 Me)_ _ Post)Post Mp Tail). }
destruct Both as(gate&z&A&_&B&R&Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate&z&Site&Gp&R&Z).
assert(Gg:Yc7 gate bs pl rows n bo arr tx log builder msg fence first)by(change(Yc7(Yl gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,Ylg en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yl gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(Yl ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:Ydq gate child msg).
{ exists tab;split;[rewrite(proj2(Yaj _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Site));exact Ev|split];unfold Yj;rewrite Obs;try assumption.
- right;split;[rewrite Yo by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct(YhgM input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor Handle R)as[Disabled|Same].
all:change(Yj(Yl ended)msg 168=panSem.Word(n2w 1) \/memory(Yl ended)ptr=memory en ptr);rewrite Final,Exit,Z.
- left;exact Disabled.
- right;change(memory z ptr=memory en ptr);rewrite Same.
+change(memory(Yl gate)ptr=memory en ptr);rewrite Gp,FramePost;change(memory ef ptr=memory en ptr);rewrite Hold;change(memory(Yl ex)ptr=memory en ptr);now rewrite Frame,Eq.
+pose proof G as(hp0&o&f&w&_&_&Hi&Bf0&Tf0&Mf0&Top0&Hf&_);change(w2n Yy)with scratchStart in Hi;lia.
+intro E;pose proof(f_equal(@w2n 64)E)as V;rewrite Yo in V by(pose proof(w2n_lt hp);lia);lia.
+intro E;pose proof(f_equal(@w2n 64)E)as V;rewrite Yo in V by(pose proof(w2n_lt hp);lia);lia.
Qed.
  Theorem YhgY input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(YaL,en))) ->Yd4 child ->YH child ->Yao en child 112 msg ->Ydq en child msg ->Ygk en msg bs ->Yc7 en bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->YgA en(child+n2w 168)%w ->YgA en(child+n2w 112)%w ->evaluate(YaL,en)=(YdK false rv,ended) ->Yj ended child 112=panSem.Word msg/\Yj ended msg 136=Yj en msg 136/\(Yj ended msg 168=panSem.Word(n2w 1) \/Yj ended msg 104=Yj en msg 104).
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs G Order Floor Ord OrdLink Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Entry))as Me.
destruct(YFg false _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YFI en msg bs Inputs)Run)as(site&last&target&Visit&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_);rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YHn),site)=(YdK false rv,last))in Eval.
destruct(YFJ false YaL en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yin(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:Yc7 ex bs pl rows n bo arr tx log builder msg fence first)by(change(Yc7(Yl ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,YcJ ptr 20 a ->exists b len,base b len/\YA b len a).
{ intros a Owned;destruct(Yyk bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b&len&Cover&Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(YhgE input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Word).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaL en YfI gate/\Yl gate=Yl post/\evaluate(YfI,gate)=(YdK false rv,z) /\Yl end_post=Yl z).
{ assert(Both:exists gate z,reached YaL en YfI gate/\Ya gate(strlit "msg")msg/\Yl gate=Yl post/\evaluate(YfI,gate)=(YdK false rv,z) /\Yl end_post=Yl z).
{ exact(YK1 _ _ _ _ msg rv(YJ _ _(proj1 Me)_ _ Post)Post Mp Tail). }
destruct Both as(gate&z&A&_&B&R&Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate&z&Site&Gp&R&Z).
assert(Gg:Yc7 gate bs pl rows n bo arr tx log builder msg fence first)by(change(Yc7(Yl gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,Ylg en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yl gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(Yl ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:Ydq gate child msg).
{ exists tab;split;[rewrite(proj2(Yaj _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Site));exact Ev|split];unfold Yj;rewrite Obs;try assumption.
- right;split;[rewrite Yo by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct(YhgK input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor OrdLink Handle R)as(Flag&Child).
destruct(YhgM input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor Handle R)as[Disabled|Same].
all:change(Yj(Yl ended)child 112=panSem.Word msg/\Yj(Yl ended)msg 136=Yj en msg 136/\(Yj(Yl ended)msg 168=panSem.Word(n2w 1) \/Yj(Yl ended)msg 104=Yj en msg 104));rewrite Final,Exit,Z;change(Yj z child 112=panSem.Word msg/\Yj z msg 136=Yj en msg 136/\(Yj z msg 168=panSem.Word(n2w 1) \/Yj z msg 104=Yj en msg 104)).
all:rewrite Child,Flag;split;[unfold Yj;rewrite Obs;[exact(proj2 Link)|right;split;[rewrite Yo by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact OrdLink]]|split;[unfold Yj;apply Obs;left;unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia|]].
- left;exact Disabled.
- right;pose proof G as(h&_o&_f&_w&_&_&Hi&_&_&_&Room&Top' &_).
unfold Yj;rewrite Same;[apply Obs;left;unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia| | |].
+rewrite Yo by(pose proof(w2n_lt hp);lia);change(w2n Yy)with scratchStart in Hi;lia.
+intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad.
+intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad.
Qed.
End QcCp.
Module QcCq.
Import QDf Qbs QaC QaI Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qag Qc4 QU ProtectedGlobal.
Import Parameters.
Import QG QQ QY Qgj QaX Qae Qad.
Import SourceSemantics.
Import Qac Qah QaT QaK.
Import lemmas.
Import Qaw QZ Qan QgU QbX Qab Qau Qfq Qa7.
Import alignment.
Import QbJ Qr3 QmW Qfp Qfx QxD Qdj Qhk Qbn QlZ QAL Qcc Qkk Qa9 QhF Qbj Qa2.
Import extra.
Import option.
Import Qap QaA QbY Qao QaP Qat QtL.
Import SiteTracker.
Import asm.
Import list.
Import alist.
Import QcK QcI Qfj Q6O.
Import QcP.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Import QQ QY Qgj QaX Qad Qah QaT QaK QG Qaw QZ QU Qan Qag QbX Qa7 QAL QxD QhF Qa2 Qac.
Import Qcl.
Import Qap QaA Qazr Qef Qaij Qat Qai5.
Import Qae QEj Qaa Qi5 Qb1 Qbj QIv Qxm QaC Qh8 Qyj.
Import Qkk.
Import Qau Qha QC7 Qa9 Qhk Qbn QlZ Qcc Qao Qof QUp QaP Qhi Qeg Qhl Qj0 QBb QaI Qfp.
Import QmW FrameIterationWork Qfx Qdj.
Import QTO Qf1 QbJ QqB Qbb.
Import ffi.
Import QyQ Qer Qap Qvv Qa6 Qa3 Qa5 Qa2 QhK Qdu.
Import QFK Qxe QWs QaMx.
Import QcI Qfj QDf Qcl QEj Qkk Qi5 Qb1 Qxm.
Import Q6O QcCp QbO.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Theorem YhgZ selected(Off:selected=152 \/selected=160)input ctxt s0 k sys s t1 lower child msg te bs pl rows n bo arr tx log builder fence first(h:word 64)r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaA s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t1 ->opened_child_layout s child ->Yj s child 112=Word msg ->Yht s msg te ->Ygk s msg bs ->Yc7 s bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->Ydq s child msg ->YaR s h r ->Yj s msg selected=Word(Yq r) ->Yn s h ->(selected=152 ->Yav r<=24) ->evaluate(preparation,s)=(None,t1) ->Yc7 t1 bs pl rows n bo arr tx log builder msg fence first/\ exists top r' hp,YaR t1 top r' /\Yq r'=Yq r/\Yav r'=Yav r/\ Yj t1 msg selected=Word(Yq r) /\Yn t1 hp/\w2n top<=w2n hp/\w2n hp<=w2n Yy.
Proof.
intros D start Sys Child U P Time Layout Link Empty Inputs Group Order Floor Handle Tr W Hs Bytes Prep.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Child)as Root;pose proof(path_mapped _ _ _ _ M0 Root)as M.
pose proof(YI _ _ _ _ Prep M)as M1.
pose proof(evaluate_invariants _ _ _ _ Prep)as(Dom1&_&Byte1&_).
pose proof Group as(hp&old&fresh&warm&H&Al&Hi&_).
unfold Yn in Hs,H;rewrite Hs in H;injection H as<-.
destruct(YaD YF preparation s)as(j&Wk).
destruct(YCs s t1 j(proj1 M)Prep Wk)as[(Same&_)|(depth&finish&value&i&Cde&Eq&PrepRun&_&End&_&Dd&Visit)].
- pose proof(f_equal fst Same:memory t1=memory s)as Mem;pose proof(f_equal snd Same:globals t1=globals s)as Gl.
split.
{ apply(Yd30 s t1 bs pl rows n bo arr tx log builder msg fence first h h Group Hs);first[exact Al|lia|exact Dom1|exact Byte1|unfold Yn;now rewrite Gl|now rewrite Gl|intros;now rewrite Mem]. }
exists h,r,h;split;[exact(YeM s t1 h r Tr Dom1 Byte1(fun b len c _ _=>f_equal(fun m=>m c)Mem))|].
split;[reflexivity|split;[reflexivity|split;[unfold Yj;rewrite Mem;exact W|split;[unfold Yn;rewrite Gl;exact Hs|split;[lia|exact Hi]]]]].
- pose proof(YeZb s)as PrepR.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ PrepR Visit))as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem;pose proof(f_equal snd Eq:globals depth=globals s)as Gl.
assert(L:opened_child_layout depth child)by(destruct Layout as(Fr&B&rec&G&E);split;[exact Fr|rewrite Gl;split;[exact B|exists rec;auto]]).
assert(K:Yj depth child 112=Word msg)by(unfold Yj;rewrite Mem;exact Link).
assert(Env:Yht depth msg te)by(unfold Yht,Yj in*;now rewrite Mem).
assert(Args:Ygk depth msg bs)by(unfold Ygk,Yj in*;now rewrite Mem).
assert(Fr:table_heap_frame s depth h h).
{ constructor;try assumption;try lia;try now rewrite Gl.
all:first[unfold Yn;rewrite Gl;exact Hs|now rewrite(proj2 Md),(proj2 M)|exact(YHk _ _ _ _(reached_trans _ _ _ _ _ _ PrepR Visit))|intros;now rewrite Mem]. }
pose proof(YDl s depth bs pl rows n bo arr tx log builder msg fence first h h Group Fr)as GD.
pose proof L as(Rec&Ev&_);pose proof Env as(Sized&_&Te&Zero).
assert(DomC:memaddrs depth(child+n2w 112)%w)by(apply(Ycm depth child 112 Md Rec);[lia|reflexivity]).
destruct(YRl false depth finish child msg te value(proj1 Md)Ev DomC K Te Zero PrepRun)as(dispatch&ended&val&At&Frame&Eval&EndF).
pose proof(path_mapped _ _ _ _ Md At)as Me.
assert(LinkE:Yao dispatch child 112 msg)by(change(Yao(Yl dispatch)child 112 msg);rewrite Frame;exact(conj DomC K)).
assert(InputsE:Ygk dispatch msg bs)by(change(Ygk(Yl dispatch)msg bs);now rewrite Frame).
assert(Ge:Yc7 dispatch bs pl rows n bo arr tx log builder msg fence first)by(change(Yc7(Yl dispatch)bs pl rows n bo arr tx log builder msg fence first);now rewrite Frame).
assert(HandleE:Ydq dispatch child msg).
{ change(Ydq(Yl dispatch)child msg);rewrite Frame;change(Ydq depth child msg);unfold Ydq,Yj in*;now rewrite Mem,Gl. }
assert(Cells:Yd4 child)by(apply Ylw;rewrite<-(proj2 Me);apply(Ycm dispatch child _ Me Rec);[lia|reflexivity|lia|reflexivity]).
assert(U':YC QG.entry_call start(lower+1))by(intros p a f args b ls sh Pair R Here Enter Cut Aren;exact(U p a f args b ls sh Pair R Here Enter ltac:(lia)Aren)).
assert(P':YB QG.entry_call start(lower+1))by(intros tag a sp fp R Cut;exact(P tag a sp fp R ltac:(lia))).
pose proof(evaluate_clock _ _ _ _ Prep)as T.
assert(TimeLoc:lower<=clock(snd(evaluate(YaL,dispatch))))by(pose proof(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Visit At)Prep Eval)as C;rewrite Eval;cbn[snd];lia).
assert(Ord:YgA dispatch(child+n2w 168)%w)by(apply(YuR start s depth dispatch lower child _ M0(Yab _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root PrepR)ltac:(lia)Layout Visit Eq At);rewrite Yo by(pose proof(proj1 Cells);lia);lia).
assert(SFd:memory dispatch=memory s)by(rewrite<-Mem;exact(f_equal(@memory _ _)Frame)).
assert(Trd:YaR dispatch h r).
{ apply(YeM s dispatch h r Tr);[now rewrite(proj2 Me),(proj2 M)|rewrite(f_equal(@be _ _)Frame:be dispatch=be depth);exact(YHk _ _ _ _(reached_trans _ _ _ _ _ _ PrepR Visit))|intros b len c _ _;now rewrite SFd]. }
assert(Wd:Yj dispatch msg selected=Word(Yq r))by(unfold Yj;rewrite SFd;exact W).
assert(Hd:Yn dispatch h)by(unfold Yn;rewrite(f_equal(@globals _ _)Frame:globals dispatch=globals depth),Gl;exact Hs).
pose proof(reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ PrepR(reached_trans _ _ _ _ _ _ Visit At)))as SysD.
destruct(YhgT selected Off input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first h r D Sys SysD U P TimeLoc Cells Rec LinkE HandleE InputsE Ge Order Floor Ord Eval Trd Wd Hd Bytes)as(top&r' &Tre&E1&E2&We&He).
pose proof(YhgV input ctxt s0 k sys dispatch ended false val lower child bs pl rows n bo arr tx log builder msg fence first D Sys SysD U P TimeLoc Cells Rec LinkE HandleE InputsE Ge Order Floor Ord Eval)as Gend.
pose proof Gend as(he&_&_&_&He' &Ale&Hie&_).
pose proof(f_equal fst End:memory t1=memory finish)as MemT;pose proof(f_equal snd End:globals t1=globals finish)as GlT.
assert(MF:memory finish=memory ended)by exact(f_equal(@memory _ _)EndF).
assert(GF:globals finish=globals ended)by exact(f_equal(@globals _ _)EndF).
pose proof(evaluate_invariants _ _ _ _ Eval)as(_&_&ByteE&_).
assert(BeT:be t1=be ended).
{ rewrite Byte1,ByteE,(f_equal(@be _ _)Frame:be dispatch=be depth);exact(eq_sym(YHk _ _ _ _(reached_trans _ _ _ _ _ _ PrepR Visit))). }
pose proof(YI _ _ _ _ Eval Me)as Mend.
split.
{ apply(Yd30 ended t1 bs pl rows n bo arr tx log builder msg fence first he he Gend He');first[exact Ale|lia|exact BeT|now rewrite(proj2 M1),(proj2 Mend)|unfold Yn;now rewrite GlT,GF|now rewrite GlT,GF|intros;now rewrite MemT,MF]. }
exists top,r',he;split;[apply(YeM ended t1 top r' Tre);[now rewrite(proj2 M1),(proj2 Mend)|exact BeT|intros b len c _ _;now rewrite MemT,MF]|].
split;[exact E1|split;[exact E2|split;[unfold Yj;rewrite MemT,MF;exact We|]]].
assert(Ht:Yn t1 he)by(unfold Yn in*;rewrite GlT,GF;exact He').
split;[exact Ht|split;[apply He;exact He'|exact Hie]].
Qed.
Theorem Yhga input ctxt s0 k sys s t lower child msg te bs pl rows n bo arr tx log builder fence first hp0 account storage:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaA s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->opened_child_layout s child ->Yj s child 112=Word msg ->Yht s msg te ->Ygk s msg bs ->Yc7 s bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->Ydq s child msg ->Yfp s hp0 child account storage ->Ybi s child msg ->w2n bs<=w2n(Yq account) ->w2n bs<=w2n(Yq storage) ->evaluate(preparation,s)=(None,t) -> (Yg1 s child ->Yg1 t child) /\exists hp acc,Yfp t hp child acc storage/\Ybi t child msg.
Proof.
intros D start Sys Child U P Time Layout Link Empty Inputs Group Order Floor Handle Rows Links LA LB Run.
pose proof(evaluate_invariants _ _ _ _ Run)as(Dt&_&Bt&_).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Child)as Root;pose proof(path_mapped _ _ _ _ M0 Root)as M.
destruct(YaD YF preparation s)as(work&Wk).
destruct(YCs s t work(proj1 M)Run Wk)as[(Same&_)|(depth&finish&rv&i&Cde&Eq&PrepRun&_&EndPrep&_&Dd&Visit)].
{ pose proof(f_equal fst Same:memory t=memory s)as Mem;split;[exact(Yd8c s t child Same)|exists hp0,account].
exact(conj(child_rows_data s t hp0 child account storage Mem Dt Bt Rows)(Yoq s t child msg Mem Links)). }
pose proof(YeZb s)as Prep.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Prep Visit))as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem;pose proof(f_equal snd Eq:globals depth=globals s)as Gl.
assert(L:opened_child_layout depth child)by(destruct Layout as(Fr&B&rec&G&E);split;[exact Fr|rewrite Gl;split;[exact B|exists rec;auto]]).
assert(K:Yj depth child 112=Word msg)by(unfold Yj;rewrite Mem;exact Link).
assert(Env:Yht depth msg te)by(unfold Yht,Yj in*;now rewrite Mem).
assert(Args:Ygk depth msg bs)by(unfold Ygk,Yj in*;now rewrite Mem).
pose proof Group as(hp&old&fresh&warm&H&Al&Hi&_).
assert(Fr:table_heap_frame s depth hp hp).
{ constructor;try assumption;try lia;try now rewrite Gl.
all:first[unfold Yn;rewrite Gl;exact H|now rewrite(proj2 Md),(proj2 M)|exact(Qbj.reached_byte_order _ _ _ _(reached_trans _ _ _ _ _ _ Prep Visit))|intros;now rewrite Mem]. }
pose proof(YDl s depth bs pl rows n bo arr tx log builder msg fence first hp hp Group Fr)as GD.
pose proof L as(Rec&Ev&_);pose proof Env as(Sized&_&Te&Zero).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(Ycm depth child 112 Md Rec);[lia|reflexivity]).
destruct(YRl false depth finish child msg te rv(proj1 Md)Ev Dom K Te Zero PrepRun)as(dispatch&ended&val&At&Frame&Eval&End).
pose proof(path_mapped _ _ _ _ Md At)as Me.
assert(LinkE:Yao dispatch child 112 msg)by(change(Yao(Yl dispatch)child 112 msg);rewrite Frame;exact(conj Dom K)).
assert(InputsE:Ygk dispatch msg bs)by(change(Ygk(Yl dispatch)msg bs);now rewrite Frame).
assert(Ge:Yc7 dispatch bs pl rows n bo arr tx log builder msg fence first)by(change(Yc7(Yl dispatch)bs pl rows n bo arr tx log builder msg fence first);now rewrite Frame).
assert(HandleE:Ydq dispatch child msg).
{ change(Ydq(Yl dispatch)child msg);rewrite Frame;change(Ydq depth child msg);unfold Ydq,Yj in*;now rewrite Mem,Gl. }
assert(Cells:Yd4 child)by(apply Ylw;rewrite<-(proj2 Me);apply(Ycm dispatch child _ Me Rec);[lia|reflexivity|lia|reflexivity]).
assert(U':YC QG.entry_call start(lower+1))by(intros p a f args b ls sh Pair R Here Enter Cut Aren;exact(U p a f args b ls sh Pair R Here Enter ltac:(lia)Aren)).
assert(P':YB QG.entry_call start(lower+1))by(intros tag a sp fp R Cut;exact(P tag a sp fp R ltac:(lia))).
pose proof(evaluate_clock _ _ _ _ Run)as T.
assert(TimeLoc:lower<=clock(snd(evaluate(YaL,dispatch))))by(pose proof(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Visit At)Run Eval)as C;rewrite Eval;cbn[snd];lia).
assert(Ord:forall f,f=168 \/f=176 ->YgA dispatch(child+n2w f)%w).
{ intros f Choice;apply(YuR start s depth dispatch lower child _ M0(Yab _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At);rewrite Yo by(pose proof(proj1 Cells);destruct Choice as[->| ->];lia);lia. }
pose proof(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At))as From.
assert(Rd:Yfp depth hp0 child account storage)by(exact(child_rows_data s depth hp0 child account storage Mem ltac:(now rewrite(proj2 Md),(proj2 M))(Qbj.reached_byte_order _ _ _ _(reached_trans _ _ _ _ _ _ Prep Visit))Rows)).
pose proof(Yoq s depth _ _ Mem Links)as Ld.
destruct(YhgU input ctxt s0 k sys dispatch ended false val lower child bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ Child From)U P TimeLoc Cells Rec LinkE HandleE InputsE Ge Order Floor Ord hp0 account storage(YiU depth dispatch _ _ _ _ Frame Rd)(Yoq depth dispatch _ _(f_equal(@memory _ _)Frame)Ld)LA LB Eval)as(gate&z&hp1&Gate&Body&Same&G&Pair&WarmLinks).
assert(Edispatch:FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child))by(change(FLOOKUP(globals(Yl dispatch))(strlit "ev")=Some(ValWord child));rewrite Frame;exact Ev).
assert(Egate:FLOOKUP(globals gate)(strlit "ev")=Some(ValWord child))by(rewrite(proj2(Yaj _ _(proj1 active_writer_table)_ dispatch _ _(proj1 Me)dispatch_keeps_ev Gate));exact Edispatch).
pose proof(reached_trans _ _ _ _ _ _ Child From)as Active.
destruct(YhgJ input ctxt s0 k sys dispatch gate z false val lower child bs pl rows n bo arr tx log builder msg fence first hp1 account storage D Sys Active Gate U P TimeLoc Edispatch Cells(proj2 LinkE)Egate Rec G Order Floor Pair WarmLinks LA LB Ord Body)as(top&acc&Rz&Lz).
assert(Fz:Yl finish=Yl z)by(now rewrite End,Same).
assert(MemZ:memory t=memory z).
{ rewrite(f_equal fst EndPrep:memory t=memory finish);exact(f_equal(@memory _ _)Fz). }
pose proof(path_mapped _ _ _ _ Me Gate)as Mg;pose proof(YI _ _ _ _ Body Mg)as Mz.
assert(DomZ:memaddrs t=memaddrs z)by(rewrite Dt,(proj2 M),(proj2 Mz);reflexivity).
assert(ByteZ:be t=be z).
{ rewrite Bt,(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Body)))).
symmetry;exact(Qbj.reached_byte_order _ _ _ _(reached_trans _ _ _ _ _ _ From Gate)). }
split.
{ intros Stack;apply(Yd8c finish t child EndPrep).
assert(Words:forall j,List.In j[8;16;232] ->Yj finish child j=Yj s child j).
{ intros j Member;assert(O:YgA dispatch(child+n2w j)%w).
{ apply(YuR start s depth dispatch lower child _ M0(Yab _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At).
assert(j<=232)by(destruct Member as[<-|[<-|[<-|[]]]];lia);rewrite Yo by(pose proof(proj1 Cells);lia);lia. }
pose proof(YhgW input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first j D Sys(reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At)))U P TimeLoc Cells Rec LinkE HandleE InputsE Ge Order Floor(Ord _(or_introl eq_refl))Member O Eval)as Held.
change(Yj(Yl finish)child j=Yj s child j);rewrite End;change(Yj ended child j=Yj s child j);rewrite Held.
change(Yj(Yl dispatch)child j=Yj s child j);rewrite Frame;change(Yj depth child j=Yj s child j);unfold Yj;now rewrite Mem. }
destruct Stack as(base&h&cap&fp&sp&Ptr&Ht&Cap&Size&Limit&Low&Fits&Sp&Fp&Floor0&Ordered&Upper).
assert(O:Yek(w2n child)(globals depth))by(exists fp,sp;rewrite Gl;auto).
destruct(YdZM depth finish rv _(proj1 Md)O PrepRun)as(f&p&FpEnd&Sz&Both).
pose proof(YbP _ _(@YnB _ _)_ depth_keeps_frame_floor depth finish _(proj1 Md)PrepRun)as Keep.
rewrite Gl,Fp in Keep;rewrite Keep in FpEnd;injection FpEnd as<-.
exists base,h,cap,fp,p;rewrite !Words by(cbn;auto);repeat first[assumption|split|lia]. }
exists top,acc;exact(conj(child_rows_data z t top child acc storage MemZ DomZ ByteZ Rz) (Yoq z t child msg MemZ Lz)).
Qed.
Theorem Yhgb input ctxt s0 k sys s t lower child msg te bs pl rows n bo arr tx log builder fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaA s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->opened_child_layout s child ->Yj s child 112=Word msg ->Yht s msg te ->Ygk s msg bs ->Yc7 s bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->Ydq s child msg ->evaluate(preparation,s)=(None,t) ->Yj t child 112=Word msg/\Yj t msg 136=Word(n2w 0) /\ (Yj t msg 168=Word(n2w 1) \/Yj t msg 104=Yj s msg 24) /\ forall operand,Ya sys(strlit "target")operand ->Yj s msg 104=Word operand ->Yj t msg 168=Word(n2w 1) \/memory t operand=memory s operand.
Proof.
intros D start Sys Child U P Time Layout Link Empty Inputs Group Order Floor Handle Run.
pose proof(evaluate_invariants _ _ _ _ Run)as(Dt&_&Bt&_).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Child)as Root;pose proof(path_mapped _ _ _ _ M0 Root)as M.
destruct(YaD YF preparation s)as(work&Wk).
destruct(YCs s t work(proj1 M)Run Wk)as[(Same&_)|(depth&finish&rv&i&Cde&Eq&PrepRun&_&EndPrep&_&Dd&Visit)].
{ pose proof(f_equal fst Same:memory t=memory s)as Mem.
destruct Inputs as(ptr&_&_&To&_&Code&Flag&_).
unfold Yj in*;rewrite Mem;split;[exact Link|split;[exact Flag|split;[right;congruence|auto]]]. }
pose proof(YeZb s)as Prep.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Prep Visit))as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem;pose proof(f_equal snd Eq:globals depth=globals s)as Gl.
assert(L:opened_child_layout depth child)by(destruct Layout as(Fr&B&rec&G&E);split;[exact Fr|rewrite Gl;split;[exact B|exists rec;auto]]).
assert(K:Yj depth child 112=Word msg)by(unfold Yj;rewrite Mem;exact Link).
assert(Env:Yht depth msg te)by(unfold Yht,Yj in*;now rewrite Mem).
assert(Args:Ygk depth msg bs)by(unfold Ygk,Yj in*;now rewrite Mem).
pose proof Group as(hp&old&fresh&warm&H&Al&Hi&_).
assert(Fr:table_heap_frame s depth hp hp).
{ constructor;try assumption;try lia;try now rewrite Gl.
all:first[unfold Yn;rewrite Gl;exact H|now rewrite(proj2 Md),(proj2 M)|exact(Qbj.reached_byte_order _ _ _ _(reached_trans _ _ _ _ _ _ Prep Visit))|intros;now rewrite Mem]. }
pose proof(YDl s depth bs pl rows n bo arr tx log builder msg fence first hp hp Group Fr)as GD.
pose proof L as(Rec&Ev&_);pose proof Env as(Sized&_&Te&Zero).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(Ycm depth child 112 Md Rec);[lia|reflexivity]).
destruct(YRl false depth finish child msg te rv(proj1 Md)Ev Dom K Te Zero PrepRun)as(dispatch&ended&val&At&Frame&Eval&End).
pose proof(path_mapped _ _ _ _ Md At)as Me.
assert(LinkE:Yao dispatch child 112 msg)by(change(Yao(Yl dispatch)child 112 msg);rewrite Frame;exact(conj Dom K)).
assert(InputsE:Ygk dispatch msg bs)by(change(Ygk(Yl dispatch)msg bs);now rewrite Frame).
assert(Ge:Yc7 dispatch bs pl rows n bo arr tx log builder msg fence first)by(change(Yc7(Yl dispatch)bs pl rows n bo arr tx log builder msg fence first);now rewrite Frame).
assert(HandleE:Ydq dispatch child msg).
{ change(Ydq(Yl dispatch)child msg);rewrite Frame;change(Ydq depth child msg);unfold Ydq,Yj in*;now rewrite Mem,Gl. }
assert(Cells:Yd4 child)by(apply Ylw;rewrite<-(proj2 Me);apply(Ycm dispatch child _ Me Rec);[lia|reflexivity|lia|reflexivity]).
assert(U':YC QG.entry_call start(lower+1))by(intros p a f args b ls sh Pair R Here Enter Cut Aren;exact(U p a f args b ls sh Pair R Here Enter ltac:(lia)Aren)).
assert(P':YB QG.entry_call start(lower+1))by(intros tag a sp fp R Cut;exact(P tag a sp fp R ltac:(lia))).
pose proof(evaluate_clock _ _ _ _ Run)as T.
assert(TimeLoc:lower<=clock(snd(evaluate(YaL,dispatch))))by(pose proof(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Visit At)Run Eval)as C;rewrite Eval;cbn[snd];lia).
assert(Ord:forall f,f=168 \/f=176 ->YgA dispatch(child+n2w f)%w).
{ intros f Choice;apply(YuR start s depth dispatch lower child _ M0(Yab _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At);rewrite Yo by(pose proof(proj1 Cells);destruct Choice as[->| ->];lia);lia. }
assert(O:YgA dispatch(child+n2w 112)%w)by(apply(YuR start s depth dispatch lower child _ M0(Yab _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At);rewrite Yo by(pose proof(proj1 Cells);lia);lia).
destruct(YhgY input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At)))U P TimeLoc Cells Rec LinkE HandleE InputsE Ge Order Floor(Ord _(or_introl eq_refl))O Eval)as(Lk&Transfer&Code).
assert(MEnd:memory t=memory finish)by exact(f_equal fst EndPrep).
assert(EndMem:memory finish=memory ended)by exact(f_equal(@memory _ _)End).
assert(DispatchMem:memory dispatch=memory depth)by exact(f_equal(@memory _ _)Frame).
pose proof InputsE as(ptr&_&_&To&_&CodeAddr&Flag&_).
unfold Yj in*;rewrite MEnd,EndMem.
split;[exact Lk|split;[exact(eq_trans Transfer Flag)|split]].
- destruct Code as[Off|Unchanged];[now left|right;rewrite<-Mem,<-DispatchMem;congruence].
- intros operand BoundTarget Operand.
assert(Oe:Yj dispatch msg 104=Word operand)by(unfold Yj;now rewrite DispatchMem,Mem).
destruct(YhgX input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first operand D Sys(reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At)))U P TimeLoc Cells Rec LinkE HandleE InputsE Ge Order Floor(Ord _(or_introl eq_refl))O Eval BoundTarget Oe)as[Off|Held].
+now left.
+right;now rewrite Held,DispatchMem,Mem.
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
Import SourceSemantics Parameters.
Import Ast.
Import QCX QaI Qag Qjq Qai QfQ QJ Qaf QG Qaj QQ QN QT Qac Qfp QbJ Qae Qad QU Q9X Qbt QoN QaX Qa4 QjL Qt2 Qgm QdR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QY Qbt Qx5 Qwo QHf Qlf QbS QbW Qb3T QDE QZF Qfi QgI QaC Qg2 Qat Qbs Qbj Qba QaT.
Definition Yhgc {F}(s:state 64 F)msg:=exists bs pl rows n bo arr tx log buf ws dir floor(packet stop fence first:word 64)owns,registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\ YbG s msg/\88<=w2n bs/\w2n msg+176<=w2n packet/\ (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) /\ owns packet(w2n stop-w2n packet).
Theorem Yhgd {F}(start sc e w o:state 64 F)msg lower bo arr pl rows n bs c protected:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YcO sc ->lower<=clock sc ->Ya sc(strlit "m")msg ->YOR start sc bo arr pl rows n bs c protected ->reached YcO sc YhF e ->Yx e=Yx sc ->follows_route Y0y YhF e(YrI(strlit "process_message"))w ->Yx o=Yx w ->reached QG.entry_call start root_open o ->Yhgc o msg.
Proof.
intros M B U P Rc Time Mc Cat Entry G0 Route Out Ro.
destruct Cat as(tx&log&buf&dir&floor&fence&anchor&_&_&_&_&_&_&_&_&Prior&Seed&Install&mv&first&Named&Warm&_).
unfold Ya in Named,Mc;rewrite Mc in Named;injection Named as<-.
destruct(Install msg first Warm)as(Tables&_);pose proof Tables as(top&old&fresh&warm&H&A&Cap&Bs&Tx&Fence&Msg&Top&_).
assert(Reg:Ypy sc msg).
{ apply(Ybdp start sc msg M);[|exact Rc|exact Mc].
intros en R Before;eapply(YLI start lower M B U P);[right;reflexivity|exact R|lia]. }
destruct(Y15 sc e msg(f_equal snd G0)Reg)as(hp&fp&sp&Ptr&Ord&Ext).
assert(Me:memory e=memory sc)by exact(f_equal fst G0).
assert(Ge:globals e=globals sc)by exact(f_equal snd G0).
pose proof(proj1 Ptr)as He;unfold Yn in H;rewrite Ge,H in He;injection He as<-.
assert(C:code e=Yi)by exact(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Rc Entry)).
change(follows_route(Ypg++[seq_first;conditional_no])YhF e(YrI(strlit "process_message"))w)in Route.
destruct(YG9 _ _ _ _ _ _ Route)as(r&mid&Pre&Tail).
destruct(YVy e mid r C Pre)as(_& ->).
pose proof(YecW _ _ _ Tail)as ->.
destruct(YMB e mid YdO top fp sp C Ptr Ord Pre)as(New&OrdNew&Grow&Keep).
assert(Mo:memory o=memory mid)by exact(f_equal fst Out).
assert(Go:globals o=globals mid)by exact(f_equal snd Out).
set(stop:=Yac top(n2w 96))in*.
assert(Keys:forall k,In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals o)k=FLOOKUP(globals sc)k).
{ intros k I;rewrite Go,<-Ge;exact(YA6 k(proj1(forallb_forall _ _)wrapper_catalog_globals k I)e mid YdO top fp sp C Ptr Ord Pre). }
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
pose proof(Y80 sc o top stop bs pl rows n bo arr tx log buf c dir floor fence first msg _(path_mapped _ _ _ _ M Rc)Tables Prior Frame Grow Keys)as(Runtime&_).
assert(Own:Yai(YM1(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)protected arr)top stop top(w2n stop-w2n top))by(right;auto).
destruct(Seed o top stop msg first _ Warm Frame(fun k I=>Keys k(or_intror(or_intror I)))Runtime Own)as(Scan&Index&_).
pose proof Runtime as(h&os&fs&ws&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
assert(Low:88<=w2n bs)by(exact(proj1(Bounds bs 80 ltac:(left;left;left;left;left;split;reflexivity)))).
exists bs,pl,rows,n,bo,arr,tx,log,buf,c,dir,floor,top,stop,fence,first;eexists;split;[exact Scan|split;[exact Index|split;[exact Low|split;[lia|split;[|exact Own]]]]].
intros b len Reg0;left;left;exact Reg0.
Qed.
Example YeDt:forallb(fun k=>forallb(entry_ok k Yd1c)(functions guestAst) &&keeps_key k Yd1c YfJ) [strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false]=true.
Proof. vm_compute;reflexivity. Qed.
End QcCr.
Module QcCs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbIh QbIM Qxe Qca QbIk QOa Qae Qad Qnr QG QJ SiteTracker QeN QU QE7 Q7X QQ QT Qac Qaw Qah.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import Qaz QiV QRk Qawj Qag QbIN QaEe QbIK QaP.
Lemma Yhge {F}(s t:state 64 F)tab body ls rt rv:mapped s ->Yn s tab ->w2n tab+88<=w2n Yy ->QJ.entry_call s(strlit "htab_new")Yfg0 body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return rv),t) ->Yfg3 s t/\ forall a,w2n a+8<=w2n tab \/w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros M H Fit Enter Run;destruct(Yfg1 s body ls rt(proj1 M)Enter)as(-> &K&C).
set(e:=set_locals ls(dec_clock s))in*;split.
- intros k I;pose proof(proj1(forallb_forall _ _)YeFs k I)as Q.
apply andb_true_iff in Q as[A B];exact(Yap k _ A(_,e)(proj1 M)B _ _ Run).
- intros a[Lo|Hi];[exact(YbnB e t tab rv M H ltac:(lia)Run a Lo)|].
assert(After:w2n tab+88<=w2n a)by lia.
exact(Yffw e t tab _ _ rv(Yi6 a(memory s a)) (proj1 M)H ltac:(lia)K C Run(fun x Eq=>or_intror(eq_ind_r(fun y=>w2n tab+88<=w2n y)After Eq))eq_refl).
Qed.
Lemma Yhgf {F}(s t:state 64 F)tab:mapped s ->Yfg5 s tab ->Ya s(strlit "written")tab -> (forall v,eval s YfhE=Some v ->exists ptr,v=ValWord ptr/\sourceBase<=w2n ptr/\w2n ptr+27<=w2n tab) ->evaluate(YfhF,s)=(None,t) ->Yfg3 s t/\ forall a,w2n a+8<=w2n tab \/w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros M State W Keys Opt;unfold YfhF in Opt;rewrite evaluate_eqn in Opt;cbn[evaluate_body]in Opt.
destruct(eval s recipient_guard)as[[[b]| |]|];try discriminate;destruct(negb _).
- destruct(Qaz.YbM _ _ _ _ _ Opt Logic.I)as(vs&p&ls&rt&rv&mid&Args&_).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "written");YfhE;Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "written")))with(FLOOKUP(locals s)(strlit "written"))in Args;rewrite W in Args.
destruct(eval s YfhE)as[v|]eqn:R in Args;[|discriminate Args].
destruct(Keys v R)as(ptr& -> &Lo&Hi).
destruct(Yfg7 s t tab ptr _ M W R Lo Hi State Opt)as(_&Names&_&_&Keep).
exact(conj Names Keep).
- rewrite evaluate_eqn in Opt;injection Opt as<-;split;[intros k I|intros a Bound];reflexivity.
Qed.
Theorem Yhgg input ctxt s0 k name q s body ls rt rv fin:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(DecCall name One(strlit "htab_new")Yfg0 q)s ->QJ.entry_call s(strlit "htab_new")Yfg0 body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return rv),fin) ->exists tab stop,rv=ValWord tab/\sourceBase<=w2n tab/\Yys fin tab stop 20 24/\Yn s tab/\Yfg3 s fin/\ forall a,w2n a+8<=w2n tab \/w2n Yy<=w2n a ->memory fin a=memory s a.
Proof.
intros D start At Enter Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct constructor_heap_checks as(W&I&B).
destruct(Ydad start s Yfgy(DecCall name One(strlit "htab_new")Yfg0 q)M(Yab _ _ _ D)W I eq_refl eq_refl B eq_refl At)as(tab&Ptr&Base&High&Align).
pose proof Enter as E0.
destruct(Yfg1 _ _ _ _(proj1 Ms)Enter)as(-> &K&Cap).
destruct(Y4l(set_locals ls(dec_clock s))fin tab 20 24 4 rv Ms Ptr Base High Align ltac:(vm_compute;reflexivity)K Cap Run)as(Id&stop&New).
pose proof New as(_&_&Width&_).
exists tab,stop;split;[exact Id|split;[exact Base|split;[exact New|split;[exact Ptr|]]]].
exact(Yhge s fin tab _ ls rt rv Ms Ptr ltac:(lia)E0 Run).
Qed.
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
Import QbIM Q1M QbIi QbIL Qxe QbIk QOa Qbf Qae Qnr QG QY QJ SiteTracker QeN QU QE7 QEQ Q7X QQ QT Qac Qah.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QbIo QGV QbIn Qba Qbj QcCs QbIp QiV.
Theorem Yhgh input ctxt s0 k en final:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ycy en ->lreach Ycy en Yj5 final ->YfhO en ->exists written second,sourceBase<=w2n written/\w2n written+88<=w2n second/\YiQ final written second/\ Ya final(strlit "written")written/\Ya final(strlit "set_for")second/\ Yn en written/\YTn en final written.
Proof.
intros D start Root R Keys.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(YbJ _ _ _ _(Yaa _ _ _ _ R))as Domain.
pose proof(reached_byte_order _ _ _ _(Yaa _ _ _ _ R))as Endian.
pose proof(lr0 Ycy en)as P.
rewrite written_prefix_shape in R.
change(lreach Ycy en(Dec(strlit "msg")One Y9c(Dec(strlit "te")One(Yfh3 8)(Dec(strlit "benv")One(Yfh3 0) (DecCall(strlit "written")One(strlit "htab_new")Yfg0 Yfh2))))en)in P.
destruct(tdecl _ _ _ _ _ _ _ _ _ P R)as[(Bad&_)|(v&V&P1&R1)];[discriminate Bad|].
destruct(tdecl _ _ _ _ _ _ _ _ _ P1 R1)as[(Bad&_)|(te&T&P2&R2)];[discriminate Bad|].
destruct(tdecl _ _ _ _ _ _ _ _ _ P2 R2)as[(Bad&_)|(ben&Bn&P3&R3)];[discriminate Bad|].
destruct(tdec _ _ _ _ _ _ _ _ _ _ P3 R3)as[(Bad&_)|(body0&ls0&rt0&rv&fin0&Enter0&Run0&_&P4&R4)];[discriminate Bad|].
destruct(Yhgg input ctxt s0 k _ _ _ _ _ _ _ _ D(reached_trans _ _ _ _ _ _ Root(Yaa _ _ _ _ P3))Enter0 Run0)as(tab&stop& -> &Base&New&Initial&Names0&Keep0).
match type of P4 with lreach _ _ _ ?g=>set(gate:=g)in*end.
assert(Written:Ya gate(strlit "written")tab)by apply YqC.
clear P P1 P2 P3 R R1 R2 R3;rename P4 into P;rename R4 into R.
pose proof(path_mapped _ _ _ _ Me(Yaa _ _ _ _ P))as Mg.
rewrite written_first_site in P,R.
destruct(tseq _ _ _ _ _ _ _ P R)as[(Bad&_)|[At|(z&Run1&P2&R2)]];[discriminate Bad| |].
{ destruct(lreach_first _ _ _ _ At)as[(Bad&_)|(? & ? &L&_)];[discriminate Bad|inversion L]. }
destruct(Yffy _ _ _ _ _ Mg Written New Run1)as(Gl1&Loc&Ptr&Owned&Keep1).
pose proof New as(_&Al&Size&_).
pose proof(Yfg6 z tab stop Ptr Al(proj2 Size)Base Owned)as State.
pose proof(YI _ _ _ _ Run1 Mg)as Mz.
rewrite recipient_prefix_shape in P2,R2.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P2 R2)as[(Bad&_)|(rd&rl&rr&rv&mid&Call&Read&_&P3&R3)];[discriminate Bad|].
set(cond:=set_var(strlit "vz")rv(set_locals(locals z)mid))in*.
destruct Call as(vs&Args&Look&_);rewrite(proj1 Mz)in Look.
pose proof(Yb2 2(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs rd rl rr Look(set_locals rl(dec_clock z))mid _(proj1 Mz)Read)as Data.
destruct(evaluate_invariants _ _ _ _ Read)as(Dom&_&Byte&_).
assert(Mem:memory cond=memory z)by exact(f_equal fst Data).
assert(Gl:globals cond=globals z)by exact(f_equal snd Data).
assert(Pc:Yn cond stop)by(unfold Yn;rewrite Gl;exact Ptr).
assert(Sc:Yfg5 cond tab).
{ apply(YfhH z cond tab State Base Dom Byte).
intros h H;unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
exists stop;split;[exact Pc|split;[exact Al|split;[lia|intros;now rewrite Mem]]]. }
assert(Wc:Ya cond(strlit "written")tab).
{ unfold cond,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;exact Written. }
destruct(tseq _ _ _ _ _ _ _ P3 R3)as[(Bad&_)|[At|(u&Opt&P4&R4)]];[discriminate Bad| |].
{ unfold YfhF in At;destruct(tif _ _ _ _ _ _ _ _(lr0 _ _)At)as[(Bad&_)|(w&_&_&In)];[discriminate Bad|].
destruct(negb(bool_decide(w=n2w 0)))in In;destruct(lreach_first _ _ _ _ In)as[(Bad&_)|(? & ? &L&_)];try solve[inversion L|discriminate Bad]. }
pose proof(path_mapped _ _ _ _ Me(Yaa _ _ _ _ P3))as Mc.
destruct(YfhP cond u tab Mc Sc Wc(fun v E=>Keys cond tab v P3 Wc E)Opt)as(Wu&Su).
destruct(Yhgf cond u tab Mc Sc Wc(fun v E=>Keys cond tab v P3 Wc E)Opt)as(NamesOpt&KeepOpt).
pose proof(reached_trans _ _ _ _ _ _ Root(Yaa _ _ _ _ P4))as Site.
rewrite second_binding_shape in P4,R4.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P4 R4)as[(Bad&_)|(body&ls&rt&bound_value&fin&Enter&Run&_&P5&R5)];[discriminate Bad|].
destruct(YfhN input ctxt s0 k u body ls rt bound_value fin tab D Site Su Base Wu Enter Run)as(second&Id&Order&Pair&First&Second).
destruct(Yhgg input ctxt s0 k _ _ _ _ _ _ _ _ D Site Enter Run)as(second' &endp&Id' &_&_&Before&Names2&Keep2).
rewrite Id in Id';injection Id' as<-.
pose proof(Yfrv Yj5 _ _ ltac:(intros;discriminate)R5)as ->.
exists tab,second;split;[exact Base|split;[exact Order|split;[exact Pair|split;[exact First|split;[exact Second|split;[exact Initial|]]]]]].
split.
- intros name I;change(FLOOKUP(globals fin)name=FLOOKUP(globals en)name).
rewrite(Names2 name I),(NamesOpt name I),Gl,Gl1;exact(Names0 name I).
- split;[exact Domain|split;[exact Endian|split]].
+pose proof Pair as(h&a&d&H&_);exists tab,h;split;[exact Initial|split;[exact H|]].
pose proof(Yu7 _ tab second h Pair H);lia.
+intros a Away;change(memory fin a=memory en a).
rewrite(Keep2 a ltac:(destruct Away;[left|right];lia)),(KeepOpt a Away),Mem.
rewrite(Keep1 a ltac:(destruct Away;[left|right];lia));exact(Keep0 a Away).
Qed.
Import QSM.
End QcCt.
Module QtN.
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
Import QaI Qa5 FrameIterationWork.
Import QaR Qbr Qkh Qdu QU.
Import Qoj SiteTracker QbO QwG.
Import Qxp QUQ QPW QhK QT Qao Qob QJ Qab Qcf QN QG Qjd Qjt Qng QjS.
Import Base.
Import SourceSemantics.
Import QT QU QbO QJ QN QG Qao QjS QcK.
Import Parameters.
Import extra.
Import Q1p QZE QcK Qxe QFK Qa6.
Import QbE7 QbB3 QbB0 QAA Qo0 QbB2 Qcf Qab QbO.
Import Qjd SiteTracker.
Import Qjt QjS Qdu QG QJ QN QT QUQ Qao Q9b QnL QbQi QPW.
Import list.
Import QZB Q8q QbBW QbBX QbBZ Q92 QAA Qj6 Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qob Qoj Qo6 QoS QjS Qjt.
Import Qfx Qcf.
Import QbO.
Import QT QN QU Qbd QaP Qao QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import QaF Qa6 QDw QtQ Qwf Qa3 QbF QPa Qgi Qkh Qbr QG QaR Qj5 Qa5 Qer Q5S.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qkh Qg1 Qmo.
Import Q1p Qfx QZE QcK QG QT QN QJ QU Qab QFK Qxe.
Import Q8S FrameIterationWork Qer QaF Qgi QaI Qao Qbd.
Import Relations.
Import Qbr Qa5 FrameIterationWork QU Qer Qa3 QaR QaI.
Import panSem.
Import QbF Qao Qa3 Qab.
Import lemmas.
Import QT QN QU QdP.
Import asm.
Import Qp5 Qa6 QlW.
Import QjF QfC.
Import alignment.
Import Qr6 QEN Qsu Qcw.
Import QP5.
Import FrameIterationWork.
Import Qzs.
Import QT QN QU Qao Qa3 QnV Qa6 QG QJ.
Import ProtectedGlobal Qau Qa7.
Import Qab QK1 QaN QIs QCE.
Import Qbr.
Import finite_map alist.
Import QN QT QJ QU QO2 QG QPC Qof Qsu QbJ Qao QBm Qcw Qr6 Qj5 QUU QEN.
Import Qa5 FrameIterationWork.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qmo QG QuM Qjf QbX Qe7 QSX.
Import Qa5 FrameIterationWork Qvv QyQ QaR QfC.
Import Qa3 Qgi.
Import ProtectedGlobal.
Import Qke QiY QN QU QT QJ.
Import alist.
Import panProps.
Import Qf1.
Import ProtectedGlobal.
Import QaN Qva Qke QBE Qsu Qy8 Qa5 QBf QBF QCt QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import QIH QJd QG QaI QT QU Qao QN QuP Qbd QbY QiY Qab.
Import FrameIterationWork.
Import QJ Qet QRx.
Import Qbs QaF QUR QtQ Qgi QbF QAk Qbb Qa6.
Import BBPc.
Import BBJump.
Import BBSwap.
Import BBPc.
Import QgA QV5.
Import BBCopy.
Import Qj6 Qdu QG QpX.
Import QRT ProtectedGlobal Qat.
Import Qb5f Q9O Q9u Qb5g Qb5h QaN Qr6 QCz.
Import QT QN QU Qbd Qao QaI QaF FrameIterationWork QJ Qab.
Import RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import Qer Qcw Qkc QcF Qbs Q2i QQ3 QcK.
Import QtQ.
Import QQ3.
Import QPR QTG QE7 Qr6 Qzs Qj6 Qke QT QN QU Qbd QaP Qao.
Import Qer QaI QaF FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QG QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import words alignment.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QMR QNE Qj5 Qcf Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qeg.
Import Classical.
Import Qkz.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qat Qha.
Import Qiq QSz QaT QjZ QRp QRT Qbs.
Import QbY QuP.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 QqW Qws QoA Qo0 CoreSites3 Qro Qj6.
Import QIe LinDom LinRel.
Import QEg QbR1.
Import QRs.
Import Qeg.
Import Q73 QbRb.
Import Qada.
Import Qom QaMh QCy QAm.
Import Qdu QcK Qaqp QwG.
Import QPR SiteTracker QE7 QeN Qr6 Qzs.
Import Qau Qke QiV QTG Qbr Qof QaX Qgq QGW.
Import Q4O.
Import QyQ Qbd.
Import FrameIterationWork Qer.
Import Qvv.
Import ProtectedGlobal.
Import QaF QaI Qcf QG QPh QD2 QaP.
Import QDw Qwf Qa5 Qgi QtQ Q8C QbJ Qcw Qa3 Qj5 QbF Qab QdP QlW.
Import QaR QfC Qqm QJ.
Import Qbb QU Qao Qa6 QN QT Qnr.
Import Qab Q2b QPh.
Import SourceAllocation.
Import QD2 Qa3.
Import QbF.
Import QUR QkI.
Import ProtectedGlobal.
Import QhC QAk Qlf QeN QiQ QtQ Qom QmF Qwf QaF Qgi Qab.
Import Qbb SiteTracker.
Import QaN.
Import QeN Q1B.
Import QlW QjF.
Import Qcf.
Import QaP Qa6.
Import QBm MessageFields.
Import Qxp Qjt Qjd QjS.
Import QD2 Q2b QkI QRx Qwf.
Import QAk QbF Qng QPW.
Import QtQ Qbr QbO.
Import QfJ Qgi Qa5 Q8R QZ6 QgA QmF QV5.
Import SiteTracker.
Import Qj5.
Import FrameIterationWork Qbd QaF.
Import Qa9F Qa3 Qao QEN Qa3D.
Import QbF4 QbY QSX.
Import Qh8 Qhl QbJ Qbb Qha.
Import Qat.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Import QaX QaT QG QU QgU QbX Qab Qau Qfq Qa7 Qbs.
Import Ast HostMemory.
Import QIs Qadt.
Import Qha.
Import Qnr Qau Qa7.
Import QaP QhS Qeg Qms Qhi Qgq Qj0 Qh8 QaT.
Import QG QaN Qab QbO.
Import QaI Qc4 Qke QUR Qbs Qlf QeN QmF Qom.
Import QAk.
Import QPa.
Import ProtectedGlobal.
Import FrameIterationWork Qer.
Import Qdu QkI QfJ Qwf QN QT QU Qao Qa6 Qgi QtQ Qbb Qa3 Qarf QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Qg1 Qmo.
Import QZ6.
Import QbCW QbCa QbCZ QgA QbCR QbCg QoA QbCm QiQ Qarf Qet QeN QbDQ Qom.
Import QbDU QV5.
Import Qnr QlW.
Import Qiq.
Import QD2 Qr6.
Import QhS.
Import QXi.
Import QadT Qwf Qgi QbCA.
Import QbD4 QfJ QkI QbF.
Import Qjd Qjt Qaqt QjS QAk Qkh.
Import QgU Qfq Qa7.
Import Qa3 QnV QK1.
Import QUg QtQ.
Import Q6q.
Import Qgq QiY.
Import Qy8 QaCo QhC.
Import QacZ QIs.
Import ReachReturning Q0g.
Import Qa6.
Import QO7.
Import Qgv QyQ.
Import ReachKey.
Import Qke QDC QaMp.
Import Qzs.
Import QbS7 QCE.
Import QbS8 Qbr QaR.
Import QbC7 QbC6 Qcw.
Import Q8R QbCJ.
Import BBCall QbC9 QbCX.
Import Qhr.
Import Qbs.
Import Qc4 ProtectedGlobal.
Import QbX.
Import QbY.
Import QtL.
Import SiteTracker.
Import QcK.
Import Qh8.
Import Qha.
Import Qao Qof QUp QaP Qhi Qeg Qhl Qj0 QBb.
Import FrameIterationWork.
Import QTO Qf1 QqB Qbb QaF Qer Qbd Qvv Qa5 Qdu.
Import QFK Qxe QWs QaMx.
Import QbO.
Import Qfp Qfx.
Import QaX QaT.
Import Qab Qau.
Import QKQ QN1.
Import Qat.
Import QN QT QJ Qcf QaI QU QhK QbJ QaN QG Qb11 QcCm.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
    Definition Yhgi(start:state 64 HostMemory.HostMemory)lower:=forall x y,reached QG.entry_call start Yce x ->evaluate(start_call,x)=(None,y) ->lower<=clock y ->forall bs pl rows n bo arr tx log builder msg fence first,YmJ bs pl rows n bo arr tx log builder msg fence first y ->forall head,reached QG.entry_call start driver head ->Yl head=Yl y ->lower<=clock head -> (forall s t,reached driver head Ybq s ->Ya s(strlit "done")(n2w 1) ->evaluate(Ybq,s)=(None,t) ->~Ya t(strlit "go")(n2w 0) ->lower<=clock t ->YmJ bs pl rows n bo arr tx log builder msg fence first s ->YmJ bs pl rows n bo arr tx log builder msg fence first t) /\ (forall s t(op:word 8),reached driver head Yz s ->eval s Yar=Some(ValWord(w2w op)) ->List.In(N.to_nat(w2n op))YfIA ->~Yf5p s op ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->YmJ bs pl rows n bo arr tx log builder msg fence first s ->YmJ bs pl rows n bo arr tx log builder msg fence first t).
      End QtN.
Module QcCu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QaI Qai QfQ QJ Qaf QG Qaj QQ QN QT Qfp QbJ Qae Qad QU Q9X QoN QaX Qa4 QjL Qt2 Qgm QdR QY Qbt Qx5 Qwo QHf QbW QDE QZF QaC Qat Qbj Qba QaT QhX Qfj QcI QjI Qgg Qau Qbs Qbh QZ Qlf QaL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma Yhgj {F}(s:state 64 F)top(owns:word 64->N->Prop)msg old fresh warm:List.Forall2(YaU s msg)message_access_rows warm ->Yd1 s top owns((old++fresh)++warm) ->YbW s msg 152 ->YbW s msg 160 ->exists a b,Yj s msg 152=Word(Yq a) /\Yj s msg 160=Word(Yq b) /\YaR s top a/\YaR s top b.
Proof.
intros W G L1 L2.
inversion W as[|? a ? tl RA Rest];subst;inversion Rest as[|? b ? empty RB End];subst;inversion End;subst.
destruct RA as((Da&Sa) &Wa&Ta),RB as((Db&Sb) &Wb&Tb).
change(Yj s msg 152=Word(Yq a))in Sa;change(Yj s msg 160=Word(Yq b))in Sb.
assert(Ia:List.In a((old++fresh)++[a;b]))by(apply in_or_app;right;cbn;tauto).
assert(Ib:List.In b((old++fresh)++[a;b]))by(apply in_or_app;right;cbn;tauto).
destruct(proj1(proj1 G a Ia))as(Ba&Wia&Wda&Ca).
destruct(proj1(proj1 G b Ib))as(Bb&Wib&Wdb&Cb).
assert(Ra:Ybj s top a)by exact(conj Ba(conj Wia(conj Wda(YKF _ _ _ _ _ _ Ca)))).
assert(Rb:Ybj s top b)by exact(conj Bb(conj Wib(conj Wdb(YKF _ _ _ _ _ _ Cb)))).
exists a,b;split;[exact Sa|split;[exact Sb|split]].
- exact(conj Ra(Yf5t s msg 152 top a L1 Sa Ra)).
- exact(conj Rb(Yf5t s msg 160 top b L2 Sb Rb)).
Qed.
  Lemma Yhgk {F}(s t:state 64 F)top r:YaR s top r ->memaddrs t=memaddrs s ->be t=be s -> (forall c:word 64,w2n c+8<=w2n top ->memory t c=memory s c) ->YaR t top r.
Proof.
intros T D B Keep;apply(YeM s t top r T D B).
intros b len cell Seg(C1&C2);pose proof(Yjf s top r b len T Seg);apply Keep;lia.
Qed.
  Theorem Yhgl {F}(start sc e w o t p:state 64 F)msg lower bo arr pl rows n bs c protected child:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YcO sc ->lower<=clock sc ->Ya sc(strlit "m")msg ->YOR start sc bo arr pl rows n bs c protected ->reached YcO sc YhF e ->Yx e=Yx sc ->follows_route Y0y YhF e(YrI(strlit "process_message"))w ->Yx o=Yx w ->reached QG.entry_call start root_open o ->YbW sc msg 152 ->YbW sc msg 160 ->memaddrs t=memaddrs o ->be t=be o ->(forall a,w2n a<scratchStart ->memory t a=memory o a) ->p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) ->YbW p msg 152/\YbW p msg 160.
Proof.
intros M B U P Rc Time Mc Cat Entry G0 Route Out Ro L152 L160 DomT ByteT MemT Ep;subst p.
destruct Cat as(tx&log&buf&dir&floor&fence&anchor&_&_&_&_&_&_&_&_&Prior&Seed&Install&mv&first&Named&Warm&_).
unfold Ya in Named,Mc;rewrite Mc in Named;injection Named as<-.
destruct(Install msg first Warm)as(Tables&_);pose proof Tables as(top&old&fresh&warm&H&A&Cap&Bs&Tx&Fence&Msg&Top&BsG&TsG&Bl0&Tr0&Wr&Gr&_).
assert(Reg:Ypy sc msg).
{ apply(Ybdp start sc msg M);[|exact Rc|exact Mc].
intros en R Before;eapply(YLI start lower M B U P);[right;reflexivity|exact R|lia]. }
destruct(Y15 sc e msg(f_equal snd G0)Reg)as(hp&fp&sp&Ptr&Ord&Ext).
assert(Me:memory e=memory sc)by exact(f_equal fst G0).
assert(Ge:globals e=globals sc)by exact(f_equal snd G0).
pose proof(proj1 Ptr)as He;unfold Yn in H;rewrite Ge,H in He;injection He as<-.
assert(C:code e=Yi)by exact(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Rc Entry)).
change(follows_route(Ypg++[seq_first;conditional_no])YhF e(YrI(strlit "process_message"))w)in Route.
destruct(YG9 _ _ _ _ _ _ Route)as(r&mid&Pre&Tail).
destruct(YVy e mid r C Pre)as(_& ->).
pose proof(YecW _ _ _ Tail)as ->.
destruct(YMB e mid YdO top fp sp C Ptr Ord Pre)as(New&OrdNew&Grow&Keep).
assert(Mo:memory o=memory mid)by exact(f_equal fst Out).
assert(Go:globals o=globals mid)by exact(f_equal snd Out).
set(stop:=Yac top(n2w 96))in*.
assert(Keys:forall k,In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals o)k=FLOOKUP(globals sc)k).
{ intros k I;rewrite Go,<-Ge;exact(YA6 k(proj1(forallb_forall _ _)wrapper_catalog_globals k I)e mid YdO top fp sp C Ptr Ord Pre). }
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
destruct(Yhgj sc top _ msg old fresh warm Wr Gr L152 L160)as(ra&rb&Sa&Sb&Ta&Tb).
assert(Low:forall c0:word 64,w2n c0+8<=w2n top ->memory(set_var(strlit "child")(ValWord child)(set_locals(locals o)t))c0=memory sc c0).
{ intros c0 C0;change(memory t c0=memory sc c0);rewrite MemT by(change(w2n Yy)with 2952790016 in Cap;unfold scratchStart;lia).
exact(table_older_words _ _ _ _ Frame c0 C0). }
assert(Dp:memaddrs(set_var(strlit "child")(ValWord child)(set_locals(locals o)t))=memaddrs sc)by(change(memaddrs t=memaddrs sc);rewrite DomT;exact(table_memory_domain _ _ _ _ Frame)).
assert(Bp:be(set_var(strlit "child")(ValWord child)(set_locals(locals o)t))=be sc)by(change(be t=be sc);rewrite ByteT;exact(table_byte_order _ _ _ _ Frame)).
assert(Cell:forall off,off<=160 ->Yj(set_var(strlit "child")(ValWord child)(set_locals(locals o)t))msg off=Yj sc msg off).
{ intros off Off;unfold Yj;apply Low;rewrite Yye by(pose proof(w2n_lt top);lia);lia. }
split;[exists top,ra|exists top,rb];(split;[rewrite Cell by lia;assumption|]).
- exact(Yhgk sc _ top ra Ta Dp Bp Low).
- exact(Yhgk sc _ top rb Tb Dp Bp Low).
Qed.
Import QaI Qai QZ QfQ QJ Qaf QG Qaj QQ QN QT Qfp QbJ Qae Qad QU Qfx.
Import QY Qba Qbj QSM Qxe SiteTracker.
Import Qwo QdR Qgm Qa4 QaX QBb QbKS Qao QaL QhX Qat.
  Definition Yhgm {F}(start:state 64 F)lower:=forall sc msg,reached QG.entry_call start YcO sc ->lower<=clock sc ->Ya sc(strlit "m")msg ->YbW sc msg 152/\YbW sc msg 160.
  End QcCu.
Module QcCv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q2Y QaG Qab QVP QaEk QuA Qbf Qaj QcY Qdj Qqz Qdu QbD QWs Qcc Qao Qea QaH QaM Qam QZ QU Qcl Qag QJ Qaq Qac QQ QN QT Qdx Qc2 Qak.
Open Scope N_scope.
Local Opaque evaluate.
Import Qb3c.
Local Example gas_used_decl:FLOOKUP Yi(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(Yh guestFn_frame_state_gas_used,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
  Theorem Yhgn {F}(en:state 64 F)ev msg(P:state 64 F->Prop):mapped en ->YE en ev ->YH ev ->Yd4 ev ->Yj en ev 112=Word msg -> (forall s t,mapped s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,a<>(msg+n2w 48)%w ->w2n a<w2n ev+192 ->memory t a=memory s a) ->P s ->P t) -> (forall site f args,YEk f=true ->YN site f args ->YcQ Ya0 en P site f args) ->Yea Ya0 en P Ya0.
Proof.
intros M Active Rec Cells Link Move Calls.
set(Live:=fun s:state 64 F=>exists u,mapped u/\P u/\Yx s=Yx u/\memaddrs s=memaddrs u/\be s=be u).
assert(Get:forall s,Live s ->P s).
{ intros s(u&Mu&Pu&E&D&B);apply(Move u s Mu(f_equal snd E)D B);[intros a _ _;exact(f_equal(fun x=>fst x a)E)|exact Pu]. }
assert(Pack:forall s,mapped s ->P s ->Live s)by(intros;exists s;auto).
assert(Plan:Yea Ya0 en Live Ya0).
{ refine(YdBg Ya0 en Live _ Y02 _ YbQd _ M Ya0 direct_prepare_plan).
- intros x y E D B(u&Mu&Pu&H&A&O);exists u;exact(conj Mu(conj Pu(conj(eq_trans E H)(conj(eq_trans D A)(eq_trans B O))))).
- intros p Checked s r z At Prior Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(YI _ _ _ _ Run Ms)as Mz.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(Pack z Mz);apply(Move s z Ms);try assumption.
all:try exact(Get s Prior).
all:unfold Y02 in Checked;apply orb_true_iff in Checked as[Pure|Stores].
+exact(f_equal snd(YdA no_reads YhD p Pure s z r(proj1 Ms)Run)).
+apply YbQc in Stores;destruct Stores as[->|[->| ->]];pose proof(YLH _ _ _ _ _ Run Flow)as ->;exact(proj2(Ybl _ _ _ _ Run)).
+intros a _ _;exact(f_equal(fun x=>fst x a)(YdA no_reads YhD p Pure s z r(proj1 Ms)Run)).
+intros a Diff Low;pose proof(proj2(Yaj _ _(proj1 active_writer_table)Ya0 en p s(proj1 M)depth_keeps_active At))as Current.
unfold YE in Active;rewrite Active in Current.
apply YbQc in Stores;destruct Stores as[->|[->| ->]];pose proof(YLH _ _ _ _ _ Run Flow)as ->.
*exact(YsW s z _ _(ev+n2w 200)%w(w2n ev+192)Ms(YdJ s _ ev 200 Current)ltac:(rewrite YwE by(destruct Cells;lia);lia)Run a Low).
*exact(YsW s z _ _(ev+n2w 192)%w(w2n ev+192)Ms(YdJ s _ ev 192 Current)ltac:(rewrite YwE by(destruct Cells;lia);lia)Run a Low).
*assert(EnSlot:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 M);apply(proj2 Cells);[lia|reflexivity]).
pose proof(YboY en s ev msg(proj1 M)Active EnSlot Link At)as LocalMsg.
destruct(Yj s ev 72)as[w]eqn:Read.
assert(Slot:memaddrs s(ev+n2w 72)%w)by(rewrite(proj2 Ms);apply(proj2 Cells);[lia|reflexivity]).
exact(proj2(proj2(YbS s z _ _ _ _(Ybh s _ msg(n2w 48)LocalMsg) (Ye1 s ev 72 w Current Slot Read)Run))a Diff).
- intros p f args Checked Here s body ls rt r z At Prior Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Ms;apply(Pack z(YI _ _ _ _ Run(Ms:mapped(set_locals ls(dec_clock s))))).
apply orb_true_iff in Checked as[Helper|Reader].
+exact(Calls p f args Helper Here s body ls rt r z At(Get s Prior)Enter Run Flow).
+apply bool_decide_spec in Reader;subst f;destruct Enter as(vs&Args&Lookup&Tick).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)gas_used_decl Lookup)as ->.
pose proof(YdA _ YhD(Yh guestFn_frame_state_gas_used)eq_refl(set_locals ls(dec_clock s))z r(proj1 Ms)Run)as Eq.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Move s z Ms(f_equal snd Eq)Dom Byte(fun a _ _=>f_equal(fun x=>fst x a)Eq)(Get s Prior)). }
intros s r t At Prior Run Flow;apply Get;exact(Plan s r t At(Pack s(path_mapped _ _ _ _ M At)Prior)Run Flow).
Qed.
End QcCv.
Module QcCw.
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
Import QaI Qa5 FrameIterationWork.
Import QaR Qbr Qkh Qdu.
Import Qoj Qaa SiteTracker QbO QwG.
Import Qxp QUQ QPW QhK QT Qao Qob QJ Qab QN Qjd Qjt Qng QjS.
Import Base.
Import SourceSemantics.
Import QT QbO QJ QN Qao QjS QcK.
Import Parameters.
Import extra.
Import Q1p QZE QcK Qxe QFK Qa6.
Import QbE7 QbB3 QbB0 QAA Qo0 QbB2 Qab QbO.
Import Qjd SiteTracker.
Import Qjt Qaa QjS Qdu QJ QN QT QUQ Qao Q9b QnL QbQi QPW.
Import list.
Import QZB Q8q QbBW QbBX QbBZ Q92 QAA Qj6 Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qob Qoj Qo6 QoS QjS Qjt.
Import Qfx.
Import QbO.
Import QT QN Qbd QaP Qao QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae Qad.
Import Qaa Qa6 QDw QtQ Qwf Qa3 QbF QPa Qgi Qkh Qbr QaR Qj5 Qa5 Qer Q5S.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qkh Qg1 Qmo Qpc.
Import Q1p Qfx QZE QcK QT QN QJ Qaa Qab QFK Qxe.
Import Q8S FrameIterationWork Qer Qgi QaI Qao Qbd.
Import Relations.
Import Qbr Qa5 FrameIterationWork Qaa Qbv Qer Qa3 QaR QaI.
Import panSem.
Import Qbv QbF Qao Qaa Qa3 Qab.
Import lemmas.
Import QT QN QaZ QdP.
Import asm.
Import Qp5 Qa6 QlW.
Import Qaa QjF QfC.
Import alignment.
Import Qr6 QEN Qsu Qcw.
Import QP5.
Import FrameIterationWork.
Import Qzs.
Import QT QN Qao Qa3 QnV Qa6 QaZ Qbv Qaa QJ Qae.
Import Qb1 ProtectedGlobal Qau Qa7.
Import Qab QK1 QaN QIs QCE.
Import Qbr.
Import finite_map alist.
Import QN QT QJ QO2 QPC Qof Qsu QbJ Qao QBm Qcw Qr6 Qj5 QUU QEN.
Import Qa5 FrameIterationWork.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qmo QuM Qjf QbX Qe7 QSX.
Import Qa5 FrameIterationWork Qvv QyQ QaR QfC.
Import Qa3 Qgi.
Import ProtectedGlobal.
Import Qke QiY Qad QN QT QJ.
Import alist.
Import panProps.
Import Qf1 Qva.
Import QBE Qsu Qy8 Qa5 QBf QBF QCt.
Import QlW.
Import MessageFields.
Import QGW.
Import QIH QJd QuP QbY.
Import Qet QRx.
Import QUR Qgi QbF QAk.
Import BBJump.
Import BBSwap.
Import BBPc.
Import QgA QV5.
Import BBCopy.
Import Qdu QpX QRT Qb5f Q9O Q9u Qb5g Qb5h QCz.
Import QaZ Qcw Qkc QcF Q2i QcK QtQ.
Import QQ3.
Import QPR QTG QE7 Qr6 Qzs Qj6 Qke QT QN Qbd QaP Qao.
Import Qaa Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae Qad.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import Qbv QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import words alignment.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr QaZ Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae Qeg.
Import Classical.
Import Qkz.
Import QvH QDr Qb1 QLG QCA.
Import Qww Qm6 FirstDirectRows Qat Qha.
Import Qiq QSz QaT QjZ QRp QRT Qbs.
Import QbY QuP.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 QqW Qws QoA Qo0 CoreSites3 Qro Qj6.
Import QIe LinDom LinRel.
Import QEg QbR1.
Import QRs.
Import Qeg.
Import Q73 QbRb.
Import Qada.
Import Qom QaMh QCy QAm.
Import Qdu QcK Qaqp QwG.
Import QPR SiteTracker QE7 QeN Qr6 Qzs.
Import Qau Qke QiV QTG Qbr Qof QaX Qgq QGW.
Import Q4O.
Import QyQ Qbd.
Import FrameIterationWork Qer.
Import Qvv.
Import ProtectedGlobal.
Import QaI QD2 Qbv QaP.
Import QDw Qwf Qa5 Qgi QtQ Q8C QbJ Qcw Qa3 Qj5 QbF QdP QlW.
Import QaR QfC Qqm QJ.
Import Qae Qad Qbb Qao Qa6 Qaa QN QT Qnr QaZ Qab Q2b QPh.
Import SourceAllocation.
Import QUR.
Import QhC Qlf QiQ Qom.
Import QeN Q1B.
Import QlW QjF.
Import QaP Qa6.
Import QBm MessageFields.
Import Qxp Qjt Qjd QjS.
Import QD2 Q2b QkI QRx Qwf Qbv.
Import QAk QbF Qng QPW.
Import QaZ QtQ Qbr QbO.
Import Qb1 QfJ Qgi Qa5 Q8R QZ6 QgA QmF QV5.
Import SiteTracker.
Import Qj5.
Import FrameIterationWork Qbd.
Import Qa9F Qa3 Qao QEN Qa3D.
Import QbF4 QbY QSX.
Import Qh8 Qhl QbJ Qbb Qha.
Import Qat.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Import QaX Qae Qad QaT Qaa QgU QbX Qab Qau Qfq Qa7 Qbs.
Import Ast HostMemory.
Import QIs Qadt.
Import Qha.
Import Qb1.
Import Qnr Qau Qa7.
Import QaP QhS Qeg Qms Qhi Qgq Qj0 Qh8 QaT.
Import QaN Qab QbO.
Import QaI Qae Qc4 Qke QUR Qbs Qad Qlf QeN QmF Qom.
Import QAk.
Import QaZ QPa.
Import ProtectedGlobal.
Import FrameIterationWork Qer.
Import Qdu QkI QfJ Qwf QN QT Qaa Qao Qbv Qa6 Qgi QtQ Qbb Qa3 Qarf QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Qg1 Qmo Qpc.
Import QZ6.
Import QbCW QbCa QbCZ QgA QbCR QbCg QoA QbCm QiQ Qarf Qet QeN QbDQ Qom.
Import QbDU QV5.
Import Qnr QlW.
Import Qiq.
Import QD2 Qr6.
Import QhS.
Import QXi.
Import QadT Qwf Qgi QbCA.
Import QbD4 QfJ QkI QbF.
Import Qjd Qjt Qaqt.
Import QjS QAk Qkh.
Import QgU Qfq.
Import QnV QK1.
Import QUg QtQ.
Import Q6q.
Import Qgq QiY.
Import Qy8 QaCo QhC.
Import QacZ QIs.
Import ReachReturning Q0g.
Import Qa6.
Import QO7.
Import Qgv QyQ.
Import ReachKey.
Import Qke QDC QaMp.
Import Qzs.
Import QbS7 QCE.
Import QbS8 Qbr QaR.
Import QbC7 QbC6 Qcw.
Import Q8R QbCJ.
Import BBCall QbC9.
Import Qc4 QbX.
Import QbY.
Import QtL.
Import Qh8.
Import Qha.
Import Qof QUp Qhi Qeg Qj0.
Import FrameIterationWork.
Import QTO Qf1 QaZ QqB Qbb Qer Qbd Qvv Qa5.
Import QFK.
Import QKQ QN1.
Import QhK Qb11 QcCm.
Import QSM QaX.
Import Qacy.
Import QaMx QZE QBb.
Import Qb1 Qbv Qa3.
Import Qyl QOH QQg QcF QbKS QjA Qat Qfx Qbs QaN QaI Qfp ProtectedGlobal.
Import Qhl QSD QWs.
Import Qdu QcK.
Import QpX SiteTracker.
Import Qau Qa7 Qae Qaa QaT QJ Qad QT QN Qdr Qab QaP Qxe QbJ Qao Qlf QUs QbIk QbO Q5a.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher YgN.
  Lemma Yhgo {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev(w ht:word 64):Yu1 s bs pl rows n bo arr tx log builder msg fence first ev ->YTn s t w ->Yn s w ->Yn t ht ->aligned 3 ht=true ->w2n ht<=w2n Yy ->YH ev ->Yu1 t bs pl rows n bo arr tx log builder msg fence first ev.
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
split;[apply(YfoU s t bs pl rows n bo arr tx log builder msg fence first w ht G H Ht Al(conj Le Lim)); [apply Names;cbn;auto|apply Names;cbn;auto|exact Dom|exact Byte|exact Kl]|].
split;[unfold Ybi,Y8 in*;split;[rewrite(Hc 168),(Hm 152)by lia;exact C1|rewrite(Hc 176),(Hm 160)by lia;exact C2]|].
exact(YfoV s t bs pl rows n bo arr tx log builder msg fence first w G H L1 L2 Dom Byte Kl).
Qed.
      End QcCw.
Module QcCx.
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
Import QaI Qa5 FrameIterationWork.
Import QaR Qbr Qkh Qdu.
Import Qoj SiteTracker QbO QwG.
Import Qxp QUQ QPW QhK QT Qao Qob QJ Qab QN Qjd Qjt Qng QjS.
Import Base.
Import SourceSemantics.
Import QT QbO QJ QN Qao QjS QcK.
Import Parameters.
Import extra.
Import Q1p QZE QcK Qxe QFK Qa6.
Import QbE7 QbB3 QbB0 QAA Qo0 QbB2 Qab QbO.
Import Qjd SiteTracker.
Import Qjt QjS Qdu QJ QN QT QUQ Qao Q9b QnL QbQi QPW.
Import list.
Import QZB Q8q QbBW QbBX QbBZ Q92 QAA Qj6 Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qob Qoj Qo6 QoS QjS Qjt.
Import Qfx.
Import QbO.
Import QT QN Qbd QaP Qao QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qa6 QDw QtQ Qwf Qa3 QbF QPa Qgi Qkh Qbr QaR Qj5 Qa5 Qer Q5S.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qkh Qg1 Qmo.
Import Q1p Qfx QZE QcK QT QN QJ Qab QFK Qxe.
Import Q8S FrameIterationWork Qer Qgi QaI Qao Qbd.
Import Relations.
Import Qbr Qa5 FrameIterationWork Qer Qa3 QaR QaI.
Import panSem.
Import QbF Qao Qa3 Qab.
Import lemmas.
Import QT QN QdP.
Import asm.
Import Qp5 Qa6 QlW.
Import QjF QfC.
Import alignment.
Import Qr6 QEN Qsu Qcw.
Import QP5.
Import FrameIterationWork.
Import Qzs.
Import QT QN Qao Qa3 QnV Qa6 QJ.
Import ProtectedGlobal Qau Qa7.
Import Qab QK1 QaN QIs QCE.
Import Qbr.
Import finite_map alist.
Import QN QT QJ QO2 QPC Qof Qsu QbJ Qao QBm Qcw Qr6 Qj5 QUU QEN.
Import Qa5 FrameIterationWork.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qmo QuM Qjf QbX Qe7 QSX.
Import Qa5 FrameIterationWork Qvv QyQ QaR QfC.
Import Qa3 Qgi.
Import ProtectedGlobal.
Import Qke QiY QN QT QJ.
Import alist.
Import panProps.
Import Qf1 Qva.
Import QBE Qsu Qy8 Qa5 QBf QBF QCt.
Import QlW.
Import MessageFields.
Import QGW.
Import QIH QJd QuP QbY.
Import Qet QRx.
Import QUR Qgi QbF QAk.
Import BBJump.
Import BBSwap.
Import BBPc.
Import QgA QV5.
Import BBCopy.
Import Qdu QpX QRT Qb5f Q9O Q9u Qb5g Qb5h QCz.
Import Qcw Qkc QcF Q2i QcK QtQ.
Import QQ3.
Import QPR QTG QE7 Qr6 Qzs Qj6 Qke QT QN Qbd QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import words alignment.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qeg.
Import Classical.
Import Qkz.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qat Qha.
Import Qiq QSz QaT QjZ QRp QRT Qbs.
Import QbY QuP.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 QqW Qws QoA Qo0 CoreSites3 Qro Qj6.
Import QIe LinDom LinRel.
Import QEg QbR1.
Import QRs.
Import Qeg.
Import Q73 QbRb.
Import Qada.
Import Qom QaMh QCy QAm.
Import Qdu QcK Qaqp QwG.
Import QPR SiteTracker QE7 QeN Qr6 Qzs.
Import Qau Qke QiV QTG Qbr Qof QaX Qgq QGW.
Import Q4O.
Import QyQ Qbd.
Import FrameIterationWork Qer.
Import Qvv.
Import ProtectedGlobal.
Import QaI QD2 QaP.
Import QDw Qwf Qa5 Qgi QtQ Q8C QbJ Qcw Qa3 Qj5 QbF QdP QlW.
Import QaR QfC Qqm QJ.
Import Qbb Qao Qa6 QN QT Qnr Qab Q2b QPh.
Import SourceAllocation.
Import QUR.
Import QhC Qlf QiQ Qom.
Import QeN Q1B.
Import QlW QjF.
Import QaP Qa6.
Import QBm MessageFields.
Import Qxp Qjt Qjd QjS.
Import QD2 Q2b QkI QRx Qwf.
Import QAk QbF Qng QPW.
Import QtQ Qbr QbO.
Import QfJ Qgi Qa5 Q8R QZ6 QgA QmF QV5.
Import SiteTracker.
Import Qj5.
Import FrameIterationWork Qbd.
Import Qa9F Qa3 Qao QEN Qa3D.
Import QbF4 QbY QSX.
Import Qh8 Qhl QbJ Qbb Qha.
Import Qat.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Import QaX QaT QgU QbX Qab Qau Qfq Qa7 Qbs.
Import Ast HostMemory.
Import QIs Qadt.
Import Qha.
Import Qnr Qau Qa7.
Import QaP QhS Qeg Qms Qhi Qgq Qj0 Qh8 QaT.
Import QaN Qab QbO.
Import QaI Qc4 Qke QUR Qbs Qlf QeN QmF Qom.
Import QAk.
Import QPa.
Import ProtectedGlobal.
Import FrameIterationWork Qer.
Import Qdu QkI QfJ Qwf QN QT Qao Qa6 Qgi QtQ Qbb Qa3 Qarf QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Qg1 Qmo.
Import QZ6.
Import QbCW QbCa QbCZ QgA QbCR QbCg QoA QbCm QiQ Qarf Qet QeN QbDQ Qom.
Import QbDU QV5.
Import Qnr QlW.
Import Qiq.
Import QD2 Qr6.
Import QhS.
Import QXi.
Import QadT Qwf Qgi QbCA.
Import QbD4 QfJ QkI QbF.
Import Qjd Qjt Qaqt.
Import QjS QAk Qkh.
Import QgU Qfq.
Import QnV QK1.
Import QUg QtQ.
Import Q6q.
Import Qgq QiY.
Import Qy8 QaCo QhC.
Import QacZ QIs.
Import ReachReturning Q0g.
Import Qa6.
Import QO7.
Import Qgv QyQ.
Import ReachKey.
Import Qke QDC QaMp.
Import Qzs.
Import QbS7 QCE.
Import QbS8 Qbr QaR.
Import QbC7 QbC6 Qcw.
Import Q8R QbCJ.
Import BBCall QbC9.
Import Qc4 QbX.
Import QbY.
Import QtL.
Import Qh8.
Import Qha.
Import Qof QUp Qhi Qeg Qj0.
Import FrameIterationWork.
Import QTO Qf1 QqB Qbb Qer Qbd Qvv Qa5.
Import QFK.
Import QKQ QN1.
Import QhK Qb11 QcCm.
Import QSM QaX.
Import Qacy.
Import QaMx QZE QBb.
Import Qa3.
Import Qyl QOH QQg QcF QbKS QjA Qat Qfx Qbs QaN QaI Qfp ProtectedGlobal.
Import Qhl QSD QWs.
Import Qdu QcK.
Import QpX SiteTracker.
Import Qau Qa7 QaT QJ QT QN Qdr Qab QaP Qfi Qxe QbJ Qao Qlf QUs QbO QCY.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher YgN.
  Definition Yhgp {F}(s:state 64 F)msg:=forall bs pl rows n bo arr tx log buf ws dir floor packet bytes fence first owns,registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns ->YsE s msg bs.
      End QcCx.
Module QcCy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdu QJ QT QcK Qxe.
Import QpX SiteTracker.
Import Base.
Import words alignment.
Import lemmas.
Import QqW QeN SiteTracker QJ.
Import QaN QpX Qlf QT Qab.
Import SourceSemantics Parameters.
Import Qke QcK QbJE.
Open Scope N_scope.
Definition YKi(f:funname):bool:=Yfip f&&negb(bool_decide(f=strlit "warm_address")).
  End QcCy.
Module QcCz.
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
Import QN QT QcK.
Local Opaque evaluate Yi guestAst.
Import Qxe.
Import SourceSemantics Parameters.
Import QGV Qfi Qq9 QgI Qlf Qae Qad.
Import QpX SiteTracker QSM.
Import QbKx Qbb Qat Qao.
  Section jointloop.
Context {F:Type}(start head:state 64 F) (lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet packet_end:word 64)(msg fence first:word 64)(owns:word 64->N->Prop) (written second:word 64)(watch:word 64->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR child:word 64).
Local Abbreviation bytes:=(w2n packet_end-w2n packet).
Local Definition layout(s:state 64 F):=YlI written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s(fun _ _=>False).
Local Definition scan(u:state 64 F):=registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\YbG u msg.
Definition authorization_invariant u:=layout u/\scan u/\YiQ u written second/\forall a,watch a ->memory u a=memory head a.
Hypothesis owned:owns fence(w2n first-w2n fence).
Hypothesis ordered:w2n written+88<=w2n second.
Hypothesis outside:forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a.
Hypothesis child_record:YH child.
Lemma authorization_same_data s t:mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->authorization_invariant s ->authorization_invariant t.
Proof.
intros M E D B(Layout&Gr&Pair&Words);pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
pose proof Pair as(h0&a0&b0&Ptr&Al&Max&_).
assert(Top:Yn t h0)by(unfold Yn;rewrite Gl;exact Ptr).
split;[|split;[exact(Yy2 s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns M Mem Gl D B owned Gr)|split]].
- refine(YQ5 written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s t h0 h0 _ Layout(proj2 Gr)M Ptr Top Al(conj(N.le_refl _)Max)_ D B _);[intros k _;rewrite Gl;reflexivity|intros c _;rewrite Mem;reflexivity].
- pose proof Pair as(hp&a&b&H&A&Cap&_);assert(T:Yn t hp)by(unfold Yn;rewrite Gl;exact H).
exact(Yvn s t written second hp hp Pair H T A ltac:(lia)D B(fun c _ _=>f_equal(fun m=>m c)Mem)ltac:(lia)).
- intros;rewrite Mem;auto.
Qed.
  End jointloop.
End QcCz.
Module QcD0.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QqW QeN SiteTracker QJ.
Import QaN Qaq QpX Qlf QT Qab.
Import SourceSemantics Parameters.
Import QbG Q7a QbJk QcB QaV QcK QG.
Import Base Classical.
Import words.
Import Qdu QG QJ Qgk QT QcK Qxe.
Import QpX SiteTracker.
Import Q7a Qau Qaq.
Import asm.
Import Parameters.
Import QPR SiteTracker QE7 QeN Qr6 Qzs Qao Qaq QT QJ.
Import QTG Qau.
Import SourceSemantics.
Import Qab QbJl QbLW QiV Q7a QbJk.
Open Scope N_scope.
Example capture_selector_quote:Ye9 Yl5 Yfpg YmD=true.
Proof. vm_compute;reflexivity. Qed.
Example capture_warm_parents:collect_sites(Yjr Yfke)YmD=[Seq YRN Y64] /\ collect_sites(Yjr Yfkf)YmD=[YfkL] /\ collect_sites(Yjr warm_test)YmD=[YmD].
Proof. vm_compute;repeat split;reflexivity. Qed.
  Theorem Yhgq {F}(s u:state 64 F)site xs:lreach YmD s site u ->YN site(strlit "warm_address")xs ->exists ls body rt rv z,QJ.entry_call s(strlit "recover_authority")[Ytm]body ls rt/\ evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) /\ u=set_var(strlit "rec")rv(set_locals(locals s)z) /\ xs=[Var Local(strlit "rec")] /\rv<>ValWord(n2w 0).
Proof.
intros Path Here.
assert(Mark:Yfke site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];reflexivity. }
destruct capture_warm_parents as(P1&P2&P3).
destruct(ProofBatch0087.QbJk.Yfkd Yfke YmD s site u _ eq_refl P1 Path Mark)as(mid&Path2&Edge).
destruct(seq_child_cases _ _ _ _ _(Yur _ _ _ _ Edge))as[(-> & ->)|(-> &_)]; [|discriminate Mark].
destruct Here as[_ ->].
destruct(ProofBatch0087.QbJk.Yfkd Yfkf YmD s _ mid _ eq_refl P2 Path2 eq_refl)as(test&Path3&Guard).
destruct(ProofBatch0087.QbJk.Yfkd warm_test YmD s _ test _ eq_refl P3 Path3 eq_refl)as(before&Prefix&Bind).
pose proof(Yfrv YmD s before ltac:(intros g b0 Eq;rewrite(proj1(proj2(proj2 selection_ast)))in Eq;discriminate Eq)Prefix)as ->.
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
End QcD0.
Module QcD1.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QqW QeN SiteTracker QJ.
Import QaN QpX Qlf QT Qab.
Import SourceSemantics Parameters.
Import QcK.
Import Base Classical.
Import words.
Import Qdu QJ QT QcK Qxe.
Import QpX SiteTracker.
Import Qau.
Import asm.
Import Parameters.
Import QPR SiteTracker QE7 QeN Qr6 Qzs Qao QT QJ.
Import QTG Qau.
Import SourceSemantics.
Import Qab QiV Qxe Qke QcK.
Import Qlf.
Import QpX SiteTracker QSM.
Import Qbb Qat Qao.
Import QbLW.
Open Scope N_scope.
Lemma Yhgr f:Yfpg f=true ->f=strlit "recover_authority" \/f=strlit "warm_address" \/f=strlit "validate_authorization_checks".
Proof.
intros S;unfold Yfpg in S;cbn[map existsb]in S;repeat rewrite Bool.orb_true_iff in S;repeat rewrite bool_decide_spec in S.
destruct S as[E|[E|[E|E]]];[left;exact E|right;left;exact E|right;right;exact E|discriminate E].
Qed.
  End QcD1.
Module QcD2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QCX QaI Qag Qjq Qai QmW QfQ QJ Qaf QG Qaj QQ QN QT Qac Qfp QbJ Qae Qad Qah QU Q9X QoN QaX Qa4 QjL Qt2 Qgm QdR QY Qbt Qx5 Qwo QHf Qlf QbS QbW Qb3T QDE QZF Qfi QgI QaC Qg2 Qat Qbs Qbj Qba QaT QcCr.
  Definition Yhgs {F}(s:state 64 F)msg:=exists bs pl rows n bo arr tx log buf ws dir floor(packet stop fence first:word 64)owns,registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\ YbG s msg/\88<=w2n bs/\w2n msg+176<=w2n packet/\ (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) /\ owns packet(w2n stop-w2n packet) /\w2n bs<=w2n arr+128/\w2n arr+128<=floor.
Theorem Yhgt {F}(start sc e w o:state 64 F)msg lower bo arr pl rows n bs c protected:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YcO sc ->lower<=clock sc ->Ya sc(strlit "m")msg ->YOR start sc bo arr pl rows n bs c protected ->reached YcO sc YhF e ->Yx e=Yx sc ->follows_route Y0y YhF e(YrI(strlit "process_message"))w ->Yx o=Yx w ->reached QG.entry_call start root_open o ->w2n bs<=w2n arr+128 ->Yhgs o msg.
Proof.
intros M B U P Rc Time Mc Cat Entry G0 Route Out Ro BsA.
destruct Cat as(tx&log&buf&dir&floor&fence&anchor&_&_&_&_&_&_&ArrF&_&Prior&Seed&Install&mv&first&Named&Warm&_).
unfold Ya in Named,Mc;rewrite Mc in Named;injection Named as<-.
destruct(Install msg first Warm)as(Tables&_);pose proof Tables as(top&old&fresh&warm&H&A&Cap&Bs&Tx&Fence&Msg&Top&_).
assert(Reg:Ypy sc msg).
{ apply(Ybdp start sc msg M);[|exact Rc|exact Mc].
intros en R Before;eapply(YLI start lower M B U P);[right;reflexivity|exact R|lia]. }
destruct(Y15 sc e msg(f_equal snd G0)Reg)as(hp&fp&sp&Ptr&Ord&Ext).
assert(Me:memory e=memory sc)by exact(f_equal fst G0).
assert(Ge:globals e=globals sc)by exact(f_equal snd G0).
pose proof(proj1 Ptr)as He;unfold Yn in H;rewrite Ge,H in He;injection He as<-.
assert(C:code e=Yi)by exact(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Rc Entry)).
change(follows_route(Ypg++[seq_first;conditional_no])YhF e(YrI(strlit "process_message"))w)in Route.
destruct(YG9 _ _ _ _ _ _ Route)as(r&mid&Pre&Tail).
destruct(YVy e mid r C Pre)as(_& ->).
pose proof(YecW _ _ _ Tail)as ->.
destruct(YMB e mid YdO top fp sp C Ptr Ord Pre)as(New&OrdNew&Grow&Keep).
assert(Mo:memory o=memory mid)by exact(f_equal fst Out).
assert(Go:globals o=globals mid)by exact(f_equal snd Out).
set(stop:=Yac top(n2w 96))in*.
assert(Keys:forall k,In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals o)k=FLOOKUP(globals sc)k).
{ intros k I;rewrite Go,<-Ge;exact(YA6 k(proj1(forallb_forall _ _)wrapper_catalog_globals k I)e mid YdO top fp sp C Ptr Ord Pre). }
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
pose proof(Y80 sc o top stop bs pl rows n bo arr tx log buf c dir floor fence first msg _(path_mapped _ _ _ _ M Rc)Tables Prior Frame Grow Keys)as(Runtime&_).
assert(Own:Yai(YM1(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)protected arr)top stop top(w2n stop-w2n top))by(right;auto).
destruct(Seed o top stop msg first _ Warm Frame(fun k I=>Keys k(or_intror(or_intror I)))Runtime Own)as(Scan&Index&_).
pose proof Runtime as(h&os&fs&ws&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
assert(Low:88<=w2n bs)by(exact(proj1(Bounds bs 80 ltac:(left;left;left;left;left;split;reflexivity)))).
exists bs,pl,rows,n,bo,arr,tx,log,buf,c,dir,floor,top,stop,fence,first;eexists;split;[exact Scan|split;[exact Index|split;[exact Low|split;[lia|split;[|split;[exact Own|split;[exact BsA|exact ArrF]]]]]]].
intros b len Reg0;left;left;exact Reg0.
Qed.
Import Qq9 QbIN.
  Theorem Yhgu input ctxt s0 k o ls rt t child lower msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start root_open o ->QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]YfJ ls rt ->evaluate(YfJ,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->Ya o(strlit "msg")msg ->Yhgs o msg ->Yhgs(set_var(strlit "child")(ValWord child)(set_locals(locals o)t))msg.
Proof.
intros D start U P Ro Enter Run Time Name(bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&packet&stop&fence&first&owns&Scan&Sep&Low&Room&Regions&Packet&BsA&ArrF).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Ro)as Mo.
pose proof(proj1 Scan)as(h&os&fs&warm&Ptr&A&Cap&_&_&_&Msg&Bound&_).
assert(Fit:w2n msg+176<=scratchStart)by(change(w2n h<=scratchStart)in Cap;lia).
destruct(YSU input ctxt s0 k o ls rt t child lower D U P Ro Enter Run Time msg Name Fit)as(_&Keep).
pose proof(Yap _ _ opening_heap_table(YfJ,set_locals ls(dec_clock o))(proj1 Mo)opening_heap_check _ t Run)as Heap.
assert(Ht:Yn t h)by(unfold Yn;rewrite Heap;exact Ptr).
assert(Names:Yfg3 o t).
{ intros key I;pose proof(proj1(forallb_forall _ _)YeDt key I)as Q;apply andb_true_iff in Q as[C B].
exact(Yap key _ C(YfJ,set_locals ls(dec_clock o))(proj1 Mo)B _ _ Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
set(prep:=set_var(strlit "child")(ValWord child)(set_locals(locals o)t)).
destruct(YHp o prep bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns h h Mo Scan Sep ltac:(apply Regions;right;auto)Ptr Ht A ltac:(lia)Names Dom Byte ltac:(intros a Old _;apply Keep;change(w2n h<=scratchStart)in Cap;lia))as(S&I).
exists bs,pl,rows,n,bo,arr,tx,log,buf,ws,dir,floor,packet,stop,fence,first,owns;auto 10.
Qed.
End QcD2.
Module Q2j.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QCX QaI Qai QZ QfQ QJ QG Qaj QQ QT Qfp QbJ Qah QU Qfx.
Import QSM Qxe SiteTracker.
Import QBb Qbv QbKS QlZ Qao Q55 QjQ QaL Qb1 Qib QhX Qmf Qaw QaX Qa4 Qgm QdR QaJ Qwo QHf Qlf Qat Qbs QaT QcD2 Qrt.
  Definition Yhgv {F}(start:state 64 F)lower:=forall sc,reached QG.entry_call start YcO sc ->lower<=clock sc ->exists bo arr pl rows n bs c protected,YOR start sc bo arr pl rows n bs c protected/\w2n bs<=w2n arr+128.
Lemma Yhgw {F}(start:state 64 F)lower:Yhgv start lower ->Yg3D start lower.
Proof.
intros W sc R L;destruct(W sc R L)as(bo&arr&pl&rows&n&bs&c&prot&Cat&_);exists bo,arr,pl,rows,n,bs,c,prot;exact Cat.
Qed.
Theorem Yhgx input ctxt s0 k o ls rt(t:state 64 HostMemory.HostMemory)child msg p e sc w lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->Yhgv start(lower+1) ->reached QG.entry_call start root_open o ->Ya o(strlit "msg")msg ->p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) ->QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]YfJ ls rt ->evaluate(YfJ,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) ->reached QG.entry_call start YcO sc ->Ya sc(strlit "m")msg ->Yx e=Yx sc ->follows_route Y0y YhF e(YrI(strlit "process_message"))w ->Yx w=Yx o ->reached YcO sc YhF e ->reached(YrI(strlit "process_message"))w YaA p ->lower+1<=clock p ->Yhgs p msg/\ (exists bs pl rows n bo arr tx log buf fence first,Yam p bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first) /\ YH child/\Ydq t child msg/\Ybi p child msg/\YRR t child 168 264/\YRR t child 176 272.
Proof.
intros D start U P Warm Ro Name Ep Enter Run Rc Mc Gc Route Gw CE WP Tp.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Tt:clock p=clock t)by(rewrite Ep;reflexivity).
assert(T:lower<=clock t)by lia.
pose proof(Yay _ _ _ _ WP);pose proof(YOg _ _ _ _ _ Route);pose proof(Yay _ _ _ _ CE).
assert(Early:lower+1<=clock sc)by lia.
destruct(Warm sc Rc Early)as(bo&arr&pl&rows&n&bs&c&prot&Cat&BsA).
pose proof(Yhgt start sc e w o msg(lower+1)bo arr pl rows n bs c prot M(Yab _ _ _ D)U P Rc Early Mc Cat CE Gc Route(eq_sym Gw)Ro BsA)as Scan.
pose proof(Yhgu input ctxt s0 k o ls rt t child lower msg D U P Ro Enter Run T Name Scan)as ScanP.
rewrite<-Ep in ScanP.
destruct(Y1K input ctxt s0 k o ls rt t child lower D U P Ro Enter Run T)as(_&Fr&_).
assert(Open:Ydq t child msg/\Y8(memory t)child 176=Y8(memory t)msg 160/\YRR t child 168 264/\YRR t child 176 272).
{ destruct Scan as(base&pl0&rows0&n0&bo0&arr0&tx&log&buf&ws&dir&floor&packet&stop&fence&first&owns&S&_).
pose proof(proj1 S)as(h&os&fs&ws0&Ptr&A&Cap&_&_&_&Bound&End&_).
pose proof(Yfmo o base tx msg fence first owns(proj1 S))as Handles.
destruct(Handles 152(or_introl eq_refl))as(tab&Slot&Fit).
assert(Tabs:forall i,i=152 \/i=160 ->w2n(Y8(memory o)msg i)+32<=scratchStart).
{ intros i I;destruct(Handles i I)as(q&Cell&Bounds);unfold Y8;unfold Yj in Cell;rewrite Cell;change(w2n q+32<=scratchStart);lia. }
assert(Sized:w2n msg+176<=scratchStart)by(change(w2n h<=scratchStart)in Cap;lia).
exact(YdD0 input ctxt s0 k o ls rt t child lower D U P Ro Enter Run T msg tab Sized Name Slot Tabs). }
destruct Open as(Hd&L176&S168&S176).
assert(Mem:memory p=memory t)by(rewrite Ep;reflexivity).
split;[exact ScanP|split;[|split;[exact Fr|split;[exact Hd|split;[|exact(conj S168 S176)]]]]].
- destruct ScanP as(bs0&pl0&rows0&n0&bo0&arr0&tx&log&buf&ws&dir&floor&packet&stop&fence&first&owns&S&_&_&_&Cover&_).
exists bs0,pl0,rows0,n0,bo0,arr0,tx,log,buf,fence,first.
exact(YdZ p bs0 tx msg fence first owns _ Cover(proj1 S)).
- unfold Ybi;rewrite Mem;split;[|exact L176].
destruct Hd as(tab&_&C1&C2);unfold Y8;unfold Yj in C1,C2;rewrite C1,C2;reflexivity.
Qed.
Theorem Yhgy input ctxt s0 k o ls rt(t:state 64 HostMemory.HostMemory)child msg p e sc w lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->Yhgv start(lower+1) ->reached QG.entry_call start root_open o ->Ya o(strlit "msg")msg ->p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) ->QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]YfJ ls rt ->evaluate(YfJ,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) ->reached QG.entry_call start YcO sc ->Ya sc(strlit "m")msg ->Yx e=Yx sc ->follows_route Y0y YhF e(YrI(strlit "process_message"))w ->Yx w=Yx o ->reached YcO sc YhF e ->reached(YrI(strlit "process_message"))w YaA p ->lower+1<=clock p ->YbW p msg 152 ->YbW p msg 160 ->Yhgs p msg/\YH child/\Ydq t child msg/\ exists bs pl rows n bo arr tx log buf fence first,Ykx p bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first child.
Proof.
intros D start U P Warm Ro Name Ep Enter Run Rc Mc Gc Route Gw CE WP Tp L152 L160.
destruct(Yhgx input ctxt s0 k o ls rt t child msg p e sc w lower D U P Warm Ro Name Ep Enter Run Rc Mc Gc Route Gw CE WP Tp)as(Scan& (bs&pl&rows&n&bo&arr&tx&log&buf&fence&first&RM) &Fr&Hd&Links&_).
split;[exact Scan|split;[exact Fr|split;[exact Hd|]]].
exists bs,pl,rows,n,bo,arr,tx,log,buf,fence,first.
exact(Yf5u p child bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first RM Fr Links L152 L160).
Qed.
End Q2j.
Module QcD3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QaT Qau Qbs Qlf QCX QaI Qai QfQ QJ QG Qaj QQ QT Qfp QbJ Qah QU Qfx QaJ QaG.
Import QSM Qxe SiteTracker.
Import Qaw Qwo QdR Qgm Qa4 QaX QBb QbKS QlZ Qao QhX QmW Qmf Qat QcCr QcCu Q2j QcD2.
Import QZ.
Import ffi.
Import Qaw QaI Qa5 FrameIterationWork.
Import QaR Qbr Qkh Qaj Qdu QaJ QU.
Import Qoj QaG SiteTracker QbO QwG.
Import Qxp QUQ QPW QhK QZ QT Qao Qai Qob QJ Qab QG Qjd Qjt QQ Qah Qng QjS.
Import Base.
Import SourceSemantics.
Import QT QU Qah QQ QbO Qai QJ QG QZ Qao QaG QjS QcK Qaj.
Import Parameters.
Import extra.
Import Q1p QZE QcK Qxe QFK Qa6 Qaw.
Import QbE7 QbB3 QbB0 QAA Qo0 QbB2 Qai Qab QbO.
Import Qjd SiteTracker.
Import Qjt QjS QaG QQ Qdu Qaj QG QJ QT QUQ Qao QZ Q9b QnL QbQi QPW.
Import list.
Import Qgp QZB Q8q QbBW QbBX QbBZ Q92 QAA Qj6 Qo0 SiteEm.
Import QUQ QnL QbQd QbQe QbQf QbQg QbQh Qob Qoj Qo6 QoS QjS Qjt.
Import Qfx.
Import Qmf.
Import QbO.
Import QT QU QaP Qao QaG QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import QZ Qaj Qa6 QDw QtQ Qwf Qa3 QbF QPa Qgi Qkh Qbr QG Qaw QaR Qah Qj5 Qa5 Qer QaJ QAD Q5S Qai.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qkh Qg1 Qmo.
Import Q1p Qfx QZE QcK QG QQ QT QJ Qaw Qah QU QZ Qab QFK Qxe Qai.
Import QaG Qaj Q8S FrameIterationWork Qer Qgi QaI Qao.
Import Relations.
Import Qbr Qai QaJ Qa5 FrameIterationWork QU QaG Qer Qa3 QZ QaR QaI.
Import panSem.
Import QbF Qao QZ Qa3 Qab.
Import lemmas.
Import QT QU QQ QdP.
Import asm.
Import Qp5 Qa6 QlW.
Import QZ QjF QfC.
Import alignment.
Import Qr6 QEN Qsu Qcw.
Import QP5 QaG.
Import FrameIterationWork.
Import Qzs.
Import Qai QT QU QQ QZ Qao Qa3 QnV Qa6 Qa4 Qah QG QJ.
Import ProtectedGlobal Qau Qa7.
Import Qmf Qab Qaj QK1 QaN QIs QCE.
Import Qbr.
Import finite_map alist.
Import QT QJ QU QO2 QG QPC Qof Qsu QbJ QZ Qao QBm Qaj QQ Qcw Qr6 Qj5 QUU QEN.
Import Qa5 FrameIterationWork.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qmo QG QuM Qjf QbX Qe7 QSX.
Import Qa5 FrameIterationWork Qvv QyQ QZ QaR QfC.
Import Qa3 QfQ Qgi.
Import ProtectedGlobal.
Import QaJ Qke QiY QU QQ QT QJ.
Import alist.
Import panProps.
Import Qf1 Qva.
Import QBE Qsu Qy8 Qa5 QBf QBF QCt.
Import QlW.
Import MessageFields.
Import QGW.
Import QIH QJd QuP QbY.
Import Qet QRx.
Import QUR Qgi QbF QAk.
Import BBJump.
Import BBSwap.
Import BBPc.
Import QgA QV5.
Import BBCopy.
Import Qdu QpX QRT QyY Qb5f Q9O Q9u Qb5g Qb5h QCz.
Import Qcw Qkc QcF Q2i QcK QtQ.
Import QQ3.
Import QPR QTG QE7 Qr6 Qzs Qj6 Qke QT QU QaP Qao.
Import QZ QaG Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import Qaj Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QG QKw QdR Qhl Qah QaJ Qeg Qai Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import Qaw QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX Qa4 QgU QbX Qa7 QK6 Qp8 QKu.
Import words alignment.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 QfQ Qa3 Qgm Qwo QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import Qgp QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import QZ Qeg.
Import Classical.
Import Qkz.
Import QvH QDr QLG QCA.
Import Qww Qm6 FirstDirectRows Qat Qha.
Import Qiq QSz QaT QjZ QRp QRT Qbs.
Import QbY QuP.
Import SiteEm QiY PlacedSites HandlerFam3 Qul CoreSites2 QiQ QuG QjF Qn5 QqW Qws QoA Qo0 CoreSites3 Qro Qj6 Qgp.
Import QIe LinDom LinRel.
Import QEg QbR1.
Import QRs.
Import Qeg.
Import Q73 QbRb.
Import Qada.
Import Qom QaMh QCy QAm.
Import Qdu QcK Qaqp QwG.
Import QPR SiteTracker QE7 QeN Qr6 Qzs.
Import Qau Qke QiV QTG Qai Qbr QdR Qof QaX QaJ QaG Qgq QGW.
Import Q4O.
Import QyQ.
Import FrameIterationWork Qer QfQ.
Import Qvv.
Import ProtectedGlobal.
Import Qaj QaI QG Qah QD2 QaP.
Import QDw Qwf Qa5 Qgi QtQ Q8C QbJ Qcw Qa3 Qj5 QbF Qaw QdP QlW.
Import QaR QfC Qqm QJ.
Import Qbb QU Qao QZ Qa6 QT Qnr QQ Qab Q2b QPh.
Import SourceAllocation.
Import QUR.
Import QhC Qlf QiQ Qom.
Import QeN Q1B.
Import QlW QjF.
Import QaP Qa6.
Import QBm MessageFields.
Import Qxp Qjt Qjd QjS QaG.
Import QD2 Q2b QkI QRx Qwf.
Import QAk QbF Qng QPW.
Import QtQ Qbr QbO.
Import QfJ Qgi Qa5 Q8R QZ6 QgA QmF QV5.
Import SiteTracker.
Import Qj5.
Import FrameIterationWork.
Import Qa9F Qa3 Qao QEN Qa3D.
Import QbF4 QbY QSX.
Import Qh8 Qhl Qgm QdR QbJ Qbb Qha.
Import Qat.
Import Qai.
Import QT QJ QaN Qc4 ProtectedGlobal.
Import QQ QaX Qa4 Qah QaT QG Qaw QZ QU Qaj QgU QaJ QbX Qab Qau Qfq Qa7 Qbs.
Import Ast HostMemory.
Import QIs Qadt.
Import Qha.
Import Qnr Qau Qa7.
Import QaP QhS Qeg Qms Qai Qhi Qgq Qj0 Qh8 QaT.
Import QG QaN Qab QbO.
Import QaI Qaj QaJ Qc4 Qke QUR Qbs Qlf QeN QmF Qom.
Import QAk.
Import Qaw Qah QPa.
Import ProtectedGlobal.
Import FrameIterationWork Qer.
Import Qdu QkI QfJ Qwf QT QU QZ Qao QQ Qa6 QaG Qgi QtQ Qbb Qa3 Qarf QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Qg1 Qmo.
Import QZ6.
Import QbCW QbCa QbCZ QgA QbCR QbCg QoA QbCm QiQ Qarf Qet QeN QbDQ Qom.
Import QbDU QV5.
Import Qnr QlW.
Import Qiq.
Import QD2 Qr6.
Import QhS.
Import QXi.
Import QadT Qwf Qgi QbCA.
Import QbD4 QfJ QkI QbF.
Import Qjd Qjt Qaqt QjS QAk Qkh.
Import QgU Qfq Qa7.
Import Qa3 QnV QK1.
Import QUg QtQ.
Import Q6q.
Import Qgq QiY.
Import Qy8 QaCo QhC Qai.
Import QacZ QIs.
Import ReachReturning Q0g.
Import Qa6.
Import QO7.
Import Qgv QyQ.
Import ReachKey.
Import Qke QDC QaMp.
Import Qzs.
Import QbS7 QCE.
Import QbS8 Qmf Qbr QaR.
Import QbC7 QbC6 Qcw.
Import Q8R QbCJ.
Import BBCall QbC9.
Import Qbs.
Import Qc4 ProtectedGlobal.
Import QbX.
Import QbY.
Import QtL.
Import SiteTracker.
Import Qh8.
Import Qha.
Import Qof QUp QaP Qhi Qeg Qhl Qj0 QBb.
Import FrameIterationWork.
Import QTO Qf1 QqB Qbb Qer Qvv Qa5.
Import QFK Qxe QaMx.
Import QbO.
Import Qgm.
Import QlZ.
Import QCX.
Import QaX Qah QaT Qaw.
Import Qau.
Import QmW Qfp Qfx.
Import QKQ QN1.
Import Qat.
Import QaI QhK QfQ QbJ QaN Qa4 QdR Qb11 QcCm QaJ.
Import Qab Qaj Qdu QWs QU QJ QQ QG QT QcK QjA QaG QhX Qao QZ QcCu Q2j QcD2.
Theorem Yhgz input ctxt s0 k o ls rt(t:state 64 HostMemory.HostMemory)child msg p e sc w lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->Yhgv start(lower+1) ->Yhgm start(lower+1) ->reached QG.entry_call start root_open o ->Ya o(strlit "msg")msg ->p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) ->QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]YfJ ls rt ->evaluate(YfJ,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) ->reached QG.entry_call start YcO sc ->Ya sc(strlit "m")msg ->Yx e=Yx sc ->follows_route Y0y YhF e(YrI(strlit "process_message"))w ->Yx w=Yx o ->reached YcO sc YhF e ->reached(YrI(strlit "process_message"))w YaA p ->lower+1<=clock p ->Yhgs p msg/\YH child/\Ydq t child msg/\ (exists bs pl rows n bo arr tx log buf fence first,Ykx p bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first child) /\ YbW p msg 152/\YbW p msg 160/\YE p child/\Yj p child 112=Word msg.
Proof.
intros D start U P Warm Links Ro Name Ep Enter Run Rc Mc Gc Route Gw CE WP Tp.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Tt:clock p=clock t)by(rewrite Ep;reflexivity).
assert(T:lower<=clock t)by lia.
pose proof(Yay _ _ _ _ WP);pose proof(YOg _ _ _ _ _ Route);pose proof(Yay _ _ _ _ CE).
assert(Early:lower+1<=clock sc)by lia.
destruct(Warm sc Rc Early)as(bo&arr&pl&rows&n&bs&c&prot&Cat&BsA).
destruct(Links sc msg Rc Early Mc)as(L152&L160).
pose proof(Yhgd start sc e w o msg(lower+1)bo arr pl rows n bs c prot M(Yab _ _ _ D)U P Rc Early Mc Cat CE Gc Route(eq_sym Gw)Ro)as Scan.
assert(Sized:w2n msg+176<=scratchStart).
{ destruct Scan as(base&pl0&rows0&n0&bo0&arr0&tx&log&buf&ws&dir&floor&packet&stop&fence&first&owns&S&_).
pose proof(proj1 S)as(h&os&fs&ws0&Ptr&A&Cap&_&_&_&Bound&End&_).
change(w2n h<=scratchStart)in Cap;lia. }
destruct(YSU input ctxt s0 k o ls rt t child lower D U P Ro Enter Run T msg Name Sized)as(K112&MemT).
destruct(Y1K input ctxt s0 k o ls rt t child lower D U P Ro Enter Run T)as(_&_&Ev&_).
destruct(evaluate_invariants _ _ _ _ Run)as(DomT&_&ByteT&_).
destruct(Yhgl start sc e w o t p msg(lower+1)bo arr pl rows n bs c prot child M(Yab _ _ _ D)U P Rc Early Mc Cat CE Gc Route(eq_sym Gw)Ro L152 L160 DomT ByteT MemT Ep)as(P152&P160).
destruct(Yhgy input ctxt s0 k o ls rt t child msg p e sc w lower D U P Warm Ro Name Ep Enter Run Rc Mc Gc Route Gw CE WP Tp P152 P160)as(S1&S2&S3&S4).
split;[exact S1|split;[exact S2|split;[exact S3|split;[exact S4|split;[exact P152|split;[exact P160|split]]]]]].
- unfold YE;rewrite Ep;exact Ev.
- rewrite Ep;exact K112.
Qed.
Import Qacy.
Import QaMx QZE QaJ QBb QCX.
Import Qa3.
Import Qyl QOH QQg Qaw QcF QbKS QjA Qat Qfx QlZ Qbs QaN QaI Qfp Qah Qai ProtectedGlobal.
Import Qhl QaG QSD QWs.
Import Qdu Qaj QcK.
Import QpX SiteTracker.
Import Qau Qa7 QaT QZ QQ QG QJ QU QT Qdr Qab QaP Qxe QbJ Qa4 Qao Qlf QbO.
  End QcD3.
Module QcD4.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QPD Qau Qa7 Qar Qlf QU QaD Qad Qae QOa QZ QQ QJ QcI Qca Q6q QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qae Qad QQ Qaj Qab QJ Q68 QcI Qau Qar Qp6 QaD QiQ QZ QU Qfj Qde Qbk.
Import alignment.
Import Qca Qay.
Import words.
Import QT QJ QaN Qc4 QU ProtectedGlobal.
Import Parameters.
Import Qaj QQ QgK QaX Qae Qad.
Import SourceSemantics.
Import Qe2 Qbk Qca QeE QaT Qc5 QZ QU Qdp Qaj QgU QaD QbX Qab Qay Qau Qfq QeV Qa0 Qa7 QcI QaL Qae Qar Qao Qcv QPD.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QU QaP Qao.
Import QZ Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Qaj Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA QaD Qc4 QKw Qhl Qyk Qjs Qeg Qgq Qof QhK QaL QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat Qay QKk QcQ QEz QeW Qdr Qju QDu Qez QFV QjH Qar Qa0 Qbk QaT Qau QK5 QaN QgK QaX Qe2 Qca QeE Qc5 Qdp QgU QbX QeV Qa7 Qde QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 Qsa QjD QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QHy Qe2 QhS Qms Qhi Qj0 Qnm Qh8 QlP Qnk QnZ Qn0 Qnl QdZ QoE Qjj Qp2 Qr1 QyK Qyw Qmp QxC QGe QGq QGr QGx QAV QAe Qzu.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl Qp6.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qv6 Qae QZ Qeg.
Import Classical.
Import QJ QU Qad QbJ Qkz QeN Qom.
Import QoA Qbk QDr Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import SiteTracker.
Import Qab QaQ Qcv QAt QQ QaD.
Import Qon Qiq QSz Qaj QaP QeE QaT Qc5 Qa0 QxC QjZ QCy QRp Qau Qae QvH.
Import Qar QaL Qoq Qbs QZ Qfj QcI Qao.
Import ffi.
Import QA1 Qc5 Qb14 Qb16 Q7X Qc4 QaN Qca QiG Qlf Qjj Qfj QPD Qat QDk Qa0 Qde QaT Qbk Qo9 Qju QIN QeW.
Import Q57 QbL1 QbL2 QbL3 Qawb Qdr QDN QFr Q2q Qau Qoq Qa7 Qar Qae QJ QZ Qad Qab QQ QT QU QaP.
Import QAt QaQ QaL QI0 Q9D QdZ QYd QbL4 QcI Qon QbL5 QbL6 QkZ QbL8 Q68 Qcv QWX.
Import pan_commonProps.
Import Qay QeW Qat Qju Qau Qog QeV Qfq QTZ QaP Qca Qdr QZ QT QU Qiq QQ Qab QJ QaL Qar Qae Qad Qbk Qde Qa0 Qa7 QaQ QkZ QBq Qoq.
Import Qcv QaT QbLI QbL6 QVq.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
  Theorem Yhh0 {F}(s t:state 64 F)child r hp a ret bs tx msg fence first(owns:word 64->N->Prop):mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yj s child 168=Word(Yq r) ->Ya s(strlit "addr")a ->YaR s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Yav r<=24 ->aligned 3 a ->w2n a+24<=w2n hp ->Yau(fun b len=>b=a/\len=24)r ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->Yj s msg 152=Word(Yq r) ->YZ s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->YZ t bs tx msg fence first owns/\(forall b len a0,owns b len ->YA b len a0 ->memory t a0=memory s a0).
Proof.
intros M Ev Slot Ha Tr H Al Lim Bytes Aa Ka Ap Run S152 RT Bo To Fo.
destruct warm_address_facts as(Bd&Tset).
rewrite Bd in Run.
pose proof(fun Hf=>YaE _ _ s t ret Hf Run)as RS;destruct(RS eq_refl)as(u&Call&Rt).
destruct(call_none _ _ s u Call)as(b&ls&rt&v&z&En&Body&Eu).
destruct(Yds s(strlit "htab_set")_ b ls rt _ _ _ 0%nat(strlit "t") (panLang.Load One(Op asm.Add[Var Global(strlit "ev");panLang.Const(n2w 168)]))(proj1 M)En Tset eq_refl eq_refl)as(tab& -> &Etab&Ht).
destruct(Yds s(strlit "htab_set")_ _ ls rt _ _ _ 1%nat(strlit "key")(Var Local(strlit "addr"))(proj1 M)En Tset eq_refl eq_refl)as(kw&_&Ek&Hk).
destruct(Yds s(strlit "htab_set")_ _ ls rt _ _ _ 2%nat(strlit "value")(panLang.Const(n2w 1))(proj1 M)En Tset eq_refl eq_refl)as(vw&_&_&Hv).
cbn[eval lookup_kvar]in Ek;unfold Ya in Ha;rewrite Ha in Ek;injection Ek as<-.
assert(Etr:tab=Yq r).
{ pose proof(Yebt s _ child 168 tab Ev Etab)as Sl;rewrite Slot in Sl;injection Sl as E0;exact(eq_sym E0). }
subst tab.
set(e2:=set_locals ls(dec_clock s))in*.
assert(Me2:mapped e2)by exact M.
assert(Tr2:YaR e2 hp r)by exact(Yid s e2 hp r eq_refl eq_refl eq_refl Tr).
assert(H2:Yn e2 hp)by exact H.
pose proof(Ygj(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(panLang.Const(n2w 0)))eq_refl u t _ ltac:(rewrite Eu;exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)(proj1 M)))Rt)as Dt.
destruct(evaluate_invariants _ _ _ _ Body)as(Dz&_&Bz&_).
destruct(evaluate_invariants _ _ _ _ Rt)as(Dt' &_&Bt' &_).
assert(Mt:memory t=memory z)by(pose proof(f_equal fst Dt)as E0;cbn in E0;rewrite E0,Eu;reflexivity).
assert(Gt:globals t=globals z)by(pose proof(f_equal snd Dt)as E0;cbn in E0;rewrite E0,Eu;reflexivity).
assert(Dmt:memaddrs t=memaddrs s)by(rewrite Dt',Eu;exact Dz).
assert(Bmt:be t=be s)by(rewrite Bt',Eu;exact Bz).
assert(Strong:forall h target,Yn e2 h ->Ybj e2 h target ->Yq target=Yq r ->YaR e2 h target/\YpJ(Yq target)h(array_keys(table_arrays_at target))(array_nodes(table_arrays_at target)) (array_order(table_arrays_at target))(Yc9(table_arrays_at target))(table_stride target)a(Yav target)).
{ intros h target Hh Rt0 Ad.
assert(Eh:h=hp)by(unfold Yn in Hh,H2;rewrite H2 in Hh;injection Hh as ->;reflexivity);subst h.
assert(Et:target=r)by exact(eq_sym(Ya8 e2 hp hp r target(proj1 Tr2)Rt0(eq_sym Ad)));subst target.
split;[exact Tr2|exact(Yebs hp r a 3 Aa ltac:(cbn;lia)ltac:(cbn;lia)Ap)]. }
assert(RT2:YZ e2 bs tx msg fence first owns).
{ destruct(YAc s bs tx msg fence first hp owns RT H)as(o0&f0&w0&_&_&_&_&Fr0).
exact(Fr0 e2 hp H2 Al(conj(N.le_refl _)Lim)eq_refl eq_refl eq_refl eq_refl(fun a0 _=>eq_refl)). }
destruct(Yfof e2 z bs tx msg fence first(Yq r)a vw v owns Bo To Fo Me2 RT2 S152 Strong Ht Hk Hv Body)as(Final&Frame&_).
pose proof Final as(hz&_&_&_&Hz&Az&Lz&_).
destruct(YAc z bs tx msg fence first hz owns Final Hz)as(o1&f1&w1&_&_&_&_&Fr1).
split.
- apply(Fr1 t hz);[unfold Yn;rewrite Gt;exact Hz|exact Az|split;[lia|exact Lz]|rewrite Gt;reflexivity|rewrite Gt;reflexivity|exact(eq_trans Dmt(eq_sym Dz))|exact(eq_trans Bmt(eq_sym Bz))|intros a0 _;rewrite Mt;reflexivity].
- intros b len a0 O C;rewrite Mt;exact(Frame b len a0 O C).
Qed.
End QcD4.
Module QcD5.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qau Qa7 Qlf QU Qae QZ QQ QJ QcI QaU Q6q QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qae QQ Qab QJ QcI Qau QiQ QZ QU.
Import alignment.
Import words.
Import QT QJ QaN Qc4 QU ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae.
Import SourceSemantics.
Import QaT QZ QU QgU QbX Qab Qau Qfq Qa7 QcI Qae Qao.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QU QaP Qao.
Import QZ Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal Qae.
Import QaU.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae QZ Qeg.
Import Classical.
Import QJ QU QbJ Qkz QeN Qom.
Import QoA QDr Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import SiteTracker.
Import Qab QaQ QQ.
Import Qiq QSz QaP QaT QjZ QCy QRp Qau Qae QvH.
Import Qbs QZ QcI Qao.
Import ffi.
Import QA1 Qb14 Qb16 Q7X Qc4 QaN QiG Qlf Q5a Qat QaT.
Import Qdr Qau Qa7 Qae QJ QZ Qab QQ QT QU QaP.
Import QaQ QcI QkZ.
Import pan_commonProps.
Import Qat Qfq Qiq Qab.
Import QkZ QBq.
Import Qdr Qae QaP.
Import SiteTracker ProtectedGlobal Qlf QJ.
Import QZA.
Import Qau QaQ QSM QcI.
Import QT QU QQ QdP Qp5 Qa6 QlW.
Import QZ QjF QfC Q5a QaU Qa7 Qao QbN0 QbMz QaT QbN1 QcD4.
Open Scope N_scope.
  Theorem Yhh1 {F}(s t:state 64 F)(child:word 64)o(bs tx msg fence first:word 64)(owns:word 64->N->Prop) (bsR plR rowsR nR boR arrR txR logR bufR fenceR firstR:word 64):mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) -> (forall key r,Ya s(strlit "addr")key ->Yj s msg 152=Word(Yq r) ->(forall hp,Yn s hp ->YaR s hp r) ->aligned 3 key/\Yau(fun b len=>b=key/\len=24)r/\forall hp,Yn s hp ->w2n key+24<=w2n hp) ->evaluate(Yh guestFn_warm_address,s)=(o,t) ->Yah o ->Yu1 s bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR child ->YZ s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->YZ t bs tx msg fence first owns.
Proof.
intros M Ev KeyP Run0 Fin PL RT Bo To Fo.
destruct(Yfu2 s t o(proj1 M)Run0 Fin)as(ret&Eo).
pose proof Run0 as Run;rewrite Eo in Run.
destruct(Yfu5 s t child ret bsR plR rowsR nR boR arrR txR logR(BuilderKeyBuffer bufR)msg fenceR firstR M Ev Run PL)as(r&S152&Slot&Bytes&TrR).
destruct(Yfu6 s t ret M Run)as(key&Ha).
destruct(KeyP key r Ha S152 TrR)as(Aa&Ap&Ka).
pose proof RT as(hp&_&_&_&H&Al&Lim&_).
exact(proj1(Yhh0 s t child r hp key ret bs tx msg fence first owns M Ev Slot Ha(TrR hp H)H Al Lim Bytes Aa(Ka hp H)Ap Run S152 RT Bo To Fo)).
Qed.
End QcD5.
Module QcD6.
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
Import QyQ.
Open Scope N_scope.
Import QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import QQ Qab QbK.
Local Opaque evaluate.
Import QaI Qaf QG.
Import SourceSemantics.
Import Qah Qbz Qaq QbK QhK Qdu Qao.
Import asm.
Import panLang.
Import Parameters.
Import QCS QbK Qah Qaw.
Import SourceSemantics Parameters.
Import QFK Qxe QWs QaP Qhl QaMp QeC QhD.
  Theorem YTO input ctxt s0 k(en z:state 64 HostMemory.HostMemory)addr v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_acct_empty)en ->scratchStart<=w2n addr ->evaluate(Yh guestFn_acct_empty,en)=(Some(panSem.Return v),z) ->memory z addr=memory en addr.
Proof.
intros D start At Floor Body.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(YLm _ _ _ _ _ _ _ _ _ _ At Body)as(vs&b&ls&rt&val&mid&last&A&L&Re&Make&_&Tail&Close).
lazymatch type of A with extra.OPT_MMAP _ ?xs=_=>assert(Site:YN(Yh guestFn_acct_empty)(strlit "acct_new")xs)by(split;reflexivity)end.
lazymatch type of Site with YN _ _ ?xs=>assert(Entry:QJ.entry_call en(strlit "acct_new")xs b ls rt)end.
{ exists vs;split;[exact A|split;[exact L|eapply Yao7;exact Body]]. }
assert(G:Yil start(strlit "empty_trie_root"))by(change(Yil s0(strlit "empty_trie_root"));eapply(Y3t _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]).
pose proof(YboA start en _ _ b ls rt addr M(Yab _ _ _ D)G At Site Entry Floor)as Foot.
pose proof(YhB _(set_locals ls(dec_clock en))addr C Foot(_,_) (reached_root _ _) (Qbz.checked_callee _ _ _ _ _ _ C Entry)_ _ Make)as Keep.
change(memory(Yl z)addr=memory en addr);rewrite Close,(Yj6 _ _ _ _ Tail);exact Keep.
Qed.
End QcD6.
Module QcD7.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDk Qg0 Qau Qa7 Qar Qae Qaa QcJ QbC Qa0 Qde QbA QaT Qbk QZ QQ QJ Qab QU Qad QT QN Qo9 Qju QlK Q5K Qdr QbW QFr.
Import alignment.
Import QAt QaL QaC QHM QbS QIN QkZ QpU QeW QI0 QYd Qct Q57 Qfi Qb4B QdZ QeJ Qb4A QbL1 QbL2 QbL3.
Import words alignment.
Import Qawb Qg0 Qau Qa7 Qar QlK Qdr Q5K QDN QFr QQ QN QT QJ QU Qae Qad Q2q QaL Qct.
Import Parameters.
Import Qau Qoq Qa7 Qar Qae QJ QZ Qad Qab QQ QN QT QU QaP.
Import QAt QaL QaC QHM QbS QI0 Q9D Qct QdZ QYd QpU QbL4 QbL5 QbL6 QkZ Q2C QbL8 Qk3 QRE.
Local Opaque evaluate Yi guestAst.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
  Theorem Yhh2 {F}(s t:state 64 F)(X:word 64->N->Prop)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(owns:word 64->N->Prop):let regular:=YdC(Ybz bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->Yxn s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns X ->List.In spec tx_rows ->YemM s spec dst ->Yj s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcJ key(record_key_size spec)x ->exists b len,owns b len/\YA b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) -> (exists hp row,Yn t hp/\Yq row=dst/\YaC t hp row) /\ (forall h,Yn s h ->exists top,Yn t top/\aligned 3 top/\w2n h<=w2n top<=w2n Yy) /\ Yxn t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns X/\ forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M Init Tin Supported D Fits Q Dst Key Value Run.
pose proof(proj1 Init)as Runtime.
assert(Cat:Yzq s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)).
{ exact(proj2(Y0b s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(Yd6 s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns _ Init))). }
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(YemN s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns BsO TxO FenceO M(proj1 Init)Cat Tin Supported D Fits Q Dst Key Value Run)as(FinalRuntime&Protected&WarmRead).
destruct Init as[(h&os&fs&warm&Ptr&Al&Limit&BsFit&TxFit&MF&Fst&Top&Bs&Ts&Bl&Tr&Warm&Gr&ND&Bounds) (hp&parts&records&zones&old&fresh&index&H&Dir&Block&Tx&Group&Strong&SX&IndexName&IndexWidth&IndexOrder&IndexReady&IndexApart&IndexBuf&IndexCatalog&Floor&Bound&Regions&Extra&IndexGap)].
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(OS:old=os).
{ apply(YhR s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(YhR s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/YV index b len).
assert(WithIndex:Ydc s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy&Apart);split;[exact Rdy|intros b len p bytes[O|Ix]Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I)))b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YU in*;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[O|Part];[exact(Bounds b len O)|].
destruct IndexReady as(L&W&Wide&Live);exact(YhH _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Ybo s tx _ _ spec Tx Tin)as(pre&item&post&FreshEq& ((_&Slot) &Size&_)).
set(front:=old++pre);set(peers:=front++post).
assert(ListEq:old++fresh=front++item::post)by(unfold front;rewrite FreshEq,<-app_assoc;reflexivity).
assert(Item:List.In item fresh)by(rewrite FreshEq;apply in_elt).
assert(Rdy:YaC s hp item).
{ destruct Supported as[Offset|AtTarget].
- exact(Strong item(in_or_app _ _ _(or_intror Item))(or_intror(ex_intro _(record_offset spec)(conj Offset Slot)))).
- apply AtTarget;[exact H|congruence|exact(proj1(proj1 Group item(in_or_app _ _ _(or_intror Item))))]. }
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yq item<>Yq q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yq front)(map Yq post)(Yq item)Unique);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
assert(Query:forall x,YcJ key(Yav item)x ->exists b len,YnK extended peers b len/\YA b len x).
{ rewrite Size;intros x W;destruct(Q x W)as(b&len&R&C);exists b,len;exact(conj(or_introl(or_introl R))C). }
assert(Fit:w2n key+Yav item<=dimword 64)by congruence.
destruct(Yeoj s t hp extended item peers key value directory parts records zones ret M ltac:(congruence)Key Value Query Fit Ne ExtBounds Dir Al Limit Rdy(YBZ s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)as(top&arrays&P&Align&Span&FinalDir&Growth&New&GrNew&SepNew&ReadCells&Keep).
set(more:=YwV parts hp top)in*.
set(new:=YdN item arrays)in*.
set(freshNew:=pre++new::post).
assert(NewList:old++freshNew=front++new::post)by(unfold front,freshNew;rewrite<-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(old++freshNew) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _)I)).
pose proof(YBZ t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->YA b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Bframe:YoE s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:YoE s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:YaC t top index).
{ destruct IndexReady as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yf3 s t hp top _ _ _(table_lanes index)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror Seg))Cell). }
split.
{ exists top,new;split;[exact P|split;[change(Yq item=dst);congruence|exact New]]. }
split.
{ intros h0 H0';unfold Yn in H0';rewrite H in H0';injection H0' as E0;subst h0;exists top;exact(conj P(conj Align Span)). }
split;[split;[exact FinalRuntime|]|exact Protected].
exists top,more,records,zones,old,freshNew,index;split;[exact P|split;[exact FinalDir|split]].
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(YV8 t tx _ pre item post arrays);rewrite<-FreshEq.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready&Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl(Reg b len O))R)).
*split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR];[exact New|].
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yq r)).
{ destruct Which as[OldR|(i&Off&SlotAfter)].
- now left.
- right;exists i;split;[exact Off|]. unfold Yj in*;rewrite<-SlotAfter;symmetry;apply(proj2 Tframe);unfold YA;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yf3 s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(YDf s t ret M Run(Yaf false)ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++intros b len p bytes[Prefix|[TxPart|(r&I&R)]]Part.
**exact(IndexApart b len p bytes(or_introl Prefix)Part).
**exact(IndexApart b len p bytes(or_intror(or_introl TxPart))Part).
**pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror Part)R);unfold YU in*;tauto.
++split;[exact IndexBuf|split;[exact(Y0P s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
**assert(Ext:forall b len,YcI parts records zones b len ->YcI more records zones b len).
{ intros b len((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B&T&C&K&S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
**split;[|exact IndexGap].
assert(MovePacket:YcI parts records zones packet(w2n stop-w2n packet) ->YcI more records zones packet(w2n stop-w2n packet)).
{ intros((p&size&Cover&L&R) &Sep);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep]. }
destruct Extra as((Packet&Heat) &Cov);split;[split;[now apply MovePacket|]|].
apply(Yeok s t hp top directory parts records zones more records zones msg Dir Growth(proj1 Span)Dom Byte Heat);[|exact(WarmRead hp)].
intros a C;apply(Protected fence(w2n first-w2n fence)a);[exact FenceO|unfold YA in*;lia].
intros b0 l0 Piece;apply Cov;exact(YwD s t hp top directory parts more records zones Dir(fun b1 l1 P1 a1 C1=>ReadCells b1 l1 a1 P1 C1)b0 l0 Piece).
Qed.
End QcD7.
Module QcD8.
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
Import QT QJ Qom.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Qau Qa7 Qar Qlf QJ Q6q QT.
Import lemmas.
Import QT Qab QJ Qau Qar QiQ.
Import alignment.
Import QT QJ QaN Qc4 ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT QgU QbX Qab Qau Qfq Qa7 Qar Qao.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu Qar QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qnm Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qeg.
Import Classical.
Import QbJ Qkz QeN Qom.
Import QoA QDr Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qha.
Import SiteTracker.
Import Qiq QSz QjZ QCy QRp QvH.
Import Qbs.
Import Qao QA1 Qb14 Qb17 Qb16 Qb1L Q7X Qc4 QaN QiG Qlf Qat QaT.
Import Qdr Qau Qa7 Qar QJ Qab QT QaP.
Import QaQ QRE QkZ.
Import pan_commonProps.
Import Qat Qau Qfq QaT QaP Qdr QT Qiq Qab QJ Qar Qa7 QaQ QkZ QBq.
Import QRE.
Open Scope N_scope.
    Lemma Yhh3 {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns owns' X:YZ s bs tx msg fence first owns' ->Yxn s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->Yxn s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns' X.
Proof. intros R(_&P);exact(conj R P). Qed.
Import Qar Qau Qa7.
  Lemma Yhh4 r(base:word 64)(bytes:N):Yau(fun c k=>c=base/\k=bytes)r ->YoF base bytes(Yq r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r)) (Yc9(table_arrays_at r))(Qau.table_stride r).
Proof.
intros A;unfold YoF.
split;[exact(A base bytes _ _(conj eq_refl eq_refl)(or_introl(conj eq_refl eq_refl)))|].
split;[exact(A base bytes _ _(conj eq_refl eq_refl)(or_intror(or_introl(conj eq_refl eq_refl))))|].
split;[exact(A base bytes _ _(conj eq_refl eq_refl)(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))|].
exact(A base bytes _ _(conj eq_refl eq_refl)(or_intror(or_intror(or_intror(conj eq_refl eq_refl))))).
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
Import QT QJ Qom.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Qau Qa7 Qlf QZ QJ Q6q QT.
Import lemmas.
Import QT Qab QJ Qau QiQ QZ.
Import alignment.
Import QT QJ QaN Qc4 ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT QZ QgU QbX Qab Qau Qfq Qa7 Qbh QaC Qao.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QaP Qao.
Import QZ Qer QaI FrameIterationWork QJ Qab QaC.
Import Qbs ProtectedGlobal.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qbh Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr QaZ Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import QZ Qeg.
Import Classical.
Import QbJ Qkz QeN Qom.
Import QoA QDr Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qha.
Import SiteTracker.
Import Qiq QSz QjZ QCy QRp QvH.
Import Qbs.
Import Qao QA1 Qb14 Qb16 Q7X Qc4 QaN QaZ QiG Qlf Qat Qbh QaT.
Import Qdr Qau Qa7 QJ QZ Qab QT QaP.
Import QaC QkZ.
Import pan_commonProps.
Import Qat Qfq Qiq.
Import QkZ QBq.
Import Qdr QaT QaP.
Import SiteTracker ProtectedGlobal Qlf QJ.
Import QZA.
Import QSM QjA QZ QhS QT Qa6 QaZ Qao Qbb Qgv Qab Qa7 Qau QXi Qha QaC Qbh.
Open Scope N_scope.
  Lemma Yhh5 {F}(s:state 64 F)(msg:word 64)wl:List.Forall2(YaU s msg)QaC.message_access_rows wl ->forall off r,(off=152 \/off=160) ->Yj s msg off=Word(Yq r) ->exists w,List.In w wl/\Yq w=Yq r.
Proof.
intros W off r Off S;unfold QaC.message_access_rows in W.
inversion W as[|? a1 ? tl RA Rest];subst;inversion Rest as[|? a2 ? e RB End];subst;inversion End;subst.
destruct RA as((Da&Sa) &_),RB as((Db&Sb) &_).
destruct Off as[-> | ->].
- exists a1;split;[left;reflexivity|];change(Yj s msg 152=Word(Yq a1))in Sa;rewrite S in Sa;injection Sa as E;exact(eq_sym E).
- exists a2;split;[right;left;reflexivity|];change(Yj s msg 160=Word(Yq a2))in Sb;rewrite S in Sb;injection Sb as E;exact(eq_sym E).
Qed.
  End QcD9.
Module QcDA.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qau Qa7 Qar Qlf Qae QJ Q6q QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qae Qab QJ Qau Qar QiQ.
Import alignment.
Import words.
Import QT QJ QaN Qc4 ProtectedGlobal.
Import Parameters.
Import QaX Qae.
Import SourceSemantics.
Import QaT QgU QbX Qab Qau Qfq Qa7 QaL Qae Qbi Qar Qao.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QaL QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu Qar QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae Qeg.
Import Classical.
Import QJ QbJ Qkz QeN Qom.
Import QoA QDr Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import SiteTracker.
Import Qab QaQ.
Import Qiq QSz QaP QaT QjZ QCy QRp Qau Qae Qey QvH.
Import Qar QaL Qbs Qbi Qao.
Import ffi.
Import QA1 Qb14 Qb16 Q7X Qc4 QaN QiG Qlf Qey Qat QaT.
Import Qdr Qau Qa7 Qbi Qar Qae QJ Qab QT QaP.
Import QaQ QaL QkZ.
Import pan_commonProps.
Import Qat Qfq Qiq.
Import QkZ.
Import QaL QaQ Qey.
Import SiteTracker ProtectedGlobal Qlf Qa7.
Import QZA.
Import Qau QT Qa6 QlW Qae Qbb QqB QaP QJ Qab Qhi QaT.
Import Qar Qars.
Import QatT Qdr QBq Qbi QWu QbMw.
Open Scope N_scope.
  Definition Yhh6(X:word 64->N->Prop)(hp kb:word 64)(b:word 64)(n:N):Prop:=band_region X 0 hp b n/\(w2n b+n<=w2n kb \/w2n kb+52<=w2n b).
  Import QbMw Qbb QaL Qey Qbi QWu QaQ QT QJ Qae Qab Qh8 Qhl QaX Qar Qa7 QaT Qau QSM.
    Lemma Yhh7 {F}(s:state 64 F)(bs tx msg fence first hp kb:word 64)owns old fresh warm:YZ s bs tx msg fence first owns ->owns kb 64 ->w2n bs+80<=w2n kb ->w2n kb+64<=w2n tx ->Yn s hp ->Ydc s hp owns((old++fresh)++warm) ->forall a,YiD bs tx msg((old++fresh)++warm)a ->w2n a+8<=w2n hp/\(w2n a+8<=w2n kb \/w2n kb+52<=w2n a).
Proof.
intros RT Own Lo Hi H G a At.
pose proof RT as(h&os&fs&ws&Ptr&_&Lim&L1&L2&L3&L4&L5&_).
pose proof(YmC s h hp Ptr H)as E;subst h.
unfold YiD in At;destruct At as[C|[C|[C|(r&b&len&I&Seg&C)]]];unfold YA in C;try solve[split;[lia|left;lia]|split;[lia|right;lia]].
destruct(proj1 G r I)as(R&Ap).
pose proof(Ap _ _ b len Own Seg)as Sa;unfold YU in Sa.
destruct R as(Bi&Wi&Si&Ri).
destruct(YcF s hp _ _ _ _ Ri Bi Si b len Seg)as(_&_&Hb).
split;[lia|destruct Sa;[right|left];lia].
Qed.
End QcDA.
Module QcDB.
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
Import QT QJ Qom.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Qau Qa7 Qlf Qae QJ Q6q QT.
Import lemmas.
Import QT Qae Qab QJ Qau QiQ.
Import alignment.
Import QT QJ QaN Qc4 ProtectedGlobal.
Import Parameters.
Import QaX Qae.
Import SourceSemantics.
Import QaT QgU QbX Qab Qau Qfq Qa7 Qae Qao.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qae Qeg.
Import Classical.
Import QbJ Qkz QeN Qom.
Import QoA QDr Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qha.
Import SiteTracker.
Import Qiq QSz QjZ QCy QRp QvH.
Import Qbs.
Import Qao QA1 Qb14 Qb17 Qb16 Qb1L Q7X Qc4 QaN QiG Qlf Qat QaT.
Import Qdr Qau Qa7 Qae QJ Qab QT QaP.
Import QaQ QkZ.
Import pan_commonProps.
Import Qat Qfq Qiq.
Import QkZ QBq.
Import Qdr QaT QaP.
Import SiteTracker ProtectedGlobal QJ.
Import QZA.
Import QaQ QjA Qae QhS QT Qa6 Qao Qbb Qgv Qab Qa7 Qau QXi Qha QSM Qlf.
Open Scope N_scope.
  Import QaQ.
  Lemma Yhh8 {F}(s t:state 64 F)(bs tx msg f g f2 g2:word 64)(P Q:word 64->N->Prop):YZ s bs tx msg f g P ->YZ t bs tx msg f2 g2 Q -> (forall h1 h2,Yn s h1 ->Yn t h2 ->w2n h1<=w2n h2) ->YZ t bs tx msg f g Q.
Proof.
intros(h1&_&_&_&H1&_&_&_&F1&F2&F3&F4&_)(h2&o&fr&w&H2&A&C&B1&_&_&_&_&Gb&Gt&Bl&Tl&Wl&G&N&Bd)Mono.
pose proof(Mono h1 h2 H1 H2)as Le.
exists h2,o,fr,w;split;[exact H2|split;[exact A|split;[exact C|split;[exact B1|split;[exact F1|split;[exact F2|split;[exact F3|split;[lia|]]]]]]]].
exact(conj Gb(conj Gt(conj Bl(conj Tl(conj Wl(conj G(conj N Bd))))))).
Qed.
Import QT QhS Qeg QJ Qms Qhi Qgq Qae Qj0 Qab Qh8 Qau QaP Qa7 Qao.
Import Parameters.
      End QcDB.
Module QcDC.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QH9 QI9 Qdr QQ QN QJ Qae QbA QbC Qa0 QaT QcJ Qau Qar Qay Qat QZ Qab QU QcQ QaP.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import Qa7.
Import Qp8 Qbb QI9.
Import panLang.
Import QT Qez Qct.
Local Abbreviation body:=(Yh guestFn_get_code).
Import Q47 QVl Qb2j Qb2u Qb2t Qb2s Qg0 QqV Qa0.
Section CodeSender.
Context {F:Type}(bs pl rows count bo arr tx log buf:word 64).
Variable extra:word 64->N->Prop.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Abbreviation regular:= (YdC(Ybz bs pl rows count log bo arr builder tx)tx).
Local Abbreviation row:= (Build_record_table 40 52 56 8).
Lemma Yhh9(s t:state 64 F)tab key value ret:YcH bs pl rows count bo arr tx log buf extra s ->Yj s tx 40=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+52<=dimword 64 -> (forall x,YcJ key 52 x ->exists b len,extra b len/\YA b len x) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall x,Yekx bs pl rows count bo arr tx log buf extra s x ->memory t x=memory s x.
Proof.
intros((hp&old&fresh&H&Al&Limit&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Group&Bounds) &Ext&Apart)Slot M T K V Fit Covered Run x Peer.
set(combined:=fun b len=>regular b len \/extra b len).
assert(Full:Yd1 s hp combined(old++fresh)).
{ split;[|exact(proj2 Group)];intros r I;destruct(proj1 Group r I)as(R&A).
split;[exact R|intros b len c k[O|E]Seg;[exact(A b len c k O Seg)|exact(Apart hp old fresh H Block Tx Group r I b len c k E Seg)]]. }
assert(Range:forall b len,combined b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp)by(intros b len[B|E];[apply Bounds|apply(Ext hp H)];assumption).
destruct(Peer hp old fresh H Block Tx Group)as(b&len&Own&Contained).
assert(Member:List.In row tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(Ybo s tx _ fresh row Tx Member)as(pre&item&post&Eq& ([_ Field] &Size&Str)).
change(Yj s tx 40=Word(Yq item))in Field;rewrite Slot in Field;injection Field as Addr.
rewrite Eq,app_assoc in Unique,Full.
destruct(YcxU s t hp combined(old++pre)item post key value ret Full Unique Range ltac:(rewrite Size;intros a Q;destruct(Covered a Q)as(c&n&E&C);exists c,n;split;[left;right;exact E|exact C])ltac:(rewrite Size;exact Fit)H Al Limit M ltac:(rewrite<-Addr;exact T)K V Run)as(_&_&_&_&_&_&Keep).
apply(Keep b len x);[|exact Contained].
destruct Own as[R|[E|(q&Q&Bytes&Seg)]];[left;left;right;exact R|left;right;exact E|right;exists q;split;[|exact Seg]].
rewrite Eq in Q;apply in_app_or in Q as[A|[Same|B]].
- apply in_or_app;left;apply in_or_app;right;exact A.
- subst q;change(Yav item=52)in Size;lia.
- apply in_or_app;right;exact B.
Qed.
Local Abbreviation layout:=(YcH bs pl rows count bo arr tx log buf extra(F:=F)).
Local Abbreviation addr:=(YD bs).
Lemma YhhA(s t:state 64 F)sender:mapped s ->layout s ->extra addr 64 ->w2n addr+64<=w2n tx ->Ya s(strlit "k")addr ->evaluate(Yd5 40 "k",s)=(None,t) ->query_owned extra sender ->YD7 s tx sender ->YD7 t tx sender.
Proof.
intros M Layout Own Bound Addr Run Q S.
pose proof Layout as((hp&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&_) &_).
assert(Member:List.In row tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(Ybo s tx tx_rows fresh row Tr Member)as(pre&item&post&Cut& (Slot&_)).
destruct(YlX s t 40 "k" tx(Yq item)addr(proj1 M)Ts Slot Addr Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Le:layout en)by(change(layout(Yl en));rewrite Entry;exact Layout).
assert(Se:Yj en tx(record_offset row)=Word(Yq item))by(change(Yj(Yl en)tx(record_offset row)=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Fit:w2n addr+record_key_size row<=dimword 64).
{ change(w2n addr+52<=dimword 64);pose proof(w2n_lt tx);lia. }
assert(Query:forall a,YcJ addr(record_key_size row)a ->exists b len,extra b len/\YA b len a).
{ intros a(j&J& ->);change(j<52)in J;exists addr,64;split;[exact Own|].
unfold YA;rewrite(Yov addr 52 j ltac:(pose proof(w2n_lt tx);lia)J).
assert(Al:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in Al;change(w2n addr mod 8=0)in Al.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
assert(Pe:Yn en hp)by(change(Yn(Yl en)hp);rewrite Entry;exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&E&_).
refine(Yeku s t tx sender _ D E _ S).
- change(FLOOKUP(globals(Yl t))(strlit "ts")=FLOOKUP(globals(Yl s))(strlit "ts")).
rewrite Exit,<-Entry;apply(proj1(YpM en fin hp rv Me Pe A Limit Body));right;left;reflexivity.
- intros r ks ns overlay R O View x Cell.
change(memory(Yl t)x=memory(Yl s)x);rewrite Exit,<-Entry.
apply(Yhh9 en fin(Yq item)addr(n2w 1)rv Le Se Me T K V Fit Query Body x).
change(Yekx bs pl rows count bo arr tx log buf extra(Yl en)x);rewrite Entry.
apply(Yekz bs pl rows count bo arr tx log buf extra(Yl s)sender r ks ns overlay ltac:(pose proof(w2n_lt hp);lia)Q R O View x Cell).
Qed.
End CodeSender.
End QcDC.
Module QcDD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ Qaf Qke QiY Qfx.
Import Parameters.
Import QT QJ Qaf QG QQ QC4 QBp Qad Qc4 Qdn Qd4.
Import alignment.
Import extra.
Import Qcm Qan Qaa QhK QaP QT QJ Qaf QG QQ QC4 QBp Qad Qc4 Qdn Qd4.
Import panSem.
Import Qad QQ QT QJ.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qaa Qf1 QaN Qas Qva QG.
Import Qke.
Import QJ Qaf ProtectedGlobal.
Import Qad Qan Qcm QhK QC4 QaP QaU.
Import list.
Import QT QJ Qaf QhK Qw6 QG QQ Qbb QaP Qad QbK QBp Qyp Qgq QWs QaI Qas Qaa.
Import SourceSemantics.
Import Qas QaU.
Import Qgq QT QJ QG QQ QaT Qad Qab Qaa Qh8 Qhl QaX QWs Qdu Qaf QaCl QhK QbJ Qc4 QaI Qw6.
Import Base.
Import QQ QG QJ Qaf QT Qas Qad Qan QC4.
Import ffi.
Import QyQ QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import QQ Qab QaI Qaf QG QaU QhK Qdu Qao Qaa QbK.
Import SourceSemantics Parameters.
Import Qw6 QFK Qxe QWs Qhl QaMp Qyp QaP QgU QaN QBp.
Import words alignment.
Import QhK Qke QbIO QbK QC4 QBp QaMp QaP QWs Qaqz Qaf Qgq QJ QaU QG Qad Qyp QT QQ QdP Qp5 Qa6 QlW.
Import Qaa Qas QjF QfC.
Import QbKR Qao Qaa.
Open Scope N_scope.
Lemma YhhB:w2n Yy<=scratchStart.
Proof. apply N.leb_le;vm_compute;reflexivity. Qed.
  Theorem YhhC {F}(start en t:state 64 F)child buf out(low:N)(sp:word 64):mapped start ->base_addr start=n2w sourceBase ->(forall k,List.In k YAP ->Yil start k) ->reached QG.entry_call start Ywv en ->YH child ->w2n buf+64<=w2n Yy ->w2n YG<=w2n Yy -> (forall p v,reached Ywv en p v ->FLOOKUP(globals v)YQu=Some(ValWord buf)) ->Yj9(Ylb low)en -> (forall v,reached(Yh guestFn_ws_get_account_optional)en YLh v ->Yb5 v Yc2 Yc1 YG) ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n child -> (forall v,reached Ywv en YwC v ->Y7 v) ->evaluate(Ywv,en)=(out,t) ->Yah out ->forall j,j=112 \/j=168 \/j=176 ->memory t(child+n2w j)%w=memory en(child+n2w j)%w.
Proof.
intros M B Roots Source(Lo&Hi&_)Lb Lf Nib Floor Lay Sp Cap Arenas Run Fin j Jj.
pose proof YhhB as HS.
assert(Off:w2n(child+n2w j)%w=w2n child+j).
{ apply Yo;change(dimword 64)with 18446744073709551616;assert(SE:scratchEnd<=18446744073709551000)by(apply N.leb_le;vm_compute;reflexivity);destruct Jj as[->|[->| ->]];lia. }
pose proof(YJ _ _(proj1 M)_ _ Source)as C.
apply(Yfmj en t _ buf out low C);[lia|lia|lia|exact Nib|exact Floor|exact Lay| |exact Run|exact Fin].
apply(witness_decoder_high start en _ sp M B Roots Source Sp);[lia|lia|exact Arenas].
Qed.
End QcDD.
Module QcDE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdu QJ Qgk QT QcK.
Import words alignment.
Import SourceSemantics Parameters.
Import Qyl QcK QOH QQg QcF QbKS QjA Qat Qfx Qbs QaN Qab QJ QT QaI Qfp ProtectedGlobal.
Import Qhl QSD QWs Qao Qxe Qlf QFK QSM.
Import alignment.
Import QT QJ QaN Qc4 ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import QgU QbX Qab Qau Qfq.
Import Qbs Qa7 Qao.
Import panSem.
Import Qau Qa7 Qlf QJ Q6q QT.
Import extra.
Import QT Qab QJ Qau QiQ Qao.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qeg.
Import Classical.
Import QJ QbJ Qkz QeN Qom.
Import QoA QDr Qao Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import SiteTracker.
Import Qab.
Import Qiq QSz QaP QaT QjZ QCy QRp Qau QvH.
Import ffi.
Import QA1 Qb14 Qb16 Q7X Qc4 QaN QiG Qlf Qat QaT.
Import Qdr Qau Qa7 QJ Qab QT QaP.
Import QkZ.
Import pan_commonProps.
Import Qat Qfq Qiq.
Import QkZ.
Import QZA.
Import QWs QjA QcK Qb0l Qb3g QaN.
Import ProtectedGlobal.
Import Qa6 QlW QqB QaP Qhi.
Import Qars.
Import QatT Qdr QBq Qbb Qh8 Qhl.
Import QaT.
Import QSM Qxe Qnr Q7X Qlf Qau Qa7 QbJB Qgk Qab QFK QaX QIm Qb1e QoA Qb1h Qb1a Qeg.
Import QT QJ SiteTracker.
Import QE7 QiQ QeN QEg Qkz Qao QHq Qc4 Qdu QpX QbJp QDB.
Import QbK7 QbJw QbJy QbEa QbEs QiQ Q6q Qke QSM Qc4.
Import QdP Qp5.
Import QlW.
Import QjF QfC.
Import QqW QeN SiteTracker.
Import QaN QpX Qlf QZA Qau Qa7 QyQ.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QaI.
Import QhK Qgk QFK Qxe QaMp Qdu QjA QWs Qb0l QaP Qab.
Import ProtectedGlobal.
Import Qao Q7y QcF Qat Qhl QaT QJ QT QcK Qb3s.
Open Scope N_scope.
Definition YhhD f:=bool_decide(f=strlit "htab_set")||bool_decide(f=strlit "acct_empty")||bool_decide(f=strlit "ws_get_account_optional").
Example getter_tree_checked:Ye9 Yl5(Yeo9 YhhD 7)(Yh guestFn_get_pre_state_account)=true.
Proof. vm_compute;reflexivity. Qed.
End QcDE.
Module QcDF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Q7y QcF Q2C Qb4D QYd QdZ Qat Qhl Qdo Qyk QaT Qbk Qa0 QJ Qaf Qaq QU QN QT Qak QcK Qb3i QCc Qjs QcB Qav Qb4E QcDE Qb3s Qdu Qgk.
Open Scope N_scope.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Local Abbreviation deploy:=(Yh guestFn_account_deployable).
Definition YhhE(p:prog 64):=p=deploy \/p=Yh guestFn_get_account \/p=Yh guestFn_get_pre_state_account \/p=Yh guestFn_account_exists.
Lemma YhhF p:YWF p ->YhhE p.
Proof. intros[->|[->| ->]];[left|right;left|right;right;left];reflexivity. Qed.
Lemma YhhG {F}(root:prog 64)(en u:state 64 F)key actual:YhhE root ->code en=Yi ->Ya en(strlit "addr")key ->reached root en setter u ->Ya u(strlit "key")actual ->actual=key.
Proof.
intros Source C Addr At Local;destruct setter_incoming_checked as(Decl&Parents).
destruct(Ygd YGd(fun _=>false)YJj Decl Parents root en u setter C ltac:(destruct Source as[->|[->|[->| ->]]];reflexivity)ltac:(destruct Source as[->|[->|[->| ->]]];reflexivity)At eq_refl)as(site&x&Visit&_& [Bad|(fn&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(YaS _ _(proj1 deploy_reads_only)root en site x C ltac:(destruct Source as[->|[->|[->| ->]]];first[exact(proj2 deploy_reads_only)|vm_compute;reflexivity])Visit)as Allowed.
assert(Mark:read_mark site=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];lazymatch goal with|- ?test=true=>change(negb test=false)in Allowed;now apply Bool.negb_false_iff in Allowed end. }
pose proof(YenY root en key C ltac:(destruct Source as[->|[->|[->| ->]]];first[exact deploy_read_path|vm_compute;reflexivity])Addr site x Visit Mark)as Word.
unfold read_mark in Mark;apply orb_true_iff in Mark as[Mark|Mark].
all:unfold YenJ in Mark;destruct site;try discriminate Mark;repeat match type of Mark with context[match ?o with _=>_ end]=>destruct o;try discriminate Mark end;apply andb_true_iff in Mark as(_&Args);apply YcNe in Args;cbn[YN]in Here;destruct Here as[->Eq];rewrite<-Eq,Args in Enter.
all:match type of Enter with context[YnY ?f]=>destruct(YBh x f _ _ _(YJ _ _ C _ _ Visit)Enter)as(_&holder&dst&k& (_&_&_&_&Key&_) &Arg)end;cbn[YV6]in Arg;unfold Ya in*;rewrite Key in Local;rewrite Arg in Word;injection Local as<-;now injection Word.
Qed.
Theorem YhhH {F}(root:prog 64)(s u:state 64 F):YhhE root ->code s=Yi ->reached root s setter u ->exists field holder tab key,(field=Qhl.Yti \/field=block_reads) /\ YEK u field holder tab key.
Proof.
intros Source C At;destruct setter_incoming_checked as(Decl&Parents).
destruct(Ygd YGd(fun _=>false)YJj Decl Parents root s u setter C ltac:(destruct Source as[->|[->|[->| ->]]];reflexivity)ltac:(destruct Source as[->|[->|[->| ->]]];reflexivity)At eq_refl)as(site&caller&Visit&_& [Bad|(fn&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(YaS _ _(proj1 deploy_set_sites_checked)root s site caller C ltac:(destruct Source as[->|[->|[->| ->]]];first[exact(proj2 deploy_set_sites_checked)|vm_compute;reflexivity])Visit)as Good.
assert(Mat:Ycui args=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];change(negb(Ycui args)=false)in Good;now apply Bool.negb_false_iff in Good. }
unfold Ycui in Mat;apply Bool.orb_true_iff in Mat as[Tx|Blk].
all:match goal with H:YcNc ?f ?xs=true|- _=>rewrite(YcNe f xs H)in Enter;destruct(YBh caller f setter ls rt(YJ _ _ C _ _ Visit)Enter)as(_&h&tab&key&Fields&_);exists f,h,tab,key;auto end.
Qed.
Example account_exists_tree_checked:Ye9 Yl5(Yeo9 YhhD 7)(Yh guestFn_account_exists)=true.
Proof. vm_compute;reflexivity. Qed.
End QcDF.
Module QcDG.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qyl QcK QOH QQg QcF QbKS QjA Qat Qfx Qbs QaN Qab QJ QT QaI Qfp ProtectedGlobal.
Import Qhl QSD QWs Qao Qxe Qlf QFK QSM.
Import alignment.
Import words.
Import QT QJ QaN Qc4 ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import QgU QbX Qab Qau Qfq.
Import Qbs Qa7 Qao.
Import panSem.
Import Qau Qa7 Qlf QJ Q6q QT.
Import extra.
Import QT Qab QJ Qau QiQ Qao.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qeg.
Import Classical.
Import QJ QbJ Qkz QeN Qom.
Import QoA QDr Qao Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import SiteTracker.
Import Qab.
Import Qiq QSz QaP QaT QjZ QCy QRp Qau QvH.
Import ffi.
Import QA1 Qb14 Qb16 Q7X Qc4 QaN QiG Qlf Qat QaT.
Import Qdr Qau Qa7 QJ Qab QT QaP.
Import QkZ.
Import pan_commonProps.
Import Qat Qfq Qiq.
Import QkZ.
Import QZA.
Import QWs QjA QcK Qb0l Qb3g QaN.
Import ProtectedGlobal.
Import Qa6 QlW QqB QaP Qhi.
Import Qars.
Import QatT Qdr QBq Qbb Qh8 Qhl.
Import QaT.
Import QSM Qxe Qnr Q7X Qlf Qau Qa7 QbJB Qgk Qab QFK QaX QIm Qb1e QoA Qb1h Qb1a Qeg.
Import QT QJ SiteTracker.
Import QE7 QiQ QeN QEg Qkz Qao QHq Qc4 Qdu QpX QbJp QDB.
Import QbK7 QbJw QbJy QbEa QbEs QiQ QSM Qat.
Import QdP Qp5.
Import QlW.
Import QjF QfC QqW QeN QpX Qlf QcK QZA Qau QaT Qa7 Q6q.
Import SiteTracker.
Import Qbb.
Import Qf1 Qva.
Import QiY Qfx.
Import QaCl QbJ Qc4.
Import QyQ.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5.
Import ProtectedGlobal.
Import Qab QaI.
Import Qgk Qdu Qao QFK Qxe.
Import Qhl QgU QaN QhK QT Qke QaMp QaP QWs Qaqz Qgq QJ.
Import Qom.
Import Qa6 Qbb Qgv.
Import QXi Qha QSM Qlf QhS Qeg Qms Qhi Qgq Qj0 Qh8 Qa7 Qau.
Import Q7y Qat QaT QaP.
Import QjA QWs Qb0l.
Import Qao.
Import Qhl.
Import Qdu Qab QJ Qgk Qbs QcF QT ProtectedGlobal QcK.
Import QcDE Qb3s.
Open Scope N_scope.
  Example get_account_tree_checked:Ye9 Yl5(Yeo9 YhhD 7)(Yh guestFn_get_account)=true.
Proof. vm_compute;reflexivity. Qed.
End QcDG.
Module QcDH.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QJ Qg1 Qmo.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import QG QT QQ Qfx QaI QJ Qa5 QaR Qab.
Import Qao FrameIterationWork Qaj.
Import Parameters.
Import Qbr QaX Qcw Qeg.
Import SourceSemantics.
Import QZ6 QQ QbCR QbCW QbCa QbCZ QgA.
Import HostMemory.
Import QbCg.
Import lemmas.
Import QoA QbCm QiQ Qarf Qet.
Import QeN SiteTracker.
Import QbCs Qa5 Qbm QT Qgv QfC QaN QQ QqB Qbb.
Import ProtectedGlobal.
Import QaP.
Import alignment.
Import QeN.
Import ProtectedGlobal QiQ.
Import QmF Qom QT QJ QG QQ QaT Qab Qh8 Qhl QaX Qaj QbJ Qbb.
Import extra.
Import QT QJ Qom.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Qlf Q6q QiQ.
Import QT QJ QaN Qc4 ProtectedGlobal.
Import QQ QaX QaT QG Qaj QgU QbX Qab Qau Qfq Qa7 Qao.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import QT QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import Qbm Qaj Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QG QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import Qgp QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qeg.
Import Classical.
Import QbJ Qkz QeN Qom.
Import QoA QDr Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qha.
Import SiteTracker.
Import Qiq QSz Qaj QjZ QCy QRp QvH.
Import Qbs.
Import Qao QA1 Qb14 Qb16 Q7X Qc4 QaN QiG Qlf Qat QaT.
Import Qdr Qau Qa7 QJ Qab QQ QG QT QaP.
Import QkZ.
Import pan_commonProps.
Import Qfq Qiq.
Import QkZ.
Import SiteTracker ProtectedGlobal.
Import QZA.
Import QjA Qgv.
Import QXi Qlf.
Import QhS Qeg Qms Qgq Qj0 Qh8.
Import Qao.
Import Qat Qp8 Qb2u.
Import Qa6 QlW QqB QaP Qab Qhi.
Import Qars.
Import QatT Qaj Qdr QBq.
Import Qbb.
Import QSM Qha.
Import Qa7 Qau QaT QQ QT QJ QG.
Import Ast HostMemory.
Import Qa3 QnV.
Import QK1 QIs Qadt.
Import Qha.
Import Qau Qa7.
Import QaT.
Import Qbs.
Import QbO.
Import QaI.
Import Qaj.
Import Qf1 QaN Qva QG.
Import ProtectedGlobal.
Import Qc4 Qke QdP QlW.
Import QaR QfC Qqm QJ.
Import Qbb Qao Qa6 QT Qnr QQ Qab Q2b QPh.
Import SourceAllocation.
Import QUR.
Import QDw.
Import QRx.
Import Qxp.
Import QZ6 QgA QmF.
Import Q2b.
Import Qng QPW.
Import Q1B.
Import QbF4.
Import QO2 QPC Qof Qsu QBm Qcw.
Import QUU.
Import Qj5.
Import Qa9F.
Import QEN Qa3D.
Import QPa.
Import Qarf QbCR QbCg QqB QbDQ Qom.
Import QbDU QV5.
Import QdP Qp5.
Import QfC.
Import Q4O.
Import QyQ Qer Qvv.
Import QPh.
Import QD2 Qr6.
Import QaP QadT Qwf QtQ Qgi QbCA.
Import QbD4 Q8R QfJ QkI QbF.
Import QhC Qjd Qjt Qaqt.
Import QhK QjS QAk Qkh QgU QbX Qfq Qa3 QnV QK1.
Import QIs.
Import Q0g.
Import FrameIterationWork.
Import QaR Qa5 QO7 QCE.
Import QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import Qa6 QbY QSX.
Import QbO Qbr QaT Qha QUg Qyl QOH QQg QcF QbKS Qat Qfx Qbs QaI Qfp Qhl QSD.
Import QSM QWs QjA QcK Qb0l Qb3g Qbb QaN.
Import ProtectedGlobal.
Import Qxe Qnr Q7X Qlf Qau Qa7 QbJB Qgk Qab QFK QaX QIm Qb1e QoA Qb1h Qb1a Qeg.
Import QT QJ SiteTracker.
Import QE7 QiQ QeN QEg QQ Qkz Qao QHq Qgp Qc4 QG Qdu QpX Qaj Qbm QbJp QDB.
Import QbK7 QbJw QbJy QbEa QbEs QiQ QSM Qat QqW QeN QpX Qlf QZA Qau QaT Qa7.
Import QFK.
Import QjA Qb3s QcK Qb0l Qbm Qhl.
Import Qab.
Import Qao Qbb.
Import ProtectedGlobal.
Import Q6q.
Import SiteTracker Qxe.
Import QiY Qfx.
Import Qgk Qdu Qaj QaCl QbJ Qc4 QaI.
Import QgU QaN QhK QT Qke QaMp QaP QQ QWs Qaqz Qgq QJ QG.
Import Qao Q7y Qat QaT.
Import Qhl.
Import Qdu Qaj Qab QJ Qbm Qgk QQ QG Qbs QcF QT ProtectedGlobal QcK.
Import Qb3s.
Open Scope N_scope.
  Lemma YhhI {F}(R:state 64 F->Prop)(RS:forall a b,mapped a ->Yx b=Yx a ->memaddrs b=memaddrs a ->be b=be a ->R a ->R b)root e0 key sh f args tail(s t:state 64 F)r:mapped s ->QJ.reached root e0(DecCall key sh f args tail)s -> (forall b ls rt,QJ.entry_call s f args b ls rt -> (forall v u z o,evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->QJ.reached root e0 tail(set_var key v(set_locals(locals s)u)) ->evaluate(tail,set_var key v(set_locals(locals s)u))=(o,z) ->YaZ o ->R z) /\ (forall ex u,evaluate(b,set_locals ls(dec_clock s))=(Some(Exception(strlit "EvmErr")ex),u) ->R u)) ->evaluate(DecCall key sh f args tail,s)=(r,t) ->YaZ r ->R t.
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
Definition YhhJ f:=bool_decide(f=strlit "get_code").
Example validate_shape:Yh guestFn_validate_authorization_checks=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "authority")]validate_tail.
Proof. reflexivity. Qed.
Example validate_tail_checked:Ye9 Yl5(Yeo9 YhhJ 7)validate_tail=true.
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
Import QT Qag Qc4 Qa8 QQ Qaf QJ QG Qbx.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QSM Qlf Qxe Qah Qay Qce Qdh SiteTracker Qc4 QQ Qau Qat.
Open Scope N_scope.
  Lemma YhhK input ctxt s0 k st p u bs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YeB st ->reached YeB st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs)).
Proof.
intros D start Visit Full Bs.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(base&BG&Key).
pose proof(YJ _ _(proj1 M)_ _ Visit)as C.
rewrite(proj2(Yaj _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Full)),BG in Bs;injection Bs as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
rewrite(proj2(Yaj _ _ Keeps _ _ _ _ C Stable Full));exact Key.
Qed.
End QcDI.
Module QcDJ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qyl QcK QOH QQg QcF QbKS QjA Qat Qfx Qbs QaN Qab QJ QT QaI Qfp ProtectedGlobal.
Import Qhl QSD QWs Qao Qxe Qlf QFK QSM.
Import alignment.
Import words.
Import QT QJ QaN Qc4 ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import QgU QbX Qab Qau Qfq.
Import Qbs Qa7 Qao.
Import panSem.
Import Qau Qa7 Qlf QJ Q6q QT.
Import extra.
Import QT Qab QJ Qau QiQ Qao.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qeg.
Import Classical.
Import QJ QbJ Qkz QeN Qom.
Import QoA QDr Qao Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import SiteTracker.
Import Qab.
Import Qiq QSz QaP QaT QjZ QCy QRp Qau QvH.
Import ffi.
Import QA1 Qb14 Qb16 Q7X Qc4 QaN QiG Qlf Qat QaT.
Import Qdr Qau Qa7 QJ Qab QT QaP.
Import QkZ.
Import pan_commonProps.
Import Qat Qfq Qiq.
Import QkZ.
Import Q7a QZA.
Import QWs QjA QcK Qb0l Qb3g QaN.
Import ProtectedGlobal.
Import Qa6 QlW QqB QaP Qhi.
Import Qars.
Import QatT Qdr QBq Qbb Qh8 Qhl.
Import QaT.
Import QSM Qxe Qnr Q7X Qlf Qau Qa7 QbJB Qab QFK QaX QIm Qb1e QoA Qb1h Qb1a Qeg.
Import QT QJ SiteTracker.
Import QE7 QiQ QeN QEg Qkz Qao QHq Qc4 Qdu QpX QbJp QDB.
Import QbK7 QbJw QbJy QbEa QbEs QiQ Q6q.
Import QSM Qc4 Qat.
Import QdP Qp5.
Import QlW.
Import QjF.
Import QqW QeN SiteTracker.
Import QpX QZA QaT Qau Qa7 Qlf Q7X QaN QfC QyQ.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QaI.
Import QhK QFK Qxe QaMp Qdu QjA QWs Qb0l Qhl QJ QaP QT Qab.
Import ProtectedGlobal.
Import Qao Qke QcK Q7a.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qg1 Qmo.
Import QT Qfx QaI QJ Qa5 QaR Qab.
Import Qao FrameIterationWork.
Import Qbr QaX Qcw Qeg.
Import QZ6 QbCR QbCW QbCa QbCZ QgA.
Import HostMemory.
Import QbCg QoA QbCm Qarf Qet.
Import SiteTracker.
Import QbCs Qa5 QfC QaN QqB.
Import QeN.
Import ProtectedGlobal QiQ.
Import QmF QbJ Qom.
Import QjA Qa6 Qgv.
Import QXi QSM Qlf QhS Qeg Qms Qhi Qgq Qj0 Qh8 Qao.
Import Qdr Qat Qab QaP Qp8 Qbb Qb2u.
Import Qha.
Import Qa7 Qau QaT QT QJ.
Import Ast HostMemory.
Import Qa3 QnV.
Import QK1 QIs Qadt.
Import Qha.
Import Qau Qa7.
Import QaT.
Import Qbs.
Import QbO.
Import QaI.
Import Qf1 QaN Qva.
Import ProtectedGlobal.
Import Qc4 Qke QdP QlW.
Import QaR QfC Qqm QJ.
Import Qbb Qao Qa6 QT Qnr Qab Q2b QPh.
Import SourceAllocation.
Import QUR.
Import Qlf QiQ.
Import QDw.
Import QRx.
Import Qxp.
Import QZ6 QgA QmF.
Import Q2b.
Import Qng QPW.
Import QeN Q1B.
Import QbF4.
Import QO2 QPC Qof Qsu QBm Qcw.
Import QUU.
Import Qj5.
Import Qa9F QEN Qa3D.
Import QPa.
Import Qer.
Import Qarf QbCR QbCg QqB QbDQ Qom.
Import QbDU QV5.
Import Q4O.
Import QPh Qnr.
Import QD2 Qr6.
Import Qbs QadT Qwf QtQ Qgi QbCA.
Import QbD4 Q8R QfJ QkI QbF.
Import Qfp QhC Qjd Qjt Qaqt.
Import QjS QAk Qkh QaX QbX Qfq Qa7 Qa3 QnV QK1.
Import QIs.
Import Q0g.
Import FrameIterationWork.
Import QaR Qa5 QO7 QCE.
Import QjF QrT QlW Qao.
Import MessageFields.
Import QGW.
Import Qab.
Import Qa6 QbY QSX.
Import QbO Qbr QaT Qau Qha QUg Qbb.
Import ProtectedGlobal.
Import Q6q.
Import SiteTracker Qxe.
Import QiY Qfx.
Import Qdu QaCl QbJ Qc4 QaI.
Import QgU QaN QhK QT Qke QaMp QaP QWs Qaqz Qgq QJ.
Import Qao Q7y Qat QaT.
Import Qhl.
Import Qdu Qab Qbs QcF QT ProtectedGlobal QcK.
Import QrT QDC QDB QJ Q7a QiQ Qlf.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Open Scope N_scope.
Example rec_guard:YfkI YfkL=Cmp asm.NotEqual(Var Local(strlit "rec"))(panLang.Const(n2w 0)).
Proof. vm_compute;reflexivity. Qed.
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
Import Qdu Qaj Qac QQ QJ Qgk Qbf QcY QT QaW Qbm QcK Qxe QUs.
Import QpX SiteTracker.
Import Base.
Import words alignment.
Import lemmas.
Import QqW Qch QeN SiteTracker QJ.
Import QUs QaN QpX QbJf Qlf QT QQ Qac Qab.
Import SourceSemantics Parameters.
Import Qke QcK QaW.
Import QbJf Qch.
Open Scope N_scope.
Definition YhhL(q:prog 64):bool:=YfkC q||Yl5 q.
Example site_quote:Ye9 YhhL(fun f=>arithmetic_reader 8 f)YgN=true.
Proof. vm_compute;reflexivity. Qed.
Example site_filter:List.filter YfkC(Qch.subs YgN)=[Y2m].
Proof. vm_compute;reflexivity. Qed.
Lemma YhhM q:List.In q(Qch.subs YgN) ->YfkC q=true ->q=Y2m.
Proof.
intros In0 B;assert(In1:List.In q(List.filter YfkC(Qch.subs YgN)))by(apply filter_In;auto).
rewrite site_filter in In1;destruct In1 as[<-|[]];reflexivity.
Qed.
  Theorem YhhN {F}(head last:state 64 F)r(P:state 64 F->Prop)lower:mapped head ->evaluate(YgN,head)=(r,last) ->YaZ r ->lower<=clock last -> (forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t) -> (forall s o t,lreach YgN head Y2m s ->evaluate(Y2m,s)=(o,t) ->YaZ o ->lower<=clock t ->P s ->P t) ->P head ->P last.
Proof.
intros M Run Flow Cut Same Site Old.
refine(YET YgN head P _ _ M Same _ _ site_quote r last Old Run Flow).
- intros q Ok s o t Lex Live E Out;pose proof(Yaa _ _ _ _ Lex)as At;unfold YhhL in Ok;apply orb_true_iff in Ok as[Sel|Pure].
+pose proof(YhhM q(Qch.lreach_sub _ _ _ _ Lex)Sel)as ->.
pose proof(YaP _ _ _ _ At)as Time;rewrite Run,E in Time;cbn[snd]in Time.
exact(Site s o t Lex E Out ltac:(lia)Live).
+pose proof(path_mapped _ _ _ _ M At)as Ms;destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
exact(Same s t Ms(YdA no_reads YhD q Pure s t o(proj1 Ms)E)D B Live).
- intros q f xs Read Here u b ls rt o t Lex Live Enter E Out;pose proof(Yaa _ _ _ _ Lex)as At.
set(call:=set_locals ls(dec_clock u))in*;pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Fund:P call)by exact(Same u call Mu eq_refl eq_refl eq_refl Live).
destruct Enter as(vs&Args&Look&Tick);rewrite(proj1 Mu)in Look.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
exact(Same call t Mu(Yb2 8 f Read _ _ _ _ Look call t o(proj1 Mu)E)D B Fund).
Qed.
End QcDK.
Module QcDL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdu QJ QN QT QcK Qxe QUs.
Import QpX SiteTracker.
Import Base.
Import words alignment.
Import lemmas.
Import QU QqW Qam4 Qch QeN SiteTracker QJ.
Import QUs QaN QbJe QpX QbJf Qlf QT QN Qab.
Import SourceSemantics Parameters.
Import Qke Qav QcK.
Import QbJf Qch QJ QaN Qav QN QT QWH Qf1 QbJd.
Import alignment.
Import QaX.
Import alist.
Import extra.
Import option.
Import QN QT QU QaN QJ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ.
Import panSem.
Import SiteTracker.
Import QT QN QU QaP Qao Qer QaI FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiY Qav PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QoA Qbb Qo0 CoreSites3.
Import list.
Import QgU QbJe Qam4 QqW QbJf.
Open Scope N_scope.
  Fixpoint banned_closure(n:nat)(b:list funname):list funname:=match n with O=>b|S n=>let bad:=List.map fst(List.filter(fun d=>negb(YaG YfkC(fun f=>negb(existsb(fun g=>bool_decide(f=g))b))d))(functions guestAst))in match bad with[]=>b|_=>banned_closure n(bad++b)end end.
Definition YhhO:=banned_closure 64[strlit "set_delegation"].
Definition YhhP(f:funname):bool:=negb(existsb(fun g=>bool_decide(f=g))YhhO).
Example site_spine:checked_spine YfkC YhhP YfkD=true/\ forallb(YaG YfkC YhhP)(functions guestAst)=true/\ inside_mark YfkA YfkC YgN=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
  Lemma YhhQ {F}(head s:state 64 F):code head=Yi ->lreach YgN head Y2m s ->Ya s(strlit "authority")(n2w 0).
Proof.
intros C Site;destruct selection_shapes as(_&Names&_&Slots&Shape&_).
destruct site_spine as(Spine&Closed&Inside).
assert(Mark:YfkC Y2m=true)by(vm_compute;reflexivity).
destruct(Y3D _ _ _ _ _ _ Inside Site Mark)as(node&t&I&Scope&Path).
assert(List.In node(List.filter YfkA(subs YgN)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Scope)|exact I]).
rewrite Names in H;destruct H as[<-|[]].
destruct(lreach_dec _ _ _ _ _ _ _ Path)as[(Eq&_)|(v& [= <-] &Rest)].
{ rewrite Shape in Eq;discriminate Eq. }
pose proof(Yda _ _ _ _ C Scope)as Ct.
assert(Cz:code(set_var(strlit "authority")(ValWord(n2w 0))t)=Yi)by exact Ct.
pose proof(YV2 YfkC YhhP Closed YfkD Spine _ s Y2m Cz(Yaa _ _ _ _ Rest)Mark)as P.
pose proof(Yfk5 _ _ _ _ _ _ P Slots(strlit "authority")(or_introl eq_refl))as Z.
cbn[set_var set_locals locals]in Z;rewrite FLOOKUP_UPDATE in Z.
unfold Ya;rewrite Z;destruct(decide _)as[_|N];[reflexivity|exfalso;exact(N eq_refl)].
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
Import Qdu Qaj QQ QJ QT Qbm QcK Qxe.
Import QpX SiteTracker.
Import Base.
Import words alignment.
Import lemmas.
Import QU QqW QeN SiteTracker QJ.
Import QaN QpX QbJf Qlf QT QQ Qab.
Import SourceSemantics Parameters.
Import Qke QcK.
Import QbJf QJ QaN QT QWH Qf1 QbJd.
Import alignment.
Import QaX.
Import alist.
Import extra.
Import option.
Import QT QU QaN QJ QQ Qaj.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7U QWH Qa6 Qgv QfC QtE QbJ.
Import panSem.
Import SiteTracker.
Import QT QU QaP Qao Qer QaI FrameIterationWork QJ Qab.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qbm.
Import RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker QiQ Qvo Qaj QuG QjF Qn5 Qa6 QeN QoA Qbb Qo0 CoreSites3.
Import list.
Import QgU QqW QbJf.
Import asm.
Import QQ QT QU QdP QaR Qab.
Import alignment byte.
Import SourceSemantics.
Import QT QU QjF QbJ QlW Qao Qa6.
Import MessageFields.
Import QGW QQ QrT QDC QDB QJ.
Import combin.
Import QiQ.
Import Qyl QcK QOH QQg QcF QbKS QjA Qfx Qfp QSD QWs Qxe QFK QSM.
Import Qlf Q6q.
Import Qj6 Qke QT QU QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import Qbm Qaj Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qvo Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6 Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qeg.
Import Classical.
Import QJ QU QbJ Qkz QeN Qom.
Import QoA QDr Qao Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import SiteTracker.
Import Qab QQ.
Import Qiq QSz Qaj QaP QaT QjZ QCy QRp Qau QvH.
Import ffi.
Import QA1 Qb14 Qb17 Qb16 Qb1L Q7X Qc4 QaN QiG Qlf Qat QaT.
Import Qdr Qau Qa7 QJ Qab QQ QT QU QaP.
Import QkZ.
Import pan_commonProps.
Import Qfq Qiq.
Import QkZ.
Import Qb3g.
Import QqB Qhi.
Import Qars.
Import QatT Qdr QBq Qbb Qh8.
Import Qnr QbJB.
Import QaX QIm Qb1e QoA Qb1h Qb1a Qeg QE7 QeN QEg Qkz QHq QpX QbJp QDB QbK7 QbJw QbJy QbEa QbEs QiQ Q6q.
Import QSM SiteTracker Qc4 Qat.
Import QdP Qp5.
Import QlW.
Import QjF QZA QaT Qau Qa7 Qlf Q7X QaN QfC Qke QyQ.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QaI.
Import QhK QFK Qxe QaMp QQ Qdu QjA QWs QcK Qb0l Qbm Qhl QJ QaP QU Qaj QT Qab.
Import ProtectedGlobal.
Import Qao.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qg1 Qmo.
Import QT Qfx QaI QJ Qa5 QaR Qab QU.
Import Qao FrameIterationWork Qaj.
Import Qbr QaX Qcw Qeg.
Import QZ6 QQ QbCR QbCW QbCa QbCZ QgA.
Import HostMemory.
Import QbCg QoA QbCm Qarf Qet.
Import SiteTracker.
Import QbCs Qa5 Qbm QfC QaN QqB.
Import Qvo QeN.
Import ProtectedGlobal QiQ.
Import QmF QbJ Qom.
Import QjA Qa6 Qgv.
Import QXi QSM Qlf Qaj QhS Qeg Qms Qhi Qgq Qj0 Qh8 Qao.
Import Qdr Qat Qab QU QaP Qp8 Qbb Qb2u.
Import Qha.
Import Qa7 Qau QaT QQ QT QJ.
Import Ast HostMemory.
Import Qa3 QnV.
Import QK1 QIs Qadt.
Import Qha.
Import Qau Qa7.
Import QaT.
Import Qbs.
Import QbO.
Import QaI.
Import Qaj.
Import Qf1 QaN Qva.
Import ProtectedGlobal.
Import Qc4 Qke QdP QlW.
Import QaR QfC Qqm QJ.
Import Qbb QU Qao Qa6 QT Qnr QQ Qab Q2b QPh.
Import SourceAllocation.
Import QUR.
Import QDw.
Import QRx QvN.
Import Qxp.
Import QZ6 QgA QmF.
Import MessageFields.
Import Q2b.
Import Qng QPW.
Import QeN Q1B.
Import QbF4.
Import QO2 QPC Qof Qsu QBm Qcw.
Import QUU.
Import Qj5.
Import Qa9F QEN Qa3D.
Import QPa.
Import Qer.
Import Qarf QbCR QbCg QqB QbDQ Qom.
Import QbDU QV5.
Import QGW.
Import Q4O.
Import QPh Qnr.
Import QD2 Qr6.
Import QlW QjF QadT Qwf QtQ Qgi QbCA.
Import QbD4 Q8R QfJ QkI QbF.
Import Qfp QhC Qjd Qjt Qaqt.
Import QjS QAk Qkh QaX QbX Qfq Qa7 Qa3 QnV QK1.
Import QIs.
Import Q0g.
Import FrameIterationWork.
Import QaR Qa5 QO7 QCE.
Import Qa6 QbY QSX.
Import QbO Qbr Qau Qha QUg Qbb Q6q.
Import SiteTracker Qxe.
Import QiY Qfx.
Import QaCl QbJ Qc4 QaI.
Import QgU QaN QhK Qke QaMp QaP QWs Qaqz Qgq Qao Q7y Qat QaT.
Import Qhl.
Import Qdu Qab QJ Qbm QQ Qbs QcF QU QT ProtectedGlobal QcK.
Import QiQ Qaj Qlf.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import QaB9 Qvo Qaj QbJf.
Open Scope N_scope.
Example bump_read_only:Ymo(fun _=>false)YfkF=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhhR {F}(m:state 64 F)key:Ya m(strlit "authority")key ->eval m YfkE=Some(ValWord(if negb(bool_decide(key=n2w 0))then n2w 1 else n2w 0)).
Proof. intros K;cbn[YfkE eval];unfold Ya in K;rewrite K;reflexivity. Qed.
Lemma YhhS {F}(m t:state 64 F)o:evaluate(Seq(If YfkE Yi2 panLang.Skip)YfkF,m)=(o,t) ->YaZ o ->exists key,Ya m(strlit "authority")key.
Proof.
intros Rest Flow;unfold Ya.
destruct(FLOOKUP(locals m)(strlit "authority"))as[[[key]|vs|nm fs]|]eqn:K;[exists key;reflexivity|..].
all:assert(V:eval m YfkE=None)by(cbn[YfkE eval];rewrite K;reflexivity).
all:exfalso;destruct(YdHQ _ _ _ _ _ Rest)as[(r& -> &Br)|(u&Br&_)];rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite V in Br.
all:try discriminate Br.
all:injection Br as Er _;subst r;exact Flow.
Qed.
  Theorem YhhT {F}(s t:state 64 F)o(P:state 64 F->Prop)lower:mapped s -> (forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) -> (forall r m,evaluate(YD5,s)=(Some r,m) ->YaZ(Some r) ->lower<=clock m ->P s ->P m) -> (forall m,evaluate(YD5,s)=(None,m) ->lower<=clock m ->P s ->P m) -> (forall m key r last,evaluate(YD5,s)=(None,m) ->Ya m(strlit "authority")key ->key<>n2w 0 ->P m ->evaluate(Yi2,m)=(r,last) ->YaZ r ->lower<=clock last ->P last) ->evaluate(Y2m,s)=(o,t) ->YaZ o ->lower<=clock t ->P s ->P t.
Proof.
intros Ms Same SelAbn SelNorm Body Run Flow Cut Ps.
destruct selection_shapes as(_&_&_&_&Shape&_);rewrite Shape in Run.
destruct(YdHQ _ _ _ _ _ Run)as[(r& -> &Sel)|(m&Sel&Rest)].
{ exact(SelAbn r t Sel Flow Cut Ps). }
pose proof(evaluate_clock _ _ _ _ Rest)as Cm;change(clock t<=clock m)in Cm.
pose proof(SelNorm m Sel ltac:(lia)Ps)as Pm.
pose proof(YI _ _ _ _ Sel Ms)as Mm.
destruct(YhhS m t o Rest Flow)as(key&K).
pose proof(YhhR m key K)as G.
destruct(YdHQ _ _ _ _ _ Rest)as[(r& -> &Br)|(u&Br&Bump)].
- destruct(bool_decide(key=n2w 0))eqn:Z;cbn[negb]in G.
+rewrite(YWN _ _ _ _ G)in Br;rewrite evaluate_eqn in Br;discriminate Br.
+rewrite(if_one _ _ _ _ G)in Br.
assert(Nz:key<>n2w 0)by(intros E;subst key;vm_compute in Z;discriminate Z).
exact(Body m key(Some r)t Sel K Nz Pm Br Flow Cut).
- pose proof(evaluate_clock _ _ _ _ Bump)as Cu;change(clock t<=clock u)in Cu.
assert(Pu:P u/\mapped u).
{ destruct(bool_decide(key=n2w 0))eqn:Z;cbn[negb]in G.
+rewrite(YWN _ _ _ _ G)in Br;rewrite evaluate_eqn in Br;injection Br as<-;exact(conj Pm Mm).
+rewrite(if_one _ _ _ _ G)in Br.
assert(Nz:key<>n2w 0)by(intros E;subst key;vm_compute in Z;discriminate Z).
exact(conj(Body m key None u Sel K Nz Pm Br Logic.I ltac:(lia))(YI _ _ _ _ Br Mm)). }
destruct Pu as(Pu&Mu).
pose proof(Ygj(fun _=>false)ltac:(intros f Bad;discriminate Bad)YfkF bump_read_only u t o(proj1 Mu)Bump)as Df.
destruct(evaluate_invariants _ _ _ _ Bump)as(Dm&_&Bm&_).
exact(Same u t Mu Df Dm Bm Pu).
Qed.
End QcDM.
Module QcDN.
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
Import Qau Qbh Qa0 Qfq Qae QaL QaC QaT Qa7 QN QT QJ QaP QaQ Qiq Qdr Qbk Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaC QT Qiq Qab QaL QN Qae Qad Qbh Qbk Qa0 QaQ QkZ QBq Qfi QVq Qey QgI.
Import SiteTracker ProtectedGlobal Qlf QJ Qa7 Qau.
Import panLang.
Import QSM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section InsertRead.
Context {F:Type}(head u t:state 64 F) (ls:fmap mlstring(panSem.v 64)) (written second:word 64).
Context(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)(packet stop msg fence first:word 64) (owns:word 64->N->Prop).
Local Definition scan(s:state 64 F):=registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbG s msg.
Local Definition entry:=set_locals ls(dec_clock u).
Local Definition alayout(s:state 64 F)(extra:word 64->N->Prop):=YlI written second bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first owns s extra.
  End InsertRead.
Import QaT QVq.
  Lemma YhhU {F}(s t:state 64 F)bs tx msg fence first(owns P:word 64->N->Prop)hp stop:YZ s bs tx msg fence first P ->(forall b len,owns b len ->P b len) ->Yn s hp -> (forall h old fresh warm,Yn s h ->List.Forall2(YaU s bs)(block_rows++[YaJ])old ->List.Forall2(YaU s tx)tx_rows fresh ->List.Forall2(YaU s msg)message_access_rows warm ->Ydc s h owns((old++fresh)++warm) ->forall a,YiD bs tx msg((old++fresh)++warm)a ->memory t a=memory s a) ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->YZ t bs tx msg fence first P.
Proof.
intros RT Inc H Read Stop Al Span BG TG Dom Byte.
destruct(YAc s bs tx msg fence first hp P RT H)as(old&fresh&warm&Bl&Tl&Wl&G&Fr0).
apply(Fr0 t stop Stop Al Span BG TG Dom Byte).
apply(Read hp old fresh warm H Bl Tl Wl).
split;[|exact(proj2 G)].
intros r I;destruct(proj1 G r I)as(R&A);split;[exact R|intros b n0 c k O;exact(A b n0 c k(Inc b n0 O))].
Qed.
End QcDN.
Module QcDO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdu Qaj Qac QQ QG QJ Qaq Qgk Qbf QcY QT QaW Qbm QaU QcK Qxe.
Import QpX SiteTracker.
Import Base.
Import words alignment.
Import lemmas.
Import QqW QeN SiteTracker QJ.
Import QaN Qaq QpX QbJf Qlf QT QQ Qac Qab.
Import SourceSemantics Parameters.
Import QG Qke QcK QaW QcCy QbJf.
Open Scope N_scope.
Definition YhhV(q:prog 64):bool:=Ybon q||Yl5 q.
Example valid_body_quote:Ye9 YhhV(fun f=>YKi f||arithmetic_reader 8 f)Yi2=true.
Proof. vm_compute;reflexivity. Qed.
  Theorem YhhW {F}(head last:state 64 F)r(P:state 64 F->Prop)lower:mapped head ->evaluate(Yi2,head)=(r,last) ->YaZ r ->lower<=clock last -> (forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t) -> (forall q s o t,Ybon q=true ->lreach Yi2 head q s ->evaluate(q,s)=(o,t) ->YaZ o ->lower<=clock t ->P s ->P t) -> (forall q f xs u b ls rt o t,YKi f=true ->lreach Yi2 head q u ->YN q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(o,t) ->Yah o ->lower<=clock t ->P call ->P t) ->P head ->P last.
Proof.
intros M Run Flow Cut Same Buffer Writer Old.
refine(YET Yi2 head P _ _ M Same _ _ valid_body_quote r last Old Run Flow).
- intros q Ok s o t Lex Live E Out;pose proof(Yaa _ _ _ _ Lex)as At;unfold YhhV in Ok;apply orb_true_iff in Ok as[Code|Pure].
+pose proof(YaP _ _ _ _ At)as Time;rewrite Run,E in Time;cbn[snd]in Time.
exact(Buffer q s o t Code Lex E Out ltac:(lia)Live).
+pose proof(path_mapped _ _ _ _ M At)as Ms;destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
exact(Same s t Ms(YdA no_reads YhD q Pure s t o(proj1 Ms)E)D B Live).
- intros q f xs Ok Here u b ls rt o t Lex Live Enter E Out;pose proof(Yaa _ _ _ _ Lex)as At.
set(call:=set_locals ls(dec_clock u))in*;pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Fund:P call)by exact(Same u call Mu eq_refl eq_refl eq_refl Live).
apply orb_true_iff in Ok as[Write|Read].
+pose proof(YbI _ _ _ _ _ _ _ _ _ At Here Enter)as Visit;fold call in Visit.
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,E in Time;cbn[snd]in Time.
exact(Writer _ _ _ _ _ _ _ _ _ Write Lex Here Enter E Out ltac:(lia)Fund).
+destruct Enter as(vs&Args&Look&Tick);rewrite(proj1 Mu)in Look.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
exact(Same call t Mu(Yb2 8 f Read _ _ _ _ Look call t o(proj1 Mu)E)D B Fund).
Qed.
End QcDO.
Module QcDP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QJ Qaf QY QQ Qao QbLv QJj QcT QrP QbB QU Qaz QBh.
Import asm.
Import extra.
Import Q6m Q60 QbLx Qbs Qab QZ QrP QU Qac Qad Qae.
Import Parameters.
Import QbLy.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Section UpdatesHigh.
Context {F:Type}(s:state 64 F)(P:state 64 F->Prop)(tx ptr n hash:word 64).
Local Abbreviation root:=Yjc.
Hypothesis M:mapped s.
Hypothesis Same:forall x y,mapped y ->Yl y=Yl x ->P x ->P y.
Hypothesis Heap:forall x,P x ->exists hp,Yn x hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yy.
Hypothesis Transfer:forall x y hp top,mapped x ->table_heap_frame x y hp top -> (forall k,List.In k[strlit "bal_accounts";strlit "bal_idx_accts"] ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) -> (forall a,scratchStart<=w2n a ->memory y a=memory x a) ->P x ->P y.
Hypothesis Publish:forall x y v tab desc,reached root s(Yh guestFn_jset)x ->Ya x(strlit "t")tab ->Ya x(strlit "key")hash ->Ya x(strlit "value")desc ->Yj x tx 48=Word tab ->P x ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),y) ->P y.
Hypothesis Account:forall b x y v,(b=Yh guestFn_get_account \/b=Yh guestFn_modify_state_commit) ->reached root s b x ->(forall key,Ya s(strlit "addr")key ->Ya x(strlit "addr")key) ->P x ->evaluate(b,x)=(Some(panSem.Return v),y) ->P y.
Theorem YhhX t ret:FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Ya s(strlit "h")hash ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")n ->evaluate(root,s)=(Some(panSem.Return ret),t) ->P s ->P t.
Proof.
intros Ts Hash Code Len Run Ps.
set(g:=If Y66 YIY panLang.Skip).
set(q:=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]YfqY).
change(evaluate(Seq g q,s)=(Some(panSem.Return ret),t))in Run.
assert(Exit:forall(u v:state 64 F)w,evaluate(g,u)<>(Some(panSem.Return w),v)).
{ intros u v w E;exact(no_return_sound(g,u)eq_refl _ _ E w eq_refl). }
destruct(YdE g q s t ret Exit Run)as(u&Test&Rest).
pose proof(reached_root Yjc s)as Root.
pose proof(reached_child _ _ _ _ _ _ Root(seq_left_run g q s))as Guard.
pose proof(reached_child _ _ _ _ _ _ Root(seq_right_run g q s u Test))as Next.
assert(Pu:P u).
{ destruct(Yq3 _ _ _ _ Test)as[(flag&V&NZ&Install)| ->];[|exact Ps].
assert(Site:reached root s YIY s).
{ eapply reached_child;[exact Guard|];pose proof(branch_run Y66 YIY panLang.Skip s flag V)as B.
destruct(bool_decide(flag=n2w 0))eqn:Is;[apply bool_decide_spec in Is;contradiction|exact B]. }
destruct(Heap s Ps)as(hp&H&Al&Max).
destruct(Yfqb s u hp tx hash ptr n M H Max Ts Hash Code Len Install)as(x&fin&v&tab&Visit&T&K&Val&Slot&Fm&G&Ev&Back&Hi).
assert(HS:w2n Yy<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
apply(Same fin u(YI _ _ _ _ Test M)Back).
exact(Publish x fin v tab hp(reached_trans _ _ _ _ _ _ Site Visit)T K Val Slot(Transfer s x _ _ M Fm ltac:(intros k[<-|[<-|[]]];apply G;discriminate)(fun a0 A0=>Hi a0 ltac:(lia))Ps)Ev). }
assert(Address:forall key,Ya s(strlit "addr")key ->Ya u(strlit "addr")key)by(intros key K;unfold Ya;rewrite(Ymr(strlit "addr")g eq_refl _ _ _ Test I);exact K).
assert(Hu:Ya u(strlit "h")hash)by(unfold Ya;rewrite(Ymr(strlit "h")g eq_refl _ _ _ Test Logic.I);exact Hash).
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
destruct(YfqZ c last hp hash ret(path_mapped _ _ _ _ M Body)Ptr Al Max Hc E)as(x&fin&v&Visit&Addr&Fresh&Frame&Keys&Exec&Back&Hi).
eapply(Same fin);[exact(YI _ _ _ _ Run M)|exact Back|].
exact(Account _ x fin v(or_intror eq_refl) (reached_trans _ _ _ _ _ _ Body Visit) (fun key K=>Addr key(Ac key K)) (Transfer c x _ _(path_mapped _ _ _ _ M Body)Frame Keys Hi Pc)Exec).
Qed.
End UpdatesHigh.
End QcDP.
Module QcDQ.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDk Qg0 Qau Qa7 Qar Qae Qaa QcJ QbC Qa0 Qde QbA QaT Qbk QZ QQ QJ Qab QU QT Qo9 Qju QlK Q5K Qdr QbW QFr.
Import alignment.
Import QAt QaL QaC QHM QbS QIN QkZ QpU QeW QI0 QYd Qct Q57 Qfi Qb4B Qb8r Qb4k QcI QdZ QeJ QbL1 QbL2 QbL3.
Import words alignment.
Import Qawb Qg0 Qau Qa7 Qar QlK Qdr Q5K QDN QFr QQ QT QJ QU Qae Q2q QaL Qct QcI.
Import Parameters.
Import Qau Qoq Qa7 Qar Qae QJ QZ Qab QQ QT QU QaP Qb4k.
Import QAt QaL QaC QHM QbS QI0 Q9D Qct QdZ QYd QpU QbL4 QcI QbL5 QbL6 QkZ Q2C QbL8 Qk3 QRE Qb8s QcD7.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
  Theorem YhhY {F}(s t:state 64 F)(X:word 64->N->Prop)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(owns:word 64->N->Prop):let regular:=YdC(Ybz bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->Yxn s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns X ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->Yf0m s dst ->Yj s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcJ key(record_key_size spec)x ->exists b len,owns b len/\YA b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) -> (exists hp row,Yn t hp/\Yq row=dst/\YaR t hp row) /\ Yxn t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns X/\ forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M Init Tin Mut Supported D Fits Q Dst Key Value Run.
pose proof(proj1 Init)as Runtime.
assert(Cat:Yzq s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)).
{ exact(proj2(Y0b s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(Yd6 s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns _ Init))). }
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(Yf0n s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns BsO TxO FenceO M(proj1 Init)Cat Tin Supported D Fits Q Dst Key Value Run)as(FinalRuntime&Protected&WarmRead).
destruct Init as[(h&os&fs&warm&Ptr&Al&Limit&BsFit&TxFit&MF&Fst&Top&Bs&Ts&Bl&Tr&Warm&Gr&ND&Bounds) (hp&parts&records&zones&old&fresh&index&H&Dir&Block&Tx&Group&Strong&SX&IndexName&IndexWidth&IndexOrder&IndexReady&IndexApart&IndexBuf&IndexCatalog&Floor&Bound&Regions&Extra&IndexGap)].
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(OS:old=os).
{ apply(YhR s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(YhR s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/YV index b len).
assert(WithIndex:Ydc s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy&Apart);split;[exact Rdy|intros b len p bytes[O|Ix]Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I)))b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YU in*;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[O|Part];[exact(Bounds b len O)|].
destruct IndexReady as(L&W&Wide&Live);exact(YhH _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Ybo s tx _ _ spec Tx Tin)as(pre&item&post&FreshEq& ((_&Slot) &Size&_)).
set(front:=old++pre);set(peers:=front++post).
assert(ListEq:old++fresh=front++item::post)by(unfold front;rewrite FreshEq,<-app_assoc;reflexivity).
assert(Item:List.In item fresh)by(rewrite FreshEq;apply in_elt).
pose proof(proj1(proj1 Group item(in_or_app _ _ _(or_intror Item))))as RR.
assert(Rdy:YaR s hp item)by(exact(conj RR(Supported hp item H ltac:(congruence)RR))).
pose proof Unique as Unique0;rewrite map_app in Unique0;apply NoDup_app_remove_l in Unique0.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yq item<>Yq q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yq front)(map Yq post)(Yq item)Unique);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
assert(Query:forall x,YcJ key(Yav item)x ->exists b len,YnK extended peers b len/\YA b len x).
{ rewrite Size;intros x W;destruct(Q x W)as(b&len&R&C);exists b,len;exact(conj(or_introl(or_introl R))C). }
assert(Fit:w2n key+Yav item<=dimword 64)by congruence.
destruct(Yer8 s t hp extended item peers key value directory parts records zones ret M ltac:(congruence)Key Value Query Fit Ne ExtBounds Dir Al Limit Rdy(YBZ s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)as(top&arrays&P&Align&Span&FinalDir&Growth&New&GrNew&SepNew&ReadCells&Keep).
set(more:=YwV parts hp top)in*.
set(new:=YdN item arrays)in*.
set(freshNew:=pre++new::post).
assert(NewList:old++freshNew=front++new::post)by(unfold front,freshNew;rewrite<-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(old++freshNew) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _)I)).
pose proof(YBZ t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->YA b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Bframe:YoE s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:YoE s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:YaC t top index).
{ destruct IndexReady as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yf3 s t hp top _ _ _(table_lanes index)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror Seg))Cell). }
split.
{ exists top,new;split;[exact P|split;[change(Yq item=dst);congruence|exact New]]. }
split;[split;[exact FinalRuntime|]|exact Protected].
exists top,more,records,zones,old,freshNew,index;split;[exact P|split;[exact FinalDir|split]].
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(YV8 t tx _ pre item post arrays);rewrite<-FreshEq.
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
- apply(Yf0o s tx fresh spec dst i Tx Unique0 Tin Mut D Off).
unfold Yj in Same|-*;rewrite(proj2 Tframe)in Same.
+change(memory s(tx+n2w i)%w=Word(Yq item))in Same;congruence.
+unfold YA;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yq r)).
{ destruct Which as[OldR|(i&Off&SlotAfter)].
- now left.
- right;exists i;split;[exact Off|]. unfold Yj in*;rewrite<-SlotAfter;symmetry;apply(proj2 Tframe);unfold YA;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yf3 s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(YDf s t ret M Run(Yaf false)ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++intros b len p bytes[Prefix|[TxPart|(r&I&R)]]Part.
**exact(IndexApart b len p bytes(or_introl Prefix)Part).
**exact(IndexApart b len p bytes(or_intror(or_introl TxPart))Part).
**pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror Part)R);unfold YU in*;tauto.
++split;[exact IndexBuf|split;[exact(Y0P s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
**assert(Ext:forall b len,YcI parts records zones b len ->YcI more records zones b len).
{ intros b len((p&size&Cover&L&R) &Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B&T&C&K&S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
**split;[|exact IndexGap].
assert(MovePacket:YcI parts records zones packet(w2n stop-w2n packet) ->YcI more records zones packet(w2n stop-w2n packet)).
{ intros((p&size&Cover&L&R) &Sep);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep]. }
destruct Extra as((Packet&Heat) &Cov);split;[split;[now apply MovePacket|]|].
apply(Yeok s t hp top directory parts records zones more records zones msg Dir Growth(proj1 Span)Dom Byte Heat);[|exact(WarmRead hp)].
intros a C;apply(Protected fence(w2n first-w2n fence)a);[exact FenceO|unfold YA in*;lia].
intros b0 l0 Piece;apply Cov;exact(YwD s t hp top directory parts more records zones Dir(fun b1 l1 P1 a1 C1=>ReadCells b1 l1 a1 P1 C1)b0 l0 Piece).
Qed.
End QcDQ.
Module QcDR.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qau Qa7 Qlf QJ Q6q QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qab QJ Qau QiQ.
Import alignment.
Import words.
Import QT QJ QaN Qc4 ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT QgU QbX Qab Qau Qfq Qa7 Qao.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qeg.
Import Classical.
Import QJ QbJ Qkz QeN Qom.
Import QoA QDr Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import SiteTracker.
Import Qab.
Import Qiq QSz QaP QaT QjZ QCy QRp Qau QvH.
Import Qbs Qao.
Import ffi.
Import QA1 Qb14 Qb16 Q7X Qc4 QaN QiG Qlf Qat QaT.
Import Qdr Qau Qa7 QJ Qab QT QaP.
Import QkZ.
Import pan_commonProps.
Import Qat Qfq Qiq.
Import QkZ.
Import SiteTracker ProtectedGlobal Qlf.
Import QZA.
Import Qa6 QlW QqB QaP Qhi.
Import Qars.
Import QatT Qdr QBq.
Import QbMw Qbb QT QJ Qab Qh8 Qhl QaX Qa7 QaT Qau QSM.
Open Scope N_scope.
  Definition YhhZ(X:word 64->N->Prop)(hp kb:word 64)(sz:N)(b:word 64)(n:N):Prop:=band_region X 0 hp b n/\(w2n b+n<=w2n kb \/w2n kb+sz<=w2n b).
    End QcDR.
Module QZ7.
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
Import Qat Qau Qa0 Qar Qfq Qae QaC QaT Qa7 QU QQ QT QJ QZ QaP QaE Qiq Qdr QbA QcF Qac Qab QjV QHZ QHn QdZ QbS.
Import panLang.
Import Q5v QEJ Qbs.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Import QbLh Qb8r QNh Qdw QaW.
Open Scope N_scope.
Definition YZg:=Build_record_table 16 20 24 32.
Theorem Yhha {F}(en t:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word64->Prop)key ret:let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbB st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in mapped en ->Ya en(strlit "addr")key ->Yca 20 owns key -> (forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet -> (forall a,watch a ->exists b len,owns b len/\YA b len a) -> (forall a,watch a ->~(w2n log<=w2n a<w2n log+YP)) ->YbC en log ->YbV bs tx log bo arr floor -> (forall u v value tab,reached commit en jset u ->Yj u tx 16=Word tab ->reg u ->evaluate(jset,u)=(Some(panSem.Return value),v) ->lower<=clock v ->Yf0m u tab) -> (forall u v value,reached commit en clear_storage u ->reg u ->evaluate(clear_storage,u)=(Some(panSem.Return value),v) ->lower<=clock v ->reg v/\forall a,watch a ->memory v a=memory u a) ->reg en ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->reg t/\forall a,watch a ->memory t a=memory en a.
Proof.
intros base reg Map Key Q Base Room Cover Away(J&Cap)Geo Links Clear Init Run Cut.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
set(P:=fun s:state 64 F=>reg s/\forall a,watch a ->memory s a=memory en a).
refine(Y1I en t P ret Map Run _ _ _(conj Init(fun _ _=>eq_refl))).
- intros s z E(R&W);split;[exact(Ygs s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun st=>memory st a)E)(W a A)).
- intros s z Ms Data Dom Byte(R&W).
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[refine(Yhp s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl|].
intros a Wa;rewrite Mem;exact(W a Wa).
- intros b u v value Kind At Eval(R&W).
pose proof(YaP _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
destruct Kind as[->| ->].
+pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_).
destruct(Yzb en u tx Code At Ts)as(tab&arg&val&_&Slot&Tab&Key0&Value).
pose proof(Yyw en u key Code Key At)as Ku.
change(Ya u(strlit "key")key)in Ku.
pose proof(Ynz en u commit jset(or_introl eq_refl)Code At)as Bind.
assert(Names:YbC u log).
{ split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]. }
destruct(YfqH u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns YZg tab key val value(path_mapped _ _ _ _ Map At)Base Names Geo ltac:(unfold tx_rows,YZg;cbn[List.In];tauto)ltac:(unfold YZg;cbn;lia)Slot ltac:(vm_compute;intuition discriminate) (Links u v value tab At Slot R Eval ltac:(lia))Q Tab Ku Value R Eval)as(Rt&Cells).
split;[exact Rt|intros a Wa;destruct(Cover a Wa)as(b&len&O&Fit);exact(eq_trans(Cells b len a O Fit(Away a Wa))(W a Wa))].
+destruct(Clear u v value At R Eval ltac:(lia))as(Rt&Cells).
exact(conj Rt(fun a Wa=>eq_trans(Cells a Wa)(W a Wa))).
Qed.
End QZ7.
Module QcDS.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qyl QcK QOH QQg QcF QbKS QjA Qat Qfx Qbs QaN Qab QJ QN QT QaI Qfp ProtectedGlobal.
Import Qhl QSD QWs Qao Qxe Qlf QFK QSM.
Import alignment.
Import words.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import QgU QbX Qab Qau Qfq.
Import Qbs Qa7 Qao.
Import panSem.
Import Qau Qa7 Qlf QJ Q6q QN QT.
Import extra.
Import QN QT Qab QJ Qau QiQ Qao.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QN QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb QcT SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qex Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 QcT SiteTracker Qex Qkq.
Import Qeg.
Import Classical.
Import QJ QbJ Qkz QeN Qex QcT Qom.
Import QoA QDr Qao Qn5 QLG QN Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import SiteTracker.
Import Qab.
Import Qiq QSz QaP QaT QjZ QCy QRp Qau QvH.
Import ffi.
Import QA1 Qb14 Qb16 Q7X QcT Qc4 QaN QiG Qlf Qat QaT.
Import Qdr Qau Qa7 QJ Qab QN QT QaP.
Import QkZ.
Import pan_commonProps.
Import Qat Qfq Qiq.
Import QkZ.
Import QZA.
Import QWs QjA QcK Qb0l Qb3g QaN.
Import ProtectedGlobal.
Import Qa6 QlW QqB QaP Qhi.
Import Qars.
Import QatT Qdr QBq Qbb Qh8 Qhl.
Import QaT.
Import QSM Qxe Qnr Q7X Qlf Qau Qa7 QbJB Qab QFK QaX QIm Qb1e QoA Qb1h Qb1a Qeg.
Import QN QT QJ SiteTracker.
Import QE7 QiQ QeN QEg Qkz Qao QHq Qex QcT Qc4 Qdu QpX QbJp QDB.
Import QbK7 QbJw QbJy QbEa QbEs QiQ QSM Qat.
Import QdP Qp5.
Import QlW.
Import QjF QfC QqW QcT QeN Qex QpX QbJf Qlf QcK QZA Qau QaT Qa7 Q6q.
Import SiteTracker.
Import Qbb.
Import Qf1 Qva.
Import QiY Qfx.
Import QaCl QbJ Qc4.
Import QyQ.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5.
Import ProtectedGlobal.
Import Qab QaI.
Import Qdu Qao QFK Qxe.
Import Qhl QgU QaN QhK QT Qke QaMp QaP QWs Qaqz Qgq QJ QN.
Import Qom.
Import Qgv.
Import QXi Qha QSM Qlf QhS Qeg Qms Qhi Qgq Qj0 Qh8 Qa7 Qau.
Import Q7y Qat QaT.
Import QjA QWs Qb0l.
Import Qhl QcF Qxe QpX Qke QcK QbJf.
Import QT QN Qao Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 QcT SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import Qdu.
Import list rich_list.
Import Qj6 QJ QN QT QbJ QDC Qex.
Open Scope N_scope.
Example valid_body_authority_kept:keeps_local(strlit "authority")Yi2&&nobind(strlit "authority")Yi2=true.
Proof. vm_compute;reflexivity. Qed.
Example valid_body_getter_args:allcalls(strlit "account_exists")Yi2=[[Var Local(strlit "authority")]] /\ allcalls(strlit "get_pre_state_account")Yi2=[[Var Local(strlit "authority")]].
Proof. vm_compute;split;reflexivity. Qed.
Example getter_lookups:FLOOKUP Yi(strlit "account_exists")=Some([(strlit "addr",One)],(Yh guestFn_account_exists,One)) /\ FLOOKUP Yi(strlit "get_pre_state_account")=Some([(strlit "addr",One)],(Yh guestFn_get_pre_state_account,One)).
Proof. vm_compute;split;reflexivity. Qed.
  Import QbJ Qdr Qat Qab QaP Qp8 Qbb Qb2u.
Import Qha.
Import Qa7 Qau QaT QT QJ QN.
Import Ast HostMemory.
Import Qa3 QnV.
Import QK1 QIs Qadt.
Import Qha.
Import Qau Qa7.
Import QaT.
Import Qbs.
Import QaN QbO.
Import ProtectedGlobal QaI.
Import Qc4 Qke QdP QlW.
Import QaR QfC Qqm QJ.
Import Qbb Qao Qa6 QN QT Qnr Qab Q2b QPh.
Import SourceAllocation.
Import QaI.
Import Qbs.
Import QUR.
Import QhC Qlf QiQ Qom.
Import QDw Qkh QaR QRx.
Import Qbr.
Import Qxp Qjt Qjd QjS.
Import Q8R QZ6 QgA QmF QV5.
Import SiteTracker.
Import QaP.
Import MessageFields.
Import QbO.
Import QD2 Q2b QbF Qng QPW.
Import QaN QeN Q1B.
Import QbF4.
Import QO2 QPC Qof Qsu QbJ QBm Qcw Qr6 QUU Qa5 Qab.
Import Qj5.
Import Qa9F QEN Qa3D.
Import QAk.
Import QPa.
Import ProtectedGlobal.
Import FrameIterationWork Qer.
Import Qdu QkI QfJ Qwf QN QT Qao Qa6 Qgi QtQ Qbb Qa3 Qarf QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qg1 Qmo.
Import Qfx.
Import Qcw Qeg.
Import QZ6 QbCW QbCa QbCZ QgA QbCR QbCg QoA QbCm QiQ Qarf Qet.
Import QeN SiteTracker.
Import QqB QbDQ Qom.
Import QbDU QV5.
Import Q4O.
Import QPh Qnr.
Import QD2 Qr6.
Import Qbs QaP QadT Qwf QtQ Qgi QbCA.
Import QbD4 Q8R QfJ QkI QbF.
Import Qfp QhC Qjd Qjt Qaqt.
Import QhK Qdu QjS QAk Qkh Qc4.
Import ProtectedGlobal.
Import QaX QgU QbX Qfq Qa7 Qa3 QnV QK1.
Import QIs.
Import Q0g.
Import QaI FrameIterationWork.
Import QaR Qa5 QO7 QCE.
Import QjF QbJ QrT QlW Qao.
Import MessageFields.
Import QGW.
Import Qab.
Import Qa6 QT QaN QbY QSX QN QJ.
Import QbO Qbr QaT Qau Qha QUg Qbb Q6q.
  End QcDS.
Module QcDT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qyl Qaq QcK QOH QQg QcF QbKS QjA Qat Qfx Qbs QaN Qab QJ QG QN QT QaI Qfp QU ProtectedGlobal.
Import Qhl QSD QWs Qao Qxe Qlf QFK QSM.
Import alignment.
Import words.
Import QN QT QJ QaN Qc4 QU ProtectedGlobal.
Import Parameters.
Import QaX QG Qaq.
Import SourceSemantics.
Import QaT QG.
Import lemmas.
Import QU QgU QbX Qab Qau Qfq.
Import Qbs Qa7 Qaq Qao.
Import panSem.
Import Qau Qa7 Qlf QU QJ Q6q QN QT.
Import extra.
Import QN QT Qab QJ Qau Qp6 QiQ QU Qao.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QN QU QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qaq.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qex Qc4 QG QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl Qp6.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qex Qkq.
Import Qeg.
Import Classical.
Import QJ Qaq QU QbJ Qkz QeN Qex Qom.
Import QoA QDr Qao Qn5 QLG QN Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import SiteTracker.
Import Qab.
Import Qiq QSz QaP QaT QjZ QCy QRp Qau QvH.
Import ffi.
Import QA1 Qb14 Qb16 Q7X Qc4 QaN QiG Qlf Qat QaT.
Import Qdr Qau Qa7 QJ Qab QG QN QT QU QaP.
Import QkZ.
Import pan_commonProps.
Import Qat Qfq Qiq.
Import QkZ.
Import QZA.
Import QWs QjA QcK Qb0l Qb3g QaN.
Import ProtectedGlobal.
Import Qa6 QlW QqB QaP Qhi.
Import Qars.
Import QatT Qdr QBq Qbb Qh8 Qhl.
Import QaT.
Import QSM Qxe Qnr Q7X Qlf Qau Qa7 QbJB Qab QFK QaX QIm Qb1e QoA Qb1h Qb1a Qeg Qp6.
Import QN QT QJ Qaq SiteTracker QU.
Import QE7 QiQ QeN QEg Qkz Qao QHq Qex Qc4 QG Qdu QpX QbJp QDB.
Import QbK7 QbJw QbJy QbEa QbEs QiQ QSM Qat.
Import QdP Qp5.
Import QlW.
Import QjF QfC QqW QeN Qex QpX QbJf Qlf QcK Qp6 QZA Qau QaT Qa7 Q6q.
Import SiteTracker.
Import Qbb.
Import Qf1 Qva.
Import QiY Qfx.
Import QaCl QbJ Qc4.
Import QyQ.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5.
Import ProtectedGlobal.
Import Qab QaI.
Import Qdu Qao QFK Qxe.
Import Qhl QgU QaN QhK QT QU Qke QaMp QaP QWs Qaqz Qgq Qaq QJ QN QG.
Import Qom.
Import Qgv.
Import QXi Qha QSM Qlf QhS Qeg Qms Qhi Qgq Qj0 Qh8 Qa7 Qau.
Import Q7y Qat QaT.
Import QjA QWs Qb0l.
Import Qhl QcF Qxe QpX QG Qke QcK QbJf.
Import QT QN QU Qao Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qaq.
Import RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import Qdu.
Import list rich_list.
Import Qj6 QDC Qex Qp6 QbJ Qdr Qat Qab QU QaP Qp8 Qbb Qb2u.
Import Qha.
Import Qa7 Qau QaT Qaq QT QJ QN QG.
Import Ast HostMemory.
Import Qa3 QnV.
Import QK1 QIs Qaq Qadt.
Import Qha.
Import Qau Qa7.
Import QaT.
Import Qbs.
Import QG QaN QbO.
Import ProtectedGlobal QaI.
Import Qc4 Qke QdP QlW.
Import QaR QfC Qqm QJ.
Import Qbb QU Qao Qa6 QN QT Qnr Qab Q2b QPh.
Import SourceAllocation.
Import QaI.
Import Qbs.
Import QUR.
Import QhC Qlf QiQ Qp6 Qom.
Import QDw Qkh QaR QRx.
Import Qbr.
Import Qxp Qjt Qjd QjS.
Import Q8R QZ6 QgA QmF QV5.
Import SiteTracker.
Import QaP.
Import MessageFields.
Import QbO.
Import QD2 Q2b QbF Qng QPW.
Import QaN QeN Q1B.
Import QbF4.
Import QO2 QG QPC Qof Qaq Qsu QbJ QBm Qcw Qr6 QUU Qa5 Qab.
Import Qj5.
Import Qa9F QEN Qa3D.
Import QAk.
Import QPa.
Import ProtectedGlobal.
Import FrameIterationWork Qer.
Import Qdu QkI QfJ Qwf QN QT QU Qao Qa6 Qgi QtQ Qbb Qa3 Qarf QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qg1 Qmo.
Import Qfx.
Import Qcw Qeg.
Import QZ6 QbCW QbCa QbCZ QgA QbCR QbCg QoA QbCm QiQ Qarf Qet.
Import QeN SiteTracker.
Import QqB QbDQ Qom.
Import QbDU QV5.
Import Q4O.
Import QPh Qnr.
Import QD2 Qr6.
Import Qbs QaP QadT Qwf QtQ Qgi QbCA.
Import QbD4 Q8R QfJ QkI QbF.
Import Qfp QhC Qjd Qjt Qaqt.
Import QhK Qdu QjS QAk Qkh Qc4.
Import ProtectedGlobal.
Import QaX QgU QbX Qfq Qa7 Qa3 QnV QK1.
Import Qaq QIs.
Import Q0g.
Import QaI FrameIterationWork.
Import QaR Qa5 QO7 QCE.
Import QU QjF QbJ QrT QlW Qao.
Import MessageFields.
Import QGW.
Import Qab.
Import QG Qa6 QT QaN QbY QSX QN QJ.
Import QbO Qbr QaT Qau Qha QUg Qbb Q6q QcDS Qex.
Open Scope N_scope.
Definition Yhhb(xs:list(exp 64)):bool:=match nth_error xs 0 with Some(Var Local k)=>bool_decide(k=strlit "authority")|_=>false end.
Example valid_body_mutation_args:forallb Yhhb(allcalls(strlit "set_code")Yi2)=true/\ forallb Yhhb(allcalls(strlit "increment_nonce")Yi2)=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qp6.
Example mutation_lookups:FLOOKUP Yi(strlit "set_code")=Some([(strlit "addr",One);(strlit "code",One);(strlit "code_len",One)],(Yh guestFn_set_code,One)) /\ FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)).
Proof. vm_compute;split;reflexivity. Qed.
  Lemma Yhhc {F}(hs u:state 64 F)q f xs b ls rt key:panSem.code u=Yi ->(f=strlit "set_code" \/f=strlit "increment_nonce") ->lreach Yi2 hs q u ->YN q f xs ->QJ.entry_call u f xs b ls rt ->Ya hs(strlit "authority")key ->Ya(set_locals ls(dec_clock u))(strlit "addr")key.
Proof.
intros C Which Path Here Enter Auth.
pose proof(Yjk _ _ _ _ _ valid_body_authority_kept Path)as Hu.
pose proof(Yf0 f _ _ _ _ xs Path Here)as InA.
destruct valid_body_mutation_args as(A1&A2);destruct mutation_lookups as(L1&L2).
assert(First:Yhhb xs=true).
{ destruct Which as[->| ->];rewrite forallb_forall in A1,A2;[exact(A1 xs InA)|exact(A2 xs InA)]. }
unfold Yhhb in First.
destruct(nth_error xs 0)as[e|]eqn:N0 in First;[|discriminate First].
destruct e;try discriminate First;destruct v;try discriminate First.
apply bool_decide_spec in First;subst.
destruct Which as[->| ->].
- destruct(Yds u(strlit "set_code")xs b ls rt _ _ _ 0%nat(strlit "addr")(Var Local(strlit "authority"))C Enter L1 eq_refl N0)as(w&_&V&K).
cbn[eval lookup_kvar]in V;rewrite Hu in V;unfold Ya in Auth;rewrite Auth in V;injection V as<-;exact K.
- destruct(Yds u(strlit "increment_nonce")xs b ls rt _ _ _ 0%nat(strlit "addr")(Var Local(strlit "authority"))C Enter L2 eq_refl N0)as(w&_&V&K).
cbn[eval lookup_kvar]in V;rewrite Hu in V;unfold Ya in Auth;rewrite Auth in V;injection V as<-;exact K.
Qed.
End QcDT.
Module QcDU.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD QT QU QaN QaWZ QQ Qac QeQ Qab Qaf QJ Qbl Qae Qbs Qak Qaz Qco Qad QN QajE.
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
Local Example Y75:nonce_body=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]nonce_copy_tail.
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
destruct(YBi _ _ _ _ Value)as(x&y&_&_& ->).
change(match mem_stores base[Word(x+y)%w](memaddrs s)(memory s)with|Some m=>((None:option(result 64)),set_memory m s) |None=>(Some panSem.Error,s)end=(None,t))in Run.
destruct(mem_stores base[Word(x+y)%w](memaddrs s)(memory s))as[m|]eqn:Write in Run;[|discriminate Run].
injection Run as<-;split;[reflexivity|intros a Below].
apply(YDs a base[Word(x+y)%w](memaddrs s)(memory s)m).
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
destruct(YBi _ _ _ _ Value)as(x&y&_&_& ->).
change(match mem_stores base[Word(x+y)%w](memaddrs s)(memory s)with|Some m=>((None:option(result 64)),set_memory m s) |None=>(Some panSem.Error,s)end=(None,t))in Run.
destruct(mem_stores base[Word(x+y)%w](memaddrs s)(memory s))as[m|]eqn:Write in Run;[|discriminate Run].
injection Run as<-;split;[reflexivity|intros a Ne].
apply(YDs a base[Word(x+y)%w](memaddrs s)(memory s)m).
- split;[intro Equal;congruence|exact Logic.I].
- exact Write.
Qed.
Import Qa2 Qbw QaO.
Local Example nonce_copy_names:forallb(fun key=>call_global_check key(preserves_key key 5)nonce_copy) [strlit "bal_accounts";strlit "bal_idx_accts"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yhhd {F}(s t:state 64 F)ret(R Post:state 64 F->Prop):mapped s ->R s -> (forall u v,Yl v=Yl u ->R u ->R v) -> (forall u v,Yl v=Yl u ->Post u ->Post v) -> (forall en last v,reached nonce_body s getter en ->Yl en=Yl s ->(forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->R en ->evaluate(getter,en)=(Some(panSem.Return v),last) ->R last) -> (forall pre,reached nonce_body s nonce_copy_tail pre ->R pre ->exists hp,Yn pre hp/\aligned 3 hp/\w2n hp<=w2n Yy) -> (forall pre updated hp next,reached nonce_body s nonce_copy_tail pre ->R pre ->table_heap_frame pre updated hp next -> (forall key,List.In key[strlit "bal_accounts";strlit "bal_idx_accts"] ->FLOOKUP(globals updated)key=FLOOKUP(globals pre)key) -> (forall a,scratchStart<=w2n a ->memory updated a=memory pre a) ->R updated) -> (forall en last v,reached nonce_body s commit en -> (forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->R en ->evaluate(commit,en)=(Some(panSem.Return v),last) ->Post last) ->evaluate(nonce_body,s)=(Some(panSem.Return ret),t) ->Post t.
Proof.
intros Map Initial Same ReturnFrame Read Position Transfer Edit Run.
rewrite Y75 in Run.
destruct(YRQ _ _ _ _ _ nonce_body s s t ret ltac:(rewrite<-Y75;apply reached_root)Run)as(vs&body&ls&rt&value&loaded&finish&Args&Lookup&ReadAt&ReadRun&AtCopy&Tail& ->).
pose proof(Yak s _ _ _ _ _ _ _ _(proj1 Map)(proj1 nonce_callee_bindings)Lookup)as ->.
lazymatch type of Tail with evaluate(_,?pre)=_=>set(before:=pre)in*end.
assert(Arg:forall key,Ya s(strlit "addr")key ->Ya(set_locals ls(dec_clock s))(strlit "addr")key).
{ intros key LocalKey;rewrite(proj1 Map)in Lookup;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in LocalKey;rewrite LocalKey in Args;injection Args as<-.
destruct(Qbw.Yd8 _ _ _ _ _ _ _ _(proj1 nonce_callee_bindings)Lookup)as(w&E&Name&_).
injection E as<-;exact Name. }
assert(Ready:R before).
{ exact(Same loaded before eq_refl(Read _ _ _ ReadAt eq_refl Arg(Same s(set_locals ls(dec_clock s))eq_refl Initial)ReadRun)). }
destruct(Position before AtCopy Ready)as(hp&Heap&Align&Cap).
destruct(YaE nonce_copy(Seq nonce_store nonce_finish)before finish ret eq_refl Tail)as(copied&Copy&Suffix).
destruct(Ydan before copied(strlit "a")hp(path_mapped _ _ _ _ Map AtCopy)Heap Align Cap Copy)as(Ptr&Fit&_&Frame&HighCopy).
destruct(YaE nonce_store nonce_finish copied finish ret eq_refl Suffix)as(updated&Store&Rest).
pose proof(reached_child _ _ _ _ _ _ AtCopy(seq_right_run _ _ _ _ Copy))as AtStore.
pose proof(reached_child _ _ _ _ _ _ AtStore(seq_right_run _ _ _ _ Store))as AtFinish.
destruct(YaE nonce_commit(panLang.Return(Const(n2w 0)))updated finish ret eq_refl Rest)as(saved&CommitRun&End).
apply YpX in End;subst finish.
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
assert(Updated:table_heap_frame before updated hp(Yac hp(n2w 56))).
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
exact(YbP key _(YbL key 5)nonce_copy(Check key In)before copied None(YJ _ _(proj1 Map)_ _ AtCopy)Copy). }
refine(ReturnFrame last _ _ _).
- change(Yl saved=Yl last);exact Exit.
- exact(Edit _ _ _ AtCommit CommitArg(Same updated(set_locals ls'(dec_clock updated))eq_refl(Transfer _ _ _ _ AtCopy Ready Updated Keys High))Body).
Qed.
Theorem Yhhe {F}(s t:state 64 F)ret(R Post:state 64 F->Prop):mapped s ->R s -> (forall u v,Yl v=Yl u ->R u ->R v) -> (forall u v,Yl v=Yl u ->Post u ->Post v) -> (forall en last v,reached nonce_body s getter en ->(forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->R en ->evaluate(getter,en)=(Some(panSem.Return v),last) ->R last) -> (forall pre,reached nonce_body s nonce_copy_tail pre ->R pre ->exists hp,Yn pre hp/\aligned 3 hp/\w2n hp<=w2n Yy) -> (forall pre updated hp next,reached nonce_body s nonce_copy_tail pre ->R pre ->table_heap_frame pre updated hp next -> (forall key,List.In key[strlit "bal_accounts";strlit "bal_idx_accts"] ->FLOOKUP(globals updated)key=FLOOKUP(globals pre)key) -> (forall a,scratchStart<=w2n a ->memory updated a=memory pre a) ->R updated) -> (forall en last v,reached nonce_body s commit en -> (forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) ->R en ->evaluate(commit,en)=(Some(panSem.Return v),last) ->Post last) ->evaluate(nonce_body,s)=(Some(panSem.Return ret),t) ->Post t.
Proof.
intros Map Initial Same ReturnFrame Read Position Transfer Edit Run.
exact(Yhhd s t ret R Post Map Initial Same ReturnFrame(fun en last v At _=>Read en last v At)Position Transfer Edit Run).
Qed.
End QcDU.
Module QcDV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdu QJ QT QcK Qxe.
Import SourceSemantics Parameters.
Import Qlf.
Import QpX SiteTracker QSM.
Import Qbb Qat Qao QcCy.
Import list.
Import pan_commonProps.
Import alignment.
Import Qau Qfq QaT Qa7 QT QJ QaP Qiq Qdr Qat.
Import Base.
Import words alignment.
Import QT Qiq Qab QkZ QBq.
Import SiteTracker ProtectedGlobal Qlf QJ Qa7 Qau.
Import QSM QaT.
Import extra.
Import ffi.
Import QT QJ Qom.
Import panSem.
Import Qau Qa7 Qlf QJ Q6q QT.
Import lemmas.
Import Qab Qau QiQ.
Import QT QJ QaN Qc4 ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT QgU QbX Qab Qau Qfq Qa7 Qao.
Import asm.
Import Qj6 Qke.
Import alist.
Import QT QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qeg.
Import Classical.
Import QbJ Qkz Qom.
Import QoA QDr Qn5 QLG QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat.
Import Qiq QSz QjZ QCy QRp QvH.
Import Qbs.
Import QA1 Qb14 Qb16 Qc4 QiG.
Import QkZ.
Import QZA.
Import QjA Qgv.
Import QXi.
Import QSM.
Import QhS Qeg Qms Qgq Qj0 Qh8.
Import Qa3 QnV.
Import ProtectedGlobal.
Import QK1 QIs Qha Qhl Q6q QcDN Qa6 QlW Qhi.
Import Qars.
Import QatT Qdr QBq Qau QaT Qa7 Qb0l QaP Q7X Qxe Qbb QqB Qao.
Import QqW QeN SiteTracker QJ.
Import QaN QpX Qlf QT Qab Qke QcK QcCy.
Open Scope N_scope.
Example publish_code_set_code_only:Ye9(fun _=>false)(fun f=>bool_decide(f=strlit "set_code"))YVF=true.
Proof. vm_compute;reflexivity. Qed.
Example set_code_writer_nowarm:YKi(strlit "set_code")=true.
Proof. vm_compute;reflexivity. Qed.
  End QcDV.
Module QcDW.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaU Qyl QcK QOH QQg QcF QbKS QjA Qat Qfx Qbs QaN Qab QJ QQ QT QaI Qfp ProtectedGlobal.
Import Qhl QSD QWs Qao Qxe Qlf QFK QSM.
Import alignment.
Import words.
Import QT QJ QaN Qc4 ProtectedGlobal Qav.
Import Parameters.
Import QQ QaX.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import QgU QbX Qab Qau Qfq.
Import Qbs Qa7 Qao.
Import panSem.
Import Qau Qa7 Qlf QQ QJ QaU Qoo Q6q Qav QT.
Import extra.
Import QT QQ Qab QJ Qau QiQ Qao.
Import asm.
Import Qj6 Qke Qav.
Import list.
Import alist.
Import Base.
Import QT QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab.
Import Qbs QQ ProtectedGlobal.
Import QaU.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import QfH SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qeg Qav.
Import Classical.
Import QJ QbJ Qkz QeN Qom.
Import QoA QDr Qao Qn5 Qav QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import SiteTracker.
Import Qab QQ.
Import Qiq QSz QaP QaT QjZ QCy QRp Qau QvH.
Import ffi.
Import QA1 Qav Qb14 Qb16 Q7X Qc4 QaN QiG Qlf Qat QaT.
Import Qdr Qau Qa7 QJ Qab QQ QT QaP.
Import QkZ.
Import pan_commonProps.
Import Qat Qfq Qiq.
Import QkZ.
Import QZA.
Import QWs QjA QcK Qb0l Qb3g QaN.
Import ProtectedGlobal.
Import Qa6 QlW QqB QaP Qhi.
Import Qars.
Import QatT Qdr QBq Qbb Qh8 Qhl.
Import QaT.
Import QSM Qxe Qnr Q7X Qlf Qau Qa7 QbJB Qab QFK QaX QIm Qb1e QoA Qb1h Qb1a Qeg.
Import QT QJ SiteTracker.
Import QE7 QiQ QeN QEg QQ Qkz Qao QHq Qc4 Qav Qdu QpX QaU QbJp QDB.
Import QbK7 QbJw QbJy QbEa QbEs QiQ Q6q Qoo Qke Qc4.
Import QdP Qp5.
Import QlW.
Import QjF QfC.
Import QqW QeN SiteTracker.
Import QaN QpX QZA QyQ Qer Qvv Qa3.
Import QhK QFK Qxe QaMp Qdu QWs QcK Qb0l Qhl QfH.
Import Qfx QaI Qa5 QaR.
Import FrameIterationWork.
Import Qbr Qav QaX Qcw.
Import ProtectedGlobal.
Import QqB Qom QaU.
Import QjA Qa6 Qgv.
Import QXi QSM Qlf QhS Qeg Qms Qhi Qgq Qj0 Qh8 Qao.
Import Qdr Qat Qab QaP Qp8 Qb2u.
Import QbJ Qbb Qha.
Import Qa7 Qau QaT QQ QT QJ.
Import Ast HostMemory.
Import Qa3 QnV.
Import QK1 QIs Qadt.
Import Qha.
Import Qau Qa7.
Import QaT.
Import Qbs.
Import QbO.
Import QaI.
Import Qf1 QaN Qva.
Import ProtectedGlobal.
Import Qav Qc4 Qke QdP QlW.
Import QaR QfC Qqm QJ.
Import Qbb Qao Qa6 QT Qnr QQ Qab Q2b QPh.
Import SourceAllocation.
Import QaI.
Import Qbs.
Import QUR.
Import QhC Qlf QiQ Qom.
Import QDw Qkh QaR QRx.
Import Qbr.
Import Qxp Qjt Qjd QjS.
Import Q8R QZ6 QgA QmF QV5.
Import SiteTracker.
Import Qav.
Import QaP.
Import MessageFields.
Import QbO.
Import QD2 Q2b QbF Qng QPW.
Import QaN QfH QeN Q1B.
Import QbF4.
Import QO2 QPC Qof Qsu QbJ QBm Qcw Qr6 QUU Qa5 Qab.
Import QaU Qj5.
Import Qa9F QEN Qa3D.
Import QAk.
Import QPa.
Import ProtectedGlobal.
Import FrameIterationWork Qer.
Import Qdu QkI QfJ Qwf QT Qao QQ Qa6 Qgi QtQ Qbb Qa3 Qarf QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qg1 Qmo.
Import QZ6 QbCW QbCa QbCZ QgA QbCR QbCg QoA QbCm QiQ Qarf Qet.
Import QeN SiteTracker.
Import QqB QbDQ Qom.
Import QbDU QV5.
Import Q4O.
Import QPh Qnr.
Import QD2 Qr6.
Import QaP QadT Qwf QtQ Qgi QbCA.
Import QbD4 Q8R QfJ QkI QbF.
Import Qfp QhC Qjd Qjt Qaqt.
Import QhK QaU Qdu QjS QAk Qkh Qc4.
Import ProtectedGlobal Qav.
Import QaX QgU QbX Qfq Qa7 Qa3 QnV QK1.
Import QIs.
Import Q0g.
Import QaI FrameIterationWork.
Import QaR Qa5 QO7 QCE.
Import QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import Qoo Qa6 QaN QbY QSX.
Import QbO Qbr QaT Qau Qha QUg Qbb Qlf QT QJ QQ Qao Qbs Qab.
Import Parameters.
Import Qbs Qbb.
Import ProtectedGlobal.
Import Qoo Q6q.
Import SiteTracker Qxe.
Import QiY Qfx.
Import Qdu QaCl QbJ Qc4 QaI.
Import QgU QaN QhK Qav QT Qke QaMp QaP QQ QWs Qaqz Qgq QJ QaU.
Import Q7y QaT.
Import ProtectedGlobal.
Import Qgq QcF QHn Qbs Qat.
Import Qhl Q6q QcDN QQ QaN QaX Qom QqB.
Import Qiq QbJ Qxe QpX Qke QcK.
Import QT Qao Qer QaI FrameIterationWork QJ Qab.
Import RunInvCont.
Import SiteEm QiY Qav PlacedSites Qro HandlerFam3 Qul CoreSites2 QfH QaU SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import Qdu.
Import list rich_list.
Import Qj6 QbJ QDC.
Import Qoo QaU QbEp Q6q Qxe Qav Qe3 QiY Qc4 QT QaN QQ Qab QJ QcDU Qbs QbLe.
Open Scope N_scope.
Lemma nonce_finish {F}(s t:state 64 F)o:mapped s ->evaluate(Yh guestFn_increment_nonce,s)=(o,t) ->Yah o ->exists ret,o=Some(panSem.Return ret).
Proof.
intros Ms Run Good;destruct o as[[| | | |rv|tag err|ev]|];try contradiction;[eauto|].
change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YcCx(strlit "EvmErr")err(Yh guestFn_increment_nonce,s)t Run)as(label&ex&v&At& -> &_).
pose proof(YaS Y8o YfqE(proj1 nonce_avoids_evm)(Yh guestFn_increment_nonce)s(Raise(strlit "EvmErr")ex)v(proj1 Ms)(proj2 nonce_avoids_evm)At)as Bad;discriminate Bad.
Qed.
  End QcDW.
Module QcDX.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qyl QcK QOH QQg QcF QbKS QjA Qat Qfx Qbs QaN Qab QJ QT QaI Qfp ProtectedGlobal.
Import Qhl QSD QWs Qao Qxe Qlf Qbm QFK QSM.
Import alignment.
Import words.
Import QT QJ QaN Qc4 ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import QgU QbX Qab Qau Qfq.
Import Qbs Qa7 Qao.
Import panSem.
Import Qau Qa7 Qlf QJ Q6q QT.
Import extra.
Import QT Qab QJ Qau QiQ Qao.
Import asm.
Import Qj6 Qke.
Import list.
Import alist.
Import Base.
Import QT QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qbm Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qeg.
Import Classical.
Import QJ QbJ Qkz QeN Qom.
Import QoA QDr Qao Qn5 QLG Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import SiteTracker.
Import Qab.
Import Qiq QSz QaP QaT QjZ QCy QRp Qau QvH.
Import ffi.
Import QA1 Qb14 Qb16 Q7X Qc4 QaN QiG Qlf Qat QaT.
Import Qdr Qau Qa7 QJ Qab QT QaP.
Import QkZ.
Import pan_commonProps.
Import Qat Qfq Qiq.
Import QkZ.
Import Q7a QZA.
Import QWs QjA QcK Qb0l Qb3g QaN.
Import ProtectedGlobal.
Import Qa6 QlW QqB QaP Qhi.
Import Qars.
Import QatT Qdr QBq Qbb Qh8 Qhl.
Import QaT.
Import QSM Qxe Qnr Q7X Qlf Qau Qa7 QbJB Qab QFK QaX QIm Qb1e QoA Qb1h Qb1a Qeg QqN QzU.
Import QT QJ SiteTracker.
Import QE7 QiQ QeN QEg Qkz Qao QHq Qc4 Qdu QpX Qbm QbJp QDB.
Import QbK7 QbJw QbJy QbEa QbEs QiQ Q6q.
Import QSM Qc4 Qat.
Import QdP Qp5.
Import QlW.
Import QjF.
Import QqW QeN SiteTracker.
Import QpX QZA QaT Qau Qa7 Qlf Q7X QaN QfC QyQ.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QaI.
Import QhK QFK Qxe QaMp QzU Qus Qdu QjA QWs Qb0l Qbm Qhl QJ QaP QT Qab.
Import ProtectedGlobal.
Import Qao Qke QcK Q7a.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qg1 Qmo.
Import QT Qfx QaI QJ Qa5 QaR Qab.
Import Qao FrameIterationWork.
Import Qbr QaX Qcw Qeg.
Import QZ6 QbCR QbCW QbCa QbCZ QgA.
Import HostMemory.
Import QbCg QoA QbCm Qarf Qet.
Import SiteTracker.
Import QbCs Qa5 Qbm QfC QaN QqB.
Import QeN.
Import ProtectedGlobal QiQ.
Import QmF QbJ Qom QqN QzU Qus.
Import QjA Qa6 Qgv.
Import QXi QSM Qlf QhS Qeg Qms Qhi Qgq Qj0 Qh8 Qao.
Import Qdr Qat Qab QaP Qp8 Qbb Qb2u.
Import Qha.
Import Qa7 Qau QaT QT QJ.
Import Ast HostMemory.
Import Qa3 QnV.
Import QK1 QIs Qadt.
Import Qha.
Import Qau Qa7.
Import QaT.
Import Qbs.
Import QbO.
Import QaI.
Import Qf1 QaN Qva.
Import ProtectedGlobal.
Import Qc4 Qke QdP QlW.
Import QaR QfC Qqm QJ.
Import Qbb Qao Qa6 QT Qnr Qab Q2b QPh.
Import SourceAllocation.
Import QUR.
Import Qlf QiQ.
Import QDw.
Import QRx.
Import Qxp.
Import QZ6 QgA QmF.
Import Q2b.
Import Qng QPW.
Import QeN Q1B.
Import QbF4.
Import QO2 QPC Qof Qsu QBm Qcw.
Import QUU.
Import Qj5.
Import Qa9F QEN Qa3D.
Import QPa.
Import Qer.
Import Qarf QbCR QbCg QqB QbDQ Qom.
Import QbDU QV5.
Import Q4O.
Import QPh Qnr.
Import QD2 Qr6.
Import Qbs QadT Qwf QtQ Qgi QbCA.
Import QbD4 Q8R QfJ QkI QbF.
Import Qfp QhC Qjd Qjt Qaqt.
Import Qbm QjS QAk Qkh QaX QbX Qfq Qa7 Qa3 QnV QK1.
Import QIs.
Import Q0g.
Import FrameIterationWork.
Import QaR Qa5 QO7 QCE.
Import QjF QrT QlW Qao.
Import MessageFields.
Import QGW.
Import Qab.
Import Qa6 QbY QSX.
Import QbO Qbr QaT Qau Qha QUg QqN Qbb.
Import ProtectedGlobal.
Import Q6q.
Import SiteTracker Qxe.
Import Qus QzU.
Import QiY Qfx.
Import Qdu QaCl QbJ Qc4 QaI.
Import QgU QaN QhK QT Qke QaMp QaP QWs Qaqz Qgq QJ.
Import Qao Q7y Qat QaT.
Import Qhl.
Import Qdu Qab Qbm Qbs QcF QT ProtectedGlobal QzU QcK.
Import QrT QDC QDB QJ Q7a QiQ Qlf.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import QzU QqN QbIW.
Open Scope N_scope.
  Lemma Yhhf {F} g b(s t:state 64 F)o:evaluate(If g b panLang.Skip,s)=(o,t) ->YaZ o -> (o=None/\t=s) \/exists w,eval s g=Some(ValWord w) /\w<>n2w 0/\lchild(If g b panLang.Skip)s b s/\evaluate(b,s)=(o,t).
Proof.
intros E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]|vs|nm fs]|]eqn:V.
2-4:injection E as<- _;contradiction Flow.
match type of E with context[negb ?c]=>destruct c eqn:Z end;cbn[negb]in E.
- left;rewrite evaluate_eqn in E;injection E as<- <-;split;reflexivity.
- right;exists w;split;[reflexivity|split;[intros ->;vm_compute in Z;discriminate Z|split;[|exact E]]].
pose proof(l_branch g b panLang.Skip s w V)as Br;rewrite Z in Br;exact Br.
Qed.
Lemma warm_safe {F}:@YEe F YRN.
Proof.
unfold YRN;apply QzU.YbNj;apply(QqN.YkB 12).
vm_compute;reflexivity.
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
Import Ast.
Import Qdu QJ QT QcK Qxe.
Import SourceSemantics Parameters.
Import QbJE Qlf.
Import QpX SiteTracker QSM.
Import Qbb Qat Qao QcCy.
Import list.
Import pan_commonProps.
Import alignment.
Import Qau Qfq QaT Qa7 QT QJ QaP Qiq Qdr Qat.
Import Base.
Import words alignment.
Import QT Qiq Qab QkZ QBq.
Import SiteTracker ProtectedGlobal Qlf QJ Qa7 Qau.
Import QSM QaT.
Import extra.
Import ffi.
Import QT QJ Qom.
Import panSem.
Import Qau Qa7 Qlf QJ Q6q QT.
Import lemmas.
Import Qab Qau QiQ.
Import QT QJ QaN Qc4 ProtectedGlobal.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT QgU QbX Qab Qau Qfq Qa7 Qao.
Import asm.
Import Qj6 Qke.
Import alist.
Import QT QaP Qao.
Import Qer QaI FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qex Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX Qa7 QK6 Qp8 QKu.
Import panProps.
Import finite_map alist.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qex Qkq.
Import Qeg.
Import Classical.
Import QbJ Qom.
Import QDr Qn5 QLG QCA.
Import Qww Qm6 FirstDirectRows.
Import Qiq QSz QjZ QCy QRp QvH.
Import QA1 Qb14 Qb16 QiG.
Import QkZ.
Import QZA.
Import Qgv.
Import QXi.
Import QhS Qms Qgq Qj0.
Import Qa3 QnV.
Import QK1 QIs Qha Q6q QcDN Qa6 QlW Qhi.
Import Qars.
Import QatT Qdr QBq QaP QqB.
Import QqW Qke QcCy QbJf.
Import Qyl QOH QQg QcF QbKS Qat Qfx Qbs QaI Qfp QSD.
Import QWs QjA QcK Qb0l Qb3g Qbb QaN.
Import ProtectedGlobal.
Import Qh8 Qhl.
Import QaT.
Import QSM Qxe Qnr Q7X Qlf Qau Qa7 QbJB QbJE Qab Qvy QFK QaX QIm Qb1e QoA Qb1h Qb1a Qeg.
Import QT QJ SiteTracker.
Import QE7 QiQ QeN QEg Qkz Qao QHq Qex Qc4 Qdu QpX QbJp QDB.
Import QbK7 QbJw QbJy QbEa QbEs QiQ Q6q Qke.
Import QSM SiteTracker Qc4.
Import Qex.
Import QdP Qp5.
Import QlW.
Import QjF QfC QZA QyQ Qer Qvv Qa6 Qa3.
Import QhK QFK Qxe QaMp Qdu QjA QWs Qvy QcK Qb0l Qhl.
Import Qlf Qfx QaI Qa5 QaR.
Import Qao FrameIterationWork.
Import Qbr QaX Qcw Qeg.
Import ProtectedGlobal.
Import QqB Qdr Qat Qab QaP Qp8 Qb2u.
Import QbJ Qbb Qha.
Import Qa7 Qau QaT QT QJ.
Import Ast HostMemory.
Import Qadt.
Import Qha.
Import Qau Qa7.
Import QaT.
Import Qbs.
Import QbO.
Import QaI.
Import Qf1 QaN Qva.
Import ProtectedGlobal.
Import Qc4 Qke QdP QlW.
Import QaR QfC Qqm QJ.
Import Qbb Qao Qa6 QT Qnr Qab Q2b QPh.
Import SourceAllocation.
Import QaI.
Import Qbs.
Import QUR.
Import QhC Qlf QiQ Qom.
Import QDw Qkh QaR QRx.
Import Qbr.
Import Qxp Qjt Qjd QjS.
Import Qn2.
Import Q8R QZ6 QgA QmF QV5.
Import SiteTracker.
Import QaP.
Import MessageFields.
Import QbO.
Import QD2 Q2b QbF Qng QPW.
Import QaN QeN Q1B.
Import QbF4.
Import QO2 QPC Qof Qsu QbJ QBm Qcw Qr6 QUU Qa5 Qab.
Import Qj5.
Import Qa9F QEN Qa3D.
Import QAk.
Import QPa.
Import ProtectedGlobal.
Import FrameIterationWork Qer.
Import Qdu QkI QfJ Qwf QT Qao Qa6 Qgi QtQ Qbb Qa3 Qarf QJ.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qg1 Qmo.
Import QZ6 QbCW QbCa QbCZ QgA QbCR QbCg QoA QbCm QiQ Qarf Qet.
Import QeN SiteTracker.
Import QqB QbDQ Qom.
Import QbDU QV5.
Import Q4O.
Import QPh Qnr.
Import QD2 Qr6.
Import QaP QadT Qwf QtQ Qgi QbCA.
Import QbD4 Q8R QfJ QkI QbF.
Import Qfp QhC Qjd Qjt Qaqt.
Import QhK Qdu QjS QAk Qkh Qc4.
Import ProtectedGlobal.
Import QaX QgU QbX Qfq Qa7 Qa3 QnV QK1.
Import QIs.
Import Q0g.
Import QaI FrameIterationWork.
Import QaR Qa5 QO7 QCE.
Import QjF QbJ QrT QlW.
Import MessageFields.
Import QGW.
Import Qa6 QaN QbY QSX.
Import QbO Qbr QbA8 Qn2 QaT Qau Qha QUg Qbb Qlf QT QJ Qao Qbs Qab.
Import Parameters.
Import Qbs Qbb.
Import ProtectedGlobal.
Import Q6q.
Import SiteTracker Qxe.
Import Qvy.
Import QiY Qfx.
Import Qdu QaCl QbJ Qc4 QaI.
Import QgU QaN QhK QT Qke QaMp QaP QWs Qaqz Qgq QJ.
Import Q7y QaT.
Import Qhl.
Import ProtectedGlobal QcK.
Import Qgq QcF QHn Qbs Qat QcDN QaN QaX Qom QqB.
Import Qiq QbJ.
Import QT Qao Qer QaI FrameIterationWork QJ Qab.
Import RunInvCont.
Import SiteEm QiY PlacedSites Qro HandlerFam3 Qul CoreSites2 SiteTracker QiQ QuG QjF Qn5 Qa6 QeN QqW Qws QaP QoA Qbb Qo0 CoreSites3.
Import Qdu.
Import list rich_list.
Import Qj6 QbJ QDC.
Import Q6q Qxe Qe3 QiY Qc4 QT QaN Qab QJ Qbs.
Import QbJE Qex.
Open Scope N_scope.
Lemma Yhhg f:YKi f=true ->f=strlit "recover_authority" \/f=strlit "validate_authorization_checks" \/f=strlit "account_exists" \/f=strlit "charge_state_gas" \/f=strlit "charge_gas" \/f=strlit "htab_set" \/f=strlit "get_pre_state_account" \/f=strlit "get_code" \/f=strlit "set_code" \/f=strlit "increment_nonce".
Proof.
intros W;unfold YKi,Yfip in W;apply andb_true_iff in W as(A&B).
cbn[map existsb]in A;repeat rewrite Bool.orb_true_iff in A;repeat rewrite bool_decide_spec in A.
destruct A as[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|E]]]]]]]]]]];[left;exact E|exfalso;subst f;vm_compute in B;discriminate B|do 1 right;left;exact E|do 2 right;left;exact E|do 3 right;left;exact E|do 4 right;left;exact E|do 5 right;left;exact E|do 6 right;left;exact E|do 7 right;left;exact E|do 8 right;left;exact E|do 9 right;exact E|discriminate E].
Qed.
Example no_selection_calls_in_body:allcalls(strlit "recover_authority")Yi2=[] /\allcalls(strlit "validate_authorization_checks")Yi2=[].
Proof. vm_compute;split;reflexivity. Qed.
Example fee_entries:YpT(strlit "charge_gas")=true/\YpT(strlit "charge_state_gas")=true.
Proof. vm_compute;split;reflexivity. Qed.
  End QcDY.
Module QcDZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdu QQ QJ QT QcK Qxe QU.
Import QpX SiteTracker.
Import Q7q Q7a QbJf Qau.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import alignment.
Import Qau QbM Qar Qfq QaT Qa7 QU QQ QT QJ QaP Qiq Qdr Qat.
Import Base.
Import words alignment.
Import Qiq QkZ QBq.
Import Q7a SiteTracker ProtectedGlobal Qlf Qa7 Qau.
Import QT QJ QQ QaT Qab QU Qar Qh8 Qhl.
Import lemmas.
Import Parameters.
Import QaX Qar Qa7 Qau QaT.
Import QqW QeN SiteTracker.
Import QpX QbJf Qlf Qar Qke QcK QaN.
Import ProtectedGlobal QU Qab QQ.
Import QT QJ QWu QSM QbM Q7a Q7q.
Open Scope N_scope.
  Lemma Yhhh {F}(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns:word 64->N->Prop) (s chosen:state 64 F)key:mapped s ->YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s(fun _ _=>False) ->Ya s(strlit "authority")(n2w 0) ->evaluate(YD5,s)=(None,chosen) ->Ya chosen(strlit "authority")key ->key<>n2w 0 ->YlI written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s(fun b len=>b=key/\len=24).
Proof.
intros M Lay Zero Run K NZ.
destruct(YfkP s chosen key M Zero Run K NZ)as(ls&z&_&_&Recover&_).
pose proof Lay as(hp&a&b&X&Ptr&A&Cap&_).
assert(Nonzero:ValWord key<>ValWord(n2w 0))by(intros Eq;injection Eq as Eq;contradiction).
destruct(YfVn(set_locals ls(dec_clock s))z hp _ M Ptr A Cap Recover Nonzero)as(Eq&_);injection Eq as Eq;subst key.
apply(YfoQ written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s hp Lay).
intros hp' row H' R _ b0 len Seg.
rewrite(YmC s hp' hp H' Ptr)in R.
destruct(Ydn s hp row b0 len R Seg)as(_&Le).
unfold YU;right;exact Le.
Qed.
End QcDZ.
Module QcDa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QaI Qag Qjq QJ QT Qfp QbJ QaX Qlf QDE Qat Qbs QaT.
Import panSem.
Import QaT Qau Qbs Qab.
Import finite_map alist.
Import QT QJ QaI.
Import asm.
Import QhK QaN QaX Qa3 Qa6 Qbb QbJ.
Import Parameters.
Import lemmas.
Import Qag QIc QDE Qjq.
Open Scope N_scope.
  Example journal_alloc_key:YdLw(strlit "journal").
Proof. unfold YdLw;vm_compute;reflexivity. Qed.
Example opening_journal_table:List.forallb(entry_ok(strlit "journal")Yd1c)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example opening_journal_check:keeps_key(strlit "journal")Yd1c(Yh guestFn_frame_open)=true.
Proof. vm_compute;reflexivity. Qed.
End QcDa.
