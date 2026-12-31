From Candidate Require Import ProofBatch0131 ProofBatch0126 ProofBatch0000 ProofBatch0014 ProofBatch0007 ProofBatch0024 ProofBatch0022 ProofBatch0076 ProofBatch0023 ProofBatch0078 ProofBatch0019 ProofBatch0021 ProofBatch0054 ProofBatch0004 ProofBatch0077 ProofBatch0002 ProofBatch0120 ProofBatch0080 ProofBatch0067 ProofBatch0011 ProofBatch0055 ProofBatch0058 ProofBatch0035 ProofBatch0001 ProofBatch0057 ProofBatch0013 ProofBatch0012 ProofBatch0003 ProofBatch0130 ProofBatch0085 ProofBatch0088 ProofBatch0095 ProofBatch0090 ProofBatch0104 ProofBatch0103 ProofBatch0079 ProofBatch0065 ProofBatch0070 ProofBatch0040 ProofBatch0047 ProofBatch0072 ProofBatch0068 ProofBatch0051 ProofBatch0089 ProofBatch0128 ProofBatch0093 ProofBatch0029 ProofBatch0018 ProofBatch0006 ProofBatch0063 ProofBatch0034 ProofBatch0028 ProofBatch0039 ProofBatch0118 ProofBatch0073 ProofBatch0075 ProofBatch0045 ProofBatch0025 ProofBatch0125 ProofBatch0032 ProofBatch0036 ProofBatch0114 ProofBatch0100 ProofBatch0086 ProofBatch0101 ProofBatch0092 ProofBatch0074 ProofBatch0102 ProofBatch0026 ProofBatch0059 ProofBatch0083 ProofBatch0108 ProofBatch0082 ProofBatch0091 ProofBatch0084 ProofBatch0062 ProofBatch0044 ProofBatch0056 ProofBatch0046 ProofBatch0066 ProofBatch0097 ProofBatch0010 ProofBatch0124 ProofBatch0081 ProofBatch0123 ProofBatch0043 ProofBatch0106 ProofBatch0098 ProofBatch0071 ProofBatch0094 ProofBatch0116 ProofBatch0069 ProofBatch0129 ProofBatch0053 ProofBatch0037 ProofBatch0008 ProofBatch0020 ProofBatch0096 ProofBatch0111 ProofBatch0121 ProofBatch0122 ProofBatch0127 ProofBatch0087 ProofBatch0064 ProofBatch0052 ProofBatch0105 ProofBatch0109 ProofBatch0110 ProofBatch0099 ProofBatch0005 ProofBatch0009 ProofBatch0038 ProofBatch0041 ProofBatch0115 ProofBatch0112 ProofBatch0113 ProofBatch0061.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
Module QcdD.
Import QcdC QcTS QuY QU QN.
Import QaF FrameIterationWork QJ Qac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qag Qb6N QQ QaI Qb9 Qab QlO Qb6J QcF QN Qae Qbs.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbr Qb8 QaR Qa5 QbU QaB Qaf Qab Qao QhE.
Import HostMemory.
Import QcbB QxR Qwg QhU QQO.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcdB.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qwg.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Definition ordinary_cache_sites(s:S) := (forall a b,reached driver s Ybq a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybq,a)=(None,b) ->lower<=clock b ->YdR G s a lower ->G a -> (Ya b(strlit "go")(n2w 0) /\Done b) \/G b) /\ (forall a b(op:word 8),reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~(Ye5 a op/\Ycp a) ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->YxG G s a b lower ->YdR G s a lower ->G a ->G b).
Theorem ordinary_cache_return(s t:S)rv:mapped s ->G s ->(~YAT s ->~YBy s ->ordinary_cache_sites s) ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Done t.
Proof.
intros M Init Sites Run Time.
refine(ordinary_cache_active start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room s t rv M Init _ Run).
intros More Other0;destruct(Sites More Other0)as(Finish&Other).
pose proof(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns)as Lf.
pose proof(process_exit_frame start)as FrameAny.
assert(Gf:forall x y,Yl y=Yl x ->Done x ->Done y)by(intros x y E;exact(FrameAny x y bs arr tx msg fence first packet E)).
apply(Yi0J G(fun x=>Done x)s t rv lower Lf Gf Init(proj2(proj2 Init)));[|exact Run|exact Time].
intros x y j(pre&Prefix&History&On0& ->)At Iter Work Cut Before.
assert(Above:lower+1<=clock pre).
{ pose proof(evaluate_clock _ _ _ _ Iter)as ClockBound;change(clock y<=clock pre-1)in ClockBound.
destruct(Ye8 _ On0)as(w&_&_&Pos);lia. }
destruct(YiQ6 driver s(dec_clock pre)y(YJ _ _(proj1 M)_ _ At)At Iter)as[(mid&fin&Site&_&Done0&Frame&End& ->)|(pc&out&Site&Body& -> &Pc&NC)].
- assert(Origin:YdR G s mid lower)by(exists pre;exact(conj Prefix(conj On0(conj Above(conj Frame History))))).
destruct(Finish _ _ Site Done0 End Cut Origin(Lf _ _ Frame Before))as[(Stop&Z)|Next].
+split;[eapply(Gf fin);[reflexivity|exact Z]|].
intro On;destruct(Ye8 _ On)as(w&Guard&Pos&_).
pose proof(Ycw(dec_clock pre)fin(strlit "done")(strlit "go")(n2w 0)ltac:(discriminate)Stop)as Go.
cbn[Yaq eval]in Guard;rewrite Go in Guard;injection Guard as<-;contradiction Pos;reflexivity.
+split;[eapply(Gf fin);[reflexivity|exact(proj2(proj2 Next))]|].
intros _;eapply(Lf fin);[reflexivity|exact Next].
- set(a:=Ybg(YaX(dec_clock pre))pc)in*.
pose proof(Lf(dec_clock pre)a eq_refl Before)as La;destruct(YTW a out Body)as(op&Fetch).
assert(Origin:YdR G s a lower)by(exists pre;exact(conj Prefix(conj On0(conj Above(conj eq_refl History))))).
pose proof(YijP s pre out t pc rv lower G Run Time Prefix History On0 Iter Body Pc NC)as Edge.
assert(Next:G out).
{ destruct(classic(Ye5 a op/\Ycp a))as[(Test&ev&rec&Fr&Low&Gap&St)|No];[|exact(Other a out op Site Fetch No Body Cut Edge Origin La)].
destruct La as(Reg&Cold&Cache).
pose proof(proj1 Reg)as(hp&os&fs&ws0&Ptr&Al&Max&_).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YGE a out ev rec hp op Test Fetch Ma Fr Low Gap St Ptr Max Body)as(S&K&W).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
assert(F:table_heap_frame a out hp hp).
{ constructor;[exact Ptr|unfold Yn;rewrite K by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|apply K;cbn;tauto|apply K;cbn;tauto|exact Dom|exact Byte|exact W]. }
split.
- refine(Yhp a out _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ma Reg Owned Room F _ _);apply K;cbn;tauto.
- exact(packet_cache_open start a out hp hp bs pl rows n bo arr tx log buf msg fence first packet F(Yap _ _(proj1 ws_pointer_after_init) (Yz,a) (proj1 Ma)eq_refl _ _ Body)Cold Cache). }
split;[eapply(Gf out);[reflexivity|exact(proj2(proj2 Next))]|intros _;eapply(Lf out);[reflexivity|exact Next]].
Qed.
End Driver.
End QcdD.
Module QcdE.
Import QWX QcKb Qfk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qaa Qab QN Qar Qau.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yi.
Import QcC.
Import Qag ProtectedGlobal QQ QZ.
Import pan_commonProps.
Import list.
Import Qcar QJ Qab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qao ProtectedGlobal Qag QQ QN QT QJ Qab.
Open Scope N_scope.
Local Opaque evaluate.
Import QxR Qat QT Qdw QUM Qy9 QQ QJ QcWe QcSa Qb9A QcF QN Qar Qcu.
Open Scope N_scope.
Import alignment.
Import Qb4h Qt4 QWu.
Import Qcd8 QbmO QQn Qqi QhU.
Theorem restore_ordinary_cache_clear(start s t:S)bs pl rows n bo arr tx log buf address msg fence first floor packet rv prior:mapped s ->Yaw s ->YbV bs tx log bo arr floor ->Yr8 s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior ->YS2(w2n tx)prior ->cache_journal_clear s bs arr tx log ->evaluate(Yh guestFn_state_restore,s)=(Some(panSem.Return rv),t) ->process_cache_exit start s bs arr tx msg fence first packet ->YnO s bs pl rows n bo arr tx log buf msg fence first ->cache_journal_clear t bs arr tx log/\ (forall w q,Yaz s w q ->Yaz t w q) /\ YnO t bs pl rows n bo arr tx log buf msg fence first/\ process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros M Links Bounds Live Floor Clear Run Exit(world&item&Gaps&Place&Cache&Sep&Tables).
pose proof(restore_process_cache start s t bs pl rows n bo arr tx log buf address msg fence first floor packet rv prior M Links Bounds Live Floor Clear Run Exit)as New.
enough(Both:cache_journal_clear t bs arr tx log/\ (forall w q,Yaz s w q ->Yaz t w q) /\ YnO t bs pl rows n bo arr tx log buf msg fence first).
{ destruct Both as(C&W&Created);exact(conj C(conj W(conj Created New))). }
destruct New as(w&next&owns&bytes&_&_&_&_&_&Loc&Curr&_).
pose proof(Yap _ _(proj1 ws_pointer_after_init) (Yh guestFn_state_restore,s) (proj1 M)eq_refl _ _ Run)as Ws.
pose proof Cache as(hp&Ptr&A&Cap&Low&Ready).
pose proof Curr as(_top&_&_&_&_&Key&_).
pose proof Ready as(Key0& (_&Slot) &_&Room&_).
assert(EqW:world=w)by(assert(EqWs:FLOOKUP(globals t)(strlit "ws")=Some(ValWord world))by(exact(eq_trans Ws Key0));rewrite Key in EqWs;now injection EqWs). subst world.
destruct(Y4j s t _ Run)as(last&W&_& ->).
destruct(YME s last bs pl rows n bo arr tx log buf address msg fence first floor M Links Bounds(YVQ s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior Live)W)as(_&_&_&Reserve&Pass).
assert(Same:item=next).
{ apply(descriptor_same s(empty_locals last)w item next Cache Curr).
destruct Place as(lo&hi&Min&tab&_&_&_&_&Eq&Limit&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Below:w2n bs<=w2n tx)by(unfold YbV in Bounds;lia).
assert(Bound:w2n tx<=w2n hp).
{ destruct Tables as(h&_&_&_&H&_&_&BT&TF&FM&MF&FH&_).
rewrite(YmC s hp h Ptr H);lia. }
assert(Keep:forall b i,w2n w<=w2n b ->w2n b+i+8<=w2n bs ->Yj(empty_locals last)b i=Yj s b i).
{ intros b i L U;unfold Yj.
refine(proj2(Pass w(w2n bs-w2n w) (fun _=>False)_ _ _(QcSa.journal_before_transaction s bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first prior w(w2n bs-w2n w)Live Floor Links ltac:(lia))) (b+n2w i)%w _).
- unfold sourceBase in Low;lia.
- lia.
- intros ht Ph;rewrite(YmC s ht hp Ph Ptr);lia.
- unfold YA;rewrite Yo by(pose proof(w2n_lt bs);lia);lia. }
intros[Bad|(i&I&Bad)];apply Bad;apply Keep;try cbn in I;lia. }
subst next.
split.
{ intros other row C _ b len Seg Up Late.
destruct(live_cache_unique _ w item other row Curr C)as(-> & ->).
intros count i h row0 J I Slot0 Hp Ready0 Ne.
exact(Yi1V s last bs pl rows n bo arr tx log buf address msg fence first _ b len(YVQ s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior Live)Tables(or_intror(or_intror Seg)) (Clear w item Cache Place b len Seg Up Late)Pass count i h row0 J I Slot0 Hp(Yzp(empty_locals last)last h row0 eq_refl Ready0)Ne). }
split.
{ intros other row C;destruct(live_cache_unique s w item other row Cache C)as[-> ->];exact Curr. }
apply(creation_cache_frame last(empty_locals last)bs pl rows n bo arr tx log buf msg fence first eq_refl).
exists w,item;exact(conj Gaps(conj Loc(conj Curr(conj Sep(Reserve _ Tables))))).
Qed.
Theorem restore_ordinary_cache(start s t:S)bs pl rows n bo arr tx log buf address msg fence first floor packet rv prior:mapped s ->Yaw s ->YbV bs tx log bo arr floor ->Yr8 s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior ->YS2(w2n tx)prior ->cache_journal_clear s bs arr tx log ->evaluate(Yh guestFn_state_restore,s)=(Some(panSem.Return rv),t) ->process_cache_exit start s bs arr tx msg fence first packet ->YnO s bs pl rows n bo arr tx log buf msg fence first ->YnO t bs pl rows n bo arr tx log buf msg fence first/\ process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros M Links Bounds Live Floor Clear Run Exit Cold.
exact(proj2(proj2(restore_ordinary_cache_clear start s t bs pl rows n bo arr tx log buf address msg fence first floor packet rv prior M Links Bounds Live Floor Clear Run Exit Cold))).
Qed.
End QcdE.
Module QcdF.
Import QuY QcdA Qaq QU QN.
Import QaF FrameIterationWork QJ Qac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Ql3 QQ QaI Qb9 Qab QlO QcF Qn6 QN Qbs.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbr QaR Qa5 Qab Qao QhE.
Import HostMemory.
Import QcbB QxR Qwg QQO.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcdB QdQ Quv Qge QgB QJ3 QcdD.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qwg.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Definition ordinary_cache_branches(s:S) := (forall a b,reached driver s Ybq a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybq,a)=(None,b) ->lower<=clock b ->YdR G s a lower ->G a -> (forall q args x body ls rt v z,reached QdQ.epilogue_call a q x ->YN q(strlit "state_restore")args ->QJ.entry_call x(strlit "state_restore")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(Some(panSem.Return v),z) ->lower<=clock z ->Yl call=Yl a ->G call ->G z) /\ (forall ep,evaluate(QdQ.epilogue_call,a)=(None,ep) ->eval ep YlE=Some(ValWord(n2w 0)) ->reached Ybq a Yf8 ep ->evaluate(Yf8,ep)=(None,b) ->G ep ->G b)) /\ (forall a b(op:word 8),reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~(Ye5 a op/\Ycp a) ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->YxG G s a b lower ->YdR G s a lower ->G a ->G b).
Lemma ordinary_cache_split(s:S):mapped s ->ordinary_cache_branches s ->ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s.
Proof.
intros M(Branches&Other);split;[|exact Other].
intros a b At D E Cut Origin Ga.
pose proof(path_mapped _ _ _ _ M At)as Ma.
destruct(Branches a b At D E Cut Origin Ga)as(Restore&Child).
destruct(YetV a b D E)as(ep&_&Epi&Exit).
assert(Time:lower<=clock ep).
{ destruct Exit as[(_&Run)|(_&_&Run)];pose proof(evaluate_clock _ _ _ _ Run);lia. }
pose proof(YijK a ep G lower(proj1 Ma) (live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns)Restore Epi Time Ga)as Ge.
destruct Exit as[(_&Run)|(Kind&Path&Arm)].
- left;split;[exact(YbMN ep b Run)|].
exact(proj2(proj2(cache_root_finish start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room ep b(YI _ _ _ _ Epi Ma)Run Ge))).
- right;exact(Child ep Epi Kind Path Arm Ge).
Qed.
End Driver.
End QcdF.
Module QcdG.
Import QN.
Import FrameIterationWork QJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QQ QaI Qab QlO QcF QjV QN Qbs Qcu.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbr QaR Qa5 Qab Qao QhE.
Import HostMemory.
Import QcbB QxR Qwg QQO.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcdB QcdD QaC Qat QT Qdw QbS QUM Qy9 QQ QJ Qfo QcSb QcSY QcSZ Qoi QcF QjV QN Qade Qcu.
Open Scope N_scope.
Import alignment.
Import QcdE Qcd8 QcdF QcWe.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qwg.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Definition replay_data(call:S):=Yaw call/\YzB call dir(w2n tx) /\cache_journal_clear call bs arr tx log/\ exists address,Yj7 call bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx).
Theorem ordinary_replay_call(call z:S)v:mapped call -> (forall b k,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b k ->owns b k) ->YbV bs tx log bo arr floor ->evaluate(Yh guestFn_state_restore,call)=(Some(panSem.Return v),z) ->G call -> (FLOOKUP(locals call)(strlit "snap")<>FLOOKUP(globals call)(strlit "journal_n") ->replay_data call) ->G z.
Proof.
intros Ms Base Bounds Ev Gc Replay.
destruct(classical_dec(FLOOKUP(locals call)(strlit "snap")=FLOOKUP(globals call)(strlit "journal_n")))as[Eq|Ne].
- pose proof(YdCK call z v Eq Ev)as ->.
exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns call(empty_locals call)eq_refl Gc).
- pose proof(Replay Ne)as Direct.
destruct Direct as(Links&Limit&Clear&address&Live).
destruct Gc as(R&Cold&Cache).
split.
+pose proof(YiNF bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns call z address Ms Links Bounds Live(proj2 R)Limit)as Separate0.
destruct(Y4j call z _ Ev)as(last&W&_& ->).
destruct(YiND bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns call(empty_locals last) (fun b len K=>Base b len(or_introl K))Separate0 call last eq_refl eq_refl W)as(addr&prior&Seed&Steps).
apply(Ygs last(empty_locals last)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl).
exact(YiN5 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns call last addr prior Base Room Ms Links Bounds Seed W R Steps).
+destruct Live as(prior&Live&Floor).
exact(restore_ordinary_cache start call z bs pl rows n bo arr tx log buf address msg fence first floor packet v prior Ms Links Bounds Live Floor Clear Ev Cache Cold).
Qed.
End Driver.
End QcdG.
Module QcdH.
Import Qcu.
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
Import Qbgh QZ Qdw QAx Qaa Qao Qoq QnA QN Qau Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import QPE QcWh QcdG QEP Qcd8 Qqi QcC Qfk Qy9 Qat QQ Qbs.
Lemma YijR(x y:T)bs pl rows n bo arr tx log buf dir msg fence first floor:mapped x ->YbV bs tx log bo arr floor ->Yaw x ->YnO x bs pl rows n bo arr tx log buf msg fence first ->cache_journal_clear x bs arr tx log ->YiX7 bs pl rows n bo arr tx log buf dir msg fence first x ->YlP x y ->replay_data bo arr pl rows n bs msg tx log buf dir fence first y.
Proof.
intros M Bounds Links(world&item&_&Place&Cache&_&Tables)Clear Start Op.
destruct(YiXA bs pl rows n bo arr tx log buf dir msg fence first x y floor M Bounds Start Op)as(Limit&End).
destruct Op as(G&D&B&W).
destruct Bounds as(Before&After&Bo&Arr&_).
destruct Start as(_&address&prior&Prev&Fit).
pose proof(YVQ x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior Prev)as Live.
pose proof Live as(rn&_&_&N&Cap&_&_& (h&_&_&_&H&Al&Max&_&TL&MF&Fst&Limit0&_) &_).
assert(Keep:forall a,w2n a+8<=w2n h ->memory y a=memory x a).
{ intros a A;apply W;change(w2n h<=scratchStart)in Max;lia. }
split.
- refine(Yut x y bs tx msg fence first _ h h Tables _ Links).
constructor;[exact H|unfold Yn;now rewrite G|exact Al|split;[lia|exact Max]|now rewrite G|now rewrite G|exact D|exact B|exact Keep].
- refine(conj Limit(conj _ End)).
assert(New:Yaz y world item).
{ destruct Cache as(top&P&A&Top&Low&C).
exists top;refine(conj _(conj A(conj Top(conj Low _)))).
- unfold Yn;now rewrite G.
- refine(YiR x y top top world item C(N.le_refl _)_ D B _);[now rewrite G|].
intros b len a R(_&Hi);apply W.
pose proof(proj2(proj2(YlB x top world item Low C b len R))).
change(w2n top<=scratchStart)in Top;lia. }
intros w row Cy _ b len Seg Up Late.
destruct(live_cache_unique y world item w row New Cy)as(-> & ->).
pose proof(Clear world item Cache Place b len Seg Up Late)as Sep.
intros count i hp r J I Slot Hp Ready NotTx.
rewrite G,N in J;injection J as<-.
unfold Yn in Hp;rewrite G,H in Hp;injection Hp as<-.
rewrite(YeXj x y log tx h i 0 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Keep)in Slot.
refine(Sep rn i h r N I Slot H _ _).
+pose proof Ready as(Base&Width&Wide&Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yl6 y x h h _ _ _(table_lanes r)_ Content(N.le_refl _)Width eq_refl(eq_sym D)(eq_sym B)).
intros c k a Region(Lo&Hi);symmetry;apply Keep;pose proof(YRL y h r c k Ready Region);lia.
+intros(off&Io&S);apply NotTx;exists off;split;[exact Io|].
unfold Yj in S|-*;rewrite Keep;[exact S|].
rewrite Yo by(pose proof(w2n_lt h);cbn in Io;lia);cbn in Io;lia.
Qed.
End QcdH.
Module QcdI.
Import QZ QcdA Qgz QN.
Import FrameIterationWork QJ Qac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Ql3 QQ QaI Qab QlO QcF Qn6 QN Qae Qbs Qcu.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbr QaR Qa5 Qab Qao QhE.
Import HostMemory.
Import QcbB QxR Qwg QQO.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcdB QdQ QcdD Qat QT Qdw QQ Qac QJ Qfo QcSb QcSY QcSZ Qoi QcF QN Qak Qcu.
Open Scope N_scope.
Import alignment.
Import QcdE Qcd8 QcdF QcWe.
Import QWX Qhb Qfo Qae Qqi QcC Qcd9 QQn QxR QcWh.
Import ListNotations.
Lemma cache_clear_same(x y:S)bs arr tx log:Yl y=Yl x ->cache_journal_clear x bs arr tx log ->cache_journal_clear y bs arr tx log.
Proof.
intros E Old w row Live Place b len Seg Up Late count i hp r J I Slot Hp Ready NotTx.
assert(X:Ych x w bs).
{ change(Ych(Yl x)w bs);rewrite<-E;exact Place. }
pose proof(YpV y x w row Live(f_equal(fun s=>(memory s,globals s)) (eq_sym E)) (f_equal(@memaddrs 64 _) (eq_sym E))(f_equal(@be 64 _) (eq_sym E)))as C.
assert(G:globals y=globals x)by exact(f_equal(@globals 64 _)E).
assert(M:memory y=memory x)by exact(f_equal(@memory 64 _)E).
unfold Yj in Slot,NotTx;unfold Yn in Hp;rewrite G in J,Hp;rewrite M in Slot,NotTx.
exact(Old w row C X b len Seg Up Late count i hp r J I Slot Hp(Yzp y x hp r(eq_sym E)Ready)NotTx).
Qed.
Lemma epilogue_cache_clear(start a ep:S)bs pl rows n bo arr tx log buf dir msg fence first floor packet frames:mapped a ->Yaw a ->YbV bs tx log bo arr floor ->YfX bs pl rows n bo arr tx log buf msg fence first a frames ->YzB a dir(w2n tx) ->YnO a bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start a bs arr tx msg fence first packet ->evaluate(QdQ.epilogue_call,a)=(None,ep) ->cache_journal_clear ep bs arr tx log/\(forall w q,Yaz a w q ->Yaz ep w q).
Proof.
intros M Ca Bounds Head Limit Cold Exit Epi.
refine(YijK a ep(fun x=>cache_journal_clear x bs arr tx log/\ forall w q,Yaz a w q ->Yaz x w q)0(proj1 M)_ _ Epi(N.le_0_l _) (conj(proj1(YijJ a bs pl rows n bo arr tx log buf msg fence first frames Head))(fun _ _ C=>C))).
{ intros x y E(C&Keep);split;[exact(cache_clear_same x y bs arr tx log E C)|].
intros w q L;exact(YpV x y w q(Keep w q L) (f_equal(fun s=>(memory s,globals s))E) (f_equal(@memaddrs _ _)E) (f_equal(@be _ _)E)). }
intros q args x body ls rt v z Hit Here Enter call Ev Time Same(Clear&Keep).
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(Yh guestFn_state_restore,One)))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ M Hit)as Mx.
pose proof Enter as(vs&Args&Lookup&Tick).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Lookup)as ->.
destruct(YijL a call bs pl rows n bo arr tx log buf msg fence first frames dir Same Ca Limit Head)as(Links&_&_&address&prior&Live&Floor).
destruct(restore_ordinary_cache_clear start call z bs pl rows n bo arr tx log buf address msg fence first floor packet v prior Mx Links Bounds Live Floor Clear Ev(process_exit_frame start a call bs arr tx msg fence first packet Same Exit) (creation_cache_frame a call bs pl rows n bo arr tx log buf msg fence first Same Cold))as(C&Transfer&_).
exact(conj C(fun w row L=>Transfer w row(Keep w row L))).
Qed.
End QcdI.
Module QcdJ.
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
Import QfR Qat Qdw Qy9 QQ Qab QcSa Qb9A QN Qae Qcu.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qk9 QbW Qt4.
Import QbXK Qb1 Qb9B Qao Qjk QZ QcXA QcWh QJ ProtectedGlobal QU Qag Qew.
Import Qad Qaa.
Lemma YijS {F}(en sn mid:state 64 F)child bs pl rows n bo arr tx log buf dir msg fence first floor(owns:word 64->N->Prop):mapped en ->YbV bs tx log bo arr floor ->Yaw en ->Ybi en child msg ->YH child ->YiX7 bs pl rows n bo arr tx log buf dir msg fence first en -> (forall b len,owns b len ->88<=w2n b/\24<=len) ->Yfv dir(w2n arr+128) (w2n tx)owns en ->Yl sn=Yl en ->Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->Yj sn child 160<>panSem.Word(n2w 0) ->evaluate(YcA,sn)=(None,mid) ->Yj mid child 160<>panSem.Word(n2w 0) /\ Yfv dir(w2n arr+128) (w2n tx)owns mid/\Ybi mid child msg.
Proof.
intros M Bounds Links Child Fr(_&addr&prior&State&Floor)Sizes Read Eq K C NZ Run.
assert(Ms:mapped sn)by(change(mapped(Yl sn));now rewrite Eq).
destruct(YgMY sn mid child Ms K C NZ Run)as(e&last&Fe&W&Fl).
pose proof(eq_trans Fe Eq)as Frame.
assert(Me:mapped e)by(change(mapped(Yl e));now rewrite Frame).
pose proof(Ycb en e Frame Links)as Le.
pose proof(YJ6 en e bs pl rows n bo arr tx first log(n2w 0)addr(BuilderKeyBuffer buf)msg fence first prior Frame State)as Live.
pose proof(YVQ e bs pl rows n bo arr tx first log(n2w 0)addr(BuilderKeyBuffer buf)msg fence first prior Live)as Old.
destruct(YME e last bs pl rows n bo arr tx log buf addr msg fence first floor Me Le Bounds Old W)as(_&_&Protected&_&Pass).
split.
{ unfold Yj;rewrite(f_equal(@memory _ _)Fl:memory mid=memory last).
rewrite(proj1 Protected).
- rewrite(f_equal(@memory _ _)Fe:memory e=memory sn);exact NZ.
- change(w2n Yy)with scratchStart;destruct Fr as(L&Top&_).
rewrite Yo by(assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
split.
2:{ exact(Yoq last mid child msg(f_equal memory Fl) (Yf1l e last bs pl rows n bo arr tx log addr(BuilderKeyBuffer buf)msg fence first child Old Protected Pass Fr(Yoq en e child msg(f_equal memory Frame)Child))). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof Live as(_&_&_&_&_&_& (hp&_&_&_&H&_&Max&_&Tx&Fence&Msg&Fit&_) &_).
refine(YN2 dir tx _ owns sn mid Ms(Yow _ _ _ _ en sn Eq Read)_ Dom Byte _ _ _).
- intros h Ptr.
assert(He:Yn e h)by(change(Yn(Yl e)h);now rewrite Fe).
unfold Yn in He,H;rewrite H in He;injection He as<-.
destruct(proj2(proj2(proj2 Protected)) (w2n hp)(ex_intro _ hp(conj H(conj(N.le_refl _)Max))))as(top&Stop&G&_).
exists top;split;[change(Yn(Yl mid)top);now rewrite Fl|exact G].
- refine(Yap(strlit "bal_accounts")YhK _(YcA,sn)(proj1 Ms)_ _ _ Run);vm_compute;reflexivity.
- refine(Yap(Yaf false)YhK _(YcA,sn)(proj1 Ms)_ _ _ Run);vm_compute;reflexivity.
- intros b len O _ End p Cell;destruct(Sizes b len O)as(L&Size).
assert(Below:forall q,Yn e q ->w2n b+len<=w2n q).
{ intros q Q;unfold Yn in H,Q;rewrite H in Q;injection Q as<-;lia. }
pose proof(journal_before_transaction e bs pl rows n bo arr tx log addr(BuilderKeyBuffer buf)msg fence first prior b len Live Floor Le End)as Group.
exact(eq_trans(f_equal(fun x=>memory x p)Fl) (eq_trans(proj2(Pass b len(fun _=>False)L Size Below Group)p Cell)(f_equal(fun x=>memory x p)Fe))).
Qed.
End QcdJ.
Module QcdK.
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
Import QbRE QT Qao QaG QQ QJ Qaj QcF Qae Qbs Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Import Qag QhU.
Theorem YijT {F}(en z:state 64 F)child hp err:mapped en ->YE en child ->YH child ->Yn en hp ->aligned 3 hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")err),z) ->table_heap_frame en z hp hp/\ FLOOKUP(globals z)(strlit "bal_accounts")=FLOOKUP(globals en)(strlit "bal_accounts") /\ FLOOKUP(globals z)(strlit "bal_idx_accts")=FLOOKUP(globals en)(strlit "bal_idx_accts") /\ FLOOKUP(globals z)(strlit "ws")=FLOOKUP(globals en)(strlit "ws").
Proof.
intros M Active Fr Ptr Al Max Run.
set(P:=fun x:state 64 F=>table_heap_frame en x hp hp/\ FLOOKUP(globals x)(strlit "bal_accounts")=FLOOKUP(globals en)(strlit "bal_accounts") /\ FLOOKUP(globals x)(strlit "bal_idx_accts")=FLOOKUP(globals en)(strlit "bal_idx_accts")).
assert(Init:P en).
{ split;[constructor;auto;lia|auto]. }
assert(Heap:forall x,P x ->exists p,Yn x p/\aligned 3 p/\w2n p<=w2n Yy).
{ intros x(Frame&_);destruct Frame;exists hp;auto. }
assert(Transfer:forall x y p,mapped x ->table_heap_frame x y p p ->FLOOKUP(globals y)(strlit "bal_accounts")=FLOOKUP(globals x)(strlit "bal_accounts") ->FLOOKUP(globals y)(strlit "bal_idx_accts")=FLOOKUP(globals x)(strlit "bal_idx_accts") ->P x ->P y).
{ intros x y p Mx[X Y Ay By B T D E Keep]A I([U V _ _ B0 T0 D0 E0 Prior] &A0&I0).
assert(Eq:p=hp)by(unfold Yn in X,V;rewrite X in V;now injection V).
subst p;split;[|exact(conj(eq_trans A A0)(eq_trans I I0))].
constructor;try assumption;try congruence.
intros a End;rewrite Keep,Prior by assumption;reflexivity. }
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx Eq D E Px.
pose proof(f_equal fst Eq:memory y=memory x)as Mem;pose proof(f_equal snd Eq:globals y=globals x)as Gl.
pose proof Px as([_ Top _ _ _ _ _ _ _] &_).
apply(Transfer x y hp Mx);[constructor;[exact Top|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact D|exact E|intros a _;now rewrite Mem]|now rewrite Gl|now rewrite Gl|exact Px]. }
destruct(Yg6M P child Fr Move Heap Transfer en z err M(conj Init Active)Run)as(Frame&A&I).
exact(conj Frame(conj A(conj I(Yap _ _(proj1 ws_pointer_after_init) (Yh guestFn_create_finish,en)(proj1 M)eq_refl _ _ Run)))).
Qed.
End QcdK.
Module QcdL.
Import Qae QxR Qao.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcK Q2i QOW Qcw FrameIterationWork QbL Qao QaG QbK QaU QQ Qpx Qi0 Qac Qaq QJ QaW Qab Qaj QcSG QlO QcF QN QS6 Qnw Qco.
Import Q9g QfU SiteTracker QAJ QR0 QbxL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QcSI QG QT Q7S.
Import extra.
Import QcbB QxR Qwg QhU QQO Qag Qbs.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcdB QcdD QjK.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qwg.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Local Abbreviation step x y:=(G x ->G y).
Lemma ordinary_keep(x y:S)hp:mapped x ->Yn x hp ->memaddrs y=memaddrs x ->be y=be x ->FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") ->Yesp x y ->step x y.
Proof.
intros M H Dom Byte Ws(Keys&Words) (Re&Cold&Cache).
pose proof(proj1 Re)as(top&os&fs&warm&Ptr&Al&Max&_).
assert(Eq:hp=top)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst top.
assert(Frame:table_heap_frame x y hp hp).
{ constructor;[exact Ptr|unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|intros a Bound;apply Words;change(w2n hp<=scratchStart)in Max;lia]. }
split.
- refine(Yhp x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Re Owned Room Frame _ _);apply Keys;cbn;tauto.
- exact(packet_cache_open start x y hp hp bs pl rows n bo arr tx log buf msg fence first packet Frame Ws Cold Cache).
Qed.
Lemma ordinary_scratch_step(p:prog 64)(x y en:S)o:mapped en ->reached Qcw.finish_body en p x ->Yesp x y ->evaluate(p,x)=(o,y) ->step x y.
Proof.
intros M At Frame E R.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
pose proof(proj1(proj1 R))as(hp&os&fs&warm&Ptr&_).
refine(ordinary_keep x y hp Mx Ptr Dom Byte _ Frame R).
exact(Yap _ _(proj1 ws_pointer_after_init) (p,x) (proj1 Mx) (proj1(Yaj _ _(proj1 ws_pointer_after_init)Qcw.finish_body en p x(proj1 M)eq_refl At))_ _ E).
Qed.
Definition ordinary_finish_writers(en:S) :=forall site f args x body ls rt r z,finish_allow f=true ->lreach Qcw.finish_body en site x ->YN site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->match YAY f with|finish_other=>step call z|finish_stack|finish_copy=>G call ->YQh x f args|_=>True end.
Theorem ordinary_finish_effects(en z:S)r:mapped en ->empty_word en -> (exists kid rec parent,YE en kid/\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\ memory en rec=panSem.Word parent/\YH kid/\YH parent) ->ordinary_finish_writers en ->evaluate(Qcw.finish_body,en)=(r,z) ->Yah r ->lower<=clock z ->step en z.
Proof.
intros M EmptyAtEntry(kid&rec&parent&Active&Cur&Par&Fk&Fp)Calls Run Flow Cut Init.
set(P:=fun x:S=>exists y,mapped y/\G y/\Yx x=Yx y/\memaddrs x=memaddrs y/\be x=be y).
assert(Intro:forall x,mapped x ->G x ->P x)by(intros x Mx Gx;exists x;auto).
assert(Move:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y A D B(u&Mu&Gu&Ax&Dx&Bx);exists u;exact(conj Mu(conj Gu(conj(eq_trans A Ax)(conj(eq_trans D Dx)(eq_trans B Bx))))). }
assert(Get:forall x,P x ->G x).
{ intros x(y&My& (Ry&W) &E&D&B);injection E as Mem Gl.
pose proof(proj1 Ry)as(h&os&fs&ws0&Ptr&Al&Max&_).
apply(ordinary_keep y x h My Ptr D B);[now rewrite Gl|split;intros;[now rewrite Gl|now rewrite Mem]|exact(conj Ry W)]. }
assert(Carry:forall x y,mapped y ->step x y ->P x ->P y).
{ intros x y My S Px;exact(Intro y My(S(Get x Px))). }
assert(Time:forall p x o y,reached Qcw.finish_body en p x ->evaluate(p,x)=(o,y) ->lower<=clock y).
{ intros p x o y At E;pose proof(YaP _ _ _ _ At)as T;rewrite Run,E in T;cbn[snd]in T;lia. }
assert(Plan:ProofBatch0063.QfU.Yxm Qcw.finish_body en P Qcw.finish_body).
{ refine(Yet6 Qcw.finish_body en P M Move _ _ _ _).
- intros x y E;apply(Move x y);[exact(f_equal(@Yx HostMemory.HostMemory)E)|exact(f_equal(@memaddrs 64 HostMemory.HostMemory)E)|exact(f_equal(@be 64 HostMemory.HostMemory)E)].
- intros k e K x o y Lex Px E Out;pose proof(Yaa _ _ _ _ Lex)as At;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y(YI _ _ _ _ E Mx));[|exact Px].
refine(ordinary_scratch_step _ x y en o M At _ E).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[v|];[|injection E as<- <-;contradiction].
destruct(is_valid_value _ _ _ _);injection E as<- <-;[|contradiction].
split;[|reflexivity]. intros key In;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE.
destruct(decide(k=key));[subst key|reflexivity]. destruct K as[->| ->];cbn in In;repeat destruct In as[In|In];try contradiction;injection In as In;discriminate In.
- intros de dv H x o y Lex Px E Out;pose proof(Yaa _ _ _ _ Lex)as At;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y(YI _ _ _ _ E Mx));[|exact Px].
refine(ordinary_scratch_step _ x y en o M At _ E).
split.
2:{ destruct(YfPx en x _ kid rec parent(proj1 M)Active Cur Par Fk Fp Lex)as(ev&Ev&Fr).
destruct(YrK _ _ _ _ _ At EmptyAtEntry)as(empty&Name).
intros a Low;cbn[YebB]in H;destruct(YjY de)as[k|]eqn:Off in H;[|discriminate H].
destruct(store_step _ _ _ _ _ E)as[(_& ->)|(_&dst&val&m&Dst&Val&Write& ->)];[reflexivity|].
assert(Word:w2n k<280/\exists w,val=ValWord w).
{ destruct dv;cbn[return_value]in H;try discriminate H.
- apply andb_true_iff in H as[O _];apply N.eqb_eq in O;split;[lia|exact(YXw _ _ _ Val)].
- destruct v;cbn in H;try discriminate H;apply andb_true_iff in H as[O K];apply N.eqb_eq in O;apply bool_decide_spec in K;subst.
split;[lia|exact(Ydgd _ _ _ Name _ Val)]. }
destruct Word as(Offset&w& ->);refine(YDs _ _ _ _ _ _ _ Write).
rewrite(Yd8s x de k ev dst Off Ev Dst);cbn;split;[apply(YqX ev(w2n k)a Fr Offset);lia|exact Logic.I]. }
intros key _;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;injection E as _<-;reflexivity.
- intros site f args Pick Here x body ls rt o y Lex Px Enter Body End.
pose proof(Yaa _ _ _ _ Lex)as At.
pose proof(YbI _ _ _ _ _ _ _ _ _ At Here Enter)as Inside.
apply(Carry(set_locals ls(dec_clock x))y(YI _ _ _ _ Body(path_mapped _ _ _ _ M Inside))).
+pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(Calls site f args x body ls rt o y Pick Lex Here Enter Body End(Time _ _ _ _ Inside Body))as Site.
intros R;assert(Choice:YQh x f args \/step(set_locals ls(dec_clock x))y).
{ destruct(YAY f)eqn:Kind.
- left;unfold YQh;rewrite Kind;exact Logic.I.
- left;unfold YQh;rewrite Kind;exact(YfPx en x site kid rec parent(proj1 M)Active Cur Par Fk Fp Lex).
- left;exact(Site R).
- left;exact(Site R).
- exfalso;rewrite(YhGJ f Kind)in Here;exact(Yfri en x site args Lex Here).
- right;exact Site. }
destruct Choice as[Layout|Keep];[|exact(Keep R)].
exact(ordinary_scratch_step body(set_locals ls(dec_clock x))y en o M Inside(Yet1 x y f args body ls rt o Mx(YrK _ _ _ _ _ At EmptyAtEntry)Enter Layout Body End)Body R).
+exact(Move x _ eq_refl eq_refl eq_refl Px). }
apply(Get z);refine(Plan _ _ _(lr0 _ _)(Intro en M Init)Run _).
destruct r as[[]|];cbn in Flow|-*;auto.
Qed.
End Driver.
End QcdL.
Module QcdM.
Import QEP Qcu.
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
Import QbjC QbjB QbjD QbRE QZ QT QU Qaa Qao Qbj QaG QaU QQ Qxw Qac QJ QaW Qaj QEP QcF QY Qae Qbs Qcu Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Import QcdK QMX QcdL Qwg QQO.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qwg.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Definition ordinary_publications(entry:S):=forall x fin hp len v,reached(Yh guestFn_create_finish)entry(Yh guestFn_set_code)x ->YYz bs tx msg fence first x ->Ya x(strlit "code")hp ->Ya x(strlit "code_len")len ->w2n len<=65536 ->w2n hp+w2n len<=w2n Yy ->evaluate(Yh guestFn_set_code,x)=(Some(panSem.Return v),fin) ->lower<=clock fin ->Yaw x ->G x ->G fin.
Theorem ordinary_deposit(entry last:S)child r:mapped entry ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->YE entry child ->YH child -> (forall v,r=Some(panSem.Return v) ->Yi01 entry bs tx msg fence first child/\Yaw entry/\ordinary_publications entry) ->evaluate(Yh guestFn_create_finish,entry)=(r,last) ->Yah r ->lower<=clock last ->G entry ->G last.
Proof.
intros M Owned Room Active ChildPlaced Targets Run Flow Time(Reg&Cold&Cache).
pose proof(proj1 Reg)as(hp&os&fs&warm&H&Al&Cap&_).
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
- destruct(Targets ret eq_refl)as((pm&key&Ch&Ms&Cell&Above&Held) &Links&Publish).
destruct(YgpM entry last child pm ret M Active Ch Ms Run)as(len&c&done_&Visit&Narg&Small&_&Msg&_&Fee&Install&Back).
pose proof(path_mapped _ _ _ _ M Visit)as Mc.
assert(Hc:Yn c hp)by(unfold Yn;rewrite(proj1 Fee);exact H).
destruct(YgpO c done_ hp len ret Mc Hc Cap Narg Small Install)as(x&y&rv&Site&Code&Len&Limit&Fr&Gl&Body&Close& (m&addr&LocalMsg&Addr&Read) &High).
unfold Ya in Msg,LocalMsg;rewrite Msg in LocalMsg;injection LocalMsg as<-.
pose proof(YZq entry c x child _ _ ChildPlaced Fee Fr)as Step.
assert(E:addr=key).
{ destruct(YgpL entry c x child _ Fee Gl High)as(_&Keep).
unfold Yj in Read,Cell;rewrite Keep in Read.
- rewrite Cell in Read;now injection Read.
- pose proof(proj1 ChildPlaced);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I.
assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
destruct ChildPlaced as(_&Roof&_);rewrite(Yo child i)in Eq by lia;lia. }
subst addr.
assert(OwnedKey:YYz bs tx msg fence first x).
{ destruct(Yi00 entry bs tx msg fence first key Held)as(wide&Tables&Query).
exists key,wide;split;[exact Addr|split;[|exact Query]].
destruct Step as[Ptr Top Align Size BG TG Dom Byte Older].
exact(YF7 entry x bs tx msg fence first _ _ wide Tables Ptr Top Align Size BG TG Dom Byte Older). }
pose proof(reached_trans _ _ _ _ _ _ Visit Site)as Hit.
pose proof(YaP _ _ _ _ Hit)as T;rewrite Run,Body in T;cbn[snd]in T.
assert(Rx:YbB x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ refine(Yhp entry x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M Reg Owned Room Step _ _);rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity. }
assert(Ws:FLOOKUP(globals x)(strlit "ws")=FLOOKUP(globals entry)(strlit "ws"))by(rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity).
pose proof(Publish x y hp len rv Hit OwnedKey Code Len Small Limit Body ltac:(lia) (Yut entry x bs tx msg fence first owns _ _(proj1 Reg)Step Links) (conj Rx(packet_cache_open start entry x _ _ bs pl rows n bo arr tx log buf msg fence first packet Step Ws Cold Cache)))as Py.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
destruct(evaluate_invariants _ _ _ _ Install)as(Di&_&Bi&_).
assert(Eq:Yx last=Yx y)by(rewrite<-Back;exact(f_equal(@Yx _)Close)).
injection Eq as Mem Globals.
pose proof(proj1(proj1 Py))as(top&_&_&_&Top&_).
refine(ordinary_keep start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room y last top(YI _ _ _ _ Body(path_mapped _ _ _ _ M Hit))Top _ _ _ _ Py).
+rewrite D,<-(f_equal(@memaddrs _ _)Close:memaddrs done_=memaddrs y),Di,(proj2 Mc),(proj2 M);reflexivity.
+rewrite B,<-(f_equal(@be _ _)Close:be done_=be y),Bi,(Qbj.reached_byte_order _ _ _ _ Visit);reflexivity.
+now rewrite Globals.
+split;intros;[now rewrite Globals|now rewrite Mem].
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(YijT entry last child hp err M Active ChildPlaced H Al Cap Run)as(Step&A&I&W).
split.
+exact(Yhp entry last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Step A I).
+exact(packet_cache_open start entry last hp hp bs pl rows n bo arr tx log buf msg fence first packet Step W Cold Cache).
Qed.
End Driver.
End QcdM.
Module QcdN.
Import Qap QaA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qhb Qab QN Qar Qau Qae.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yi.
Import QcC Qmq.
Import Qoh Qa2 QU ProtectedGlobal QQ.
Import pan_commonProps.
Import list.
Import Qcar QJ Qab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qao Qa2 ProtectedGlobal QU QQ QN QT QJ Qab.
Open Scope N_scope.
Local Opaque evaluate.
Import QxR Qat QT QQ QJ QcWe QcF QN Qar Qae.
Open Scope N_scope.
Import alignment.
Import Qb3 Qt4.
Import Qcd8 QbmO QQn Qqi QbDq Qi5 Qb1 Qfk.
Theorem ordinary_access_cache(start s t:S)bs pl rows n bo arr tx log buf msg fence first packet child h ac sk rv:mapped s ->Ya s(strlit "child")child ->YH child ->Yfp s h child ac sk ->Ybi s child msg ->evaluate(Yh guestFn_rollback_child_access,s)=(Some(panSem.Return rv),t) ->YnO s bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start s bs arr tx msg fence first packet ->YnO t bs pl rows n bo arr tx log buf msg fence first/\ process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros M Ch Fr Access Links Run(world&item&Gaps&Place&Cache&Sep&Tables) (w&q&owns&bytes&Region&MsgGap&Owned&End&Work&Loc&Live&Gap&Apart&Old).
destruct(live_cache_unique s world item w q Cache Live)as(<- & <-).
set(X:=Ynh w q bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
assert(Bs:X bs 80)by(left;left;left;left;auto).
assert(Tx:X tx 72)by(left;left;right;auto).
assert(Msg:X fence(w2n first-w2n fence))by(left;right;auto).
destruct(YaD YF(Yh guestFn_rollback_child_access)s)as(k&Eff).
destruct(YfQJ s t bs tx msg fence first X child h ac sk rv k M Ch Fr Access Links Tables Bs Tx Msg Run Eff)as(_&New&Keep&_).
set(Both:=fun b len=>X b len \/owns b len).
pose proof(YiM s bs tx msg fence first X owns Tables Old)as All.
pose proof(proj1(proj2(YfQJ s t bs tx msg fence first Both child h ac sk rv k M Ch Fr Access Links All(or_introl Bs)(or_introl Tx)(or_introl Msg)Run Eff)))as NewAll.
assert(Keys:forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intro key;refine(YbP key _(YbL key 12)_ _ s t _(proj1 M)Run);vm_compute;reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct Cache as(hp&Ptr&Al&Max&Low&Ready).
assert(Current:Yaz t w q).
{ exists hp;split;[unfold Yn;now rewrite Keys|].
refine(conj Al(conj Max(conj Low(YiR s t hp hp w q Ready(N.le_refl _) (Keys _)Dom Byte _)))).
intros b len a C A;exact(Keep b len a(or_intror C)A). }
assert(Placed:Ych t w bs).
{ destruct Place as(lo&hi&Minimum&Forest).
exists lo,hi;split;[exact Minimum|].
apply(YgEM s t w bs lo hi hp q Forest Ready).
intros a A B Diff;exfalso;apply Diff.
apply(Keep(n2w 88)(w2n bs+80-88)a).
- left;left;left;right;right;right;right;right;auto.
- unfold YA;change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia. }
split.
- exists w,q;exact(conj Gaps(conj Placed(conj Current(conj Sep New)))).
- exists w,q,Both,bytes;refine(conj(or_intror Region)(conj MsgGap(conj(or_intror Owned) (conj End(conj Work(conj Placed(conj Current(conj Gap(conj _ NewAll))))))))).
intros b len Reg Up;destruct(Apart b len Reg Up)as(Safe&O);exact(conj Safe(or_intror O)).
Qed.
End QcdN.
Module QcdO.
Import QU Qao Qi5 Qb1 Qk9 QcXC.
Import panLang.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT Qa2 QQ QbDq QaA Q8d QcF QN Qau Qap QaT Qae.
Open Scope N_scope.
Import SourceSemantics Parameters.
Local Opaque evaluate Yi.
Section Rollback.
Context {F:Type}(call:state 64 F)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(lo ceiling:N).
Local Abbreviation reg s:=(YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Theorem YijU z rv ch h ac sk:mapped call ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Ya call(strlit "child")ch ->YH ch ->Yfp call h ch ac sk ->Ybi call ch msg ->Yfv dir lo ceiling owns call ->evaluate(Yh guestFn_rollback_child_access,call)=(Some(panSem.Return rv),z) ->reg call ->reg z.
Proof.
intros M Bs Tx Msg Ch Fr Access Links(p&parts&records&zones&ix&Ptr&Frozen&Span)Run(Tables&Catalog).
destruct(YaD YF(Yh guestFn_rollback_child_access)call)as(k&Work).
destruct(YfQJ call z bs tx msg fence first owns ch h ac sk rv k M Ch Fr Access Links Tables Bs Tx Msg Run Work)as(_&Post&Keep&_&hp&old&fresh&Layout&Cold).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keys:forall key,FLOOKUP(globals z)key=FLOOKUP(globals call)key).
{ intro key;refine(YbP key _(YbL key 12)_ _ call z _(proj1 M)Run);vm_compute;reflexivity. }
split;[exact Post|].
pose proof(proj1 Layout)as HP;unfold Yn in Ptr,HP;rewrite HP in Ptr;injection Ptr as<-.
refine(YiYi call z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp hp old fresh[ac;sk]ceiling parts records zones ix M Catalog Layout Cold _(N.le_refl _) (Keys _) (Keys _)Dom Byte Frozen _).
- unfold Yn;rewrite Keys;exact HP.
- intros b len P a;exact(Keep b len a(proj1(Span b len P))).
Qed.
End Rollback.
End QcdO.
Module QcdP.
Import Qae QxR Qad Qao.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcK Q2i Qcw FrameIterationWork QbL Qao QaG QaU QQ Qi0 QJ Qab QcSG QlO QcF QN.
Import SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QcSI QG QT QU Q7S QdH.
Import extra.
Import QcbB QxR Qwg QQO Qbs.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcdB QcdD QjK QT Qpa QU QcK QbL Qao Qakh Qaki Qam QaG QaU QQ QUk Qi0 QdH QbJ QJ Q7S QcF Q9Z Qaz5 QN Qyv Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import alignment.
Import QcdL.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qwg.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Local Abbreviation step x y:=(G x ->G y).
Definition reuse_case(call:S):=exists len cap,Ya call(strlit "n")len/\ eval call(Ybb(strlit "ev")216)=Some(ValWord cap) /\len<>n2w 0/\w2n len<=w2n cap.
Lemma ordinary_retdata(x z:S)args body ls rt r ev:mapped x ->YE x ev ->YH ev ->empty_word x ->QJ.entry_call x(strlit "set_retdata")args body ls rt ->let call:=set_locals ls(dec_clock x)in(args<>[Var Local(strlit "empty");panLang.Const(n2w 0)] ->reuse_case call ->step call z) ->evaluate(body,call)=(r,z) ->Yah r ->step call z.
Proof.
intros M Ev Fr Ew Enter call Reuse Run Flow(Reg&Cold&Cache).
destruct Ew as(empty&Empty).
pose proof(proj1 Reg)as(hp&os&fs&warm&Layout).
change(YHg call bs tx msg fence first hp os fs warm owns)in Layout.
pose proof Layout as(Ptr&Al&Max&BsEnd&TxEnd&Fence&Msg&FF&_&_&_&_&_&Gr&_).
pose proof(YEJ x _ args body ls rt(proj1 M)Enter)as B.
assert(Decl:Yoy(strlit "set_retdata")=Yh guestFn_set_retdata)by(vm_compute;reflexivity).
rewrite Decl in B;subst body.
destruct(Qyv.entry_sok x _ args _ ls rt(proj1 M)Enter(strlit "n")One ltac:(vm_compute;reflexivity))as(val&N&Shape).
destruct(YfC val Shape)as(len& ->).
destruct(YcN x z(strlit "set_retdata")args(Yh guestFn_set_retdata)ls rt r(proj1 M)ltac:(vm_compute;reflexivity)Enter Run Flow)as(rv& ->).
assert(Arg:Ya call(strlit "n")len)by exact N.
assert(Away:forall a,w2n a+8<=scratchStart ->forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w).
{ intros a Low i In;apply(YqX ev i a Fr);[destruct In as[<-|[<-|[<-|[]]]]|];lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct(decide(len=n2w 0))as[->|Nonzero].
+destruct(Y9k call z ev empty rv Arg Ev Empty Run)as(Gl&W).
refine(ordinary_keep start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room call z hp M Ptr Dom Byte _ _(conj Reg(conj Cold Cache))).
*now rewrite Gl.
*split;[intros;now rewrite Gl|intros a Low;apply W;apply Away;exact Low].
+destruct(YDF call ev 216 M Fr Ev ltac:(lia)eq_refl)as(cap&Cap).
destruct(N.lt_ge_cases(w2n cap)(w2n len))as[Grow|ReuseCase].
2:{ refine(Reuse _(ex_intro _ len(ex_intro _ cap(conj Arg(conj Cap(conj Nonzero ReuseCase))))) (conj Reg(conj Cold Cache))).
intros ->.
destruct(Qari.Ye2B x _ _ ls rt(proj1 M)Enter)as(src&size&Args&_&N2).
cbn[extra.OPT_MMAP]in Args;destruct(eval x(Var Local(strlit "empty")))in Args;[|discriminate].
injection Args as _ E;subst size;change(FLOOKUP ls(strlit "n")=Some(ValWord len))in Arg;exfalso;apply Nonzero;unfold ValWord in N2,Arg;congruence. }
pose proof(Ydef call z len rv M Arg Run)as Len.
assert(Small:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Len;change(dimword 64)with 18446744073709551616;lia).
pose proof Fr as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi.
destruct(Yddw call z ev hp len cap rv(proj1 M)Ev Ptr Max Lo ltac:(change(dimword 64)with 18446744073709551616;lia)Arg Cap Grow Small Run)as(Keys&Bounds&Destination&Used&Capacity&W).
set(top:=Ydds hp len)in*.
assert(Keep:forall a,w2n a+8<=w2n hp ->memory z a=memory call a).
{ intros a Low;apply W;[now left|apply Away;change(w2n hp<=scratchStart)in Max;lia]. }
assert(Frame:table_heap_frame call z hp top).
{ constructor;[exact Ptr|unfold Yn;now rewrite Keys,FLOOKUP_UPDATE|unfold top,Ydds,Yac;apply aligned_align|lia|now rewrite Keys,FLOOKUP_UPDATE|now rewrite Keys,FLOOKUP_UPDATE|exact Dom|exact Byte|exact Keep]. }
split.
*refine(Yhp call z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp top M Reg Owned Room Frame _ _);now rewrite Keys,FLOOKUP_UPDATE.
*refine(packet_cache_open start call z hp top bs pl rows n bo arr tx log buf msg fence first packet Frame _ Cold Cache).
now rewrite Keys,FLOOKUP_UPDATE.
Qed.
End Driver.
End QcdP.
Module QcdQ.
Import QxR Qao.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcK Q2i QOW Qcw FrameIterationWork QbL Qao QaG QbK QaU QQ Qac Qaq QJ Qab QcSG QlO QcF QN.
Import SiteTracker QAJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QcSI QG QT QU QCh Q7S Q7Y QdH QQp.
Import extra.
Import QcbB QxR Qwg QQO Qbs.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcdB QcdD QjK QcdL QcdP.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qwg.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Local Abbreviation step x y:=(G x ->G y).
Definition ordinary_other(f:funname) (args:list(exp 64)) (call z:S) :=if bool_decide(f=strlit "set_retdata")then args<>[Var Local(strlit "empty");panLang.Const(n2w 0)] ->reuse_case call ->step call z else if bool_decide(f=strlit "rollback_child_access")then(~exists child,Ya call(strlit "child")child/\YJn(memory call)child 168 264/\YJn(memory call)child 176 272) ->step call z else if bool_decide(f=strlit "incorporate_child_on_success")then forall parent,YE call parent ->YH parent ->~YetH call parent ->step call z else step call z.
Definition ordinary_heavy_writers(en:S) :=forall site f args x body ls rt r z,finish_allow f=true ->lreach Qcw.finish_body en site x ->YN site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->match YAY f with|finish_other=>ordinary_other f args call z|finish_stack|finish_copy=>G call ->YQh x f args|_=>True end.
Theorem ordinary_writers_from_heavy(en:S):mapped en ->empty_word en -> (exists kid rec parent,YE en kid/\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\ memory en rec=panSem.Word parent/\YH kid/\YH parent) ->ordinary_heavy_writers en ->ordinary_finish_writers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en.
Proof.
intros M Empty(kid&rec&parent&HeadActive&Cur&Par&Fk&Fp)Calls site f args x body ls rt r z Pick Lex Here Enter call Body End Time.
pose proof(Calls site f args x body ls rt r z Pick Lex Here Enter Body End Time)as Site.
destruct(YAY f);try exact Site.
pose proof(Yaa _ _ _ _ Lex)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(YbI _ _ _ _ _ _ _ _ _ At Here Enter)as Inside.
destruct(YfPx en x site kid rec parent(proj1 M)HeadActive Cur Par Fk Fp Lex)as(ev&Active&Placed).
unfold ordinary_other in Site.
destruct(bool_decide(f=strlit "set_retdata"))eqn:Rd.
- apply bool_decide_spec in Rd;subst f.
exact(ordinary_retdata start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room x z args body ls rt r ev Mx Active Placed(YrK _ _ _ _ _ At Empty)Enter Site Body End).
- destruct(bool_decide(f=strlit "rollback_child_access"))eqn:UndoAccess.
+apply bool_decide_spec in UndoAccess;subst f.
destruct(YcN x z(strlit "rollback_child_access")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body End)as(rv& ->).
assert(B:body=Yh guestFn_rollback_child_access)by(rewrite(YEJ _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body.
lazymatch type of Site with(~?P0 ->_)=>destruct(classic P0)as[Matched|Different]end.
*destruct Matched as(child&Ch&Ac&St).
exact(ordinary_scratch_step start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room _ call z en _ M Inside(Yet8 call z child rv Mx Ch Ac St Body)Body).
*exact(Site Different).
+destruct(bool_decide(f=strlit "incorporate_child_on_success"))eqn:Success;[|exact Site].
apply bool_decide_spec in Success;subst f.
destruct(YcN x z(strlit "incorporate_child_on_success")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body End)as(rv& ->).
assert(B:body=Yh guestFn_incorporate_child_on_success)by(rewrite(YEJ _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body.
destruct(classic(YetH call ev))as[Zero|Other].
2:{ exact(Site ev Active Placed Other). }
exact(ordinary_scratch_step start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room _ call z en _ M Inside(proj1(YetI call z ev rv Mx Active Placed Zero Body))Body).
Qed.
End Driver.
End QcdQ.
Module QcdR.
Import Qk9 QfR Qcu QwV QcdM QcKH QIo QcdG Qdw Qat QaC QbS QcdN QcdO QcXG Qb1 QcK Qbr Qa5 Qaq QdH.
Import Q2i QOW QAJ SiteTracker QcSI QCh QQp.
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
Import QaC QfR Qt4 Qat QZ QU Qdw Qjk Qcw FrameIterationWork Qa5 QaU QaR QQ QaI Qac QJ Qab QcWl Qk9 QcWt QlO Qoi QiH QhE QcQf Qgw QcF QN Qcu.
Import QG QbS QcX2 Q7d Qao Qbs QaG QT QcWz.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.
Import Qsc QcXF Qs2 QWv Q4i QRD QbxL.
Local Opaque guestAst.
Import QcdQ QcdP Qwg QSB.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qwg.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Definition ordinary_rows_with(pub:S->Prop)(en:S) :=forall site f args x body ls rt r z,finish_allow f=true ->lreach Qcw.finish_body en site x ->YN site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->YAY f=finish_other ->f<>strlit "set_retdata" ->if bool_decide(f=strlit "rollback_child_access")then(~exists kid,Ya call(strlit "child")kid/\YJn(memory call)kid 168 264/\YJn(memory call)kid 176 272) ->G call ->Yfv dir(w2n arr+128) (w2n tx)owns call/\ (forall kid,YE en kid ->Ybi call kid msg)else if bool_decide(f=strlit "incorporate_child_on_success")then forall ev,YE call ev ->YH ev ->~YetH call ev ->G call ->G z else if bool_decide(f=strlit "state_restore")then G call ->FLOOKUP(locals call)(strlit "snap")<>FLOOKUP(globals call)(strlit "journal_n") ->replay_data bo arr pl rows n bs msg tx log buf dir fence first call else f=strlit "create_finish" ->G call ->forall v,r=Some(panSem.Return v) -> (forall kid rec,YE en kid ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->Yi05 en bs tx msg fence first kid rec) /\ Yaw en/\pub call.
Definition ordinary_row_writers:=ordinary_rows_with(ordinary_publications start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns).
Lemma ordinary_rows_resolve(pub:S->Prop) (en:S):mapped en ->ordinary_rows_with pub en -> (forall call,reached Qcw.finish_body en(Yh guestFn_create_finish)call ->pub call ->ordinary_publications start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns call) ->ordinary_row_writers en.
Proof.
intros M Rows Resolve site f args x body ls rt r z Allow Lex Here Enter call Eval End Cut Kind Diff.
pose proof(Rows site f args x body ls rt r z Allow Lex Here Enter Eval End Cut Kind Diff)as Req.
destruct(bool_decide(f=strlit "rollback_child_access"));[exact Req|].
destruct(bool_decide(f=strlit "incorporate_child_on_success"));[exact Req|].
destruct(bool_decide(f=strlit "state_restore"));[exact Req|].
intros Name Live v Ret;destruct(Req Name Live v Ret)as(Rec&Links&Pub).
split;[exact Rec|split;[exact Links|];apply Resolve;[|exact Pub]].
subst f;pose proof(Yaa _ _ _ _ Lex)as Visit.
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
assert(B:body=Yh guestFn_create_finish)by(rewrite(YEJ _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body;exact(reached_child _ _ _ _ _ _ Visit(YdIA site _ args x _ ls rt Here Enter)).
Qed.
Definition ordinary_parent_layout(fin:S)child rec parent prev:=YFf fin child rec parent prev/\Yj fin parent 216=panSem.Word(n2w 0) /\ (forall sn mid,lreach(Yh guestFn_finish_child)fin YcA sn ->Yl sn=Yl fin ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(YcA,sn)=(None,mid) ->Yj mid parent 216=panSem.Word(n2w 0)).
Lemma ordinary_writers_from_rows fin child rec parent prev: (forall b k,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b k ->owns b k) ->YbV bs tx log bo arr floor ->w2n msg+176<=w2n packet ->ordinary_parent_layout fin child rec parent prev ->ordinary_row_writers fin ->ordinary_heavy_writers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns fin.
Proof.
intros Base Bounds Room(Facts&Zero&Creation)Rows.
assert(Bs:owns bs 80)by(apply Base;left;left;left;left;auto).
assert(Tx:owns tx 72)by(apply Base;left;left;right;auto).
assert(Msg:owns fence(w2n first-w2n fence))by(apply Base;left;right;auto).
pose proof Facts as(rd&cp&hp&ew&base&sp&cap&fp&H0&H1&H2&H3&H4&H5&H6&H7&H8&H9&H10&H11&H12&H13&H14&H15&H16&H17&H18&H19&H20&H21&H22&H23&H24&H25&H26&H27&H28&H29&H30&H31&H32&H33&H34&H35&H36&H37&H38).
intros site f args x body ls rt r z Allow Lex Here Enter call Eval End Cut.
destruct(YAY f)eqn:Kind;try exact Logic.I.
- pose proof(YhGH _ Kind)as Name;subst f;intros _;unfold YQh;rewrite Kind.
destruct(Yg5n fin x site args rec parent prev hp ew H1 H3 H5 H7 H11(or_introl Zero)H10 H9 H15 H16 H17 H31 H32(fun sn mid A B C R=>match H33 sn mid A B C R with conj Pl(conj Room(conj Heap _))=>conj Pl(conj Room Heap)end)H34 H35 Lex Here)as(Parent&_&Write).
exists parent;auto.
- pose proof(YhGI _ Kind)as Name;subst f;intros _;unfold YQh;rewrite Kind.
exact(Yet3 x z args body ls rt r(path_mapped _ _ _ _ H1(Yaa _ _ _ _ Lex))Enter Eval End(Yg5V fin x site args rec parent H1 H3 H4 H7 H25 H30 Lex Here)).
- destruct(decide(f=strlit "set_retdata"))as[->|Diff].
2:{ pose proof(Rows site f args x body ls rt r z Allow Lex Here Enter Eval End Cut Kind Diff)as Req.
destruct(bool_decide(f=strlit "rollback_child_access"))eqn:Roll.
2:{ destruct(bool_decide(f=strlit "incorporate_child_on_success"))eqn:Merge.
2:{ destruct(bool_decide(f=strlit "state_restore"))eqn:Undo.
2:{ assert(Name:f=strlit "create_finish").
{ apply NNPP;intro No.
assert(Other:f<>strlit "state_restore")by(intros ->;discriminate Undo).
pose proof(YiYo f Allow Kind Other No)as Light.
unfold YiYn in Light;rewrite Roll,Merge in Light.
destruct(bool_decide(f=strlit "set_retdata"))eqn:Ret;[apply bool_decide_spec in Ret;contradiction|discriminate]. }
subst f;change(G call ->G z);intro Live.
pose proof(path_mapped _ _ _ _ H1(Yaa _ _ _ _ Lex))as Mx.
destruct(YfPx fin x site child rec parent(proj1 H1)H2 H3 H4 H6 H7 Lex)as(ev&Active&Placed).
assert(B:body=Yh guestFn_create_finish)by(rewrite(YEJ _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body.
refine(ordinary_deposit start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns call z ev r Mx(Base _ _(or_intror(conj eq_refl eq_refl)))Room Active Placed _ Eval End Cut Live).
intros v Ret;destruct(Req eq_refl Live v Ret)as(Record&Links&Publish).
destruct(Yi06 fin x site args rec child bs tx msg fence first _ ls rt(proj1 Mx)H3 H2(Record child rec H2 H3)Lex Here Enter)as(Child&Key).
change(YE x child)in Child;unfold YE in Active,Child.
rewrite Active in Child;injection Child as<-;refine(conj Key(conj _ Publish)).
destruct(Record ev rec H2 H3)as(kind&pm&Tag&Field&_).
destruct(Yi04 fin x site args rec kind ev pm H3 Tag H2 Field Lex Here)as(_&_&Frame&_).
exact(Ycb fin call Frame Links). }
apply bool_decide_spec in Undo;subst f.
pose proof(path_mapped _ _ _ _ H1(Yaa _ _ _ _ Lex))as Mx.
destruct(YcN x z(strlit "state_restore")args body ls rt r(proj1 Mx)restore_quiet Enter Eval End)as(rv& ->).
assert(B:body=Yh guestFn_state_restore)by(rewrite(YEJ _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body;change(G call ->G z);intro Live.
exact(ordinary_replay_call start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Room call z rv Mx Base Bounds Eval Live(Req Live)). }
apply bool_decide_spec in Merge;subst f;exact Req. }
apply bool_decide_spec in Roll;subst f.
change((~exists kid,Ya call(strlit "child")kid/\YJn(memory call)kid 168 264/\YJn(memory call)kid 176 272) ->G call ->G z).
intros Different Live.
destruct(Req Different Live)as(Limit&Links).
destruct(YiYw fin x child rec parent prev site args body ls rt Facts Lex Here Enter Different)as(Ch&_&h&ac&sk&Access&_).
pose proof(path_mapped _ _ _ _ H1(Yaa _ _ _ _ Lex))as Mx.
destruct(YcN x z(strlit "rollback_child_access")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Eval End)as(rv& ->).
assert(B:body=Yh guestFn_rollback_child_access)by(rewrite(YEJ _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body;destruct Live as(Reg&Cold&Cache).
split.
- exact(YijU call bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns(w2n arr+128) (w2n tx)z rv child h ac sk Mx Bs Tx Msg Ch H6 Access(Links child H2)Limit Eval Reg).
- exact(ordinary_access_cache start call z bs pl rows n bo arr tx log buf msg fence first packet child h ac sk rv Mx Ch H6 Access(Links child H2)Eval Cold Cache). }
change(args<>[Var Local(strlit "empty");panLang.Const(n2w 0)] ->reuse_case call ->G call ->G z).
intros Nonliteral(len&room&Arg&Read&NZ&Fits).
destruct(YfPx fin x site child rec parent(proj1 H1)H2 H3 H4 H6 H7 Lex)as(ev&Active&Placed).
pose proof(YiYu fin x site args rec parent ev H1 H3 H5 H7 Zero H31(fun ds a T E R=>proj1(H32 ds a T E R))Creation H34 Lex Here Active Nonliteral)as Empty.
pose proof(path_mapped _ _ _ _ H1(Yaa _ _ _ _ Lex))as Mx.
rewrite(QSB.YUs call ev 216 _ Mx Placed Active ltac:(cbn;auto)Empty)in Read.
injection Read as<-;change(w2n len<=0)in Fits;exfalso;apply NZ;rewrite<-(n2w_w2n len);f_equal;lia.
Qed.
End Driver.
End QcdR.
Module QcdS.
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
Import QPR SiteTracker QE7 QeN QEQ Qr6 Qjk Qzs QZ Qao QN QT QJ QU.
Open Scope N_scope.
Import QTG Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QiV.
Lemma YijV {F}(e sn:state 64 F)rec kind pm:FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yj e rec 16=panSem.Word kind ->Yj e rec 40=panSem.Word pm ->lreach(Yh guestFn_finish_child)e YcA sn ->Ya sn(strlit "kind")kind/\Ya sn(strlit "msg")pm.
Proof.
intros Cur Tag Field R.
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 d1 P R.
destruct(tseq _ _ _ _ _ _ _ P R)as[(E&_)|[Rl|(w&_&_&Rr)]].
- exfalso;szdiff E.
- assert(NW:forall g b,YcA<>While g b)by(intros g b X;vm_compute in X;discriminate X).
pose proof(Yfrv _ _ _ NW Rl)as ->.
change(FLOOKUP(globals e)(strlit "cur_cont")=Some v)in Ev;rewrite Cur in Ev;injection Ev as<-.
lazymatch type of Ev2 with eval ?s _=Some ?a=>assert(T:a=ValWord kind)by(apply(YFv s rec 16 kind a);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Tag|exact Ev2])end.
subst v2.
lazymatch type of Ev3 with eval ?s _=Some ?a=>assert(T:a=ValWord pm)by(apply(YFv s rec 40 pm a);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Field|exact Ev3])end.
subst v3.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
- exfalso;refine(Yfrt _ _ _ _ _ Rr);vm_compute;reflexivity.
Qed.
End QcdS.
Module QcdT.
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
Import QfR Qbgh QbXK Qbgj Q3W Qt4 Qat QZ QT QU QPZ Qdw Q71 QDL QW7 Qjk Qcw Qao QaG QrP QQ QJ Qab Q7d QcWt Qb9A QcQr QcQv QjZ QN Qa3 Qcu.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import QfR Qat Qdw Qy9 QQ Qab QcSa Qb9A QN Qae Qcu.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qk9 QbW Qt4.
Import QbXK Qb1 Qb9B Qao Qjk QZ QcXA QcWh QJ ProtectedGlobal QU Qag Qew.
Import QYh QaQ QPE.
Lemma YijW(s sn en z h last t:T)child err empty bs pl rows n bo arr tx log buf dir msg fence first floor(owns:word 64->N->Prop):mapped s ->YH child ->YE s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->Yaw s ->YbV bs tx log bo arr floor ->Ybi s child msg ->YiX7 bs pl rows n bo arr tx log buf dir msg fence first s ->YZ s bs tx msg fence first owns ->Yfv dir(w2n arr+128) (w2n tx)owns s ->Yl sn=Yl s ->evaluate(YcA,sn)=(None,t) ->Yl en=Yl s ->evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->Yl h=Yl z ->Ya h(strlit "err")err ->evaluate(Yf1B,h)=(None,last) ->Yl t=Yl last ->Yj t child 160<>panSem.Word(n2w 0) /\ Yfv dir(w2n arr+128) (w2n tx)owns t/\Ybi t child msg.
Proof.
intros M Fr Act Empty Links Bounds Child Start Rt Read Eq Whole Pre Run Caught Err Handler End.
destruct(Ygjs s en z h child err M Act Pre Run Caught)as(NZ&Fee).
destruct(YiJA s h child bs tx msg fence first owns Fr Fee Rt)as(Rh&First&Lh&Chh).
assert(Mh:mapped h).
{ change(mapped(Yl h));rewrite Caught;apply(YI _ _ _ _ Run).
change(mapped(Yl en));rewrite Pre;exact M. }
rewrite deposit_exception_shape in Handler.
destruct(YMR _ _ _ _ Handler)as(u&Restore&Tail).
assert(Op:YlP s h).
{ pose proof Fee as(G&D&B&W0);exact(conj G(conj D(conj B(Ygjr _ _ _ Fr Fee)))). }
destruct(YiXA bs pl rows n bo arr tx log buf dir msg fence first s h floor M Bounds Start Op)as(_&addr&prior&State&Floor).
destruct(Ygjt h u Mh Restore)as(e&w&Fe&W&Fl).
assert(Me:mapped e)by(change(mapped(Yl e));now rewrite Fe).
pose proof(Ycb h e Fe(Lh Links))as Le.
pose proof(YJ6 h e bs pl rows n bo arr tx first log(n2w 0)addr(BuilderKeyBuffer buf)msg fence first prior Fe State)as Live.
pose proof(YVQ e bs pl rows n bo arr tx first log(n2w 0)addr(BuilderKeyBuffer buf)msg fence first prior Live)as Old.
destruct(YME e w bs pl rows n bo arr tx log buf addr msg fence first floor Me Le Bounds Old W)as(_&_&Protected&Reserve&Pass).
pose proof(Yps h e u(Ynk h e Fe) (Yps e w u Protected(Ynk w u Fl)))as High.
pose proof(YI _ _ _ _ Restore Mh)as Mu.
pose proof(proj1 Fee)as Keys;pose proof(proj1(proj2 High))as K.
assert(Au:YE u child)by(unfold YE;rewrite K by(cbn;tauto);now rewrite Keys).
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord empty))by(rewrite K by(cbn;tauto);now rewrite Keys).
assert(Erru:Ya u(strlit "err")err)by(unfold Ya;rewrite(Ymr _ Y1b eq_refl _ _ _ Restore Logic.I);exact Err).
destruct(Ygjq u last child err empty Mu Fr Au Erru Eu Tail)as(G0&Flag&Keep).
split.
{ rewrite(f_equal(fun st=>Yj st child 160)End:Yj t child 160=Yj last child 160),Flag.
intro Bad;injection Bad as Eq0;exact(NZ Eq0). }
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&B&_).
assert(Change:YOA u t child).
{ refine(conj(eq_trans(f_equal(@globals _ _)End)G0)(conj(eq_trans(f_equal(@memaddrs _ _)End)D) (conj(eq_trans(f_equal(@be _ _)End)B)_))).
intros a A;rewrite(f_equal(@memory _ _)End:memory t=memory last);exact(Keep a A). }
pose proof(YhI w u bs tx msg fence first owns Fl(Reserve owns(YhI h e bs tx msg fence first owns Fe Rh)))as Ru.
destruct(YiJA u t child bs tx msg fence first owns Fr Change Ru)as(_&Final&_&Transfer).
split.
2:{ apply Transfer;exact(Yoq w u child msg(f_equal memory Fl) (Yf1l e w bs pl rows n bo arr tx log addr(BuilderKeyBuffer buf)msg fence first child Old Protected Pass Fr(Yoq h e child msg(f_equal memory Fe) (Chh Child)))). }
assert(Ms:mapped sn)by(change(mapped(Yl sn));now rewrite Eq).
destruct(evaluate_invariants _ _ _ _ Whole)as(Dom&_&Byte&_).
pose proof Live as(_&_&_&_&_&_& (hp&_&_&_&H&_&Max&_&Tx&Fence&Msg&Fit&_) &_).
refine(YN2 dir tx _ owns sn t Ms(Yow _ _ _ _ s sn Eq Read)_ Dom Byte _ _ _).
- intros low Ptr.
assert(He:Yn e low).
{ change(Yn(Yl e)low);rewrite Fe;change(Yn h low).
unfold Yn;rewrite Keys;change(Yn(Yl s)low);now rewrite<-Eq. }
unfold Yn in He,H;rewrite H in He;injection He as<-.
destruct(proj2(proj2(proj2 High)) (w2n hp)(ex_intro _ hp(conj(eq_trans(f_equal(fun g=>FLOOKUP g(strlit "heap_ptr")) (f_equal(@globals 64 _) (eq_sym Fe)))H)(conj(N.le_refl _)Max))))as(top&Stop&G&_).
exists top;split;[unfold Yn;rewrite(proj1 Change);exact Stop|exact G].
- refine(Yap(strlit "bal_accounts")YhK _(YcA,sn)(proj1 Ms)_ _ _ Whole);vm_compute;reflexivity.
- refine(Yap(Yaf false)YhK _(YcA,sn)(proj1 Ms)_ _ _ Whole);vm_compute;reflexivity.
- intros b len O _ Bound p Cell.
pose proof Rt as(top&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Sizes).
destruct(Sizes b len O)as(L&Size&_).
assert(Below:forall q,Yn e q ->w2n b+len<=w2n q).
{ intros q Q;unfold Yn in H,Q;rewrite H in Q;injection Q as<-;lia. }
pose proof(journal_before_transaction e bs pl rows n bo arr tx log addr(BuilderKeyBuffer buf)msg fence first prior b len Live Floor Le Bound)as Group.
exact(eq_trans(Final b len O p Cell)(eq_trans(f_equal(fun a=>memory a p)Fl) (eq_trans(proj2(Pass b len(fun _=>False)L Size Below Group)p Cell) (eq_trans(f_equal(fun a=>memory a p)Fe)(eq_trans(First b len O p Cell)(f_equal(fun a=>memory a p)(eq_sym Eq))))))).
Qed.
End QcdT.
Module QcdU.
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
Import Qbsc Qbgj QbjB Qt4 Qat QZ QT Qcw Qaa Qao QaG QQ QJ Qab QcWu QcWq Q7d QMX QEP QN Qa3 Ql9 Qbs Qcu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Import QbjB QbRE QZ QT Qaa Qao QaG QQ Qxw QJ QaW QEP QcF Ql9 Qbs Qcu.
Import Q7t QcWz.
Lemma YijX(en mid last:T)child message result lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):mapped en ->YE en child ->YH child ->Y3p en child ->Yaw en ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->YbB en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->Yku bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower Yrx ->evaluate(Qcw.finish_body,en)=(result,last) ->lower<=clock last ->returned_deposit en en mid child message -> (exists target,Yj en message 32=panSem.Word target/\ w2n child+280<=w2n(message+n2w 32)%w/\Yh9 en bs tx msg fence first target) ->Yj mid child 160=panSem.Word(n2w 0).
Proof.
intros M A Fr(fp&top&Fp&Sp&Le&Top)Links Owned Room Reg Publish Run Time Ret(target&Read&Above0&Held).
pose proof(proj1 Reg)as R.
pose proof R as(hp&os&fs&ws0&H&Al&Cap&_).
destruct(Yh6y en en mid child message hp Fr M A H Cap Ret)as(c&x&y&rv&len&key&At&Debit&Mc&Mx&Fee&Size&Small&Code&Len&Addr&Cell&Bound&Heap&Gl&High&Body&Back).
pose proof(YZq en c x child _ _ Fr Fee Heap)as Step.
destruct(YgpL en c x child _ Fee Gl High)as(Safe&W).
assert(Ax:YE x child)by(unfold YE;rewrite(proj2 Safe)by(cbn;tauto);exact A).
assert(Zero:Yj x child 160=panSem.Word(n2w 0)).
{ unfold Yj;rewrite W;[exact(proj1 Ret)| |].
all:destruct Fr as(L&Roof&_);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
- rewrite Yo by lia;lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Yo in Eq by lia;lia. }
destruct Back as(MG&D&B).
assert(Msg:w2n child+280<=w2n(message+n2w 32)%w ->Yj x message 32=Yj en message 32).
{ intro Above;unfold Yj;apply W.
- pose proof(proj1 Fr);lia.
- intros i I Eq;apply(f_equal w2n)in Eq.
destruct Fr as(_&Roof&_);assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
cbn in I;rewrite(Yo child i)in Eq by lia;lia. }
assert(Tgt:YYz bs tx msg fence first x).
{ rewrite(Msg Above0),Read in Cell;injection Cell as ->.
destruct(Yi00 en bs tx msg fence first key Held)as(wide&Tables&Query).
exists key,wide;split;[exact Addr|split;[|exact Query]].
destruct Step as[Ptr Hp Align Fit BG TG Dom Byte Older].
exact(YF7 en x bs tx msg fence first _ _ wide Tables Ptr Hp Align Fit BG TG Dom Byte Older). }
assert(Rx:YbB x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ refine(Yhp en x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M Reg Owned Room Step _ _);rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity. }
pose proof(YaP _ _ _ _ At)as Clock;rewrite Run,Body in Clock;cbn[snd]in Clock.
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
assert(Low:scratchStart<=w2n(child+n2w 160)%w).
{ destruct Fr as(L&Roof&_);rewrite Yo by lia;lia. }
assert(Order:Y3p x(child+n2w 160)%w).
{ exists fp,top;split;[rewrite(proj2 Safe)by(cbn;tauto);exact Fp|].
split;[rewrite(proj2 Safe)by(cbn;tauto);exact Sp|].
destruct Fr as(L&Roof&_);rewrite Yo by lia;lia. }
pose proof(Publish x y hp len rv At Tgt Code Len Small Bound Body ltac:(lia) (conj Rx(Yut en x bs tx msg fence first owns _ _ R Step Links))_ Low Order)as(_&Keep).
unfold Yj;rewrite(f_equal fst MG:memory mid=memory y),Keep;exact Zero.
Qed.
End QcdU.
Module QcdV.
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
Import Qbsc Qbgj Qt4 Qat QZ QT QU Qdw Qjk Qcw Qao QaG QJ Qab QcWu QcWq Q7d QcKI QN Qa3 Qbs Qcu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Import QbRE QZ QT QU Qao QaG QJ QcF Qbs Qcu.
Import Q7t QcWz.
Import QcdS QcdT QcdU QcWh Qk9 SiteTracker Qbgi Qb1 Qs2.
Lemma YijY(en sn mid last:T)child rec parent prev result lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):YFf en child rec parent prev ->Yi07 en bs tx msg fence first ->Y3p en child ->YbV bs tx log bo arr floor ->Yaw en ->Ybi en child msg ->YiX7 bs pl rows n bo arr tx log buf dir msg fence first en ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->YbB en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->Yfv dir(w2n arr+128) (w2n tx)owns en ->Yku bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower Yrx ->evaluate(Qcw.finish_body,en)=(result,last) ->lower<=clock last ->lreach Qcw.finish_body en YcA sn ->Yl sn=Yl en ->Ya sn(strlit "kind")(n2w 2) ->Yj sn child 160=panSem.Word(n2w 0) ->Ya sn(strlit "child")child ->evaluate(YcA,sn)=(None,mid) ->Yj mid child 160<>panSem.Word(n2w 0) ->Yfv dir(w2n arr+128) (w2n tx)owns mid/\Ybi mid child msg.
Proof.
intros Facts(ev&slot&p&Ev&Slot&_&_&_&kind&pm&Tag&Field&Target)Order Bounds Links Child Seed Owned Room Reg Read Publish Body Cut Lex Eq K Zero Ch Run Fail.
destruct Facts as(_&_&_&empty&_&_&_&_&_&M&A&Cur&_&_&Fr&_&_&_&_&_&_&_&_&_&_&Empty&_).
unfold YE in Ev;rewrite A in Ev;injection Ev as<-.
rewrite Cur in Slot;injection Slot as<-.
destruct(YijV en sn rec kind pm Cur Tag Field Lex)as(Kind&Msg).
unfold Ya in Kind;rewrite K in Kind;injection Kind as<-.
destruct(Ygk1 _ _ _ _ _ _(Yaa _ _ _ _ Lex) (proj1 M)K Ch Msg Zero Run)as(d&done&Site&C&N&Same& [(rv&Exec&End)|(err&h&final&Exec&_&Err&H&Handler&End)]).
- exfalso;apply Fail.
assert(Z:Yj en child 160=panSem.Word(n2w 0))by(exact(eq_trans(f_equal(fun a=>Yj a child 160)(eq_sym Eq))Zero)).
refine(YijX en mid last child pm result lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns M A Fr Order Links Owned Room Reg Publish Body Cut _(Target eq_refl Z)).
split;[exact Z|exists d,done,rv;exact(conj Site(conj C(conj N(conj(eq_trans Same Eq)(conj Exec End))))) ].
- exact(proj2(YijW en sn d done h final mid child err empty bs pl rows n bo arr tx log buf dir msg fence first floor owns M Fr A Empty Links Bounds Child Seed(proj1 Reg)Read Eq Run(eq_trans Same Eq)Exec H Err Handler End)).
Qed.
End QcdV.
Module QcdW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QcC QbF Qbd QJ Qab QN Qar Qae.
Import Qhb QJN QeG Qgz Qnn.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Local Opaque dispatcher.
Import ListNotations.
Import QFh Qfk QeK.
  Definition YijZ {F}(s:state 64 F) (bs a:word 64):=w2n a+8<=w2n bs \/exists world item b len,Yaz s world item/\Yop world item b len/\YA b len a.
Lemma Yija {F}(s:state 64 F)bs tx msg fence first frames parent previous ws item hp:Yn s hp ->w2n bs<=w2n msg ->w2n msg+176<=w2n hp ->Yaz s ws item ->Ych s ws bs ->Yt4 bs tx msg item ->Ycx s bs tx msg fence first frames ->List.In(parent,previous)frames ->Ykp s bs tx msg fence first parent ->Y1P msg s frames -> (forall a,YijZ s bs a ->w2n a+8<=w2n hp) /\ (forall base size,YcK s parent base size ->forall a,YijZ s bs a ->w2n a+8<=w2n base \/w2n base+size<=w2n a).
Proof.
intros Hp Bs End Live Placed Loc(owns&Reg&Held)In Log Gap.
pose proof(proj2(Ylq s ws bs item Live Placed))as Floor.
split.
- intros a[Early|(w&q&b&len&L&R&W)];[lia|].
destruct L as(h&H&_&_&Ws&C).
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
pose proof(proj2(proj2(YlB s hp w q Ws C b len R)))as Fit.
unfold YA in W;lia.
- intros base size Alloc a A.
assert(Above:w2n msg+176<=w2n base).
{ destruct Alloc as[Seg|(l&cap&Slot&D&K&Sm&Low&_)].
- exact(proj2(Held parent previous In base size Seg)).
- exact(proj1(Log l base cap Slot D K Sm Low)). }
destruct A as[Early|(w&q&b&len&L&R&W)];[lia|].
destruct(live_cache_unique s ws item w q Live L)as[-> ->].
unfold YA in W;destruct R as[(-> & ->)|Seg];[lia|].
destruct(proj2(proj2(Loc b len Seg)))as[High|Before];[|lia].
specialize(Gap ws item Live parent previous In base size Alloc b len Seg High).
unfold YU in Gap;lia.
Qed.
End QcdW.
Module QcdX.
Import Qe8 QcWk Qey Qaz5.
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
Import QJN QbOW Q95 QT QU QcK Ql8 Qao QaG Qql QUA QQ Qi0 QBW Q85 QJ Qoi QcF QeK QN SiteTracker QbAN Q84 QPw Qcu.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import Qcp QcQg.
Import extra.
Import SourceSemantics.
Import QaC Qat QbL Qji QaT QcdW Qgz Qqi QRs.
Section Body.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Lemma Yijb(u z:state 64 F)child parent ls rv hp old fresh warm:let en:=set_locals ls(dec_clock u)in mapped u ->YH parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->Ya en(strlit "child")child ->YE u parent ->empty_word u ->YeT u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->YiXO bs tx msg fence first u parent -> (forall previous,Y1P msg u[(parent,previous)]) ->YnO en bs pl rows n bo arr tx log buf msg fence first ->YHg en bs tx msg fence first hp old fresh warm owns -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->reached Ydl u(Yh guestFn_incorporate_child_on_success)en ->evaluate(Yh guestFn_incorporate_child_on_success,en)=(Some(panSem.Return rv),z) ->forall watch,YfyT bs tx msg((old++fresh)++warm)parent fence watch \/YijZ en bs watch ->memory z watch=memory en watch.
Proof.
intros en M Fr Gap Ch Ch' Ev Empty Handles(previous&rest&Pl&Cur&Pk&C&Logs)Clear(world&item&Loc&Placed&Live&_)Rows Cover Visit Run.
assert(Stack:Ya6 u parent previous)by exact(conj Ev(conj Cur(conj Empty Pl))).
assert(I:Yer u parent previous bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Stack Handles).
assert(L:YYf u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm).
{ split;[|exact Handles].
pose proof Rows as(Ptr&Al&Max&_).
refine(YrP en u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp old fresh warm _ Ptr Al(conj(N.le_refl _)Max)eq_refl eq_refl eq_refl eq_refl(fun _ _=>eq_refl)).
destruct Rows as(H&A&Limit&BsEnd&TxEnd&Fence&Msg&Top&Bs&Ts&Bl&Tr&W&Gr&ND&Bounds).
unfold YgV;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Gr)]|exact(conj ND(fun b len S=>Bounds b len(Cover b len S)))].
intros r I0;destruct(proj1 Gr r I0)as(Ready&Sep);split;[exact Ready|].
intros b len d size S Reg;exact(Sep b len d size(Cover b len S)Reg). }
pose proof(proj1 L)as Layout;pose proof Layout as(Ptr&Al&Limit&_&Tx&FM&MF&FH&_).
destruct(YfyX u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first parent previous Fr Pk FM ltac:(change(w2n hp<=scratchStart)in Limit;lia)Logs)as(Own&Floor).
pose proof Layout as(_&_&_&BsEnd&_).
assert(Single:Ycx u bs tx msg fence first[(parent,previous)]).
{ destruct C as(other&Tabs&Frames);exists other;split;[exact Tabs|].
intros p r[Eq|[]];apply(Frames p r);left;exact Eq. }
destruct(Yija u bs tx msg fence first[(parent,previous)]parent previous world item hp Ptr ltac:(lia)ltac:(lia)Live Placed Loc Single(or_introl eq_refl)Logs(Clear previous))as(Fit&ApartPacket).
set(R:=fun a=>YfyT bs tx msg((old++fresh)++warm)parent fence a \/YijZ en bs a).
assert(Sites:Yje u parent R/\Yvy u R).
{ refine(YfyW u child parent previous bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first((parent,previous)::rest)C(or_introl eq_refl)Pk M Fr Gap Ch I Own Floor hp old fresh warm L(YijZ en bs)R(fun a A=>A)Fit _ _).
- intros l d cap Slot D K Sm H;apply ApartPacket;right;exists l,cap;auto 8.
- intros b len Seg;apply ApartPacket;now left. }
destruct Sites as(Log&Union).
assert(Entry:Yje en parent R).
{ destruct Log as(l&data&count&cap&Slot&Vec&Rest).
exists l,data,count,cap;exact(conj Slot(conj Vec Rest)). }
pose proof(Yf68 u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm parent Layout Fr)as Apart.
assert(Band:forall a,R a ->w2n a+8<=w2n hp \/w2n parent<=w2n a).
{ intros a[[B|B]|A];[|left;lia|left;exact(Fit a A)].
exact(Yf6G u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm parent Layout Fr a B). }
assert(Away:forall a,R a ->YBX parent a/\a<>(parent+n2w 96)%w).
{ intros a[[[Read| ->]|Early]|A].
{ exact(Apart a Read). }
{ split;[intros i J Eq|intro Eq];apply WORD_EQ_ADD_LCANCEL in Eq;try destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
all:try pose proof(Fit a A).
all:change(w2n hp<=scratchStart)in Limit;split;[intros i J;apply YqX;[exact Fr|cbn in J;intuition lia|lia]|apply YqX;[exact Fr|lia|lia]]. }
exact(Yf6b u en z parent child hp rv R M Visit Fr Gap(proj1(proj1 I)) (proj1(proj1 I))Ch' Ptr Limit Band(or_introl(or_introl(or_intror eq_refl)))Away Entry Union Run).
Qed.
End Body.
End QcdX.
Module QcdY.
Import Qbk QaL Qa0 Qbh Qar Qau QaT Qae Qv4 QZG Qcv QbA Qcy Qa7 QcHJ.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import SourceSemantics.
Import panProps.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import QaC Qat QZ QT QcK Qjd Qaa Qao Qjt QJ Qab Qcav Qcaw Q5v QcF QjA QcHJ QcHK QN Qar Qae Qbs.
Open Scope N_scope.
Local Abbreviation move:=(Yh guestFn_move_ether).
Import Parameters.
Import Qwg Qcaz QbLg QaC QaQ Qab.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.
Import QcHJ QF2.
Import Qey QVq QcDN Qae.
Definition Yijc(s t:S)bs tx msg(owns:word 64->N->Prop):= (forall h old fresh warm,Yn s h ->List.Forall2(YaU s bs)(block_rows++[YaJ])old ->List.Forall2(YaU s tx)tx_rows fresh ->List.Forall2(YaU s msg)message_access_rows warm ->Ydc s h owns((old++fresh)++warm) ->forall a,YiD bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
Lemma Yijd(s t:S)bs tx msg fence first owns h top:YZ s bs tx msg fence first owns ->Yn s h ->Yn t top ->w2n h<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") -> (forall a,w2n a+8<=w2n fence ->memory t a=memory s a) ->Yijc s t bs tx msg owns ->commit_rows s tx fence ->commit_rows t tx fence.
Proof.
intros R Ptr Top Span D B Ts Keep Read(Storage&bound&Hb&Seed).
destruct(YAc s bs tx msg fence first h owns R Ptr)as(os&fs&ws&Bl&Tx&Warm&Gr&_).
pose proof(Read h os fs ws Ptr Bl Tx Warm Gr)as Rows.
pose proof R as(h0&_&_&_&H&_&_&Bt&Tf&_).
unfold Yn in Ptr,H,Hb;rewrite Ptr in H,Hb;injection H as<-;injection Hb as<-.
split.
{ refine(YEh s t tx fence Storage D Ts _);intros;apply Keep;lia. }
exists top;split;[exact Top|refine(Yhoi t tx h top _ Span)].
apply(YWB s t tx h Seed D B).
- unfold Yj;apply Keep;rewrite Yo by(pose proof(w2n_lt h);pose proof(w2n_lt fence);lia);lia.
- intros r Cell Ready b len a Seg[Lo Hi].
assert(Member:List.In Ywo tx_rows)by(unfold Ywo,tx_rows;cbn[List.In];tauto).
destruct(Ybo s tx _ fs _ Tx Member)as(xs&q&ys&Eq& (_&Field) &_).
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Iq)as(Rq&Apart).
assert(Same:q=r).
{ apply(Ya8 s h h q r Rq(YaQ s h r Ready)).
change(Yj s tx 16=Word(Yq q))in Field;congruence. }
subst q;apply Rows;right;right;right;exists r,b,len;exact(conj Iq(conj Seg(conj Lo Hi))).
Qed.
Theorem Yije(s t:S)bs tx msg fence first addresses h top frame(reg:word 64->N->Prop):YZ s bs tx msg fence first reg ->Yn s h ->Yn t top ->w2n h<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") -> (forall a,w2n a+8<=w2n fence ->memory t a=memory s a) ->Yijc s t bs tx msg reg ->Yj t frame 112=Yj s frame 112 ->transfer_fields s msg tx fence frame addresses ->transfer_fields t msg tx fence frame addresses.
Proof.
intros R H T Span D B Ts Low Read Link(C&Slot&Src&Dst).
split;[exact(Yijd s t bs tx msg fence first reg h top R H T Span D B Ts Low Read C)|].
split;[now rewrite Link|].
destruct(YAc s bs tx msg fence first h reg R H)as(os&fs&ws&Bl&Tx&Warm&Gr&_).
pose proof(Read h os fs ws H Bl Tx Warm Gr)as Rows.
pose proof R as(h0&_&_&_&_&_&_&_&_&_&Bound&_).
assert(Word:forall i,i<=168 ->Yj t msg i=Yj s msg i).
{ intros i Hi;unfold Yj;apply Rows;right;right;left;unfold YA.
rewrite Yo by(pose proof(w2n_lt first);lia);lia. }
rewrite(Word 16 ltac:(lia)),(Word 32 ltac:(lia));auto.
Qed.
End QcdY.
Module QcdZ.
Import Qfk Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT Qiq Qab QJ Qae Qad.
Open Scope N_scope.
Import Qa7 QaT.
Import QcF QbOW QcZn Qat QvH.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qau QcC Qqi QxR Qoh Qhb.
Import Parameters.
Import QcdY QcDN Qb3 QcdW.
Lemma success_cache_kept(start s t:S)hp top bs pl rows n bo arr tx log buf msg fence first packet:Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") -> (forall a,YijZ s bs a ->memory t a=memory s a) ->Ycc s t bs tx msg fence first ->YnO s bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start s bs arr tx msg fence first packet ->YnO t bs pl rows n bo arr tx log buf msg fence first/\ process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros H Top Al Grow Dom Byte BG TG W Keep Frame(world&item&Gaps&Place&Live&Journal&Group) (u&q&owns&bytes&Region&MsgGap&Owned&End&Work&Placed&L&Gap&Apart&Tables).
destruct(live_cache_unique s world item u q Live L)as(-> & ->).
pose proof Live as(h&Ptr&_&_&Low&Old).
pose proof(Yde s hp h H Ptr)as ->.
assert(New:Yaz t world item).
{ exists top;refine(conj Top(conj Al(conj(proj2 Grow)(conj Low(YiR s t hp top world item Old(proj1 Grow)W Dom Byte _))))).
intros b len a Reg C;apply Keep;right;exists world,item,b,len;auto. }
assert(P:Ych t world bs).
{ destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Limit&_).
destruct Old as(_& (_&Slot) &Size&Room&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
exists lo,hi;split;[exact Min|].
apply(YrD s t world bs lo hi(Yq item)Forest Eq Room).
intros;apply Keep;left;lia. }
split.
+exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(Frame _ Group))))).
+exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj P(conj New(conj Gap(conj Apart(Frame _ Tables)))))))).
Qed.
End QcdZ.
Module Qcda.
Import Qe8 QcWk Qey Qaz5.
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
Import Qbw QbOW QT QU QcK Ql8 Qao QaG QbRS QaU QdH Qaq QJ Qoi QcF QN SiteTracker Qcu.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QcQg.
Import extra.
Import SourceSemantics.
Import QaC QfR Qb3 Qat QbL Qji QTX QjQ Qay QaT QcdX QcdZ Qgz Qqi QxR QhU QbW.
Import QbB4 Q90 QcF QaL Qau QG QN QJ Qac Qaq SiteTracker QU QcK Qao QaP QT.
Open Scope N_scope.
Import QbAE Qbq QaG Ql8 Qag QRs Q91.
Local Abbreviation success:=(Yh guestFn_incorporate_child_on_success).
Local Definition merge_allow f:=existsb(fun k=>bool_decide(k=f))(map strlit["alloc";"trap_with"]++Yf63).
Local Example YfBU:arena_check Yf64 success=true/\ forallb(fun key=>forallb(Qag.entry_ok key merge_allow)(functions guestAst) &&Qag.keeps_key key merge_allow success)YfBE=true.
Proof. vm_compute;split;reflexivity. Qed.
Import QcWk QcXD Qk9 QcWl Qs2 QiV QbK Qe8 Qaz5 QjQ.
Section Body.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Lemma ordinary_success(start en x z:state 64 HostMemory.HostMemory)child rec parent prev site args body ls rt r:YFf en child rec parent prev -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n(YD bs)+59<=w2n tx ->lreach(Yh guestFn_finish_child)en site x ->YN site(strlit "incorporate_child_on_success")args ->QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->YbB call bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw call ->Yfv dir(w2n arr+128) (w2n tx)owns call ->forall ev,YE x ev -> (YH ev ->YiXO bs tx msg fence first x ev) -> (forall previous,Y1P msg x[(ev,previous)]) ->YnO call bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start call bs arr tx msg fence first packet ->YbB z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\ YnO z bs pl rows n bo arr tx log buf msg fence first/\ process_cache_exit start z bs arr tx msg fence first packet.
Proof.
intros Facts Cover KeyGap Lex Here Enter call Body End R Reads ev Active Packet Clear Cold Exit.
destruct Facts as(_&_&_&ew&_&_&_&_&_&M&Ev&Cur&_&Slot&_&Placed&Low&High&_&_&_&_&_&_&_&Emp&_).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Lex))as Mx.
assert(Empty:empty_word x)by exact(YrK _ _ _ _ _(Yaa _ _ _ _ Lex)(ex_intro _ ew Emp)).
assert(Args:Ya x(strlit "child")child/\YE x parent/\site=Ydl).
{ destruct(Yg6x en x site args Lex Here)as[Arm|(ds&P&_&Switch&_& -> &Eq)].
- destruct(Yg6y en x site args Lex Here Arm)as(sn&mid&ds&v&_&_&_&_&P&_&Switch&_& -> &Eq).
split;[|exact(conj(Switch rec parent Cur Slot)Eq)].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[X|_];[vm_compute in X;discriminate X|].
rewrite(YU5 en ds P);exact Ev.
- split;[unfold Ya;rewrite(YU5 en ds P);exact Ev|exact(conj(Switch rec parent Cur Slot)Eq)]. }
destruct Args as(Ch&Actual& ->).
unfold YE in Actual,Active;rewrite Actual in Active;injection Active as<-.
destruct Here as(_& <-).
destruct(YcN x z(strlit "incorporate_child_on_success")_ body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body End)as(rv& ->).
assert(B:body=success)by(rewrite(YEJ _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body.
assert(Name:Ya call(strlit "child")child).
{ pose proof Enter as(vs&A&Lk&_);rewrite(proj1 Mx)in Lk.
assert(Fn:FLOOKUP Yi(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(success,One)))by(vm_compute;reflexivity).
destruct(Yd8 _ _ _ _ _ _ _ _ Fn Lk)as(m& -> &Lm&_).
cbn[extra.OPT_MMAP eval]in A;unfold Ya in Ch;rewrite Ch in A;injection A as ->;exact Lm. }
assert(Handles:YeT x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ set(builder:=BuilderKeyBuffer buf).
assert(Rx:Yam x bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ya3 call x bs tx msg fence first eq_refl _(YdZ call bs tx msg fence first owns _ Cover(proj1(proj1 R)))). }
split.
- exact(Yvx x _ _ _ _ _ _ _ _ _ _ _ _ Rx(Ycb call x eq_refl(proj2 R))KeyGap).
- split.
+exact(Yi1X x bs pl rows n bo arr tx log builder msg fence first Rx(Build_record_table 152 20 24 4)(or_introl eq_refl)).
+exact(Yi1X x bs pl rows n bo arr tx log builder msg fence first Rx(Build_record_table 160 52 56 4)(or_intror(or_introl eq_refl))). }
pose proof(proj1(proj1 R))as(hp&old&fresh&warm&L).
change(YHg call bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H&Al&Lim&_).
assert(Gap:w2n child+280<=w2n parent)by lia.
assert(Visit:reached Ydl x success call)by exact(reached_child _ _ _ _ _ _(reached_root _ _)(called_run _ _ _ _ _ _ _ Enter)).
destruct(Yf65 success call z hp _(proj1 YfBU)Mx H Al Lim Body Logic.I)as(top&Stop&Align&Grow).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
pose proof(Yijb bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x z child parent ls rv hp old fresh warm Mx Placed Gap Ch Name Actual Empty Handles(Packet Placed)Clear Cold L Cover Visit Body)as Keep.
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals z)key=FLOOKUP(globals call)key).
{ intros key Inc;pose proof(proj1(forallb_forall _ _)(proj2 YfBU)key Inc)as OK.
apply andb_true_iff in OK as(Closed&Check);exact(Qag.Yap key merge_allow Closed(_,call)(proj1 Mx)Check _ _ Body). }
split.
- exact(proj1(YiYk call z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top old fresh warm parent Mx L(proj1 R) (proj2 R)Reads Stop Align Grow Keys Dom Byte(fun a A=>Keep a(or_introl A)))).
- refine(success_cache_kept start call z hp top bs pl rows n bo arr tx log buf msg fence first packet H Stop Align Grow Dom Byte(Keys _(or_introl eq_refl)) (Keys _(or_intror(or_introl eq_refl)))_(fun a A=>Keep a(or_intror A))_ Cold Exit).
+exact(Yap _ _(proj1 ws_pointer_after_init) (success,call) (proj1 Mx)eq_refl _ _ Body).
+refine(Y1t call z bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp top old fresh warm _ Stop Align Grow(Keys _(or_introl eq_refl)) (Keys _(or_intror(or_introl eq_refl)))Dom Byte _).
*destruct L as(Ptr&A&Limit&BsEnd&TxEnd&Fence&Msg&Top&Bs&Ts&Bl&Tr&W&Gr&ND&Bounds).
unfold YgV;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Gr)]|exact(conj ND(fun b len S=>Bounds b len(Cover b len S)))].
intros q I0;destruct(proj1 Gr q I0)as(Ready&Sep);split;[exact Ready|].
intros b len d size S Reg;exact(Sep b len d size(Cover b len S)Reg).
*intros a A;apply Keep;left;left;left;left;exact A.
Qed.
End Body.
End Qcda.
Module Qcdb.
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
Import QPR SiteTracker QE7 QeN QEQ Qex Qr6 Qzs QZ QsH Qao Qaq QN QT QJ QU.
Import QTG QiV Qab.
Import QSg.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Yijf {F}(e u:state 64 F)q args child:FLOOKUP(globals e)(strlit "ev")=Some(ValWord child) ->lreach(Yh guestFn_finish_child)e q u ->YN q(strlit "incorporate_child_on_success")args -> (exists ds w,lreach(Yh guestFn_finish_child)e Yef ds/\ eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->Yj u child 160=panSem.Word(n2w 0).
Proof.
intros Active R Here(ds0&w0z&D0&T0&C0).
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pcr.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Rl|(wz&_&_&Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(Yf0 _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> &_)|(gwz&Test&Pb&Rb)];[notsite Here|].
lazymatch type of P with lreach _ _ _ ?d=>pose proof(Yfrl e ds0 d D0 P)as Same0;subst ds0 end.
rewrite Test in T0;injection T0 as<-;rewrite C0 in Rb,Pb.
lazymatch type of P with lreach _ _ _ ?d=>assert(Kid:FLOOKUP(locals d)(strlit "child")=Some(ValWord child))by(rewrite(YU5 e d P);exact Active)end.
adv Pb Rb Here.
destruct(tif _ _ _ _ _ _ _ _ Pb Rb)as[(-> &_)|(aw&ATest&Pa&Ra)];[notsite Here|].
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed.
- destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here|exfalso;pose proof(Yf0 _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|exfalso;pose proof(Yf0 _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
- destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here| |exfalso;pose proof(Yf0 _ _ _ _ _ _ Ra1 Here)as I;vm_compute in I;exact I].
destruct(call_leaf _ _ _ _ _ _ Rx Logic.I)as(Eq& ->).
lazymatch type of ATest with eval ?y _=_=>assert(K:Ya y(strlit "child")child)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[X|_];[vm_compute in X;discriminate X|exact Kid]);change(eval y(Cmp asm.NotEqual(YlK 160)(panLang.Const(n2w 0)))=Some(ValWord aw))in ATest;cbn[eval]in ATest;destruct(eval y(YlK 160))as[[[err]| | ]|]eqn:E;try discriminate ATest;pose proof(Ym0 _ _ _ _(QU.Ybh y _ _(n2w 160)K)E)as W end.
injection ATest as<-;cbn[word_cmp]in Failed.
destruct(bool_decide(err=n2w 0))eqn:Z.
+apply bool_decide_spec in Z;subst err;exact W.
+vm_compute in Failed;discriminate.
Qed.
End Qcdb.
Module Qcdc.
Import Qaq.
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
Import Qat QQ Qab QN Qae Qcu.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qk9 QcXA Qac SiteTracker Qcw Qjk QbRS Qbj QMI.
Import QcXB QdS QZ QcI Qcdb.
Section Switch.
Context {F:Type}(dir tx:word 64)(lo:N)(owns:word 64->N->Prop).
Local Abbreviation covered:= (Yfv dir lo(w2n tx)owns).
Lemma Yijg(s t:state 64 F):mapped s ->mapped t ->be t=be s ->memory t=memory s -> (forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->Yaw s ->Yaw t.
Proof.
intros M X Byte Mem Keys Links bs0 tx0 B T.
pose proof(eq_trans(proj2 X)(eq_sym(proj2 M)))as Dom.
rewrite Keys in B,T by discriminate.
destruct(Links bs0 tx0 B T)as(Fl&Fields&hp&r&H& (D&Cell) &R&W).
split;[apply(Yh7 s t tx0 Fl);intros;unfold Yj;now rewrite Mem|split].
- intros spec I;destruct(Fields spec I)as(h&q&P&G&Ready).
exists h,q;split;[unfold Yn;rewrite Keys by discriminate;exact P|].
split;[unfold Yj;now rewrite Mem|exact(Yid s t h q Mem Dom Byte Ready)].
- exists hp,r;split;[unfold Yn;rewrite Keys by discriminate;exact H|].
split;[split;[now rewrite Dom|unfold Yj;now rewrite Mem]|exact(conj(Yid s t hp r Mem Dom Byte R)W)].
Qed.
Lemma Yijh(en x:state 64 F)site args:mapped en ->covered en ->Yaw en ->lreach Qcw.finish_body en site x ->YN site(strlit "incorporate_child_on_success")args -> (forall sn mid,lreach Qcw.finish_body en YcA sn ->Yl sn=Yl en ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(YcA,sn)=(None,mid) ->memory x=memory mid -> (forall kid,FLOOKUP(globals en)(strlit "ev")=Some(ValWord kid) ->Yj mid kid 160=panSem.Word(n2w 0)) ->Yaw mid/\covered mid) ->Yaw x/\covered x.
Proof.
intros M C Links At Here Pre.
pose proof(Yaa _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ M Path)as X.
pose proof(Qbj.reached_byte_order _ _ _ _ Path)as Byte.
destruct(Yg6x en x site args At Here)as[Arm|(ds&_&Mem&_&Keys& -> &_)].
- assert(Clean:forall kid,FLOOKUP(globals en)(strlit "ev")=Some(ValWord kid) ->Yj x kid 160=panSem.Word(n2w 0)).
{ intros kid A;exact(Yijf en x site args kid A At Here Arm). }
destruct(Yg6y en x site args At Here Arm)as(sn&mid&ds&v&Lex&E&Ch&Run&_&Mem&_&Keys& -> &_).
unfold Yj in Clean;cbn[set_var set_locals memory globals]in Clean;rewrite Mem in Clean.
destruct(Pre sn mid Lex E Ch Run Mem Clean)as(L&Cov).
assert(S:mapped sn)by(change(mapped(Yl sn));now rewrite E).
pose proof(YI _ _ _ _ Run S)as Y.
assert(B:be(set_var(strlit "empty")v ds)=be mid).
{ rewrite Byte,(QMI.evaluated_byte_order _ _ _ _ Run).
exact(f_equal(@be _ _)(eq_sym E)). }
exact(conj(Yijg mid(set_var(strlit "empty")v ds)Y X B Mem Keys L)(YiYf dir tx lo owns mid(set_var(strlit "empty")v ds)Y X B Mem Keys Cov)).
- exact(conj(Yijg en ds M X Byte Mem Keys Links)(YiYf dir tx lo owns en ds M X Byte Mem Keys C)).
Qed.
End Switch.
End Qcdc.
Module Qcdd.
Import Qaq.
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
Import Qat QQ Qab Qgz QN Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qac SiteTracker Qcw Qjk QbRS Qbj QMI.
Import QZ QcC QlS Qnn.
Import ListNotations.
Lemma switch_gap {F}(s t:state 64 F)msg frames:mapped s ->mapped t ->be t=be s ->memory t=memory s -> (forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->Y1P msg s frames ->Y1P msg t frames.
Proof.
intros M X Byte Mem Keys Gap w item Live p q In b len Alloc.
assert(Old:Yaz s w item).
{ destruct Live as(h&H&A&Cap&Low&Ready).
exists h;split;[unfold Yn;rewrite<-Keys by discriminate;exact H|].
refine(conj A(conj Cap(conj Low(YiR t s h h w item Ready(N.le_refl _)_(eq_trans(proj2 M)(eq_sym(proj2 X))) (eq_sym Byte)_)))).
- symmetry;apply Keys;discriminate.
- intros;now rewrite Mem. }
refine(Gap w item Old p q In b len _).
unfold YcK,YeP,Yj in*;now rewrite Mem in Alloc.
Qed.
Import Qcdb.
Lemma Yiji {F}(en x:state 64 F)site args rec parent msg:mapped en ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->Yj en rec 0=panSem.Word parent ->(forall prev,Y1P msg en[(parent,prev)]) ->lreach Qcw.finish_body en site x ->YN site(strlit "incorporate_child_on_success")args -> (forall sn mid,lreach Qcw.finish_body en YcA sn ->Yl sn=Yl en ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(YcA,sn)=(None,mid) ->memory x=memory mid -> (forall kid,FLOOKUP(globals en)(strlit "ev")=Some(ValWord kid) ->Yj mid kid 160=panSem.Word(n2w 0)) ->forall prev,Y1P msg mid[(parent,prev)]) ->forall e,FLOOKUP(globals x)(strlit "ev")=Some(ValWord e) ->forall prev,Y1P msg x[(e,prev)].
Proof.
intros M Cur Slot Old At Here Pre e Active prev.
pose proof(Yaa _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ M Path)as X.
pose proof(Qbj.reached_byte_order _ _ _ _ Path)as Byte.
destruct(Yg6x en x site args At Here)as[Arm|(ds&_&Mem&Switch&Keys& -> &_)].
- assert(Clean:forall kid,FLOOKUP(globals en)(strlit "ev")=Some(ValWord kid) ->Yj x kid 160=panSem.Word(n2w 0)).
{ intros kid A;exact(Yijf en x site args kid A At Here Arm). }
destruct(Yg6y en x site args At Here Arm)as(sn&mid&ds&v&Lex&E&Ch&Run&_&Mem&Switch&Keys& -> &_).
change(FLOOKUP(globals ds)(strlit "ev")=Some(ValWord e))in Active.
rewrite(Switch rec parent Cur Slot)in Active;injection Active as<-.
unfold Yj in Clean;cbn[set_var set_locals memory globals]in Clean;rewrite Mem in Clean.
assert(S:mapped sn)by(change(mapped(Yl sn));now rewrite E).
refine(switch_gap mid _ msg _(YI _ _ _ _ Run S)X _ Mem Keys(Pre sn mid Lex E Ch Run Mem Clean prev)).
rewrite Byte,(QMI.evaluated_byte_order _ _ _ _ Run).
exact(f_equal(@be _ _)(eq_sym E)).
- rewrite(Switch rec parent Cur Slot)in Active;injection Active as<-.
exact(switch_gap en ds msg _ M X Byte Mem Keys(Old prev)).
Qed.
End Qcdd.
Module Qcde.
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
Import Qbsc Qbgj Qt4 Qat QZ QT QU Qdw Qjk Qcw Qao QaG QJ Qab QcWu QcWq Q7d QcKI QN Qa3 Ql9 Qbs Qcu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Import QbRE QZ QT QU Qao QaG QJ QcF QaQ Ql9 Qbs Qcu.
Import Q7t QcWz.
Import QcdS QcdT QcdU QcWh Qk9 SiteTracker Qbgi Qb1 Qs2.
Import QcdJ Qbgj.
Lemma Yijj(en sn mid:T)child rec parent prev bs pl rows n bo arr tx log buf dir floor msg fence first(owns:word 64->N->Prop):YFf en child rec parent prev ->Yi07 en bs tx msg fence first ->YbV bs tx log bo arr floor ->Yaw en ->Ybi en child msg ->YiX7 bs pl rows n bo arr tx log buf dir msg fence first en ->YZ en bs tx msg fence first owns -> (forall b len,owns b len ->88<=w2n b/\24<=len) ->Yfv dir(w2n arr+128) (w2n tx)owns en ->lreach Qcw.finish_body en YcA sn ->Yl sn=Yl en ->Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->evaluate(YcA,sn)=(None,mid) ->Yj mid child 160=panSem.Word(n2w 0) ->exists message,returned_deposit en en mid child message/\ (exists target,Yj en message 32=panSem.Word target/\ w2n child+280<=w2n(message+n2w 32)%w/\Yh9 en bs tx msg fence first target).
Proof.
intros Facts(ev&slot&p&Ev&Slot&_&_&_&kind&pm&Tag&Field&Target)Bounds Links Child Seed Tables Sizes Read Lex Eq K Ch Run Clean.
destruct Facts as(_&_&_&empty&_&_&_&_&_&M&A&Cur&_&_&Fr&_&_&_&_&_&_&_&_&_&_&Empty&_).
unfold YE in Ev;rewrite A in Ev;injection Ev as<-.
rewrite Cur in Slot;injection Slot as<-.
destruct(YijV en sn rec kind pm Cur Tag Field Lex)as(Kind&Msg).
unfold Ya in Kind;rewrite K in Kind;injection Kind as<-.
destruct(classic(Yj sn child 160=panSem.Word(n2w 0)))as[Zero|Dirty].
2:{ exfalso;exact(proj1(YijS en sn mid child bs pl rows n bo arr tx log buf dir msg fence first floor owns M Bounds Links Child Fr Seed Sizes Read Eq K Ch Dirty Run)Clean). }
destruct(Ygk1 _ _ _ _ _ _(Yaa _ _ _ _ Lex) (proj1 M)K Ch Msg Zero Run)as(d&done&Site&C&N&Same& [(rv&Exec&End)|(err&h&final&Exec&_&Err&H&Handler&End)]).
- assert(Z:Yj en child 160=panSem.Word(n2w 0))by(exact(eq_trans(f_equal(fun a=>Yj a child 160)(eq_sym Eq))Zero)).
exists pm;split;[|exact(Target eq_refl Z)].
split;[exact Z|exists d,done,rv;exact(conj Site(conj C(conj N(conj(eq_trans Same Eq)(conj Exec End))))) ].
- exfalso;exact(proj1(YijW en sn d done h final mid child err empty bs pl rows n bo arr tx log buf dir msg fence first floor owns M Fr A Empty Links Bounds Child Seed Tables Read Eq Run(eq_trans Same Eq)Exec H Err Handler End)Clean).
Qed.
End Qcde.
Module Qcdf.
Import QcX2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC QfR Qat QT QU Qdw QbS Qlf QQ Qac QbLy QdZ QJ QaW QcX1 QEP Q2e QcH2 QcF QjV QY QN Qar Qbs Qa0 Qcu.
Open Scope N_scope.
Import alignment.
Local Opaque evaluate Yi guestAst.
Section Updates.
Context {F:Type}(root:prog 64)(entry:state 64 F)(lower:N) (bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64) (owns:word 64->N->Prop) (watch:word 64).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation Good o s:=(YbB s bs pl rows count bo arr tx log buf ws dir floor msg fence first o packet bytes/\Yaw s).
Lemma Yijk:mapped entry -> (forall b n,Yai(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->owns b n) ->YbV bs tx log bo arr floor ->YbC entry log ->YWR root ->w2n msg+176<=w2n packet ->forall b l,owns b l ->w2n watch+8<=w2n bs ->YA b l watch ->YZy root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns watch ->YiYA root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch.
Proof.
intros M Base Geo J Stable Room base len0 Owned0 Low Cell Accounts.
intros call site fin hash ptr len value At(key&Address&OwnedKey)Path H Hash Al Code Len Addr Small Bound top Fit Hp Exec End Init Links.
set(wide:=Yai owns hash top).
set(reg:=fun st:state 64 F=>YbB st bs pl rows count bo arr tx log buf ws dir floor msg fence first wide packet bytes).
set(P:=fun x=> (reg x/\Yaw x) /\memory x watch=memory site watch).
assert(Ms:mapped site)by exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ At Path)).
assert(Owned:wide packet bytes)by(left;apply Base;right;auto).
assert(Query:Yca 20 wide key).
{ destruct OwnedKey as(BoundKey&Words);split;[exact BoundKey|].
intros a Read;destruct(Words a Read)as(b&n&O&FitW);exists b,n;exact(conj(or_introl O)FitW). }
assert(SiteAddress:Ya site(strlit "addr")key)by(unfold Ya;rewrite Addr;exact Address).
refine(proj2(Yfqd site P tx ptr len hash Ms _ _ _ _ _ fin value _ Hash Code Len Exec(conj(conj Init Links)eq_refl))).
- intros x y E((R&W) &Prev);split;[|now rewrite(f_equal memory E:memory y=memory x)];split;[exact(Ygs x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Ycb x y E W).
- intros x((((hp&os&fs&ws0&Ptr&Ali&Max&_) &_) &_) &_);exists hp;auto.
- intros x y hp next Mx Frame Keys((R&W) &Prev);split.
2:{ pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as Eq;injection Eq as<-.
rewrite(table_older_words _ _ _ _ Frame);[exact Prev|pose proof(Fits base len0(or_introl Owned0));destruct Cell;lia]. }
split.
+refine(Yhp x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp next Mx R Owned Room Frame _ _);apply Keys;cbn;tauto.
+exact(Yut x y bs tx msg fence first wide hp next(proj1 R)Frame W).
- intros x out v tab desc Visit Tab Key Val Slot((R&Prev) &Word0)Run.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Path Visit))as To.
assert(Q:Yca 32 wide hash).
{ split;[pose proof(w2n_lt top);lia|intros a W;exists hash,(w2n top-w2n hash);split;[right;auto|]].
apply(YZW hash top hash 32 Al(Yl7 _ _) (N.le_refl _)Fit a W). }
pose proof(Ymv root entry _ x log(proj1 M)Stable To J)as Names.
destruct(YiY1 x out bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide Y67 tab hash desc v(path_mapped _ _ _ _ M To) (fun b n B=>or_introl(Base b n B))Names Geo ltac:(unfold tx_rows,Y67;cbn[List.In];tauto)ltac:(unfold Y67;cbn;lia)Slot ltac:(vm_compute;intuition discriminate)Q Tab Key Val R Run Prev)as(Rt&L&Cells).
split;[exact(conj Rt L)|].
rewrite(Cells base len0 watch(or_introl Owned0)Cell);[exact Word0|destruct Geo as(BL&_);lia].
- intros body x out v Kind Visit K(R&Word0)Run;pose proof(YaP _ _ _ _ Visit)as T;rewrite Exec,Run in T;cbn[snd]in T.
pose proof(K key SiteAddress)as Name.
destruct(Accounts wide(fun b n O=>or_introl O)body x out v key Kind(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Path Visit))Name Query R Run ltac:(lia))as(New&Keep).
exact(conj New(eq_trans Keep Word0)).
- destruct(proj1 Init)as(h&os&fs&ws0&_&_&_&_&_&_&_&_&_&Ts&_);exact Ts.
Qed.
End Updates.
End Qcdf.
Module Qcdg.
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
Import panLang.
Import QaC QhH QfR Qgf Qat QZ QT QT4 Qdw QbS Qd8 Qaa QQ QYW Qac QaW Qab QEP Q3y Qyr Q3H QcF Q3p QjV QYO Qar Qay QaT Qae Qbs Qa0 QEJ Qcu QbMI QaQ QjQ.
Open Scope N_scope.
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation mark:=(Yh guestFn_htab_set).
Local Abbreviation make_key:=(Yh guestFn_sk_make).
Local Abbreviation del:=(Yh guestFn_jdel).
Theorem Yijl {F}(en t:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret:let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbB st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in let key:=YD bs in mapped en ->(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->YbC en log ->YbV bs tx log bo arr floor ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->w2n key+64<=w2n arr+128 ->forall watch,w2n watch+8<=w2n bs -> (exists region size,owns region size/\YA region size watch) ->reg en ->evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yaw en ->(reg t/\Yaw t) /\memory t watch=memory en watch.
Proof.
intros base reg key Map Base Room(J&Cap)Geo Buf End watch Below(region&size&Held&Piece)Init Run Cut Links.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(OwnTx:owns tx 72)by(apply Base;left;left;right;auto).
assert(OwnKey:owns key 64)by(apply Base;left;left;apply QhH.active_key_region).
pose proof Geo as(Lo&Hi&Arr&Tx&Floor).
pose proof(proj1 Init)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_).
assert(Fit:w2n(tx+n2w 32)%w=w2n tx+32)by(rewrite Yo by(pose proof(w2n_lt h);lia);reflexivity).
assert(Low:w2n bs+80<=w2n key)by(apply YlJ;lia).
set(P:=fun s:state 64 F=>reg s/\Yaw s/\Yj s tx 32=Yj en tx 32/\memory s watch=memory en watch).
enough(Result:P t)by(destruct Result as(A0&B0&_&C0);exact(conj(conj A0 B0)C0)).
refine(Yhnt en t P ret Map Run _ _ _(conj Init(conj Links(conj eq_refl eq_refl)))).
- intros s z E(R&W&Cell&Kept);split;[exact(Ygs s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
split;[exact(Ycb s z E W)|split;[|now rewrite(f_equal memory E:memory z=memory s)];change(Yj(Yl z)tx 32=Yj en tx 32);now rewrite E].
- intros s z Ms Data Dom Byte(R&W&Cell&Kept).
clear h os fs ws0 Ptr Max BL TL MF Ff Fh.
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[refine(Yhp s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl|].
split;[exact(Yut s z bs tx msg fence first owns h h(proj1 R)Fr W)|unfold Yj;rewrite Mem;auto].
- intros b u v value Kind At Eval(R&W&Cell&Kept).
pose proof(path_mapped _ _ _ _ Map At)as Mu.
pose proof(Ynz en u clear_storage b(or_intror(or_introl eq_refl))Code At)as Bind.
pose proof(Yqa u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop(YdZ u bs tx msg fence first owns base Base(proj1 R)))as Layout.
destruct Kind as[->|[->| ->]].
+destruct(Yhnx en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns value Map Base Buf At R Eval)as(Rt&Cells).
split;[exact Rt|split;[exact(YiY0 en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns value Map Base Buf At R Eval W)|]].
split.
2:{ now rewrite(Cells region size watch Held Piece). }
unfold Yj;rewrite(Cells tx 72 _ OwnTx);[exact Cell|unfold YA;lia].
+assert(KeyName:FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord key))by(rewrite Bind;[exact Buf|cbn[transfer_table_bindings List.map List.In];tauto]).
destruct(YjL u v key value(proj1 Mu)KeyName ltac:(pose proof(w2n_lt tx);lia)Eval)as(G&Cells).
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_);split.
*assert(End52:w2n key+52<=w2n arr+128)by lia.
exact(Yhnw u v bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns key 52 Mu R(or_intror(conj eq_refl(conj eq_refl End52)))Low ltac:(lia)OwnKey G D B Cells).
*split.
{ pose proof(proj1 R)as(hp&o&f&w&H&_).
assert(Next:Yn v hp)by(unfold Yn;now rewrite G).
refine(YOt u v bs tx msg fence first hp hp owns key 64 0(proj1 R)H Next(N.le_refl _)ltac:(right;split;lia) (or_introl OwnKey)_ _ D B(N.le_0_l _) (or_introl eq_refl)_ W).
- now rewrite G.
- now rewrite G.
- intros a _ _ Off;apply Cells;lia. }
split;[|rewrite Cells;[exact Kept|left;lia]].
unfold Yj;rewrite Cells;[exact Cell|right;lia].
+destruct(YZf en u tx Code At Ts)as(tab&arg&_&Slot&Tab&Arg).
assert(Field:Yj u tx 32=Word tab)by(now rewrite Cell).
assert(Names:YbC u log)by(split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
pose proof(YaP _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
set(spec:=Build_record_table 32 20 24 8).
destruct(YiXz u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec tab arg value Mu Base Names Geo Room ltac:(unfold tx_rows,spec;cbn[List.In];tauto)ltac:(vm_compute;intuition discriminate)Field Tab Arg R Eval W)as(Rt&L&Cells).
split;[exact Rt|split;[exact L|]].
split.
2:{ rewrite(Cells region size watch Held Piece);[exact Kept|lia]. }
unfold Yj;rewrite(Cells tx 72 _ OwnTx);[exact Cell|unfold YA;lia|lia].
Qed.
End Qcdg.
Module Qcdh.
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
Import panLang.
Import QaC QfR Qat QT QHZ QHn QU Qdw QbS QQ Qac QdZ QJ QaW QEP Q2e QcF QjV QZ7 QNh Qae Qbs Qa0 QEJ Qcu Qar Qab QbLc QbMI QaQ QjQ.
Open Scope N_scope.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Theorem Yijm {F}(en t:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key ret:let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbB st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in mapped en ->Ya en(strlit "addr")key ->Yca 20 owns key -> (forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->YbC en log ->YbV bs tx log bo arr floor ->forall watch,w2n watch+8<=w2n bs -> (exists region size,owns region size/\YA region size watch) -> (forall u v value,reached commit en clear_storage u ->reg u ->Yaw u ->evaluate(clear_storage,u)=(Some(panSem.Return value),v) ->lower<=clock v -> (reg v/\Yaw v) /\memory v watch=memory u watch) ->reg en ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yaw en ->(reg t/\Yaw t) /\memory t watch=memory en watch.
Proof.
intros base reg Map Key Q Base Room(J&Cap)Geo watch Below(region&size&Held&Piece)Clear Init Run Cut Links.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
set(P:=fun s:state 64 F=>(reg s/\Yaw s) /\memory s watch=memory en watch).
refine(Y1I en t P ret Map Run _ _ _(conj(conj Init Links)eq_refl)).
- intros s z E((R&W) &Kept);split;[|now rewrite(f_equal memory E:memory z=memory s)];split;[exact(Ygs s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Ycb s z E W).
- intros s z Ms Data Dom Byte((R&W) &Kept).
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[|now rewrite Mem].
split;[refine(Yhp s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl|].
exact(Yut s z bs tx msg fence first owns h h(proj1 R)Fr W).
- intros b u v value Kind At Eval((R&W) &Kept).
pose proof(YaP _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
pose proof(Yqa u bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop(YdZ u bs tx msg fence first owns base Base(proj1 R)))as Layout.
destruct Kind as[->| ->].
+pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_).
destruct(Yzb en u tx Code At Ts)as(tab&arg&val&_&Slot&Tab&Key0&Value).
pose proof(Yyw en u key Code Key At)as Ku.
change(Ya u(strlit "key")key)in Ku.
pose proof(Ynz en u commit jset(or_introl eq_refl)Code At)as Bind.
assert(Names:YbC u log).
{ split;rewrite Bind;first[exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]. }
destruct(YiY1 u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns YZg tab key val value(path_mapped _ _ _ _ Map At)Base Names Geo ltac:(unfold tx_rows,YZg;cbn[List.In];tauto)ltac:(unfold YZg;cbn;lia)Slot ltac:(vm_compute;intuition discriminate)Q Tab Ku Value R Eval W)as(Rt&L&Cells).
split;[exact(conj Rt L)|].
rewrite(Cells region size watch Held Piece);[exact Kept|destruct Geo as(Above&_);lia].
+destruct(Clear u v value At R W Eval ltac:(lia))as(New&Keep);exact(conj New(eq_trans Keep Kept)).
Qed.
End Qcdh.
Module Qcdi.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qb3q QaC Qat QU QcGt Qb4E QbS Qan Qah QQ Qac Qai QdZ Qaf QJ Qx1 Q7y QcF QcGu QY QN Qar QG Qb3p Qd2 Qg5 Qhu Qbs.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Local Opaque evaluate Yi guestAst.
Section ReadLinks.
Variable deploy:prog 64.
Theorem Yijn(Choice:YWF deploy)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)en mid val(watch:word 64->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->YgM start deploy en ->reached QG.entry_call start deploy en ->evaluate(deploy,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (exists key,Ya en(strlit "addr")key/\Yca 20 owns key) -> (forall a,watch a ->w2n YG<=w2n a/\Ybc start a) -> (forall a,watch a ->exists b len,owns b len/\YA b len a) ->YbB en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->YbB mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\(forall a,watch a ->memory mid a=memory en a).
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Key Bounds Cover Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Included;left;left;left;right;right;right;right;right;auto).
set(Q:=fun st:state 64 HostMemory.HostMemory=>forall a,watch a ->memory st a=memory en a).
assert(Updates:Yeoe en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch deploy).
{ split.
- exact(Y9t deploy en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch Choice Me Included Cover Key).
- intros child x z v Kind At Ev Cut Reg.
destruct(Y2F input ctxt s0 k _ en child x pl D Origin At Nib)as(nib&Bound&Gap).
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(YJ _ _(proj1 M)_ _ To)as C.
split.
+exact(account_witness_mode false child input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns Kind Prefix D To Bound ltac:(lia)ltac:(lia)ltac:(lia)U P Reg Ev Cut).
+destruct(proj1 Reg)as(h&old&fresh&warm&Ptr&Align&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
intros a W;destruct(Bounds a W)as(L&Order).
destruct(Y2F input ctxt s0 k _ en child x a D Origin At Order)as(nib2&Key2&Gap2).
rewrite Bound in Key2;injection Key2 as<-.
destruct(Cover a W)as(b&size&O& (Lo&Hi));pose proof(Fits _ _ O)as Fit.
pose proof(Fits packet(w2n stop-w2n packet)ltac:(apply Included;right;auto)).
destruct Kind as[->| ->].
*apply(YkD x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
*apply(YEA x z a v C);[|exact Ev].
apply(YEQ input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
}
destruct Updates as(Sets&Wit).
enough(Both:Q mid/\YbB mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\ forall a,False ->memory mid a=memory en a)by exact(conj(proj1(proj2 Both))(proj1 Both)).
refine(Yeoi en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns(fun _=>False)Room(Included _ _(or_intror(conj eq_refl eq_refl))) (fun _ H=>False_rect _ H)deploy ltac:(destruct Choice as[->|[->| ->]];[exact deployable_body_checked|exact nonce_getter_checked|exact ProofBatch0118.QcGu.pre_getter_checked])Q mid val _ _ _ Me Run Time _ Init(fun _ _=>eq_refl)).
- intros s t hp top R Fr Prev a W.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Fr))as E;injection E as<-.
destruct(Cover a W)as(b&size&O& (Lo&Hi));pose proof(Fits _ _ O)as Fit.
rewrite(table_older_words _ _ _ _ Fr a ltac:(lia));exact(Prev a W).
- intros site f args x body ls rt r z Eq At Here Enter call Ev Flow Cut R Prev a W.
exact(eq_trans(proj2(Sets site f args x body ls rt r z Eq At Here Enter Ev Flow Cut R)a W)(Prev a W)).
- intros body x z v Kind At Ev Cut R Prev a W.
exact(eq_trans(proj2(Wit body x z v Kind At Ev Cut R)a W)(Prev a W)).
- split.
+intros site f args x body ls rt r z Eq At Here Enter call Ev Flow Cut R.
split;[exact(proj1(Sets site f args x body ls rt r z Eq At Here Enter Ev Flow Cut R))|contradiction].
+intros body x z v Kind At Ev Cut R.
split;[exact(proj1(Wit body x z v Kind At Ev Cut R))|contradiction].
Qed.
End ReadLinks.
End Qcdi.
Module Qcdj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QfR QT QU QbS Qlf Qan QQ Qac Q61 QJ QaW Q28 Qyr QcF QjV QcGr QjQ QcGv QY QJj QG Qae Qcu Qad QdZ.
Open Scope N_scope.
Import alignment.
Section Hash.
Context {F:Type}(root:prog 64)(entry:state 64 F)(lower:N) (bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N) (owns:word 64->N->Prop).
Local Abbreviation reg s extra:=(YbB s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).
Definition Yijo:=forall call site fin hp ptr len value,reached root entry(Yh guestFn_set_code)call -> (exists key,Ya call(strlit "addr")key/\Yca 20 owns key) ->reached(Yh guestFn_set_code)call Yjc site ->Yn call hp ->Ya site(strlit "h")hp ->aligned 3 hp ->Ya site(strlit "code")ptr ->Ya site(strlit "code_len")len ->FLOOKUP(locals site)(strlit "addr")=FLOOKUP(locals call)(strlit "addr") ->w2n len<=65536 ->w2n ptr+w2n len<=w2n Yy ->let top:=Yac hp(n2w 32)in w2n hp+32<=w2n top ->Yn site top ->evaluate(Yjc,site)=(Some(panSem.Return value),fin) ->lower<=clock fin ->reg site(Yai owns hp top) ->Yaw site ->reg fin(Yai owns hp top) /\Yaw fin.
Theorem Yijp start:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root entry ->owns(n2w 88)(w2n bs+80-88) ->owns packet bytes ->w2n YG<=w2n bs ->w2n YG<=floor ->w2n YG<=w2n arr+128 ->Yijo ->forall call fin ptr len value,reached root entry(Yh guestFn_set_code)call -> (exists key,Ya call(strlit "addr")key/\Yca 20 owns key) ->Ya call(strlit "code")ptr ->Ya call(strlit "code_len")len ->w2n len<=65536 ->w2n ptr+w2n len<=w2n Yy ->evaluate(Yh guestFn_set_code,call)=(Some(panSem.Return value),fin) ->lower<=clock fin ->reg call owns/\Yaw call ->reg fin owns/\Yaw fin.
Proof.
intros M Base Root Prefix Owned Bfloor Floor Ifloor Updates.
intros call fin ptr len value Path Origin Code Len Small Range Run Cut(Init&Links).
pose proof(reached_trans _ _ _ _ _ _ Root Path)as To.
pose proof(path_mapped _ _ _ _ M To)as Mc.
pose proof(proj1 Init)as(hp&os&fs&ws0&Ptr&Al&Max&_&_&Fm&Mf&TopFit&_&_&_&_&_&_&_&Fits).
pose proof(Fits packet bytes Owned)as Fit.
destruct(Yfqh call fin hp len _ _ _ value Mc Ptr Max Len(Yfqk start call M Base To)Run)as(site&last&Visit&Hash&Size&Names&H&Room&Keys&Dom&Byte&Mem&Exec&Last).
set(top:=Yac hp(n2w 32))in*.
assert(Group:reg site(Yai owns hp top)).
{ refine(Yhnq call site bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns hp top(w2n YG)Mc Init Prefix Ptr H(Yl7 _ _)ltac:(lia)Room Bfloor Floor Ifloor Keys Dom Byte Mem). }
assert(Cut':lower<=clock last)by(pose proof(YaP _ _ _ _ Visit)as T;rewrite Run,Exec in T;cbn[snd]in T;lia).
assert(L:Yaw site).
{ refine(YOt call site bs tx msg fence first hp top owns hp 0(w2n YG) (proj1 Init)Ptr H ltac:(lia)ltac:(left;lia) (or_intror eq_refl)_ _ Dom Byte Bfloor(or_intror Prefix)_ Links).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a Low High _;exact(Mem a Low High). }
destruct(Updates call site last hp ptr len value Path Origin Visit Ptr Hash Al ltac:(unfold Ya;rewrite Names by discriminate;exact Code)Size(Names(strlit "addr")ltac:(discriminate)ltac:(discriminate))Small Range(proj1 Room)H Exec Cut' Group L)as((Gr&Cat) &Keep).
split.
- refine(Ygs last fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Last(conj _ Cat)).
exact(YdZ last bs tx msg fence first _ owns(fun b n R=>or_introl R)Gr).
- exact(Ycb last fin Last Keep).
Qed.
End Hash.
End Qcdj.
Module Q3P.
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
Import panLang.
Import QaC QfR Qat QT QHZ QHn QU Qdw QbS QQ Qac QdZ QJ QaW QEP Q2e QcF QjV QZ7 QNh Qae Qbs Qa0 QEJ Qcu.
Open Scope N_scope.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Theorem Yijq {F}(en t:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key ret:let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbB st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in mapped en ->Ya en(strlit "addr")key ->Yca 20 owns key -> (forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->YbC en log ->YbV bs tx log bo arr floor -> (forall u v value,reached commit en clear_storage u ->reg u ->Yaw u ->evaluate(clear_storage,u)=(Some(panSem.Return value),v) ->lower<=clock v ->reg v/\Yaw v) ->reg en ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yaw en ->reg t/\Yaw t.
Proof.
intros base reg Map Key Q Base Room(J&Cap)Geo Clear Init Run Cut Links.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
set(P:=fun s:state 64 F=>reg s/\Yaw s).
refine(Y1I en t P ret Map Run _ _ _(conj Init Links)).
- intros s z E(R&W);split;[exact(Ygs s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Ycb s z E W).
- intros s z Ms Data Dom Byte(R&W).
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[refine(Yhp s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl|].
exact(Yut s z bs tx msg fence first owns h h(proj1 R)Fr W).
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
destruct(YiY1 u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns YZg tab key val value(path_mapped _ _ _ _ Map At)Base Names Geo ltac:(unfold tx_rows,YZg;cbn[List.In];tauto)ltac:(unfold YZg;cbn;lia)Slot ltac:(vm_compute;intuition discriminate)Q Tab Ku Value R Eval W)as(Rt&L&Cells).
exact(conj Rt L).
+exact(Clear u v value At R W Eval ltac:(lia)).
Qed.
End Q3P.
Module Qcdk.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qb3q QaC Qat QU QcGt Qb4E QbS Qan Qah QQ Qac Qai QdZ Qaf QJ Qx1 Q7y QcF QcGu QY QN Qar QG Qb3p Qd2 Qg5 Qhu Qbs.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Local Opaque evaluate Yi guestAst.
Section ReadLinks.
Variable deploy:prog 64.
Theorem Yijr(Choice:YWF deploy)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)en mid val(watch:word 64->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->YgM start deploy en ->reached QG.entry_call start deploy en ->evaluate(deploy,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (exists key,Ya en(strlit "addr")key/\Yca 20 owns key) -> (forall a,watch a ->w2n pl<=w2n a) -> (forall a,watch a ->exists b len,owns b len/\YA b len a) ->YbB en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->YbB mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\(forall a,watch a ->memory mid a=memory en a).
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Key Bounds Cover Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Included;left;left;left;right;right;right;right;right;auto).
set(Q:=fun st:state 64 HostMemory.HostMemory=>forall a,watch a ->memory st a=memory en a).
assert(Updates:Yeoe en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch deploy).
{ split.
- exact(Y9t deploy en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch Choice Me Included Cover Key).
- intros child x z v Kind At Ev Cut Reg.
destruct(Y2F input ctxt s0 k _ en child x pl D Origin At Nib)as(nib&Bound&Gap).
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(YJ _ _(proj1 M)_ _ To)as C.
split.
+exact(account_witness_mode false child input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns Kind Prefix D To Bound ltac:(lia)ltac:(lia)ltac:(lia)U P Reg Ev Cut).
+destruct(proj1 Reg)as(h&old&fresh&warm&Ptr&Align&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
intros a W;pose proof(Bounds a W)as L.
destruct(Cover a W)as(b&size&O& (Lo&Hi));pose proof(Fits _ _ O)as Fit.
pose proof(Fits packet(w2n stop-w2n packet)ltac:(apply Included;right;auto)).
destruct Kind as[->| ->].
*apply(YkD x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
*apply(YEA x z a v C);[|exact Ev].
apply(YEQ input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
}
destruct Updates as(Sets&Wit).
enough(Both:Q mid/\YbB mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\ forall a,False ->memory mid a=memory en a)by exact(conj(proj1(proj2 Both))(proj1 Both)).
refine(Yeoi en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns(fun _=>False)Room(Included _ _(or_intror(conj eq_refl eq_refl))) (fun _ H=>False_rect _ H)deploy ltac:(destruct Choice as[->|[->| ->]];[exact deployable_body_checked|exact nonce_getter_checked|exact ProofBatch0118.QcGu.pre_getter_checked])Q mid val _ _ _ Me Run Time _ Init(fun _ _=>eq_refl)).
- intros s t hp top R Fr Prev a W.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Fr))as E;injection E as<-.
destruct(Cover a W)as(b&size&O& (Lo&Hi));pose proof(Fits _ _ O)as Fit.
rewrite(table_older_words _ _ _ _ Fr a ltac:(lia));exact(Prev a W).
- intros site f args x body ls rt r z Eq At Here Enter call Ev Flow Cut R Prev a W.
exact(eq_trans(proj2(Sets site f args x body ls rt r z Eq At Here Enter Ev Flow Cut R)a W)(Prev a W)).
- intros body x z v Kind At Ev Cut R Prev a W.
exact(eq_trans(proj2(Wit body x z v Kind At Ev Cut R)a W)(Prev a W)).
- split.
+intros site f args x body ls rt r z Eq At Here Enter call Ev Flow Cut R.
split;[exact(proj1(Sets site f args x body ls rt r z Eq At Here Enter Ev Flow Cut R))|contradiction].
+intros body x z v Kind At Ev Cut R.
split;[exact(proj1(Wit body x z v Kind At Ev Cut R))|contradiction].
Qed.
End ReadLinks.
End Qcdk.
Module Qcdl.
Import Qcdg Qcdh Qcdi Qx1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC Qat QT Qdw QbS Qlf Qan Qah QQ Qac Qai QbLy QJ QYi QY4 QcH2 QcF QjA QY QG Qd2 Qay Qp8.
Open Scope N_scope.
Import alignment.
Import QcX2 Qar QN.
Local Opaque evaluate Yi guestAst.
Theorem Yijs input ctxt s0 k lower root entry bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor -> (forall b n,Yai(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->owns b n) ->w2n(YD bs)+64<=w2n arr+128 ->YbV bs tx log bo arr floor ->YbC entry log ->YWR root ->YgM start root entry ->reached QG.entry_call start root entry ->w2n msg+176<=w2n packet ->forall region size watch,owns region size ->YA region size watch ->w2n watch+8<=w2n bs ->w2n YG<=w2n watch ->Ybc start watch ->YZy root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns watch.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Base KeyEnd Geo J Stable Packet Root Room region size watch Held Cell Low Early Order.
intros wide More body x out v key Kind Get Name Query(R&Prev)Run Time.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
assert(Sub:forall b n,Yai(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->wide b n)by(intros b n B;apply More;exact(Base _ _ B)).
destruct Kind as[->| ->].
2:{ pose proof Get as To.
pose proof(Ymv root entry _ x log(proj1 M)Stable To J)as Names.
refine(Yijm x out lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide key v(path_mapped _ _ _ _ M To)Name Query Sub Room Names Geo watch Low(ex_intro _ region(ex_intro _ size(conj(More _ _ Held)Cell)))_ R Run Time Prev).
intros u z rv ClearAt Ru Lu ClearRun ClearTime.
pose proof(reached_trans _ _ _ _ _ _ To ClearAt)as AtU.
destruct Packet as(out0&Out&Sub0).
destruct(YoU input ctxt s0 k out0 _ u D Out(reached_trans _ _ _ _ _ _ Sub0 AtU))as(bs0&Bs0&Buf0).
pose proof(proj1 Ru)as(h0&os&fs&ws0&Ptr&_&_&_&_&_&_&_&Bs&_).
rewrite Bs in Bs0;injection Bs0 as<-.
pose proof(Ymv root entry _ u log(proj1 M)Stable AtU J)as Ju.
exact(Yijl u z lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide rv(path_mapped _ _ _ _ M AtU)Sub Room Ju Geo Buf0 KeyEnd watch Low(ex_intro _ region(ex_intro _ size(conj(More _ _ Held)Cell)))Ru ClearRun ClearTime Lu). }
pose proof(reached_trans _ _ _ _ _ _ Root Get)as To.
assert(O:YgM start(Yh guestFn_get_account)x).
{ destruct Packet as(out0&Out&Sub0);exists out0;exact(conj Out(reached_trans _ _ _ _ _ _ Sub0 Get)). }
split.
- exact(YiLm _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide x out v D U P Nib Sponge Bl Floor Arr O To Run ltac:(lia)Room Sub(ex_intro _ key(conj Name Query)) (YiLn _(or_intror(or_introl eq_refl))x lower bs tx msg fence first wide key(path_mapped _ _ _ _ M0 To)ltac:(apply Sub;left;left;left;left;auto)ltac:(apply Sub;left;left;right;auto)Name Query)R Prev).
- pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&_&_&TF&FM&_).
destruct(Yijn _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide x out v(fun a=>a=watch)D U P Nib Sponge Bl Floor Arr O To Run Time Room Sub(ex_intro _ key(conj Name Query))ltac:(intros q ->;exact(conj Early Order))ltac:(intros q ->;exists region,size;split;[apply More;exact Held|exact Cell])R)as(_&Keep).
exact(Keep watch eq_refl).
Qed.
End Qcdl.
Module Qcdm.
Import Qx1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC QfR Qat QT QU Qdw QbS Qlf Qan Qah QQ Qac Qai QbLy QdZ QJ QaW QYi QY4 Qcdj QEP Q2e QcH2 QcF QjV QcGr QjA QY QG Qa0 Qd2 Qcu Q3P Q3I Qay Qp8.
Open Scope N_scope.
Import alignment.
Import Qaa QZ.
Lemma Yijt {F}(entry call:state 64 F)msg ptr(watch:word 64->Prop) (owns:word 64->N->Prop):watch(msg+n2w 32)%w ->(exists key,Yj entry msg 32=Word key/\Yca 20 owns key) ->Yhnl entry msg watch call ptr ->exists key,Ya call(strlit "addr")key/\Yca 20 owns key.
Proof.
intros WatchMsg(key&AtEntry&OwnedKey)Origin;exists key;split;[|exact OwnedKey].
destruct Origin as(finish&install&last&rv&_&_&_&_&_& (m&k0&AtInstall&Address&Field) &Message&FloorMsg&Keep).
unfold Ya in AtInstall,Message;rewrite Message in AtInstall;injection AtInstall as<-.
specialize(Field ltac:(rewrite Yo by(pose proof(w2n_lt ptr);lia);lia)).
unfold Yj in AtEntry,Field;rewrite(Keep _ WatchMsg),AtEntry in Field;injection Field as<-;exact Address.
Qed.
Theorem Yiju input ctxt s0 k lower root entry bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor -> (forall b n,Yai(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->owns b n) ->w2n(YD bs)+64<=w2n arr+128 ->YbV bs tx log bo arr floor ->YbC entry log ->YWR root ->YgM start root entry ->reached QG.entry_call start root entry ->w2n msg+176<=w2n packet ->Yijo root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Base KeyEnd Geo J Stable Packet Root Room.
intros call site fin hash ptr len value At(key&Address&OwnedKey)Path H Hash Al Code Len Addr Small Bound top Fit Hp Exec End Init Links.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
set(wide:=Yai owns hash top).
set(bytes:=w2n stop-w2n packet).
set(reg:=fun st:state 64 HostMemory.HostMemory=>YbB st bs pl rows count bo arr tx log buf ws dir floor msg fence first wide packet bytes).
set(Good:=fun x=>reg x/\Yaw x).
assert(Ms:mapped site)by exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ At Path)).
assert(Owned:wide packet bytes)by(left;apply Base;right;auto).
assert(Query:Yca 20 wide key).
{ destruct OwnedKey as(BoundKey&Words);split;[exact BoundKey|].
intros a Read;destruct(Words a Read)as(b&n&O&FitW);exists b,n;exact(conj(or_introl O)FitW). }
assert(SiteAddress:Ya site(strlit "addr")key)by(unfold Ya;rewrite Addr;exact Address).
refine(Yfqd site Good tx ptr len hash Ms _ _ _ _ _ fin value _ Hash Code Len Exec(conj Init Links)).
- intros x y E(R&W);split;[exact(Ygs x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Ycb x y E W).
- intros x(((hp&os&fs&ws0&Ptr&Ali&Max&_) &_) &_);exists hp;auto.
- intros x y hp next Mx Frame Keys(R&W);split.
+refine(Yhp x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp next Mx R Owned Room Frame _ _);apply Keys;cbn;tauto.
+exact(Yut x y bs tx msg fence first wide hp next(proj1 R)Frame W).
- intros x out v tab desc Visit Tab Key Val Slot(R&Prev)Run.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Path Visit))as To.
assert(Q:Yca 32 wide hash).
{ split;[pose proof(w2n_lt top);lia|intros a W;exists hash,(w2n top-w2n hash);split;[right;auto|]].
apply(YZW hash top hash 32 Al(Yl7 _ _) (N.le_refl _)Fit a W). }
pose proof(Ymv root entry _ x log(proj1 M)Stable To J)as Names.
destruct(YiY1 x out bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide Y67 tab hash desc v(path_mapped _ _ _ _ M To) (fun b n B=>or_introl(Base b n B))Names Geo ltac:(unfold tx_rows,Y67;cbn[List.In];tauto)ltac:(unfold Y67;cbn;lia)Slot ltac:(vm_compute;intuition discriminate)Q Tab Key Val R Run Prev)as(Rt&L&Cells).
exact(conj Rt L).
- intros body x out v Kind Visit K(R&Prev)Run;pose proof(YaP _ _ _ _ Visit)as T;rewrite Exec,Run in T;cbn[snd]in T.
pose proof(K key SiteAddress)as Name.
destruct Kind as[->| ->].
2:{ pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Path Visit))as To.
pose proof(Ymv root entry _ x log(proj1 M)Stable To J)as Names.
refine(Yijq x out lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide key v(path_mapped _ _ _ _ M To)Name Query(fun b n B=>or_introl(Base b n B))Room Names Geo _ R Run ltac:(lia)Prev).
intros u z rv ClearAt Ru Lu ClearRun ClearTime.
pose proof(reached_trans _ _ _ _ _ _ To ClearAt)as AtU.
destruct Packet as(out0&Out&Sub0).
destruct(YoU input ctxt s0 k out0 _ u D Out(reached_trans _ _ _ _ _ _ Sub0 AtU))as(bs0&Bs0&Buf0).
pose proof(proj1 Ru)as(h0&os&fs&ws0&Ptr&_&_&_&_&_&_&_&Bs&_).
rewrite Bs in Bs0;injection Bs0 as<-.
pose proof(Ymv root entry _ u log(proj1 M)Stable AtU J)as Ju.
exact(Yifl u z lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide rv(path_mapped _ _ _ _ M AtU) (fun b n B=>or_introl(Base b n B))Room Ju Geo Buf0 KeyEnd Ru ClearRun ClearTime Lu). }
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Path Visit))as Get.
pose proof(reached_trans _ _ _ _ _ _ Root Get)as To.
assert(O:YgM start(Yh guestFn_get_account)x).
{ destruct Packet as(out0&Out&Sub0);exists out0;exact(conj Out(reached_trans _ _ _ _ _ _ Sub0 Get)). }
assert(Sub:forall b n,Yai(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->wide b n)by(intros b n B;left;exact(Base _ _ B)).
exact(YiLm _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide x out v D U P Nib Sponge Bl Floor Arr O To Run ltac:(lia)Room Sub(ex_intro _ key(conj Name Query)) (YiLn _(or_intror(or_introl eq_refl))x lower bs tx msg fence first wide key(path_mapped _ _ _ _ M0 To)ltac:(apply Sub;left;left;left;left;auto)ltac:(apply Sub;left;left;right;auto)Name Query)R Prev).
- destruct(proj1 Init)as(h&os&fs&ws0&_&_&_&_&_&_&_&_&_&Ts&_);exact Ts.
Qed.
End Qcdm.
Module QV9.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaC Qat Q70 Qdw Qaw QbS Qan Qah QQ Qai QdZ QJ QMX Qcdm Qcdj Qx1 QjQ QN QG Qay Qd2.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Local Opaque evaluate Yi guestAst.
Theorem YIz input ctxt s0 k lower root en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(protected:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor -> (forall b size,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b size ->protected b size) ->w2n(YD bs)+64<=w2n arr+128 ->YbV bs tx log bo arr floor ->YbC en log ->YWR root ->YgM start root en ->reached QG.entry_call start root en ->w2n msg+176<=w2n packet ->YF4 en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected root.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Protect KeyEnd Bounds Names Stable Origin Root Room.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
intros x fin hp len v Path(key&region&Address&Tgt&Size&Cover)Code Len Small Range Exec Cut((Rx&Catalog) &Prev).
set(wide:=fun b len=>protected b len \/region b len).
assert(Sub:forall b l,protected b l ->wide b l)by(intros;now left).
pose proof(Yrg x bs tx msg fence first protected region Rx Tgt)as Tables.
assert(Query:Yca 20 wide key).
{ split;[exact Size|intros a W;destruct(Cover a W)as(b&l&O&FitW);exists b,l;exact(conj(or_intror O)FitW)]. }
assert(Broad:forall b l,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b l ->wide b l)by(intros b l H;apply Sub,Protect;exact H).
pose proof(Yiju input ctxt s0 k lower root en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide D U P Nib Sponge Bl Arr Floor Broad KeyEnd Bounds Names Stable Origin Root Room)as Hashed.
destruct(Yijp root en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)wide start M(Qaw.Yab _ _ _ D)Root ltac:(apply Broad;left;left;left;right;right;right;right;right;auto) (Broad _ _(or_intror(conj eq_refl eq_refl)))ltac:(lia)ltac:(lia)ltac:(lia)Hashed x fin hp len v Path(ex_intro _ key(conj Address Query))Code Len Small Range Exec Cut(conj(conj Tables Catalog)Prev))as((Rt&Ct) &Lt).
exact(conj(conj(YdZ fin bs tx msg fence first wide protected Sub Rt)Ct)Lt).
Qed.
End QV9.
Module Qcdn.
Import Qx1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC Qat QT Qdw QbS Qlf Qan Qah QQ Qac Qai QbLy QJ QYi QY4 QcH2 QcF QjA QY QG Qd2 Qay Qp8.
Open Scope N_scope.
Import alignment.
Import QcWw QcWx QcX2 Qcdk Qar QN.
Local Opaque evaluate Yi guestAst.
Theorem history_update_accounts input ctxt s0 k lower root entry bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor -> (forall b n,Yai(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->owns b n) ->w2n(YD bs)+64<=w2n arr+128 ->YbV bs tx log bo arr floor ->YbC entry log ->YWR root ->YgM start root entry ->reached QG.entry_call start root entry ->w2n msg+176<=w2n packet ->forall region size watch,owns region size ->YA region size watch ->w2n arr+128<=w2n region ->YZy root entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns watch.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Base KeyEnd Geo J Stable Packet Root Room region size watch Held Cell Low.
intros wide More body x out v key Kind Get Name Query(R&Prev)Run Time.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
assert(Sub:forall b n,Yai(YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->wide b n)by(intros b n B;apply More;exact(Base _ _ B)).
destruct Kind as[->| ->].
2:{ pose proof Get as To.
pose proof(Ymv root entry _ x log(proj1 M)Stable To J)as Names.
refine(history_commit_word x out lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide key v(path_mapped _ _ _ _ M To)Name Query Sub Room Names Geo watch(or_introl(ex_intro _ region(ex_intro _ size(conj(More _ _ Held)(conj Cell Low)))))_ R Run Time Prev).
intros u z rv ClearAt Ru Lu ClearRun ClearTime.
pose proof(reached_trans _ _ _ _ _ _ To ClearAt)as AtU.
destruct Packet as(out0&Out&Sub0).
destruct(YoU input ctxt s0 k out0 _ u D Out(reached_trans _ _ _ _ _ _ Sub0 AtU))as(bs0&Bs0&Buf0).
pose proof(proj1 Ru)as(h0&os&fs&ws0&Ptr&_&_&_&_&_&_&_&Bs&_).
rewrite Bs in Bs0;injection Bs0 as<-.
pose proof(Ymv root entry _ u log(proj1 M)Stable AtU J)as Ju.
exact(history_clear_word u z lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide rv(path_mapped _ _ _ _ M AtU)Sub Room Ju Geo Buf0 KeyEnd watch(or_introl(ex_intro _ region(ex_intro _ size(conj(More _ _ Held)(conj Cell Low)))))Ru ClearRun ClearTime Lu). }
pose proof(reached_trans _ _ _ _ _ _ Root Get)as To.
assert(O:YgM start(Yh guestFn_get_account)x).
{ destruct Packet as(out0&Out&Sub0);exists out0;exact(conj Out(reached_trans _ _ _ _ _ _ Sub0 Get)). }
split.
- exact(YiLm _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide x out v D U P Nib Sponge Bl Floor Arr O To Run ltac:(lia)Room Sub(ex_intro _ key(conj Name Query)) (YiLn _(or_intror(or_introl eq_refl))x lower bs tx msg fence first wide key(path_mapped _ _ _ _ M0 To)ltac:(apply Sub;left;left;left;left;auto)ltac:(apply Sub;left;left;right;auto)Name Query)R Prev).
- pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&_&_&TF&FM&_).
destruct(Yijr _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide x out v(fun a=>a=watch)D U P Nib Sponge Bl Floor Arr O To Run Time Room Sub(ex_intro _ key(conj Name Query))ltac:(intros q ->;destruct Cell;lia)ltac:(intros q ->;exists region,size;split;[apply More;exact Held|exact Cell])R)as(_&Keep).
exact(Keep watch eq_refl).
Qed.
End Qcdn.
Module Qcdo.
Import Qfk Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT Qiq Qab QJ Qar.
Open Scope N_scope.
Import Qa7 QaQ QaT.
Import QcF QbOW QcZn Qat QvH.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qau QcC Qqi QxR Qoh Qhb Qcx.
Import Parameters.
Import QcdY QcDN Qb3.
Import QbM Qb0.
  Lemma cache_after_reserved_writes(start s t:S)bs pl rows n bo arr tx log buf msg fence first packet:memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->Ycc s t bs tx msg fence first -> (forall more,YZ s bs tx msg fence first more ->forall b l watch,more b l ->w2n arr+128<=w2n b ->YA b l watch ->memory t watch=memory s watch) -> (forall world,FLOOKUP(globals s)(strlit "ws")=Some(ValWord world) ->Ya5 start world ->forall a,w2n world<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) ->YnO s bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start s bs arr tx msg fence first packet ->YnO t bs pl rows n bo arr tx log buf msg fence first/\ process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros Dom Byte W Frame Upper Below(world&item&Gaps&Place&Live&Journal&Group) (u&q&owns&bytes&Region&MsgGap&Owned&End&Work&Placed&L&Gap&Apart&Tables).
destruct(live_cache_unique s world item u q Live L)as(-> & ->).
pose proof Live as(h&Ptr&_&_&Low&Old).
pose proof Old as(Name& (_&Slot) &_&Fit&Ready).
pose proof Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Room&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
specialize(Below world Name Work).
assert(P:Ych t world bs).
{ exists lo,hi;split;[exact Min|].
apply(YrD s t world bs lo hi(Yq item)Forest Eq Fit).
intros;apply Below;lia. }
assert(New:Yaz t world item).
{ destruct(Frame _ Group)as(top&os&fs&ws&H&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
assert(Bound:w2n(array_order(table_arrays_at item))+(Yc9(table_arrays_at item)+1)*8<=w2n top).
{ refine(proj2(proj2(Bounds(array_order(table_arrays_at item)) ((Yc9(table_arrays_at item)+1)*8)_))).
right;right;right;right;right;auto. }
assert(R:YbY s top world item).
{ destruct Old as(Nm&Slot0&Size&Older&Base&Width&Wide&Half&Ak&An&Ao&_&Shape).
exact(conj Nm(conj Slot0(conj Size(conj Older(conj Base(conj Width(conj Wide(conj Half(conj Ak(conj An(conj Ao(conj Bound Shape)))))))))))). }
exists top;refine(conj H(conj Al(conj Max(conj Low(YiR s t top top world item R(N.le_refl _)W Dom Byte _))))).
intros b len a Reg C.
destruct Reg as[(-> & ->)|Seg].
- apply Below;unfold YA in C;lia.
- destruct(Gap b len Seg)as[Early|Late].
+pose proof(Ydn s h item b len Ready Seg).
apply Below;unfold YA in C;lia.
+exact(Upper _ Group b len a(or_intror(or_intror Seg))Late C). }
split.
+exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(Frame _ Group))))).
+exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj P(conj New(conj Gap(conj Apart(Frame _ Tables)))))))).
Qed.
End Qcdo.
Module Qcdp.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaC Qat Q70 Qdw Qaw QbS Qan Qah QQ Qai QJ QMX Qx1 QN QG Qay Qd2 QV9 Qcdn QcX2 QcX1 QcF QaQ Qar QU Qb3 QjQ QT Qcu Qad Qac.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Local Opaque evaluate Yi guestAst.
Theorem history_publication_heap input ctxt s0 k lower root en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(protected:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor -> (forall b size,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b size ->protected b size) ->w2n(YD bs)+64<=w2n arr+128 ->YbV bs tx log bo arr floor ->YbC en log ->YWR root ->YgM start root en ->reached QG.entry_call start root en ->w2n msg+176<=w2n packet ->forall x y hp len rv,reached root en(Yh guestFn_set_code)x ->YYz bs tx msg fence first x ->Ya x(strlit "code")hp ->Ya x(strlit "code_len")len ->w2n len<=65536 ->w2n hp+w2n len<=w2n Yy ->evaluate(Yh guestFn_set_code,x)=(Some(panSem.Return rv),y) ->lower<=clock y ->YbB x bs pl rows n bo arr tx log buf ws dir floor msg fence first protected packet(w2n stop-w2n packet) ->Yaw x ->Ycc x y bs tx msg fence first/\ forall more,YZ x bs tx msg fence first more ->forall b l watch,more b l ->w2n arr+128<=w2n b ->YA b l watch ->memory y watch=memory x watch.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Protect KeyEnd Geo Names Stable Origin Root Room x y hp len rv At Target Code Len Small Range Exec Cut(Rx&Catalog)Prev.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
split;intros more Tgt;set(wide:=fun b size=>protected b size \/more b size);pose proof(Yrg x bs tx msg fence first protected more Rx Tgt)as Tables;assert(Sub:forall b size,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b size ->wide b size)by(intros b size O;left;exact(Protect b size O)).
- pose proof(YIz input ctxt s0 k lower root en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide D U P Nib Sponge Bl Arr Floor Sub KeyEnd Geo Names Stable Origin Root Room x y hp len rv At Target Code Len Small Range Exec Cut(conj(conj Tables Catalog)Prev))as((Post&_) &_).
exact(YdZ y bs tx msg fence first wide more(fun _ _ O=>or_intror O)Post).
- intros b l watch O Low Cell.
refine(history_set_code_word start en lower root bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide watch M(Qaw.Yab _ _ _ D)Root ltac:(lia)ltac:(lia)ltac:(lia)ltac:(destruct Cell;lia) (ex_intro _ b(ex_intro _ l(conj(or_intror O)Cell)))Sub _ x y hp len rv At Target Code Len Small Range Exec Cut(conj(conj Tables Catalog)Prev)).
intros expanded Next.
refine(history_code_updates root en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop expanded watch Me(fun q size H=>Next q size(Sub q size H))Geo Names Stable Room b l(Next _ _(or_intror O))Low Cell _).
exact(history_update_accounts input ctxt s0 k lower root en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop expanded D U P Nib Sponge Bl Arr Floor(fun q size H=>Next q size(Sub q size H))KeyEnd Geo Names Stable Origin Root Room b l watch(Next _ _(or_intror O))Cell Low).
Qed.
End Qcdp.
Module Qcdq.
Import Qcdf Qcdl Qcas QhU.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaC Qat Q70 Qdw Qaw QbS Qan Qah QQ Qai QdZ QJ Qx1 QN QG Qay Qd2 QV9 QcX2 QcX1 QcF Qar QT Qcu Qac.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Local Opaque evaluate Yi guestAst.
Import QcdM Qwg QhU Qb0 Qag QY Qab.
Import finite_map.
Import HostMemory.
Import Q7t Qcw Qb0 Qcu.
Definition Yijv(start:state 64 HostMemory.HostMemory) (bs:word 64) (x y:state 64 HostMemory.HostMemory):=Yaw y/\ FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") /\ (forall world,Ya5 start world ->forall a,w2n world<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a).
Theorem Yijw input ctxt s0 k lower en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(protected:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor -> (forall b size,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b size ->protected b size) ->w2n(YD bs)+64<=w2n arr+128 ->YbV bs tx log bo arr floor ->YbC en log ->YgM start Qcw.finish_body en ->reached QG.entry_call start Qcw.finish_body en ->w2n msg+176<=w2n packet ->Yku bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected en lower(Yijv start bs).
Proof.
intros D start U P Nib Sponge Bl Arr Floor Protect KeyEnd Geo Names Origin Root Room x y hp len rv At Target Code Len Small Range Exec Cut(Reg&Links).
assert(J:YWR Qcw.finish_body)by(split;reflexivity).
pose proof(YIz input ctxt s0 k lower _ en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected D U P Nib Sponge Bl Arr Floor Protect KeyEnd Geo Names J Origin Root Room x y hp len rv At Target Code Len Small Range Exec Cut(conj Reg Links))as(_&New).
split;[exact New|].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root At))as Mx.
split;[exact(Yap _ _(proj1 ws_pointer_after_init)(Yh guestFn_set_code,x)(proj1 Mx)eq_refl _ _ Exec)|].
intros world(Front&_&_&nib&K&Bound)a Lo Hi.
assert(Order:Ybc start a).
{ intros q Q;rewrite K in Q;injection Q as<-;lia. }
destruct Target as(key&region&Address&Tgt&Size&Cover).
set(wide:=fun b size=>protected b size \/region b size).
pose proof(Yrg x bs tx msg fence first protected region(proj1 Reg)Tgt)as Tables.
assert(Query:Yca 20 wide key).
{ split;[exact Size|intros c W;destruct(Cover c W)as(b&l&O&FitW);exists b,l;exact(conj(or_intror O)FitW)]. }
assert(Base:forall b l,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b l ->wide b l)by(intros b l H;left;apply Protect;exact H).
assert(Prefix:wide(n2w 88)(w2n bs+80-88))by(apply Base;left;left;left;right;right;right;right;right;auto).
assert(Cell:YA(n2w 88)(w2n bs+80-88)a).
{ unfold YA;change(w2n(n2w 88:word 64))with 88.
change(2701132496<=w2n world)in Front;lia. }
refine(YiYB _ en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)wide start a M(Yab _ _ _ D)Root Prefix(Base _ _(or_intror(conj eq_refl eq_refl)))ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia) (ex_intro _ _(ex_intro _ _(conj Prefix Cell)))_ x y hp len rv At(ex_intro _ key(conj Address Query))Code Len Small Range Exec Cut(conj(conj Tables(proj2 Reg))Links)).
refine(Yijk _ en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide a(path_mapped _ _ _ _ M Root)Base Geo Names J Room _ _ Prefix Hi Cell _).
exact(Yijs input ctxt s0 k lower _ en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide D U P Nib Sponge Bl Arr Floor Base KeyEnd Geo Names J Origin Root Room _ _ a Prefix Cell Hi ltac:(lia)Order).
Qed.
End Qcdq.
Module Qcdr.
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
Import Qbsc Qbgj QbjB Qt4 Qat QZ QT Qcw Qaa Qao QaG QQ QJ Qab QcWu QcWq Q7d QMX QEP QN Qar Qa3 Ql9 Qae Qbs Qcu QcQM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Import QbjB QbRE QZ QT Qaa Qao QaG QQ Qxw QJ QaW QEP QcF Qar Ql9 Qae Qbs Qcu.
Import Q7t QcWz Qcdq Qb0 QcQM.
Lemma Yijx(start en mid last:T)child message result lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):mapped en ->YE en child ->YH child ->Y3p en child ->Yaw en ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->YbB en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->Yku bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower Yrx ->Yku bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower(history_setter_heap bs arr tx msg fence first) ->Yku bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower(Yijv start bs) ->evaluate(Qcw.finish_body,en)=(result,last) ->lower<=clock last ->returned_deposit en en mid child message -> (exists target,Yj en message 32=panSem.Word target/\ w2n child+280<=w2n(message+n2w 32)%w/\Yh9 en bs tx msg fence first target) ->Yaw mid/\ (forall world,Ya5 start world ->forall a,w2n world<=w2n a ->w2n a+8<=w2n bs ->memory mid a=memory en a) /\ (forall b len,owns b len ->w2n arr+128<=w2n b ->w2n b+len<=w2n tx ->forall a,YA b len a ->memory mid a=memory en a) /\ (forall a,w2n child+280<=w2n a ->memory mid a=memory en a).
Proof.
intros M A Fr(fp&top&Fp&Sp&Le&Top)Links Owned Room Reg Publish Upper LowKeep Run Time Ret(target&Read&Above0&Held).
pose proof(proj1 Reg)as R.
pose proof R as(hp&os&fs&ws0&H&Al&Cap&_).
destruct(Yh6y en en mid child message hp Fr M A H Cap Ret)as(c&x&y&rv&len&key&At&Debit&Mc&Mx&Fee&Size&Small&Code&Len&Addr&Cell&Bound&Heap&Gl&High&Body&Back).
pose proof(YZq en c x child _ _ Fr Fee Heap)as Step.
destruct(YgpL en c x child _ Fee Gl High)as(Safe&W).
assert(Ax:YE x child)by(unfold YE;rewrite(proj2 Safe)by(cbn;tauto);exact A).
destruct Back as(MG&D&B).
assert(Msg:w2n child+280<=w2n(message+n2w 32)%w ->Yj x message 32=Yj en message 32).
{ intro Above;unfold Yj;apply W.
- pose proof(proj1 Fr);lia.
- intros i I Eq;apply(f_equal w2n)in Eq.
destruct Fr as(_&Roof&_);assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
cbn in I;rewrite(Yo child i)in Eq by lia;lia. }
assert(Tgt:YYz bs tx msg fence first x).
{ rewrite(Msg Above0),Read in Cell;injection Cell as ->.
destruct(Yi00 en bs tx msg fence first key Held)as(wide&Tables&Query).
exists key,wide;split;[exact Addr|split;[|exact Query]].
destruct Step as[Ptr Hp Align Fit BG TG Dom Byte Older].
exact(YF7 en x bs tx msg fence first _ _ wide Tables Ptr Hp Align Fit BG TG Dom Byte Older). }
assert(Rx:YbB x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ refine(Yhp en x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M Reg Owned Room Step _ _);rewrite Gl,(proj1 Fee),FLOOKUP_UPDATE;reflexivity. }
pose proof(YaP _ _ _ _ At)as Clock;rewrite Run,Body in Clock;cbn[snd]in Clock.
pose proof(Yut en x bs tx msg fence first owns _ _ R Step Links)as Lx.
destruct(LowKeep x y hp len rv At Tgt Code Len Small Bound Body ltac:(lia)(conj Rx Lx))as(Ly&_&Low).
destruct(Upper x y hp len rv At Tgt Code Len Small Bound Body ltac:(lia)(conj Rx Lx))as(_&Above).
pose proof R as(h0&_&_&_&H0&_&_&BT&TF&FM&MF&FH&_).
unfold Yn in H,H0;rewrite H in H0;injection H0 as<-.
split;[exact(YIh y mid MG D B Ly)|].
split.
- intros world Space a Lo Hi;rewrite(f_equal fst MG:memory mid=memory y), (Low world Space a Lo Hi).
exact(table_older_words _ _ _ _ Step a ltac:(lia)).
- split.
+intros b k O Early End a Fit;rewrite(f_equal fst MG:memory mid=memory y), (Above owns(proj1 Rx)b k a O Early Fit).
unfold YA in Fit;exact(table_older_words _ _ _ _ Step a ltac:(lia)).
+intros a AboveChild.
pose proof(proj1 Fr)as Base.
assert(Order:Y3p x a).
{ exists fp,top;split;[rewrite(proj2 Safe)by(cbn;tauto);exact Fp|].
split;[rewrite(proj2 Safe)by(cbn;tauto);exact Sp|lia]. }
pose proof(Publish x y hp len rv At Tgt Code Len Small Bound Body ltac:(lia)(conj Rx Lx)a ltac:(lia)Order)as(_&Keep).
rewrite(f_equal fst MG:memory mid=memory y),Keep.
apply W;[lia|].
intros i I Eq;apply(f_equal w2n)in Eq.
destruct Fr as(_&Roof&_);assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
cbn in I;rewrite(Yo child i)in Eq by lia;lia.
Qed.
End Qcdr.
Module Qcds.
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
Import Qbsc Qbgj Qt4 Qat QZ QT Qjk Qcw Qaa Qao QaG QQ QJ Qab QcWu QcWq Q7d QN Qa3 Ql9 Qae Qbs Qcu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Import QbRE QZ QT Qaa Qao QaG QQ QJ QcF Ql9 Qae Qbs Qcu.
Import Q7t QcWz Qcdq.
Import Qcdr QcQb Qk9 QcXA QbmO QcC QxR Qgz QhU QbW ProtectedGlobal Qag Qjk Qew.
Lemma returned_merge_inputs(start en sn mid last:T)parent child message result lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):mapped en ->YE en child ->YH child ->Y3p en child ->Yaw en ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->YbB en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->Yku bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower Yrx ->Yku bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower(history_setter_heap bs arr tx msg fence first) ->Yku bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower(Yijv start bs) ->evaluate(Qcw.finish_body,en)=(result,last) ->lower<=clock last ->returned_deposit en en mid child message -> (exists target,Yj en message 32=panSem.Word target/\ w2n child+280<=w2n(message+n2w 32)%w/\Yh9 en bs tx msg fence first target) ->Yl sn=Yl en ->evaluate(YcA,sn)=(None,mid) ->process_cache_exit start en bs arr tx msg fence first packet ->Yfv dir(w2n arr+128) (w2n tx)owns en -> (forall t:T,(forall a,w2n child+280<=w2n a ->memory t a=memory en a) -> (forall w q,Yaz t w q ->Yaz en w q) ->forall previous,Y1P msg t[(parent,previous)]) -> (forall previous,Y1P msg mid[(parent,previous)]) /\ Yaw mid/\Yfv dir(w2n arr+128) (w2n tx)owns mid.
Proof.
intros M A Fr Order Links Owned Room Reg Publish Upper LowKeep Run Time Ret Target Eq Exec Exit Read Gap.
destruct(Yijx start en mid last child message result lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns M A Fr Order Links Owned Room Reg Publish Upper LowKeep Run Time Ret Target)as(Caller&Below&Band&High).
assert(Ms:mapped sn)by(change(mapped(Yl sn));now rewrite Eq).
assert(Gl:globals sn=globals en)by exact(f_equal(@globals _ _)Eq).
split.
- refine(Gap mid High _).
intros other row Curr.
destruct Exit as(w&item&region&bytes&_&_&_&_&Space&Place&Cache&_).
pose proof Cache as(_&_&_&_&_&Key& (_&Slot) &_&RoomW&_).
pose proof Curr as(_&_&_&_&_&Key0&_).
pose proof(Yap _ _(proj1 ws_pointer_after_init)(YcA,sn)(proj1 Ms)eq_refl _ _ Exec)as Ws.
change(FLOOKUP(globals mid)(strlit "ws")=FLOOKUP(globals sn)(strlit "ws"))in Ws.
rewrite Ws,Gl,Key in Key0;injection Key0 as<-.
assert(Same:item=row).
{ apply(descriptor_same en mid w item row Cache Curr).
destruct Place as(lo&hi&Min&tab&_&_&_&_&EqTab&Limit&_).
unfold Yj in Slot;rewrite EqTab in Slot;injection Slot as ->.
assert(Keep:forall b i,w2n w<=w2n b ->w2n b+i+8<=w2n bs ->Yj mid b i=Yj en b i).
{ intros b i L U;unfold Yj;apply(Below w Space);rewrite Yo by(pose proof(w2n_lt bs);lia);lia. }
intros[Bad|(i&I&Bad)];apply Bad;apply Keep;try cbn in I;lia. }
subst row;exact Cache.
- split;[exact Caller|].
destruct(YiIh en sn mid M Eq Exec)as(Dom&Grow).
destruct(evaluate_invariants _ _ _ _ Exec)as(_&_&Byte&_).
refine(YN2 dir tx(w2n arr+128)owns en mid M Read _ Dom(eq_trans Byte(f_equal(@be _ _)Eq))_ _ Band).
+intros h H;destruct(proj1 Reg)as(h0&_&_&_&P&_&Max&_).
unfold Yn in H,P;rewrite H in P;injection P as<-.
destruct(Grow(w2n h)(ex_intro _ h(conj H(conj(N.le_refl _)Max))))as(top&Ptr&G&_).
exists top;auto.
+rewrite<-Gl;refine(Yap(strlit "bal_accounts")YhK _(YcA,sn)(proj1 Ms)_ _ _ Exec);vm_compute;reflexivity.
+rewrite<-Gl;refine(Yap(Yaf false)YhK _(YcA,sn)(proj1 Ms)_ _ _ Exec);vm_compute;reflexivity.
Qed.
End Qcds.
Module Qcdt.
Import QcdJ Q6U QcWh Qk9 QcXB QcXJ QbRQ Qbj QMI QcdR QfR Qcu QcdM QcdG Qdw Qat QaC QcdN Qb1 QcK Qbr Qa5 Qaq.
Import Q2i SiteTracker QcSI.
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
Import QaC QfR Qt4 Qat QZ Qdw Qjk Qcw FrameIterationWork Qa5 QaR QQ QaI Qac QJ Qab QcWl Qk9 QlO Qoi QcKI QiH QhE QcQf Qgw Qgz QcF QN Qcu.
Import QcX2 Qao Qbs QaG QT QcWz.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.
Import Qsc Qs2.
Local Opaque guestAst.
Import QcdQ QcdP Qwg.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcdV Q7t Qcda QcWk Qgz Qat QaC Qay Qcdc QcWl Qcdd Qcde Qbgj Qcds Qcdq QxR QcC.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qwg.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Lemma child_rows_at_entry en child rec parent prev result last:evaluate(Qcw.finish_body,en)=(result,last) ->lower+1<=clock last ->Yfv dir(w2n arr+128) (w2n tx)owns en ->YbV bs tx log bo arr floor ->YiX7 bs pl rows n bo arr tx log buf dir msg fence first en -> (forall b len,owns b len ->88<=w2n b/\24<=len) ->YFf en child rec parent prev ->Yi07 en bs tx msg fence first ->Y3p en child ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->YbB en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->Yku bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower Yrx -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n(YD bs)+59<=w2n tx ->Yaw en ->Ybi en child msg ->YiXQ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower -> (forall t:S,(forall a,w2n child+280<=w2n a ->memory t a=memory en a) -> (forall w q,Yaz t w q ->Yaz en w q) ->forall previous,Y1P msg t[(parent,previous)]) ->process_cache_exit start en bs arr tx msg fence first packet ->Yku bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower(history_setter_heap bs arr tx msg fence first) ->Yku bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower(Yijv start bs) -> (forall site x args ls,lreach Qcw.finish_body en site x ->YN site(strlit "state_restore")args ->replay_data bo arr pl rows n bs msg tx log buf dir fence first(set_locals ls(dec_clock x))) ->ordinary_rows_with start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns(fun _=>True)en.
Proof.
intros Body Time Covered Bounds Seed Sizes Facts Frames Order Owned Room Reg Publish Cover KeyGap Links Child Packed Through Exit Heap LowKeep Replay site f args x body ls rt r z Allow Lex Here Enter call Eval End Cut Kind Diff.
destruct(bool_decide(f=strlit "rollback_child_access"))eqn:Roll.
{ apply bool_decide_spec in Roll;subst f.
intros Changed Live.
pose proof Facts as(_&_&_&_&_&_&_&_&_&M&Active&_).
pose proof(Yaa _ _ _ _ Lex)as Path.
pose proof(path_mapped _ _ _ _ M Path)as X.
pose proof(Qbj.reached_byte_order _ _ _ _ Path)as Byte.
assert(Site:Yfv dir(w2n arr+128) (w2n tx)owns x/\Ybi x child msg).
{ destruct(Yg6u en x site args Lex Here)as[Arm|(ds&_&Mem&_&Keys& -> &_)].
2:{ exact(conj(YiYf dir tx _ owns en ds M X Byte Mem Keys Covered) (Yoq en ds child msg Mem Child)). }
pose proof(YiYz en x site args child Active Lex Here Arm)as Fail.
destruct(Yg6v en x site args Lex Here Arm)as(sn&mid&ds&v&At&Eq&Ch&Run&_&Mem&_&Keys& -> &_).
assert(Failed:Yj mid child 160<>panSem.Word(n2w 0)).
{ unfold Yj;rewrite<-Mem;exact Fail. }
assert(After:Yfv dir(w2n arr+128) (w2n tx)owns mid/\Ybi mid child msg).
{ destruct(decide(FLOOKUP(locals sn)(strlit "kind")=Some(ValWord(n2w 2))))as[K|Other].
2:{ assert(Same:mid=sn).
{ destruct(FLOOKUP(locals sn)(strlit "kind"))as[value|]eqn:Kind0.
- exact(YfPm sn mid value Kind0 ltac:(congruence)Run).
- rewrite(proj1 Q6U.creation_shape),evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Kind0 in Run;discriminate. }
subst mid;exact(conj(Yow _ _ _ _ en sn Eq Covered) (Yoq en sn child msg(f_equal memory Eq)Child)). }
destruct(classic(Yj sn child 160=panSem.Word(n2w 0)))as[Zero|Dirty].
- exact(YijY en sn mid last child rec parent prev result lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Facts Frames Order Bounds Links Child Seed Owned Room Reg Covered Publish Body ltac:(lia)At Eq K Zero(eq_trans Ch Active)Run Failed).
- pose proof Facts as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fr&_).
exact(proj2(YijS en sn mid child bs pl rows n bo arr tx log buf dir msg fence first floor owns M Bounds Links Child Fr Seed Sizes Covered Eq K(eq_trans Ch Active)Dirty Run)). }
destruct After as(C&L).
split;[|exact(Yoq mid _ child msg Mem L)].
assert(Sn:mapped sn)by(change(mapped(Yl sn));now rewrite Eq).
refine(YiYf dir tx _ owns mid _(YI _ _ _ _ Run Sn)X _ Mem Keys C).
rewrite Byte,(QMI.evaluated_byte_order _ _ _ _ Run).
exact(f_equal(@be _ _)(eq_sym Eq)). }
split;[exact(Yow _ _ _ _ x call eq_refl(proj1 Site))|].
intros kid A;unfold YE in A;rewrite Active in A;injection A as<-.
exact(proj2 Site). }
destruct(bool_decide(f=strlit "incorporate_child_on_success"))eqn:Merge.
{ apply bool_decide_spec in Merge;intros e Act Fr Pop Live.
pose proof(Through en(fun _ _=>eq_refl) (fun _ _ L=>L))as EntryGap.
subst f;pose proof Facts as(_&_&_&_&_&_&_&_&_&M&Active&Cur&_&ReadParent&_).
assert(Prefix:forall sn mid,lreach Qcw.finish_body en YcA sn ->Yl sn=Yl en ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(YcA,sn)=(None,mid) ->memory x=memory mid -> (forall kid,FLOOKUP(globals en)(strlit "ev")=Some(ValWord kid) ->Yj mid kid 160=panSem.Word(n2w 0)) -> (forall previous,Y1P msg mid[(parent,previous)]) /\ Yaw mid/\Yfv dir(w2n arr+128) (w2n tx)owns mid).
{ intros sn mid Path Eq Ch Run Mem Clean.
destruct(decide(FLOOKUP(locals sn)(strlit "kind")=Some(ValWord(n2w 2))))as[K|Other].
2:{ assert(Same:mid=sn).
{ destruct(FLOOKUP(locals sn)(strlit "kind"))as[value|]eqn:Kind0.
- exact(YfPm sn mid value Kind0 ltac:(congruence)Run).
- rewrite(proj1 Q6U.creation_shape),evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Kind0 in Run;discriminate. }
subst mid;split;[|exact(conj(Ycb en sn Eq Links)(Yow _ _ _ _ en sn Eq Covered))].
intro prev0;change(Y1P msg(Yl sn) [(parent,prev0)]);rewrite Eq;apply EntryGap. }
destruct(Yijj en sn mid child rec parent prev bs pl rows n bo arr tx log buf dir floor msg fence first owns Facts Frames Bounds Links Child Seed(proj1 Reg)Sizes Covered Path Eq K(eq_trans Ch Active)Run(Clean child Active))as(message&Ret&Target).
pose proof Facts as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fc&_).
exact(returned_merge_inputs start en sn mid last parent child message result lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns M Active Fc Order Links Owned Room Reg Publish Heap LowKeep Body ltac:(lia)Ret Target Eq Run Exit Covered Through). }
pose proof(Yiji en x site args rec parent msg M Cur ReadParent EntryGap Lex Here(fun sn mid Path Eq Ch Run Mem Cl=>proj1(Prefix sn mid Path Eq Ch Run Mem Cl))e Act)as Gap.
destruct(Yijh dir tx(w2n arr+128)owns en x site args M Covered Links Lex Here(fun sn mid Path Eq Ch Run Mem Cl=>proj2(Prefix sn mid Path Eq Ch Run Mem Cl)))as(Caller&Reads).
exact(ordinary_success bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns start en x z child rec parent prev site args body ls rt r Facts Cover KeyGap Lex Here Enter Eval End(conj(proj1 Live)(Ycb x call eq_refl Caller)) (Yow _ _ _ _ x call eq_refl Reads)e Act(fun _=>Packed site args x body ls rt r z Lex Here Enter Eval End Cut(conj(proj1 Live)(Ycb x call eq_refl Caller))e Act Fr Pop)Gap(proj1(proj2 Live)) (proj2(proj2 Live))). }
destruct(bool_decide(f=strlit "state_restore"))eqn:Undo.
{ apply bool_decide_spec in Undo;subst f;intros _ _;exact(Replay site x args ls Lex Here). }
destruct Frames as(ev&slot&p&Ev&Slot&_&_&_&Record).
intros _ _ _ _;split;[|exact(conj Links I)].
intros kid k A K;unfold YE in A,Ev;rewrite Ev in A;injection A as<-.
rewrite Slot in K;injection K as<-;exact Record.
Qed.
End Driver.
End Qcdt.
Module Qcdu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qa2 Qbd QaP Qao Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qfd QfK Qac QeR Qbm Qaj QkO.
Local Opaque Yi guestAst evaluate dispatcher.
Import ProtectedGlobal.
Example checked_stack_ws:forallb(preserves_key(strlit "ws")7)Y5c=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yijy {F} stmt(s t:state 64 F)fuel r:Yel(effect_function YcP fuel)stmt=true ->mapped s ->evaluate(stmt,s)=(r,t) ->YaZ r ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws").
Proof.
intros Static M Run Flow.
set(P:=fun x:state 64 F=>FLOOKUP(globals x)(strlit "ws")=FLOOKUP(globals s)(strlit "ws")).
assert(Transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq D B K;unfold P;rewrite(f_equal snd Eq:globals y=globals x);exact K. }
refine(Yu9 stmt s P Transport _(YpQ stmt s P Transport YcP _ M fuel)M stmt Static s r t(reached_root _ _)eq_refl Run Flow).
intros site f args Check Here x p ls rt o z Visit Kx Enter Body Good.
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
exact(eq_trans(YbL(strlit "ws")7 f((proj1(forallb_forall _ _))checked_stack_ws f(YCi f Check))vs p ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body)Kx).
Qed.
End Qcdu.
Module Qcdv.
Import QaL QhU.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QeR Qjr QXJ QbI5 QPE QbI0 Qat QfK QU Qoo Qaw Qan Qao QcT Qah Qql QaU Qbm QsP QdN QQ QbO QbF Qfd Qac Qai Qcp QJ Qab Qca1 QY QN QG QKH.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import QlO Qk9 QcZi QcF Qcu Qar Qcdu QcdL Qcdo QcbB Qwg Qccj Qag.
Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Variable initial:S.
Let bytes:=w2n stop-w2n packet.
Let G:=Qwg.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns initial.
Let Active:=fun s:S=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\ Yaw s/\Yfv dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>(Active s/\Ya6 s ev rec) /\G s.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Lemma cache_frame s t:Yl t=Yl s ->Ready s ->Ready t.
Proof.
intros Same(A&C);split.
- exact(account_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec s t Same A).
- exact(live_child_frame initial bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s t Same C).
Qed.
Lemma cache_stack stmt s t fuel r:Yel(effect_function YcP fuel)stmt=true ->mapped s ->YH ev ->evaluate(stmt,s)=(r,t) ->YaZ r ->Ready s ->Ready t.
Proof.
intros Static M Fr Run Flow(Init&C);split.
- exact(Yij1 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room stmt s t fuel r Static M Fr Run Flow Init).
- destruct(Yt1 stmt s t ev rec fuel r Static M Fr(proj2 Init)Run Flow)as(St&Keys&W).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
pose proof(proj1(proj1 C))as(hp&os&fs&wm&Ptr&_).
refine(ordinary_keep initial bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room s t hp M Ptr D B(Yijy stmt s t fuel r Static M Run Flow)_ C).
split;[intros i I;apply Keys;apply in_or_app;now right|exact W].
Qed.
Lemma cache_operand s t:mapped s ->YlP s t ->Ya6 t ev rec ->Ready s ->Ready t.
Proof.
intros M Op St(R&C);split.
- exact(account_operand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room s t M Op St R).
- destruct Op as(K&D&B&W).
pose proof(proj1(proj1 C))as(hp&os&fs&wm&Ptr&_).
refine(ordinary_keep initial bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room s t hp M Ptr D B _ _ C).
+now rewrite K.
+split;[intros;now rewrite K|exact W].
Qed.
Theorem cache_account_tail input ctxt s0 k fb T chg(ext:bool)h t r lower root stack tail l(builder:Qat.builder_region)a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[] (panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")] (panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")] (panLang.Seq chg(panLang.Seq YxW(panLang.DecCall(if ext then strlit "code" else strlit "a")(YR7 ext)(Yxw ext)[panLang.Var Local(strlit "addr")]T))))) ->Yel(effect_function YcP 3)T=true -> (Yel(effect_function YcP 2)chg=true/\ keeps_local(strlit "addr")chg=true/\keeps_local(strlit "c")chg=true) ->reached QG.entry_call start fb h ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Ready h ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t -> (forall en z v aa ak,reached fb h(YB8 ext)en ->reached QG.entry_call start(YB8 ext)en ->lower<=clock z ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en ->Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(YB8 ext,en)=(Some(panSem.Return v),z) ->Ready en ->Ready z) ->Ready t.
Proof.
intros D start Shape Ct Ch Root BsR TxR MsgR Init Bh Sponge U P Run Good Low Code.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaM _ _ _ N)as((Fr&_&_) &_).
rewrite Shape in Root,Run,Code.
pose proof Run as Run0.
assert(Lf:YaZ r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(Yfe4 _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)as[(Final& (_&Done) &_)|(u1&l1&_&S1&M1&B1& (_&Keep1) &_&_&R1&F1)];[exact(cache_operand h t Ms Done(proj1(proj1(proj2(proj2 Final))))Init)|apply(cache_frame l1 t F1)].
pose proof(cache_operand h u1 Ms Keep1(proj1(proj1(proj2(proj2 B1))))Init)as Rows1.
destruct(Yfe7 _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2& (_&Keep2) &_&A2&_&R2&F2);apply(cache_frame l2 l1 F2).
pose proof(cache_operand u1 u2 M1 Keep2(proj1(proj1(proj2(proj2 B2))))Rows1)as Rows2.
destruct(Yfe5 _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)as[(Final& (_&Done) &_)|(u3&l3&c&S3&M3&B3& (_&Keep3) &_&Loc3&R3&F3)];[exact(cache_operand u2 l2 M2 Done(proj1(proj1(proj2(proj2 Final))))Rows2)|apply(cache_frame l3 l2 F3)].
pose proof(cache_operand u2 u3 M2 Keep3(proj1(proj1(proj2(proj2 B3))))Rows2)as Rows3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YlA _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(cache_stack chg u3 l3 2 _ Cc M3 Fr E Lf Rows3). }
pose proof(cache_stack chg u3 u4 2 _ Cc M3 Fr E Logic.I Rows3)as Rows4.
pose proof(Yt5 u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(YrG chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ytd chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeJ _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeJ _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlA _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YWj u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YxW u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya7 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YKg start u4 lower(strlit "c")M0(Yab _ _ _ D)U P WarmSite ltac:(lia))as Arena.
destruct(YM6 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")Arena M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&_&Keep5&aa&ak&B5).
assert(Rows5:Ready u5).
{ pose proof(Yiey bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns u4 u5 h root stack ev rec tail l builder a b c(strlit "c")M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 BsR TxR MsgR(proj1(proj1 Rows4)))as Post.
split;[exact(conj Post(proj1(proj1(proj2(proj2 B5)))))|].
pose proof(YifU u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as Keep.
destruct(proj2 Rows4)as(Reg&Cold&Cache).
split;[exact(proj1 Post)|].
destruct(evaluate_invariants _ _ _ _ E5)as(Dom&_&Byte&_).
refine(cache_after_reserved_writes initial u4 u5 bs pl rows n bo arr tx log buf msg fence first packet Dom Byte(Yap _ _(proj1 ws_pointer_after_init)(YxW,u4)(proj1 M4)eq_refl _ _ E5) (fun more R=>proj1(Keep more R)) (fun more R p len x O _=>proj2(Keep more R)p len x O)_ Cold Cache).
intros world _(Front&_)addr Lo Hi.
assert(Base:Yam u4 bs pl rows n bo arr tx log builder msg fence first)by exact(proj1(proj2 LF4)).
refine(proj2(Keep _ Base)(n2w 88)(w2n bs+80-88)addr _ _).
- left;left;right;right;right;right;right;auto.
- unfold YA;change(w2n(n2w 88:word 64))with 88.
change(2701132496<=w2n world)in Front;lia. }
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yit _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(Yxw ext)=Some([(strlit "addr",One)],(YB8 ext,YR7 ext)))by(destruct ext;vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:Ypr(Yxw ext)=true)by(destruct ext;vm_compute;reflexivity).
exact(Yin(Yxw ext)Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(cache_frame last l3 Ft).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Ygr h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
pose proof(QY.reached_trans _ _ _ _ _ _ Root In)as Site.
pose proof(Code en z v aa ak In Site ltac:(lia)Ben Kaddr Body(cache_frame u5 en eq_refl Rows5))as HZ.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
exact(cache_stack T u6 last 3 r Ct(path_mapped _ _ _ _ Ms Next)Fr Tail Lf(cache_frame z u6 eq_refl HZ)).
Qed.
End Account.
End Qcdv.
Module Qcdw.
Import Qaf Qar Qb3p Qg5 Qhu.
Import HostMemory.
Import Qb94 QZ QcZr QcZt Qx1.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qb3q QaC Qat QT QU Qb4E QbS Qan Qah QQ Qac Qai QJ Qyr QcSC Q7y QcF QjA QY QaQ QN QG Qbs Qd2 Qcu.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Local Opaque evaluate Yi guestAst.
Import QcGt QcGu.
Section ReadLinks.
Variable deploy:prog 64.
Theorem Yijz(Choice:YWF deploy)input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)en mid val key(watch:word 64->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->YgM start deploy en ->reached QG.entry_call start deploy en ->evaluate(deploy,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Ya en(strlit "addr")key -> (forall(call:state 64 HostMemory.HostMemory)dst,YZ call bs tx msg fence first owns ->Yaw call -> (Yj call tx 8=Word dst \/Yj call bs 72=Word dst) ->Yf1T call dst key) -> (forall a,watch a ->w2n YG<=w2n a/\Ybc start a) -> (forall a,watch a ->exists b len,owns b len/\YA b len a) -> (forall a,watch a ->w2n a+8<=w2n packet) ->YbB en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->Yaw en ->YbB mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yaw mid/\ (forall a,watch a ->memory mid a=memory en a).
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Key Resolve Bounds Cover Before Init Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Included;left;left;left;right;right;right;right;right;auto).
refine((fun result=>conj(proj1(proj2 result))(conj(proj1 result)(proj2(proj2 result))))(YifA en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch Room(Included _ _(or_intror(conj eq_refl eq_refl)))Before deploy ltac:(destruct Choice as[->|[->| ->]];[exact deployable_body_checked|exact nonce_getter_checked|exact ProofBatch0118.QcGu.pre_getter_checked])Yaw mid val _ _ _ Me Run Time _ Init Links)).
- intros s t h top Reg Frame _ Q.
pose proof(proj1 Reg)as(h0&os&fs&ws0&Ptr&_&_&_&_&Fm&Ff&Fh&_).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as E;injection E as ->.
destruct Frame as[H T A S B G Dom Byte Keep].
exact(Yf1J s t bs tx msg fence first h top owns h 0(proj1 Reg)H T(proj1 S)ltac:(lia) (or_intror eq_refl)B G Dom Byte(fun a Bound _=>Keep a Bound)Q).
- intros site f args x body ls rt r z ->Site Args Enter call Body Flow Cut Reg Q.
destruct(YifD deploy Choice en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key Me Included Key Resolve site args x body ls rt r z Site Args Enter Body Flow Cut Reg Q)as(L&R&Kept).
split;[exact L|split;[exact R|]].
intros a A;destruct(Cover a A)as(b&len&O&Fit);exact(Kept b len a O Fit).
- intros child x z v Kind At Ev Cut Reg Q.
destruct(Y2F input ctxt s0 k _ en child x pl D Origin At Nib)as(nib&Bound&Gap).
exact(YiLj child input ctxt s0 k x z lower bs tx msg fence first nib v owns Kind Prefix D(reached_trans _ _ _ _ _ _ Root At)Bound ltac:(lia)U P(proj1 Reg)Ev Cut Q).
- intros child x z v Kind At Ev Cut Reg.
destruct(Y2F input ctxt s0 k _ en child x pl D Origin At Nib)as(nib&Bound&Gap).
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(YJ _ _(proj1 M)_ _ To)as C.
split.
+exact(account_witness_mode false child input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns Kind Prefix D To Bound ltac:(lia)ltac:(lia)ltac:(lia)U P Reg Ev Cut).
+destruct(proj1 Reg)as(h&old&fresh&warm&Ptr&Align&Max&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
intros a W;destruct(Bounds a W)as(L&Order).
destruct(Y2F input ctxt s0 k _ en child x a D Origin At Order)as(nib2&Key2&Gap2).
rewrite Bound in Key2;injection Key2 as<-.
destruct(Cover a W)as(b&size&O& (Lo&Hi));pose proof(Fits _ _ O)as Fit.
pose proof(Fits packet(w2n stop-w2n packet)ltac:(apply Included;right;auto)).
destruct Kind as[->| ->].
*apply(YkD x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
*apply(YEA x z a v C);[|exact Ev].
apply(YEQ input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia)Bound);try assumption;lia.
Qed.
End ReadLinks.
End Qcdw.
Module Qcdx.
Import Qcdf Qcas.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaC Qat QbS Qan Qai QJ Qx1 QN QG Qay Qd2 QcX2 QcF Qar QU Qb3 QT Qcu.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Local Opaque evaluate Yi guestAst.
Import QcdM Qwg Qb0 Qab.
Import finite_map.
Import HostMemory.
Import Qcdw Qcdi Q1G QcZv QdU QeY.
Theorem Yik0 input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)en mid val key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->YgM start(Yh guestFn_get_account)en ->reached QG.entry_call start(Yh guestFn_get_account)en ->evaluate((Yh guestFn_get_account),en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Ya en(strlit "addr")key ->w2n(YD bs)+59<=w2n tx ->Ycv bs tx msg fence first en key ->YbB en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->Yaw en ->YbB mid bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yaw mid/\ (forall world,Ya5 start world ->forall a,w2n world<=w2n a ->w2n a+8<=w2n bs ->memory mid a=memory en a).
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Arg Gap Query Reg Links.
set(watch:=fun a:word 64=>exists world,Ya5 start world/\w2n world<=w2n a/\w2n a+8<=w2n bs).
assert(Bounds:forall a,watch a ->w2n YG<=w2n a/\Ybc start a).
{ intros a(world& (Front&_&_&nib&K&Bound) &Lo&Hi).
split;[lia|intros q Q;rewrite K in Q;injection Q as<-;lia]. }
assert(Cover:forall a,watch a ->exists b len,owns b len/\YA b len a).
{ intros a(world& (Front&_) &Lo&Hi).
exists(n2w 88),(w2n bs+80-88);split;[apply Included;left;left;left;right;right;right;right;right;auto|].
unfold YA;change(w2n(n2w 88:word 64))with 88.
change(2701132496<=w2n world)in Front;lia. }
assert(Before:forall a,watch a ->w2n a+8<=w2n packet).
{ intros a(world&_&_&Hi).
destruct(proj1 Reg)as(h&o&f&w&_&_&_&B&T&F&_);lia. }
destruct Query as[Sep|Created].
- destruct(Yijz _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key watch D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Arg(fun call dst R L Slot=>YifG call bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first dst key(Yet call bs tx msg fence first _ owns R(fun p len H=>Included p len(or_introl H)))L Gap Slot Sep)Bounds Cover Before Reg Links)as(R&L&Keep).
split;[exact R|split;[exact L|intros world W a Lo Hi;apply Keep;exists world;auto]].
- destruct(YifI input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Arg Created Reg Links)as(R&L).
split;[exact R|split;[exact L|]].
destruct Created as(Al&_&X&RX&Address).
set(wide:=fun p len=>owns p len \/X p len).
pose proof(YiM en bs tx msg fence first owns X(proj1 Reg)RX)as Both.
pose proof(YifH en bs tx msg fence first key wide Both(or_intror Address)Al)as Held.
assert(C:forall a,watch a ->exists b len,wide b len/\YA b len a).
{ intros a W;destruct(Cover a W)as(b&l&O&Fit);exists b,l;exact(conj(or_introl O)Fit). }
intros world W a Lo Hi.
refine(proj2(Yijn _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en mid val watch D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room(fun p l Q=>or_introl(Included p l Q)) (ex_intro _ key(conj Arg Held))Bounds C(conj Both(proj2 Reg)))a _).
exists world;auto.
Qed.
End Qcdx.
Module Qcdy.
Import Qaf Qcdx Qcdf Qcas QhU.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaC Qat QbS Qan Qai QJ Qx1 QN QG Qay Qd2 QcX2 QcF QU Qb3 QT Qcu.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Local Opaque evaluate Yi guestAst.
Import Qcdo QcdM Qwg QhU Qag Qab.
Import finite_map.
Import HostMemory.
Import QdU QeY Qgy Q4w.
Theorem ordinary_getter_cache input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop)en mid val key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->YgM start(Yh guestFn_get_account)en ->reached QG.entry_call start(Yh guestFn_get_account)en ->evaluate((Yh guestFn_get_account),en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Ya en(strlit "addr")key ->w2n(YD bs)+59<=w2n tx ->w2n bs<=w2n arr+128 ->Ycv bs tx msg fence first en key ->Yd2 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->let G:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in Yaw en ->G en ->Yaw mid/\G mid.
Proof.
intros D start U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Arg Gap Base Query Ix G Links(Reg&Cold&Cache).
destruct(Yik0 input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room Included Arg Gap Query Reg Links)as(R&L&Low).
split;[exact L|split;[exact R|]].
assert(Frame:Ycc en mid bs tx msg fence first).
{ intros more T.
set(wide:=fun p l=>owns p l \/more p l).
pose proof(YiM en bs tx msg fence first owns more(proj1 Reg)T)as Both.
destruct(Yik0 input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide en mid val key D U P Nib Sponge Pl Floor Arr Origin Root Run Time Room(fun p l Q=>or_introl(Included p l Q))Arg Gap Query(conj Both(proj2 Reg))Links)as(Rw&_).
exact(Yet mid bs tx msg fence first more wide(proj1 Rw)(fun p l H=>or_intror H)). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(YJ _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Root)as M.
refine(cache_after_reserved_writes start en mid bs pl rows n bo arr tx log buf msg fence first packet Dom Byte(Yap _ _(proj1 ws_pointer_after_init)(Yh guestFn_get_account,en)M eq_refl _ _ Run)Frame _(fun world _=>Low world)Cold Cache).
intros more T b len a O H(Lo&Hi).
pose proof(Yw7 bs tx msg fence first en key Query(proj2(proj2 Ix)))as Read.
refine(history_getter_tracked input ctxt s0 k en mid val lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Root U P Run Time ltac:(lia)key Read Arg Ix more T a _).
split;[lia|exists b,len;exact(conj O(conj Lo Hi))].
Qed.
End Qcdy.
Module Qcdz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQ Qab Qac QT QJ Qp8 Qay Qeg.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qat QaC Qhl Qar Qau Qa0 QZ Qa7 QaT QbS QbA QaP.
Import lemmas.
Import Qb7Q QauW Qat Qez.
Import alignment.
Import QcZg Qca4 QcZk Qdw QcF Qcu Qgf.
Section Lookup.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:YbV bs tx log bo arr floor.
Theorem Yik1(s t:state 64 F)rv:let key:=YD bs in mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->w2n key+64<=w2n arr+128 ->G s ->evaluate(body,s)=(Some(panSem.Return rv),t) ->G t/\ forall p len a,owns p len ->YA p len a -> (w2n a+8<=w2n bs \/w2n arr+128<=w2n a) ->memory t a=memory s a.
Proof.
intros key M Sk Early Inv Run.
assert(Sub:forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len)by(intros;apply Cover;now left).
assert(Frame:forall u v:state 64 F,mapped u ->G u ->memory v=memory u ->globals v=globals u ->memaddrs v=memaddrs u ->be v=be u ->G v).
{ intros u v Mu T Mem Gl D B;refine(Yieu u v bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes Mu Gl D B _ Sub Early Bounds T);intros;now rewrite Mem. }
assert(Fit:w2n key+52<=dimword 64)by(destruct Bounds as(_&_&_&E&_);pose proof(w2n_lt tx);lia).
destruct(YeB1 s t key rv M Sk Fit Run)as[(Same&Dom&Byte)|(u&mid&At&K&Gl&D&B&Write&Mark&Final&Dom&Byte)].
- split;[exact(Frame s t M Inv(f_equal fst Same)(f_equal snd Same)Dom Byte)|].
intros;now rewrite(f_equal fst Same:memory t=memory s).
- pose proof(Yieu s u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes M Gl D B Write Sub Early Bounds Inv)as Iu.
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(proj1(proj1 Iu))as(h&os&fs&warm&_&_&_&_&_&_&_&_&_&Ts&_&Rows&_).
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybo u tx _ _ spec Rows Member)as(xs&q&ys&Eq&Slot&Width&Str).
destruct(YlX u mid 40 "k" tx(Yq q)key(proj1 Mu)Ts Slot K Mark)as(en&fin&r&Tab&Key&Val&Entry&Ev&Exit).
pose proof(Yui bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns u en Entry Iu)as Ie.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mu).
assert(Bound:Yj en tx(record_offset spec)=Word(Yq q)).
{ change(Yj(Yl en)tx 40=Word(Yq q));rewrite Entry;exact(proj2 Slot). }
pose proof(Yif0 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover Room en Ie)as Query.
destruct(YifV en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(Yq q)key(n2w 1)r owns spec Cover Me(proj1 Ie)(proj2 Ie)Member ltac:(cbn;tauto)Bound Query Tab Key Val Ev)as(Done&Keep).
pose proof(Yui bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns fin mid Exit Done)as End.
assert(Mid:mapped mid).
{ destruct(evaluate_invariants _ _ _ _ Mark)as(Domain&_&_&_&_&_&Code&_);split;[rewrite Code;exact(proj1 Mu)|rewrite Domain;exact(proj2 Mu)]. }
split;[exact(Frame mid t Mid End(f_equal fst Final)(f_equal snd Final)Dom Byte)|].
intros p len a O Cell Outside.
rewrite(f_equal fst Final:memory t=memory mid),(f_equal memory Exit:memory mid=memory fin), (Keep p len a O Cell),(f_equal memory Entry:memory en=memory u).
pose proof(proj1(proj1 Inv))as(hp&os0&fs0&wm&Ptr&_&Max&BT&TF&FM&MF&Fh&_).
pose proof(YlJ bs ltac:(lia))as Above.
apply Write;unfold key in*;lia.
Qed.
End Lookup.
End Qcdz.
Module Qce0.
Import Qcdf Qcas QhU.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaC Qat Qdw QbS QQ QJ QN Qay QcX2 QcF QaQ Qar Qb3 QT Qcu.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Local Opaque evaluate Yi guestAst.
Import Qcdo QcdM Qwg QhU Qag Qab.
Import finite_map.
Import HostMemory.
Import QdU QeY.
Import Qcdz.
Theorem ordinary_get_code_cache(start en mid:state 64 HostMemory.HostMemory)val bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):mapped en ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord(YD bs)) ->w2n(YD bs)+64<=w2n arr+128 ->YbV bs tx log bo arr floor ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->evaluate(Yh guestFn_get_code,en)=(Some(panSem.Return val),mid) ->let G:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in Yaw en ->G en ->Yaw mid/\G mid.
Proof.
intros M Sk Early Bounds Room Included Run G Links(Reg&Cold&Cache).
destruct(Yik1 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Included Room Bounds en mid val M Sk Early(conj Reg Links)Run)as((R&L) &Low).
split;[exact L|split;[exact R|]].
assert(Both:forall more,YZ en bs tx msg fence first more ->YZ mid bs tx msg fence first more/\ forall b len a,more b len ->YA b len a ->w2n arr+128<=w2n a ->memory mid a=memory en a).
{ intros more T.
set(wide:=fun p l=>owns p l \/more p l).
pose proof(YiM en bs tx msg fence first owns more(proj1 Reg)T)as All.
destruct(Yik1 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide(fun p l Q=>or_introl(Included p l Q))Room Bounds en mid val M Sk Early(conj(conj All(proj2 Reg))Links)Run)as((Rw&_) &Keep).
split;[exact(Yet mid bs tx msg fence first more wide(proj1 Rw)(fun p l H=>or_intror H))|].
intros b len a O C H;exact(Keep b len a(or_intror O)C(or_intror H)). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(cache_after_reserved_writes start en mid bs pl rows n bo arr tx log buf msg fence first packet Dom Byte(Yap _ _(proj1 ws_pointer_after_init)(Yh guestFn_get_code,en) (proj1 M)eq_refl _ _ Run) (fun more T=>proj1(Both more T))_ _ Cold Cache).
- intros more T b len a O Hi C;exact(proj2(Both more T)b len a O C(N.le_trans _ _ _ Hi(proj1 C))).
- intros world _(Front&_)a Lo Hi.
refine(Low(n2w 88)(w2n bs+80-88)a _ _(or_introl Hi)).
+apply Included;left;left;left;right;right;right;right;right;auto.
+unfold YA;change(w2n(n2w 88:word 64))with 88.
change(2701132496<=w2n world)in Front;lia.
Qed.
End Qce0.
Module Qce1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr Qat QT QU QbI3 Qan Qah QQ QbO Qac Qai QJ Qab QY QN QG Qay Qak Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qca5 QcZk Qdw QcF Qcu Qx1 QbS QaC Qd2 Qcdy Qce0 Qwg QcbB QfR QTX QeY.
Section Lookup.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:YbV bs tx log bo arr floor.
Theorem ordinary_external_cache input ctxt s0 k ex ef v lower target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgM start(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n(YD bs)+64<=w2n arr+128 ->Ya ex(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->let Live:=fun x=>Yaw x/\Qwg.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start x in Live ex ->Live ef.
Proof.
intros D start(out&Init&Path)U P Time Nib Sp Pl Early Addr Hi Fit Run Live Gex.
assert(Move:forall s t,Yl t=Yl s ->Live s ->Live t).
{ intros s t E(L&C);exact(conj(Ycb s t E L) (live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s t E C)). }
pose proof(QY.reached_trans _ _ _ _ _ _ Init Path)as At.
pose proof Bounds as(BL&LB&BA&AT&AF).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yh guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q&Sh).
rewrite Sh in At,Run,Path.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(Yit _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Move ex en eq_refl Gex)as Gen.
pose proof(Yvx en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(Yet en bs tx msg fence first _ owns(proj1(proj1(proj2 Gen))) (fun p l Q=>Cover p l(or_introl Q))) (proj1 Gen)ltac:(lia))as Ix.
pose proof(ordinary_getter_cache input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en z v1 target D U P Nib Sp Pl ltac:(lia)ltac:(lia) (ex_intro _ out(conj Init(QY.reached_trans _ _ _ _ _ _ Path In))) (QY.reached_trans _ _ _ _ _ _ At In)Body ltac:(lia)Room Cover eq_refl ltac:(lia)ltac:(lia) (or_introl(or_intror(conj Hi Fit)))Ix(proj1 Gen)(proj2 Gen))as Gz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(Move last1 ef Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yit _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(exists[(strlit "code_hash",One);(strlit "addr",One)];vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
pose proof(Move z en2 eq_refl Gz)as Ge2.
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YPj input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof(proj1(proj1(proj2 Ge2)))as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(ordinary_get_code_cache start en2 z2 v2 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Me2 Sk Early Bounds Room Cover Body2(proj1 Ge2) (proj2 Ge2))as G2.
apply(Move last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
assert(Final:Yl last2=Yl u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _<-;reflexivity. }
apply(Move u2 last2 Final).
exact(Move z2 u2 eq_refl G2).
Qed.
End Lookup.
End Qce1.
Module Qce2.
Import Qcp.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QeR Qjr QbI5 QYV Qbaa QbI0 QrA Qat QfK QZ QU Qaw QcT QbI Qah Qql QaU Qbm QsP QdN QQ QbO QbF Qfd Qac Qai QJ Qab Qca1 Qbl QY QN QG Qas.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qccj QlO Qk9 QcZi QcF Qcu Qar Qcdv QcdL Qcdo Qwg Qag QaL QhU Qca1.
Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Variable initial:S.
Let bytes:=w2n stop-w2n packet.
Let G:=Qwg.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns initial.
Let Active:=fun s:S=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\ Yaw s/\Yfv dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>(Active s/\Ya6 s ev rec) /\G s.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Theorem ordinary_copy_charge input ctxt s0 k q h t r lower root stack tail l(builder:builder_region)a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(copy_prefix q)h ->Yad h ev ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Ready h ->evaluate(copy_prefix q,h)=(r,t) ->Yah r ->lower<=clock t ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\Ready t \/YAU(copy_prefix q)h ev(strlit "warm_after_charge") /\ (exists u last aa ak,reached(copy_prefix q)h q u/\mapped u/\Yad u ev/\Y7 u/\ Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\Ready u/\ Ya u(strlit "addr")(ev+n2w 240)%w/\evaluate(q,u)=(r,last) /\Yl t=Yl last).
Proof.
intros D start Root Buf Bh U P BsR TxR MsgR Init Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
assert(Lf:YaZ r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
destruct(YgU4 h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)as[(Done& (K&H) &_)|(u3&l3&c&S3&M3&Buf3&B3& (K3&H3) &A3&C3&R3&F3)].
{ left;exact(conj Done(cache_operand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room h t Ms H(proj1(proj1(proj2(proj2 Done))))Init)). }
pose proof(cache_operand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room h u3 Ms H3(proj1(proj1(proj2(proj2 B3))))Init)as W3.
assert(Ch:Yel(effect_function YcP 2)Yfj=true/\ keeps_local(strlit "addr")Yfj=true/\keeps_local(strlit "acc")Yfj=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YlA _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ left;split.
2:{ exact(cache_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec l3 t F3(cache_stack bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room Yfj u3 l3 2 _ Cc M3 Fr E Lf W3)). }
apply(Ygr h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(YP0 h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Yfj 2 _ Cc M3 B3 E Lf). }
pose proof(cache_stack bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room Yfj u3 u4 2 _ Cc M3 Fr E Logic.I W3)as W4.
pose proof(Yt5 u3 u4 h root stack ev rec tail l bs tx msg fence first Yfj 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(YrG Yfj u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ytd Yfj u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeJ _(Yfj,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "acc")c)by(unfold Ya in*;rewrite(YeJ _(Yfj,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlA _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(Yfer u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YGm u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya7 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YKg start u4 lower(strlit "acc")M0(Yab _ _ _ D)U P WarmSite ltac:(lia))as Arena.
destruct(YM6 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")Arena M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&High5&Keep5&aa&ak&B5).
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
pose proof(proj2(Ys7 Yfj u3 u4 ev rec 2 None Cc M3 Fr(conj(proj1 LF3)Buf3)E Logic.I))as Buf4.
right;split.
{ destruct(Ydi u4 u5 None _ _ E5)as(p&ls&rt&rv&z&Entry&Body&Eq&_).
exists YGm,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yj;rewrite<-(f_equal(@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
exists u5,l3,aa,ak;split;[exact S5|split;[exact M5|split;[exact(Keep5 Buf4)|split;[exact Arena5|split;[exact B5|]]]]].
split;[|exact(conj A5(conj R5 F3))].
{ pose proof(Yiey bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns u4 u5 h root stack ev rec tail l builder a b c(strlit "acc")M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 BsR TxR MsgR(proj1(proj1 W4)))as Post.
split;[exact(conj Post(proj1(proj1(proj2(proj2 B5)))))|].
pose proof(YifU u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as Keep.
destruct(proj2 W4)as(Reg&Cold&Cache).
split;[exact(proj1 Post)|].
destruct(evaluate_invariants _ _ _ _ E5)as(Dom&_&Byte&_).
refine(cache_after_reserved_writes initial u4 u5 bs pl rows n bo arr tx log buf msg fence first packet Dom Byte(Yap _ _(proj1 ws_pointer_after_init)(YGm,u4)(proj1 M4)eq_refl _ _ E5) (fun more R=>proj1(Keep more R)) (fun more R p len x O _=>proj2(Keep more R)p len x O)_ Cold Cache).
intros world _(Front&_)addr Lo Hi.
assert(Base:Yam u4 bs pl rows n bo arr tx log builder msg fence first)by exact(proj1(proj2 LF4)).
refine(proj2(Keep _ Base)(n2w 88)(w2n bs+80-88)addr _ _).
- left;left;right;right;right;right;right;auto.
- unfold YA;change(w2n(n2w 88:word 64))with 88.
change(2701132496<=w2n world)in Front;lia. }
Qed.
End Account.
End Qce2.
Module Qce3.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr QT QmF QiP QbI QzK QfJ QQ QbF Qir QJ QN Qds QG Qas.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qccj Qcp Qew QbW QlO Qk9 QcZi QcF Qcu QrL Qcdv QcdL Qcdo Qwg Qag QhU.
Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Variable initial:S.
Let bytes:=w2n stop-w2n packet.
Let G:=Qwg.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns initial.
Let Active:=fun s:S=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\ Yaw s/\Yfv dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>(Active s/\Ya6 s ev rec) /\G s.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Lemma ordinary_copy_expand(start x t o:S)root stack tail l(builder:Qat.builder_region)a b args ls rt rv:let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in panSem.code start=Yi ->reached QG.entry_call start site x ->mapped x ->Ycj o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yad x ev ->Y7 x ->QJ.entry_call x(strlit "extend_memory")args Ydb ls rt ->evaluate(Ydb,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->Ready x ->Ready t.
Proof.
intros site Cs Root M(N& (Xx&Res&Ox) & (_&Links) &Handles)Bf Ba Enter Body.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydb u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(Ysz start u Cs Hit)as(amount&Arg&Small).
destruct(Yqm u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&_&_&Keys&Hz&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
assert(K:forall k,List.In k YmO ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)by(intros k I;apply Keys;cbn in I|-*;tauto).
assert(All:forall key,List.In key Yi7 ->FLOOKUP(globals t)key=FLOOKUP(globals x)key).
{ intros key I;apply in_app_or in I as[A|[<-|[<-|[]]]].
- exact(K key A).
- refine(Yap(strlit "bal_accounts")YhK _(Ydb,u)(proj1 M)_ _ _ Body);vm_compute;reflexivity.
- refine(Yap(Yaf false)YhK _(Ydb,u)(proj1 M)_ _ _ Body);vm_compute;reflexivity.
}
intros(W&C);split.
2:{ pose proof(proj1(proj1 C))as(hp&os&fs&wm&Ptr&_).
refine(ordinary_keep initial bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room x t hp M Ptr Dom Be(Yap _ _(proj1 ws_pointer_after_init)(Ydb,u)(proj1 M)eq_refl _ _ Body)_ C).
split;[exact All|exact Low]. }
exact(Yij0 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room x t M Dom Be All Low(proj1 Sz)W).
Qed.
End Account.
End Qce3.
Module Qce4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QeR Qjr QYV Q8K QbWS QqN QrA QfK QZ QT QmF QbIC Qaa QbI QaU QfJ Qbm QsP QQ QbF Qfd Qac Qaq QJ QbD Qaj QN QkG QG QdY Qak.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import HostMemory.
Import Qccj Qcp SiteTracker Qdu QbD.
Import QlO Qk9 QcZi QcF Qcu Qcdv QcdL Qcdo Qwg.
Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Variable initial:S.
Let bytes:=w2n stop-w2n packet.
Let CacheLive:=Qwg.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns initial.
Let Active:=fun s:S=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\ Yaw s/\Yfv dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>(Active s/\Ya6 s ev rec) /\CacheLive s.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Context(h:S)(root:word 64)(stack:list(word 64))(tail:list(word 64*word 64))(l:word 64).
Hypothesis Nest:nested_frames root stack((ev,rec)::tail).
Definition copy_end_ready(x:S):=rj_inv h ev rec tail l bs tx msg fence first x/\Yad x ev/\Ready x.
Lemma ordinary_buffer_end(x z:S)args p ls rt r:mapped x ->copy_end_ready x ->copy_span x ev args ->QJ.entry_call x(strlit "buffer_read")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->copy_end_ready z.
Proof.
intros Mx(J&Buf&Cell)Span En Body Flow;pose proof(proj1 Mx)as Cy.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(Yk2 _(YkB 6)(Yh guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(YfNZ x z args p ls rt rv ev Cy En Span Buf Body)as(G&W).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
pose proof Buf as(fp&Fp&Base&Len&Cap).
destruct(Yfo x ev rec(proj1(proj1 J)))as(sp&Top&_&Bound).
destruct(proj1(proj1(proj1 J)))as(_&_&_&base&ht&cap&fp0&top&_&_&_&_&_&_&_&T&Fp0&_&Le&_).
rewrite T in Top;injection Top as<-;rewrite Fp0 in Fp;injection Fp as<-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
pose proof(Yfeu x z h root stack ev rec tail l bs tx msg fence first Nest J G D B Low High)as Jz.
split;[exact Jz|split].
- refine(Yjm x z ev _ _ Buf).
+now rewrite G.
+intros i I;unfold Yj;apply High;unfold Ynv in I.
pose proof Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- exact(cache_operand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room x z Mx(conj G(conj D(conj B Low))) (proj1(proj1(proj1 Jz)))Cell).
Qed.
Lemma ordinary_copy_end(x z:S)r:mapped x ->copy_end_ready x -> (forall site args u,reached copy_guard x site u ->YN site(strlit "buffer_read")args ->Yad u ev ->copy_span u ev args) ->evaluate(YAw,x)=(r,z) ->Yah r ->copy_end_ready z.
Proof.
intros M B Span Run Good.
assert(Lf:YaZ r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=copy_end_ready).
assert(Move:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E D H(I&Fp&K);pose proof(YVP h s t root stack ev rec tail l bs tx msg fence first Nest E D H I)as It;exact(conj(YVP h s t root stack ev rec tail l bs tx msg fence first Nest E D H I) (conj(Yed s t ev E Fp)(cache_operand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room s t Ms(conj(f_equal snd E)(conj D(conj H(fun a _=>f_equal(fun mem=>mem a) (f_equal fst E:memory t=memory s))))) (proj1(proj1(proj1 It)))K))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:Yel Allow copy_guard=true)by(vm_compute;reflexivity).
set(Lift:=fun y:S=>exists u,mapped u/\P u/\Yx y=Yx u/\memaddrs y=memaddrs u/\be y=be u).
assert(Shift:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->Lift u ->Lift v).
{ intros u v E D B0(w&Mw&Pw&Ew&Dw&Bw);exists w;rewrite E,D,B0;auto. }
assert(Extract:forall u,Lift u ->P u).
{ intros u(w&Mw&Pw&Ew&Dw&Bw);exact(Move w u Mw Ew Dw Bw Pw). }
assert(Calls:forall site f args,Allow f=true ->YN site f args ->YcQ copy_guard x Lift site f args).
{ intros site f args A Here u p ls rt o y At L Entry Body Flow.
destruct(Extract u L)as(I&Fp&K).
unfold Allow in A;apply bool_decide_spec in A;subst f.
pose proof(path_mapped _ _ _ _ M At)as Mu.
exists y;split;[exact(YI _ _ _ _ Body Mu)|split;[|auto]].
exact(ordinary_buffer_end u y args p ls rt o Mu(conj I(conj Fp K))(Span site args u At Here Fp)Entry Body Flow). }
assert(Guard:forall r t,P x ->evaluate(copy_guard,x)=(r,t) ->YaZ r ->P t).
{ intros o t Px E Flow;apply Extract.
exact(Yu9 copy_guard x Lift Shift Allow Calls M copy_guard Check x o t(reached_root _ _)(ex_intro _ x(conj M(conj Px(conj eq_refl(conj eq_refl eq_refl)))))E Flow). }
destruct(YlA _ x x z copy_guard copy_pc r(reached_root _ _)Run)as[(o&E& ->)|(y&E&S&R)].
- exact(Guard _ _ B E Lf).
- destruct(Guard _ _ B E Logic.I)as(I&Buf&K).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ M S)as My.
assert(CheckPC:Yel(effect_function YcP 3)copy_pc=true)by(vm_compute;reflexivity).
split;[exact(Yt5 y z h root stack ev rec tail l bs tx msg fence first copy_pc 3 r CheckPC My Nest I R Lf)|].
split;[exact(proj2(Ys7 copy_pc y z ev rec 3 r CheckPC My Fr(conj(proj1(proj1(proj1 I)))Buf)R Lf))|].
exact(cache_stack bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns initial ev rec Owned Room copy_pc y z 3 r CheckPC My Fr R Lf K).
Qed.
End Account.
End Qce4.
Module Qce5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qjr QYV QbIB QbT1 QbT6 QbT7 Q8K QbYp Qat QZ QT QU QkL Qoo QiP QWe Qan Qaa QbI Qah QaU QfJ Qkt Q1l QQ QbO Qa9 QbF Qac Qai Qaq QJ Qaj Qbl QY QN QG QdY Qay Qak Qas Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qcck Qccl Qccm Qcp Qat Qccn QWe Qdw Qa9 Qay Qx1 Qaj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr Qat QU QkL Qoo Qan Qaa Qao Qah QaU QQ QbO QbF Qac Qai Qcp QJ Qab QY QN QG Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import QlO Qk9 QcZi QcF Qcu.
Import QaC QbS Qd2 QjA Qan Qah QT Qcco Qccj Qcdv Qce1 Qwg Qce2 Qce3 Qce4.
Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\ Yaw s/\Yfv dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s/\Ya6 s ev rec.
Theorem ordinary_copy_handler input ctxt s0 k lower h root stack tail l aa ak fb z0 r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbV bs tx log bo arr floor ->Yal bs tx ->w2n(YD bs)+64<=w2n arr+128 ->YgM start fb h ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->fb=Yh guestFn_op_extcodecopy ->Yem h ->Yad h ev ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak h ->evaluate(fb,h)=(r,z0) ->Yah r ->lower<=clock z0 ->let G:=Qwg.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in(Ready h/\G h) ->Ready z0/\G z0.
Proof.
intros D start U P Nib Sp Pl Bounds Order Early(out&Init&Path)Room Sub ->Copy Buf Bh Run Good Low G Rh.
pose proof(QY.reached_trans _ _ _ _ _ _ Init Path)as Root.
set(fb:=Yh guestFn_op_extcodecopy)in*.
set(builder:=BuilderKeyBuffer buf)in*.
assert(Sponge:w2n YG<=w2n bs)by lia.
assert(Own:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
assert(B:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(T:owns tx 72)by(apply Sub;left;left;right;auto).
assert(Fn:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
pose proof Bh as(N&_).
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
destruct(ordinary_copy_charge bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec Own Room input ctxt s0 k Yun h z0 r lower root stack tail l builder aa ak D Root Buf Bh U P B T Fn Rh Run Good Low)as[Done|(Warm&x&last&a1&b1&S&M&Bf&Ba&Bx&WatchX&Addr&Rx&F)].
{ exact(proj2 Done). }
unfold Yun in S,Rx.
destruct(YlA _ h x last _ _ r S Rx)as[(o&E& ->)|(u5&E&S5&R5)].
{ exfalso;exact(YgCw x last o M E Good). }
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached QG.entry_call start YAx x).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(Ydi x u5 None _ _ E)as(p&ls0&rt0&rv&y&Ent&Eval&Frame&Names).
pose proof Ent as(vs0&_&L0&_).
assert(Fn0:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydb,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
pose proof(ordinary_copy_expand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec Own Room start x y h root stack tail l builder a1 b1 _ ls0 rt0 rv C Hit M Bx Bf Ba Ent Eval WatchX)as WatchY.
destruct(Y41 start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv C Hit M Bx Bf Ba Ent Eval)as(By&Bfy&Bay).
pose proof(Ygr h y u5 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:Y7 u5)by(unfold Y7,YaH in*;rewrite(f_equal(@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(Yed y u5 ev(f_equal(@Yx _)Frame)Bfy)as Buf5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)S5)as M5.
destruct(Yit _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(FnCode:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),FnCode in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&fin&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:Ypr(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(Yin(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ygr h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_&_&_& (RM&CodeCache&Idx) &_).
pose proof(reached_trans _ _ _ _ _ _ Root In)as CodeSite.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run Body)as Ct.
pose proof(proj1(proj2 Ben))as Jen.
pose proof(YfeK input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w D CodeSite U P ltac:(lia)Sponge N Jen RM CodeCache Idx Order Kaddr Hi Fit Body)as Jz.
pose proof(YgQt input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w D CodeSite U P ltac:(lia)Sponge N Jen RM CodeCache Idx Order Kaddr Hi Fit Body)as HighZ.
assert(Q:qbb h ev rec en)by exact(conj(conj(proj1(proj1 Jen))(proj2(proj2 Jen)))Buf5).
destruct(Yi34 input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D CodeSite U P ltac:(lia)Sponge Fr Gap Q RM Idx Order Kaddr(or_introl(conj Hi Fit))Body)as((_&Bz) &_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
assert(Code:YAU fb h ev(strlit "ext_code_of")).
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(Yh guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yj;apply HighZ.
rewrite Yo by(change(dimword 64)with 18446744073709551616;intuition lia);lia. }
pose proof(cache_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec y en Frame WatchY)as WatchEn.
assert(O:YgM start(Yh guestFn_ext_code_of)en).
{ exists out;exact(conj Init(reached_trans _ _ _ _ _ _ Path In)). }
pose proof(Yij7 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec input ctxt s0 k lower h root stack tail l a1 b1 en z v D U P Nib Sp Pl Bounds Order Early O Room Sub CodeSite ltac:(lia)Ben Kaddr Body(proj1 WatchEn))as ReadyZ.
pose proof(ordinary_external_cache bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Sub Room Bounds input ctxt s0 k en z v lower _ D O U P ltac:(lia)Nib Sp Pl Early Kaddr Hi Fit Body(conj(proj1(proj2(proj1(proj1 WatchEn))))(proj2 WatchEn)))as Gz.
pose proof(conj ReadyZ(proj2 Gz))as WatchZ.
pose proof(path_mapped _ _ _ _ Ms Root)as Mh.
assert(Span:forall site args w,reached copy_guard u site w ->YN site(strlit "buffer_read")args ->Yad w ev ->copy_span w ev args).
{ intros site args w Here AtCall Bw.
exact(Y9l h ev rec Mh Fr Gap(proj1(proj1(proj1(proj2 Bh))))Buf Copy h eq_refl(YgDS h ev(proj1 Mh)Warm Code)u Next site args w Here AtCall Bw). }
destruct(ordinary_copy_end bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec Own Room h root stack tail l N u fin r(path_mapped _ _ _ _ Mh Next) (conj(YjV z u h root stack ev rec tail l bs tx msg fence first N eq_refl Jz)(conj Bz(cache_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec z u eq_refl WatchZ)))Span Tail Good)as(_&_&Field).
exact(cache_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec fin z0(eq_trans F Ft)Field).
Qed.
End Account.
End Qce5.
Module Qce6.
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
Import Q35 QT QU QfX QDr QaF Qao QaU QfJ QqW QcJn QQ Qbd QaA QJ Qab QgM QN QJV SiteTracker Qap QkI.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qag QQ QaI QaA Qab QlO QrL QcF QN Qap Qbs.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbr QaR Qa5 Qcp Qab Qao Qap QaA QhE.
Import HostMemory.
Import QcbB QxR Qwg QhU QQO.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcdL QbO.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qwg.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Local Abbreviation move:=(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns).
  Lemma ordinary_routed_cache(a out:S)ev rec op name body: (exists n,Yf6(n2w op)dispatcher=Some(n,Some(handler_leaf name))) ->FLOOKUP Yi name=Some([], (body,One)) ->eval a Yar=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec -> (forall h y r,reached Yz a body h ->Yl h=Yl a ->evaluate(body,h)=(r,y) ->Yah r ->lower<=clock y ->G h ->Ya6 y ev rec/\G y) ->evaluate(Yz,a)=(None,out) ->lower<=clock out ->G a ->G out.
Proof.
intros Route Lookup Fetch M Fe Gap Low Body Call Time Live.
set(en:=YaY a(n2w op)).
pose proof(Yix Yz a a out _(proj1 M)(reached_root _ _)Fetch Call)as Dispatch.
set(P:=fun x:S=>Ya6 x ev rec/\G x).
assert(Pcl:forall x y:S,Yl y=Yl x ->P x ->P y).
{ intros x y SF(St&R);split;[change(Ya6(Yl y)ev rec);now rewrite SF|exact(move x y SF R)]. }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->P z).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YAG Yz a en z op _ _ ret Route Lookup(proj1 M)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval Logic.I(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ Visit Call Eval))(move a h Eq Live))).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YAF Yz a en z op _ _ exn Route Lookup(proj1 M)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval eq_refl(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ Visit Call Eval))(move a h Eq Live))).
}
destruct(YaD YF Yz a)as(k&W).
destruct(YgS a out _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(move z(set_locals(locals a)z)eq_refl(proj2(Act z _ Run Logic.I))).
- destruct(Act z _ Run eq_refl)as((Ez&Cz&Bz&Sz) &Rz).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yh5 caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(Yup entry u ev rec err v Mz Bz Ez Fe Cz Low Gap Arg Exec)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
pose proof(proj1(proj1 Rz))as(hp&os&fs&warm&Ptr&_).
apply(move u out End).
refine(ordinary_keep start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room entry u hp Mz Ptr Dom Byte _ _(move z entry eq_refl Rz)).
+exact(Yap _ _(proj1 ws_pointer_after_init) (Yh guestFn_frame_exception,entry) (proj1 Mz)eq_refl _ _ Exec).
+split;[exact Keys|intros p Bound;apply Words;lia].
Qed.
End Driver.
End Qce6.
Module Qce7.
Import QfR QT.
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
Import QdU Q6E QFk QbZ Qan Qao QSf QFv Qah Qgy QfJ QQ QbO Qbd Qac QyU QT5 Q0p Qai QJ QSI QTt QY QN QkG Q15 QG Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qx1 QaC QbS Qat QcF Qcu Qd2 QcZk QlO QrL QKH Qay QaU Qdw Qab QbZ.
Import Qcdu QcdL Qcdy Qwg QcbB.
Section Self.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:S=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Theorem ordinary_selfbalance_handler input ctxt s0 k lower(h t:S)ev rec r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YgM start(Yh guestFn_op_selfbalance)h ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbV bs tx log bo arr floor ->w2n(YD bs)+59<=w2n tx ->YaB h ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yd2 h bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first h ev ->let CacheLive:=Qwg.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in(Yaw h/\CacheLive h) ->evaluate(Yh guestFn_op_selfbalance,h)=(r,t) ->Yah r ->lower<=clock t ->YaB t ev rec/\(Yaw t/\CacheLive t).
Proof.
intros D start builder U P(out&Init&Path)Nib SpongePl Pl(BL&LB&BA&AT&AF)GapKey St Fr Gap Ix T CacheLive Rh Body Good Low.
pose proof(reached_trans _ _ _ _ _ _ Init Path)as Root.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as Mh.
assert(Sponge:w2n YG<=w2n bs)by lia.
assert(Own:owns packet bytes)by(apply Cover;right;auto).
destruct T as(cm&target&Ptr&Name&Key&Lim).
assert(Range:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Lim as[->|L];[left|now right].
pose proof(proj1 Ix)as(hp&_&_&_&_&_&Cap&_&_&_&Fit&CapEnd&_).
change(w2n Yy)with scratchStart in Cap;lia. }
refine(Ygl5 _ h h t ev cm target r(fun x=>YaB x ev rec/\(Yaw x/\CacheLive x)) (reached_root _ _)Mh Fr Range Ptr Name(fun x Q=>proj1(proj1(proj1 Q)))_ _ _(conj St Rh)Body Good).
- intros x y Eq(Stx&Rx);split.
+change(YaB(Yl y)ev rec);now rewrite Eq.
+split.
*exact(QfR.Ycb x y Eq(proj1 Rx)).
*exact(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns x y Eq(proj2 Rx)).
- intros stmt x y o fuel Check Mx(Stx&Rx)Step Flow.
destruct(Yt1 stmt x y ev rec fuel o Check Mx Fr(proj1 Stx)Step Flow)as(_&Keys&W).
destruct(evaluate_invariants _ _ _ _ Step)as(Dom&_&Bt&_).
split.
+assert(L:w2n(n2w 0:word 64)+8<=scratchStart)by(vm_compute;discriminate).
destruct(YWl x ev rec _ Fr Gap Stx L)as(Clear&_&Cell).
exact(proj1(Y3V stmt x y ev rec fuel o _ _ Check Mx Fr Gap Clear Cell Step Flow)).
+pose proof(proj1(proj1(proj2 Rx)))as(hp&os&fs&wm&H&_&Max&_).
assert(K:forall i,List.In i Yi7 ->FLOOKUP(globals y)i=FLOOKUP(globals x)i).
{ intros i I;apply Keys;apply in_or_app;now right. }
split.
*refine(proj2(Yi0K bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x y hp Mx Own Room Dom Bt H K _(conj(proj1(proj2 Rx))(proj1 Rx)))).
intros p Bound;apply W;exact(N.le_trans _ _ _ Bound Max).
*refine(ordinary_keep start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Own Room x y hp Mx H Dom Bt(Yijy stmt x y fuel o Check Mx Step Flow)_(proj2 Rx)).
split;[exact K|exact W].
- intros en z v Site(mid&Fee&Eq)Arg Q Get.
pose proof(YiAe h mid en ev Mh(proj1(proj1 St))Fr Fee Eq)as Outer.
pose proof Outer as(Dom&B&Keys&Words).
pose proof(proj1(proj1 St))as A;pose proof(proj1(proj1(proj1 Q)))as Ae.
pose proof(YFy ev bs pl rows n bo arr tx log builder msg fence first h en(conj A Ix)Keys(eq_trans Ae(eq_sym A))Dom B(fun q H=>Words q(or_introl H)))as EnIx.
pose proof EnIx as(_&Live&_&Reads).
pose proof(proj2(YCY h en ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer))as Pass.
pose proof(Yw7 bs tx msg fence first en target(Ymg bs tx msg fence first h en target Pass Key)Reads)as Query.
assert(Phase:YHl true en tx target).
{ destruct Query as[[L|H]|[R _]].
- left;right;exact(Yi3Y en bs pl rows n bo arr tx log builder msg fence first target Live Reads L).
- left;left;exact(conj(proj1 Reads)H).
- right;exact R. }
destruct(Yfo en ev rec(proj1 Q))as(sp&Sp&SpBound&Cap).
pose proof(Ya7 _ _ _ _ _ _ _ _ Site Body Get)as Time.
pose proof(reached_trans _ _ _ _ _ _ Root Site)as Hit.
pose proof(path_mapped _ _ _ _ Map Hit)as Men.
assert(High:forall x,w2n rec<=w2n x ->memory z x=memory en x)by(intros x X;exact(YJZ input ctxt s0 k en z v x sp lower bs pl rows n bo arr tx log builder msg fence first D Hit Live target Phase Arg Sp ltac:(lia)ltac:(lia)U P Get ltac:(lia))).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+exact(YtR en z _(proj1 Men)Get _(or_introl eq_refl)).
+exact(YtR en z _(proj1 Men)Get _(or_intror(or_introl eq_refl))).
+exact(YtR en z _(proj1 Men)Get _(or_intror(or_intror(or_introl eq_refl)))).
+exact(YtR en z _(proj1 Men)Get _(or_intror(or_intror(or_intror eq_refl)))).
+pose proof(YMm en z sp v Men Sp Get)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Sp]. }
pose proof(YKD en z ev rec Fr Gap Gk High(proj1 Q))as Stack.
split;[exact Stack|].
assert(O:YgM start(Yh guestFn_get_account)en).
{ exists out;exact(conj Init(reached_trans _ _ _ _ _ _ Path Site)). }
exact(ordinary_getter_cache input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en z v target D U P Nib SpongePl Pl ltac:(lia)ltac:(lia)O Hit Get ltac:(lia)Room Cover Arg GapKey ltac:(lia) (Ymg bs tx msg fence first h en target Pass Key) (proj2 EnIx) (proj1(proj2 Q))(proj2(proj2 Q))).
Qed.
End Self.
End Qce7.
Module Qce8.
Import Qce1 Qgf Qccn QWe Qdw Qa9 Qay Qx1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr Qat QU Qan Qaa Qao QaU QbO QbF Qai Qcp QJ Qab QY QN QG Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import QlO Qk9 QcZi QcF Qcu.
Import QaC QbS Qd2 QjA Qan QT Qcco Qccj QbT0 Qcdv Qcdy Qwg.
Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\ Yaw s/\Yfv dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s/\Ya6 s ev rec.
Theorem ordinary_balance_handler input ctxt s0 k lower h root stack tail l aa ak fb z r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbV bs tx log bo arr floor ->w2n(YD bs)+64<=w2n arr+128 ->YgM start fb h ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (fb=Yh guestFn_op_balance \/fb=Yh guestFn_op_extcodehash \/fb=Yh guestFn_op_extcodesize) ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak h ->evaluate(fb,h)=(r,z) ->Yah r ->lower<=clock z ->let Live:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in(Ready h/\Live h) ->Ready z/\ Live z.
Proof.
intros D start U P Nib Sponge Pl Bounds Early(out&Init&In)Room Sub Kind Bh Run Good Time Live Rh.
pose proof(QY.reached_trans _ _ _ _ _ _ Init In)as Visit.
assert(Own:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
assert(B:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(T:owns tx 72)by(apply Sub;left;left;right;auto).
assert(Fn:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
pose proof Bounds as(BL&LB&BA&AT&AF).
assert(Core:forall en t v a b,reached fb h(Yh guestFn_get_account)en ->reached QG.entry_call start(Yh guestFn_get_account)en ->lower<=clock t ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b en ->Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return v),t) -> (Ready en/\Live en) ->Ready t/\Live t).
{ intros en t v a b Site Root Low Inv Key Body(Re&Ce).
assert(Origin:YgM start(Yh guestFn_get_account)en)by exact(ex_intro _ out(conj Init(QY.reached_trans _ _ _ _ _ _ In Site))).
split.
- exact(Yij8 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec input ctxt s0 k lower h root stack tail l a b en t v D U P Nib Sponge Pl ltac:(lia)ltac:(lia)ltac:(lia)Origin Room Sub Root Low Inv Key Body Re).
- pose proof Inv as(N&Ien&_&Ix&_).
destruct(YaM _ _ _ N)as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(proj2(ordinary_getter_cache input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en t v _ D U P Nib Sponge Pl ltac:(lia)ltac:(lia)Origin Root Body Low Room Sub Key ltac:(lia)ltac:(lia) (or_introl(or_intror(conj Hi Fit)))Ix(proj1(proj2(proj1 Re)))Ce)). }
destruct Kind as[->|[->| ->]].
- exact(cache_account_tail bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec Own Room input ctxt s0 k _ YCb Ykl false h z r lower root stack tail l _ aa ak D op_balance_shape(proj1 account_tails_checked)Yzw Visit B T Fn Rh Bh ltac:(lia)U P Run Good Time Core).
- exact(cache_account_tail bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec Own Room input ctxt s0 k _ Qjr.hash_tail Ykl false h z r lower root stack tail l _ aa ak D op_extcodehash_shape(proj2 account_tails_checked)Yzw Visit B T Fn Rh Bh ltac:(lia)U P Run Good Time Core).
- refine(cache_account_tail bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ev rec Own Room input ctxt s0 k _ size_tail YBa true h z r lower root stack tail l _ aa ak D op_extcodesize_shape(proj1 size_checks) (proj2 size_checks)Visit B T Fn Rh Bh ltac:(lia)U P Run Good Time _).
intros en t v a b Site Root Low Inv Key Body(Re&Ce).
assert(Origin:YgM start(Yh guestFn_ext_code_of)en)by exact(ex_intro _ out(conj Init(QY.reached_trans _ _ _ _ _ _ In Site))).
pose proof(proj1(proj1 Ce))as(hp&os&fs&wm&Ptr&_&Max&BT&TF&FM&MF&Fh&_).
assert(Order:Yal bs tx)by(split;[apply YlJ|];lia).
split.
+exact(Yij7 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec input ctxt s0 k lower h root stack tail l a b en t v D U P Nib Sponge Pl Bounds Order Early Origin Room Sub Root Low Inv Key Body Re).
+pose proof Inv as(N&Ien&_&Ix&_).
destruct(YaM _ _ _ N)as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(proj2(ordinary_external_cache bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Sub Room Bounds input ctxt s0 k en t v lower _ D Origin U P Low Nib Sponge Pl Early Key Hi Fit Body(conj(proj1(proj2(proj1 Re)))Ce))).
Qed.
End Account.
End Qce8.
Module Qce9.
Import Qce5 BBCopy QbI Qgf Qa9.
Import QaG QfR QT.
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
Import QdU QFk Qfb Qan QaF Qao QfJ QQ QbO Qbd QyU Q0p Qai QJ QTt QY QN Q15 QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qx1 QaC QbS Qat QcF Qcu Qd2 QcZk QlO Qay Qdw Qab.
Import QcdL Qwg QcbB.
Import QcM QbF Qce6 Qce7 QJV.
Import Qjr Qce8 Qk9.
Definition ordinary_balance_entry(pre:S)bs pl rows n bo arr tx log buf dir msg fence first owns:=Yaw pre/\Yfv dir(w2n arr+128) (w2n tx)owns pre/\ exists root stack ev rec tail l aa ak,Ycj pre root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak pre.
Theorem ordinary_balance_dispatch input ctxt s0 k lower(pre a b:S)op bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YgM start Yz a ->mapped a ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbV bs tx log bo arr floor ->w2n(YD bs)+64<=w2n bo -> (forall p len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop p len ->owns p len) ->w2n msg+176<=w2n packet ->Yl a=Yl pre ->ordinary_balance_entry pre bs pl rows n bo arr tx log buf dir msg fence first owns ->YbX start pre ->(op=60 ->Yem a) -> (op=60 \/(op=49 \/op=63 \/op=59)) ->eval a Yar=Some(ValWord(n2w op)) ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->let G:=Qwg.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in G a ->G b.
Proof.
intros D start U P(out&Init&Reach)M Nib Sponge Pl Bounds Key Base Room Equal(Links&Covered&root&stack&ev&rec&tail&l&aa&ak&Inv)Bank Copy Byte Fetch Call Time G Ga.
pose proof Inv as(Nest& ( (X&_) &_) &_).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcS pre ev rec X)as Floor.
assert(Own:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(Simple:List.In op YB2)by(destruct Byte as[->|[->|[->| ->]]];cbn;tauto).
refine(ordinary_routed_cache start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Own Room a b ev rec op _ _(YGT op Simple)(YGS op Simple)Fetch M Fr Gap Floor _ Call Time Ga).
intros h y r At Frame Body Good Low Gh.
pose proof(eq_trans Frame Equal)as E.
pose proof(Ygr pre pre h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak E Inv)as(N& (Xh&Res&_) &Handles).
pose proof(Ycb pre h E Links)as L.
pose proof(Yow dir(w2n arr+128) (w2n tx)owns pre h E Covered)as C.
pose proof Bounds as(_&_&BA&_).
destruct Byte as[IsCopy|Byte].
{ subst op.
destruct Bank as(e&d&rest&rt&st& ((Act&_) &_) &_&_&_&_&Buf&_).
pose proof(proj1(proj1 X))as Act0;unfold YE in Act,Act0;rewrite Act0 in Act;injection Act as<-.
assert(Bf:Yad h ev)by(change(Yad(Yl h)ev);now rewrite E).
assert(Cp:Yem h).
{ intros child A;change(Yzc(memory(Yl h))child=true);rewrite Frame.
apply(Copy eq_refl);change(YE(Yl h)child)in A;now rewrite Frame in A. }
pose proof(proj1(proj1 Gh))as(hp&os&fs&wm&Ptr&_&Max&BT&TF&FM&MF&Fh&_).
pose proof Bounds as(_&_&_&AT&_).
assert(Order:Yal bs tx)by(split;[apply YlJ|];lia).
destruct(ordinary_copy_handler bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec input ctxt s0 k lower h root stack tail l aa ak _ y r D U P Nib Sponge Pl Bounds Order ltac:(lia) (ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Reach At)))Room Base eq_refl Cp Bf(conj N(conj(conj Xh(conj Res(fun _ _=>eq_refl)))Handles))Body Good Low(conj(conj(conj(proj1 Gh)(conj L C))(proj1(proj1 Xh)))Gh))as((_&Stack) &Post).
exact(conj Stack Post). }
assert(Kind:Yh(YuK op)=Yh guestFn_op_balance \/Yh(YuK op)=Yh guestFn_op_extcodehash \/Yh(YuK op)=Yh guestFn_op_extcodesize)by(destruct Byte as[->|[->| ->]];[left|right;left|right;right];reflexivity).
destruct(ordinary_balance_handler bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec input ctxt s0 k lower h root stack tail l aa ak _ y r D U P Nib Sponge Pl Bounds ltac:(lia) (ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Reach At)))Room Base Kind(conj N(conj(conj Xh(conj Res(fun _ _=>eq_refl)))Handles))Body Good Low(conj(conj(conj(proj1 Gh)(conj L C))(proj1(proj1 Xh)))Gh))as((_&Stack) &Post).
exact(conj Stack Post).
Qed.
End Qce9.
Module QceA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qa5 QaI QbF QJ Qab Qpg QN Qj1 Qk0 Qjp Qcu QdU QaQ.
Open Scope N_scope.
Import HostMemory.
Import Qce9 QaG QiH Qk9 QlL Qji QbR Qbr.
Local Opaque evaluate Yi guestAst.
  Lemma Yik2(start head pre:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf dir msg fence first owns(Live:state 64 HostMemory.HostMemory->Prop):Qbr.driver_prefix head pre ->Live pre ->YhO start head bs pl rows n bo arr tx log buf msg fence first Live pre ->Yjv head msg owns ->YZ pre bs tx msg fence first owns ->Yfv dir(w2n arr+128) (w2n tx)owns pre -> (Yaw pre/\forall ev,YE pre ev ->YcD bs tx msg fence first pre ev) /\ ordinary_balance_entry pre bs pl rows n bo arr tx log buf dir msg fence first owns.
Proof.
intros Prefix LiveHere(((ev&rec&tail&root&stack&X&Nest&Spill&_) &Keys) & (Full&Pack&Owned&_) &Targets&Journal)Query Rt Covered.
destruct(Journal Prefix LiveHere pre eq_refl)as(_&_&_&_& (e&r&aa&ak&_&_&_&Links) &Core&Caller&_).
pose proof Links as((EvA&CurA&_) &T&_).
pose proof(proj1 X)as(Ev&Cur&_).
unfold YE in EvA,Ev;rewrite Ev in EvA;injection EvA as<-.
rewrite Cur in CurA;injection CurA as<-.
assert(Chain:YaI pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
split.
- split;[exact Caller|].
intros child H;unfold YE in H;rewrite Ev in H;injection H as<-.
destruct(classic(YtK pre ev rec tail))as[Saved|Fresh].
+exact(YuJ pre bs tx msg fence first ev rec tail Chain Keys Saved).
+exact(YuT head pre bs tx msg fence first ev owns Query Rt(YuU head bs msg pre ev rec tail(proj1 Targets)Chain Fresh)).
- split;[exact Caller|split;[exact Covered|]].
destruct(proj2 Full ev rec tail Chain)as((l&Xi) &_).
pose proof(proj1(Yho start pre bs tx msg fence first Full Pack Owned))as AllRes.
exists root,stack,ev,rec,tail,l,aa,ak.
exact(conj Nest(conj(conj Xi(conj(proj2 AllRes ev rec tail Chain)(fun _ _=>eq_refl))) (conj Links(Yhc pre _ _ _ _ _ _ _ _ _ _ _ _ T Core)))).
Qed.
End QceA.
Module QceB.
Import QcVU Q6n Ql6 Qccf QdU Qccp.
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
Import QfR Qe5 Qat QaF FrameIterationWork Qa5 QaR QaI QbF Qji Qb9 QJ Qab Qccx QlO QiH QhE QcF QN Qau QG Qa3 Qcu.
Import BBCopy.
Import Qccz Ql6 QoW QdU Qjp Qj1 QaC QaQ Qao QrO Qcd5 QrN Qcd4 Qai QcbC Qjg Qeb QsD QpI Qsc Qpz QeY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC Qe5 Qat QaF FrameIterationWork Qa5 QaR QaI Qai Qb9 QJ QrV Qo2 QlO Qoi QiH QhE Qjw Qpg Qsg QqO Qjp Qj1 QcF QaQ QN QG Qa3 Qcu.
Import Qrc Qqv Qo7 QcU Qgw Qr5 Qpe Qh0 Qbr QT QaL QoM Qpn QpN QsI QjP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcd2 QrM QcbC QG Qao Qab QcK.
Import SourceSemantics.
Import Qcd6 Qb3 Qwg QcbB QcUe QcS0 QoW Qpg QqM QbF Ql6 QcPc.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcVW QcbD Qcn Qap QaA QjO QbU Qam.
Definition Yik3(head pre a b:S)lower:=exists pc,let y:=Ykr(dec_clock pre)b pc in evaluate(YR,dec_clock pre)=(None,y) /\Yan Yaq y=true/\ lower+1<=clock y/\a=Ybg(YaX(dec_clock pre))pc/\ eval(dec_clock pre)(Ybb(strlit "ev")0)=Some pc/\ forall j,~YbE(dec_clock pre)y j.
Lemma Yik4 input ctxt s0 k lower(head pre a b:S)bs pl rows n bo arr tx log buf msg fence first owns(Live:S->Prop) (op:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver head ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->Yjv head msg owns ->Y1s start(lower+1) -> (forall p len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->Qbr.driver_prefix head pre ->Yan Yaq pre=true ->Yik3 head pre a b lower ->Live pre ->YhO start head bs pl rows n bo arr tx log buf msg fence first Live pre ->Yip bs pl rows n bo arr tx log buf msg fence first pre ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) -> ~Ye5 a op ->List.In(w2n op)YfP ->List.In(w2n op)YoZ ->YZ pre bs tx msg fence first owns ->YZ b bs tx msg fence first owns ->Yaw b ->YiUL a b bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros D start Init U P Query Launch Base Prefix On(pc&Iter&Again&High& -> &Pc&NC)AtHead Head Storage Site Fetch Run No Writer Byte Pre Post Links.
set(y:=Ykr(dec_clock pre)b pc)in*.
destruct(YaD YF YR(dec_clock pre))as(j&W).
set(R:=fun x:S=>YZ x bs tx msg fence first owns/\Yaw x).
assert(Tables:forall x,R x ->YZ x bs tx msg fence first owns/\ Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\Yaw x).
{ intros x(T&L);exact(conj T(conj(Yet x bs tx msg fence first _ _ T Base)L)). }
destruct Head as(Bank&Packet&Targets&Journal).
destruct(Journal Prefix AtHead pre eq_refl)as(_&_&_&_&_&_&Caller&_).
assert(Old:YrW start bs pl rows n bo arr tx log buf msg fence first pre).
{ destruct Packet as(F&B&O&Order);exact(conj F(conj B(conj O(conj Order Storage)))). }
assert(H:YhO start head bs pl rows n bo arr tx log buf msg fence first R pre).
{ exact(conj Bank(conj Packet(conj Targets(fun p _=>Journal p AtHead)))). }
assert(Final:R y)by(exact(conj(Ya3 b y bs tx msg fence first eq_refl owns Post) (Ycb b y eq_refl Links))).
exact(proj2(proj2(YiVn input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first owns R D Init U P Query Tables Launch pre y j Prefix On Iter Again High W(conj Pre Caller)Final Old H pc b op(NC j)Pc Site Fetch Run eq_refl No Writer Byte))).
Qed.
End QceB.
Module QceC.
Import Qfk Qe5 Qb9 QZQ QfR QT QaQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qeb BBCopy Qrp Qb3 QZ Qgi Qd5 QaF QbR QbI QQ QbF Qac QCZ QJ Qab QcKa Q6n QlL QJx QN QG Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qrp QcM QcK Qao Qfo Qcd3 QcbC.
Import lemmas.
Import asm.
Import list.
Import extra.
Import Qcd4 QcPc Qwg Qgz QcUZ Qmq Qjn QeY QxR QlO QcF Qat Qay Qar Qcdo Qcu.
Import ListNotations.
Definition ordinary_log_entry(start pre:S)bs tx msg fence first dir:=Yaw pre/\Yvh start pre/\Ys2 pre msg/\ YsS pre bs tx msg fence first/\Y7 pre/\ YzB pre dir(w2n tx) /\ forall ev rec tail,YaI pre ev rec tail ->Y1P msg pre((ev,rec)::tail).
Theorem ordinary_log_dispatch(start pre a b:S)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop) (op:word 8)lower:mapped start ->reached QG.entry_call start Yz a ->List.In(w2n op)YnS ->Yl a=Yl pre ->YbX start pre ->ordinary_log_entry start pre bs tx msg fence first dir ->Yem a ->Ycp a ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n(YD bs) ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->let G:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in G a ->G b.
Proof.
intros M Site In Same Bank(Links&Full&Floor&Own&Arena&Limit&Gap)Copy Stack Owned Room Bound Fetch Call Cut G(Reg& (world&item&Loc&Placed&Cache&Journal&Group) & (u&q&more&bytes&Region&MsgGap&Packet&Size&Work&Place&L&Away&Clear&Tables)).
destruct(live_cache_unique a world item u q Cache L)as(-> & ->).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
assert(Writer:List.In(w2n op)YfP)by(destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];cbn;tauto).
assert(Transfer:forall wide:word 64->N->Prop,wide packet(w2n stop-w2n packet) ->YZ a bs tx msg fence first wide ->YbB b bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet)).
{ intros wide P T.
pose proof(YijG start pre a bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)wide op lower M Site In Same Bank Full Floor Own Arena Copy Limit)as Handler.
pose proof(handler_leaf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)wide a op lower Ma Writer Handler)as Leaf.
exact(proj1(proj1(YiFy bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)wide a b op lower Fetch Ma P Room Leaf Call Cut(conj(conj(conj T(proj2 Reg))(Ycb pre a Same Links))Stack)))). }
assert(Move:forall X,YZ a bs tx msg fence first X ->YZ b bs tx msg fence first X).
{ intros X T;pose proof(YiM a bs tx msg fence first owns X(proj1 Reg)T)as Both.
exact(Yet b bs tx msg fence first X _(proj1(Transfer _(or_introl Owned)Both))(fun p k H=>or_intror H)). }
split;[exact(Transfer owns Owned(proj1 Reg))|].
assert(Key:YfYS world item bs/\w2n world+40<=w2n bs).
{ pose proof Cache as(top&_&_&_&_&_& (_&Tab) &_&Fit&_).
pose proof Placed as(lo&hi&_&tab&bound&kinds&live&child&Slot&End&_).
unfold Yj in Tab;rewrite Slot in Tab;injection Tab as Eq;subst tab.
split;[|lia].
intros p len[(-> & ->)|Seg];unfold YU;[lia|].
destruct(Loc p len Seg)as([Low|High] &_);lia. }
destruct Key as(Apart&Small).
assert(Prefix:YbQ a world item(YD bs)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ refine(YP5 a world item _ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Cache Apart _ Group).
intros p len R;specialize(Apart p len R);unfold YU in*;lia. }
destruct Bank as(ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_).
assert(Chain:YaI pre ev rec tail)by exact(conj(proj1(proj1 X))(conj(proj1(proj2(proj1 X)))Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&Inv) &_).
pose proof(proj2(Yho start pre bs tx msg fence first Full Floor Own)ev rec tail Chain ev rec(or_introl eq_refl))as Res.
assert(Range:160<=w2n op<=164)by(generalize In;generalize(w2n op);clear;intros v H;cbn in H;lia).
assert(Ia:xinv ev rec tail l a)by(change(xinv ev rec tail l(Yl a));now rewrite Same).
assert(Ba:Yad a ev)by(change(Yad(Yl a)ev);now rewrite Same).
assert(Aa:Y7 a)by(change(Y7(Yl a));now rewrite Same).
assert(Ga:Y1P msg a((ev,rec)::tail)).
{ change(Y1P msg(Yl a) ((ev,rec)::tail));rewrite Same;exact(Gap ev rec tail Chain). }
destruct(YiSl start a b root stack ev rec tail l(w2n op)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first world item(YD bs)M Site Range Fetch Nest Ia Ba Aa Copy(Ys3 pre a bs tx msg fence first ev Same Res)Ga Small Loc Prefix Placed Call)as(Pl&Li).
split.
- exists world,item;exact(conj Loc(conj Pl(conj Li(conj Journal(Move _ Group))))).
- exists world,item,more,bytes;exact(conj Region(conj MsgGap(conj Packet(conj Size(conj Work(conj Pl(conj Li(conj Away(conj Clear(Move _ Tables)))))))))).
Qed.
End QceC.
Module QceD.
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
Import QaC QZ QT Q70 QU Qaa QaE Qiq QQ Qac QJ Qab Qb3O Qmk QkQ QrW Qb0T QaL QaQ QN Qar Qau QaT Qae QbA Qa0 Qad Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
  Definition Yik5 {F}(s:state 64 F)bs tx(log:word 64)msg fence first addr:=exists owns b len,YZ s bs tx msg fence first owns/\ owns b len/\((w2n addr+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n addr) /\ ~(w2n log<=w2n addr<w2n log+YP)) /\YA b len addr.
Lemma Yik6 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop addr:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->YSI s t hp stop log ->Yik5 s bs tx log msg fence first addr ->Yik5 t bs tx log msg fence first addr/\memory t addr=memory s addr.
Proof.
intros R Hp Ht Al Span Before After Bs Ts Dom Byte W(owns&b&len&Rt&O&L&Cell).
pose proof(Yrg s bs tx msg fence first owns _ Rt R)as Both.
assert(Reg:YS bs pl rows n bo arr tx log builder fence first log YP)by(left;left;right;right;right;left;right;split;reflexivity).
split.
- exists(fun p k=>owns p k \/YS bs pl rows n bo arr tx log builder fence first p k),b,len;split.
+exact(YW8 s t bs tx msg fence first hp stop _ log Both Hp Ht Al Span Before After(or_intror Reg)Bs Ts Dom Byte(fun a K A=>W a(or_introl K)A)).
+exact(conj(or_introl O)(conj L Cell)).
- destruct Rt as(h&_&_&_&H&_&_&_&Gap&Fm&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
pose proof(proj2(proj2(Bounds b len O)))as End.
unfold YA in Cell;apply W;[left;lia|].
exact(proj2 L).
Qed.
Lemma Yik7 {F}(s t:state 64 F)bs tx log msg fence first spec tab ret addr:Yik5 s bs tx log msg fence first addr ->List.In spec tx_rows ->Yj s tx(record_offset spec)=Word tab ->mapped s ->Ya s(strlit "t")tab -> ((exists key value,Ya s(strlit "key")key/\Ya s(strlit "value")value/\ evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->memory t addr=memory s addr.
Proof.
intros(owns&base&len&R&Own&Above&Cell)Member Field M T Body.
pose proof R as(hp&old&fresh&warm&Hp&_&Hi&_&_&_&_&_&_&_&_&Tx&_&Group&_&Bounds).
destruct(Ybo s tx tx_rows fresh spec Tx Member)as(pre&row&post&Rows&Binding).
pose proof Binding as((_&Actual) &_&_).
rewrite Field in Actual;injection Actual as Address;subst tab.
assert(Found:List.In row((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Rows;apply in_elt).
destruct(proj1 Group row Found)as(Ready&Apart).
destruct(Bounds _ _ Own)as(Lo&Size&End).
destruct Body as[(key&value&K&V&Run)|Run].
- exact(Yk7 s t hp row key value ret Ready Hp Hi M T K V Run base _ _ Lo Size End(proj1(YfH _ _)Apart _ _ Own)Cell).
- apply(Ywu s t row hp ret Ready(proj1 M)T Run).
intros(x&k&Seg&C);pose proof(Apart _ _ x k Own Seg);unfold YA,YU in*;lia.
Qed.
Lemma Yik8 {F} root(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab key ret value addr(Map:mapped start) (Layout:Yam s bs pl rows n bo arr tx log builder msg fence first) (Before:w2n bs+80<=w2n log) (After:w2n log+YP<=w2n tx) (Log:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log)) (Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN))) (Member:List.In spec tx_rows) (Field:Yj s tx(record_offset spec)=Word tab) (T:Ya s(strlit "t")tab) (K:Ya s(strlit "key")key):Ya s(strlit "value")value ->reached root start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->Yik5 s bs tx log msg fence first addr ->memory t addr=memory s addr.
Proof.
intros Value Visit Run Item.
pose proof Layout as Tables.
pose proof Log as J.
pose proof T as Tab;pose proof K as Key.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
pose proof Tables as(hp&old&fresh&warm&Ptr&Align&Hi&_).
destruct(YEt root start s t hp log tab key value ret Ms Ptr Hi ltac:(pose proof(w2n_lt tx);lia)J Cap Tab Key Value Visit Run)as(en&last&v&stop&count&At&Eval&End&_&Te&Ke&V&Al&Span&_&Names&Domain&Byte&Frame).
assert(Stop:Yn en stop)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
destruct(Yik6 s en bs pl rows n bo arr tx log builder msg fence first hp stop addr Tables Ptr Stop Al Span Before After ltac:(rewrite Names,!FLOOKUP_UPDATE;reflexivity)ltac:(rewrite Names,!FLOOKUP_UPDATE;reflexivity)Domain Byte Frame Item)as(Next&Keep).
assert(TxEnd:w2n tx+72<=w2n hp).
{ pose proof Tables as(h&xs&ys&zs&H&A&L&Bst&TxFence&Fence&Msg&First&_).
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-;lia. }
assert(Slot:Yj en tx(record_offset spec)=Word tab).
{ rewrite<-Field;unfold Yj;pose proof(transaction_field_fits _ Member).
apply Frame;[left|];rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
change(memory(Yl t)addr=memory s addr);rewrite End.
exact(eq_trans(Yik7 en last bs tx log msg fence first spec tab v addr Next Member Slot(path_mapped _ _ _ _ Map At)Te(or_introl(ex_intro _ key(ex_intro _ value(conj Ke(conj V Eval))))))Keep).
Qed.
Lemma Yik9 {F} root(start s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab key ret addr(Map:mapped start) (Layout:Yam s bs pl rows n bo arr tx log builder msg fence first) (Before:w2n bs+80<=w2n log) (After:w2n log+YP<=w2n tx) (Log:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log)) (Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN))) (Member:List.In spec tx_rows) (Field:Yj s tx(record_offset spec)=Word tab) (T:Ya s(strlit "t")tab) (K:Ya s(strlit "key")key):reached root start(Yh guestFn_jdel)s ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->Yik5 s bs tx log msg fence first addr ->memory t addr=memory s addr.
Proof.
intros Visit Run Item.
destruct(YeaU root start s t bs pl rows n bo arr tx log builder msg fence first tab key ret Map Layout Before After Log Cap T K Visit Run)as[Early|(en&last&v&Seen&Eval&End&Live&Table&Key&Old&_&hp&top&Ptr&Stop&Al&Span&Bs&Ts&Dom&Byte&Frame)].
- exact(f_equal(fun z=>fst z addr)Early).
- change(memory(Yl t)addr=memory s addr);rewrite End.
destruct(Yik6 s en bs pl rows n bo arr tx log builder msg fence first hp top addr Layout Ptr Stop Al Span Before After Bs Ts Dom Byte Frame Item)as(Next&Keep).
exact(eq_trans(Yik7 en last bs tx log msg fence first spec tab v addr Next Member(eq_trans(Old _(transaction_field_fits spec Member))Field) (path_mapped _ _ _ _ Map Seen)Table(or_intror Eval))Keep).
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import alignment.
Import QaC QhH Qbw Qbf QaD Qb3 QbIS QbFM Qex QT Q70 Qw8 QbI1 Qd8 FirstDirectRows QLG QvH Qww QDr Qao Qnr Qhq QaE QaU QQ Qa9 QfH Qax Qxw QdH QId Qj6 Qaq QJ Qab QcJz QaL QaQ QN Qar Qyv SiteTracker Qay Qbx QaT Qae Qaz QanG Qad.
Import QCA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import ListNotations.
Import lemmas.
Local Example journal_parameters:sget(Qj6.params(strlit "jset"))(strlit "key")=Some One/\ sget(Qj6.params(strlit "jset"))(strlit "value")=Some One/\ sget(Qj6.params(strlit "jdel"))(strlit "key")=Some One.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YikA {F}(x y:state 64 F)bs tx log msg fence first addr:Yl y=Yl x ->Yik5 x bs tx log msg fence first addr ->Yik5 y bs tx log msg fence first addr.
Proof.
intros Eq(owns&b&n&R&Rest).
exists owns,b,n;exact(conj(Ya3 x y bs tx msg fence first Eq owns R)Rest).
Qed.
Theorem YikB {F}(u t:state 64 F)g args b ls rt bs pl rows n bo arr tx log builder msg fence first ret addr:YeV8 u args bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->g=strlit "jset" \/g=strlit "jdel" ->QJ.entry_call u g args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return ret),t) ->Yik5 u bs tx log msg fence first addr ->memory t addr=memory u addr.
Proof.
intros(M&Ru&_&J&Cap&Ts&row&rest&Row& ->)Before After Hg En Run Item.
destruct(YeV3 u g tx(record_offset row)rest b ls rt(proj1 M)Hg Ts En)as(tab&T&Slot).
pose proof(Qyv.entry_sok _ _ _ _ _ _(proj1 M)En)as So.
set(s:=set_locals ls(dec_clock u))in*.
assert(Ms:mapped s)by(destruct M as(C&D);split;[exact C|exact D]).
pose proof(Yhd u s _ _ _ _ _ _ _ _ _ _ _ _ Ru eq_refl eq_refl eq_refl eq_refl)as Rs.
destruct journal_parameters as(Sk&Sv&Dk).
destruct Hg as[->| ->].
- pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En QLG.YeV5)as ->.
destruct(So _ _ Sk)as([[key]| |] &K&Sh);try discriminate Sh.
destruct(So _ _ Sv)as([[value]| |] &V&Shv);try discriminate Shv.
exact(Yik8 _ s s t bs pl rows n bo arr tx log builder msg fence first row tab key ret value addr Ms Rs Before After J Cap Row Slot T K V(reached_root _ s)Run(YikA u s bs tx log msg fence first addr eq_refl Item)).
- pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _(proj1 M)En QLG.YeV6)as ->.
destruct(So _ _ Dk)as([[key]| |] &K&Sh);try discriminate Sh.
exact(Yik9 _ s s t bs pl rows n bo arr tx log builder msg fence first row tab key ret addr Ms Rs Before After J Cap Row Slot T K(reached_root _ s)Run(YikA u s bs tx log msg fence first addr eq_refl Item)).
Qed.
Theorem YikC {F}(e u:state 64 F)q g args bs pl rows n bo arr tx log builder msg fence first b ls rt r t addr:mapped e ->Yam e bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->FLOOKUP(globals e)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->sok(params(strlit "set_transient_storage"))e ->lreach(Yh guestFn_set_transient_storage)e q u ->YN q g args ->g=strlit "jset" \/g=strlit "jdel" ->QJ.entry_call u g args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(r,t) ->Yah r ->Yik5 u bs tx log msg fence first addr ->memory t addr=memory u addr.
Proof.
intros M R Before After J Cap Sk Order So L Here Kind Enter Run Flow Item.
pose proof(YeVA e u q g args bs pl rows n bo arr tx log builder msg fence first M R Before After J Cap Sk Order So L Here Kind)as Owner.
assert(Quiet:YeV g=true)by(destruct Kind as[->| ->];vm_compute;reflexivity).
destruct(YcN u t g args b ls rt r(proj1(proj1 Owner))Quiet Enter Run Flow)as(ret& ->).
exact(YikB u t g args b ls rt bs pl rows n bo arr tx log builder msg fence first ret addr Owner Before After Kind Enter Run Item).
Qed.
Definition YikD {F}(e:state 64 F)bs tx log msg fence first addr:=forall u t g args ret,lreach YBf e(panLang.Call(Some(None,None))g args)u ->g=strlit "jset" \/g=strlit "jdel" ->evaluate(Seq(panLang.Call(Some(None,None))g args)(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->Yik5 u bs tx log msg fence first addr ->memory t addr=memory u addr.
Lemma YikE {F}(e:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr:mapped e ->Yam e bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->FLOOKUP(globals e)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->sok(params(strlit "set_transient_storage"))e ->YikD e bs tx log msg fence first addr.
Proof.
intros M R Before After J Cap Sk Order So u t g args ret L Kind Run Item.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid&Call&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
destruct(YbM _ _ u mid None Call Logic.I)as(vs&b&ls&rt&v&z&A&D&Body&_& ->).
assert(En:QJ.entry_call u g args b ls rt).
{ exists vs;exact(conj A(conj D(Y4X _ _ _ _ _ Call))). }
exact(YikC e u _ g args bs pl rows n bo arr tx log builder msg fence first b ls rt _ z addr M R Before After J Cap Sk Order So L(conj eq_refl eq_refl)Kind En Body Logic.I Item).
Qed.
Theorem YikF {F}(e t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret a:mapped e ->Yam e bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals e)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->FLOOKUP(globals e)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->sok(params(strlit "set_transient_storage"))e ->evaluate(YBf,e)=(Some(panSem.Return ret),t) ->Yik5 e bs tx log msg fence first a ->memory t a=memory e a.
Proof.
intros M R Before After J Cap Sk Order So Run Item.
change(memory t a=memory e a).
pose proof(YikE e bs pl rows n bo arr tx log builder msg fence first a M R Before After J Cap Sk Order So)as Tail.
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv&Lv&Sv).
destruct(shape4 vv Sv)as(w1&w2&w3&w4& ->).
pose proof R as(h&_&_&_&Hp&_&Hi&_&TxF&FM&MF&FH&_).
destruct Item as(owns&base&len&Rt&O&High&Cell).
pose proof Rt as(hh&_&_&_&Ph&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bnd).
assert(E:hh=h)by(unfold Yn in Hp,Ph;rewrite Hp in Ph;now injection Ph);subst hh.
assert(Off:w2n a+8<=w2n h).
{ pose proof(proj2(proj2(Bnd base len O)))as End;unfold YA in Cell;lia. }
assert(Fit:w2n(YD bs)+52<=scratchStart)by(destruct Order;change scratchStart with 2952790016;rewrite YF0 in Hi;lia).
cbn[YBf Yh guestFn_set_transient_storage body]in Run.
destruct(Yxj YBf e e t _ _ _ _ _ ret(lr0 _ _)Run)as(b1&ls1&rt1&v1&z1&t1&En1&Run1&L1&Post1& ->).
pose proof(Qhq.lookup_body e _ _ _ _ _ _ _ _ C En1 YeV9)as ->.
destruct(YjL(set_locals ls1(dec_clock e))z1(YD bs)v1 C Sk ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Run1)as(G1&W1).
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in*.
destruct(Yxj _ _ _ _ _ _ _ _ _ _ L1 Post1)as(b2&ls2&rt2&v2&z2&t2&En2&Run2&L2&Post2& ->).
pose proof(Yda _ _ _ _ C L1)as C1.
destruct En2 as(vs2&_&D2&_);rewrite C1 in D2.
pose proof(Yb2 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in*.
change(memory t2 a=memory e a).
assert(Same:memory x2 a=memory e a).
{ change(memory z2 a=memory e a);rewrite W2;exact(W1 a(proj1 High)). }
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom2&_&Be2&_).
pose proof(Yrg e bs tx msg fence first owns _ Rt R)as Both.
set(wide:=fun p k=>owns p k \/YS bs pl rows n bo arr tx log builder fence first p k).
assert(R2:YZ x2 bs tx msg fence first wide).
{ refine(YfeA e x2 bs tx msg fence first wide Both _(proj1 Order)(proj2 Order)_ _ _ _).
- right;left;apply QhH.active_key_region.
- change(globals z2=globals e);rewrite G2;exact G1.
- change(memaddrs z2=memaddrs e);rewrite Dom2;exact D1.
- change(be z2=be e);rewrite Be2;exact B1.
- intros p A;change(memory z2 p=memory e p);rewrite W2;exact(W1 p A). }
assert(Item2:Yik5 x2 bs tx log msg fence first a).
{ exists wide,base,len;exact(conj R2(conj(or_introl O)(conj High Cell))). }
rewrite<-Same.
destruct(YfgF _ _ _ _ _ _ _ L2 Post2)as[(Ly&Ey)|[(Ln&En)|(u&Bad)]].
- exact(Tail x2 t2 _ _ ret(lrs _ _ _ _ _ _ Ly(l_seql _ _ _))(or_intror eq_refl)Ey Item2).
- pose proof(Yda _ _ _ _ C Ln)as C2.
destruct(Yxj _ _ _ _ _ _ _ _ _ _ Ln En)as(b4&ls4&rt4&v4&z4&t4& (vs4&A4&D4&_) &Run4&L4&Post4& ->).
rewrite C2 in D4.
destruct(Yd8 _ _ _ _ _ _ _ _ Yex D4)as(size& -> &N4& ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as<-.
destruct(YdU(set_locals ls4(dec_clock x2))z4(n2w 32)v4 C2 N4 Run4)as(p0&Pp&Room&Lim& -> &Mem&Gl).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(Yn e p0)in Pp;unfold Yn in Hp,Pp;rewrite Hp in Pp;injection Pp as<-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in*.
destruct(YaE(panLang.Store(Var Local(strlit "v")) (Var Local(strlit "value")))_ x4 t4 ret eq_refl Post4)as(x5&E5&Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
change(memory t4 a=memory x2 a).
destruct(YeSp _ _ _ _ E5)as(_&G5&_&Writes).
assert(Keep:forall p,w2n p+8<=w2n h ->memory x5 p=memory x2 p).
{ intros p Old;rewrite Writes;[change(memory z4 p=memory x2 p);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite YoO in D.
injection D as<-;injection E as<-;apply YeKY;[lia|].
change(w2n h+8*4<dimword 64);rewrite YF0 in Lim;change(dimword 64)with 18446744073709551616;lia. }
destruct(evaluate_invariants _ _ _ _ Run4)as(D4' &_&B4' &_).
destruct(evaluate_invariants _ _ _ _ E5)as(D5&_&B5&_).
assert(R5:YZ x5 bs tx msg fence first wide).
{ refine(YF7 x2 x5 bs tx msg fence first h(Yac h(n2w 32))wide R2 _ _ _ _ _ _ _ _ Keep).
- change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
- unfold Yn;rewrite G5;change(globals x4)with(globals z4);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- unfold Yac;apply aligned_align.
- split;[lia|exact Lim].
- rewrite G5;change(globals x4)with(globals z4);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- rewrite G5;change(globals x4)with(globals z4);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- rewrite D5;exact D4'.
- rewrite B5;exact B4'. }
assert(Item5:Yik5 x5 bs tx log msg fence first a).
{ exists wide,base,len;exact(conj R5(conj(or_introl O)(conj High Cell))). }
exact(eq_trans(Tail _ _ _ _ _(lrs _ _ _ _ _ _ L5(l_seql _ _ _))(or_introl eq_refl)Rest Item5)(Keep a(Off))).
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
Theorem YikG {F}(h y t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt r addr:mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YCD ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=dimword 64 ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->FLOOKUP(globals h)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->lreach(Yh guestFn_op_tstore)h p y ->YN p(strlit "set_transient_storage")args ->QJ.entry_call y(strlit "set_transient_storage")args b ls rt ->evaluate(b,set_locals ls(dec_clock y))=(r,t) ->Yah r ->Yik5 y bs tx log msg fence first addr ->memory t addr=memory y addr.
Proof.
intros M Rh Ev Fr Kb Fit Before After J Cap Sk Order L Here En Run Flow Item.
destruct(YeVI h y bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt M Rh Ev Fr Kb Fit L Here En)as(Rq&Mc&Gc).
pose proof(Yda _ _ _ _(proj1 M)L)as C.
assert(Quiet:YeV(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(YcN _ _ _ _ _ _ _ _ C Quiet En Run Flow)as(ret& ->).
pose proof(Qyv.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _ C En YeVJ)as ->.
exact(YikF _ t bs pl rows n bo arr tx log builder msg fence first ret addr Mc(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rq)Before After ltac:(rewrite Gc;exact J)ltac:(rewrite Gc;exact Cap)ltac:(rewrite Gc;exact Sk)Order So Run(YikA y(set_locals ls(dec_clock y))bs tx log msg fence first addr eq_refl Item)).
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaC QbFa QT QCy QDr Qaa Qao Qn5 QQ Qkz Qaq QJ QcJz QjZ QN SiteTracker Qae.
Import QCA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import ListNotations.
Import lemmas.
Theorem YikH {F}(h y:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb p args b ls rt addr:mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YCD ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=dimword 64 ->lreach(Yh guestFn_op_tstore)h p y ->YN p(strlit "set_transient_storage")args ->QJ.entry_call y(strlit "set_transient_storage")args b ls rt ->w2n kb+32<=w2n bs ->Yik5 h bs tx log msg fence first addr ->Yik5 y bs tx log msg fence first addr.
Proof.
intros M Rh Ev Fr Kb Fit L Hc En KeyFit(owns&base&len&R&Item&Floor&Cell).
pose proof(proj1 M)as C;pose proof(YtE ev Fr)as(EvHi&EvLo);change scratchEnd with 2965299200 in EvHi.
assert(Off:forall k a,k<=184 ->YCD ev kb a ->a<>(ev+n2w k)%w).
{ intros k a K(S&_)Q;subst a;rewrite Yo in S by(change(dimword 64)with 18446744073709551616;lia);lia. }
cbn[Yh guestFn_op_tstore body]in L.
Ltac nc E0 Hc:=rewrite E0 in Hc;cbn[YN]in Hc;first[(destruct Hc as[Q _];vm_compute in Q;discriminate Q)|destruct Hc].
apply Yew in L;destruct L as[[E0 _]|[L|(x1&E1&L)]];[nc E0 Hc|destruct(call_leaf _ _ _ _ _ L)as(E0&_);nc E0 Hc|].
destruct(reader_call h x1(strlit "require_not_static")[]C ltac:(vm_compute;reflexivity)E1)as(M1&G1&D1&B1&C1&_).
assert(C1':code x1=Yi)by(rewrite C1;exact C).
apply Yf9 in L;destruct L as[[E0 _]|(b2&ls2&rt2&v2&z2&En2&Run2&_&_&L)];[nc E0 Hc|].
destruct(YeVF x1 b2 ls2 rt2 v2 z2 ev C1' ltac:(rewrite G1;exact Ev)En2 Run2)as(G2&D2&B2&C2&M2).
set(x2:=set_var(strlit "kv")v2(set_locals(locals x1)z2))in L.
assert(Cx2:code x2=Yi)by exact(eq_trans C2 C1').
assert(Gx2:globals x2=globals h)by exact(eq_trans G2 G1).
apply Yf9 in L;destruct L as[[E0 _]|(b3&ls3&rt3&v3&z3&En3&Run3&_&_&L)];[nc E0 Hc|].
destruct(YeVF x2 b3 ls3 rt3 v3 z3 ev Cx2 ltac:(rewrite Gx2;exact Ev)En3 Run3)as(G3&D3&B3&C3&M3).
set(x3:=set_var(strlit "v")v3(set_locals(locals x2)z3))in L.
assert(Cx3:code x3=Yi)by exact(eq_trans C3 Cx2).
assert(Gx3:globals x3=globals h)by exact(eq_trans G3 Gx2).
apply Yew in L;destruct L as[[E0 _]|[L|(x4&E4&L)]];[nc E0 Hc|destruct(call_leaf _ _ _ _ _ L)as(E0&_);nc E0 Hc|].
destruct(YeVD x3 x4 _ ev Cx3 ltac:(rewrite Gx3;exact Ev)E4)as(G4&D4&B4&C4&L4&M4).
assert(Cx4:code x4=Yi)by(rewrite C4;exact Cx3).
assert(Gx4:globals x4=globals h)by(rewrite G4;exact Gx3).
apply YmB in L;destruct L as[[E0 _]|(v5&Ev5&_&L)];[nc E0 Hc|].
cbn[eval]in Ev5;rewrite Gx4,Kb in Ev5;injection Ev5 as<-.
set(x5:=set_var(strlit "key")(ValWord kb)x4)in L.
apply Yew in L;destruct L as[[E0 _]|[L|(x6&E6&L)]];[nc E0 Hc|destruct(call_leaf _ _ _ _ _ L)as(E0&_);nc E0 Hc|].
destruct(YeVH x5 x6 _ _ kb Cx4 ltac:(unfold x5;lk;reflexivity)Fit E6)as(G6&D6&B6&C6&L6&M6).
assert(Cx6:code x6=Yi)by(rewrite C6;exact Cx4).
assert(Gx6:globals x6=globals h)by(rewrite G6;exact Gx4).
apply YmB in L;destruct L as[[E0 _]|(v7&_&_&L)];[nc E0 Hc|].
set(x7:=set_var(strlit "target")v7 x6)in L.
apply Yew in L;destruct L as[[E0 _]|[L|(x8&_&L)]];[nc E0 Hc| |exfalso;refine(YkS _ _ _ _ _ _ _ L Hc);vm_compute;reflexivity].
destruct(call_leaf _ _ _ _ _ L)as(_& ->).
exists owns,base,len;split;[|exact(conj Item(conj Floor Cell))].
pose proof(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rh)as Tables.
assert(Prefix:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;split;reflexivity).
refine(YfZ1 h x7 bs tx msg fence first owns _(w2n bs)R Tables Prefix(N.le_refl _)_ _ _ _ _ _).
- exact(f_equal(fun g=>FLOOKUP g(strlit "heap_ptr"))Gx6).
- exact(f_equal(fun g=>FLOOKUP g(strlit "bs"))Gx6).
- exact(f_equal(fun g=>FLOOKUP g(strlit "ts"))Gx6).
- exact(eq_trans D6(eq_trans D4(eq_trans D3(eq_trans D2 D1)))).
- exact(eq_trans B6(eq_trans B4(eq_trans B3(eq_trans B2 B1)))).
- intros hp Hp a Lo Hi.
pose proof R as(top&_&_&_&H&_&Cap&_).
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
change(w2n hp<=scratchStart)in Cap.
assert(Side:YCD ev kb a)by(split;[lia|right;lia]).
change(memory x6 a=memory h a).
rewrite(M6 a(proj2 Side));change(memory x4 a=memory h a).
rewrite(M4 a(Off 64 a ltac:(lia)Side)(Off 184 a ltac:(lia)Side)).
change(memory z3 a=memory h a);rewrite(M3 a(Off 16 a ltac:(lia)Side)).
change(memory z2 a=memory h a);rewrite(M2 a(Off 16 a ltac:(lia)Side)).
rewrite M1;reflexivity.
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
Import QeR Qbf QtI QbNk QbIR QbIU QbIT QT Qgi QbZ QDr Qao QFv QaE QaU QfJ QqW QQ Qa9 QbF Qy6 Qbd Qac QJ Qaj QcJz QSI QTt QcS3 QcS4 QfU QaL QN Qar SiteTracker QG QkI Qay Qbx Qad.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Theorem YikI {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb r addr:mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YCD ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->FLOOKUP(globals h)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->scratchStart<=w2n rec ->YaB h ev rec ->evaluate(Yh guestFn_op_tstore,h)=(r,t) ->Yah r ->w2n kb+32<=w2n bs ->w2n kb+32<=w2n addr ->YmL ev rec addr ->cellP h ev rec addr(memory h addr) ->Yik5 h bs tx log msg fence first addr ->cellP t ev rec addr(memory h addr).
Proof.
intros M Rh Ev Fr Gap Kb Fit Before After J Cap Sk Order Lo St Run Good.
intros Kgap Past Clear Live Mode.
pose proof(rfq_R _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rh)as R.
pose proof R as(hp&_&_&_&_&_&_&BT&TF&FM&Top&FitM&_).
assert(Bounds:w2n kb+32<=w2n addr/\w2n addr+8<=scratchStart).
{ destruct Mode as(owns&base&len& (top&_&_&_&_&_&Lim&_&_&_&_&_&_&_&_&_&_&_&_&Bounds) &O&High&Cell).
pose proof(proj2(proj2(Bounds base len O)))as End.
change(w2n top<=scratchStart)in Lim;unfold YA in Cell;lia. }
destruct Bounds as(AfterMsg&LowWord).
set(P:=fun x:state 64 F=>cellP x ev rec addr(memory h addr)).
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y _ Eq _ _;exact(cellP_data x y ev rec addr _ Eq)).
refine(Y2W(Yh guestFn_op_tstore)h P Move YL8 _ M tstore_checked r t Live Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here.
unfold YL8 in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:Yz7 f=true \/f=strlit "charge_gas").
{ unfold YtU in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcP f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply Yt8;intros x b ls rt o z At Current En Body Flow.
exact(YDv _ h ev rec addr _ M Fr Gap Clear site f args Stack Here x b ls rt o z At Current En Body Flow).
- intros x b ls rt o z At W(vs&VsArgs&Lk&_)Body Flow.
pose proof(Yda _ _ _ _(proj1 M)At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(Move x z(path_mapped _ _ _ _ M(Yaa _ _ _ _ At)) (Yb2 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x))z o C Body)D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At Current En Body Flow.
destruct(Yxa guestFn_op_tstore h x z site args b ls rt o kb ltac:(unfold YGv;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a)by(intros;apply Words;right;lia).
pose proof(YKD x z ev rec Fr Gap ltac:(intros;now rewrite G)High(proj1 Current))as Stack.
assert(Away:w2n kb+32<=w2n addr)by lia.
exact(YY5 z ev rec _ _ LowWord Stack(eq_trans(Words addr(or_intror Away))(proj2(proj2 Current)))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At Current En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a).
{ intros a Addr;exact(YfgH h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow a(N.le_trans _ _ _ Lo Addr)). }
pose proof(YKD x z ev rec Fr Gap(YfgD x z args b ls rt o(Yda _ _ _ _(proj1 M)At)En Body)High(proj1 Current))as Stack.
exact(YY5 z ev rec _ _ LowWord Stack(eq_trans(YikG h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o addr M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow(YikH h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt addr M Rh Ev Fr Kb Fit64 At Here En Kgap Mode))(proj2(proj2 Current)))).
Qed.
End QceD.
Module QceE.
Import Qce5 BBCopy.
Import QfR QT.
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
Import QdU QFk Qfb QbZ QaF Qao QfJ QQ QbO Qbd Qac QyU Q0p QJ Qaj QSI QTt QY QaQ QN Qar Q15 QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QaC QbS Qat QcF Qcu QcZk QlO Qay QeY Qcp Qdw Qab QbZ.
Import QcdL QcbB.
Import QcM QbF Qce6 Qce7 QJV.
Import Qce8.
Import QceD Qcd2 QcJu Qcdo Qag QJ8 QI6 QyX QyM Qja Qb3 QaL Qar QhU QDr QqW QkI Qwg.
Import Parameters.
Theorem ordinary_tstore_dispatch input ctxt s0 k lower(pre a b:S)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz a ->YbV bs tx log bo arr floor ->w2n(YD bs)+64<=w2n log ->YbC a log -> (forall p len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop p len ->owns p len) ->w2n msg+176<=w2n packet ->Yl a=Yl pre ->Yaw pre ->YbX start pre ->eval a Yar=Some(ValWord(n2w 93)) ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->let G:=live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in G a ->G b.
Proof.
intros D start M0 Site Bounds KeyGap Names Base Room Equal Links(ev&rec&tail&root&stack&X&Nest&_)Fetch Call Cut G Ga.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcS pre ev rec X)as Floor.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof(proj1(proj1 Ga))as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfN input ctxt s0 k a bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(Yim input ctxt s0 k a D Site)as(block&kb&Low&Al&B&Key&Hi).
rewrite Bs in B;injection B as<-.
destruct(YkZ input ctxt s0 k a _ _ D Site(reached_root _ _))as(bs0&B&K0).
rewrite Bs in B;injection B as<-.
assert(Lo:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Own:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(Simple:List.In 93 YB2)by(cbn;tauto).
refine(ordinary_routed_cache start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Own Room a b ev rec 93 _ _(YGT 93 Simple)(YGS 93 Simple)Fetch M Fr Gap Floor _ Call Cut Ga).
intros h y r At Frame Body Good Tick(Reg&Cold&Cache).
change(reached Yz a(Yh guestFn_op_tstore)h)in At.
change(evaluate(Yh guestFn_op_tstore,h)=(r,y))in Body.
pose proof(reached_trans _ _ _ _ _ _ Site At)as Hit.
pose proof(eq_trans Frame Equal)as E.
pose proof(Ycb pre h E Links)as L.
pose proof(Yey pre h ev rec(f_equal(@Yx _)E)X)as St.
assert(Gl:globals h=globals a)by exact(f_equal(@globals _ _)Frame).
assert(J:YbC h log)by(unfold YbC;rewrite Gl;exact Names).
rewrite<-Gl in Key,K0.
assert(Keep:forall more,YZ h bs tx msg fence first more ->YbB y bs pl rows n bo arr tx log buf ws dir floor msg fence first more packet(w2n stop-w2n packet) /\Ya6 y ev rec).
{ intros more T.
set(wide:=fun p l=>owns p l \/more p l).
pose proof(YiM h bs tx msg fence first owns more(proj1 Reg)T)as All.
destruct(YijB bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide(fun p l Q=>or_introl(Base p l Q))Room Bounds start h y ev rec kb r M0 Hit Fr Gap Key Lo Hi KeyGap J K0 Order(proj1 St)(conj(conj All(proj2 Reg))L)Body Good)as(((Rw&Cat) &_) &End).
exact(conj(conj(Yet y bs tx msg fence first more wide Rw(fun p l H=>or_intror H))Cat)End). }
destruct(Keep owns(proj1 Reg))as(R&End);split;[exact End|split;[exact R|]].
assert(Msg:Yam h bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by(exact(Yet h bs tx msg fence first _ owns(proj1 Reg) (fun p len A=>Base p len(or_introl A)))).
pose proof(YRw h bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb Lo Hi)as Apart.
pose proof(YRy h bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev kb(YRx h _ _ _ _ _ _ _ _ _ _ _ _ _ Msg Apart))as Ready.
pose proof Bounds as(BL&LB&BA&AT&_).
pose proof(proj1 Order)as BK.
change(w2n hp<=scratchStart)in Top.
assert(W:forall addr,w2n kb+32<=w2n addr ->Yik5 h bs tx log msg fence first addr ->memory y addr=memory h addr).
{ intros addr Past Mode.
assert(Small:w2n addr+8<=scratchStart).
{ destruct Mode as(more&p&len& (top&_&_&_&_&_&Lim&_&_&_&_&_&_&_&_&_&_&_&_&Bound) &O&_&Cell).
pose proof(proj2(proj2(Bound p len O)))as Limit;change(w2n top<=scratchStart)in Lim;unfold YA in Cell;lia. }
destruct(YWl h ev rec addr Fr Gap St Small)as(Clear&_&Live).
exact(proj2(proj2(YikI h y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev rec kb r addr(path_mapped _ _ _ _ M0 Hit)Ready(proj1(proj1 St))Fr Gap Key ltac:(lia)BL ltac:(lia) (proj1 J)(proj2 J)K0 Order Floor St Body Good ltac:(lia)Past Clear Live Mode))). }
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
refine(cache_after_reserved_writes start h y bs pl rows n bo arr tx log buf msg fence first packet Dom Byte(Yap _ _(proj1 ws_pointer_after_init)(Yh guestFn_op_tstore,h) (proj1(path_mapped _ _ _ _ M0 Hit))eq_refl _ _ Body) (fun more T=>proj1(proj1(Keep more T)))_ _ Cold Cache).
- intros more T p len addr O High Cell;pose proof(proj1 Cell).
apply W;[lia|exists more,p,len;split;[exact T|split;[exact O|split;[split;[right;lia|lia]|exact Cell]]]].
- intros world Name _ addr From To.
rewrite Gl in Name,Key.
pose proof(proj2(Yhyn input ctxt s0 k a world kb D Site Name Key)).
apply W;[lia|exists owns,(n2w 88),(w2n bs+80-88);split;[exact(proj1 Reg)|split]].
+apply Base;left;left;left;right;right;right;right;right;auto.
+unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End QceE.
Module QceF.
Import QaG QfR QT.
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
Import QdU QFk Qfb QbZ Qan QaF Qao QfJ QQ QbO Qbd QyU Q0p Qai QJ QTt QY QN Q15 QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qx1 QaC QbS Qat QcF Qcu Qd2 QcZk QlO Qay QeY Qdw Qab QbZ.
Import QcdL Qwg QcbB.
Import QcM QbF Qce6 Qce7 QTX QJV.
Theorem ordinary_self_dispatch input ctxt s0 k lower(pre a b:S)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YgM start Yz a ->mapped a ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbV bs tx log bo arr floor ->w2n(YD bs)+64<=w2n bo -> (forall p len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop p len ->owns p len) ->w2n msg+176<=w2n packet ->YbX start pre ->Yl a=Yl pre ->Yaw pre ->(forall ev,YE pre ev ->YcD bs tx msg fence first pre ev) ->eval a Yar=Some(ValWord(n2w 71)) ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->let G:=Qwg.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start in G a ->G b.
Proof.
intros D start U P(out&Init&Reach)M Nib Sponge Pl Bounds Key Base Room(ev&rec&tail&root&stack&X&Nest&_)Equal Links Target Fetch Call Time G Ga.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcS pre ev rec X)as Floor.
assert(Own:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
refine(ordinary_routed_cache start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Own Room a b ev rec 71 _ _(YGT 71(or_introl eq_refl))(YGS 71(or_introl eq_refl))Fetch M Fr Gap Floor _ Call Time Ga).
intros h y r At Frame Body Good Low Gh.
pose proof(eq_trans Frame Equal)as E.
assert(St:YaB h ev rec)by(change(YaB(Yl h)ev rec);now rewrite E).
pose proof(Ycb pre h E Links)as L.
pose proof Bounds as(_&_&BA&End&_).
assert(K:w2n(YD bs)+59<=w2n tx)by lia.
pose proof(Yvx h bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(Yet h bs tx msg fence first _ owns(proj1(proj1 Gh))(fun p len R=>Base p len(or_introl R)))L K)as Ix.
destruct(ordinary_selfbalance_handler bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Base Room input ctxt s0 k lower h y ev rec r D U P(ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Reach At)))Nib Sponge Pl Bounds K St Fr Gap Ix(YfD bs tx msg fence first pre h ev E(Target ev(proj1(proj1 X)))) (conj L Gh)Body Good Low)as(Stack&_&Post).
exact(conj(proj1 Stack)Post).
Qed.
End QceF.
Module QceG.
Import Qcdf Qcdl Qcas QhU.
Import panLang.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QaC Qat Q70 Qdw Qaw QbS Qan Qah QQ Qai QdZ QJ Qx1 QN QG Qay Qd2 QV9 QcX2 QcX1 QcF Qar QT Qac.
Open Scope N_scope.
Import SourceSemantics.
Import panProps.
Local Opaque evaluate Yi guestAst.
Import Qcdo QcdM Qwg Qcdp QhU Qag QY Qab.
Import finite_map.
Import HostMemory.
Theorem ordinary_code_from_inputs input ctxt s0 k lower en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(protected:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor -> (forall b size,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b size ->protected b size) ->w2n(YD bs)+64<=w2n arr+128 ->YbV bs tx log bo arr floor ->YbC en log ->YgM start(Yh guestFn_create_finish)en ->reached QG.entry_call start(Yh guestFn_create_finish)en ->w2n msg+176<=w2n packet ->ordinary_publications start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop protected en.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Protect KeyEnd Geo Names Origin Root Room x y hp len rv At Target Code Len Small Range Exec Cut Links Live.
destruct Live as(Reg&Cold&Cache).
assert(J:YWR(Yh guestFn_create_finish))by(split;reflexivity).
pose proof(YIz input ctxt s0 k lower _ en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected D U P Nib Sponge Bl Arr Floor Protect KeyEnd Geo Names J Origin Root Room x y hp len rv At Target Code Len Small Range Exec Cut(conj Reg Links))as(New&_).
split;[exact New|].
destruct(history_publication_heap input ctxt s0 k lower _ en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected D U P Nib Sponge Bl Arr Floor Protect KeyEnd Geo Names J Origin Root Room x y hp len rv At Target Code Len Small Range Exec Cut Reg Links)as(Frame&Upper).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root At))as Mx.
refine(cache_after_reserved_writes start x y bs pl rows n bo arr tx log buf msg fence first packet Dom Byte(Yap _ _(proj1 ws_pointer_after_init)(Yh guestFn_set_code,x)(proj1 Mx)eq_refl _ _ Exec)Frame Upper _ Cold Cache).
intros world _(Front&_&_&nib&K&Bound)a Lo Hi.
assert(Order:Ybc start a).
{ intros q Q;rewrite K in Q;injection Q as<-;lia. }
destruct Target as(key&region&Address&Tgt&Size&Cover).
set(wide:=fun b size=>protected b size \/region b size).
pose proof(Yrg x bs tx msg fence first protected region(proj1 Reg)Tgt)as Tables.
assert(Query:Yca 20 wide key).
{ split;[exact Size|intros c W;destruct(Cover c W)as(b&l&O&FitW);exists b,l;exact(conj(or_intror O)FitW)]. }
assert(Base:forall b l,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b l ->wide b l)by(intros b l H;left;apply Protect;exact H).
assert(Prefix:wide(n2w 88)(w2n bs+80-88))by(apply Base;left;left;left;right;right;right;right;right;auto).
assert(Cell:YA(n2w 88)(w2n bs+80-88)a).
{ unfold YA;change(w2n(n2w 88:word 64))with 88.
change(2701132496<=w2n world)in Front;lia. }
refine(YiYB _ en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)wide start a M(Yab _ _ _ D)Root Prefix(Base _ _(or_intror(conj eq_refl eq_refl)))ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia) (ex_intro _ _(ex_intro _ _(conj Prefix Cell)))_ x y hp len rv At(ex_intro _ key(conj Address Query))Code Len Small Range Exec Cut(conj(conj Tables(proj2 Reg))Links)).
refine(Yijk _ en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide a(path_mapped _ _ _ _ M Root)Base Geo Names J Room _ _ Prefix Hi Cell _).
exact(Yijs input ctxt s0 k lower _ en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide D U P Nib Sponge Bl Arr Floor Base KeyEnd Geo Names J Origin Root Room _ _ a Prefix Cell Hi ltac:(lia)Order).
Qed.
End QceG.
Module QceH.
Import QvH QZ Qb0 QbVj Qg6 QgC.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QrL QaC QbM QbW Qat Qeo Qag Qb4b Qdw Qeh QaF Qey QQ Qac Qb9 QJ QcF Qaz5 Qvm Qbi QaL QN Qar QG Qae.
Open Scope N_scope.
Import Qwg Qcas QxR QcSM QgG QcM Qbr Qai QhU QY Qab QaI Qa5 Qad.
Local Opaque evaluate Yi guestAst.
  Lemma ordinary_dispatch_interval input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first(owns:word 64->N->Prop)packet stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz s -> (forall world hp,Ya5 start world ->Yn s hp ->w2n hp<=w2n Yy -> (forall key,List.In key Yi7 ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ forall a,w2n world<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->evaluate(Yz,s)=(None,t) -> (forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->YbV bs tx log bo arr floor ->let Live:=Qwg.live_child_cache bo arr pl rows n bs cell msg tx log buf dir floor fence first packet stop owns start in Live s ->Live t.
Proof.
intros D start M0 Site Frame Call Sub(BLg&LBo&BoArr&TxEnd&Low)Live(Reg&Cold&Cache).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Reg as(G&Cat).
pose proof G as(hp&old&fresh&warm&L).
change(YHg s bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H&Al&Max&BL&TL&MF&Fst&Limit&Bs&TG&Block&Tx&Warm&Gr&ND&Bounds).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;right;right;right;right;right;auto).
pose proof Cache as(world&item&owner&size&_&_&_&_&Work&Place&CLive&_).
pose proof CLive as(h&Ptr&_&_&_&Name& (_&Slot) &_&Room&_).
pose proof Place as(lo&hi&_&tab&_&_&_&_&Eq&Limit0&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
destruct(Frame world hp Work H Max)as(Keys&W).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
assert(Stop:Yn t hp)by(unfold Yn;rewrite Keys by(cbn;tauto);exact H).
pose proof(Yap _ _(proj1 ws_pointer_after_init)(Yz,s)(proj1 M)eq_refl _ _ Call)as Ws.
destruct(packet_interval start s t hp hp bs pl rows n bo arr tx log buf msg fence first packet owns world H Stop Al(conj(N.le_refl _)Max)Dom Byte(Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))Ws Name(fun a Bound End=>W a ltac:(lia)End)G Cold Cache)as(GroupT&ColdT&CacheT).
split;[split;[exact GroupT|]|exact(conj ColdT CacheT)].
assert(RowWords:forall items,Ydc s hp owns items ->forall a,YiD bs tx msg items a ->memory t a=memory s a).
{ intros items Group a[C|[C|[C|(r&b&len&R&Seg&C)]]];unfold YA in C;try solve[apply W;lia].
destruct(proj1 Group r R)as(Ready&Apart).
pose proof(Yeqk s hp r bs b len Ready Seg(Apart _ _ b len Prefix Seg)).
destruct Ready as(Base&_&Str&Ready0).
pose proof(YcF s hp _ _ _ _ Ready0 Base Str b len Seg).
apply W;lia. }
refine(Yeqe s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet)hp hp old fresh warm M Cat L _ Stop(N.le_refl _) (Keys(strlit "bal_accounts")ltac:(cbn;tauto)) (Keys(Yaf false)ltac:(cbn;tauto))Dom Byte _ _).
+intros a[C|[C|[C|(r&b&len&In&S&C)]]];apply(RowWords _ Gr);[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now left|auto].
+intros ps rs zs Dir Floors b len Piece a C.
pose proof(YnP _ _ _ _ _ _ Dir b len Piece);destruct Dir as(_&_&_&_&_&Lists).
pose proof(Yvq s hp dir ps rs zs floor Lists Floors b len Piece).
unfold YA in C;apply W;lia.
+intros ix IxName Ready Start b len Seg a C.
pose proof(Ydn s hp ix b len Ready Seg).
unfold YA in C;apply W;lia.
Qed.
Lemma ordinary_memory_dispatch input ctxt s0 k head pre s t lower v bs pl rows n bo arr tx log buf cell dir floor msg fence first(owns:word 64->N->Prop)packet stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->reached driver head Yz s ->Qbr.driver_prefix head pre ->lower+1<=clock pre ->Yl s=Yl pre ->YbX start pre ->Ycp s ->Ym8 s v ->eval s Yar=Some(ValWord(n2w v)) ->evaluate(Yz,s)=(None,t) -> (forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->YbV bs tx log bo arr floor ->let Live:=Qwg.live_child_cache bo arr pl rows n bs cell msg tx log buf dir floor fence first packet stop owns start in Live s ->Live t.
Proof.
intros D start M U P Root At Prefix Cut Eq Bank Stack Kind Fetch Call Sub Bounds Live R.
refine(ordinary_dispatch_interval input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet stop D M(reached_trans _ _ _ _ _ _ Root At)_ Call Sub Bounds R).
intros world hp(Front&_)H Lim.
destruct(YiMN input ctxt s0 k head pre s t lower v hp D M U P Root At Prefix Cut Eq Bank H Lim Stack Kind Fetch Call)as(_&Keys&W).
split;[exact Keys|intros;apply W;lia].
Qed.
Lemma ordinary_arithmetic_dispatch input ctxt s0 k s t op bs pl rows n bo arr tx log buf cell dir floor msg fence first(owns:word 64->N->Prop)packet stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz s ->Ycp s ->Yk0 op ->eval s Yar=Some(ValWord(w2w op)) ->evaluate(Yz,s)=(None,t) -> (forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->YbV bs tx log bo arr floor ->let Live:=Qwg.live_child_cache bo arr pl rows n bs cell msg tx log buf dir floor fence first packet stop owns start in Live s ->Live t.
Proof.
intros D start M Site Stack Ar Fetch Call Sub Bounds Live R.
refine(ordinary_dispatch_interval input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet stop D M Site _ Call Sub Bounds R).
intros world hp(_&_& (digits&Ptr&Bound) &_)H Lim.
assert(Dig:Yh6 start world).
{ intros q Q;assert(q=digits)by exact(Yde _ digits q Ptr Q);subst q;exact Bound. }
destruct(YgJR input ctxt s0 k s t op world D M Site Ar Fetch Call Dig Stack)as(_&Keys&_&_&W).
split;[exact Keys|intros;apply W;change(w2n hp<=scratchStart)in Lim;lia].
Qed.
End QceH.
Module QceI.
Import Qfk Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaC QZ QT Qiq QQ Qac Qab QJ QN Qar Qae.
Open Scope N_scope.
Import Qa7 QaQ QaT.
Import QcF QbOW QcZn Qat QaC QvH.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qau QcC QxR Qoh Qhb.
Import Parameters.
Import QcdY QcDN Qb3 QjQ.
Import QZ6 QbVe QcPY Qdw QaF Qwg QhU Qag Qb9 QbM QG.
Local Opaque evaluate Yi.
Lemma ordinary_blockhash start(s t:S)bs pl rows n bo arr tx log buf cell dir floor msg fence first(other:word 64->N->Prop)packet stop:mapped start ->reached QG.entry_call start Yz s ->Ycp s ->eval s Yar=Some(ValWord(n2w 64)) ->evaluate(Yz,s)=(None,t) -> (forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->other x len) ->YbV bs tx log bo arr floor ->let Live:=Qwg.live_child_cache bo arr pl rows n bs cell msg tx log buf dir floor fence first packet stop other start in Live s ->Live t.
Proof.
intros M0 Site(ev&rec&Fr&Small&Space&Stack)Fetch Call Sub Geo Live((More&Cat) & (world&item&Gaps&Place&Cache&Journal&Group) & (u&q&owns&bytes&Region&MsgGap&Owned&End&Work&Placed&L&Gap&Apart&Tables)).
destruct(live_cache_unique s world item u q Cache L)as(-> & ->).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof More as(hp&os&fs&warm&H&Al&Max&BL&TL&MF&Fst&Limit&Bs&_).
change(w2n hp<=scratchStart)in Max.
destruct(YgJH start s t ev rec _ bs M0 Site ancestor_byte_checked Fetch Fr Small Space Stack Bs ltac:(lia)Call)as(St&Keys&W).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
assert(Transfer:forall X,(forall b len,other b len ->X b len) ->YZ s bs tx msg fence first X ->YbB t bs pl rows n bo arr tx log buf cell dir floor msg fence first X packet(w2n stop-w2n packet)).
{ intros X Covered R.
exact(YiFk s t bs pl rows n bo arr tx log buf cell dir floor msg fence first X packet(w2n stop-w2n packet)M(conj R Cat) (fun b len B=>Covered _ _(Sub b len B))Geo Keys Dom Byte W). }
split;[exact(Transfer other(fun _ _ O=>O)More)|].
assert(Frame:forall X,YZ s bs tx msg fence first X ->YZ t bs tx msg fence first X).
{ intros X RT.
pose proof(YiM s bs tx msg fence first other X More RT)as Both.
exact(YdZ t bs tx msg fence first _ X(fun _ _ O=>or_intror O) (proj1(Transfer _(fun _ _ O=>or_introl O)Both))). }
pose proof Cache as(h&Ptr&_&_&Low&Old).
pose proof(Yde s hp h H Ptr)as ->.
pose proof Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Room&_).
pose proof Old as(_& (_&Slot) &_&Fit&Ready).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(P:Ych t world bs).
{ exists lo,hi;split;[exact Min|].
apply(YrD s t world bs lo hi(Yq item)Forest Eq Fit).
intros;apply W;unfold YQy;lia. }
assert(New:Yaz t world item).
{ assert(Top:Yn t hp)by(unfold Yn;rewrite Keys by(cbn;tauto);exact H).
pose proof(Yap _ _(proj1 ws_pointer_after_init)(Yz,s)(proj1 M)eq_refl _ _ Call)as Ws.
exists hp;refine(conj Top(conj Al(conj Max(conj Low(YiR s t hp hp world item Old(N.le_refl _)Ws Dom Byte _))))).
intros b len a Reg C;unfold YA in C.
destruct Reg as[(-> & ->)|Seg].
- apply W;unfold YQy;lia.
- pose proof(Ydn s hp item b len Ready Seg).
pose proof(Gap b len Seg);destruct Geo as(Bl&Lb&Ba&_).
apply W;unfold YQy;lia. }
split.
+exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(Frame _ Group))))).
+exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj P(conj New(conj Gap(conj Apart(Frame _ Tables)))))))).
Qed.
End QceI.
Module QceJ.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QrL QaC QhH QbM Qgf QbW Qat Qeo Qag Qb4b Qdw Qeh QaF Qa8 Qaz0 QyM Qey QQ Qac Qb9 QJ QcF Qaz5 Qvm QVq Qbi QaL QN Qar QG Qay Qbx Qgb Qae QbEE.
Open Scope N_scope.
Local Example tload_keeps_bs:keeps_key(strlit "bs")Ydu Yz=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Import Qfk QbW Qeh Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaC QZ QT Qiq Qey QQ Qac Qab QJ QaL QN Qar Qae.
Open Scope N_scope.
Import Qbi Qa7 QaQ QaT.
Import Qaz5 QcF QbOW QcZn Qat QaC QvH.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qau QcC QxR Qoh Qhb.
Import Parameters.
Import QcdY QcDN Qb3 QjQ.
Import QZ6 Qdw QaF Qwg QhU Qag Qb9 QbM QG.
Local Opaque evaluate Yi.
Import QcJu.
Theorem ordinary_key_window input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first(owns:word 64->N->Prop)packet bytes:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz s -> (forall hp,Yn s hp ->w2n hp<=scratchStart ->Ycp s ->Ycp t/\ (forall key,List.In key Yi7 ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ forall a,w2n bs<=w2n a ->(w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a) ->w2n a+8<=w2n hp ->memory t a=memory s a) ->evaluate(Yz,s)=(None,t) -> (forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->w2n(YD bs)+64<=w2n arr+128 ->YbV bs tx log bo arr floor ->YbB s bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes ->Ycp s ->YbB t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes.
Proof.
intros D start M0 Site Frame Call Sub End(_&_&_&TxEnd&Low)Reg Stack.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Reg as(G&Cat).
pose proof G as(hp&old&fresh&warm&L).
change(YHg s bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H&Al&Max&BL&TL&MF&Fst&Limit&Bs&TG&Block&Tx&Warm&Gr&ND&Bounds).
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;right;right;right;right;right;auto).
assert(Own:owns(YD bs)64)by(apply Sub;left;apply active_key_region).
assert(Lower:w2n bs+80<=w2n(YD bs))by(apply YlJ;lia).
change(w2n hp<=scratchStart)in Max.
destruct(Frame hp H Max Stack)as(Post&Keys&W).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
assert(Stop:Yn t hp)by(unfold Yn;rewrite Keys by(cbn;tauto);exact H).
assert(RowWords:forall items,Ydc s hp owns items ->forall a,YiD bs tx msg items a ->memory t a=memory s a).
{ intros items Group a[C|[C|[C|(r&b&len&R&Seg&C)]]];unfold YA in C;try solve[apply W;lia].
destruct(proj1 Group r R)as(Ready&Apart).
pose proof(Yeqk s hp r bs b len Ready Seg(Apart _ _ b len Prefix Seg)).
pose proof(Apart _ _ b len Own Seg)as Far;unfold YU in Far.
destruct Ready as(Base&_&Str&Ready0).
pose proof(YcF s hp _ _ _ _ Ready0 Base Str b len Seg).
apply W;lia. }
split.
- destruct(YAc s bs tx msg fence first hp owns G H)as(os&fs&ws&_&_&_&Group&Recover).
exact(Recover t hp Stop Al(conj(N.le_refl _)Max) (Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))Dom Byte(RowWords _ Group)).
- refine(Yeqe s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp hp old fresh warm M Cat L _ Stop(N.le_refl _) (Keys(strlit "bal_accounts")ltac:(cbn;tauto)) (Keys(Yaf false)ltac:(cbn;tauto))Dom Byte _ _).
+intros a[C|[C|[C|(r&b&len&In&S&C)]]];apply(RowWords _ Gr);[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now left|auto].
+intros ps rs zs Dir Floors b len Piece a C.
pose proof(YnP _ _ _ _ _ _ Dir b len Piece);destruct Dir as(_&_&_&_&_&Lists).
pose proof(Yvq s hp dir ps rs zs floor Lists Floors b len Piece).
unfold YA in C;apply W;lia.
+intros ix Name Ready Start b len Seg a C.
pose proof(Ydn s hp ix b len Ready Seg).
unfold YA in C;apply W;lia.
Qed.
Lemma ordinary_tload input ctxt s0 k(s t:S)bs pl rows n bo arr tx log buf cell dir floor msg fence first(other:word 64->N->Prop)packet stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz s ->Ycp s ->eval s Yar=Some(ValWord(n2w 92)) ->evaluate(Yz,s)=(None,t) -> (forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->other x len) ->w2n(YD bs)+64<=w2n bo ->YbV bs tx log bo arr floor ->let Live:=Qwg.live_child_cache bo arr pl rows n bs cell msg tx log buf dir floor fence first packet stop other start in Live s ->Live t.
Proof.
intros D start M0 Site(ev&rec&Fr&Small&Space&Stack)Fetch Call Sub KeyBo Geo Live((More&Cat) & (world&item&Gaps&Place&Cache&Journal&Group) & (u&q&owns&bytes&Region&MsgGap&Owned&End&Work&Placed&L&Gap&Apart&Tables)).
destruct(live_cache_unique s world item u q Cache L)as(-> & ->).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof More as(hp&os&fs&warm&H&Al&Max&BL&TL&MF&Fst&Limit&Bs&_).
change(w2n hp<=scratchStart)in Max.
pose proof Geo as(Bl&Lb&Ba&TxEnd&Floor).
assert(Lower:w2n bs+80<=w2n(YD bs))by(apply YlJ;change(w2n bs<=scratchStart);lia).
destruct(YLx input ctxt s0 k s D Site)as(bs0&kb&A&B&Key&Before).
rewrite Bs in B;injection B as<-.
assert(Sk:forall q u,reached Yz s q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros q u R;destruct(YkZ input ctxt s0 k s q u D Site R)as(b' &B' &K').
rewrite(proj2(Yaj _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 M)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as<-;exact K'. }
destruct(Y8P input ctxt s0 k s t ev rec kb(YD bs)D Site Fetch Fr Small Space Stack Key Sk ltac:(lia)ltac:(lia)Call)as(St1&Keys&W).
pose proof Cache as(_&_&_&_&_&World&_).
pose proof(proj2(Yhyn input ctxt s0 k s world kb D Site World Key))as BeforeWorld.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
assert(Transfer:forall X,(forall b len,other b len ->X b len) ->YZ s bs tx msg fence first X ->YbB t bs pl rows n bo arr tx log buf cell dir floor msg fence first X packet(w2n stop-w2n packet)).
{ intros X Covered R.
refine(ordinary_key_window input ctxt s0 k s t bs pl rows n bo arr tx log buf cell dir floor msg fence first X packet(w2n stop-w2n packet)D M0 Site _ Call(fun b len B=>Covered _ _(Sub b len B))ltac:(lia)Geo(conj R Cat) (ex_intro _ ev(ex_intro _ rec(conj Fr(conj Small(conj Space Stack)))))).
intros top Top Bound _;split;[exists ev,rec;exact(conj Fr(conj Small(conj Space St1)))|split;[exact Keys|]].
intros a X0 Y Z;apply W;[unfold YUK;lia|lia]. }
split;[exact(Transfer other(fun _ _ O=>O)More)|].
assert(Frame:forall X,YZ s bs tx msg fence first X ->YZ t bs tx msg fence first X).
{ intros X RT.
pose proof(YiM s bs tx msg fence first other X More RT)as Both.
exact(YdZ t bs tx msg fence first _ X(fun _ _ O=>or_intror O) (proj1(Transfer _(fun _ _ O=>or_introl O)Both))). }
pose proof Cache as(h&Ptr&_&_&Low&Old).
pose proof(Yde s hp h H Ptr)as ->.
pose proof Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Room&_).
pose proof Old as(_& (_&Slot) &_&Fit&Ready).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(P:Ych t world bs).
{ exists lo,hi;split;[exact Min|].
apply(YrD s t world bs lo hi(Yq item)Forest Eq Fit).
intros;apply W;unfold YUK;lia. }
assert(New:Yaz t world item).
{ assert(Top:Yn t hp)by(unfold Yn;rewrite Keys by(cbn;tauto);exact H).
pose proof(Yap _ _(proj1 ws_pointer_after_init)(Yz,s)(proj1 M)eq_refl _ _ Call)as Ws.
exists hp;refine(conj Top(conj Al(conj Max(conj Low(YiR s t hp hp world item Old(N.le_refl _)Ws Dom Byte _))))).
intros b len a Reg C;unfold YA in C.
destruct Reg as[(-> & ->)|Seg].
- apply W;unfold YUK;lia.
- pose proof(Ydn s hp item b len Ready Seg).
pose proof(Gap b len Seg).
apply W;unfold YUK;lia. }
split.
+exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(Frame _ Group))))).
+exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj P(conj New(conj Gap(conj Apart(Frame _ Tables)))))))).
Qed.
End QceJ.
Module QceK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbWc QbWV QT QcX FrameIterationWork Qa5 Qbr QaR QaI QaB QJ Qab QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QcM Qj5 QbZ QdY Qjb QhE QcT QgB QdQ QcX Qaj.
Lemma YikJ {F}(start pre x:state 64 F):Yl x=Yl pre ->clock x<=clock pre ->YbX start pre ->YbX start x.
Proof.
intros Same Time(ev&rec&tail&root&stack&Ex&Nested&Chain&Launch&Banks&Buf&fp&Ptr&Saved).
assert(M:memory x=memory pre)by exact(f_equal(@memory 64 F)Same).
assert(G:globals x=globals pre)by exact(f_equal(@globals 64 F)Same).
assert(MG:Yx x=Yx pre)by(unfold Yx;now rewrite M,G).
exists ev,rec,tail,root,stack;refine(conj(Yey pre x ev rec MG Ex)(conj Nested(conj _(conj _(conj _(conj(Yed pre x ev MG Buf)_)))))).
- refine(YaxZ pre x ev rec _(fun _=>True)Chain _ _);[intros f I i K;exact Logic.I|intros;now rewrite M].
- refine(YbM8 start pre x root rec stack Launch Time _);unfold YbM7;rewrite M;auto.
- now rewrite M.
- exists fp;now rewrite G,M.
Qed.
  Lemma YikK {F}(start head pre x:state 64 F) (L:state 64 F->Prop)lower:live_history L head pre ->Yan Yaq pre=true ->lower+1<=clock pre -> (forall u,live_history L head u ->Yan Yaq u=true ->lower+1<=clock u ->YbX start u) ->Qbr.driver_prefix head x ->Yan Yaq x=true ->Yl x=Yl pre ->YbX start x.
Proof.
intros Hist On Cut Heads Past Active Same.
destruct(N.le_ge_cases(clock x)(clock pre))as[Late|Early].
- exact(YikJ start pre x Same Late(Heads pre Hist On Cut)).
- assert(Trace:forall u,live_history L head u ->layout_trace head(live_history L head)u).
{ intros u H;induction H;[constructor|eapply layout_next;eassumption]. }
exact(Heads x(YgL4 head _ pre x(Trace pre Hist)Past Hist Early)Active ltac:(lia)).
Qed.
Lemma YikL {F}(x a ep b:state 64 F):Yan Yaq x=true ->0<clock b ->evaluate(Ye2,YaX(dec_clock x))=(None,a) ->evaluate(QdQ.epilogue_call,a)=(None,ep) ->evaluate(Yf8,ep)=(None,b) ->Yan Yaq(YcU(dec_clock x)b(strlit "done"))=true.
Proof.
intros On Time Sel Epi Arm.
pose proof(YeJ(strlit "go") (Ye2,YaX(dec_clock x))ltac:(vm_compute;reflexivity)_ _ Sel(or_introl eq_refl))as K1.
pose proof(YeJ(strlit "go") (QdQ.epilogue_call,a)ltac:(vm_compute;reflexivity)_ _ Epi(or_introl eq_refl))as K2.
pose proof(YeJ(strlit "go") (Yf8,ep)ltac:(vm_compute;reflexivity)_ _ Arm(or_introl eq_refl))as K3.
set(y:=YcU(dec_clock x)b(strlit "done")).
assert(G:FLOOKUP(locals y)(strlit "go")=FLOOKUP(locals x)(strlit "go")).
{ unfold y,YcU;cbn[set_locals locals];rewrite YcLV;destruct(decide(strlit "done"=strlit "go"));[discriminate|].
cbn[snd]in K1,K2,K3;rewrite K3,K2,K1.
exact(Yg7(dec_clock x)(strlit "done")(ValWord(n2w 0))(strlit "go")ltac:(discriminate)). }
assert(Guard:eval y Yaq=eval x Yaq)by(unfold Yaq;cbn[eval];now rewrite G).
unfold Yan in*;rewrite Guard;destruct(eval x Yaq)as[[[w]| | ]|];try discriminate.
apply Bool.andb_true_iff in On as(T&_);apply Bool.andb_true_iff;split;[exact T|].
apply Bool.negb_true_iff,N.eqb_neq;change(clock b<>0);lia.
Qed.
End QceK.
Module QceL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qjv QbWV QT QU QcX Qcn FrameIterationWork Qa5 Qcs Qbr QaR QQ QaI Qac QaA QaB Qbpu QJ Qab QN Qap.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QcM QhE QlO QceK QbwD QcX QgB QdQ Qeu Q7N QG.
Import SourceSemantics Parameters.
Lemma YikM start(head mid ep b:state 64 HostMemory.HostMemory)L lower:mapped head ->reached QG.entry_call start driver head ->YwB start lower ->reached driver head Ybq mid ->Ya mid(strlit "done")(n2w 1) ->evaluate(Ybq,mid)=(None,b) ->lower+1<=clock b ->YdR L head mid lower -> (forall u,live_history L head u ->Yan Yaq u=true ->lower+1<=clock u ->YbX start u) ->evaluate(QdQ.epilogue_call,mid)=(None,ep) ->evaluate(Yf8,ep)=(None,b) ->exists x z j,Qbr.driver_prefix head x/\Yan Yaq x=true/\ evaluate(YR,dec_clock x)=(None,z) /\Yan Yaq z=true/\ clock z=clock b/\Yl b=Yl z/\YbE(dec_clock x)z j/\ Yl mid=Yl x/\evaluate(Ye2,YaX(dec_clock x))=(None,mid) /\ YbX start x/\YiJP x.
Proof.
intros M Root Clean Hit Done Run Time(pre&Prev&OnPre&Cut&Same&Hist)Heads Epi Arm.
destruct(Yh2J head mid(proj1 M)Hit)as(x&Past&On&Sel).
set(z:=YcU(dec_clock x)b(strlit "done")).
assert(Step:evaluate(YR,dec_clock x)=(None,z)).
{ unfold z.
change YR with(Dec(strlit "done")One(panLang.Const(n2w 0))(Seq Ye2 Ybq)).
rewrite evaluate_eqn;cbn[evaluate_body eval].
rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate.
lazymatch goal with|-context[evaluate(Ye2,?st)]=>change(evaluate(Ye2,st)=(None,mid))in Sel end.
rewrite Sel,Run;rewrite(proj2(bool_decide_spec _)eq_refl);reflexivity.
}
destruct(YaD YF YR(dec_clock x))as(j&W).
pose proof(YhEE(dec_clock x)z mid j(proj1(path_mapped _ _ _ _ M(Yck head x Past)))Step W Sel Done)as Work.
pose proof Work as(mid' &u&n&Sel' &_&Frame&_).
rewrite Sel in Sel';injection Sel' as<-.
change(Yl mid=Yl x)in Frame.
pose proof(YikK start head pre x L lower Hist OnPre Cut Heads Past On(eq_trans(eq_sym Frame)Same))as Bank.
assert(Next:Yan Yaq z=true)by exact(YikL x mid ep b On ltac:(lia)Sel Epi Arm).
pose proof(proj1(Clean head x z j Root Past On Step Next Work Time Bank))as Saved.
exists x,z,j;exact(conj Past(conj On(conj Step(conj Next(conj eq_refl(conj eq_refl(conj Work(conj Frame(conj Sel(conj Bank Saved)))))))))).
Qed.
End QceL.
Module QceM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbWV QT FrameIterationWork Qa5 Qbr QaR QaI QJ Qab QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QcM QhE QlO QgB QG.
Import SourceSemantics Parameters.
Import QKQ Qcw Qb9 Qcp QaG.
Lemma YikN {F}(s t u:state 64 F):child_run YHJ s Qcw.finish_body t ->child_run YHJ s Qcw.finish_body u ->t=u.
Proof.
intros A B;inversion A;subst;inversion B;subst;match goal with|H:QJ.entry_call s ?f ?args _ ?ls _,K:QJ.entry_call s ?f ?args _ ?ls' _|- _=>destruct(YecZ s f args _ _ _ _ _ _ H K)as(_&Eq&_);congruence end.
Qed.
Lemma YikO {F}(start y z:state 64 F):YbX start y ->Yl y=Yl z ->Ycp z.
Proof.
intros(ev&rec&tail&root&stack& (Start&_&e&r&A&C&Fr&Lo&Hi&_) &_)Same.
pose proof Start as(A' &C' &_).
unfold YE in A,A';rewrite A in A';injection A' as<-.
rewrite C in C';injection C' as<-.
exists e,r;refine(conj Fr(conj Lo(conj Hi _))).
change(Ya6(Yl z)e r);rewrite<-Same;exact Start.
Qed.
End QceM.
Module QceN.
Import QmJ.
Import QU Qkd SiteTracker.
Import Qwx QcP8 Qjx QlG Qto QT Qef Qad Qae.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qeu Qbxb Qbvr Qbzk QcM QZ Qgi Qaa Qcn FrameIterationWork Qa5 Qao Qah Qcs Qbr QaR QQ QaI QbF Qac Qai QJ QcQ4 QY QN QG Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import SiteTracker Qjk QiV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qeu QcM QZ QdQ Qgi Qcw Qgc QcX Qcn FrameIterationWork Qa5 Qao QaG QaP Qcs QaU QaX Qbr QaR QaI Qb8 Qai QJ Qab QcQe QcQ8 QcQA QY QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import Qh7 QcP Qxy QBC Qs2 Qjy QhA QgZ Qaa Qcs Qb8 Qcq QAm Qef Qto Qa3 Qcw QQ QG.
Local Opaque evaluate Yi.
  Lemma YikP input ctxt s0 k cut head(x y:state 64 HostMemory.HostMemory)j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgR start(cut+1) ->YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->YwB start cut ->reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->YbE(dec_clock x)y j ->cut+1<=clock y ->YbX start x ->exists mid ep en child rec parent prev rv z,evaluate(Ye2,YaX(dec_clock x))=(None,mid) /\ evaluate(QdQ.epilogue_call,mid)=(None,ep) /\ child_run YmS(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcw.finish_body en/\ evaluate(Qcw.finish_body,en)=(Some(panSem.Return rv),z) /\Yl y=Yl z/\ YFf en child rec parent prev/\Yj en parent 216=panSem.Word(n2w 0) /\ (forall sn mid,lreach(Yh guestFn_finish_child)en YcA sn ->Yl sn=Yl en ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(YcA,sn)=(None,mid) ->Yj mid parent 216=panSem.Word(n2w 0)).
Proof.
intros D start Layout U P Res H Pre On Run Ony Step Low Bx.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(SO&SM&CB).
set(lower:=cut+1)in*.
destruct Bx as(child&rec&tail&root&stack&Ex&N&Ch&L&Pk&PB&fp&Fm&Buf).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Loop:reached QG.entry_call start Yb7 x)by exact(reached_trans _ _ _ _ _ _ H(Yck head x Pre)).
destruct(Ye8 x On)as(w&G&Pos&Cl).
assert(Iter:reached QG.entry_call start YR(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl)).
assert(Late:lower+1<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Bound;change(clock y<=clock x-1)in Bound;lia).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
assert(Act:Ymw y)by(destruct(Ye8 y Ony)as(w' &G' &Pos' &_);exists w';split;assumption).
destruct(Yg7d(dec_clock x)y j(proj1 Mx)Run Act Step)as(mid&ep&en&AtMid&Frame&Sel&Epi&Route&Edge&Visit&Before&Out).
assert(Ven:reached QG.entry_call start Qcw.finish_body en)by exact(reached_trans _ _ _ _ _ _ Iter Visit).
destruct(Y0x input ctxt s0 k lower head x ep en D Layout Late H Pre On Iter Route Edge)as(Hi&Keys).
pose proof Ex as((Act0&Cur0&_&_) &_& (ev1&rec1&Act1&Cur1&Fr1&Rlo&Rhi1&SW)).
assert(E1:rec1=rec)by(change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec))in Cur0;rewrite Cur0 in Cur1;injection Cur1 as ->;reflexivity);subst rec1.
assert(E2:ev1=child)by(unfold YE in*;rewrite Act0 in Act1;injection Act1 as ->;reflexivity);subst ev1.
assert(CurEn:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(Keys(strlit "cur_cont"))by(cbn;tauto);exact Cur0).
destruct(YZZ start en rec(proj1 M)Ven CurEn)as(kd&G16&Nz).
assert(K:Yj x rec 16<>Word(n2w 0)).
{ intros Z;apply Nz;destruct Fr1 as(_&FrH&_).
assert(Bd:w2n rec+16<dimword 64)by(assert(E:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia).
assert(Hc:memory en(rec+n2w 16)%w=memory(dec_clock x)(rec+n2w 16)%w)by(apply Hi;rewrite Yo by exact Bd;change(w2n Yy)with scratchStart;lia).
unfold Yj in G16;rewrite Hc in G16;change(memory x(rec+n2w 16)%w=Word kd)in G16;unfold Yj in Z;rewrite Z in G16;injection G16 as<-;reflexivity. }
destruct(Yg6i x child rec tail root stack fp Ex N Ch Pk Fm Buf K)as(parent&prev&rest&base&sp&cap& -> &Ord&Ev&Cr&Mr&R8&G0&Fc&Fp&Gap&Gp&Sc&PlP&B&S&C&Rm&Lim&Stop&End&PBp&Fpl&Rlo' &Rhi).
pose proof(SO parent rec Cr Mr)as SOx.
assert(RfMake:forall ep en r z,follows_route YwW YR(dec_clock x)YmS(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run YmS(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcw.finish_body en ->reached QG.entry_call start Qcw.finish_body en ->evaluate(Qcw.finish_body,en)=(r,z) ->lower<=clock z ->YqJ en child).
{ intros ep0 en0 r0 z0 Route0 Edge0 Ven0 Run0 L0.
destruct(Y0x input ctxt s0 k lower head x ep0 en0 D Layout Late H Pre On Iter Route0 Edge0)as(Hi0&Keys0).
pose proof(evaluate_clock _ _ _ _ Run0)as Bound;apply(YiER input ctxt s0 k lower en0 child D Layout ltac:(lia)Ven0);[|exact Fc].
unfold YE;rewrite(Keys0(strlit "ev"))by(cbn;tauto);exact Ev. }
assert(RcMake:forall ep en r z,follows_route YwW YR(dec_clock x)YmS(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run YmS(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcw.finish_body en ->reached QG.entry_call start Qcw.finish_body en ->evaluate(Qcw.finish_body,en)=(r,z) ->lower<=clock z ->forall sn mid,lreach(Yh guestFn_finish_child)en YcA sn ->Yl sn=Yl en ->evaluate(YcA,sn)=(None,mid) ->YqJ mid child).
{ intros ep0 en0 r0 z0 Route0 Edge0 Ven0 Run0 L0.
destruct(Y0x input ctxt s0 k lower head x ep0 en0 D Layout Late H Pre On Iter Route0 Edge0)as(Hi0&Keys0).
assert(Cur0':FLOOKUP(globals en0)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(Keys0(strlit "cur_cont"))by(cbn;tauto);exact Cr).
apply(YiEZ input ctxt s0 k lower en0 z0 r0 child D rec Layout Cur0' Rlo ltac:(lia)U P Ven0 Run0 L0);[|exact Fc].
unfold YE;rewrite(Keys0(strlit "ev"))by(cbn;tauto);exact Ev. }
assert(Ord8:Yek(w2n(rec+n2w 8)%w)(globals x)).
{ pose proof Ex as((_&_&_& (b9&sp9&c9&fp9&top9&_&_&_&_&_&_&_&T9&F9&_&Fo9&_)) & (bb9&cc9&top8&_&_&T8&Le8&_) &_).
rewrite T9 in T8;injection T8 as<-.
assert(E8:scratchEnd<dimword 64)by(vm_compute;reflexivity).
exists fp9,top9;split;[exact F9|split;[exact T9|rewrite Yo by lia;lia]]. }
assert(R216:Yj x parent 216=panSem.Word(n2w 0))by exact(proj1 SOx).
assert(CrMake:forall ep en r z,follows_route YwW YR(dec_clock x)YmS(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run YmS(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcw.finish_body en ->reached QG.entry_call start Qcw.finish_body en ->evaluate(Qcw.finish_body,en)=(r,z) ->lower<=clock z -> (forall sn mid,lreach(Yh guestFn_finish_child)en YcA sn ->Yl sn=Yl en ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(YcA,sn)=(None,mid) ->Yg1 mid parent/\YrO mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yj mid parent 16=Yj en parent 16/\Yj mid parent 232=Yj en parent 232/\Yj mid parent 8=Yj en parent 8)).
{ intros ep0 en0 r0 z0 Route0 Edge0 Ven0 Run0 L0.
destruct(Y0x input ctxt s0 k lower head x ep0 en0 D Layout Late H Pre On Iter Route0 Edge0)as(Hi0&Keys0).
assert(Cur0':FLOOKUP(globals en0)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(Keys0(strlit "cur_cont"))by(cbn;tauto);exact Cr).
apply(YiEa input ctxt s0 k lower en0 z0 r0 child parent prev D rec Layout Cur0' Rlo ltac:(lia)U P Ven0 Run0 L0).
- unfold YE;rewrite(Keys0(strlit "ev"))by(cbn;tauto);exact Ev.
- exact Fc.
- exact Fp.
- lia.
- exact(Yg7m(dec_clock x)en0 parent rec Hi0 Keys0 Fp Rlo Rhi PlP).
- left;unfold Yj;rewrite(Yg7k(dec_clock x)en0 parent rec Hi0 Fp Rlo Rhi 216 ltac:(lia));exact R216. }
pose proof(Ybs x parent 144)as R144.
assert(Shared:forall r z,evaluate(Qcw.finish_body,en)=(r,z) ->Yah r ->lower<=clock z ->YFf en child rec parent prev/\Yg7Z en).
{ intros r z FRun Fl Lz.
destruct(CB child rec parent prev Ev Cr Mr R8 mid ep en r z AtMid Frame Sel Epi Route Edge Ven Before FRun Fl Lz)as(Mg&CMg&IC).
exact(let RC:=RcMake ep en r z Route Edge Ven FRun Lz in let Cr8:=CrMake ep en r z Route Edge Ven FRun Lz in let RF:=RfMake ep en r z Route Edge Ven FRun Lz in let Cr2:=fun sn mid L Fr Chd Rn=>match Cr8 sn mid L Fr Chd Rn with conj A(conj B(conj C0(conj D(conj E8 _))))=>conj A(conj B(conj C0(conj D E8)))end in let Cr0:=fun sn mid L Fr Chd Rn=>match Cr2 sn mid L Fr Chd Rn with conj A(conj B(conj C0(conj D _)))=>conj A(conj B(conj C0 D))end in let EF:=YiEQ input ctxt s0 k lower head x en ep child rec parent prev _(n2w 0)base sp cap fp D Layout Late H Pre On Iter Route Edge Ven Rlo Rhi Ord Ev Cr Mr G0 Fc Fp Gap Gp Sc PlP R144 R216(or_introl eq_refl)B S C Rm Lim Stop End SOx PBp Fm Fpl Mg Cr0 CMg RF RC IC in conj EF(YggH en child rec parent prev EF Cr2)). }
destruct Out as[(rv&z&FRun&Fz&Cz)|(exn&z&Raised&_&Ck)].
- exists mid,ep,en,child,rec,parent,prev,rv,z.
refine(conj Sel(conj Epi(conj Edge(conj FRun(conj Fz(conj(proj1(Shared _ _ FRun Logic.I ltac:(lia)))_)))))).
assert(Zero:Yj en parent 216=panSem.Word(n2w 0)).
{ unfold Yj;rewrite(Yg7k(dec_clock x)en parent rec Hi Fp Rlo Rhi 216 ltac:(lia));exact R216. }
split;[exact Zero|];intros sn last Sn Fs Chd Last.
assert(ActEn:YE en child)by(unfold YE;rewrite(Keys(strlit "ev"))by(cbn;tauto);exact Ev).
assert(Child:Ya sn(strlit "child")child)by(unfold Ya;rewrite Chd;exact ActEn).
assert(Addr:w2n(parent+n2w 216)%w=w2n parent+216)by exact(Qto.frame_offset parent 216 Fp ltac:(lia)).
pose proof(f_equal(@memory _ _)Fs)as Mem;change(memory sn=memory en)in Mem.
destruct(classic(Ya sn(strlit "kind")(n2w 2)))as[Create|Other].
+assert(Llast:lower<=clock last)by(pose proof(YiEU _ _ _ _ Sn _ _ _ _ FRun Last);lia).
destruct(YgMf input ctxt s0 k lower en sn last child rec D Layout Ven ActEn CurEn Rlo Fc(Yaa _ _ _ _ Sn)Fs Child Create Last Llast)as(_&Keep&_).
unfold Yj;rewrite(Keep(parent+n2w 216)%w ltac:(lia)ltac:(right;lia)),Mem;exact Zero.
+rewrite(YdCx sn last Other Last);unfold Yj;rewrite Mem;exact Zero.
- exfalso;exact(Yg7a en z exn(path_mapped _ _ _ _ M Ven) (proj2(Shared _ _ Raised eq_refl ltac:(lia)))Raised).
Qed.
End QceN.
Module QceO.
Import QT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgi FrameIterationWork Qa5 Qao Qbr QaR QaI QbF QJ QN.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Import SiteTracker QiV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qgi Qcw FrameIterationWork Qa5 Qao QaP QaX Qbr QaR QaI QJ Qab QcQ8 QcQA QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import QAm Qa3 Qcw.
Local Opaque evaluate Yi.
  End QceO.
Module QceP.
Import QcPA Qjx.
Import QceN Qjk SiteTracker.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qjv QbWV QT QU FrameIterationWork Qa5 Qcs Qbr QaR QQ QaI Qac QaA QJ Qab QN Qap.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QcM QhE QlO QbwD QgB QdQ Qeu QG.
Import SourceSemantics Parameters.
Import QKQ Qcw Qb9 Qs2 Qai QceL.
Import QceM QZ.
Lemma YikQ input ctxt s0 k cut head(mid ep b en z:state 64 HostMemory.HostMemory)r L:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgR start(cut+1) ->YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->YwB start cut ->mapped head ->reached QG.entry_call start driver head ->reached driver head Ybq mid ->Ya mid(strlit "done")(n2w 1) ->evaluate(Ybq,mid)=(None,b) ->cut+1<=clock b ->YdR L head mid cut -> (forall u,live_history L head u ->Yan Yaq u=true ->cut+1<=clock u ->YbX start u) ->evaluate(QdQ.epilogue_call,mid)=(None,ep) ->evaluate(Yf8,ep)=(None,b) ->child_run YHJ(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcw.finish_body en ->evaluate(Qcw.finish_body,en)=(r,z) ->Ycp z/\exists child rec parent prev,YFf en child rec parent prev/\Yj en parent 216=panSem.Word(n2w 0) /\ (forall sn mid,lreach(Yh guestFn_finish_child)en YcA sn ->Yl sn=Yl en ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(YcA,sn)=(None,mid) ->Yj mid parent 216=panSem.Word(n2w 0)).
Proof.
intros D start Layout U P Clean M Root Hit Done Run Time Origin Heads Epi Arm Edge Body.
destruct(YikM start head mid ep b L cut M Root Clean Hit Done Run Time Origin Heads Epi Arm)as(x&y&j&Past&On&Iter&Next&Tick&Same&Work&Frame&Sel&Bank&Saved).
assert(Low:cut+1<=clock y)by lia.
destruct(YikP input ctxt s0 k cut head x y j D Layout U P Clean Root Past On Iter Next Work Low Bank)as(mid' &ep' &en' &child&rec&parent&prev&rv&z' &Sel' &Epi' &Edge' &Ret&Exit&Facts).
rewrite Sel in Sel';injection Sel' as<-.
rewrite Epi in Epi';injection Epi' as<-.
pose proof(YikN _ _ _ Edge Edge')as Eq;subst en'.
rewrite Body in Ret;injection Ret as _<-.
split;[|exists child,rec,parent,prev;exact Facts].
destruct(YaD YF YR(dec_clock x))as(cost&W).
pose proof(YhEE(dec_clock x)y mid cost(proj1(path_mapped _ _ _ _ M(Yck head x Past)))Iter W Sel Done)as CleanStep.
exact(YikO start y z(YiEc input ctxt s0 k cut D Layout U P Clean head x y cost Root Past On Iter Next Low Bank W CleanStep)Exit).
Qed.
End QceP.
Module QceQ.
Import QceP Qjx QcdR QcXL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbWV QT QU FrameIterationWork Qa5 Qbr QaR QQ QaI QJ Qab QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QcM QhE QlO QgB QdQ Qeu QG.
Import SourceSemantics Parameters.
Import QKQ Qcw Qb9 Qai.
Lemma YikR input ctxt s0 k cut head(mid ep b en z:state 64 HostMemory.HostMemory)r L:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgR start(cut+1) ->YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->YwB start cut ->mapped head ->reached QG.entry_call start driver head ->reached driver head Ybq mid ->Ya mid(strlit "done")(n2w 1) ->evaluate(Ybq,mid)=(None,b) ->cut+1<=clock b ->YdR L head mid cut -> (forall u,live_history L head u ->Yan Yaq u=true ->cut+1<=clock u ->YbX start u) ->evaluate(QdQ.epilogue_call,mid)=(None,ep) ->evaluate(Yf8,ep)=(None,b) ->child_run YHJ(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcw.finish_body en ->evaluate(Qcw.finish_body,en)=(r,z) ->reached Ybq mid Yf8 ep ->reached Yf8 ep Qcw.finish_body en ->cut+1<=clock z ->Ycp z/\exists child rec parent prev,ordinary_parent_layout en child rec parent prev.
Proof.
intros D start Layout U P Clean M Root Hit Done Run Time Origin Heads Epi Arm Edge Body Path Visit End.
exact(YikQ input ctxt s0 k cut head mid ep b en z r L D Layout U P Clean M Root Hit Done Run Time Origin Heads Epi Arm Edge Body).
Qed.
End QceQ.
Module QceR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbWV QT QcX FrameIterationWork Qa5 Qcs Qbr QaR QQ QaI Qb8 QaB Qbpu QJ Qab QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qj5 QhE QcT QgB QdQ QcX.
Import QjJ QKg.
Lemma YikS {F}(head mid ep b last:state 64 F)rv:mapped head ->evaluate(driver,head)=(Some(panSem.Return rv),last) ->reached driver head Ybq mid ->evaluate(Ybq,mid)=(None,b) ->evaluate(QdQ.epilogue_call,mid)=(None,ep) ->evaluate(Yf8,ep)=(None,b) ->clock last+1<=clock b.
Proof.
intros M Driver Hit Run Epi Arm.
destruct(Yh2J head mid(proj1 M)Hit)as(x&Past&On&Sel).
set(z:=YcU(dec_clock x)b(strlit "done")).
assert(Step:evaluate(YR,dec_clock x)=(None,z)).
{ unfold z.
change YR with(Dec(strlit "done")One(panLang.Const(n2w 0))(Seq Ye2 Ybq)).
rewrite evaluate_eqn;cbn[evaluate_body eval].
rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate.
lazymatch goal with|-context[evaluate(Ye2,?st)]=>change(evaluate(Ye2,st)=(None,mid))in Sel end.
rewrite Sel,Run;rewrite(proj2(bool_decide_spec _)eq_refl);reflexivity.
}
pose proof(YeJ(strlit "go") (Ye2,YaX(dec_clock x))ltac:(vm_compute;reflexivity)_ _ Sel(or_introl eq_refl))as K1.
pose proof(YeJ(strlit "go") (QdQ.epilogue_call,mid)ltac:(vm_compute;reflexivity)_ _ Epi(or_introl eq_refl))as K2.
pose proof(YeJ(strlit "go") (Yf8,ep)ltac:(vm_compute;reflexivity)_ _ Arm(or_introl eq_refl))as K3.
assert(G:FLOOKUP(locals z)(strlit "go")=FLOOKUP(locals x)(strlit "go")).
{ unfold z,YcU;cbn[set_locals locals];rewrite YcLV;destruct(decide(strlit "done"=strlit "go"));[discriminate|].
cbn[snd]in K1,K2,K3;rewrite K3,K2,K1.
exact(Yg7(dec_clock x)(strlit "done")(ValWord(n2w 0))(strlit "go")ltac:(discriminate)). }
assert(Guard:eval z Yaq=eval x Yaq)by(unfold Yaq;cbn[eval];now rewrite G).
destruct(Ye8 _ On)as(w&Test&NZ&Cl).
assert(Path:reached driver head Yb7 z).
{ eapply reached_child;[exact(Yck head x Past)|apply(while_next_run _ _ _ w None z Test NZ Cl Step(or_introl eq_refl))]. }
rewrite Test in Guard.
assert(Pos:clock z<>0).
{ intro Zero.
assert(Timeout:evaluate(Yb7,z)=(Some panSem.TimeOut,empty_locals z)).
{ unfold Yb7;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Guard;cbn[ValWord].
destruct(bool_decide(w=n2w 0))eqn:Eq;[apply bool_decide_spec in Eq;contradiction|].
cbn[negb];rewrite Zero;reflexivity. }
pose proof(YijN _ _ _ _ Path _ Timeout)as No;rewrite Driver in No;discriminate. }
pose proof(reached_child _ _ _ _ _ _ Path(while_body_run _ _ _ w Guard NZ Pos))as Next.
pose proof(YCk _ _ _ _ Next)as Bound.
destruct(evaluate(YR,dec_clock z))as[r t]eqn:It;rewrite Driver in Bound;cbn[snd]in Bound.
pose proof(evaluate_clock _ _ _ _ It)as Time;change(clock t<=clock z-1)in Time.
change(clock last+1<=clock z);lia.
Qed.
End QceR.
Module QceS.
Import QcdG Qdw Qat QaC QbS QcdQ QcdR QN.
Import FrameIterationWork QJ Qac.
Import Qhj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qag QbL QaG QQ QaI Qb9 Qab QlO QrL QcF QN Qae Qbs.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbr QaR Qa5 QaB Qab Qao QhE.
Import HostMemory.
Import QcbB QxR Qwg QhU QQO.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcdB QgB QcdD.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import extra.
Import QgB QT QhA QfX Qcw QaU QQ Qac QaB Qb9 QJ Qab QlO QcPc QrL QcF QN Qyy Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcan QcdL Qcw Qao QaG.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qwg.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Local Abbreviation move:=(live_child_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns).
Lemma ordinary_cached_catch(s t:S):mapped s ->evaluate(YxA,s)=(None,t) ->G s ->Ycp s ->G t.
Proof.
intros Ms Run Gs(ev&rec&Fr&Low&Gap&Ez&Cz&Bz&Sz).
destruct(YbM _ _ s t None Run Logic.I)as(vs&b&ls&sh&rv&u&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(Yh guestFn_frame_exception,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(YayM _ _ Shape)as(err& ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Me:mapped en)by exact Ms.
destruct(move s en eq_refl Gs)as(Re&Cold&Cache).
apply(move u(set_locals(locals s)u)eq_refl).
destruct(Yup en u ev rec err rv Me Bz Ez Fr Cz Low Gap eq_refl Body)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
pose proof(proj1 Re)as(hp&os&fs&warm&Ptr&Al&Max&_);change(w2n hp<=scratchStart)in Max.
assert(Frame:table_heap_frame en u hp hp).
{ constructor;[exact Ptr|unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|intros a Bound;apply Words;lia]. }
split.
+refine(Yhp en u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Me Re Owned Room Frame _ _);apply Keys;cbn;tauto.
+exact(packet_cache_open start en u hp hp bs pl rows n bo arr tx log buf msg fence first packet Frame(Yap _ _(proj1 ws_pointer_after_init) (Ynl,en) (proj1 Me)eq_refl _ _ Body)Cold Cache).
Qed.
Definition ordinary_finish_body(ep:S):=forall en r z,reached Yf8 ep finish_body en ->child_run YHJ(set_var(strlit "err2")(ValWord(n2w 0))ep)finish_body en ->Yl en=Yl ep ->evaluate(finish_body,en)=(r,z) ->Yah r ->lower<=clock z ->G en ->G z/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycp z).
Definition ordinary_finish_sites(ep:S):=forall en r z,reached Yf8 ep finish_body en ->child_run YHJ(set_var(strlit "err2")(ValWord(n2w 0))ep)finish_body en ->Yl en=Yl ep ->evaluate(finish_body,en)=(r,z) ->Yah r ->lower<=clock z ->G en -> ((exists kid rec parent prev,ordinary_parent_layout en kid rec parent prev/\ ordinary_row_writers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en) \/ (empty_word en/\ (exists kid rec parent,YE en kid/\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\ memory en rec=panSem.Word parent/\YH kid/\YH parent) /\ ordinary_heavy_writers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en)) /\ (forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycp z).
Lemma ordinary_body_from_sites(ep:S): (forall b k,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b k ->owns b k) ->YbV bs tx log bo arr floor ->mapped ep ->ordinary_finish_sites ep ->ordinary_finish_body ep.
Proof.
intros Base Bounds M Sites en r z Hit Edge Eq Run Flow Cut Ge.
destruct(Sites en r z Hit Edge Eq Run Flow Cut Ge)as(Site&Raised).
split;[|exact Raised].
pose proof(path_mapped _ _ _ _ M Hit)as Men.
assert(Ready:empty_word en/\ (exists kid rec parent,YE en kid/\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\ memory en rec=panSem.Word parent/\YH kid/\YH parent) /\ ordinary_heavy_writers start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en).
{ destruct Site as[(kid&rec&parent&prev&Layout&Rows)|Direct];[|exact Direct].
pose proof Layout as((rd&cp&hp&ew&base&sp&cap&fp&_&_&Ac&Cur&Par&_&Fc&Fp&_&_&_&_&_&_&_&_&_&Ew&_) &_).
split;[exists ew;exact Ew|split].
- exists kid,rec,parent;auto.
- exact(ordinary_writers_from_rows start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en kid rec parent prev Base Bounds Room Layout Rows). }
destruct Ready as(Empty&Frames&Calls).
exact(ordinary_finish_effects start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room en z r Men Empty Frames(ordinary_writers_from_heavy start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room en Men Empty Frames Calls)Run Flow Cut Ge).
Qed.
Lemma ordinary_child_arm ep t:mapped ep ->evaluate(Yf8,ep)=(None,t) ->lower<=clock t ->G ep ->ordinary_finish_body ep ->G t.
Proof.
intros M Arm Cut Gp Body.
destruct(YbMR _ _ _ _ _ _ _ _(reached_root Yf8 ep)Arm)as(v&u& [= <-] &Invoke&Run& ->).
destruct(Yg7c _ _ _ _(proj1(path_mapped _ _ _ _ M Invoke))Invoke Run)as(en&Here&Edge&Entry&Out).
change(Yl en=Yl ep)in Entry.
assert(Ge:G en).
{ exact(move ep en Entry Gp). }
change(lower<=clock u)in Cut.
destruct Out as[(rv&z&Ret&Exit&Time)|(exn&z&Throw& (h&last&Caught&H&Err&Hand&End) &Time)].
- exact(move z(YcU ep u(strlit "err2"))Exit(proj1(Body en _ z Here Edge Entry Ret Logic.I ltac:(lia)Ge))).
- apply(move last(YcU ep u(strlit "err2"))End).
destruct(Body en _ z Here Edge Entry Throw eq_refl ltac:(lia)Ge)as(Gz&Stack).
exact(ordinary_cached_catch h last(path_mapped _ _ _ _ M Caught)Hand(move z h H Gz) (registered_stack_frame z h H(Stack exn eq_refl))).
Qed.
End Driver.
End QceS.
Module QceT.
Import Qjx QceQ.
Import QcdR QcXL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbWV QT QU FrameIterationWork Qa5 Qbr QaR QQ QaI QJ Qab QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QcM QhE QlO QgB QdQ Qeu QG.
Import SourceSemantics Parameters.
Import QKQ Qcw Qb9 Qai.
Import QaU.
Import QceR QceS Qwg QjJ.
Section Driver.
Variables(bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G start:=(Qwg.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Lemma ordinary_returning_sites input ctxt s0 k cut head(mid ep b last:state 64 HostMemory.HostMemory)rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgR start(cut+1) ->YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->YwB start cut ->mapped head ->reached QG.entry_call start driver head ->evaluate(driver,head)=(Some(panSem.Return rv),last) ->cut<=clock last ->reached driver head Ybq mid ->Ya mid(strlit "done")(n2w 1) ->evaluate(Ybq,mid)=(None,b) ->YdR(G start)head mid cut -> (forall u,live_history(G start)head u ->Yan Yaq u=true ->cut+1<=clock u ->YbX start u) ->evaluate(QdQ.epilogue_call,mid)=(None,ep) ->evaluate(Yf8,ep)=(None,b) ->reached Ybq mid Yf8 ep -> (forall en r z,reached Yf8 ep Qcw.finish_body en ->child_run YHJ(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcw.finish_body en ->Yl en=Yl ep ->evaluate(Qcw.finish_body,en)=(r,z) ->Yah r ->cut+1<=clock z ->G start en ->Ycp z ->forall child rec parent prev,ordinary_parent_layout en child rec parent prev ->ordinary_row_writers start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en) ->ordinary_finish_sites start cut bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ep.
Proof.
intros D start Layout U P Clean M Root Driver Time Hit Done Run Origin Heads Epi Arm Path Rows en r z Visit Edge Frame Body Exit Low Live.
pose proof(YikS head mid ep b last rv M Driver Hit Run Epi Arm)as Extra.
pose proof(YCk _ _ _ _ Visit)as End;rewrite Arm,Body in End;cbn[snd]in End.
destruct(YikR input ctxt s0 k cut head mid ep b en z r(G start)D Layout U P Clean M Root Hit Done Run ltac:(lia)Origin Heads Epi Arm Edge Body Path Visit ltac:(lia))as(Stack&child&rec&parent&prev&Facts).
split;[left|intros;exact Stack].
exists child,rec,parent,prev;split;[exact Facts|exact(Rows en r z Visit Edge Frame Body Exit ltac:(lia)Live Stack child rec parent prev Facts)].
Qed.
End Driver.
End QceT.
Module QceU.
Import QceA QlL Qjg Qk9 Qcj Qaw Qcs Qna QcPX QceB Qpg QcbB Qhy QcdC QuY Qcd7 QoW Qao QceC Qeb Qgf QceE Qce9 QceF QdU QceG Qx1 Qd2 Qan QY.
Import QceH QceI QceJ Qg6 Qe5 QgG BBCopy Qay.
Import QceM QceT QcdR QcU Qai QcM Qa5 QaR QaU QgB.
Import SourceSemantics.
Import QcdG Qdw Qat QaC QbS QcdA Qgz QceS Qaq QU QN.
Import QaF FrameIterationWork QJ Qac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Ql3 QQ QaI Qb9 Qab QlO QcF Qn6 QN Qbs Qcu.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbr QaR Qa5 QY Qab Qao QhE.
Import HostMemory.
Import QcbB QxR Qwg QQO.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcdB QdQ Qge QgB QcdD QjK QaC Qat QT Qdw QbS Qy9 QQ Qac Qaq QJ Qfo QcSb QcSY QcSZ Qoi QcF QN Qak Qcu.
Open Scope N_scope.
Import alignment.
Import QcdE Qcd8 QcdF QcWe.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qwg.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Done s:=(process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation bytes:=(w2n stop-w2n packet).
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Definition ordinary_cache_inputs(s:S) := (forall u,live_history G s u ->Yan Yaq u=true ->lower+1<=clock u ->YbX start u) /\ (forall a b,reached driver s Ybq a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybq,a)=(None,b) ->lower<=clock b ->YdR G s a lower ->G a -> (forall q args x ls rt v z,reached QdQ.epilogue_call a q x ->YN q(strlit "state_restore")args ->QJ.entry_call x(strlit "state_restore")args(Yh guestFn_state_restore)ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(Yh guestFn_state_restore,call)=(Some(panSem.Return v),z) ->lower<=clock z ->Yl call=Yl a ->G call ->FLOOKUP(locals call)(strlit "snap")<>FLOOKUP(globals call)(strlit "journal_n") -> ((Yaw a/\YzB a dir(w2n tx) /\ exists frames,YfX bs pl rows n bo arr tx log buf msg fence first a frames) \/ (Yaw call/\YzB call dir(w2n tx) /\cache_journal_clear call bs arr tx log/\ exists address,Yj7 call bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx)))) /\ (forall ep,evaluate(QdQ.epilogue_call,a)=(None,ep) ->eval ep YlE=Some(ValWord(n2w 0)) ->reached Ybq a Yf8 ep ->evaluate(Yf8,ep)=(None,b) ->G ep -> (forall en r z,reached Yf8 ep Qcw.finish_body en ->child_run YHJ(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcw.finish_body en ->Yl en=Yl ep ->evaluate(Qcw.finish_body,en)=(r,z) ->Yah r ->lower+1<=clock z ->G en ->Ycp z ->forall child rec parent prev,ordinary_parent_layout en child rec parent prev ->ordinary_rows_with start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns(fun _=>True)en))) /\ (forall a b(op:word 8),reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye5 a op ->Ycp a ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->YdR G s a lower ->G a ->YxG G s a b lower ->forall pre,Qbr.driver_prefix s pre ->live_history G s pre ->Yan Yaq pre=true ->lower+1+1<=clock pre ->Yl a=Yl pre -> (List.In(w2n op)YfP ->ordinary_storage_entry start s pre bs pl rows n bo arr tx log buf dir msg fence first owns G) /\ ((w2n op=60 \/List.In(w2n op)YnS \/List.In(w2n op)YgAY) ->YiFf pre)).
Lemma ordinary_cache_from_inputs(s:S)input ctxt s0 k last rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YgM start driver s ->(forall p x,reached driver s p x ->YbC x log) ->mapped start ->YbO start lower ->reached QG.entry_call start driver s ->evaluate(driver,s)=(Some(panSem.Return rv),last) ->lower<=clock last ->mapped s ->(forall b k,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b k ->owns b k) ->w2n(YD bs)+64<=w2n log ->w2n(YD bs)+64<=w2n bo ->YbV bs tx log bo arr floor ->ordinary_cache_inputs s ->ordinary_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s.
Proof.
intros Decl Eq U P Nib Sponge Pl Out Names M0 Seeds Root Driver TimeLast M Base KeyLog KeyBo Bounds(Heads&Branches&Other).
destruct(Seeds lower(N.le_refl _))as(_&_&_&_& (_&_&DestructReady&_&_&StoreReady&_) &Launch&Layout&Clean).
assert(U1:YC QG.entry_call start(lower+1)).
{ intros p st f args body ls sh Full Hit Here Enter Tick;exact(U p st f args body ls sh Full Hit Here Enter ltac:(lia)). }
assert(P1:YB QG.entry_call start(lower+1)).
{ intros tag st scratch frame Hit Tick;exact(P tag st scratch frame Hit ltac:(lia)). }
apply(ordinary_cache_split start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room s M).
split.
2:{ intros a b op At Fetch No Body Cut Edge Origin Ga.
pose proof Origin as(pre&Past&On&Time&Same&Hist).
pose proof(YikO start pre a(Heads pre Hist On Time)(eq_sym Same))as Stack.
assert(NP:~Ye5 a op)by(intro Test;exact(No(conj Test Stack))).
subst start.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
destruct(classic(Yk0 op))as[Ar|NotAr].
{ exact(ordinary_arithmetic_dispatch input ctxt s0 k a b op bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet stop Decl M0 Site Stack Ar Fetch Body(fun x len X=>Base x len(or_introl X))Bounds Ga). }
destruct(N.eq_dec(w2n op)64)as[Hash|Hash].
{ change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Hash in Fetch.
exact(ordinary_blockhash _ a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet stop M0 Site Stack Fetch Body(fun x len X=>Base x len(or_introl X))Bounds Ga). }
destruct(N.eq_dec(w2n op)92)as[Temp|Temp].
{ change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Temp in Fetch.
exact(ordinary_tload input ctxt s0 k a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet stop Decl M0 Site Stack Fetch Body(fun x len X=>Base x len(or_introl X))KeyBo Bounds Ga). }
pose proof(YgAk a op NotAr Hash Temp NP)as Cases.
pose proof(YijQ _ s a b lower Edge)as High.
pose proof Edge as(q&pc&Prefix&History&OnQ&Iter&Again&Extra&SameQ&Pc&NC).
assert(EqQ:Yl a=Yl q)by(rewrite SameQ;reflexivity).
assert(HQ:lower+1+1<=clock q).
{ pose proof(evaluate_clock _ _ _ _ Iter)as Bound;change(clock b<=clock q-1)in Bound;lia. }
assert(TimeQ:lower+1<=clock q)by lia.
destruct(Other a b op At Fetch NP Stack Body Cut Origin Ga Edge q Prefix History OnQ HQ EqQ)as(Entry&Meter).
pose proof(fun H=>YHi _ a q(proj1 M0)Site EqQ(Meter H))as Metered.
destruct(classic(List.In(w2n op)YfP))as[Writer|Reader].
{ pose proof(Entry Writer)as PreData.
pose proof(live_child_frame _ bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns a q(eq_sym EqQ)Ga)as Pre.
pose proof PreData as(Active&Storage&Query&sel&Cover&Clear&Incl).
pose proof(YP9 q _ _ _ _ _ Incl Cover)as Covered.
pose proof(Yik2 _ s q bs pl rows n bo arr tx log buf dir msg fence first owns _ Prefix Pre Active Query(proj1(proj1 Pre))Covered)as(Self&Balance).
assert(AtLog:ordinary_log_entry(set_clock k s0)q bs tx msg fence first dir).
{ pose proof Active as(_& (Full&Pack&Owner&_) &_).
pose proof(Yma _ q Yb7 lower M0(Qaw.Yab guestAst _ s0 Decl)U P eq_refl(reached_trans _ _ _ _ _ _ Root(Yck s q Prefix))ltac:(lia))as Arena.
refine(conj(proj1 Self)(conj Full(conj Pack(conj Owner(conj Arena(conj(Y7e _ _ _ _ _ Covered)_)))))).
intros ev rec tail Chain.
exact(proj1(proj2(proj2(Storage ev rec tail Chain))) (proj2(proj1(Yho _ q bs tx msg fence first Full Pack Owner))ev rec tail Chain)). }
destruct(N.eq_dec(w2n op)71)as[IsSelf|OtherByte].
{ destruct(Self)as(Links&Target).
change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch;rewrite IsSelf in Fetch.
destruct Out as(out&Init&Head).
exact(ordinary_self_dispatch input ctxt s0 k lower q a b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Decl U P(ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Head At))) (path_mapped _ _ _ _ M At)Nib Sponge Pl Bounds KeyBo Base Room(Heads q History OnQ TimeQ)EqQ Links Target Fetch Body Cut Ga). }
destruct(classic(w2n op=60 \/(w2n op=49 \/w2n op=63 \/w2n op=59)))as[IsBalance|NotBalance].
{ destruct Out as(out&Init&Head).
exact(ordinary_balance_dispatch input ctxt s0 k lower q a b(w2n op)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Decl U P(ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Head At))) (path_mapped _ _ _ _ M At)Nib Sponge Pl Bounds KeyBo Base Room EqQ Balance(Heads q History OnQ TimeQ) (fun Eq=>proj1(Metered(or_introl Eq)))IsBalance Fetch Body Cut Ga). }
destruct(N.eq_dec(w2n op)93)as[TempStore|NotTempStore].
{ change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch;rewrite TempStore in Fetch.
exact(ordinary_tstore_dispatch input ctxt s0 k lower q a b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Decl M0 Site Bounds KeyLog(Names _ _ At)Base Room EqQ(proj1 Self) (Heads q History OnQ TimeQ)Fetch Body Cut Ga). }
destruct(classic(List.In(w2n op)YnS))as[IsLog|NotLog].
{ pose proof(proj1(Metered(or_intror(or_introl IsLog))))as Ready.
assert(BK:w2n bs+80<=w2n(YD bs)).
{ pose proof(proj1(proj1 Ga))as(hp&_&_&_&_&_&Max&BT&TF&FM&MF&FH&_).
apply YlJ;lia. }
exact(ordinary_log_dispatch _ q a b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns op lower M0 Site IsLog EqQ(Heads q History OnQ TimeQ)AtLog Ready Stack Owned Room BK Fetch Body Cut Ga). }
assert(IsStorage:(w2n op=84 \/w2n op=85 \/w2n op=255) \/List.In(w2n op)YoZ).
{ destruct(classic(w2n op=84 \/w2n op=85 \/w2n op=255))as[Is|Outside];[now left|right].
refine(YiLM _ Writer _ NotLog _);[|tauto].
unfold YiLI;cbn[List.In];intuition congruence. }
pose proof(YijA _ s a b _ lower op 85(YxL(lower+1))Root Heads StoreReady Edge At Fetch NP Writer Body)as Writes.
pose proof(YijA _ s a b _ lower op 255 Yva Root Heads DestructReady Edge At Fetch NP Writer Body)as Fields.
destruct Out as(out&Init&Head).
refine(ordinary_storage_dispatch input ctxt s0 k(lower+1)s q a b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns op Decl M0 Site U1 P1(ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Head At)))Nib Sponge Pl Bounds KeyLog Base Room Prefix OnQ HQ EqQ Stack IsStorage _ Writes Fields Fetch Body High PreData Ga).
intros Byte Tables Linked.
refine(Yik4 input ctxt s0 k lower s q a b bs pl rows n bo arr tx log buf msg fence first owns _ op Decl Root U1 P1 Query Launch(fun p len R=>Base p len(or_introl R))Prefix OnQ _ Pre Active Storage Site Fetch Body NP Writer Byte(proj1(proj1 Pre))Tables Linked).
exists pc;refine(conj Iter(conj Again(conj _(conj SameQ(conj Pc NC)))));lia. }
assert(Kind:Ym8 a(w2n op)).
{ unfold Ym8.
destruct Cases as[Bad|[Ranges|[LoadOp|[HashOp|[Ret|Rev]]]]].
- contradiction.
- destruct(Metered(or_intror(or_intror Ranges)))as(Copy&Store).
assert(Split:(w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) \/ (w2n op=82 \/w2n op=83)).
{ cbn in Ranges;intuition congruence. }
destruct Split as[C|S];[right;left;exact(conj C Copy)|right;right;right;right;exact(conj S Store)].
- right;right;now left.
- now left.
- right;right;right;left;exists false;exact Ret.
- right;right;right;left;exists true;exact Rev. }
exact(ordinary_memory_dispatch input ctxt s0 k s pre a b lower(w2n op)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet stop Decl M0 U P Root At Past Time Same(Heads pre Hist On Time)Stack Kind Fetch Body(fun x len X=>Base x len(or_introl X))Bounds Ga). }
intros a b At D E Cut Origin Ga.
destruct(Branches a b At D E Cut Origin Ga)as(Replay&Child).
split.
2:{ intros ep Epi Kind Path Arm Ge.
pose proof(Child ep Epi Kind Path Arm Ge)as Rows.
assert(Sites:ordinary_finish_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ep).
{ subst start.
refine(ordinary_returning_sites bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k lower s a ep b last rv Decl Layout U1 P1 Clean M Root Driver TimeLast At D E Origin Heads Epi Arm Path _).
intros en r z Visit Edge Frame Body Flow End Live Stack kid rec parent prev Facts.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Path Visit))as Here.
refine(ordinary_rows_resolve(set_clock k s0)lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns _ en(path_mapped _ _ _ _ M Here) (Rows en r z Visit Edge Frame Body Flow End Live Stack kid rec parent prev Facts)_).
intros call Reach _.
pose proof(reached_trans _ _ _ _ _ _ Here Reach)as Site.
destruct Out as(out&Init&Head).
pose proof Bounds as(BL&LB&BA&AT&AF).
exact(ordinary_code_from_inputs input ctxt s0 k lower call bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Decl U P Nib Sponge Pl ltac:(lia)ltac:(lia)Base ltac:(lia)Bounds(Names _ _ Site) (ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Head Site))) (reached_trans _ _ _ _ _ _ Root Site)Room). }
exact(ordinary_child_arm start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room ep b(path_mapped _ _ _ _(path_mapped _ _ _ _ M At)Path)Arm Cut Ge(ordinary_body_from_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Owned Room ep Base Bounds(path_mapped _ _ _ _(path_mapped _ _ _ _ M At)Path)Sites)). }
intros q args x body ls rt v z Hit Here Enter call Ev Time Same Gc.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M At) (reached_trans _ _ _ _ _ _(YhoZ a D)Hit))as Ms.
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(Yh guestFn_state_restore,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&Args&Lookup&Tick).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lookup)as ->.
refine(ordinary_replay_call start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns Room call z v Ms Base Bounds Ev Gc _).
intro Ne.
destruct(Replay q args x ls rt v z Hit Here Enter Ev Time Same Gc Ne)as[(L&Lim&frames&Head)|Direct];[|exact Direct].
exact(YijL a call bs pl rows n bo arr tx log buf msg fence first frames dir Same L Lim Head).
Qed.
End Driver.
End QceU.
Module QceV.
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
Import QaC Qt4 QXe Qat QdQ Qdw Qcw Qge FrameIterationWork Qa5 QaU QaR QQ QaI Qb9 QJ Qab QcWl QcWt QlO Qoi QcKI QiH QhE Qgw QcF QN Qcu.
Import QcX2 Q7d Qao QaW Qbs QT QcWz.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.
Import QcM Qp1 Q7t.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycp s.
Lemma YikT(start x a ep en z:state 64 HostMemory.HostMemory)r lower:mapped x ->mapped en ->YbX start x ->payment_packet start bs tx msg fence first x ->Yip bs pl rows n bo arr tx log buf msg fence first x ->Yaw x ->YbV bs tx log bo arr floor ->Yl a=Yl x ->evaluate(QdQ.epilogue_call,a)=(None,ep) ->eval ep YlE=Some(ValWord(n2w 0)) ->Yl en=Yl ep ->YkO x en ->Yi07 en bs tx msg fence first ->G en ->owns packet bytes ->w2n msg+176<=w2n packet -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->evaluate(Qcw.finish_body,en)=(r,z) ->Yah r ->lower<=clock z ->Yku bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower(history_setter_heap bs arr tx msg fence first) ->Yku bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower Yrx ->YiXQ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower.
Proof.
intros Mx Me Bank Packet Storage Links Geo Same Epi Kind Entry High Frames Gn Owned Room Cover Run Flow Time Heap Cells.
destruct(Y0n start x ep en Bank Kind Entry High)as(child&rec&parent&prev&kind&pm&rest&Chain&_).
pose proof(Storage child rec _ Chain)as Head.
refine(YiXq start x a ep en z child rec parent prev rest bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns lower r Frames(proj2 Gn)Mx Bank Chain Packet Links Geo Head Same Epi Entry Me(proj1(proj1 Gn))Cover Run Flow _).
intros message Link sn mid Reach Eq K Kid Msg Pre Ret Fr LowRec Gap Cursor Reserve Park.
intros u v rv hp len key Visit Step Mu Act Sp FpStep Bal Idx Zero Code Len Addr0 Read MsgEq Small Limit Pass Lu Target Exec MG D B.
assert(Gu:G u).
{ refine(conj(Yhp en u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Me(proj1 Gn)Owned Room Step Bal Idx)Lu). }
assert(CutV:lower<=clock v).
{ pose proof(YaP _ _ _ _ Visit)as T;rewrite Run,Exec in T;cbn[snd]in T;lia. }
destruct(Heap u v hp len rv Visit Target Code Len Small Limit Exec CutV Gu)as(Move&Keep).
pose proof(Cells u v hp len rv Visit Target Code Len Small Limit Exec CutV Gu)as Preserve.
assert(Order:forall w:word 64,w2n rec<=w2n w ->Y3p u w).
{ intros w Bound.
destruct Bank as(ev&slot&tail&root&stack&Ex&_).
destruct(proj1 Ex)as(_&_&_&base&h&cap&fp&top&_&_&_&_&_&_&_&S0&F0&_&Ord&_).
destruct Cursor as(sp&Ptr&Limit0).
rewrite(proj1(proj2 High))in Ptr by(cbn;tauto).
rewrite S0 in Ptr;injection Ptr as<-.
exists fp,top;split;[rewrite FpStep,(proj1(proj2 High))by(cbn;tauto);exact F0|].
split;[rewrite Sp,(proj1(proj2 High))by(cbn;tauto);exact S0|lia]. }
split;[intros w Bound _;exact(proj2(Preserve w ltac:(lia)(Order w Bound)))|].
split;[exact(proj1(Preserve rec LowRec(Order rec(N.le_refl _))))|split].
- intros O R;exists O;split;[exact(Move O R)|intros;assumption].
- intros p q I base size Rel w Cell.
destruct Reserve as(O&R&Seg).
destruct(Seg p q I base size Rel)as(Held&Above).
refine(Keep O(Pass O R)base size w Held _ Cell).
destruct Geo as(_&_&_&Tx&_).
destruct R as(h&os&fs&ws0&_&_&_&_&TF&FM&_);lia.
Qed.
End Driver.
End QceV.
Module QceW.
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
Import Qbzu Qbzv QcM Qat Qcw Qao QfI QaG QbF QJ Qab QcWl QcWn Qp1 QlL QcQf QcQe Qgz QN Qa3 QXe Qt4 Qge Qgw QbYm Qfk QcC Qs2.
Import HostMemory.
Open Scope N_scope.
Import ListNotations.
Import QbAh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.
Lemma YikU(start x ep en:S)bs pl rows n bo arr tx log buf msg fence first child rec parent prev:YbX start x ->eval ep YlE=Some(ValWord(n2w 0)) ->Yl en=Yl ep ->YkO x en ->payment_packet start bs tx msg fence first x ->Yip bs pl rows n bo arr tx log buf msg fence first x ->YFf en child rec parent prev -> (forall w q,Yaz x w q ->Yaz en w q) ->forall mid:S,(forall a,w2n child+280<=w2n a ->memory mid a=memory en a) -> (forall w q,Yaz mid w q ->Yaz en w q) ->forall previous,Y1P msg mid[(parent,previous)].
Proof.
intros Bank Kind Entry High(Full&Floor&Own&Order)Storage Facts Carry mid Words Back previous.
destruct(Y0n start x ep en Bank Kind Entry High)as(kid&slot&pr&last&tag&pm&tail&Chain&_&_&_&_&_&Ahead&Fr&_&Child&Key&Saved&_).
pose proof Facts as(_&_&_&_&_&_&_&_&_&_&Kid&K&S0&_).
unfold YE in Child;rewrite Kid in Child;injection Child as<-.
rewrite K in Key;injection Key as<-;rewrite S0 in Saved;injection Saved as<-.
destruct(Storage child rec _ Chain)as((ws&item&_&_&Cache&_) &_&Gap&_).
pose proof(proj2(proj1(Yho start x bs tx msg fence first Full Floor Own))child rec _ Chain)as All.
destruct(proj2 Full _ _ _ Chain)as((_&_& (_&Packets&_) &_) &_).
pose proof(Packets parent last(or_introl eq_refl))as Before.
intros w q Curr p r[Eq|[]]b len Alloc;injection Eq as<- <-.
destruct(live_cache_unique en ws item w q(Carry ws item Cache) (Back w q Curr))as[-> ->].
refine(Gap All ws item Cache parent last(or_intror(or_introl eq_refl))b len _).
refine(YgQl x mid parent last Fr Before _ b len Alloc).
intros a A Low.
destruct Cache as(hp&H&_).
destruct(Yf8U x parent last hp a(Yfg x parent last Before)Fr H A)as[Low0|[Older _]];[lia|].
exact(eq_trans(Words a ltac:(lia))(proj1 High a Low)).
Qed.
End QceW.
Module QceX.
Import QcXA.
Import QcdH QcdI QuS QcWh QPE QcWi SiteTracker.
Import Qcdt QcSW QcXM QjP QcKI Qb1 QfR QceU QbR Qjg Qk9 Qna QceB Qpg QcbB Qcd7 QoW Qao QceC QceE Qce9 QceF QdU QY.
Import QceI QceJ BBCopy Qay.
Import QceT QcdR QcU Qa5 QaR.
Import SourceSemantics.
Import QcdG Qdw Qat QaC QcdA Qgz QceS QN.
Import FrameIterationWork QJ Qac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QfR QaG QQ QaI Qab QlO QcF QN Qbs.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbr QaR Qa5 QY Qab Qao QhE.
Import HostMemory.
Import QcbB QxR Qwg QQO.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcdB QcdD QaC QfR Qat QT Qdw QQ Qac QJ QcSb QcSY QcSZ Qoi QcF QN.
Open Scope N_scope.
Import alignment.
Import QcdE Qcd8 QcdF QcWe Q7t QcWz Qt4 Qay QceV QcWl QceW Qcdq QcC.
Section Driver.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation G:=(Qwg.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
  Definition ordinary_head_inputs(s:S) := (forall u,live_history G s u ->Yan Yaq u=true ->lower+1<=clock u ->ordinary_storage_entry start s u bs pl rows n bo arr tx log buf dir msg fence first owns G) /\ YkM s(lower+1)G.
Lemma ordinary_head_adapter s:mapped s ->YbV bs tx log bo arr floor ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet -> (forall en,reached driver s Qcw.finish_body en ->Yku bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower Yrx) -> (forall en,reached driver s Qcw.finish_body en ->Yku bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower(history_setter_heap bs arr tx msg fence first)) -> (forall en,reached driver s Qcw.finish_body en ->Yku bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower(Yijv start bs)) -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n(YD bs)+59<=w2n tx ->ordinary_head_inputs s ->ordinary_cache_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s.
Proof.
intros M Bounds Owned Room Publish Heap LowKeep Base InputGap(Heads&Meter).
split.
{ intros u Hist On Cut;exact(proj1(proj1(proj1(Heads u Hist On Cut)))). }
split.
2:{ intros a b op At Fetch NP Stack Body Cut Origin Ga Edge pre Prefix Hist On Time Same.
split;[intro;exact(Heads pre Hist On ltac:(lia))|].
intros Kind;apply(Meter pre Prefix On Time Hist a op Same At Fetch);tauto. }
intros a b At D E Cut Origin Ga.
pose proof Origin as(pre&Prefix&On&Tick&Eq&Hist).
pose proof(live_child_frame _ bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns a pre(eq_sym Eq)Ga)as Pre.
destruct(Heads pre Hist On Tick)as(Active&Storage&Query&sel&Cover&Clear&Incl).
pose proof Active as(((ev&rec&tail&root&stack&X&Nest&Spill&_) &_) &_&_&Journal).
destruct(Journal Prefix Pre pre eq_refl)as(_&_&_&_&_&_&Caller&_).
pose proof(proj1 X)as(EvHead&Cur&_).
assert(Chain:YaI pre ev rec tail)by exact(conj EvHead(conj Cur Spill)).
split.
2:{ intros ep Epi Kind Path Arm Ge en r z Here Edge Entry Run Flow End Gn Stack child slot parent prev Layout.
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(YgL bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Storage ev rec tail Chain))as Data.
pose proof(Ycb pre a Eq Caller)as Ca.
destruct(YiN0 a ep bs pl rows n bo arr tx log buf msg fence first _ floor Ma Bounds Ca Data Epi)as(Links&Protected&_).
pose proof(Ycb ep en Entry Links)as Cen.
pose proof(Yi09 start pre a ep en bs tx msg fence first(proj1 Ma)Eq(proj1(proj1 Active)) (Yi0B bs tx msg fence first pre(proj2(proj1 Active)))Epi Kind Entry Protected)as Frames.
assert(Child:Ybi en child msg).
{ destruct(Journal Prefix Pre a Eq)as(_&_&_&_&Warm&_&_).
destruct Warm as(kid&idx&aa&ak&Fc&_&_& (Ev&_) &_&_&L).
pose proof(proj1 Layout)as(_&_&_&_&_&_&_&_&_&_&Act&_).
unfold YE in Ev.
change(FLOOKUP(globals(Yl en))(strlit "ev")=Some(ValWord child))in Act;rewrite Entry in Act.
change(FLOOKUP(globals ep)(strlit "ev")=Some(ValWord child))in Act.
rewrite(proj1(proj2 Protected))in Act by(cbn;tauto);rewrite Ev in Act;injection Act as<-.
exact(Yoq ep en kid msg(f_equal memory Entry) (YiZ2 a ep bs pl rows n bo arr tx log buf msg fence first _ floor kid Ma Bounds Ca Data Epi Fc L)). }
pose proof(YwI pre a dir(w2n tx)Eq(Y7e _ _ _ _ _ Cover))as Limit.
pose proof(YiX9 bs pl rows n bo arr tx log buf dir msg fence first a ep _ floor ws packet(w2n stop-w2n packet)Ma Ca Bounds Data(proj2(proj1 Ga))Limit Epi)as Seed.
pose proof(YI _ _ _ _ Epi Ma)as Mep.
pose proof(YiX8 bs pl rows n bo arr tx log buf dir msg fence first ep en Mep Entry Seed)as SeedEn.
assert(Sizes:forall b len,owns b len ->88<=w2n b/\24<=len).
{ destruct(proj1(proj1 Ga))as(hp&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
intros b0 len O;destruct(Fit b0 len O)as(Low&Size&_);auto. }
assert(Reads:Yfv dir(w2n arr+128) (w2n tx)owns en).
{ apply(Yow _ _ _ _ ep en Entry).
refine(YiYe dir tx(w2n arr+128)owns a ep bs pl rows n bo arr log buf msg fence first _ floor Ma Ca Bounds Data Epi Sizes(Yow _ _ _ _ pre a Eq(YP9 pre _ _ _ _ _ Incl Cover))). }
pose proof(Yps pre a en(Ynk pre a Eq) (Yps a ep en Protected(Ynk ep en Entry)))as Through.
assert(Order:Y3p en child).
{ pose proof(proj1 Layout)as(_&_&_&_&_&_&_&_&_&_&Act&_).
unfold YE in EvHead,Act.
rewrite(proj1(proj2 Through))in Act by(cbn;tauto).
rewrite EvHead in Act;injection Act as<-.
destruct(proj1 X)as(_&_&_&base&h&cap&fp&top&_&_&_&_&_&_&_&S0&F0&_&Ord&Above).
exists fp,top;split;[rewrite(proj1(proj2 Through))by(cbn;tauto);exact F0|].
split;[rewrite(proj1(proj2 Through))by(cbn;tauto);exact S0|exact(conj Ord Above)]. }
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Path Here))as FinishAt.
assert(Mpre:mapped pre)by(change(mapped(Yl pre));rewrite<-Eq;exact Ma).
pose proof(YikT bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start pre a ep en z r lower Mpre(path_mapped _ _ _ _ M FinishAt) (proj1(proj1 Active)) (proj1(proj2 Active))Storage Caller Bounds Eq Epi Kind Entry Through Frames(conj(proj1 Gn)Cen)Owned Room Base Run Flow ltac:(lia) (Heap en FinishAt) (Publish en FinishAt))as Packed.
pose proof(epilogue_cache_clear start a ep bs pl rows n bo arr tx log buf dir msg fence first floor packet _ Ma Ca Bounds Data Limit(proj1(proj2 Ga))(proj2(proj2 Ga))Epi)as(Gap&Carry).
assert(Live:forall w q,Yaz pre w q ->Yaz en w q).
{ intros w q Initial;change(Yaz(Yl en)w q);rewrite Entry.
apply Carry;change(Yaz(Yl a)w q);rewrite Eq;exact Initial. }
pose proof(YikU start pre ep en bs pl rows n bo arr tx log buf msg fence first child slot parent prev(proj1(proj1 Active))Kind Entry Through(proj1(proj2 Active))Storage(proj1 Layout)Live)as EntryGap.
refine(child_rows_at_entry start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns en child slot parent prev r z Run End Reads Bounds SeedEn Sizes(proj1 Layout)Frames Order Owned Room(proj1 Gn) (Publish en(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Path Here)))Base InputGap Cen Child Packed EntryGap(proj2(proj2 Gn)) (Heap en FinishAt) (LowKeep en FinishAt)_).
intros site x args ls Lex Call.
pose proof(proj1 Layout)as(_&_&_&_&_&_&_&_&_&_&Act&_&_&_&Fr&_).
assert(Ae:YE ep child)by(change(YE(Yl ep)child);rewrite<-Entry;exact Act).
exact(YijR ep(set_locals ls(dec_clock x))bs pl rows n bo arr tx log buf dir msg fence first floor Mep Bounds Links(proj1(proj2 Ge))Gap Seed(Yfe1 ep x _ eq_refl(@YiXL HostMemory.HostMemory ep child site x args Mep Ae Fr(reached_trans _ _ _ _ _ _ Here(Yaa _ _ _ _ Lex))Call))). }
intros q args x ls rt v z Hit Here Enter call Ev Time Same Gc Ne.
right;exact(YijL pre call bs pl rows n bo arr tx log buf msg fence first _ dir(eq_trans Same Eq)Caller(Y7e _ _ _ _ _ Cover) (Storage ev rec tail Chain)).
Qed.
End Driver.
End QceX.
Module QceY.
Import QjJ Qaf.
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
Import Qbb QT Qao QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap QaA Qa6 QuP Qlg QbY.
Import QaF QbU.
Import FrameIterationWork QfC QaR.
Import Qa5.
Import Ql3 QanG Qbpt Qbr Qb8 Qcs QaI QJ Qab QhE.
Lemma YikV {F}(s t:state 64 F)k:code s=Yi ->evaluate(YR,s)=(None,t) ->source_work YF YR s=Some k ->clock t<clock s.
Proof.
intros C E W.
destruct(YahQ _ _ _ _ _ _ _ E W)as(v&fin&b& [= <-] &Body&B& -> &K).
destruct(YQv _ _ _ _ _ Body B)as(mid&j&h&Select&J&Finish&H& ->).
destruct(YahR _ _ _ Select J)as[(D&Data&Choices)|(pc&u&n&Pc&Call&N& -> & ->)].
- pose proof(evaluate_clock _ _ _ _ Select)as Pre;change(clock mid<=clock s)in Pre.
assert(On:eval mid(Cmp NotEqual(Var Local(strlit "done")) (Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite D;reflexivity).
destruct(YapF _ _ _ _ _ _ On Finish H)as(q&Selected&Q&_).
destruct(YQv _ _ _ _ _ Selected Q)as(u&a&rest&Skip&A&Remaining&R&_).
rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(YQv _ _ _ _ _ Remaining R)as(z&c&d&Epi&Cost&Branch&U&_).
pose proof(Y4X _ _ _ _ _ Epi)as Pos.
destruct(YCQ _ _ _ _ _ Epi Cost)as(vs&p&ls&sh&rv&last&g&Args&L&Run&G& -> &_).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock last<=clock mid-1)in Le.
pose proof(evaluate_clock _ _ _ _ Branch)as End;change(clock fin<=clock last)in End.
change(clock fin<clock s);lia.
- pose proof(evaluate_clock _ _ _ _ Finish)as End;change(clock fin<=clock u)in End.
pose proof(Y4X _ _ _ _ _ Call)as Pos;change(clock s<>0)in Pos.
destruct(YTW _ _ Call)as(byte&Byte).
destruct(YgS(Ybg(YaX s)pc)u _ n C Byte Call N)as(z&q&Q& [(rv&Run& -> &_)|(exn&l&Run&Handler&_)]).
+pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock z<=clock s-1)in Le.
change(clock fin<=clock z)in End;change(clock fin<clock s);lia.
+pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock z<=clock s-1)in Le.
pose proof(evaluate_clock _ _ _ _ Handler)as L;change(clock u<=clock z)in L.
change(clock fin<clock s);lia.
Qed.
Lemma YikW {F}(s t x:state 64 F)rv:code s=Yi ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->Qbr.driver_prefix s x ->Yan Yaq x=true ->clock t+2<=clock x.
Proof.
intros C E Prefix Guard.
destruct(YaD YF driver s)as(k&K).
destruct(Yahb _ _ _ _ E K)as(fin&j&Trace&_).
destruct(Yh2D s fin x j Trace Prefix)as(n&T).
inversion T as[st Off|st y last h rest On Run Work More];subst.
- unfold Yan in Guard;rewrite Off in Guard;discriminate.
- pose proof(Yck s x Prefix)as At.
destruct(Ye8 x Guard)as(w&G&NZ&Tick).
pose proof(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w G NZ Tick))as Inside.
pose proof(YCk _ _ _ _ Inside)as Clock;rewrite E,Run in Clock;cbn[snd]in Clock.
pose proof(YikV _ _ _(YJ _ _ C _ _ Inside)Run Work)as Lt.
change(clock y<clock x-1)in Lt;lia.
Qed.
End QceY.
Module Qrq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qmj Qh0 Qe4 QeD QmC QcM FrameIterationWork Qa5 Qcs Qbr QaR QQ QaI Qb8 Qai QaA QJ QhE Qna QN QG Qap Qas QT QcX3 QaJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcd7 QceX Qwg Qa3.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QjE Qr5 Qad.
Definition ordinary_range_debits(start:state 64 HostMemory.HostMemory)lower:=forall head x y,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<clock y ->Yq6 head(clock y) ->YbX start x ->Y7 x ->forall base credit,YDr x base credit ->credit<=30000002 ->forall j,source_work YF YR(dec_clock x)=Some j ->YgDo(dec_clock x)y j ->YCa y base/\YFK x y credit.
Definition ordinary_range_roots(start:state 64 HostMemory.HostMemory)lower:=forall head,reached QG.entry_call start driver head ->lower<clock head ->Yli(Qb8.Yc8 head).
  Import QceY Qpp Qaf.
  Lemma ordinary_prefix_meter s(G:S->Prop)x cut:live_history G s x ->cut<clock x ->YkM s cut G ->forall Inv,YkM s(clock x-1)Inv.
Proof.
intros Hist T Fuel Inv z P On Time _.
exact(Fuel z P On ltac:(lia) (YiYR G s x Hist z P ltac:(lia))).
Qed.
Section Driver.
Variables(lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Variables(s0:S) (k:N).
Local Abbreviation start:=(set_clock k s0).
Local Abbreviation G:=(Qwg.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Entry s x:=(ordinary_storage_entry start s x bs pl rows n bo arr tx log buf dir msg fence first owns G).
Definition ordinary_entries(s:S) :=forall x,live_history G s x ->Yan Yaq x=true ->lower+1<clock x -> (forall Inv,YkM s(clock x-1)Inv) ->Entry s x.
Theorem ordinary_meter_heads input ctxt s finish out:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->mapped start ->reached QG.entry_call start driver s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(driver,s)=(Some(panSem.Return out),finish) ->lower<=clock finish ->G s ->ordinary_entries s ->ordinary_range_roots start(lower+1) ->ordinary_range_debits start(lower+1) ->ordinary_head_inputs start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns s.
Proof.
intros D M Root U P RunDriver EndDriver Live Build Roots Due.
assert(Block:forall x:S,G x ->YgB0 x).
{ intros x(((hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&Bs&_) &_) &_).
exists bs;split;[exact Bs|change(w2n Yy)with scratchStart in Hi;lia]. }
assert(Move:YiZB start s(lower+1)G(YbX start)).
{ intros x y Pfx On Run Next Time Hist A B Prev.
exact(Due s x y Root Pfx On Run Next Time Prev). }
enough(Fuel:YkM s(lower+1)G).
{ split;[|exact Fuel].
intros x Hist Guard Time.
pose proof(YikW s finish x out(YJ _ _(proj1 M)_ _ Root)RunDriver(YVg G s x Hist)Guard)as Tick.
exact(Build x Hist Guard ltac:(lia) (ordinary_prefix_meter s G x(lower+1)Hist ltac:(lia)Fuel)). }
intros last Past On End History.
pose proof(Yay _ _ _ _(Yck s last Past))as Limit.
pose proof(Roots s Root ltac:(lia))as Seed.
assert(Prev:Yq6 s(clock last-1)).
{ refine(YiZC input ctxt s0 k s(lower+1)G(clock last-1)D M Root _ _ Seed ltac:(lia)_ _ Move).
- intros p w f args b ls sh C0 S0 A E B;exact(U p w f args b ls sh C0 S0 A E ltac:(lia)).
- intros tag w sp fp S0 B;exact(P tag w sp fp S0 ltac:(lia)).
- intros x Prefix Guard Time.
pose proof(YiYR G s last History x Prefix ltac:(lia))as H.
split;[exact H|].
inversion H as[|a b A B C E L Succ];subst x.
+destruct(Block s Live)as(w&WordAt&Small);exists w;exact(conj WordAt Small).
+exact(Block b(Succ Guard)).
- intros c Le Fuel x H Guard T.
exact(proj1(proj1(proj1(Build x H Guard ltac:(lia) (ordinary_prefix_meter s G x c H T Fuel))))). }
exact(YVh s _ G Prev last Past On ltac:(lia)History).
Qed.
End Driver.
End Qrq.
Module QrX.
Import QccX QccY QccZ QfE Qcca Q6n Qh3 Qrp Qccb Qgz Qcce Ql6 Qtj Qccf Qk0 QdU Qccp QbI Qgf Qa9 QaU.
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
Import QfR Qe5 Qat Qdw QbZ Qd5 QaF FrameIterationWork Qa5 QbR QaG QaR QaI QbF Qji Qb9 QpS Qcp QJ Qab Qaj Qccx QlO QiH QhE QlL QcF QjV QN Qau QG Qa3 Qcu.
Import BBCopy QbI.
Import Ql6 Qgz QdU Qk0 Qjp Qj1 QaC QvL Qah QQ Qao QrO Qcd5 Qx1 Qjr Qd2 Qan Qk9 QrN Qai QbS QY QcbC Qjg Qeb QsD QpI Qsc Qpz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC Qe5 Qat Qdw Qan QaF FrameIterationWork Qa5 QaG QaR QQ QaI Qai Qb9 QJ Qaj Qo2 QlO Qoi QiH QhE Qjw Qpg Qsg QqO Qjp Qj1 QcF QN QG Qa3 Qcu.
Import Qrc Qo7 QcU Qgw Qpe Qah Qh0 Qbr QT QsI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcd2 QrM QcbC QvL QG Qao Qab QcK.
Import SourceSemantics.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycp s.
Theorem YFh input ctxt s0 k head lower stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgM start driver head ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbV bs tx log bo arr floor ->bytes=w2n stop-w2n packet ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->Yjv head msg owns ->YijH bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start head lower.
Proof.
intros D start(out&Init&In)U P Nib Sp Pl Bounds Size Room Base Query a b op At Fetch No Ar Hash Cases Missing Ops Diff E Time Origin Live Writer Ne Outside wide Why Incl.
assert(Kind:(w2n op=240 \/w2n op=245) \/ (w2n op=241 \/w2n op=242) \/(w2n op=244 \/w2n op=250) \/w2n op=255 \/w2n op=85 \/w2n op=84 \/w2n op=71 \/w2n op=49 \/w2n op=63 \/w2n op=59 \/w2n op=60).
{ clear -Writer Ne Outside.
cbn[YfP YnS List.In]in Writer,Outside.
repeat destruct Writer as[W|Writer];try contradiction;rewrite<-W in*;try contradiction;tauto. }
destruct Origin as(pre&Prefix&On&Cut&Eq&History&Heads&Storage&Copy&Limit&sel&ReadSel&Clear&Pick).
destruct Heads as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &Keys) & (Full&Pack&Owned&_) &Targets&Journal).
destruct(YaM _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:YaB a ev rec)by(change(YaB(Yl a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Ygs a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycb a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya6(Yl pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_&Sponge&Bl&End& (e&r&aa&ak&_&_&_&Links) &Core&_&Jname&Jcap).
pose proof Links as((EvA&_) &T&_).
pose proof(proj1(proj1 Entry))as Active.
unfold YE in EvA,Active;rewrite Active in EvA;injection EvA as<-.
pose proof(Yhc a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaI pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&Xi) &_).
pose proof(Ygw pre a root stack ev rec tail l Nest(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(Yho start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(Yi3 pre a bs tx msg fence first _(f_equal(@memory 64 _)Eq) (f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.
pose proof Bounds as(BL&LB&BA&AT&AF).
pose proof T as(ptr&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&SizeM&First&Bs&Ts&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(YwU input ctxt s0 k a bs tx log D M(reached_trans _ _ _ _ _ _ Init(reached_trans _ _ _ _ _ _ In At))Bs Ts Jname Fit)as Gap.
assert(Order:Yal bs tx)by(split;[apply YlJ|];lia).
assert(Small:scratchStart<=w2n rec).
{ destruct(proj2 Live)as(p0&r0&_&Low&_&_&Cr&_).
rewrite(proj1(proj2(proj1 Entry)))in Cr;now injection Cr as<-. }
assert(Target:YjH bs tx msg fence first pre ev).
{ destruct(classic(YtK pre ev rec tail))as[Saved|Fresh].
- exact(YuJ pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(YuT head pre bs tx msg fence first ev owns Query(proj1(proj1(proj1 Pre))) (YuU head bs msg pre ev rec tail(proj1 Targets)Chain Fresh)). }
destruct Kind as[Paid|Kind].
{ assert(BufA:Yad a ev)by(change(Yad(Yl a)ev);now rewrite Eq).
pose proof(YgL bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Storage ev rec tail Chain))as Old.
pose proof(proj2(Yho start pre bs tx msg fence first Full Pack Owned)ev rec tail Chain ev rec(or_introl eq_refl))as Log.
assert(Ca:YaI a ev rec tail).
{ pose proof(proj1 Entry)as(Ev0&Cur0&_).
exact(conj Ev0(conj Cur0(YhJ pre a ev rec _(f_equal(@memory 64 _)Eq)Spill))). }
pose proof(Yiir(w2n op)input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak root stack ws dir floor packet stop wide sel D(reached_trans _ _ _ _ _ _ Init(reached_trans _ _ _ _ _ _ In At))Fetch E Xa Fr Space(proj2 Links)U P BufA(YfD bs tx msg fence first pre a ev Eq Target)Paid Time Bl Gap End Old Ca Nest Res(Ys3 pre a bs tx msg fence first ev Eq Log) (Yzm pre a msg Eq Pack)(YBY pre a bs tx msg fence first Eq Owned) (conj Jname Jcap) (conj Sponge(conj Order Handles)) (fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R))Room Bounds(YiYU sel pre a Eq Clear) (Yow _ _ _ _ pre a Eq ReadSel)Sponge(ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ In At)))Nib Sp Pl)as Handler.
unfold YYA;rewrite Size.
destruct Paid as[Q|Q];rewrite Q in Handler|- *;cbn[Y81];cbv zeta.
- intros ls rt res z Enter Site Run Good Tz(Reg&_).
assert(Name:Yoy(strlit "op_create")=Yh(Yax 240))by(vm_compute;reflexivity).
rewrite Name in Site,Run;exact(Handler _ z res Site eq_refl Run Good Reg).
- intros ls rt res z Enter Site Run Good Tz(Reg&_).
assert(Name:Yoy(strlit "op_create2")=Yh(Yax 245))by(vm_compute;reflexivity).
rewrite Name in Site,Run;exact(Handler _ z res Site eq_refl Run Good Reg). }
destruct Kind as[Paid|Kind].
{ assert(BufA:Yad a ev)by(change(Yad(Yl a)ev);now rewrite Eq).
pose proof(YgL bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Storage ev rec tail Chain))as Old.
pose proof(proj2(Yho start pre bs tx msg fence first Full Pack Owned)ev rec tail Chain ev rec(or_introl eq_refl))as Log.
assert(Ca:YaI a ev rec tail).
{ pose proof(proj1 Entry)as(Ev0&Cur0&_).
exact(conj Ev0(conj Cur0(YhJ pre a ev rec _(f_equal(@memory 64 _)Eq)Spill))). }
pose proof(Yiis(w2n op)input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak root stack ws dir floor packet stop wide sel D(reached_trans _ _ _ _ _ _ Init(reached_trans _ _ _ _ _ _ In At))Fetch E Xa Fr Space(proj2 Links)U P BufA(YfD bs tx msg fence first pre a ev Eq Target)Paid Time Bl Gap End Old Ca Nest Res(Ys3 pre a bs tx msg fence first ev Eq Log) (Yzm pre a msg Eq Pack)(YBY pre a bs tx msg fence first Eq Owned) (conj Jname Jcap) (conj Sponge(conj Order Handles)) (fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R))Room Bounds(YiYU sel pre a Eq Clear) (Yow _ _ _ _ pre a Eq ReadSel)Sponge(ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ In At)))Nib Sp Pl)as Handler.
unfold YYA;rewrite Size.
destruct Paid as[Q|Q];rewrite Q in Handler|- *;cbn[Y81];cbv zeta.
- intros ls rt res z Enter Site Run Good Tz(Reg&_).
assert(Name:Yoy(strlit "op_call")=Yh(Yax 241))by(vm_compute;reflexivity).
rewrite Name in Site,Run;exact(Handler _ z res Site eq_refl Run Good Reg).
- intros ls rt res z Enter Site Run Good Tz(Reg&_).
assert(Name:Yoy(strlit "op_callcode")=Yh(Yax 242))by(vm_compute;reflexivity).
rewrite Name in Site,Run;exact(Handler _ z res Site eq_refl Run Good Reg). }
destruct Kind as[Quiet|Kind].
{ assert(BufA:Yad a ev)by(change(Yad(Yl a)ev);now rewrite Eq).
pose proof(YgL bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Storage ev rec tail Chain))as Old.
pose proof(proj2(Yho start pre bs tx msg fence first Full Pack Owned)ev rec tail Chain ev rec(or_introl eq_refl))as Log.
assert(Ca:YaI a ev rec tail).
{ pose proof(proj1 Entry)as(Ev0&Cur0&_).
exact(conj Ev0(conj Cur0(YhJ pre a ev rec _(f_equal(@memory 64 _)Eq)Spill))). }
pose proof(Yiit(w2n op)input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak root stack ws dir floor packet stop wide sel D(reached_trans _ _ _ _ _ _ Init(reached_trans _ _ _ _ _ _ In At))Fetch E Xa Fr Space(proj2 Links)U P BufA Quiet Time Bl Gap End Old Ca Nest Res(Ys3 pre a bs tx msg fence first ev Eq Log) (Yzm pre a msg Eq Pack)(YBY pre a bs tx msg fence first Eq Owned) (conj Jname Jcap) (conj Sponge(conj Order Handles)) (fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R))Room Bounds(YiYU sel pre a Eq Clear) (Yow _ _ _ _ pre a Eq ReadSel)Sponge(ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ In At)))Nib Sp Pl)as Handler.
unfold YYA;rewrite Size.
destruct Quiet as[Q|Q];rewrite Q in Handler|- *;cbn[Y81];cbv zeta.
- intros ls rt res z Enter Site Run Good Tz(Reg&_).
assert(Name:Yoy(strlit "op_delegatecall")=Yh(Yax 244))by(vm_compute;reflexivity).
rewrite Name in Site,Run;exact(Handler _ z res Site eq_refl Run Good Reg).
- intros ls rt res z Enter Site Run Good Tz(Reg&_).
assert(Name:Yoy(strlit "op_staticcall")=Yh(Yax 250))by(vm_compute;reflexivity).
rewrite Name in Site,Run;exact(Handler _ z res Site eq_refl Run Good Reg). }
destruct Kind as[IsDestruct|Kind].
{ assert(Fetch255:eval a Yar=Some(ValWord(n2w 255)))by(unfold w2w in Fetch;now rewrite IsDestruct in Fetch).
pose proof(YgL bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Storage ev rec tail Chain))as Old.
pose proof(proj2(Yho start pre bs tx msg fence first Full Pack Owned)ev rec tail Chain ev rec(or_introl eq_refl))as Log.
assert(Ca:YaI a ev rec tail).
{ pose proof(proj1 Entry)as(Ev0&Cur0&_).
exact(conj Ev0(conj Cur0(YhJ pre a ev rec _(f_equal(@memory 64 _)Eq)Spill))). }
unfold YYA;rewrite IsDestruct;cbn[Y81];cbv zeta.
intros ls rt res z Enter Site Run Good Tz(Reg&_).
pose(call:=set_locals ls(dec_clock(YaY a(w2w op)))).
assert(Name:Yoy(strlit "op_selfdestruct")=Yh guestFn_op_selfdestruct)by(vm_compute;reflexivity).
rewrite Name in Site,Run.
rewrite Size in Reg.
destruct(Yiiu input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak root stack ws dir floor packet stop wide sel D(reached_trans _ _ _ _ _ _ Init(reached_trans _ _ _ _ _ _ In At))Fetch255 E Xa Fr Space(proj2 Links)U P(proj2(proj1 Live)) (YfD bs tx msg fence first pre a ev Eq Target)Time Bl Gap End Old Ca Nest Res(Ys3 pre a bs tx msg fence first ev Eq Log) (Yzm pre a msg Eq Pack)(YBY pre a bs tx msg fence first Eq Owned) (conj Jname Jcap) (conj Sponge(conj Order Handles)) (fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R))Room Bounds(YiYU sel pre a Eq Clear) (Yow _ _ _ _ pre a Eq ReadSel)Sponge(ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ In At)))Nib Sp Pl call z res Site eq_refl Run Good Reg)as(Rz&Stack).
rewrite<-Size in Rz.
split;[exact Rz|exists ev,rec;exact(conj Fr(conj Small(conj Space Stack)))]. }
destruct Kind as[IsStore|[IsSload|[Self|Kind]]].
{ assert(Fetch85:eval a Yar=Some(ValWord(n2w 85)))by(unfold w2w in Fetch;now rewrite IsStore in Fetch).
pose proof(YgL bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Storage ev rec tail Chain))as Old.
unfold YYA;rewrite IsStore;cbn[Y81];cbv zeta.
intros ls rt res z Enter Site Run Good Tz(Reg&_).
pose(call:=set_locals ls(dec_clock(YaY a(w2w op)))).
assert(Name:Yoy(strlit "op_sstore")=Yh guestFn_op_sstore)by(vm_compute;reflexivity).
rewrite Name in Site,Run.
rewrite Size in Reg.
destruct(Yiiv input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak((ev,rec)::tail)ws dir floor packet stop wide sel D(reached_trans _ _ _ _ _ _ Init(reached_trans _ _ _ _ _ _ In At))Fetch85 E Xa Fr Space(proj2 Links)U P(proj2(proj1 Live)) (YfD bs tx msg fence first pre a ev Eq Target)Time Bl Gap End Old(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R))Room Bounds(YiYU sel pre a Eq Clear) (Yow _ _ _ _ pre a Eq ReadSel)Sponge(ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ In At)))Nib Sp Pl call z res Site eq_refl Run Good Reg)as(Rz&Stack).
rewrite<-Size in Rz.
split;[exact Rz|exists ev,rec;exact(conj Fr(conj Small(conj Space Stack)))]. }
{ assert(Fetch84:eval a Yar=Some(ValWord(n2w 84)))by(unfold w2w in Fetch;now rewrite IsSload in Fetch).
pose proof(YgL bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Storage ev rec tail Chain))as Old.
assert(BufA:Yad a ev)by(change(Yad(Yl a)ev);now rewrite Eq).
unfold YYA;rewrite IsSload;cbn[Y81];cbv zeta.
intros ls rt res z Enter Site Run Good Tz(Reg&_).
pose(call:=set_locals ls(dec_clock(YaY a(w2w op)))).
assert(Name:Yoy(strlit "op_sload")=Yh guestFn_op_sload)by(vm_compute;reflexivity).
rewrite Name in Site,Run.
rewrite Size in Reg|-*.
destruct(Yiiy input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak ws dir floor packet stop wide sel D(reached_trans _ _ _ _ _ _ Init(reached_trans _ _ _ _ _ _ In At))Fetch84 E Xa Fr Space(proj2 Links)U P Time BufA Old(proj2(proj1 Live)) (YfD bs tx msg fence first pre a ev Eq Target)Gap Bounds Room(fun p len R=>Incl p len(Base p len R)) (fun p len R=>Incl p len(Pick p len R)) (YiYU sel pre a Eq Clear) (Yow _ _ _ _ pre a Eq ReadSel)call z res Site eq_refl Run Good Reg)as(St&Rz).
split;[exact Rz|exists ev,rec;exact(conj Fr(conj Small(conj Space(proj1(proj1(proj1 St))))) )]. }
{ unfold YYA;rewrite Self;cbn[Y81];cbv zeta.
intros ls rt res z Enter Site Run Good Tz(Reg&_).
pose(call:=set_locals ls(dec_clock(YaY a(w2w op)))).
assert(Name:Yoy(strlit "op_selfbalance")=Yh guestFn_op_selfbalance)by(vm_compute;reflexivity).
rewrite Name in Site,Run.
rewrite Size in Reg|-*.
assert(O:YgM start(Yh guestFn_op_selfbalance)call).
{ exists out;exact(conj Init(reached_trans _ _ _ _ _ _ In(reached_trans _ _ _ _ _ _ At Site))). }
destruct(Yiiz bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide(fun p len R=>Incl p len(Base p len R))Room input ctxt s0 k lower call z ev rec res D U P O Nib Sp Pl Bounds ltac:(lia)Entry Fr Space(YfE a call _ _ _ _ _ _ _ _ _ _ _ _ eq_refl(proj1 Handles)) (YfD bs tx msg fence first pre call ev Eq Target)Reg Run Good Tz)as(St&Rz).
split;[exact Rz|exists ev,rec;exact(conj Fr(conj Small(conj Space(proj1 St))))]. }
assert(Whole:forall f,(Yoy f=Yh guestFn_op_balance \/Yoy f=Yh guestFn_op_extcodehash \/Yoy f=Yh guestFn_op_extcodesize) \/ (Yoy f=Yh guestFn_op_extcodecopy/\w2n op=60) ->forall ls rt r z,QJ.entry_call(YaY a(w2w op))f nil(Yoy f)ls rt ->let call:=set_locals ls(dec_clock(YaY a(w2w op)))in reached Yz a(Yoy f)call ->evaluate(Yoy f,call)=(r,z) ->Yah r ->lower<=clock z -> (YbB call bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet bytes/\Yaw call) /\Ycp call -> (YbB z bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet bytes/\Yaw z) /\Ycp z).
{ intros f Body ls rt res z Enter call Site Run Good Tz((Reg&Cl) &_).
assert(Ba:Ycj a root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak a)by exact(conj Nest(conj(conj Xa(conj Res(fun _ _=>eq_refl)))(conj(conj(proj1 Entry)(proj2 Links))Handles))).
destruct(Ygr a a call root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak eq_refl Ba)as(_& (Xc&Rc&_) &LF&Ic).
assert(Bc:Ycj call root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak call)by exact(conj Nest(conj(conj Xc(conj Rc(fun _ _=>eq_refl)))(conj LF Ic))).
rewrite Size in Reg|-*.
pose proof(Yow dir _ _ _ pre call Eq Limit)as Read.
assert(O:YgM start(Yoy f)call).
{ exists out;exact(conj Init(reached_trans _ _ _ _ _ _ In(reached_trans _ _ _ _ _ _ At Site))). }
destruct Body as[Body|(Body&Byte)].
- destruct(YijI bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide ev rec input ctxt s0 k lower call root stack tail l aa ak(Yoy f)z res D U P Nib Sp Pl Bounds Order ltac:(lia)O Room(fun x len R=>Incl x len(Base x len R))Body Bc Run Good Tz(conj(conj Reg(conj Cl(YP9 call dir _ _ _ wide Incl Read)))(proj1(proj1 Xc))))as((Rz&Cz&_) &St).
split;[exact(conj Rz Cz)|exists ev,rec;exact(conj Fr(conj Small(conj Space St)))].
- assert(BufC:Yad call ev)by(change(Yad(Yl a)ev);now rewrite Eq).
assert(CopyC:Yem call)by(exact(Copy(or_introl Byte))).
destruct(Yij9 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide ev rec input ctxt s0 k lower call root stack tail l aa ak(Yoy f)z res D U P Nib Sp Pl Bounds Order ltac:(lia)O Room(fun x len R=>Incl x len(Base x len R))Body CopyC BufC Bc Run Good Tz(conj(conj Reg(conj Cl(YP9 call dir _ _ _ wide Incl Read)))(proj1(proj1 Xc))))as((Rz&Cz&_) &St).
split;[exact(conj Rz Cz)|exists ev,rec;exact(conj Fr(conj Small(conj Space St)))]. }
unfold YYA;destruct Kind as[Byte|[Byte|[Byte|Byte]]];rewrite Byte;cbn[Y81];cbv zeta.
- apply(Whole(strlit "op_balance"));left;left;vm_compute;reflexivity.
- apply(Whole(strlit "op_extcodehash"));left;right;left;vm_compute;reflexivity.
- apply(Whole(strlit "op_extcodesize"));left;right;right;vm_compute;reflexivity.
- apply(Whole(strlit "op_extcodecopy"));right;split;[vm_compute;reflexivity|exact Byte].
Qed.
End Driver.
Lemma Y3f {F}(head:state 64 F)msg(small large:word 64->N->Prop):Yjv head msg small ->(forall b len,small b len ->large b len) ->Yjv head msg large.
Proof.
intros Root Ext key K;destruct(Root key K)as(Fit&Query).
split;[exact Fit|intros a W].
destruct(Query a W)as(p&len&R&C);exists p,len;exact(conj(Ext p len R)C).
Qed.
End QrX.
Module Q0K.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QfR FrameIterationWork QQ QaI Qac Qb9 QJ QcF QjV QN Qbs Qcu.
Import Qbr Qb8 QaR Qa5 Qr8 QbU QaB Qcp Qaf Qab Qao QhE QlO Qcs.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycp s.
  Theorem YikX(s:state 64 F)lower:mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->L s ->Y1R bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower ->forall x,Qbr.driver_prefix s x ->Yan Yaq x=true ->lower<=clock x ->live_history L s x/\L x.
Proof.
intros M Owned Room Init(Finish&Other)iterState Past.
assert(Gf:forall x y,Yl y=Yl x ->G x ->G y).
{ intros x y E(R&W);split;[exact(Ygs x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Ycb x y E W). }
assert(Lf:forall x y,Yl y=Yl x ->L x ->L y).
{ intros x y E(R&ev&rec&Fr&Low&Gap&Stack);split;[exact(Gf x y E R)|exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(Ya6(Yl y)ev rec);now rewrite E]]]]. }
induction Past as[|pre y Prefix IH On0 Iter];intros On Cut.
- split;[exact(Yi0I L s)|exact(Lf s(Yc8 s)eq_refl Init)].
- destruct(Ye8 _ On0)as(w0&Guard0&NZ&Pos0).
pose proof(evaluate_clock _ _ _ _ Iter)as ClockBound;change(clock y<=clock pre-1)in ClockBound.
assert(Above:lower+1<=clock pre)by lia.
destruct(IH On0 ltac:(lia))as(History&Old).
pose proof(Lf pre(dec_clock pre)eq_refl Old)as Before.
pose proof(reached_child _ _ _ _ _ _(Yck s pre Prefix)(while_body_run _ _ _ w0 Guard0 NZ Pos0))as At.
enough(NextLive:L y)by exact(conj(history_next L s pre y History Prefix On0 Iter Old(fun _=>NextLive))NextLive).
destruct(YbMV driver s(dec_clock pre)y(YJ _ _(proj1 M)_ _ At)At Iter)as[(mid&fin&Site&_&Done&Frame&End& ->)|(pc&out&Site&Body& ->)].
+assert(Origin:YdR L s mid lower)by(exists pre;exact(conj Prefix(conj On0(conj Above(conj Frame History))))).
destruct(Finish _ _ Site Done End Cut Origin(Lf _ _ Frame Before))as(Z& [Stop|Next]).
*exfalso;destruct(Ye8 _ On)as(w&Guard&Pos&_).
pose proof(Ycw(dec_clock pre)fin(strlit "done")(strlit "go")(n2w 0)ltac:(discriminate)Stop)as Go.
cbn[Yaq eval]in Guard;rewrite Go in Guard;injection Guard as<-;contradiction Pos;reflexivity.
*eapply(Lf fin);[reflexivity|exact Next].
+set(a:=Ybg(YaX(dec_clock pre))pc)in*.
pose proof(Lf(dec_clock pre)a eq_refl Before)as La;destruct(YTW a out Body)as(op&Fetch).
assert(Origin:YdR L s a lower)by(exists pre;exact(conj Prefix(conj On0(conj Above(conj eq_refl History))))).
assert(Next:L out).
{ destruct(classic(Ye5 a op))as[Test|No];[|exact(Other a out op Site Fetch No Body Cut Origin La)].
destruct La as(Ga&ev&rec&Fr&Low&Gap&St).
pose proof(proj1(proj1 Ga))as(hp&os&fs&ws0&Ptr&_&Max&_).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YGE a out ev rec hp op Test Fetch Ma Fr Low Gap St Ptr Max Body)as(S&K&W).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
split;[exact(Yi0K bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a out hp Ma Owned Room Dom Byte Ptr K W Ga)|exists ev,rec;auto]. }
eapply(Lf out);[reflexivity|exact Next].
Qed.
End Driver.
End Q0K.
Module Q0v.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QgB QdQ QJ3 QU FrameIterationWork QQ QaI Qac Qb9 QlO QcSF QcF QN Qcu.
Import Qoi QMX Quv Qt4 QcSL Qgz QcSW Qdw Qab QcSY QbS QaC Qat QcSZ Qfo QcSb QcWe Qy9 QcWh QPE QJ QaG QcWi.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycp s.
  Definition YikY(s:state 64 F)lower:=forall a b,reached driver s Ybq a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybq,a)=(None,b) ->lower<=clock b ->YdR L s a lower ->L a ->forall ep,evaluate(QdQ.epilogue_call,a)=(None,ep) ->lower<=clock ep ->forall frames,YfX bs pl rows n bo arr tx log buf msg fence first a frames ->YzB a dir(w2n tx).
Theorem YikZ s lower:mapped s ->owns packet bytes ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->YbV bs tx log bo arr floor -> (forall a,YdR L s a lower ->exists frames,YfX bs pl rows n bo arr tx log buf msg fence first a frames) ->YikY s lower -> (forall a,reached driver s Ybq a ->YbC a log ->YF4 a lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns Ybq) ->YiML bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower ->Y1R bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower.
Proof.
intros M Owned Room Cover Bounds Storage Sites Publish(Child&Dispatch).
split;[|exact Dispatch].
intros a b At Done E Cut Origin(Ga&Sa).
pose proof(path_mapped _ _ _ _ M At)as Ma.
destruct(YetV a b Done E)as(ep&_&Epi&Exit).
assert(Time:lower<=clock ep).
{ destruct Exit as[(_&Run)|(_&_&Run)];pose proof(evaluate_clock _ _ _ _ Run);lia. }
destruct(Storage a Origin)as(frames&Head).
pose proof(Sites a b At Done E Cut Origin(conj Ga Sa)ep Epi Time frames Head)as Keep.
destruct(YiN0 a ep bs pl rows n bo arr tx log buf msg fence first frames floor Ma Bounds(proj2 Ga)Head Epi)as(Links&Protected&Move).
assert(Ge:G ep).
{ split;[|exact Links].
pose proof Head as(_&_&_&address&lo&prior&Low&State&Floor&Gap).
assert(Active:Yj7 a bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx)).
{ exists prior;split;[exact State|intros p R;exact(N.le_trans _ _ _ Low(Floor p R))]. }
exact(YiN7 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns a ep frames Cover Room Ma(proj2 Ga)Bounds Head Epi(YiND bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns a ep(fun b len K=>Cover b len(or_introl K)) (YiNF bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns a ep address Ma(proj2 Ga)Bounds Active(proj2(proj1 Ga))Keep)) (proj1 Ga)). }
destruct Exit as[(_&Run)|(Kind&Path&Arm)].
- split;[|left;exact(YbMN ep b Run)].
exact(YiM2 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ep b(YI _ _ _ _ Epi Ma)Owned Room Run Ge).
- assert(Restore:YiX0 ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Yf8).
{ intros q args site ls rt rv z Hit Here Enter call Ev TimeZ Reg Lnk Different.
pose proof(YiX9 bs pl rows n bo arr tx log buf dir msg fence first a ep frames floor ws packet bytes Ma(proj2 Ga)Bounds Head(proj2(proj1 Ga))Keep Epi)as Seed.
destruct Sa as(ev&rec&Fr&_&_&Act&_).
assert(Ae:YE ep ev).
{ unfold YE;rewrite(proj1(proj2 Protected)(strlit "ev")ltac:(cbn;auto));exact Act. }
exact(YiXA bs pl rows n bo arr tx log buf dir msg fence first ep call floor(YI _ _ _ _ Epi Ma)Bounds Seed(Yfe1 ep site call eq_refl(@YiXL F ep ev q site args(YI _ _ _ _ Epi Ma)Ae Fr Hit Here))). }
assert(Names:YbC a log).
{ destruct Head as(_&_&_&_&_&_&_& (_&_&_&_& (_&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_) &_) &_).
exact(conj J Cap). }
pose proof(Yi03 a lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns Ybq Yf8 ep Path(Publish a At Names))as All.
exact(Child a b At Done E Cut Origin(conj Ga Sa)ep Epi Kind Arm Ge Protected Path(YiX1 ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Yf8(YI _ _ _ _ Epi Ma)Cover Room Bounds Restore)All).
Qed.
End Driver.
End Q0v.
Module QceZ.
Import QY Qah Qpe QcXN QcR0 QbI Qab Qbr QcQ8 QeY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC Qe5 Qg6 Qat Qb1 QgB QU Qdw Qge Qan QaF FrameIterationWork Qa5 QaG Qnh QaR QQ QaI Qb8 Qai Qb9 Qaj QrV Qna QiH Qqg Qpg Qsg Qjp Qj1 QjK QcF Qb4 QaQ QN QgC QG Qay Qcu.
Import Qrc Qo7 Qpz QcQ8 QcR0 QhE Qbr QbF Qa3 QbV Qgw QcTv QqO Qgz QJ QcU Q0K QlO Qo2 QcSL QV9 Q0v Qoi Qx1 Qd2 Qjw QbS QdQ Qcw QbR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycp s.
  Theorem Yika input ctxt s0 k(s:state 64 HostMemory.HostMemory)lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YbO start lower ->code start=Yi ->reached QG.entry_call start driver s ->Yh6 start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 -> (forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->w2n(YD bs)+64<=w2n arr+128 ->YbV bs tx log bo arr floor -> (forall x,reached driver s Yb7 x ->YbC x log) ->YZ s bs tx msg fence first owns ->Yjv s msg owns -> (Yn2(Yc8 s) ->Ypo s bs msg(Yc8 s)) -> (forall child,YE s child ->Ybi s child msg) -> (forall ev,YE s ev ->Ybk s ev 16=0) ->mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->Ynu owns s ->YAL bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower -> (lower+1<=clock s ->YrW start bs pl rows n bo arr tx log buf msg fence first(Yc8 s)) ->YkM s lower L -> (forall a b(op:word 8),reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye5 a op ->~Yk0 op ->w2n op<>64 ->YH2(w2n op) ->~(w2n op=71/\Ynu owns a) -> (forall ev,YE a ev ->YuE(w2w op)<=Ybk a ev 16/\(Ybk a ev 16=0 ->w2n op=71)) ->Yx a<>Yx s ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->YdR L s a lower ->L a -> (List.In(w2n op)YfP ->YiG0 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower)) ->Ybc start pl ->YgM start driver s -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->L s -> (forall a b,reached driver s Ybq a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybq,a)=(None,b) ->lower<=clock b ->YdR L s a lower ->L a ->forall ep,evaluate(QdQ.epilogue_call,a)=(None,ep) ->eval ep YlE=Some(ValWord(n2w 0)) ->evaluate(Yf8,ep)=(None,b) ->G ep ->YiMJ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ep lower) ->YikY bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s lower ->forall x,Qbr.driver_prefix s x ->Yan Yaq x=true ->lower<=clock x ->live_history L s x/\L x.
Proof.
intros D start U P Seeds Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance Entry Fuel Dispatch Nib Under SubR Init Inputs Restore.
pose proof Dispatch as Dispatch0;clear Dispatch.
assert(Dispatch:(forall a b(op:word 8),reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye5 a op ->~Yk0 op ->w2n op<>64 ->YH2(w2n op) ->~(w2n op=71/\Ynu owns a) -> (forall ev,YE a ev ->YuE(w2w op)<=Ybk a ev 16/\(Ybk a ev 16=0 ->w2n op=71)) ->Yx a<>Yx s ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->YdR L s a(lower+1) ->L a -> (List.In(w2n op)YfP ->YiG0 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower))).
{ intros a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time O.
exact(Dispatch0 a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time(Ymn _ _ _ _ O)). }
assert(Map:mapped start)by exact(conj Code(YQ _ _ _ D)).
pose proof(YiMY bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower Code At Empty M Own Room Target Balance Fuel Dispatch)as Pass.
pose proof(YiZA bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k s lower D U P Seeds Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance Entry Fuel Dispatch)as Step.
destruct(Ycn _ _ _ U P)as(Up&Sp).
assert(Earlier:YiMT start s(lower+1+1)bs tx msg fence first(payment_history L s)).
{ intros x y j Past On Run Next Lx Ly Time;exact(Step x y j Past On Run Next Lx Ly ltac:(lia)). }
destruct(Seeds lower(N.le_refl _))as(Ready&Auth&Prologue&Seed&Light&LaunchReady&Layout&Clean).
assert(Heads:forall x,live_history L s x ->Yan Yaq x=true ->lower+1+1<=clock x ->YhO start s bs pl rows n bo arr tx log buf msg fence first L x).
{ refine(proj2(YiZ8 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k s(lower+1)D Up Sp(fun h B=>Seeds h ltac:(lia))Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target _ _ _ Earlier _)).
- intros a u op A Fetch Byte T Run Time;exact(Balance a u op A Fetch Byte T Run ltac:(lia)).
- intro T;exact(Entry ltac:(lia)).
- intros x Past On Time;exact(Fuel x Past On ltac:(lia)).
- intros a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time(pre&Past&On&Cut&Same&Hist)Live Writer wide W SubW steps dest fn args ret Route Here res z Run Flow EndTime.
assert(EarlierTime:lower+1+1<=clock pre)by lia.
exact(Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E ltac:(lia) (ex_intro _ pre(conj Past(conj On(conj EarlierTime(conj Same Hist)))))Live Writer wide W SubW steps dest fn args ret Route Here res z Run Flow ltac:(lia)). }
assert(Ext:forall x,live_history L s x ->Yan Yaq x=true ->lower+1<=clock x ->Yip bs pl rows n bo arr tx log buf msg fence first x).
{ intros x0 Hist0 On0 Time0.
refine(YYE input ctxt s0 k s(lower+1)bs pl rows n bo arr tx log buf msg fence first L D At _ _ Entry(fun x Hist On Time=>proj1(proj2(Heads x Hist On Time))) (YiRj input ctxt s0 k s(lower+1)bs pl rows n bo arr tx log buf msg fence first L D At Up Sp(N.le_trans _ _ _ Sponge Low)_ _(YiRm start s lower bs pl rows n bo arr tx log buf msg fence first L Map Fuel _ _))x0 Hist0 On0 Time0).
1,3:exact(proj1 Geo).
1,2:destruct Geo as(_&A&B&C&_);lia.
- intros x Past On Time Lx Hist a op Same Here Fetch No Mem ev Active.
destruct(proj1(proj1(Heads x Hist On Time)))as(e&r&tail&root&stack&Exec&_&_&_&_&Buf&_).
change(Yad(Yl a)ev);rewrite Same.
pose proof(proj1(proj1 Exec))as E;unfold YE in E,Active.
rewrite(f_equal(@globals 64 _)Same:globals a=globals x),E in Active;injection Active as<-;exact Buf.
- refine(YiVp input ctxt s0 k s lower lower bs pl rows n bo arr tx log buf msg fence first floor owns _ D At(N.le_refl _)Up Sp Bound Geo(N.le_trans _ _ _ Sponge Low)Query0 Journal _ Heads Light LaunchReady _(YiWt input ctxt s0 k lower lower s bs pl rows n bo arr tx log buf msg fence first floor _ D Layout Up Sp Clean At(N.le_refl _)Geo ltac:(destruct Geo as(_&_&_&Last&_);lia))).
+intros z((R&Link) &_).
exact(conj(proj1 R)(conj(Yet z bs tx msg fence first _ owns(proj1 R)Sub)Link)).
+intros x Past On Time X Hx a u op Same Path Fetch No W Call T.
exact(Pass x Past On ltac:(lia)X Hx a u op Same Path Fetch No W Call ltac:(lia)). }
assert(Chained:forall x,live_history L s x ->Yan Yaq x=true ->lower+1<=clock x ->exists ev rec tail,YaI x ev rec tail).
{ intros x Hist On Time.
destruct(proj1(proj1(proj2(YiZ8 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k s lower D U P Seeds Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance Entry Fuel Step Dispatch)x Hist On Time)))as(ev&rec&tail&root&stack&Exec&_&Spill&_).
pose proof(proj1 Exec)as(E&Cur&_);exists ev,rec,tail;exact(conj E(conj Cur Spill)). }
assert(Stored:forall a,YdR L s a lower ->exists frames,YfX bs pl rows n bo arr tx log buf msg fence first a frames).
{ intros a(x&Past&On&Time&Same&Hist).
destruct(Chained x Hist On Time)as(ev&rec&tail&Chain).
exists((ev,rec)::tail);exact(YgL bs pl rows n bo arr tx log buf msg fence first x a _ Same(Ext x Hist On Time ev rec tail Chain)). }
assert(Sites:Y1R bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower).
{ refine(YikZ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s lower M Own Room SubR Geo Stored Restore _ _).
- intros a Hit Names.
refine(YIz input ctxt s0 k lower Ybq a bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns D U P Nib Sponge Low Arr Floor SubR Bound Geo Names _ _(reached_trans _ _ _ _ _ _ At Hit)Room).
+split;reflexivity.
+destruct Under as(o&Reach&Dr);exists o;exact(conj Reach(reached_trans _ _ _ _ _ _ Dr Hit)).
- refine(YiMQ input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns driver s s D U P Digit Nib Sponge Low Floor Arr Under At _ Room SubR Bound Geo Empty Target _);[constructor|].
refine(YiWx bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k s lower D U P Seeds Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance _(conj Fuel(conj Step(conj Inputs Dispatch0)))).
intro T;right;right;right;exact(proj2(proj2(proj2(proj2(Entry T))))). }
exact(YikX bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower M Own Room Init Sites).
Qed.
End Driver.
End QceZ.
Module Qcea.
Import QcXL Qbr Qa5.
Import Q2i SiteTracker QcSI.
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
Import Qt4 Qat QZ Qjk Qcw FrameIterationWork Qa5 QaR QaI Qac QJ Qab QcWl QcWt QlO Qoi QiH QhE Qgw QcF QN Qcu.
Import QcX2 Q7d Qao Qbs QaG QT QcWz.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.
Import Qsc QcXF Qs2 QWv Q4i QRD QbxL.
Local Opaque guestAst.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Lemma Yikb lower fin child rec parent prev:YFf fin child rec parent prev ->Yj fin parent 216=panSem.Word(n2w 0) -> (forall sn mid,lreach(Yh guestFn_finish_child)fin YcA sn ->Yl sn=Yl fin ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(YcA,sn)=(None,mid) ->Yj mid parent 216=panSem.Word(n2w 0)) ->YiZ1 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns fin lower ->YiYp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns fin lower.
Proof.
intros Facts Zero Room Rows.
destruct Facts as(rd&cp&hp&ew&base&sp&cap&fp&H0&H1&H2&H3&H4&H5&H6&H7&H8&H9&H10&H11&H12&H13&H14&H15&H16&H17&H18&H19&H20&H21&H22&H23&H24&H25&H26&H27&H28&H29&H30&H31&H32&H33&H34&H35&H36&H37&H38).
intros site f args x body ls rt r z Allow Lex Here Enter call Eval End Cut Reg.
destruct(YAY f)eqn:Kind;try exact Logic.I.
- apply YhGH in Kind;subst f;intros ev Active.
destruct(Yg5n fin x site args rec parent prev hp ew H1 H3 H5 H7 H11(or_introl Zero)H10 H9 H15 H16 H17 H31 H32(fun sn mid A B C R=>match H33 sn mid A B C R with conj Pl(conj Room(conj Heap _))=>conj Pl(conj Room Heap)end)H34 H35 Lex Here)as(Parent&_&Write).
unfold YE in Parent,Active;rewrite Parent in Active;injection Active as<-;exact Write.
- apply YhGI in Kind;subst f.
exact(Yet3 x z args body ls rt r(path_mapped _ _ _ _ H1(Yaa _ _ _ _ Lex))Enter Eval End(Yg5V fin x site args rec parent H1 H3 H4 H7 H25 H30 Lex Here)).
- intros Choice ev Active;destruct(bool_decide(f=strlit "set_retdata"))eqn:Ret.
+apply bool_decide_spec in Ret;subst f;intro Nonliteral;left.
refine(YiYu fin x site args rec parent ev H1 H3 H5 H7 Zero H31(fun ds a T E R=>proj1(H32 ds a T E R))_ H34 Lex Here Active Nonliteral).
exact Room.
+refine(Rows site f args x body ls rt r z _ Lex Here Enter Eval End Cut Reg ev Active).
unfold YiYn in Choice;rewrite Ret in Choice;cbn in Choice.
apply orb_true_iff in Choice as[T|T];apply bool_decide_spec in T;auto.
Qed.
End Driver.
End Qcea.
Module Qceb.
Import QceP QcXL Qjx Qcea Ql3 QaW QbV Qbr Qa5.
Import Q2i SiteTracker QcSI.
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
Import Qt4 Qat QZ QgB QdQ QU Qcw Qge FrameIterationWork Qa5 QaU QaR QQ QaI Qb9 QJ Qab QcWl QcWt QlO Qoi QiH QhE Qgw QcF QY QN Qcu.
Import QG QcX2 Q7d Qao QaW Qbs QT QcWz.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.
Import Qsc Qs2 Qai.
Local Opaque guestAst.
Import QcXL QNM Qeu Qsc Qa5 Qbr.
Lemma actual_child_path {F}(mid ep:state 64 F):Ya mid(strlit "done")(n2w 1) ->evaluate(QdQ.epilogue_call,mid)=(None,ep) ->eval ep YlE=Some(ValWord(n2w 0)) ->reached Ybq mid Yf8 ep.
Proof.
intros Done Epi Kind.
assert(On:eval mid YzZ=Some(ValWord(n2w 1)))by(cbn[YzZ Ybq YR Yh guestFn_run_frames body eval];rewrite Done;reflexivity).
assert(Phase:reached Ybq mid YHO mid).
{ change(reached(If YzZ YHO panLang.Skip)mid YHO mid).
eapply reached_child;[apply reached_root|exact(branch_run YzZ YHO panLang.Skip mid(n2w 1)On)]. }
rewrite choose_child_shape in Phase.
assert(Sq:reached Ybq mid(Seq QdQ.epilogue_call YWy)mid)by(eapply reached_child;[exact Phase|apply seq_right_run;rewrite evaluate_eqn;reflexivity]).
assert(Ch:reached Ybq mid YWy ep)by(eapply reached_child;[exact Sq|apply seq_right_run;exact Epi]).
eapply reached_child;[exact Ch|];exact(branch_run YlE YoN Yf8 ep(n2w 0)Kind).
Qed.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycp s.
Definition finish_rows_inputs(start s ep:state 64 HostMemory.HostMemory)lower:=forall pre,live_history L s pre ->Yan Yaq pre=true ->lower+1<=clock pre ->YhO start s bs pl rows n bo arr tx log buf msg fence first L pre ->forall en r z,reached Yf8 ep Qcw.finish_body en ->child_run YHJ(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcw.finish_body en ->Yl en=Yl ep ->YkO pre en ->mapped en ->evaluate(Qcw.finish_body,en)=(r,z) ->Yah r ->lower+1<=clock z ->G en ->forall child rec parent prev,YFf en child rec parent prev ->Yj en parent 216=panSem.Word(n2w 0) ->YiZ1 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower.
Lemma Yikc input ctxt s0 k lower head a ep b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YgR start(lower+1) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YwB start lower ->mapped head ->reached QG.entry_call start driver head ->reached driver head Ybq a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybq,a)=(None,b) ->lower+1<=clock b ->YdR L head a lower -> (forall u,live_history L head u ->Yan Yaq u=true ->lower+1<=clock u ->YhO start head bs pl rows n bo arr tx log buf msg fence first L u) ->evaluate(QdQ.epilogue_call,a)=(None,ep) ->eval ep YlE=Some(ValWord(n2w 0)) ->evaluate(Yf8,ep)=(None,b) ->finish_rows_inputs start head ep lower ->YiYr bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start head ep lower.
Proof.
intros D start Layout U P Clean M Root Hit Done Run Time Origin Heads Epi Kind Arm Rows pre Hist On Cut Head en r z Here Edge Entry Through Men Body Flow Low Ge.
destruct(Ycn _ _ _ U P)as(Up&Sp).
destruct(YikQ input ctxt s0 k lower head a ep b en z r L D Layout Up Sp Clean M Root Hit Done Run Time Origin(fun u H O T=>proj1(proj1(Heads u H O T)))Epi Arm Edge Body)as(Stack&child&rec&parent&prev&Facts&Zero&Room).
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Hit(reached_trans _ _ _ _ _ _(actual_child_path a ep Done Epi Kind)Here)))as Visit.
assert(End:lower+1<=clock z).
{ pose proof(YaP _ _ _ _ Here)as T;rewrite Arm,Body in T;cbn[snd]in T;lia. }
split;[|exact Stack].
exact(Yikb bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns lower en child rec parent prev Facts Zero Room(Rows pre Hist On Cut Head en r z Here Edge Entry Through Men Body Flow End Ge child rec parent prev Facts Zero)).
Qed.
End Driver.
End Qceb.
Module Qcec.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qac Qaq QN QT QfK Qdu Qbf Qaj Qab QQ QJ.
Open Scope N_scope.
Import QOW QfU QpX SiteTracker Qac.
Local Opaque evaluate Yi guestAst arithmetic_reader arithmetic_read_only.
Import Q9g Qjk.
Definition Yikd f:=bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt") ||bool_decide(f=strlit "state_restore") ||bool_decide(f=strlit "create_finish").
Definition Yike(p:prog 64):bool:=match p with|panLang.Call(Some(None,Some(tag,(_,h))))f _=>bool_decide(tag=strlit "EvmErr") &&bool_decide(f=strlit "create_finish") &&Ye9 YebC(YFM Yikd)h|_=>base_leaf p end.
Example creation_checked:Ye9 Yike(YFM Yikd)YcA=true.
Proof. vm_compute;reflexivity. Qed.
Section Effects.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis M:mapped start.
Hypothesis transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis framed:forall x y,Yl y=Yl x ->P x ->P y.
Hypothesis store:forall de dv,YebB(panLang.Store de dv)=true ->ProofBatch0063.QfU.Yxm root start P(panLang.Store de dv).
Hypothesis calls:forall site f args,Yikd f=true ->YN site f args ->YhQ root start P site f args.
Local Lemma checked_finish_phrase leaf q: (forall p,leaf p=true ->ProofBatch0063.QfU.Yxm root start P p) ->Ye9 leaf(YFM Yikd)q=true ->ProofBatch0063.QfU.Yxm root start P q.
Proof.
intros Leaves Check s r z Route Live E Flow.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Route))as Ms.
refine(YET q s P leaf(YFM Yikd)Ms(fun x y _=>transfer x y)_ _ Check r z Live E Flow).
- intros p H x o t At;apply(Leaves p H x o t(Yqu _ _ _ _ _ _ Route At)).
- intros site f args Ok Here x body ls rt o t At Own En R Fin.
pose proof(Yqu _ _ _ _ _ _ Route At)as Path.
apply orb_true_iff in Ok as[Read|Write];[|exact(calls site f args Write Here x body ls rt o t Path Own En R Fin)].
pose proof(proj1(path_mapped _ _ _ _ M(Yaa _ _ _ _ Path)))as C.
destruct En as(vs&_&Lookup&_);rewrite C in Lookup.
destruct(evaluate_invariants _ _ _ _ R)as(D&_&B&_).
exact(transfer x t(Yb2 5 f Read vs body ls rt Lookup(set_locals ls(dec_clock x))t o C R)D B Own).
Qed.
Local Lemma lexical_read p:base_leaf p=true ->ProofBatch0063.QfU.Yxm root start P p.
Proof.
intros Read x r z At L E _;destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
apply(transfer x z);[|exact D|exact B|exact L].
exact(YdA _(Yb2 5)p Read x z r(proj1(path_mapped _ _ _ _ M(Yaa _ _ _ _ At)))E).
Qed.
Theorem Yikf:ProofBatch0063.QfU.Yxm root start P YcA.
Proof.
refine(checked_finish_phrase Yike _ _ creation_checked).
intros p Test.
assert(Cases:base_leaf p=true \/exists tag key h f args,p=panLang.Call(Some(None,Some(tag,(key,h))))f args/\ tag=strlit "EvmErr" /\f=strlit "create_finish" /\Ye9 YebC(YFM Yikd)h=true).
{ destruct p;try(left;exact Test).
destruct o as[[[a|] [[tag[key h]]|]]|];try(left;exact Test).
cbn[Yike]in Test;apply andb_true_iff in Test as[T H];apply andb_true_iff in T as[T F0].
apply bool_decide_spec in T,F0;right;exists tag,key,h,m,l;auto. }
destruct Cases as[B|(tag&key&h&f&args& -> &Tg& -> &H)].
- exact(lexical_read p B).
- subst tag;apply ProofBatch0078.Q9g.lexical_handled_call;[exact framed|reflexivity|apply calls;[reflexivity|cbn;split;reflexivity]|].
refine(checked_finish_phrase YebC h _ H).
intros q Pass;apply orb_true_iff in Pass as[B|S];[exact(lexical_read q B)|].
destruct q;cbn[YebB]in S;try discriminate S;now apply store.
Qed.
End Effects.
End Qcec.
Module Qced.
Import Qab Qcec Qjk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcK Q2i QOW Qcw QbL QbK QaU QAJ QQ Qpx Qi0 Qac Qaq QJ QaW Qaj QlO Qoi QcKI QfU QcF QN QS6 Qnw SiteTracker Qco Qcu.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import extra.
Section Body.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Definition Yikg(en:state 64 F)lower(watch:word 64):=forall site f args x body ls rt r z,(f=strlit "state_restore" \/f=strlit "create_finish") ->lreach Qcw.finish_body en site x ->YN site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->G call ->memory call watch=memory en watch ->G z/\memory z watch=memory call watch.
Theorem Yikh(en z sn mid:state 64 F)r lower watch:mapped en ->empty_word en ->owns packet bytes ->w2n msg+176<=w2n packet ->w2n watch+8<=scratchStart ->Yi07 en bs tx msg fence first ->Yikg en lower watch ->evaluate(Qcw.finish_body,en)=(r,z) ->Yah r ->lower<=clock z ->G en ->lreach Qcw.finish_body en YcA sn ->Yl sn=Yl en ->evaluate(YcA,sn)=(None,mid) ->memory mid watch=memory en watch.
Proof.
intros M EmptyAtEntry Owned Room BelowWatch(kid&rec&parent&Active&Cur&Par&Fk&Fp&Creation)Other Run Flow Cut Init Path Same0 Prefix.
set(Hold:=fun x:state 64 F=>G x/\memory x watch=memory en watch).
set(step:=fun x y=>Hold x ->Hold y).
assert(Scratch:forall p x y o,mapped x ->Yesp x y ->evaluate(p,x)=(o,y) ->step x y).
{ intros p x y o Mx Effect E(Rx&Same).
split;[exact(YiMB bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns p x y o Mx Owned Room Effect E Rx)|].
exact(eq_trans(proj2 Effect watch BelowWatch)Same). }
set(P:=fun x:state 64 F=>exists y,mapped y/\Hold y/\Yx x=Yx y/\memaddrs x=memaddrs y/\be x=be y).
assert(Intro:forall x,mapped x ->Hold x ->P x)by(intros x Mx Gx;exists x;auto).
assert(Move:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y A D B(u&Mu&Gu&Ax&Dx&Bx);exists u;exact(conj Mu(conj Gu(conj(eq_trans A Ax)(conj(eq_trans D Dx)(eq_trans B Bx))))). }
assert(Get:forall x,P x ->Hold x).
{ intros x(y&My& ((Ry&W) &Same) &E&D&B);injection E as Mem Gl.
split;[|now rewrite Mem].
pose proof(proj1 Ry)as(h&os&fs&ws0&Ptr&Al&Max&_).
refine(Yi0K bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns y x h My Owned Room D B Ptr _ _(conj Ry W));intros;[now rewrite Gl|now rewrite Mem]. }
assert(Carry:forall x y,mapped y ->step x y ->P x ->P y).
{ intros x y My S Px;exact(Intro y My(S(Get x Px))). }
assert(Time:forall p x o y,reached Qcw.finish_body en p x ->evaluate(p,x)=(o,y) ->lower<=clock y).
{ intros p x o y At E;pose proof(YaP _ _ _ _ At)as T;rewrite Run,E in T;cbn[snd]in T;lia. }
assert(Plan:ProofBatch0063.QfU.Yxm Qcw.finish_body en P YcA).
{ refine(Yikf Qcw.finish_body en P M Move _ _ _).
- intros x y E;apply(Move x y);[exact(f_equal(@Yx F)E)|exact(f_equal(@memaddrs 64 F)E)|exact(f_equal(@be 64 F)E)].
- intros de dv H x o y Lex Px E Out;pose proof(Yaa _ _ _ _ Lex)as At;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y(YI _ _ _ _ E Mx));[|exact Px].
refine(Scratch _ x y o Mx _ E).
split.
2:{ destruct(YfPx en x _ kid rec parent(proj1 M)Active Cur Par Fk Fp Lex)as(ev&Ev&Fr).
destruct(YrK _ _ _ _ _ At EmptyAtEntry)as(empty&Name).
intros a Low;cbn[YebB]in H;destruct(YjY de)as[k|]eqn:Off in H;[|discriminate H].
destruct(store_step _ _ _ _ _ E)as[(_& ->)|(_&dst&val&m&Dst&Val&Write& ->)];[reflexivity|].
assert(Word:w2n k<280/\exists w,val=ValWord w).
{ destruct dv;cbn[return_value]in H;try discriminate H.
- apply andb_true_iff in H as[O _];apply N.eqb_eq in O;split;[lia|exact(YXw _ _ _ Val)].
- destruct v;cbn in H;try discriminate H;apply andb_true_iff in H as[O K];apply N.eqb_eq in O;apply bool_decide_spec in K;subst.
split;[lia|exact(Ydgd _ _ _ Name _ Val)]. }
destruct Word as(Offset&w& ->);refine(YDs _ _ _ _ _ _ _ Write).
rewrite(Yd8s x de k ev dst Off Ev Dst);cbn;split;[apply(YqX ev(w2n k)a Fr Offset);lia|exact Logic.I]. }
intros key _;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;injection E as _<-;reflexivity.
- intros site f args Pick Here x body ls rt o y Lex Px Enter Body End.
pose proof(Yaa _ _ _ _ Lex)as At.
pose proof(YbI _ _ _ _ _ _ _ _ _ At Here Enter)as Inside.
apply(Carry(set_locals ls(dec_clock x))y(YI _ _ _ _ Body(path_mapped _ _ _ _ M Inside))).
+pose proof(path_mapped _ _ _ _ M At)as Mx.
intros R;assert(Choice:YQh x f args \/step(set_locals ls(dec_clock x))y).
{ assert(Cases:YAY f=finish_local \/f=strlit "state_restore" \/f=strlit "create_finish").
{ unfold Yikd in Pick;repeat rewrite orb_true_iff in Pick.
destruct Pick as[[[H|H]|H]|H];apply bool_decide_spec in H;subst f;auto;left;reflexivity. }
destruct Cases as[Local|Mut].
- left;unfold YQh;rewrite Local;exact(YfPx en x site kid rec parent(proj1 M)Active Cur Par Fk Fp Lex).
- right;intros(Rg&Same).
destruct(Other site f args x body ls rt o y Mut Lex Here Enter Body End(Time _ _ _ _ Inside Body)Rg Same)as(Gy&W).
exact(conj Gy(eq_trans W Same)). }
destruct Choice as[Layout|Keep];[|exact(Keep R)].
exact(Scratch body(set_locals ls(dec_clock x))y o Mx(Yet1 x y f args body ls rt o Mx(YrK _ _ _ _ _ At EmptyAtEntry)Enter Layout Body End)Body R).
+exact(Move x _ eq_refl eq_refl eq_refl Px). }
assert(Ps:P sn).
{ apply(Move en sn);[exact(f_equal(@Yx F)Same0)|exact(f_equal(@memaddrs 64 F)Same0)|exact(f_equal(@be 64 F)Same0)|exact(Intro en M(conj Init eq_refl))]. }
exact(proj2(Get mid(Plan sn None mid Path Ps Prefix I))).
Qed.
End Body.
End Qced.
Module Qcee.
Import Qced QcWl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC Qat QgB Qdw QcK QbS Q2i Qcw QbL QbK QQ Qac QJ QcWe QcWf QcWd QMX QcKH Qoi QcKI QcF QY QN Qar SiteTracker QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import extra.
Section Calls.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Theorem Yiki initial(ep en:state 64 F)lower base len watch:mapped initial ->reached QG.entry_call initial Yf8 ep ->mapped ep ->reached Yf8 ep Qcw.finish_body en ->empty_word en ->owns packet bytes ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->YbV bs tx log bo arr floor ->YiX0 ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Yf8 ->YF4 ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns Yf8 ->Yi07 en bs tx msg fence first ->88<=w2n base ->24<=len ->w2n base+len<=w2n tx ->YA base len watch ->YiXR bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower watch ->Yikg bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower watch.
Proof.
intros M0 Root M Path Empty Owned Room Cover Bounds Restore All(kid&rec&parent&Active&Cur&Par&Fk&Fp&Creation)Low Size High Cell Create site f args x body ls rt o y Pick Lex Here Enter call Body End Time R Same.
pose proof(Yaa _ _ _ _ Lex)as At.
pose proof(reached_trans _ _ _ _ _ _ Path At)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Mx.
destruct Pick as[->| ->].
- split.
+exact(YiX1 ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Yf8 M Cover Room Bounds Restore site args x body ls rt o y Hit Here Enter Body End Time R).
+exact(YiX2 ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Yf8 M Bounds Restore site args x body ls rt o y Hit Here Enter Body End Time R base len Low Size High watch Cell).
- assert(Other:YiMF bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns o x call y(strlit "create_finish")args).
{
destruct(Yi06 en x site args rec kid bs tx msg fence first body ls rt(proj1 Mx)Cur Active Creation Lex Here Enter)as(Ac&Key).
intros _;exists kid;exact(conj Ac(conj Fk(fun _ _=>Key))). }
split.
+pose proof(YbI _ _ _ _ _ _ _ _ _ Hit Here Enter)as Inside.
exact(YiMG bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns initial site x body ls rt(strlit "create_finish")args o y lower M0(reached_trans _ _ _ _ _ _ Root Hit)Here Time Mx Owned Room(YrK _ _ _ _ _ At Empty)Enter Body End(Yi03 ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns Yf8 body _ Inside All)Other R).
+exact(Create site args x body ls rt o y Lex Here Enter Body End Time Other R Same).
Qed.
End Calls.
End Qcee.
Module Qcef.
Import Qae.
Import QhE QcXK QjP Qced Qcee QcWl QsD QcXA QcQb QiH Qt4 Qa2.
Import SourceSemantics.
Import QaR Qbr Qa5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaC Qat QgB QdQ QU Qdw QbS Qcw Qge FrameIterationWork QQ QaI Qac Qb9 QJ Qab QcSW QcSb QcSY QcSZ Qk9 QlO Qoi Qgz QcU QcF QN Qar Qcu.
Import Qo2 QcWd QcKI QbK QbL QY QcWg QcWe QcWh QMX QcWi QPE QG QaG.
Import QcWj SiteTracker.
Import Qay QcWk Qao.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycp s.
Theorem creation_covered start s lower(sel:word 64->N->Prop):mapped start ->reached QG.entry_call start driver s -> (forall a,reached driver s Ybq a ->YbC a log ->YF4 a lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns Ybq) -> (forall base len,sel base len ->88<=w2n base/\24<=len) ->(forall base len,sel base len ->owns base len) ->mapped s ->w2n msg+176<=w2n packet ->w2n(YD bs)+64<=w2n arr+128 -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->YbV bs tx log bo arr floor -> (forall a,YdR L s a lower ->exists frames,YfX bs pl rows n bo arr tx log buf msg fence first a frames) ->finish_body_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s lower sel -> (forall x,live_history L s x ->Yan Yaq x=true ->lower+1<=clock x ->YhO start s bs pl rows n bo arr tx log buf msg fence first L x) ->forall a b,reached driver s Ybq a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybq,a)=(None,b) ->lower+1<=clock b ->YdR L s a lower ->L a ->Yfv dir(w2n arr+128) (w2n tx)sel a ->forall ep,evaluate(QdQ.epilogue_call,a)=(None,ep) ->eval ep YlE=Some(ValWord(n2w 0)) ->reached Ybq a Yf8 ep ->evaluate(Yf8,ep)=(None,b) ->G ep ->YiZ6 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s ep lower.
Proof.
intros M0 Root Publish Sizes Incl M Room KeyBound Cover Bounds Storage Body Heads a b At Done E Cut Origin(Ga&Sa)Read ep Epi Kind Path Arm Ge pre Hist On T Ready en r z HereEn Edge Entry Through Men Run Flow Time Gn child rec parent prev Facts Zero Kid ReadsEn Packet sn mid Lex E0 K Ch R0 Cost.
pose proof(path_mapped _ _ _ _ M At)as Ma.
destruct(Storage a Origin)as(frames&Head).
pose proof(Y7e _ _ _ _ _ Read)as Keep.
destruct(YiN0 a ep bs pl rows n bo arr tx log buf msg fence first frames floor Ma Bounds(proj2 Ga)Head Epi)as(Links&Protected&Move).
assert(Frames:Yi07 en bs tx msg fence first).
{ destruct Origin as(x&Past&Enabled&Tick&Same&H).
pose proof(proj1(Heads x H Enabled Tick))as(Bank&Keys).
exact(Yi09 start x a ep en bs tx msg fence first(proj1 Ma)Same Bank(Yi0B bs tx msg fence first x Keys)Epi Kind Entry Protected). }
pose proof(reached_trans _ _ _ _ _ _ Path HereEn)as ToEn.
assert(Empty:empty_word a)by(destruct Sa as(_&_&_&_&_&_&_&Empty&_);exact Empty).
assert(Cov:Yfv dir(w2n arr+128) (w2n tx)sel en).
{ apply(Yow _ _ _ _ ep en Entry).
exact(YiYe dir tx(w2n arr+128)sel a ep bs pl rows n bo arr log buf msg fence first frames floor Ma(proj2 Ga)Bounds Head Epi Sizes Read). }
enough(C:Yfv dir(w2n arr+128) (w2n tx)sel mid).
{ destruct C as(h0&ps&rs&zs&ix&Ptr&Fr&RegionSpan).
exists h0,ps,rs,zs,ix;split;[exact Ptr|split;[exact Fr|]].
intros p len Piece;destruct(RegionSpan p len Piece)as(Pick&RegionBounds).
exact(conj(Incl p len Pick)RegionBounds). }
destruct(YiIh en sn mid Men E0 R0)as(Dom&Grow).
destruct(evaluate_invariants _ _ _ _ R0)as(_&_&Byte&_).
assert(Ms:mapped sn)by(change(mapped(Yl sn));now rewrite E0).
refine(YN2 dir tx(w2n arr+128)sel en mid Men Cov _ Dom(eq_trans Byte(f_equal be E0))_ _ _).
- intros h H.
destruct(proj1(proj1 Gn))as(hp&_&_&_&Ptr&_&Max&_).
unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(Grow(w2n h)(ex_intro _ h(conj H(conj(N.le_refl _)Max))))as(top&Stop&Gt&_).
exists top;auto.
- rewrite<-(f_equal globals E0:globals sn=globals en).
refine(YbP _ _(YbL _ 18)_ _ sn mid _(proj1 Ms)R0);vm_compute;reflexivity.
- rewrite<-(f_equal globals E0:globals sn=globals en).
refine(YbP _ _(YbL _ 18)_ _ sn mid _(proj1 Ms)R0);vm_compute;reflexivity.
- intros base len Pick LowBase High p Cell.
assert(Below:w2n p+8<=scratchStart).
{ destruct(proj1(proj1 Ga))as(hp&_&_&_&_&_&Max&_&Tx&Fence&Msg&Fit&_).
change(w2n hp<=scratchStart)in Max;unfold YA in Cell;lia. }
refine(Yikh bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en z sn mid r lower p Men(YrK _ _ _ _ _ ToEn Empty) (Cover _ _(or_intror(conj eq_refl eq_refl)))Room Below Frames _ Run Flow ltac:(lia)Gn Lex E0 R0).
assert(Restore:YiX0 ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Yf8).
{ intros q args site ls rt rv z0 Hit Here0 Enter call Ev TimeZ Reg Lnk Different.
pose proof(YiX9 bs pl rows n bo arr tx log buf dir msg fence first a ep frames floor ws packet bytes Ma(proj2 Ga)Bounds Head(proj2(proj1 Ga))Keep Epi)as Seed0.
pose proof Sa as(ev&slot&Fr&_&_&Act&_).
assert(Ae:YE ep ev).
{ unfold YE;rewrite(proj1(proj2 Protected)(strlit "ev")ltac:(cbn;auto));exact Act. }
exact(YiXA bs pl rows n bo arr tx log buf dir msg fence first ep call floor(YI _ _ _ _ Epi Ma)Bounds Seed0(Yfe1 ep site call eq_refl(@YiXL HostMemory.HostMemory ep ev q site args(YI _ _ _ _ Epi Ma)Ae Fr Hit Here0))). }
assert(Names:YbC a log).
{ destruct Head as(_&_&_&_&_&_&_& (_&_&_&_& (_&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_) &_) &_).
exact(conj J Cap). }
pose proof(Yi03 a lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns Ybq Yf8 ep Path(Publish a At Names))as All.
refine(Yiki bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ep en lower base len p M0(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At Path)) (YI _ _ _ _ Epi Ma)HereEn(YrK _ _ _ _ _ ToEn Empty) (Cover _ _(or_intror(conj eq_refl eq_refl)))Room Cover Bounds Restore All Frames(proj1(Sizes base len Pick)) (proj2(Sizes base len Pick))High Cell _).
exact(proj2(Body a b At Done E ltac:(lia)Origin(conj Ga Sa)ep Epi Kind Path Arm Ge en r z HereEn Edge Entry Run Flow ltac:(lia)Gn Frames)base len p Pick LowBase High Cell).
Qed.
End Driver.
End Qcef.
Module Qceg.
Import QfR Qao.
Import QcZK QcZL QcWs Q7d QcWq QcSW Qgw Qgz QcKI QjP QlO Qa5 QaR Qs2 QhE Qge SiteTracker Qjk QU QaP QzM Qcp Qat.
Import Qbr QiH QXe Qt4 QcWv Qbgj QdQ.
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
Import Qdw Qcw Qaa QaG Qcs QQ QaI Qac Qb9 QJ Qab QcWz Q7t Qjg QcF QjV QN Qay Qcu Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>YbB s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycp s.
Theorem Yikj start head lower:mapped head ->owns packet bytes ->w2n msg+176<=w2n packet ->w2n(YD bs)+64<=w2n arr+128 ->YbV bs tx log bo arr floor -> (forall en,reached driver head Qcw.finish_body en ->YbC en log ->Yku bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower(fun u v=>history_setter_heap bs arr tx msg fence first u v/\Yrx u v/\Yaw v)) ->forall a ep en z result child rec parent prev,YdR L head a lower ->L a -> (forall x,live_history L head x ->Yan Yaq x=true ->lower+1<=clock x ->YhO start head bs pl rows n bo arr tx log buf msg fence first L x) -> (forall x,live_history L head x ->Yan Yaq x=true ->lower+1<=clock x ->Yip bs pl rows n bo arr tx log buf msg fence first x) ->evaluate(QdQ.epilogue_call,a)=(None,ep) ->eval ep YlE=Some(ValWord(n2w 0)) ->Yl en=Yl ep ->reached driver head Qcw.finish_body en ->mapped en ->Yaw en ->evaluate(Qcw.finish_body,en)=(result,z) ->lower<=clock z ->YFf en child rec parent prev ->forall sn mid,lreach Qcw.finish_body en YcA sn ->Yl sn=Yl en ->Ya sn(strlit "kind")(n2w 2) ->evaluate(YcA,sn)=(None,mid) ->lower<=clock mid ->YiXf en mid child rec parent prev[]bs tx msg fence first/\YiXi en mid bs tx msg child.
Proof.
intros M Owned Room Bound Geo Setter a ep en z result child rec parent prev(x&Past&On&Tick&Same&Hist)Ga Heads Storage Epi Test Entry Site Me Links Run Time Facts sn mid Path Eq Kind Pre Cut.
pose proof(Heads x Hist On Tick)as Active.
pose proof Active as((Bank&Keys) &Packet&_&Journal).
pose proof(path_mapped _ _ _ _ M(Yck head x Past))as Mx.
assert(Ma:mapped a)by(change(mapped(Yl a));now rewrite Same).
assert(Lx:L x).
{ destruct Ga as((R&W) &ev&slot&Fr&Small&Gap&Stack).
split;[split;[exact(Ygs a x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Same)R)|exact(Ycb a x(eq_sym Same)W)]|].
exists ev,slot;refine(conj Fr(conj Small(conj Gap _))).
change(Ya6(Yl x)ev slot);rewrite<-Same;exact Stack. }
assert(High:YkO x en/\YkO a ep).
{ destruct Bank as(ev&slot&tail&root&stack&Ex&N&Spill&_).
pose proof(proj1 Ex)as(A&C&_).
pose proof(Storage x Hist On Tick ev slot tail(conj A(conj C Spill)))as Head.
destruct(YiN0 a ep bs pl rows n bo arr tx log buf msg fence first _ floor Ma Geo(proj2(proj1 Ga)) (YgL _ _ _ _ _ _ _ _ _ _ _ _ x a _ Same Head)Epi)as(_&Protected&_).
exact(conj(Yps x a en(Ynk x a Same) (Yps a ep en Protected(Ynk ep en Entry)))Protected). }
destruct High as(High&Protected).
destruct(Y0n start x ep en Bank Test Entry High)as(kid&slot&par&prev0&kind&pm&tail&Parent).
pose proof Parent as(Chain&_&_&Fc&Low&Gap&Ahead&Fr&RoomP&Act&Cur&Link).
destruct Facts as(rd&cp&hp&ew&base&sp&cap&fp&H0&H1&H2&H3&H4&H5&H6&H7&H8&H9&H10&H11&H12&H13&H14&H15&H16&H17&H18&H19&H20&H21&H22&H23&H24&H25&H26&H27&_).
unfold YE in Act;rewrite Act in H2;injection H2 as<-.
rewrite Cur in H3;injection H3 as<-.
rewrite(proj1 Link)in H4;injection H4 as<-.
destruct(Yidr en sn slot kid par prev0 kind pm Path Cur Act Link)as(Ch&Tag&Msg).
unfold Ya in Tag,Kind;rewrite Tag in Kind;injection Kind as ->.
assert(Output:holds(suspended_output par slot)(memory x)).
{ refine(holds_local _(memory en)(memory x)_ H26).
intros q[(i&I& ->)|(i&I& ->)];symmetry;apply(proj1 High);change(w2n Yy)with scratchStart;destruct Fr as(_&End&_);assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity);rewrite Yo by(cbn in I;lia);lia. }
destruct(YiXa start x a ep en kid slot par prev0 tail(n2w 2)pm bs pl rows n bo arr tx log buf msg fence first floor Mx Bank Parent Packet(Journal Past Lx x eq_refl)Geo(Storage x Hist On Tick kid slot _ Chain)Same Epi Entry Output)as(Park&Ready).
pose proof(Yi09 start x a ep en bs tx msg fence first(proj1 Ma)Same Bank(Yi0B bs tx msg fence first x Keys)Epi Test Entry Protected)as Frames.
assert(Effect:YiXj en bs tx msg fence first kid slot par prev0 pm lower).
{ refine(YiXy start x en bs pl rows n bo arr tx log buf msg fence first floor kid slot par prev0 pm tail lower Me Bank High Parent Links Geo Ready Park Frames _).
intros s t _ _ _ _ _ _ _ Ret.
exact(Yidp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start head lower M Owned Room Bound Geo Setter x a ep en z result kid slot par prev0 pm tail Past Lx Active Same Epi Entry Me High Site Parent Run Time t Ret). }
destruct(Effect sn mid(Yaa _ _ _ _ Path)Eq Tag Ch Msg Pre Cut)as((Words&Kept&Move&Parked) &Reads&_).
split;[|exact Reads].
split;[exact Words|split;[exact Kept|split;[exact Move|]]].
intros p r[I|[]];injection I as Eq1 Eq2;subst p r;exact(Parked par prev0(or_introl eq_refl)).
Qed.
End Driver.
End Qceg.
Module Qceh.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import HostMemory.
Import FrameIterationWork Qa5 Qc4 Qbr QaR QaI QJ Qfp QN.
Import Qew Qag QbW QhE Qab Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Example directory_checks:forallb(entry_ok(strlit "bal_accounts")YhK)(functions guestAst)=true/\ keeps_key(strlit "bal_accounts")YhK YR=true/\ forallb(entry_ok(Yaf false)YhK)(functions guestAst)=true/\ keeps_key(Yaf false)YhK YR=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import QuS Qmi Qdr.
  End Qceh.
Module QWK.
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
Import lemmas.
Import extra.
Import asm.
Import Parameters.
Import QVX QZ Qau QaK Qbc QwS QaT.
Open Scope N_scope.
  Definition YAu {F}(s:state 64 F)bs v:=exists tab nodes next(i:word 64),Yj s bs 32=panSem.Word tab/\ Yao s tab 40 nodes/\Yao s tab 64 next/\ 0<w2n i<w2n next/\YfR s nodes i 24(n2w 20*n2w 8)%w/\YfR s nodes i 8 v.
Lemma Yikk(P:table_instance->Prop) (xs:list table_instance):exists ys,forall q,List.In q ys<->List.In q xs/\P q.
Proof.
induction xs as[|r xs(ys&Y)].
- exists nil;intros q;cbn;tauto.
- destruct(classic(P r))as[Yes|No].
+exists(r::ys);intros q;cbn;rewrite Y;split.
*intros[<-|[I Q]];auto.
*intros([E|I] &Q);auto.
+exists ys;intros q;rewrite Y;cbn;split;[tauto|].
intros([<-|I] &Q);[contradiction|auto].
Qed.
Theorem Yikl {F}(s:state 64 F)hp owns bs tx arr old others later:Yh1 s hp owns bs tx arr old others ->YtX s hp bs later old others ->exists prior,YtX s hp bs later old prior/\ (forall q,List.In q prior ->List.In q others/\Yav q=32/\ YaC s hp q/\YAu s bs(Yq q)) /\ (forall q,List.In q prior ->Yau owns q/\Yau(YDq bs arr)q) /\ (forall r q,List.In r prior ->List.In q prior ->Yq r<>Yq q ->Yau(YV r)q).
Proof.
intros(_&_&_&_&_&_&_&_&Group&_&Gap&_)Prior.
destruct(Yikk(fun q=>Yav q=32/\YaC s hp q/\ YAu s bs(Yq q))others)as(prior&Pick).
exists prior;split.
- intros bw Slot;destruct(Prior bw Slot)as((nodes&next&Ns&Nx&Targets) &Links).
split;[|exact Links].
exists nodes,next;split;[exact Ns|split;[exact Nx|]].
intros i v Index Tag Value.
destruct(Targets i v Index Tag Value)as((q&I&Addr&Width&Ready) &Low).
split;[|exact Low];exists q;split;[|auto].
apply Pick;refine(conj I(conj Width(conj Ready _))).
rewrite Addr;exists bw,nodes,next,i;auto 8.
- split;[intros q;apply Pick|split].
+intros q I;apply Pick in I.
pose proof(in_or_app old others q(or_intror(proj1 I)))as J.
exact(conj(proj2(proj1 Group q J))(Gap q J)).
+intros r q I J E;apply Pick in I;apply Pick in J.
exact(proj2 Group q r(in_or_app _ _ _(or_intror(proj1 J))) (in_or_app _ _ _(or_intror(proj1 I)))(fun Eq=>E(eq_sym Eq))).
Qed.
End QWK.
Module QWA.
Import Base Classical.
Import words.
Import panSem.
Import Q9d QWK QQm Qcy Qau.
Open Scope N_scope.
  Lemma Yikm {F}(s:state 64 F)bs arr hp q c len:YhZg s bs arr ->YAu s bs(Yq q) ->YaC s hp q ->YV q c len ->w2n arr+128<=w2n c.
Proof.
intros((bw&Slot&ns&nx& (_&Nodes) & (_&Next) &Values) &_) (tab&ns0&nx0&i&Row& (_&Nodes0) & (_&Next0) &It&Leaf&Value)Ready Seg.
rewrite Slot in Row;injection Row as<-.
rewrite Nodes in Nodes0;injection Nodes0 as<-.
rewrite Next in Next0;injection Next0 as<-.
exact(N.le_trans _ _ _(Values i _ It Leaf Value) (Yue s hp q c len(YaQ s hp q Ready)Seg)).
Qed.
End QWA.
Module Qcei.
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
Import lemmas.
Import extra.
Import asm.
Import Parameters.
Import QVX QZ Qa7 Qb9N Qabr Qau QjI Qlr Qaa Qar Qdg QT.
Open Scope N_scope.
  Theorem Yikn {F}(s t:state 64 F)hp stop bs tx old others rows peers outer:YtX s hp bs tx old others ->Yj s bs 32=panSem.Word(Yq outer) ->Yj t bs 32=Yj s bs 32 ->List.In outer old ->YaC s hp outer -> (forall r,List.In r rows ->Yq r=Yq outer ->r=outer) ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->Ycd(YV outer)s t -> (forall r,List.In r others ->Yav r=32 ->YaC s hp r ->w2n(Yq r)<w2n tx ->List.In r peers/\Ycd(YV r)s t) ->YtX t stop bs tx rows peers.
Proof.
intros Prior Slot Field I Ready Unique Grow Dom Byte Keep Carry bw Name.
rewrite Field,Slot in Name;injection Name as<-.
destruct(Prior _ Slot)as(Entries&Links).
split.
- refine(YeHC t _ _ _ _ _(Y5R s t hp outer _ _ Ready Entries Dom Keep)).
intros v((q&J&Addr&Width&Good) &Low).
destruct(Carry q J Width Good ltac:(now rewrite Addr))as(Hit&Same).
split;[|exact Low].
exists q;refine(conj Hit(conj Addr(conj Width _))).
destruct Good as(Base&Key&Stride&Contents).
refine(conj Base(conj Key(conj Stride _))).
exact(Yf3 s t hp stop _ _ _(table_lanes q)_ Contents Grow Key eq_refl Dom Byte Same).
- intros r J Eq;rewrite(Unique r J Eq).
destruct(Links outer I eq_refl)as[Zero|(pos&next&live&tag&slots&root&P&Linked)].
+left;unfold Yej,Yj in*.
destruct Ready as(Base&Key&Stride&Contents).
destruct(YhH s hp _ _ _ _ Contents Base Stride(Yq outer)88(or_introl(conj eq_refl eq_refl)))as(_&_&End).
rewrite<-Zero;apply(Keep(Yq outer)88);[left;auto|].
unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
+right;exists pos,next,live,tag,slots,root;split;[exact P|].
destruct Ready as(_&Key&_&_&Al&_).
exact(Yd5K s t outer pos next live tag slots root Al Key Dom Byte Keep Linked).
Qed.
End Qcei.
Module Qcej.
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
Import lemmas.
Import extra.
Import asm.
Import Parameters.
Import QVX Qcei QZ Qau Qb9M QwS Qtr Qc5i Qxr Qcy Qcv Qlr QGZ QyE Qc9N QQ QG QJ Qvp QdS Qab Qa7 QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma Yiko {F}(s:state 64 F)hp(owns:word 64->N->Prop)bs tx arr old others prior:Yh1 s hp(fun b n=>owns b n \/Ydd prior b n)bs tx arr old others ->owns bs 80 ->owns tx 72 -> (forall r,List.In r prior ->YaC s hp r/\Yau owns r/\Yau(YDq bs arr)r) -> (forall r q,List.In r prior ->List.In q prior ->Yq r<>Yq q ->Yau(YV r)q) ->exists peers,Yh1 s hp owns bs tx arr old peers/\ (forall r,List.In r others ->List.In r peers) /\ (forall r,List.In r prior ->Yav r=32 ->List.In r peers).
Proof.
intros(H&A&Max&Bs&Ts&Old&Fresh&Ready&Group&ND&Gap&Bounds&K&L&T&_)OB OT Good Pair.
destruct(YhU2 s hp owns(old++others)prior Group ND(fun r I _=>conj(YaQ s hp r(proj1(Good r I)))(proj1(proj2(Good r I))))Pair)as(xs&All&Unique&Sub&Cover).
exists(others++xs);split.
- unfold Yh1;rewrite !app_assoc.
refine(conj H(conj A(conj Max(conj Bs(conj Ts(conj Old(conj _(conj Ready(conj All(conj Unique _)))))))))).
+intros spec I;destruct(Fresh spec I)as(q&J&Row).
exists q;split;[apply in_or_app;now left|exact Row].
+split.
*intros r I;apply in_app_or in I as[J|J];[exact(Gap r J)|exact(proj2(proj2(Good r(proj1(Sub r J))))) ].
*exact(conj(fun b n O=>Bounds b n(or_introl O))(conj K(conj L(conj T(conj OB OT))))).
- split;[intros r I;apply in_or_app;now left|].
intros r I Width.
destruct(Cover(Yq r)(ex_intro _ r(conj I(conj eq_refl Width))))as(q&J&Eq&_).
assert(Same:q=r).
{ exact(Ya8 s hp hp q r(YaQ s hp q(proj1(Good q(proj1(Sub q J))))) (YaQ s hp r(proj1(Good r I)))Eq). }
subst q;apply in_or_app;now right.
Qed.
Import QaT Qb9M Qlr Qc9N QGZ.
Theorem Yikp {F}(initial s z:state 64 F)ret hp bs tx arr old others hp0 outer sources next:let region:=merge_protected bs tx(YdI(YdB arr)next)in mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)s ->Yh1 s hp region bs tx arr old others ->YhW s tx hp0 outer sources -> (forall v,Ygm sources v ->Y3r others v) ->YtX s hp bs tx old others -> (forall r,List.In r sources ->w2n tx+72<=w2n(Yq r)) ->Yb6 s tx ->evaluate(Yh guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->exists w h rows peers R,R(n2w 88:word 64)(w2n bs+80-88) /\ (forall c k,YdI(YdB arr)next c k ->R c k) /\ Ycd R s z/\Yl w=Yl z/\Yh1 w h R bs tx arr rows peers.
Proof.
intros region M At Top Directory Members Prior Floor Fields Run.
pose proof(Fields(Build_record_table 32 20 24 8) (Yq outer)ltac:(cbn;tauto) (proj2(proj1(proj2 Directory))))as Bound.
destruct(Yha5 initial s z ret hp region bs tx arr old others hp0 outer sources M At Top Directory Members Prior Floor ltac:(lia)Run)as(Keep&w&h&rows&peers&Frame&Final).
exists w,h,rows,peers,region.
split;[right;left;split;reflexivity|split;[intros c k J;right;now right|]].
exact(conj Keep(conj Frame Final)).
Qed.
Theorem Yikq {F}(initial s z:state 64 F)ret hp bs tx arr old others hp0 outer sources next(prev:state 64 F)h0 previous prior br:let region:=merge_protected bs tx(YdI(YdB arr)next)in mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)s ->Yh1 s hp(fun b n=>region b n \/Ydd prior b n)bs tx arr old others ->YhW s tx hp0 outer sources -> (forall v,Ygm sources v ->Y3r others v) ->YtX prev h0 bs tx previous prior ->Yj prev bs 32=panSem.Word(Yq br) ->Yj s bs 32=Yj prev bs 32 ->List.In br previous ->YaC prev h0 br -> (forall r,List.In r old ->Yq r=Yq br ->r=br) ->w2n h0<=w2n hp ->memaddrs s=memaddrs prev ->be s=be prev ->Ycd(YV br)prev s -> (forall r,List.In r prior ->YaC prev h0 r/\Ycd(YV r)prev s/\ Yau region r/\Yau(YDq bs arr)r) -> (forall r q,List.In r prior ->List.In q prior ->Yq r<>Yq q ->Yau(YV r)q) -> (forall r,List.In r sources ->w2n tx+72<=w2n(Yq r)) ->Yb6 s tx ->evaluate(Yh guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->exists w h rows peers R,R(n2w 88:word 64)(w2n bs+80-88) /\ (forall c k,YdI(YdB arr)next c k ->R c k) /\ Ycd R s z/\Yl w=Yl z/\Yh1 w h R bs tx arr rows peers.
Proof.
intros region M At Top Directory Members Prior Slot Field I Ready Unique Grow Dom Byte Keep Carry Pair Floor Fields Run.
assert(Good:forall r,List.In r prior ->YaC s hp r/\Yau region r/\Yau(YDq bs arr)r).
{ intros r J;destruct(Carry r J)as((Base&Key&Stride&Contents) &Same&Rest).
split;[|exact Rest].
refine(conj Base(conj Key(conj Stride _))).
exact(Yf3 prev s h0 hp _ _ _(table_lanes r)_ Contents Grow Key eq_refl Dom Byte Same). }
destruct(Yiko s hp region bs tx arr old others prior Top(or_introl(or_introl(conj eq_refl eq_refl)))(or_introl(or_intror(conj eq_refl eq_refl)))Good Pair)as(peers&Final&New&Old).
refine(Yikp initial s z ret hp bs tx arr old peers hp0 outer sources next M At Final Directory _ _ Floor Fields Run).
- intros v V;destruct(Members v V)as(q&J&E);exists q;exact(conj(New q J)E).
- refine(Yikn prev s h0 hp bs tx previous prior old peers br Prior Slot Field I Ready Unique Grow Dom Byte Keep _).
intros r J Width _ _;exact(conj(Old r J Width)(proj1(proj2(Carry r J)))).
Qed.
End Qcej.
Module Qcek.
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
Import lemmas.
Import extra.
Import asm.
Import Parameters.
Import QVX Qcej QWK QMW QaT QZ Qau Qb9M QwS Qtr Qxr Qcy Qcv Qlr QGZ QyE Qc9N QQ QG QJ Qvp QdS Qab Qa7 QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Theorem Yikr {F}(initial s z:state 64 F)ret bs tx arr hp0 outer sources next(prev:state 64 F)h0 previous prior oldTx oldOwn:let region:=merge_protected bs tx(YdI(YdB arr)next)in mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)s ->Yh1 prev h0 oldOwn bs oldTx arr previous prior ->oldOwn(n2w 88:word 64)(w2n bs+80-88) ->w2n h0<=w2n tx ->YtX prev h0 bs tx previous prior ->Yj s bs 32=Yj prev bs 32 ->memaddrs s=memaddrs prev ->be s=be prev -> (forall br,List.In br previous ->Yj prev bs 32=panSem.Word(Yq br) ->Ycd(YV br)prev s) -> (forall q,List.In q prior ->Yav q=32 ->YaC prev h0 q ->YAu prev bs(Yq q) ->Ycd(YV q)prev s/\Yau(YdI(YdB arr)next)q) -> (forall targets,(forall q,List.In q targets ->List.In q prior/\Yav q=32/\ YaC prev h0 q/\YAu prev bs(Yq q)) ->exists hp old others,Yh1 s hp(fun b n=>region b n \/Ydd targets b n)bs tx arr old others/\ (forall v,Ygm sources v ->Y3r others v)) ->YhW s tx hp0 outer sources -> (forall r,List.In r sources ->w2n tx+72<=w2n(Yq r)) ->Yb6 s tx ->evaluate(Yh guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->exists w h rows peers R,R(n2w 88:word 64)(w2n bs+80-88) /\ (forall c k,YdI(YdB arr)next c k ->R c k) /\ Ycd R s z/\Yl w=Yl z/\Yh1 w h R bs tx arr rows peers.
Proof.
intros region M At Prev Prefix Limit Registry Field Dom Byte Outer Targets Group Directory Floor Fields Run.
destruct(Yikl prev h0 oldOwn bs oldTx arr previous prior tx Prev Registry)as(xs&Pr&Sub&Avoid&Pair).
destruct(Group xs Sub)as(hp&old&others&Top&Members).
pose proof Prev as(_&_&_&_&_&Rows&_&R&_&_&_&_&_&_&_&OB&_).
destruct(YAg _ _ _ Rows(Build_record_table 32 20 24 32)ltac:(cbn;tauto))as(br&I& (_&Slot) &_).
change(Yj prev bs 32=panSem.Word(Yq br))in Slot.
pose proof(Outer br I Slot)as Keep.
pose proof Top as(_&_&_&_&_&_&_&Fresh&_&_&_&Bounds&_&_&_&_&OT).
destruct(Bounds tx 72 OT)as(_&_&End).
assert(Grow:w2n h0<=w2n hp)by lia.
refine(Yikq initial s z ret hp bs tx arr old others hp0 outer sources next prev h0 previous xs br M At Top Directory Members Pr Slot Field I(R br I)_ Grow Dom Byte Keep _ Pair Floor Fields Run).
- intros r J Eq.
refine(Ya8 s hp hp r br(YaQ s hp r(Fresh r J)) (YaQ s hp br _)Eq).
destruct(R br I)as(Base&Key&Stride&Contents).
refine(conj Base(conj Key(conj Stride _))).
exact(Yf3 prev s h0 hp _ _ _(table_lanes br)_ Contents Grow Key eq_refl Dom Byte Keep).
- intros q J;destruct(Sub q J)as(InQ&Width&Ready&Target).
destruct(Targets q InQ Width Ready Target)as(Same&High).
destruct(Avoid q J)as(Low&Gap).
refine(conj Ready(conj Same(conj _ Gap))).
intros b n c k[[(-> & ->)|(-> & ->)]|[(-> & ->)|Hi]]Seg.
+exact(Low bs 80 c k OB Seg).
+destruct Ready as(Base&Key&Stride&Contents).
destruct(YhH prev h0 _ _ _ _ Contents Base Stride c k Seg)as(_&_&Bound).
right;lia.
+exact(Low _ _ c k Prefix Seg).
+exact(High _ _ c k Hi Seg).
Qed.
End Qcek.
Module Q5x.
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
Import lemmas.
Import extra.
Import asm.
Import Parameters.
Import QaC Qbk Qat QCr QZ QT QbS QwS Qbh QB6 QCB Qk3 QaQ QN Qau Qay QwL Qtr Quu QdS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qc9b QVX QWK QaT QZ Qau QwS Qtr Qlr QGZ QyE QQ QG QJ Qvp QdS Qab Qa7 QN QT Qcek Qb8e.
  Definition Yiks(h:word 64)previous(oldOwn:word 64->N->Prop)b k:=w2n h<=w2n b \/oldOwn b k \/exists r,List.In r previous/\YV r b k.
Lemma Yikt {F}(prev:state 64 F)h oldOwn bs oldTx arr previous prior q:Yh1 prev h oldOwn bs oldTx arr previous prior ->List.In q prior ->YaC prev h q ->Yau(Yiks h previous oldOwn)q.
Proof.
intros(_&_&_&_&_&_&_&_&Group&ND&_)J Ready b n c k[Late|[Own|(r&I&Seg)]]S.
- destruct Ready as(Base&Key&Stride&Contents).
destruct(YhH prev h _ _ _ _ Contents Base Stride c k S)as(_&_&End).
right;lia.
- exact(proj2(proj1 Group q(in_or_app _ _ _(or_intror J)))b n c k Own S).
- exact(proj2 Group q r(in_or_app _ _ _(or_intror J))(in_or_app _ _ _(or_introl I)) (fun Eq=>Yf0A previous prior r q ND I J(eq_sym Eq))b n c k Seg S).
Qed.
Theorem Yiku {F}(initial start s z:state 64 F)ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X next(prev:state 64 F)h0 previous prior oldTx oldOwn:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let bytes:=w2n stop-w2n packet in mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)s ->Yh1 prev h0 oldOwn bs oldTx arr previous prior ->oldOwn(n2w 88:word 64)(w2n bs+80-88) ->w2n h0<=w2n tx ->YtX prev h0 bs tx previous prior ->Yj s bs 32=Yj prev bs 32 ->memaddrs s=memaddrs prev ->be s=be prev -> (forall br,List.In br previous ->Yj prev bs 32=panSem.Word(Yq br) ->Ycd(YV br)prev s) -> (forall q,List.In q prior ->Yav q=32 ->YaC prev h0 q ->YAu prev bs(Yq q) ->Ycd(YV q)prev s) -> (forall q,List.In q prior ->YaC prev h0 q ->Yau(YdI(YdB arr)next)q) -> (forall h old,List.Forall2(YaU s bs)(block_rows++[YaJ])old -> (forall r,List.In r old ->YaC s h r) ->forall r,List.In r old ->forall b k,YV r b k ->Yiks h0 previous oldOwn b k) ->YhW s tx hp0 outer sources ->YdW s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Yms X s dir packet) ->Ydf s bs tx buf arr msg owns X ->YqN start s bs tx sources ->YlS s bs bo buf(Ydd sources) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->owns bs 80 ->owns tx 72 ->88<=w2n(YD bs) ->w2n(YD bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->YeZ s bs arr ->Yb6 s tx ->YhC s hp0 sources X -> (forall r,List.In r sources ->w2n tx+72<=w2n(Yq r)) -> (forall r q,List.In r sources ->List.In q sources ->Yq r<>Yq q ->Yau(YV r)q) ->YZ s bs tx msg fence first(YdI(YdB arr)next) -> (forall r,List.In r sources ->Yav r=32 ->Yau(YdI(YdB arr)next)r) ->evaluate(Yh guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->exists w h finalRows peers R,R(n2w 88:word 64)(w2n bs+80-88) /\ (forall c k,YdI(YdB arr)next c k ->R c k) /\ Ycd R s z/\Yl w=Yl z/\Yh1 w h R bs tx arr finalRows peers.
Proof.
intros owns bytes M At Prev Prefix Limit Registry Field Dom Byte Outer Targets High Blocks Directory Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields R Floor Pair Extra Sep Run.
refine(Yikr initial s z ret bs tx arr hp0 outer sources next prev h0 previous prior oldTx oldOwn M At Prev Prefix Limit Registry Field Dom Byte Outer _ _ Directory Floor Fields Run).
- intros q I W Ready Target;split;[exact(Targets q I W Ready Target)|].
exact(High q I Ready).
- intros targets Pick.
refine(Yhb4 start s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 sources X(YdI(YdB arr)next)(Ydd targets)Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields R Floor Pair Extra Sep _ _).
+intros b k(q&J&W&Seg).
destruct(Pick q J)as(_&_& (Base&Key&Stride&Contents) &_).
destruct(YhH prev h0 _ _ _ _ Contents Base Stride b k Seg)as(A&B&C);lia.
+intros h old O D r I b k c l(q&J&W&Seg)S.
destruct(Pick q J)as(InQ&_&Ready&_).
destruct(Yikt prev h0 oldOwn bs oldTx arr previous prior q Prev InQ Ready c l b k(Blocks h old O D r I c l S)Seg)as[A|B];[now right|now left].
Qed.
End Q5x.
Module QQs.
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
Import lemmas.
Import extra.
Import Qbk QZ QMW Qbh QZA QN QUm Qau Qbov QaT Qcy Qlr Qda Qcv.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma Yikv {F}(z sys:state 64 F)bs tx h rows:List.Forall2(YaU z bs)(block_rows++[YaJ])rows -> (forall r,List.In r rows ->YaC z h r) -> (forall i,i<=72 ->Yj sys bs i=Yj z bs i) -> (forall r,List.In r rows ->Ycd(YV r)z sys) ->account_snapshot z sys bs tx.
Proof.
intros Rows Ready Slot Keep;split.
- intros spec J origin hp r R Name Old.
split;[rewrite Slot;[exact Name|pose proof(Yh03 spec J);lia]|].
destruct(YAg _ _ _ Rows spec(in_or_app _ _ _(or_introl J)))as(q&I& (_&Field) &_).
rewrite Name in Field;injection Field as Addr.
assert(r=q).
{ symmetry;refine(YGU origin z hp h r q(YaQ origin hp r R) (YaQ z h q(Ready q I))(eq_sym Addr)_).
intros a C;exact(Old _ _ a(or_introl(conj eq_refl eq_refl))C). }
subst r;intros b k a Seg Cell;exact(eq_trans(Keep q I b k a Seg Cell)(Old b k a Seg Cell)).
- intros X Prev hp r R Name b len Seg Early.
destruct(YAg _ _ _ Rows YaJ ltac:(apply in_or_app;right;now left))as(q&I& (_&Field) &_).
change(Yj z bs 72=panSem.Word(Yq q))in Field.
rewrite Slot,Field in Name by lia;injection Name as Addr.
assert(r=q).
{ refine(YGU z sys h hp q r(YaQ z h q(Ready q I))R(eq_sym Addr)_).
intros a C;exact(Keep q I _ _ a(or_introl(conj eq_refl eq_refl))C). }
subst r;exact(Prev h q(YaQ z h q(Ready q I))Field b len Seg Early).
Qed.
Lemma Y6K {F}(z t:state 64 F)bs tx h rows:List.Forall2(YaU z bs)(block_rows++[YaJ])rows -> (forall r,List.In r rows ->YaC z h r) ->account_snapshot z t bs tx ->forall hp old,List.Forall2(YaU t bs)(block_rows++[YaJ])old -> (forall r,List.In r old ->YaC t hp r) ->forall r,List.In r old ->forall b k,YV r b k ->w2n b<w2n tx ->exists r0,List.In r0 rows/\YV r0 b k.
Proof.
intros Rows Ready(Snap&Mark)hp old Final End r I b k Seg Early.
destruct(YhRE _ _ _ _ Final I)as(spec&J& (_&Slot) &_).
destruct(YAg _ _ _ Rows spec J)as(q&Q& (_&Name) &_).
apply in_app_or in J as[J|[<-|[]]].
- destruct(Snap spec J z h q(Ready q Q)Name(fun _ _ _ _ _=>eq_refl))as(Same&Keep).
rewrite Slot in Same;injection Same as E.
assert(r=q).
{ refine(YGU z t h hp q r(YaQ z h q(Ready q Q)) (YaQ t hp r(End r I))E _).
intros a C;exact(Keep _ _ a(or_introl(conj eq_refl eq_refl))C). }
subst r;exists q;auto.
- refine(Mark(fun c len=>exists r0,List.In r0 rows/\YV r0 c len)_ hp r(YaQ t hp r(End r I))Slot b k Seg Early).
intros ht u U Bind c len Piece _.
change(Yj z bs 72=panSem.Word(Yq q))in Name.
rewrite Name in Bind;injection Bind as Addr.
assert(q=u)by exact(Ya8 z h ht q u(YaQ z h q(Ready q Q))U Addr).
subst u;exists q;auto.
Qed.
End QQs.
Module Qtf.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import lemmas.
Import Parameters.
Import QcC Qbk QwS Qbh Q5x QuX QQs Qda QN Qau Qa7.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition target_clear(sys:S)bs tx arr q:= (forall c len,YV q c len ->w2n bs+80<=w2n c/\24<=len/\w2n c+len<=w2n tx) /\ Yau(YDq bs arr)q/\ (exists w prev,Yaz sys w prev/\Yau(YV prev)q) /\ (forall u,account_snapshot sys u bs tx ->forall hp old,List.Forall2(YaU u bs)(block_rows++[YaJ])old -> (forall r,List.In r old ->YaC u hp r) ->forall r,List.In r old ->Yau(YV r)q).
Theorem YOD(z sys:S)h oldOwn bs oldTx arr previous prior tx w prev q:Yh1 z h oldOwn bs oldTx arr previous prior ->oldOwn(n2w 88:word 64)(w2n bs+80-88) ->Yaz sys w prev ->(forall b k,Yxt bs prev b k ->oldOwn b k) ->w2n h<=w2n tx ->account_snapshot z sys bs tx ->List.In q prior ->YaC z h q ->target_clear sys bs tx arr q.
Proof.
intros Top Prefix Live More End Seed I R.
pose proof Top as(_&_&_&_&_&Rows&_&Ready&_&_&Gap&_).
pose proof(Yikt z h oldOwn bs oldTx arr previous prior q Top I R)as Away.
assert(Span:forall c len,YV q c len ->w2n bs+80<=w2n c/\24<=len/\w2n c+len<=w2n tx).
{ intros c len Seg;destruct R as(Base&_&Stride&Contents).
destruct(YhH z h _ _ _ _ Contents Base Stride c len Seg)as(Beg&Size&Fit).
destruct(Away _ _ c len(or_intror(or_introl Prefix))Seg)as[A|B];change(w2n(n2w 88:word 64))with 88 in*;lia. }
split;[exact Span|split;[exact(Gap q(in_or_app _ _ _(or_intror I)))|split]].
- exists w,prev;split;[exact Live|].
intros b k c len Piece Seg.
destruct(N.lt_ge_cases(w2n bs)(w2n b+k))as[High|Low].
+exact(Away b k c len(or_intror(or_introl(More b k(conj Piece High))))Seg).
+left;pose proof(proj1(Span c len Seg));lia.
- intros u Step hp old O D r J b k c len Piece Seg.
apply(Away b k c len);[|exact Seg].
destruct(N.lt_ge_cases(w2n b)(w2n tx))as[Early|Late];[|left;lia].
right;right;exact(Y6K z u bs tx h previous Rows Ready(Ycg z sys u bs tx Seed Step)hp old O D r J b k Piece Early).
Qed.
End Qtf.
Module QNn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import Parameters.
Import QaC QcC Qt4 QbbP Qat QN Qau Qae Qvp Qtr Qey Quw QJ Qab Qu0 QGZ QyE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition YCS {F}(item:table_instance)(seed:word 64->N->Prop)(low:N)(t before:state 64 F)bs pl rows n bo arr tx log buf msg fence first:=exists hp0 outer sources hp old fresh warm, (forall p k,seed p k<->YdI(YdB arr)item p k \/Ydd sources p k) /\ Yn t hp0/\YhW t tx hp0 outer sources/\ YhC t hp0 sources(Ydd sources) /\ (forall w q,Yaz before w q ->Yau(Ydd sources)q) /\ (forall r,List.In r sources ->w2n tx+72<=w2n(Yq r)) /\ (forall r q,List.In r sources ->List.In q sources ->Yq r<>Yq q ->Yau(YV r)q) /\ YgV t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm/\ forall row,List.In row sources ->Yav row=32 ->low<=w2n(Yq row) /\ Yau(YHd(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)((old++fresh)++warm))row.
Theorem YT0 {F}(item:table_instance)low(t before:state 64 F)bs pl rows n bo arr tx log buf msg fence first:YpC low t before bs pl rows n bo arr tx log buf msg fence first ->exists seed,YCS item seed low t before bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros(h&outer&src&hp&old&fresh&warm&Rows).
exists(fun p k=>YdI(YdB arr)item p k \/Ydd src p k).
exists h,outer,src,hp,old,fresh,warm;split;[intros;reflexivity|exact Rows].
Qed.
End QNn.
Module Qcel.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qqb QyE QbpP Qb7Z QrH Qar Qae.
Open Scope N_scope.
  Definition YLZ(buf tx packet p:word 64)k:=w2n buf+64<=w2n p/\(w2n p+k<=w2n tx \/w2n packet+96<=w2n p).
Lemma Yikw(bs arr buf tx packet cut:word 64)item:w2n bs<w2n cut+176 ->YlZ bs arr tx packet item -> (forall p k,YdI cut item p k ->w2n buf+64<=w2n p) ->forall p k,YdI cut item p k ->YLZ buf tx packet p k.
Proof.
intros Low Bands Floor p k J;split;[exact(Floor p k J)|].
destruct J as(Seg&H);specialize(Bands p k Seg);lia.
Qed.
Lemma Yikx(buf tx msg packet p:word 64)k:w2n tx+72<=w2n msg ->w2n msg+176<=w2n packet ->YLZ buf tx packet p k ->YU tx 72 p k/\YU msg 176 p k/\YU buf 64 p k/\YU p k packet 96.
Proof. unfold YLZ,YU;intros;lia. Qed.
Lemma Yiky {F}(s t:state 64 F)ws bs pl cut item next hp buf tx packet:Yn s hp ->w2n packet+96<=w2n hp ->w2n buf+64<=w2n tx ->w2n tx<=w2n packet -> (forall p k,YdI cut item p k ->YLZ buf tx packet p k) ->Yhy t ws bs pl cut(Yg0 s t(YdI cut item))next ->Yhy t ws bs pl cut(YLZ buf tx packet)next.
Proof.
intros H Fit Low High Old Data.
refine(YwM t ws bs pl cut _ _ next Data _).
intros p k _[Prior|(_&_&From&_)];[exact(Old p k Prior)|].
pose proof(From hp H);unfold YLZ;lia.
Qed.
Lemma Yikz {F}(s:state 64 F)ws bs pl cut item buf tx packet:w2n tx<=w2n packet ->Yhy s ws bs pl cut(YLZ buf tx packet)item ->Yhy s ws bs pl cut(fun p k=>YU p k packet 96)item.
Proof.
intros T Data;refine(YwM s ws bs pl cut _ _ item Data _).
intros p k _(_&Gap);unfold YU;lia.
Qed.
End Qcel.
Module Qcem.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaC QyE QbW Qat QeJ QbS Qbow QCB Qk3 QaQ Qar Qau Qae.
Open Scope N_scope.
Import alignment.
Import Parameters.
  Definition Y2j {F} cut(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)X sources item:=let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall p k,YdI cut item p k -> (forall b len,YvB s sources b len ->YU b len p k) /\ forall h ix,Yn s h ->FLOOKUP(globals s)(Yaf false)=Some(ValWord(Yq ix)) ->YaC s h ix ->forall b len,YV ix b len ->YU b len p k) /\ YZ s bs tx msg fence first(YdI cut item) /\ YdW s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun h ps rs zs=>Yms X s dir packet h ps rs zs/\ forall p k,YdI cut item p k ->YcI ps rs zs p k).
End Qcem.
Module QH5.
Import Qcel.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qqb QyE Qat Qau.
Open Scope N_scope.
Import alignment.
Import Parameters.
Import QZA Qcy.
Import Qcem QbpP.
Import Qcv.
  Definition Yil0 {F}(mid:state 64 F)ws bs pl cut(tx:word 64)item:=forall original,Yhy mid ws bs pl cut(YdI cut original)original ->forall p k,YdI cut item p k ->w2n p<w2n tx ->YdI cut original p k.
Lemma Yil1 {F}(s:state 64 F)ws bs pl cut tx item:Yhy s ws bs pl cut(YdI cut item)item ->Yil0 s ws bs pl cut tx item.
Proof.
intros(_&_& (_&A) &_&_& (h&R) &_)other(_&_& (_&B) &_&_& (g&Q) &_).
rewrite A in B;injection B as Same.
pose proof(Ya8 s h g item other(YaQ s h item R) (YaQ s g other Q)Same)as Eq.
subst other;intros p k J _;exact J.
Qed.
Definition Y2k {F}(cut:word 64)(mid s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources:=88<=w2n pl/\exists ws item,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws) /\ Yhy s ws bs pl cut X item/\ ((forall p k,YdI cut item p k ->YLZ buf tx packet p k) /\ Yil0 mid ws bs pl cut tx item) /\ Y2j cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item.
Lemma Yil2 {F}(cut:word 64)(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(X:word 64->N->Prop)sources ws item:let High:=YdI cut item in 88<=w2n pl ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) -> (forall p k,High p k ->X p k) ->Yhy s ws bs pl cut High item -> (forall p k,High p k ->YLZ buf tx packet p k) ->Y2j cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item ->Y2k cut s s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources.
Proof.
intros High Low W Cover Data Clear A.
split;[exact Low|exists ws,item].
exact(conj W(conj(YwM s ws bs pl cut High X item Data(fun p k H _=>Cover p k H))(conj(conj Clear(Yil1 s ws bs pl cut tx item Data))A))).
Qed.
End QH5.
Module Qcen.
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
Import QhU Qb7 QbX Qag QU QaX Qai Qaf QJ QN QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Local Opaque guestAst evaluate_decls.
Import extra.
Import Qc3l Qqb QcC Qo5 Qcy.
  Lemma Yil3 input ctxt s0 k lower out pl p s ws item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yas out ->lower<=clock out ->Ya out(strlit "pl")pl ->reached Yas out p s ->Yaz s ws item ->w2n pl+64<=w2n ws.
Proof.
intros D start U P At Cut Pl Path(h&_&_&_&_&Key&_).
destruct(output_payload_world input ctxt s0 k lower out pl D U P At Cut Pl)as(w&W&End).
pose proof(YJ _ start(evaluate_decls_functions _ guestAst s0 D)_ _ At)as C.
rewrite(proj2(Yaj _ _(proj1 ws_pointer_after_init)Yas out p s C eq_refl Path)),W in Key.
injection Key as<-;lia.
Qed.
Lemma Yil4 {F}(s:state 64 F)ws bs pl0 pl cut X item:w2n pl+64<=w2n ws ->Yaz s ws item ->Yhy s ws bs pl0 cut X item ->Yhy s ws bs pl cut X item.
Proof.
intros Low(h&_&_&_&_&_&_&_&Older&Ready) (_&Place&Slot&Size&Order&Table&Loc&High).
refine(conj Low(conj Place(conj Slot(conj Size(conj Order(conj Table(conj _ High))))))).
intros b len Seg.
destruct(Loc b len Seg)as[(_&Stop)|Upper];[left|now right].
pose proof(proj1(YJa s h item b len(YaQ s h item Ready)Seg)).
split;lia.
Qed.
End Qcen.
Module Qceo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QW2 Qb82 QboQ Qc4S Qb7n QaC Qbpl Qb7 Q8E Qc4R Qew Qat QfA QZ QT QU Qaw QbS Qan Qaa Qah QgI Qb7l Qb6Y QI0 Qb87 QbLB Qbpj QQ QKI QCe QcR QUN Qac Qai QbC Qb8H QbpV Qbpf ProtectedGlobal Qaf QJ QaW Qab QSQ QcTZ QcTY Qbv Q4N QCB Qfi Qk3 QY QMw QaL QN QQf Qau QG Qay QBz Quu Qae Qc5L.
Open Scope N_scope.
  Theorem window_miss_carry(reserve:word 64->N->Prop)input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret(X:word 64->N->Prop)prefix(fence0:word 64)(len0:N)(sources:word 64->N->Prop)(b0:state 64 HostMemory.HostMemory):let Carry:=fun u=>YjT b0 u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out(Yrd false)s ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Tables s ->Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->Yiz s aw addr ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbG s msg ->YeZ s bs arr ->88<=w2n(YD bs) ->w2n(YD bs)+24<=w2n bo ->w2n bo<=w2n arr+128 ->w2n arr+128<=w2n buf ->X(n2w 88)prefix ->lo<=88+prefix -> (forall h r,Yn s h ->YaC s h r ->Yj s bs 72=Word(Yq r) ->forall b len,YV r b len ->X b len) ->YdW s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yms X s dir packet) ->Yyd s dir buf tx reserve ->YsU s bs -> (forall p k,sources p k ->w2n buf+64<=w2n p) ->Carry s ->evaluate(Yrd false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Carry t.
Proof.
intros Carry owns Tables D start Root At Nib lo L F I U P Init Arg Slot Row KB Low Hi Align Stable R0 K88 KBo BoArr ArrBuf Old EndPrefix Block Indexed Span InitialSep Above Cs Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(C:code s=Yi)by exact(YJ _ _(proj1 M)_ _ Full).
assert(Frame:forall u v,Yl v=Yl u ->Tables u ->Tables v).
{ intros u v Eq;exact(YrX u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq). }
destruct(Ye4p false _ s s t addr buf ret C(reached_root _ _)Arg KB Run)as(g&m&a&z&v&G&En&Ga&Read&A&After&Key&Alloc&Exit&Cl&Time).
assert(Sg:Yj g tx 16=Word aw)by(change(Yj(Yl g)tx 16=Word aw);now rewrite En).
assert(Rg:Yiz g aw addr)by(change(Yiz(Yl g)aw addr);rewrite En;exact Row).
assert(Ng:FLOOKUP(globals g)YaF=Some(ValWord nib))by(change(FLOOKUP(globals(Yl g))YaF=Some(ValWord nib));now rewrite En).
pose proof(Yfol input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root(reached_trans _ _ _ _ _ _ At G)Ng L F I U P(Frame s g En Init) (YnJ s g msg En Stable)Low Hi Ga Sg Rg Read ltac:(lia))as Safe.
pose proof(YnJ m a msg After Safe)as Sa.
assert(B:sourceBase<=w2n bs)by(unfold lo in L;change(w2n YG)with 2701132496 in L;unfold sourceBase;lia).
pose proof(reached_trans _ _ _ _ _ _ Full A)as AR.
destruct(Yh1U input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root(reached_trans _ _ _ _ _ _ At G)Ng L F I U P(Frame s g En Init)Ga Sg Rg Read ltac:(lia)(YqI s g bs _ En R0)K88 KBo BoArr)as(RowsM&XM).
assert(SgT:=YJM s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X En Indexed).
assert(BlockG:forall h r,Yn g h ->YaC g h r ->Yj g bs 72=Word(Yq r) ->forall b len,YV r b len ->X b len).
{ intros hp r Hp R S;apply(Block hp r);[change(Yn(Yl g)hp)in Hp;now rewrite En in Hp|change(YaC(Yl g)hp r)in R;now rewrite En in R|change(Yj(Yl g)bs 72=Word(Yq r))in S;now rewrite En in S]. }
destruct(YiQa reserve input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix D Root(reached_trans _ _ _ _ _ _ At G)Ng L F I U P Old EndPrefix BlockG SgT Ga Sg Rg(Y4p s g dir buf tx reserve En Span)(YMP s g bs En InitialSep)Read ltac:(lia))as(_&OriginM&SpanM&SepM&WM&Y&Ext&Track&Origin&BlockM&Reg).
destruct(Yh1p s g b0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources En Cs)as(Sl&Ex&Ke&Ka).
destruct(Yh1g input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v fence0 len0 sources b0 D Root(reached_trans _ _ _ _ _ _ At G)Ng L F I U P(conj Sl(conj Ex Ke))Ga Sg Rg ltac:(intros p k1 Seg;specialize(Above p k1 Seg);lia)Read ltac:(lia))as(Sm&Em&Km).
assert(Cm:Carry m)by exact(conj Sm(conj Em(conj Km(Yh1l _ _ _ _ Origin Ka)))).
destruct(Yh1p m a b0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources After Cm)as(SlA&Ea&Ka0&Ka1).
destruct(allocation_carry start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret fence0 len0 sources b0 M(Yab _ _ _ D)AR B Low Hi Align Key SlA Sa(YqI m a bs _ After RowsM)Ea Ka0 Ka1 Above Alloc)as(Sz&_&Ez&Kz&Iz).
exact(Yh1p z t b0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources Exit(conj Sz(conj Ez(conj Kz Iz)))).
Qed.
Theorem window_index_carry(reserve:word 64->N->Prop)input ctxt s0 k out x en t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret(X:word 64->N->Prop)prefix fence0 len0 sources(b0:state 64 HostMemory.HostMemory):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u Y=>YdW u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yms Y u dir packet) /\ Yyd u dir buf tx reserve/\YsU u bs/\Y8(memory u)tx 40=Y8(memory en)tx 40/\YrB en u in let Carry:=fun u=>YjT b0 u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out YcB x ->reached YcB x(Yh guestFn_idx_start_account)en ->FLOOKUP(globals en)Ybt=Some(ValWord buf) ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->YB7 en bs X ->Reg en X ->aligned 3 buf ->YbG en msg ->YeZ en bs arr ->88<=w2n(YD bs) ->w2n(YD bs)+24<=w2n bo ->w2n bo<=w2n arr+128 ->w2n arr+128<=w2n buf -> (forall p k,sources p k ->w2n buf+64<=w2n p) ->Carry en ->evaluate((Yh guestFn_idx_start_account),en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Carry t.
Proof.
intros owns Reg Carry D start Root Scan At KB Nib lo L F I Low Hi U P Capture Rx Xb Xp Wide Cov Initial Align Stable R0 K88 KBo BoArr ArrBuf Above Cen Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root Scan)as Sx;pose proof(reached_trans _ _ _ _ _ _ Scan At)as Out.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sx At))as Me.
set(Pre:=fun a=>Reg a X/\(YjX en bs tx msg owns X ->YjX a bs tx msg owns X) /\YB7 a bs X/\YbG a msg).
assert(RegFrame:forall u v Y,Yl v=Yl u ->Reg u Y ->Reg v Y).
{ intros u v Y E(T&Span&S&W&OrU);split;[exact(YJM u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y E T)|].
exact(conj(Y4p u v dir buf tx reserve E Span)(conj(YMP u v bs E S)(conj(eq_trans(f_equal(fun z=>Y8(memory z)tx 40)E)W)(YFG en u v OrU(YDA u v E))))). }
assert(Fr:forall a b,Yl b=Yl a ->Pre a ->Pre b).
{ intros a b E(T&Cx&Mk&A);refine(conj(RegFrame a b X E T)(conj(fun Ce=>YT9 a b bs tx msg owns X E(Cx Ce))(conj(Yey0 a b bs X E Mk)(YnJ a b msg E A)))). }
assert(Id:forall a:state 64 HostMemory.HostMemory,Yl(Yl a)=Yl a)by(intros[];reflexivity).
assert(Move:forall a b,Yl b=Yl a ->Carry a ->Carry b).
{ intros a b E;exact(Yh1p a b b0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources E). }
set(Full:=fun u=>Pre u/\YeZ u bs arr/\Carry u).
assert(Transfer:forall a b,Yl b=Yl a ->Full a ->Full b).
{ intros a b E(T&R&C);exact(conj(Fr a b E T)(conj(YqI a b bs _ E R)(Move a b E C))). }
apply(Move(Yl t)t(eq_sym(Id t))).
refine(YhSK false en buf Full Carry _ Me _ _ t ret KB(Transfer en _(Id en)(conj(conj Initial(conj(fun Ce=>Ce)(conj Cov Stable))) (conj R0 Cen)))Run).
- intros a(_&_&Ca);exact Ca.
- intros p a b Piece Reach Key Ev Ta;pose proof(path_mapped _ _ _ _ Me Reach)as Ma.
destruct(YMe a b buf p Piece(proj1 Ma)Key ltac:(pose proof(w2n_lt tx);lia)Ev)as(Loc&Words).
split;[exact Loc|apply(Transfer b _(Id b))].
destruct(Transfer(Yl a)a(eq_sym(Id a))Ta)as(((Ra&SpanA&SepA&WA&OrA) &Trk&Ca&Sa) &RowsA&CarryA).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom&_&Byte&_).
assert(Own:owns buf 64).
{ left;left;left;unfold Ybz;cbn[builder_base YqT];right;right;right;right;left;split;[reflexivity|rewrite Yo by(pose proof(w2n_lt tx);lia);lia]. }
assert(G:globals b=globals a).
{ apply fmap_ext;intro g;refine(ProtectedGlobal.globals_check_sound g _(YvL g 5)p _ a b _(proj1 Ma)Ev).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(YhTN a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first buf 64 fence0 len0 sources b0 Ma CarryA(or_introl(conj eq_refl eq_refl))Low Hi Own G Dom Byte Words RowsA Above)as(CarryB&RowsB).
split;[|exact(conj RowsB CarryB)].
destruct(YiQV reserve a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi Xb Ca Ra SpanA Ev)as(Ib&Origin&SpanB&WB).
pose proof(Yd6 a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)as Ta0.
pose proof(YhSL a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta0 Ev)as Adv.
pose proof(Adv X Ca)as Cb.
assert(SepB:YsU b bs).
{ apply(Yeyy a b bs Origin);[|exact(Yeyz b bs tx msg fence first owns(proj1 Ib))|exact SepA].
intros h r P0 Rq S0 W CW;exact(Adv W CW h r P0 Rq S0). }
assert(Rb:Reg b X)by(exact(conj Ib(conj SpanB(conj SepB(conj(eq_trans WB WA)(YFG en a b OrA Origin)))))).
refine(conj Rb(conj _(conj Cb(Yexz a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi(Yd6 a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)Sa Ev)))).
intro Ce;exact(YeyP a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi(Yd6 a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)Ev(Trk Ce)).
- intros a b v Reach Key Ta Ev.
destruct(YgzG start x en a bs pl rows n bo arr tx log buf msg fence first packet stop M Sx At Reach Capture Rx(proj1(proj1 Initial))KB Hi)as(addr&aw&Arg&Slot&Row).
pose proof(reached_trans _ _ _ _ _ _ Out Reach)as OA.
assert(Na:FLOOKUP(globals a)YaF=Some(ValWord nib))by(rewrite(Yks input ctxt s0 k out a _ D Root OA),<-(Yks input ctxt s0 k out en _ D Root Out);exact Nib).
change(reached(Yh guestFn_idx_start_account)en(Yrd false)a)in Reach;pose proof(YaP _ _ _ _ Reach)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
apply(Move b _(Id b));destruct(Transfer(Yl a)a(eq_sym(Id a))Ta)as(((Ra&SpanA&SepA&WA&OrA) &Trk&Ca&Sa) &RowsA&CarryA).
exact(window_miss_carry reserve input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix fence0 len0 sources b0 D Root OA Na L F I U P(Yd6 a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)Arg Slot Row Key Low Hi Align Sa RowsA K88 KBo BoArr ArrBuf Xp Wide(fun h r H R S=>Ca h r H R(or_introl S))Ra SpanA SepA Above CarryA Ev ltac:(lia)).
Qed.
End Qceo.
Module Qcep.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import Qc4G QaC Qb7 Qew Qat QfA QUH QZ QT Qag QU QbS Qan Qah QgI QAg Qb6Y QQ Qa9 QcR QUN Qai Qaf QJ QaW Qab QJo Qk3 QeP QY QN Q6l Qau QG Qay QwL QaT QcA QbT QbA Qa0 QPY QCx QL7 QcE.
Open Scope N_scope.
Local Abbreviation YHu:=(While outer_guard YcB).
  Theorem Yil5(reserve:word 64->N->Prop)input ctxt s0 k out en b first_head z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(wanted:word 64->Prop)(seed:word 64->N->Prop)(Carry:state 64 HostMemory.HostMemory->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YqM reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Ydf u bs tx buf arr msg owns X in let Inv:=fun u=>(Tables u/\YbG u msg) /\YnW b u tx/\forall a,wanted a ->memory u a=memory b a in let Inv2:=fun u=>Inv u/\Carry u in let InvX:=fun(x u:state 64 HostMemory.HostMemory)=>(Tables u/\YbG u msg) /\YnW x u tx/\forall a,wanted a ->memory u a=memory x a in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out Yba en ->reached Yba en Ybp b ->reached Ybp b YHu first_head ->Yl first_head=Yl b ->w2n(YD bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yal bs tx ->w2n(YD bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YD bs)+52<=w2n bo ->w2n bo+72<=dimword 64 -> (forall a,wanted a ->104<=w2n a/\w2n a+8<=floor) -> (forall a,wanted a ->w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a) ->sourceBase<=w2n msg ->Tables b ->FLOOKUP(globals b)Ybt=Some(ValWord buf) ->FLOOKUP(globals b)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbG b msg -> (forall a,wanted a ->Yfd owns lo bs arr buf a) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock z -> (forall u v,Yl v=Yl u ->Carry u ->Carry v) -> (forall x,reached Ybp b YcB x ->(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->Tables x ->FLOOKUP(globals x)Ybt=Some(ValWord buf) ->FLOOKUP(globals x)YaF=Some(ValWord nib) ->forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)Ysk ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YcB x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->InvX x u ->InvX x z ->Carry u ->Carry z) -> (forall x,reached Ybp b YcB x ->(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->Tables x ->FLOOKUP(globals x)Ybt=Some(ValWord buf) ->FLOOKUP(globals x)YaF=Some(ValWord nib) ->forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached YcB x(Yh guestFn_idx_start_account)u ->evaluate(Yh guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->InvX x(Yl caller) ->InvX x(Yl fin) ->Carry(Yl caller) ->Carry(Yl fin)) -> (forall x,reached Ybp b YcB x ->(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->Tables x ->FLOOKUP(globals x)Ybt=Some(ValWord buf) ->FLOOKUP(globals x)YaF=Some(ValWord nib) ->forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached YcB x(Yh guestFn_get_code)u ->evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->InvX x(Yl caller) ->InvX x(Yl fin) ->Carry(Yl caller) ->Carry(Yl fin)) ->Carry b ->evaluate(YHu,first_head)=(None,z) ->Inv2 z.
Proof.
intros owns Reg Tables Inv Inv2 InvX D start Base Root Sys Build Visit Entry KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib lo L F I Before Hi Align Stable Words U P Cut CF LV LI LC Cb0 Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys Build)as OutB.
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root OutB))as Cb.
destruct Init as(X0&Inc0&Strong&Mark0);pose proof(Yd6 b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Strong))as Init.
destruct(proj1 Init)as(h&os&fs&ws&_&_&_&_&_&_&_&_&_&Ts&_&Row&_).
destruct(Ybo b tx tx_rows fs(Build_record_table 16 20 24 32)Row(or_intror(or_introl eq_refl)))as(pre&item&post&_& (Cell&_)).
assert(Frame:forall u v,Yl v=Yl u ->Inv u ->Inv v).
{ intros u v E(((X&Inc&Tu&Mk) &Su) &Dsc&W).
split;[split;[exists X;split;[exact Inc|];split;[|exact(YxT u v bs tx buf arr msg owns X E Mk)];exact(YPU reserve u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E Tu)|exact(YnJ u v msg E Su)]|].
exact(Yu2 b u v tx wanted(conj Dsc W)(YE0 u v tx wanted E)). }
assert(Id:forall a:state 64 HostMemory.HostMemory,Yl(Yl a)=Yl a)by(intros[];reflexivity).
assert(Frame2:forall u v,Yl v=Yl u ->Inv2 u ->Inv2 v)by(intros u v E[I0 C0];exact(conj(Frame u v E I0)(CF u v E C0))).
assert(Start:Inv(Yl first_head)).
{ apply(Frame b _(eq_trans(Id first_head)Entry));exact(conj(conj(ex_intro _ X0(conj Inc0(conj Strong Mark0)))Stable)(YE0 b b tx wanted eq_refl)). }
assert(Start2:Inv2(Yl first_head))by(exact(conj Start(CF b _(eq_trans(Id first_head)Entry)Cb0))).
assert(Step:YGB YHu first_head Inv2 YcB).
{ intros x u r It Ev Normal[Prior CPrior].
pose proof(CF _ x(eq_sym(Id x))CPrior)as CPx.
pose proof(YiI YcB account_scan_normal_fallthrough x u r Ev)as Ordinary.
assert(Er:r=None)by(destruct r as[[]|];cbn in Ordinary,Normal;tauto);subst r.
destruct(Frame _ x(eq_sym(Id x))Prior)as((Tx&Sx) &Dsc&W).
pose proof(reached_trans _ _ _ _ _ _ Visit It)as At.
pose proof(YeAn b x tx(Yq item)Cb Ts Cell At)as Saved.
assert(Capture:forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw).
{ intros aw Arg;unfold Ya in Saved,Arg;rewrite Saved in Arg;injection Arg as<-;exact(eq_trans(proj1 Dsc)(proj2 Cell)). }
assert(Kx:FLOOKUP(globals x)Ybt=Some(ValWord buf)).
{ rewrite(proj2(Yaj _ _(proj1 builder_key_checks)_ _ _ _ Cb account_scan_key_scope At));exact KB. }
assert(Nx:FLOOKUP(globals x)YaF=Some(ValWord nib)).
{ rewrite(Yks input ctxt s0 k out x _ D Root(reached_trans _ _ _ _ _ _ OutB At)),<-(Yks input ctxt s0 k out b _ D Root OutB);exact Nib. }
pose proof(YaP _ _ _ _ It)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
destruct(YiQf reserve input ctxt s0 k out en b x u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed Carry D Base Root Sys Build At KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Capture Tx Kx Nx L F I Before Hi Align Sx Words U P ltac:(lia)CF(LV x At Capture Tx Kx Nx) (LI x At Capture Tx Kx Nx) (LC x At Capture Tx Kx Nx)CPx Ev)as((End&Du&Wu) &Cu).
apply(Frame2 u _(Id u));exact(conj(conj End(Yu2 b x u tx wanted(conj Dsc W)(conj Du Wu)))Cu). }
apply(Frame2 _ z(eq_sym(Id z))).
exact(YbkH YHu first_head Inv2 outer_guard YcB Step first_head z None(reached_root _ _)Run Logic.I Start2).
Qed.
Theorem Yil6(reserve:word 64->N->Prop)input ctxt s0 k out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(wanted:word 64->Prop)(seed:word 64->N->Prop)(Carry:state 64 HostMemory.HostMemory->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YqM reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Ydf u bs tx buf arr msg owns X in let Inv:=fun u=>(Tables u/\YbG u msg) /\YnW b u tx/\forall a,wanted a ->memory u a=memory b a in let InvX:=fun(x u:state 64 HostMemory.HostMemory)=>(Tables u/\YbG u msg) /\YnW x u tx/\forall a,wanted a ->memory u a=memory x a in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out Yba en ->reached Yba en Ybp b ->w2n(YD bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yal bs tx ->w2n(YD bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YD bs)+52<=w2n bo ->w2n bo+72<=dimword 64 -> (forall a,wanted a ->104<=w2n a/\w2n a+8<=floor) -> (forall a,wanted a ->w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a) ->sourceBase<=w2n msg ->Tables b ->FLOOKUP(globals b)Ybt=Some(ValWord buf) ->FLOOKUP(globals b)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbG b msg -> (forall a,wanted a ->Yfd owns lo bs arr buf a) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock final -> (forall u v,Yl v=Yl u ->Carry u ->Carry v) -> (forall x,reached Ybp b YcB x ->(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->Tables x ->FLOOKUP(globals x)Ybt=Some(ValWord buf) ->FLOOKUP(globals x)YaF=Some(ValWord nib) ->forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)Ysk ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YcB x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->InvX x u ->InvX x z ->Carry u ->Carry z) -> (forall x,reached Ybp b YcB x ->(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->Tables x ->FLOOKUP(globals x)Ybt=Some(ValWord buf) ->FLOOKUP(globals x)YaF=Some(ValWord nib) ->forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached YcB x(Yh guestFn_idx_start_account)u ->evaluate(Yh guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->InvX x(Yl caller) ->InvX x(Yl fin) ->Carry(Yl caller) ->Carry(Yl fin)) -> (forall x,reached Ybp b YcB x ->(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->Tables x ->FLOOKUP(globals x)Ybt=Some(ValWord buf) ->FLOOKUP(globals x)YaF=Some(ValWord nib) ->forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached YcB x(Yh guestFn_get_code)u ->evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->InvX x(Yl caller) ->InvX x(Yl fin) ->Carry(Yl caller) ->Carry(Yl fin)) ->Carry b ->evaluate(Ybp,b)=(None,final) ->exists mid,reached Ybp b YbH mid/\(Inv mid/\Carry mid) /\ (Yqh mid ->Yl final=Yl mid) /\exists last ret,evaluate(YbH,mid)=(Some(panSem.Return ret),last) /\Yl final=Yl last/\clock final=clock last.
Proof.
intros owns Reg Tables Inv InvX D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib lo L F I Before Hi Align Stable Words U P Cut CF LV LI LC Cb0 Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys Build)))as C.
destruct(YeAA b final C Run)as(first_head&mid&Visit&Entry&Loop&Tail&Empty&Last).
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,Loop in Time;cbn[snd]in Time.
exists mid;split;[exact Tail|split;[|exact(conj Empty Last)]].
exact(Yil5 reserve input ctxt s0 k out en b first_head mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed Carry D Base Root Sys Build Visit Entry KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib L F I Before Hi Align Stable Words U P ltac:(lia)CF LV LI LC Cb0 Loop).
Qed.
End Qcep.
Module Qceq.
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
Import SourceSemantics.
Import QW2 QazN QaC QhH Qb7 Qbk QbW QeV Qew Qat QfA Qp8 QZ QT Qag Qb7S Qb7Z QU QbS Qan Qah QgI Qauv QQ Qa9 Qno QCe QcR Qac Qai QdZ QJ Qcv QSQ QcTW QJo QcTa Qbv QCB Qfi Qk3 QY QaL Qay1 QN QQf Q6l Qar Qau QG Qay QwL QBz QaT QcA QbT Qae QbA Qa0 Qcy QazP QPY.
Open Scope N_scope.
Example vector_storage_index_closed:forallb(Qag.entry_ok(Yaf true)YeC6)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
    Theorem Yil7 {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet f(vs:list(panSem.v 64))cmd ls rt rv:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yba en ->List.In(f,cmd)Ysk ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached Yba en Ybp b ->reached Ybp b YcB x ->reached YcB x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->YnW x u tx ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->forall(stop:word 64)len0(sources:word 64->N->Prop)b0,w2n msg+176<=w2n fence+len0 ->YjT b0 u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence len0 sources ->YbD u msg ->YbD z msg.
Proof.
intros M Base Root Target Look Build Scan At Run Low Rx Capture Retained BsBuf BufTx stop len0 sources b0 Fit((Runtime&Cat) &_).
assert(Key:forall key,Ya u(strlit "addr")key ->exists r h,Yca 20(YV r)key/\ Ybj u h r/\Yj u tx 16=Word(Yq r)).
{ intros key K;destruct(YeYU start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M) (reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h&r&Ptr&Row&Field&W&Words).
destruct(YeYV x u bs tx msg fence first _ Runtime Retained h r Ptr Row Field W)as(top&Now&Slot);exists r,top;auto. }
pose proof(reached_trans _ _ _ _ _ _ Scan At)as Here.
destruct Cat as(hp&parts&records&zones&old&fresh&ix&Ptr&Dir&B&T&G&Strong&Sep&_&_&_&_&_&_&_&_&_&Regions& (_&Slab) &_).
pose proof Runtime as(h&os&fs&ws&H&Al&Max&BsTx&TxF&FM&MF&FH&_&_&Bl&Tl&_&Gr&ND&_).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
pose proof(YeYi u tx hp old fresh _ parts records zones T G Sep Key)as Operand.
destruct(YeYZ start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build Here Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia)Operand)as(top&more&rs&zs&Grow&_&End&Keep).
apply(YrU u z msg ltac:(pose proof(w2n_lt first);lia)).
intros a C;apply(Keep fence len0 a);[exact Slab|unfold YA in*;lia].
Qed.
Theorem Yil8(reserve:word 64->N->Prop)input ctxt s0 k out u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_get_code)u ->evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->YqM reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->Ydf u bs tx buf arr msg owns X ->YqM reserve fin bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y ->w2n(YD bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yal bs tx ->w2n(YD bs)+52<=w2n arr+128 ->88<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YbD u msg ->YbD fin msg.
Proof.
intros owns D start Root To Ev Ru Wu Rf KeyDir DirBuf Ord Low BsLow BsBuf BufTx.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root To))as Mu.
destruct Ru as(Strong&Span&Apart&ReadFloor&CovIx).
destruct Rf as(StrongF&SpanF&SepF&FloorF&_).
destruct Wu as(Cover&Xb&Xp&Cov&LC).
pose proof(Yd6 u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Tu.
destruct(YoU input ctxt s0 k out _ u D Root To)as(owner&B&Sk).
pose proof(proj1 Tu)as(hu&os&fs&ws&H&A&L&BsTx&TxF&FM&MF&FH&Block&Ts&Bl&Tl&_&Gr&ND&_).
rewrite Block in B;injection B as<-.
destruct(YiQS reserve u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X(Yg0 u fin X)Mu Sk Ord Low(proj1 Cover)(proj2 Cover)Strong Span KeyDir DirBuf ltac:(lia)ReadFloor Ev(fun hp top H T=>Yexc u fin hp top X H T))as(_&Origin&_&_).
set(key:=YD bs)in*.
destruct Ord as(KeyLo&KeyHi);change(w2n bs+80<=w2n key)in KeyLo;change(w2n key+64<=w2n tx)in KeyHi.
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybo u tx _ fs spec Tl Member)as(xs&q&ys&Eq&Rq).
assert(Iq:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;right;rewrite Eq;apply List.in_elt).
assert(Rd:forall r,List.In r(os++fs) ->Ybj u hu r)by(intros r I;exact(proj1(proj1 Gr r(List.in_or_app _ _ _(or_introl I))))).
assert(KeyOwn:owns key 64)by(left;left;exact(active_key_region bs pl rows n bo arr tx log(BuilderKeyBuffer buf))).
assert(BsOwn:owns bs 80)by(left;left;left;left;split;reflexivity).
assert(TxOwn:owns tx 72)by(left;left;right;split;reflexivity).
assert(Safe:forall p size,YV q p size ->YU key 52 p size).
{ intros p size S;pose proof(proj2(proj1 Gr q Iq)key 64 p size KeyOwn S)as Ap;unfold YU in*;lia. }
destruct Rq as(Slot&_).
pose proof(w2n_lt fence).
destruct(YexU u fin hu tx key q rv Mu H A L Sk ltac:(lia)ltac:(lia)Ts Slot(proj1(proj1 Gr q Iq))Safe Ev)as((top&Pt&_&Grow&_) &_&Keep).
apply(YrU u fin msg ltac:(pose proof(w2n_lt first);lia)).
intros a C;apply(Keep msg 176 a);[lia|lia|lia|unfold YU;lia| |exact C].
intros c w Sc;assert(O:owns fence(w2n first-w2n fence))by(left;right;auto).
pose proof(proj2(proj1 Gr q Iq)_ _ c w O Sc);unfold YU in*;lia.
Qed.
Theorem Yil9(reserve:word 64->N->Prop)input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv(X:word 64->N->Prop)prefix Y:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out YcB x ->reached YcB x(Yh guestFn_idx_start_account)u ->FLOOKUP(globals u)Ybt=Some(ValWord buf) ->FLOOKUP(globals u)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->YB7 u bs X ->YqM reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->aligned 3 buf ->YbG u msg ->evaluate(Yh guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->YqM reserve fin bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y ->YbD u msg ->YbD fin msg.
Proof.
intros owns D start Root ToScan At Ku Nu lo L F I Before Hi U P Capture Rx Xb Xp Wide IndexCov Ru Align Stable Ev Cut Rf.
destruct Ru as(Input&Span&Apart&ReadFloor&CovIx).
assert(Initial:YdW u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yms X u dir packet) /\ Yyd u dir buf tx reserve/\YsU u bs/\Y8(memory u)tx 40=Y8(memory u)tx 40/\YrB u u)by exact(conj Input(conj Span(conj Apart(conj eq_refl(YDA u u eq_refl))))).
pose proof(proj1 Input)as(hu&os&fs&ws&H&A&Lim&BsTx&TxF&FM&MF&FH&Bsg&Tsg&Bl&Tl&_&Gr&ND&_).
set(K:=fun(b:word 64)(len:N)=>b=msg/\len=176).
assert(KBd:forall h b len,Yn u h ->K b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h/\lo<=w2n b).
{ intros h b len Hh(-> & ->);assert(h=hu)by(unfold Yn in Hh,H;rewrite H in Hh;now injection Hh);subst h.
unfold lo in*;change(w2n YG)with 2701132496 in*. lia. }
assert(KBf:forall b len,K b len ->YU b len buf 64)by(intros b len(-> & ->);right;lia).
assert(K72:forall h r,Yn u h ->Ybj u h r ->Yj u bs 72=Word(Yq r) ->Yau K r).
{ intros h r Hh R Gr72.
destruct(YEH _ _ _ 6%nat YaJ Bl eq_refl)as(q&J& ((_&Slot) &_)).
change(Yj u bs 72=Word(Yq q))in Slot.
assert(Iq:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;left;eapply List.nth_error_In;exact J).
assert(r=q)by(apply(Ya8 u h hu r q R(proj1(proj1 Gr q Iq)));congruence);subst r.
intros b len c w(-> & ->)Sc;assert(O:owns fence(w2n first-w2n fence))by(left;right;auto).
pose proof(proj2(proj1 Gr q Iq)_ _ c w O Sc);unfold YU in*;lia. }
assert(KAI:forall h r,Yn u h ->YaC u h r ->FLOOKUP(globals u)(Yaf false)=Some(ValWord(Yq r)) ->Yau(Yu5 K buf)r).
{ intros h r Hh R N b len c w[(-> & ->)|(-> & ->)]Sc.
- pose proof(proj1(Stable h r Hh N R c w Sc));unfold YU in*;lia.
- destruct(proj2 Input)as(hc&parts&records&zones&old&fresh&ai&Pc&Dir&B&T&G&Strong&Sep&NameAI&WidthAI&StartAI&ReadyAI&ApartAI&BufAI&_).
assert(r=ai).
{ apply(Ya8 u h hc r ai(YaQ u h r R)(YaQ u hc ai ReadyAI));rewrite NameAI in N;now injection N. }
subst r;exact(BufAI buf 64 c w(conj eq_refl eq_refl)Sc). }
pose proof(YiQh reserve input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X prefix K D Root ToScan At Ku Nu L F I Before Hi U P Capture Rx Xb Xp Wide IndexCov Initial Align Stable KBd KBf K72 KAI Ev Cut)as Kept.
apply(YrU u fin msg ltac:(pose proof(w2n_lt first);lia)).
intros a C;exact(Kept msg 176 a(conj eq_refl eq_refl)C).
Qed.
End Qceq.
Module Qcer.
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
Import SourceSemantics Parameters.
Import QazN QaC Qb7 QbW Qew Qat QfA Qc56 Qp8 QZ QT Qag Qc51 Qc53 QU Qb6P QbS QcD Qan Qaa Qah QgI Qb6Y Qauv Qc4E QQ Qa9 QCe QcR Qac Qai QdZ QbC Qaf QJ Qab QJo Q4N Qfi Qk3 QgY QY QZA QaL QaQ QN Q6l Qb6V Qar Qau QG Qay QwL Quu QcA QbT Qae Qcy QazP QPY Qc54 QWw Qc5G.
Open Scope N_scope.
  Theorem YilA(reserve:word 64->N->Prop)input ctxt s0 k out x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first(nib:word 64)(wanted:word 64->Prop)(seed:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YqM reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Ydf u bs tx buf arr msg owns X in let Inv:=fun u=>(Tables u/\YbG u msg) /\YnW x u tx/\forall a,wanted a ->memory u a=memory x a in let lo:=N.max(w2n nib+64)(w2n YG)in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out YcB x ->w2n buf+64<=w2n tx ->Yal bs tx ->w2n(YD bs)+52<=w2n arr+128 ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n(YD bs)+52<=w2n bo ->forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached YcB x(Yh guestFn_get_code)u ->evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->Inv(Yl caller) ->Inv(Yl fin) ->YeZ(Yl caller)bs arr ->YeZ((Yl fin))bs arr/\(forall y:word 64,YA(YD bs)(w2n bo-w2n(YD bs))y ->lo<=w2n y ->w2n(YD bs)+52<=w2n y ->memory(Yl fin)y=memory(Yl caller)y) /\forall off,16<=off/\off+8<=72 ->memory(Yl fin)(bo+n2w off)%w=memory(Yl caller)(bo+n2w off)%w.
Proof.
intros owns Reg Tables Inv lo D start Root ToScan BufTx Ord Low BoArr ArrBuf KBo52 caller ls fin rv u At Ev Pre _ Rc.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ ToScan At)as To.
destruct Pre as(((X&Inc&T&Mk) &Sc) &_&_).
destruct(YPU reserve(Yl caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as(Strong&Span&Apart&ReadFloor&CovIx).
pose proof(Yd6 u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Tu.
destruct(YoU input ctxt s0 k out _ u D Root To)as(owner&B&Sk).
destruct(proj1 Tu)as(h&os&fs&ws&_&_&_&_&_&_&_&_&Block&_).
rewrite Block in B;injection B as<-.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root To))as Mu.
pose proof(YqI(Yl caller)u bs _ eq_refl Rc)as Ru.
destruct(YhSw u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu Ru Ev)as(_&Rf).
assert(Id:forall a:state 64 HostMemory.HostMemory,Yl(Yl a)=Yl a)by(intros[];reflexivity).
split;[exact(YqI fin(Yl fin)bs _(Id fin)Rf)|split].
2:{ pose proof(proj1 Ord)as Ob.
intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yo by(pose proof(w2n_lt arr);lia);lia).
change(memory fin(bo+n2w off)%w=memory(Yl caller)(bo+n2w off)%w).
rewrite(YhSy u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu Ev ltac:(unfold Qb6P.YevI;lia)(bo+n2w off)%w ltac:(lia)ltac:(lia)ltac:(lia));reflexivity. }
intros y G Ly Ky.
assert(Y88:88<=w2n y)by(unfold YA in G;destruct Ord as(Ob&_);lia).
assert(YBuf:w2n y+24<=w2n buf)by(unfold YA in G;lia).
change(memory fin y=memory(Yl caller)y).
rewrite(YhSy u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu Ev ltac:(unfold Qb6P.YevI;lia)y Y88 YBuf Ky).
reflexivity.
Qed.
Theorem YilB(reserve:word 64->N->Prop)(start en b x:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first(nib:word 64)(wanted:word 64->Prop)(seed:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YqM reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Ydf u bs tx buf arr msg owns X in let Inv:=fun u=>(Tables u/\YbG u msg) /\YnW x u tx/\forall a,wanted a ->memory u a=memory x a in let lo:=N.max(w2n nib+64)(w2n YG)in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yba en ->reached Yba en Ybp b ->reached Ybp b YcB x ->sourceBase<=w2n msg ->Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->88<=w2n(YD bs) ->w2n arr+128<=floor ->w2n bo+88<=w2n arr ->w2n(YD bs)<=w2n bo ->forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)Ysk ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YcB x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Inv u ->Inv z ->YeZ u bs arr ->YeZ(z)bs arr/\(forall y:word 64,YA(YD bs)(w2n bo-w2n(YD bs))y ->lo<=w2n y ->w2n(YD bs)+52<=w2n y ->memory z y=memory u y) /\forall off,16<=off/\off+8<=72 ->memory z(bo+n2w off)%w=memory u(bo+n2w off)%w.
Proof.
intros owns Reg Tables Inv lo M Base Root Build Scan Low Rx Capture K88 ArrFloor BoArr KeyBo u z f vs cmd ls rt rv Target Look At Run(((X&Inc&Rg&Mk) &Su) &Ret&_)_ Ru.
destruct Rg as(Strong&Span&Apart&ReadFloor&CovIx).
pose proof(Yd6 u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Tu.
pose proof(proj1 Strong)as Runtime.
assert(Key:forall key,Ya u(strlit "addr")key ->exists r h,Yca 20(YV r)key/\ Ybj u h r/\Yj u tx 16=Word(Yq r)).
{ intros key K;destruct(YeYU start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M) (reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h&r&Ptr&Row&Field&W&Words).
destruct(YeYV x u bs tx msg fence first owns Runtime Ret h r Ptr Row Field W)as(top&Now&Slot);exists r,top;auto. }
destruct(YhT0 start en b u z bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns f vs cmd ls rt rv M Base Root Target Look Build(reached_trans _ _ _ _ _ _ Scan At)Run Low Tu Key Ru)as(_&Rz).
destruct(Y0b u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Tu)as(Group&Cat).
destruct(YewF start en b x u z bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)f vs cmd ls rt rv M Base Root Target Look Build Scan At Run Group Cat Rx Capture Ret)as(Keep&_).
split;[exact Rz|split].
- intros y G Ly Ky;unfold YA in G;exact(Keep y ltac:(lia)ltac:(lia)).
- intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yo by(pose proof(w2n_lt arr);lia);lia).
exact(Keep(bo+n2w off)%w ltac:(lia)ltac:(lia)).
Qed.
Theorem YilC(reserve:word 64->N->Prop)input ctxt s0 k out x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower(nib:word 64)(wanted:word 64->Prop)(seed:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YqM reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Ydf u bs tx buf arr msg owns X in let Inv:=fun u=>(Tables u/\YbG u msg) /\YnW x u tx/\forall a,wanted a ->memory u a=memory x a in let lo:=N.max(w2n nib+64)(w2n YG)in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out YcB x ->FLOOKUP(globals x)Ybt=Some(ValWord buf) ->FLOOKUP(globals x)YaF=Some(ValWord nib) ->lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->registered_scan_tables x bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->aligned 3 buf ->88<=w2n(YD bs) ->w2n(YD bs)+24<=w2n bo ->w2n bo<=w2n arr+128 ->w2n arr+128<=w2n buf ->w2n bo+88<=w2n arr ->lo<=w2n bo ->forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached YcB x(Yh guestFn_idx_start_account)u ->evaluate(Yh guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->Inv(Yl caller) ->Inv(Yl fin) ->YeZ(Yl caller)bs arr ->YeZ((Yl fin))bs arr/\(forall y:word 64,YA(YD bs)(w2n bo-w2n(YD bs))y ->lo<=w2n y ->w2n(YD bs)+52<=w2n y ->memory(Yl fin)y=memory(Yl caller)y) /\forall off,16<=off/\off+8<=72 ->memory(Yl fin)(bo+n2w off)%w=memory(Yl caller)(bo+n2w off)%w.
Proof.
intros owns Reg Tables Inv lo D start Root ToScan KB Nib L F I Before Hi U P Capture Init Align K88 KBo BoArr ArrBuf BoArr88 LoBo caller ls fin rv u At Ev Time((_&Sc) &_)_ Rc.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root ToScan)as Sx.
pose proof(YhS3 start x u(proj1 M)Sx At)as Fr.
assert(Ku:FLOOKUP(globals u)Ybt=Some(ValWord buf))by(change(FLOOKUP(globals(Yl u))Ybt=Some(ValWord buf));now rewrite Fr).
assert(Nu:FLOOKUP(globals u)YaF=Some(ValWord nib))by(change(FLOOKUP(globals(Yl u))YaF=Some(ValWord nib));now rewrite Fr).
pose proof(YqI(Yl caller)u bs _ eq_refl Rc)as Ru.
destruct(YhT3 input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv D Root ToScan At Ku Nu L F I Before Hi U P Capture(Yqa x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Init)) (YrX x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Init)Align(YnJ(Yl caller)u msg eq_refl Sc)Ru K88 KBo BoArr ArrBuf Ev Time)as((_&Obs) &Rf&Xf).
assert(Id:forall a:state 64 HostMemory.HostMemory,Yl(Yl a)=Yl a)by(intros[];reflexivity).
split;[exact(YqI fin(Yl fin)bs _(Id fin)Rf)|split].
- intros y G Ly Ky;change(memory fin y=memory(Yl caller)y);rewrite(Xf y G Ly);reflexivity.
- intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yo by(pose proof(w2n_lt arr);lia);lia).
change(memory fin(bo+n2w off)%w=memory(Yl caller)(bo+n2w off)%w).
rewrite(proj2 Obs(bo+n2w off)%w);[reflexivity|].
split;[unfold lo in*;lia|split;[lia|split;[right;lia|split;[left;lia|]]]].
exists bo,72;split;[left;left;left;unfold Ybz,journal_output_regions,YLV;right;right;right;left;left;right;left;split;reflexivity|unfold YA;lia].
Qed.
Theorem YilD(reserve:word 64->N->Prop)(start en b x b0:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first(nib:word 64)(wanted:word 64->Prop)(seed:word 64->N->Prop)(fence0:word 64)(len0:N)(sources:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YqM reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Ydf u bs tx buf arr msg owns X in let Inv:=fun u=>(Tables u/\YbG u msg) /\YnW x u tx/\forall a,wanted a ->memory u a=memory x a in let lo:=N.max(w2n nib+64)(w2n YG)in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yba en ->reached Yba en Ybp b ->reached Ybp b YcB x ->sourceBase<=w2n msg ->Yam x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->88<=w2n(YD bs) ->w2n arr+128<=floor ->w2n bo+88<=w2n arr ->w2n(YD bs)<=w2n bo ->forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)Ysk ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YcB x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Inv u ->Inv z -> (forall b1 len,sources b1 len ->w2n fence0<=w2n b1/\w2n b1+len<=w2n fence0+len0) ->YjT b0 u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources ->YjT b0 z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources.
Proof.
intros owns Reg Tables Inv lo M Base Root Build Scan Low Rx Capture K88 ArrFloor BoArr KeyBo u z f vs cmd ls rt rv Target Look At Run(((X&Inc&Rg&Mk) &Su) &Ret&_) (((Y&_&Rz&_) &_) &_)Inside(SlabU&Ex&Kb&Kai).
destruct Rg as(Strong&Span&Apart&ReadFloor&CovIx).
pose proof(proj1 Strong)as Runtime.
assert(Key:forall key,Ya u(strlit "addr")key ->exists r h,Yca 20(YV r)key/\ Ybj u h r/\Yj u tx 16=Word(Yq r)).
{ intros key K;destruct(YeYU start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M) (reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h&r&Ptr&Row&Field&W&Words).
destruct(YeYV x u bs tx msg fence first owns Runtime Ret h r Ptr Row Field W)as(top&Now&Slot);exists r,top;auto. }
set(ext:=fun p k=>owns p k \/sources p k).
pose proof(reached_trans _ _ _ _ _ _ Scan At)as Here.
destruct(YhTG start en b u z bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first ext f vs cmd ls rt rv fence0 len0 M Base Root Target Look Build Here Run Low(conj Ex(proj2 SlabU))Key)as(Next&CatZ).
refine(conj(conj(proj1(proj1 Rz))CatZ) (conj Next(conj _ _))).
- exact(YhTH start en b u z b0 bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns f vs cmd ls rt rv fence0 len0 sources M Base Root Target Look Build Here Run Low SlabU Key Inside Kb).
- destruct SlabU as(Rt&Cat).
pose proof Rt as(h&os&fs&ws&H&Al&Max&Bl&Tx&Fence&After&Bound&_).
destruct Cat as(hp&parts&records&zones&old&fresh&index&H2&Dir&B&T&Group&StrongU&Sep&Name&Width&Start&Ready&Away&Scratch&Safe&Floor&CatBound&Regions& ((Packet&Heat) &Slab0) &IX).
pose proof(proj1 Dir)as Ptr;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(YeYZ start en b u z h dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build Here Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia) (YeYi u tx h old fresh _ parts records zones T Group Sep Key))as(top&more&rs&zs&Grow&Step&End&Keep).
assert(Closed:keeps_key(Yaf false)YeC6 cmd=true).
{ destruct Target as[Eq|[Eq|[Eq|[Eq|[]]]]];inversion Eq;reflexivity. }
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Here)))as Code.
intros hz q Hz ReadyQ Nq.
pose proof(eq_trans(Yap _ _ vector_index_closed(cmd,u)Code Closed _ _ Run)Name)as Nz.
rewrite Nz in Nq;injection Nq as AddrEq.
assert(E:q=index).
{ refine(YGU u z h hz index q(YaQ u h index Ready) (YaQ z hz q ReadyQ)ltac:(congruence)_).
intros a W;exact(Keep(Yq index)88 a(Safe _ _(or_introl(conj eq_refl eq_refl)))W). }
subst q;exact(Kai h index H Ready Name).
Qed.
End Qcer.
Module Qces.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import QazN QaC Qb7 Qc5P Qc5T Qew Qat QfA Qp8 QT Qc5N QbS Qan QJv Qah QgN QgI QAg Qb6Y Qc4E QQ Qa9 Qno QCe QcR Qac Qai QJ Qab Qceo Qcep QJo Qceq Qda Qcer Qk3 QY QaQ Q6l Qar QG Qay QwL QBz QzN QwX Quu QcA QbT QboM Qc5O QL7.
Open Scope N_scope.
      Theorem window_handoff_interval(reserve:word 64->N->Prop)input ctxt s0 k out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(wanted:word 64->Prop)(seed:word 64->N->Prop) (slab:word 64)(len0:N)(sources:word 64->N->Prop):let WarmAt:=fun u:state 64 HostMemory.HostMemory=>slab=fence ->w2n msg+176<=w2n fence+len0 ->YbD u msg in let Carry:=fun u=>YjT b u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first slab len0 sources in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YqM reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Ydf u bs tx buf arr msg owns X in let Inv:=fun u=>(Tables u/\YbG u msg) /\YnW b u tx/\forall a,wanted a ->memory u a=memory b a in let InvX:=fun(x u:state 64 HostMemory.HostMemory)=>(Tables u/\YbG u msg) /\YnW x u tx/\forall a,wanted a ->memory u a=memory x a in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out Yba en ->reached Yba en Ybp b ->w2n(YD bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yal bs tx ->w2n(YD bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YD bs)+52<=w2n bo ->w2n bo+72<=dimword 64 -> (forall a,wanted a ->104<=w2n a/\w2n a+8<=floor) -> (forall a,wanted a ->w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a) ->sourceBase<=w2n msg ->Tables b ->FLOOKUP(globals b)Ybt=Some(ValWord buf) ->FLOOKUP(globals b)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbG b msg -> (forall a,wanted a ->Yfd owns lo bs arr buf a) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock final ->YjC b bs tx buf arr ->YeZ b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor -> (forall p k,sources p k ->w2n slab<=w2n p/\ w2n p+k<=w2n slab+len0) -> (forall p k,sources p k ->w2n buf+64<=w2n p) ->WarmAt b ->Carry b ->evaluate(Ybp,b)=(None,final) ->exists mid,reached Ybp b YbH mid/\(Inv mid/\(YcM b bs ->YcM mid bs) /\WarmAt mid/\Carry mid/\Yj4 b mid tx/\account_snapshot b mid bs tx/\Yoo b bs bo arr tx buf lo mid/\(forall a,YA tx 72 a ->memory mid a=memory b a)) /\ (Yqh mid ->Yl final=Yl mid) /\exists last ret,evaluate(YbH,mid)=(Some(panSem.Return ret),last) /\Yl final=Yl last/\clock final=clock last.
Proof.
intros WarmAt Carry owns Reg Tables Inv InvX D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib lo L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Inside Above Warm Seed Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Id:forall a:state 64 HostMemory.HostMemory,Yl(Yl a)=Yl a)by(intros[];reflexivity).
assert(BsLow:88<=w2n bs)by(unfold lo in L;change(w2n YG)with 2701132496 in L;lia).
destruct Ord as(OrdA&OrdB);pose proof(conj OrdA OrdB:Yal bs tx)as Ord.
assert(K88:88<=w2n(YD bs))by lia.
assert(LoBo:lo<=w2n bo)by lia.
assert(BoArr128:w2n bo<=w2n arr+128)by lia.
assert(KBo24:w2n(YD bs)+24<=w2n bo)by lia.
assert(KeyBo:w2n(YD bs)<=w2n bo)by lia.
assert(Move:forall u v,Yl v=Yl u ->Carry u ->Carry v).
{ intros u v E;exact(Yh1p u v b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first slab len0 sources E). }
assert(KeyAbove:forall p k,sources p k ->w2n(YD bs)+52<=w2n p).
{ intros p l S;specialize(Above p l S);lia. }
refine(Yil6 reserve input ctxt s0 k out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed(fun u=>(YcM b bs ->YcM u bs) /\WarmAt u/\Carry u/\Yj4 b u tx/\account_snapshot b u bs tx/\Yoo b bs bo arr tx buf lo u/\(forall a,YA tx 72 a ->memory u a=memory b a))D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib L F I Before Hi Align Stable Words U P Cut _ _ _ _(conj(fun I=>I)(conj Warm(conj Seed(conj(YTi b tx)(conj(Yji b bs tx)(conj(conj Cb(conj Rb(conj(fun _ _ _ _=>eq_refl)(fun _ _=>eq_refl))))(fun _ _=>eq_refl)))))))Run).
- intros u v E(Link&Mu0&Src&Snap&Emp& (C1&C2&C3&C4) &C5);split;[intro R;exact(YnZ u v bs E(Link R))|];split;[intros Eq Fit;change(YbD(Yl v)msg);rewrite E;exact(Mu0 Eq Fit)|];split;[exact(Move u v E Src)|];split;[exact(YEv b u v tx E Snap)|];split;[exact(Yd3 b u v bs tx E Emp)|];split;[split;[exact(YNM u v bs tx buf arr E C1)|split;[exact(YqI u v bs _ E C2)|split]]|].
+intros y G Ly Ky;rewrite<-(C3 y G Ly Ky);exact(f_equal(fun z=>memory z y)E).
+intros off FitOff;rewrite<-(C4 off FitOff);exact(f_equal(fun z=>memory z(bo+n2w off)%w)E).
+intros a Ca;rewrite<-(C5 a Ca);exact(f_equal(fun z=>memory z a)E).
- intros x Xr Cap Tx Kx Nx u z f vs cmd ls rt rv Tg Lk At Ex Iu Iz(Link&Mu0&Src&Snap&Emp& (Cu&C2&C3&C4) &C5).
pose proof Iu as IuK;pose proof Iz as IzK.
destruct Iu as(((X&_&Ru&_) &_) &Ret&_);destruct Iz as(((Y&_&Rz&_) &_) &_).
destruct Tx as(X0&_&R0&_).
pose proof(Yqa x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1(Yd6 x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 R0))))as Rx.
split.
{ intro Rb0.
refine(YhTS start en b u z bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns f vs cmd ls rt rv M Base(reached_trans _ _ _ _ _ _ Root Sys)Tg Lk Build(reached_trans _ _ _ _ _ _ Xr At)Ex Msg(Yd6 u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Ru))_(Link Rb0)).
intros key K;destruct(YeYU start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M) (reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build Xr)))Tg At K Cap Rx)as(h&r&Ptr&Row&Field&W&Read).
destruct(YeYV x u bs tx msg fence first owns(proj1(proj1 Ru))Ret h r Ptr Row Field W)as(top&Now&Slot);exists r,top;auto.
}
split;[intros Eq Fit;specialize(Mu0 Eq Fit);subst slab;exact(Yil7 start en b x u z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet f vs cmd ls rt rv M Base(reached_trans _ _ _ _ _ _ Root Sys)Tg Lk Build Xr At Ex Msg Rx Cap Ret Before Hi stop len0 sources b Fit Src Mu0)|].
pose proof(YiQj reserve start en b x u z bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)f vs cmd ls rt rv X Y M Base(reached_trans _ _ _ _ _ _ Root Sys)Tg Lk Build Xr At Ex Msg Ru Rz Rx Cap Ret Before Hi Cu)as((Outer&Em) &P1&T1).
destruct(YilB reserve start en b x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first nib wanted seed M Base(reached_trans _ _ _ _ _ _ Root Sys)Build Xr Msg Rx Cap K88 ArrFloor BoArr88 KeyBo u z f vs cmd ls rt rv Tg Lk At Ex IuK IzK C2)as(Rz2&Wz&Bz).
split;[exact(YilD reserve start en b x b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first nib wanted seed slab len0 sources M Base(reached_trans _ _ _ _ _ _ Root Sys)Build Xr Msg Rx Cap K88 ArrFloor BoArr88 KeyBo u z f vs cmd ls rt rv Tg Lk At Ex IuK IzK Inside Src)|].
split;[exact(YJr b u z _ _ tx Snap Ex Outer)|].
split;[exact(Ycg b u z bs tx Emp Em)|].
split;[split;[exact P1|split;[exact Rz2|split;[intros y G Ly Ky;rewrite(Wz y G Ly Ky);exact(C3 y G Ly Ky)|intros off FitOff;rewrite(Bz off FitOff);exact(C4 off FitOff)]]]|intros a Ca;rewrite(T1 a Ca);exact(C5 a Ca)].
- intros x Xr Cap Tx Kx Nx caller ls fin rv u At Ev Ct Ip If(Link&Mu0&Src&Snap&Emp& (Cp&C2&C3&C4) &C5).
pose proof Ip as IpK;pose proof If as IfK;pose proof Tx as TxK.
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build Xr))as ToScan.
pose proof(reached_trans _ _ _ _ _ _ Root ToScan)as Sx.
pose proof(YhS3 start x u(proj1 M)Sx At)as Fr.
assert(Ku:FLOOKUP(globals u)Ybt=Some(ValWord buf))by(change(FLOOKUP(globals(Yl u))Ybt=Some(ValWord buf));now rewrite Fr).
assert(Nu:FLOOKUP(globals u)YaF=Some(ValWord nib))by(change(FLOOKUP(globals(Yl u))YaF=Some(ValWord nib));now rewrite Fr).
destruct Ip as(((X&_&T&Mk) &Sc) &_).
pose proof(YPU reserve(Yl caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as Ru.
destruct(YxT(Yl caller)u bs tx buf arr msg owns X eq_refl Mk)as(_&Xb&Xp&IndexCov&_).
destruct If as(((Y&_&Tf&_) &_) &_).
pose proof(YPU reserve(Yl fin)fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y(eq_sym(Id fin))Tf)as Rf.
destruct Tx as(X0&_&R0&_).
pose proof(Yqa x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1(Yd6 x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 R0))))as Rx.
pose proof(YNM(Yl caller)u bs tx buf arr eq_refl Cp)as Cu.
split.
{ intro Rb0.
apply(YnZ fin _ bs(Id fin)).
exact(YhTb input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv D Root ToScan At Ku Nu L F I Before Hi U P Cap Rx(Yd6 u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Ru))Align(YnJ(Yl caller)u msg eq_refl Sc) (YnZ(Yl caller)u bs eq_refl(Link Rb0))Ev Ct).
}
destruct TxK as(X1&_&R1&_).
destruct(YilC reserve input ctxt s0 k out x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed D Root ToScan Kx Nx L F I Before Hi U P Cap(Yd6 x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 R1))Align K88 KBo24 BoArr128 ArrBuf BoArr88 LoBo caller ls fin rv At Ev Ct IpK IfK C2)as(Rf2&Wf&Bf).
split;[intros Eq Fit;specialize(Mu0 Eq Fit);change(YbD fin msg);exact(Yil9 reserve input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X(w2n arr+128-88)Y D Root ToScan At Ku Nu L F I Before Hi U P Cap Rx Xb Xp ltac:(unfold lo in*;lia)IndexCov Ru Align(YnJ(Yl caller)u msg eq_refl Sc)Ev Ct Rf Mu0)|].
split.
{ apply(Move fin _(Id fin)).
destruct Ru as(RegU&SpanU&SepU&_).
exact(window_index_carry reserve input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X(w2n arr+128-88)slab len0 sources b D Root ToScan At Ku Nu L F I Before Hi U P Cap Rx Xb Xp ltac:(unfold lo in*;lia)IndexCov(conj RegU(conj SpanU(conj SepU(conj eq_refl(YDA u u eq_refl)))))Align(YnJ(Yl caller)u msg eq_refl Sc)(YqI(Yl caller)u bs _ eq_refl C2)K88 KBo24 BoArr128 ArrBuf Above(Move(Yl caller)u eq_refl Src)Ev Ct). }
enough(PT:(YQW u fin tx/\account_snapshot u fin bs tx) /\YjC(Yl fin)bs tx buf arr/\(forall a,YA tx 72 a ->memory fin a=memory(Yl caller)a)).
{ destruct PT as((Outer&Em) &PT1&PT2);split.
{ apply(YEv b fin _ tx(Id fin)).
exact(YJr b u fin _ _ tx(YEv b(Yl caller)u tx eq_refl Snap)Ev Outer). }
split;[exact(Yd3 b fin _ bs tx(Id fin)(Ycg b u fin bs tx(Yd3 b(Yl caller)u bs tx eq_refl Emp)Em))|].
split;[split;[exact PT1|split;[exact Rf2|split;[intros y G Ly Ky;rewrite(Wf y G Ly Ky);exact(C3 y G Ly Ky)|intros off FitOff;rewrite(Bf off FitOff);exact(C4 off FitOff)]]]|intros a Ca;change(memory fin a=memory b a);rewrite(PT2 a Ca);exact(C5 a Ca)]. }
refine((fun Q=>conj(proj1 Q)(conj(YNM fin(Yl fin)bs tx buf arr(Id fin)(proj1(proj2 Q)))(proj2(proj2 Q)))) (YiQl reserve input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X(w2n arr+128-88)Y D Root ToScan At Ku Nu L F I Before Hi U P Cap Rx Xb Xp ltac:(unfold lo in*;lia)IndexCov Ru Align(YnJ(Yl caller)u msg eq_refl Sc)Ev Ct Rf Cu)).
- intros x Xr Cap Tx Kx Nx caller ls fin rv u At Ev Ip If(Link&Mu0&Src&Snap&Emp& (Cp&C2&C3&C4) &C5).
pose proof Ip as IpK;pose proof If as IfK.
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build Xr))as ToScanC.
destruct(YilA reserve input ctxt s0 k out x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first nib wanted seed D Root ToScanC Hi Ord Low BoArr88 ArrBuf BO caller ls fin rv At Ev IpK IfK C2)as(Rf2&Wf&Bf).
split.
{ intro Rb0.
pose proof(reached_trans _ _ _ _ _ _ ToScanC At)as To.
destruct Ip as(((X&_&T&_) &_) &_).
pose proof(YPU reserve(Yl caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as Ru.
pose proof(Yd6 u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Ru))as Tu.
destruct(YoU input ctxt s0 k out _ u D Root To)as(owner&B&Sk).
destruct(proj1 Tu)as(h&os&fs&ws&_&_&_&_&_&_&_&_&Block&_).
rewrite Block in B;injection B as<-.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root To))as Mu.
apply(YnZ fin _ bs(Id fin)).
exact(YhTU u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu(YnZ(Yl caller)u bs eq_refl(Link Rb0))Ev).
}
split.
{ intros Eq Fit;specialize(Mu0 Eq Fit);change(YbD fin msg).
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build(reached_trans _ _ _ _ _ _ Xr At)))as To.
destruct Ip as(((X&_&T&Mk) &Sc) &_).
pose proof(YPU reserve(Yl caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as Ru.
pose proof(YxT(Yl caller)u bs tx buf arr msg owns X eq_refl Mk)as Wu.
destruct If as(((Y&_&Tf&_) &_) &_).
pose proof(YPU reserve(Yl fin)fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y(eq_sym(Id fin))Tf)as Rf.
exact(Yil8 reserve input ctxt s0 k out u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y D Root To Ev Ru Wu Rf KeyDir DirBuf Ord Low BsLow Before Hi Mu0). }
split.
{ pose proof(reached_trans _ _ _ _ _ _ ToScanC At)as To.
destruct(YoU input ctxt s0 k out _ u D Root To)as(owner&B&Sk).
pose proof(Move(Yl caller)u eq_refl Src)as Su.
pose proof(proj1(proj1 Su))as(h&os&fs&ws&_&_&_&_&_&_&_&_&Block&_).
rewrite Block in B;injection B as<-.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root To))as Mu.
exact(Move fin _(Id fin)(proj1(YhTQ u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv slab len0 sources b KeyAbove Mu Sk Ord Low Su(YqI(Yl caller)u bs _ eq_refl C2)Ev))). }
enough(PT:(YQW u fin tx/\account_snapshot u fin bs tx) /\YjC(Yl fin)bs tx buf arr/\(forall a,YA tx 72 a ->memory fin a=memory(Yl caller)a)).
{ destruct PT as((Outer&Em) &PT1&PT2);split.
{ apply(YEv b fin _ tx(Id fin)).
exact(YJr b u fin _ _ tx(YEv b(Yl caller)u tx eq_refl Snap)Ev Outer). }
split;[exact(Yd3 b fin _ bs tx(Id fin)(Ycg b u fin bs tx(Yd3 b(Yl caller)u bs tx eq_refl Emp)Em))|].
split;[split;[exact PT1|split;[exact Rf2|split;[intros y G Ly Ky;rewrite(Wf y G Ly Ky);exact(C3 y G Ly Ky)|intros off FitOff;rewrite(Bf off FitOff);exact(C4 off FitOff)]]]|intros a Ca;change(memory fin a=memory b a);rewrite(PT2 a Ca);exact(C5 a Ca)]. }
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build(reached_trans _ _ _ _ _ _ Xr At)))as To.
destruct Ip as(((X&_&T&Mk) &Sc) &_).
pose proof(YPU reserve(Yl caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as Ru.
pose proof(YxT(Yl caller)u bs tx buf arr msg owns X eq_refl Mk)as Wu.
destruct If as(((Y&_&Tf&_) &_) &_).
pose proof(YPU reserve(Yl fin)fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y(eq_sym(Id fin))Tf)as Rf.
pose proof(YNM(Yl caller)u bs tx buf arr eq_refl Cp)as Cu.
refine((fun Q=>conj(proj1 Q)(conj(YNM fin(Yl fin)bs tx buf arr(Id fin)(proj1(proj2 Q)))(proj2(proj2 Q)))) (YiQk reserve input ctxt s0 k out u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y D Root To Ev Ru Wu Rf KeyDir DirBuf Ord Low BsLow Before Hi Cu)).
Qed.
Theorem window_handoff_sources(reserve:word 64->N->Prop)input ctxt s0 k out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(wanted:word 64->Prop)(seed:word 64->N->Prop) (len0:N)(sources:word 64->N->Prop):let Carry:=fun u=>YjT b u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence len0 sources in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YqM reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Ydf u bs tx buf arr msg owns X in let Inv:=fun u=>(Tables u/\YbG u msg) /\YnW b u tx/\forall a,wanted a ->memory u a=memory b a in let InvX:=fun(x u:state 64 HostMemory.HostMemory)=>(Tables u/\YbG u msg) /\YnW x u tx/\forall a,wanted a ->memory u a=memory x a in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out Yba en ->reached Yba en Ybp b ->w2n(YD bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yal bs tx ->w2n(YD bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YD bs)+52<=w2n bo ->w2n bo+72<=dimword 64 -> (forall a,wanted a ->104<=w2n a/\w2n a+8<=floor) -> (forall a,wanted a ->w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a) ->sourceBase<=w2n msg ->Tables b ->FLOOKUP(globals b)Ybt=Some(ValWord buf) ->FLOOKUP(globals b)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbG b msg -> (forall a,wanted a ->Yfd owns lo bs arr buf a) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock final ->YjC b bs tx buf arr ->YeZ b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor -> (forall p k,sources p k ->w2n fence<=w2n p/\ w2n p+k<=w2n fence+len0) ->YbD b msg ->w2n msg+176<=w2n fence+len0 ->Carry b ->evaluate(Ybp,b)=(None,final) ->exists mid,reached Ybp b YbH mid/\(Inv mid/\(YcM b bs ->YcM mid bs) /\YbD mid msg/\Carry mid/\Yj4 b mid tx/\account_snapshot b mid bs tx/\Yoo b bs bo arr tx buf lo mid/\(forall a,YA tx 72 a ->memory mid a=memory b a)) /\ (Yqh mid ->Yl final=Yl mid) /\exists last ret,evaluate(YbH,mid)=(Some(panSem.Return ret),last) /\Yl final=Yl last/\clock final=clock last.
Proof.
intros Carry owns Reg Tables Inv InvX D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib lo L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Inside Warm Fit Seed Run.
assert(Above:forall p k,sources p k ->w2n buf+64<=w2n p).
{ pose proof(proj1(proj1 Seed))as(h&os&fs&ws&_&_&_&_&HT&_).
intros p l S;destruct(Inside p l S);lia. }
destruct(window_handoff_interval reserve input ctxt s0 k out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed fence len0 sources D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Inside Above(fun _ _=>Warm)Seed Run)as(mid&Site& (At&Link&Order&Rest) &End).
exists mid;exact(conj Site(conj(conj At(conj Link(conj(Order eq_refl Fit)Rest)))End)).
Qed.
End Qces.
Module Qcet.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaC QyE Qat QeJ QbS QCB Qk3 QaQ Qar Qau.
Open Scope N_scope.
Import alignment.
Import Parameters.
Import Qtr QCe.
Import Qcem QSQ.
Lemma YilE {F}(b s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop cut:word 64)X sources item:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let High:=YdI cut item in(forall p k,High p k ->YjT b s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k(fun c l=>c=p/\l=k)) ->Yyd s dir buf tx High -> (forall p k,High p k ->forall q l,Ydd sources q l ->YU q l p k) ->YZ s bs tx msg fence first High ->YdW s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun h ps rs zs=>Yms X s dir packet h ps rs zs/\ forall p l,High p l ->YcI ps rs zs p l) ->Y2j cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item.
Proof.
intros owns High Carry Window Peer Tables Group.
split;[|exact(conj Tables Group)].
intros p k H;split.
- intros q l[I|(h&ix&Pt&Name&R&S)].
+exact(Peer p k H q l I).
+destruct(Window h ix Pt Name R q l S)as(_&_&_&Clear);exact(Clear p k H).
- intros h ix Pt Name R q l S.
destruct(Carry p k H)as(_&_&_&Kai).
destruct(Kai h ix Pt R Name p k q l(or_introl(conj eq_refl eq_refl))S);[now right|now left].
Qed.
End Qcet.
Module Qceu.
Import Qay.
Import Base Classical.
Import words alignment.
Import finite_map.
Import alist.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Qb7 QT Qan QdV QcR QUN QJ Qb0 QG QaC QbC Qat QbS QAg Qar QcA.
Import HostMemory.
Open Scope N_scope.
Local Opaque evaluate guestAst.
  Definition YSD(ws bs a:word 64):= (w2n ws+24<=w2n a/\w2n a+8<=w2n bs) \/YA bs 72 a.
Theorem YilF input ctxt s0 k out build ws bs pl rows n bo arr tx log buf fence first packet stop nib(floor:N):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let lo:=N.max(w2n nib+64)(w2n YG)in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out Ybp build ->FLOOKUP(globals build)YaF=Some(ValWord nib) ->Ya5 start ws ->w2n bs+80<=floor ->w2n bs+80<=w2n buf ->w2n bs<=w2n arr ->w2n bs+80<=w2n(YD bs) ->lo<=w2n bs -> (forall a,YSD ws bs a ->104<=w2n a/\w2n a+8<=floor) /\ (forall a,YSD ws bs a ->w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a) /\ (forall a,YSD ws bs a ->Yfd owns lo bs arr buf a).
Proof.
intros owns lo D start Out Here Nib(Sponge&_&_&w&K&Bound)Floor Buf Order Key Before.
rewrite(Yks input ctxt s0 k out build _ D Out Here)in Nib.
change(FLOOKUP(globals(YcG start))YaF=Some(ValWord nib))in Nib.
rewrite K in Nib;injection Nib as<-.
unfold lo in*;change(w2n YG)with 2701132496 in*.
unfold YSD,YA.
split;[intros a A;lia|split;[intros a A;left;lia|]].
intros a A;split;[lia|split;[lia|split;[right;lia|split;[left;lia|]]]].
exists(n2w 88),(w2n bs+80-88);split.
- left;left;left;unfold Ybz;right;right;right;right;right;auto.
- unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End Qceu.
Module Qcev.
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
Import Qdr QkZ Qab QN Qau Qae Qm9 QOb QrU QVz QWw Qk3 QcC Qfi QeJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem history_scan_region(b:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns p k ws item:registered_scan_tables b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->YLn b dir ->Yaz b ws item ->YV item p k -> (88<=w2n p/\24<=k/\forall h,Yn b h ->w2n p+k<=w2n h) -> (forall h,Yn b h ->YhaW b h dir p k) ->YdW b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun _ ps rs zs=>YcI ps rs zs p k).
Proof.
intros(T&hp&parts&records&zones&old&fresh&ix&H&D&B&Tr&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Pkt&Heat) &IX)Layout Live Seg(Low&Sz&High)Buff.
destruct(YhaX b hp dir parts records zones p k ws item D Layout Live Seg(Buff hp H)Low Sz(High hp H))as(New&Protected&Ret).
split;[exact T|exists hp,(YeYK parts p k),(YtV b hp dir),(YhaV zones p k),old,fresh,ix].
do 18(split;[shelve|]). Unshelve. all:try assumption.
- intros r I c l S;exact(Ret c l(Sep r I c l S)).
- intros c l S;exact(Ret c l(Safe c l S)).
- destruct Floor as(L&A&Z);split;[exact L|split].
+intros ad I;exact(A ad(I _ _ _ D)).
+intros ad j c l I((q&n0&Q&Lo&Hi) &_).
exact(N.le_trans _ _ _(Z ad j q n0(I _ _ _ D)Q)Lo).
- destruct Regions as(C&A&E&F&I).
exact(conj(Ret _ _ C)(conj(Ret _ _ A)(conj(Ret _ _ E)(conj(Ret _ _ F)(Ret _ _ I))))).
- split;[split;[exact(Ret _ _ Pkt)|]|exact Protected].
destruct Heat as(M&warm&W&Each).
split;[exact(Ret _ _ M)|exists warm;split;[exact W|]].
intros r I;destruct(Each r I)as(Rd&Gap);split;[exact Rd|].
intros c l S;exact(Ret c l(Gap c l S)).
Qed.
End Qcev.
Module Qcew.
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
Import Qdr QcC QkZ Qcv Qab QN Qau Qcy QCe QeY Qb3 Qfk QyE QGZ QeG Qm9 Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Theorem YilG(s:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources ws item:YjT s s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources ->Ykj s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->YLn s dir ->Yaz s ws item ->YjT s s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0(fun p k=>sources p k \/YdI(YdB arr)item p k).
Proof.
intros(Slab&Rt&_&Kai) (w&q&_&_&Cache&Tables) (hp&parts&records&zones&index&D&N&R&Gap)Live.
destruct(live_cache_unique s w q ws item Cache Live)as(-> & ->).
split;[exact Slab|split].
- pose proof(YiM s bs tx msg fence first _ _ Rt Tables)as Both.
refine(Yet s bs tx msg fence first _ _ Both _).
intros p k[O|[Source|(Seg&_)]].
+left;now left.
+left;now right.
+right;right;now right.
- split;[intros p k a _ _;reflexivity|].
intros top ix Ptr Ready Name b len c k[[Source|(Seg&_)]|Buffer]I.
+exact(Kai top ix Ptr Ready Name b len c k(or_introl Source)I).
+assert(E:ix=index).
{ refine(Ya8 s top hp ix index(YaQ s top ix Ready) (YaQ s hp index R)_);rewrite N in Name;now injection Name. }
subst ix;destruct(Gap _ _ Live c k(or_intror I)b len Seg)as[L|H];[now right|now left].
+exact(Kai top ix Ptr Ready Name b len c k(or_intror Buffer)I).
Qed.
End Qcew.
Module Qcex.
Import Base Classical.
Import words.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qav QIH QJd Qch QdX QfA QbT SiteTracker.
  Definition membc(f:mlstring)(l:list mlstring):=existsb(fun g=>bool_decide(g=f))l.
Lemma YilH f l:membc f l=true ->In f l.
Proof. unfold membc;intros H;apply existsb_exists in H as(g&I&E);apply bool_decide_spec in E;subst;exact I. Qed.
Theorem YilI mark outside(Closed:forallb(YaG mark outside)(functions guestAst)=true){F} root(start:state 64 F)(C:list funname)p s t:code start=Yi ->forallb(fun f=>membc f C)(Qch.callees root)=true ->forallb(fun g=>forallb(fun f=>membc f C)(Qch.callees(bodyof g)))C=true ->forallb(separated mark outside)(subs root)=true ->forallb(fun g=>forallb(separated mark outside)(subs(bodyof g)))C=true ->mark p=true ->reached root start p s ->reached root start p t ->s=t.
Proof.
intros Cst Cr Cc Sr Sc Mark A B.
assert(Croot:forall f,In f(Qch.callees root) ->In f C).
{ intros f I;rewrite forallb_forall in Cr;exact(YilH _ _(Cr f I)). }
assert(Cclosed:forall g f,In g C ->In f(Qch.callees(bodyof g)) ->In f C).
{ intros g f Ig If;rewrite forallb_forall in Cc;pose proof(Cc g Ig)as H;rewrite forallb_forall in H;exact(YilH _ _(H f If)). }
assert(All:forall a u,reached root start a u ->separated mark outside a=true).
{ intros a u V;destruct(Ydhm root start C Cst Croot Cclosed a u V)as[L|(g&Ig&Ia)].
- rewrite forallb_forall in Sr;exact(Sr a(Qch.lreach_sub _ _ _ _ L)).
- rewrite forallb_forall in Sc;pose proof(Sc g Ig)as H;rewrite forallb_forall in H;exact(H a Ia). }
assert(Live:excludes_site mark outside p=false)by(destruct p;cbn[excludes_site];rewrite Mark;reflexivity).
exact(proj2(YdYv mark outside Closed _ _ _ _(YVr mark outside Closed _ _ _ _ Cst All A Live)Mark Cst _ _(YVr mark outside Closed _ _ _ _ Cst All B Live)Mark)).
Qed.
Definition YilJ(p:prog 64):=match p with|Dec k _(panLang.Load One(Op asm.Add[Var Global g;Const c])) (Seq(Assign Local x _)_)=>bool_decide(k=strlit "outer")&&bool_decide(g=strlit "ts")&&bool_decide(c=n2w 32)&&bool_decide(x=strlit "cap") |_=>false end.
Definition YilK f:=negb(existsb(fun n=>bool_decide(f=n))(List.map strlit["main";"verify_stateless_new_payload";"attempt_l7";"attempt_l6";"attempt_l5";"attempt_l4";"attempt_l3";"attempt_l2";"attempt_l1";"run_attempt";"execute_block";"process_general_purpose_requests";"process_withdrawals";"process_transaction";"process_checked_system_transaction";"process_unchecked_system_transaction";"incorporate_tx_into_block";"update_builder_from_tx"])).
Definition YilL:=Eval vm_compute in call_closure 5000[] (Qch.callees Yba).
Example tail_unique_checks:forallb(YaG YilJ YilK)(functions guestAst)=true/\ forallb(fun f=>membc f YilL)(Qch.callees Yba)=true/\ forallb(fun g=>forallb(fun f=>membc f YilL)(Qch.callees(bodyof g)))YilL=true/\ forallb(separated YilJ YilK)(subs Yba)=true/\ forallb(fun g=>forallb(separated YilJ YilK)(subs(bodyof g)))YilL=true/\ YilJ YbH=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YilM {F}(en u v:state 64 F):code en=Yi ->reached Yba en YbH u ->reached Yba en YbH v ->u=v.
Proof.
destruct tail_unique_checks as(Closed&Cr&Cc&Sr&Sc&Mark).
intros Cst A B;exact(YilI YilJ YilK Closed Yba en YilL _ u v Cst Cr Cc Sr Sc Mark A B).
Qed.
  Import Qab.
  End Qcex.
Module Qcey.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qc8q Qc8r Qdr Qk3 Qae QeJ Qau Qa7.
Open Scope N_scope.
Section Joint.
Context {F}(s:state 64 F)(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N) (packet:word 64)(bytes:N)(msg fence first:word 64)(owns:word 64->N->Prop).
Definition YilN(regions:word 64->N->Prop):=YdW s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun _ ps rs zs=>forall p l,regions p l ->YcI ps rs zs p l).
Lemma YilO(lefts rights:word 64->N->Prop):YilN lefts ->YilN rights ->YilN(fun p l=>lefts p l \/rights p l).
Proof.
intros(T&hp&parts&records&zones&old&fresh&index&A&D&B&Y&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& ((Packet&Warm) &Left) &IX) (_&h&b&t&y&_&_&_&H&Dir&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_&More) &_).
assert(h=hp)by(unfold Yn in A,H;rewrite A in H;now injection H);subst h.
pose proof(YhYo s hp dir parts b records t zones y D Dir)as Joint.
pose proof(YhYl parts b records t zones y)as Both.
assert(Ret:forall p l,YcI parts records zones p l ->YcI(joined_parts parts b)(YhYj records t)(YhYf zones y)p l).
{ intros p l P;apply Both;now left. }
split;[exact T|exists hp,(joined_parts parts b),(YhYj records t),(YhYf zones y),old,fresh,index].
do 18(split;[shelve|]);exact IX.
Unshelve. all:try assumption.
- intros r I p len S;apply Ret;exact(Sep r I p len S).
- intros p len S;apply Ret;exact(Safe p len S).
- destruct Floor as(L&M&N0);split;[exact L|split].
+intros ad[R _];exact(M ad R).
+intros ad k p l[R _] [(q&i&Z&U&V)_];pose proof(N0 ad k q i R Z);lia.
- destruct Regions as(Bs&Tr&Cell&Buf&Key);exact(conj(Ret _ _ Bs)(conj(Ret _ _ Tr)(conj(Ret _ _ Cell)(conj(Ret _ _ Buf)(Ret _ _ Key))))).
- split;[split;[exact(Ret _ _ Packet)|]|].
+destruct Warm as(M&warm&Rows&Peers);split;[exact(Ret _ _ M)|exists warm;split;[exact Rows|]].
intros r I;destruct(Peers r I)as(R&P);split;[exact R|intros p len S;exact(Ret _ _(P p len S))].
+intros p l[S|S];apply Both;[left;exact(Left p l S)|right;exact(More p l S)].
Qed.
  Lemma YilP item(regions:word 64->N->Prop):YilN(fun _ _=>False) -> (forall p l,regions p l ->YV item p l) -> (forall p l,regions p l ->YdW s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun _ ps rs zs=>YcI ps rs zs p l)) ->YilN regions.
Proof.
intros Empty Sub Each.
assert(Weaken:forall P Q:word 64->N->Prop,YilN P ->(forall p l,Q p l ->P p l) ->YilN Q).
{ intros P Q(T&h&ps&rs&zs&old&fresh&ix&A&B&C&D&E&F1&G&H&I&J&K&L&M&N1&O&R&U& (Heat&More) &IX)Incl.
split;[exact T|exists h,ps,rs,zs,old,fresh,ix];do 17(split;[assumption|]).
split;[split;[exact Heat|intros p l q;exact(More p l(Incl p l q))]|exact IX]. }
assert(One:forall b k,YilN(fun p l=>regions p l/\(p=b/\l=k))).
{ intros b k;destruct(classic(regions b k))as[In|Out].
- destruct(Each b k In)as(T&h&ps&rs&zs&old&fresh&ix&A&B&C&D&E&F1&G&H&I&J&K&L&M&N1&O&R&U& (Heat&Gap) &IX).
split;[exact T|exists h,ps,rs,zs,old,fresh,ix];do 17(split;[assumption|]).
split;[split;[exact Heat|intros p l(_& -> & ->);exact Gap]|exact IX].
- refine(Weaken _ _ Empty _);intros p l(G& -> & ->);exact(Out G). }
set(a:=table_arrays_at item).
set(cap:=Yc9 a).
refine(Weaken _ _(YilO _ _(One(Yq item)88) (YilO _ _(One(array_keys a)((cap+1)*Qau.table_stride item)) (YilO _ _(One(array_nodes a)((cap+1)*32)) (One(array_order a)((cap+1)*8)))))_).
intros p l R;destruct(Sub p l R)as[A|[A|[A|A]]];auto 6.
Qed.
End Joint.
End Qcey.
Module Qcez.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qab Qae.
Open Scope N_scope.
Import QaQ Qae QVA QpU QCe Qc8s Qcey QCB Qk3 QeJ QeY Qat Qau QaC QbS.
Lemma YilQ {F}(s:state 64 F)bs tx msg fence first(owns X:word 64->N->Prop):YZ s bs tx msg fence first owns -> (forall p k,X p k ->YZ s bs tx msg fence first(fun b n=>owns b n \/ (b=p/\n=k))) ->YZ s bs tx msg fence first(fun b n=>owns b n \/X b n).
Proof.
intros Rt Each.
apply(Yf0N s bs tx msg fence first owns X Rt).
- intros hp old fresh warm P L1 L2 L3 Gr r I p k c l T Seg.
destruct(Each p k T)as(h&os&fs&ws&H&Al&Max&BsTx&TxF&FM&MF&FH&Bs&Ts&Bl&Tr&Wa&G&ND&Bounds).
assert(E1:old=os).
{ apply(YhR s hp h bs _ _ _ L1 Bl);intros q J; [refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;left;apply in_or_app;left;exact J. }
assert(E2:fresh=fs).
{ apply(YhR s hp h tx _ _ _ L2 Tr);intros q J; [refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;left;apply in_or_app;right;exact J. }
assert(E3:warm=ws).
{ apply(YhR s hp h msg _ _ _ L3 Wa);intros q J; [refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;right;exact J. }
subst old fresh warm;exact(proj2(proj1 G r I)p k c l(or_intror(conj eq_refl eq_refl))Seg).
- intros b len O.
destruct(Each b len O)as(h&os&fs&ws&H&Al&Max&BsTx&TxF&FM&MF&FH&Bs&Ts&Bl&Tr&Wa&G&ND&Bounds).
destruct(Bounds b len(or_intror(conj eq_refl eq_refl)))as(L&K&E);split;[exact L|split;[exact K|]].
intros hp P;unfold Yn in H,P;rewrite H in P;injection P as<-;exact E.
Qed.
Theorem YilR {F}(b s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X item(regions:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in YdW s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Yms X s dir packet) -> (forall p k,regions p k ->YV item p k) -> (forall p k,regions p k ->YjT b s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k(fun c l=>c=p/\l=k)) ->YZ s bs tx msg fence first regions/\ YdW s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun h ps rs zs=>Yms X s dir packet h ps rs zs/\ forall p l,regions p l ->YcI ps rs zs p l).
Proof.
intros owns Reg Sub Each;split.
- refine(Yet s bs tx msg fence first _ _(YilQ s bs tx msg fence first owns regions(proj1 Reg)_) (fun p k R=>or_intror R)).
intros p k R;exact(proj1(proj2(Each p k R))).
- apply(YhYp s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X regions Reg).
refine(YilP s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns item regions _ Sub _).
+destruct Reg as(T&h&ps&rs&zs&old&fresh&ix&A&B&C&D&E&F1&G&H&I&J&K&L&M&N1&O&R&U& (Heat&_) &IX).
split;[exact T|exists h,ps,rs,zs,old,fresh,ix];do 17(split;[assumption|]).
split;[split;[exact Heat|intros p k[]]|exact IX].
+intros p k R;exact(proj1(Each p k R)).
Qed.
End Qcez.
Module QD6.
Import QSQ Qda QNn QBi QA8 Qj2 QCv QwX QgN Q6l QJv Qcel QH5 QhU Qag QU Qar QaJ Qcen Qqb Qfk Qba QuH.
Import HostMemory.
Import Qaj Qvp Qey Quw Qau Qcem Qtr Qqx QcYm QrH Qab Qyx QKm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import panLang.
Import QaC QcC QeY QyE Qb7 Qew Qat QfA QeJ QT QbS Qan Qces QgI QJo Qcet Qa9 Qno QCe QcR Qai Qaf QJ Qb0 Qcv QeG Qceu QGZ Qm9 Qcev Qcew QJw Qo5 Qk3 QY QN QG Qay QwL Qlr QzN Quu QcA QbT Qae Qcy Qcex Qcez QaQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition prior_account_transport(b mid:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first:=forall p k,w2n buf+64<=w2n p ->YjT b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k(fun c l=>c=p/\l=k) ->YjT b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k(fun c l=>c=p/\l=k).
Theorem history_account_scan_over input ctxt s0 fuel out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item mid tailfin(seed reserve original:word 64->N->Prop) (Included:forall p k,original p k ->seed p k) (HighSubset:forall p k,YdI(YdB arr)item p k ->reserve p k):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YqM reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Ydf u bs tx buf arr msg owns X in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out Yba en ->reached Yba en Ybp b ->w2n(YD bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yal bs tx ->w2n(YD bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YD bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->sourceBase<=w2n msg ->Tables b ->FLOOKUP(globals b)Ybt=Some(ValWord buf) ->FLOOKUP(globals b)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbG b msg ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock final ->YjC b bs tx buf arr ->YeZ b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->w2n bs<=w2n arr ->Ya5 start ws ->YbD b msg ->Yl b=Yl en ->Ykj en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall w q,Yaz en w q ->YlZ bs arr tx packet q/\Yiq bs buf q) ->Ylv en dir ->Yaz en ws item ->YlD tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->Yoc en dir tx ->96<=w2n stop-w2n packet ->Yoe tailfin en tx packet ->YCS item original(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->evaluate(Ybp,b)=(None,final) ->reached Ybp b YbH mid ->let High:=YdI(YdB arr)item in prior_account_transport b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first/\ account_snapshot b mid bs tx/\Yj4 b mid tx/\ YbG mid msg/\YnW b mid tx/\ (YcM b bs ->YcM mid bs) /\ Yoo b bs bo arr tx buf lo mid/\ (forall a,YA tx 72 a ->memory mid a=memory b a) /\ (exists last ret,evaluate(YbH,mid)=(Some(panSem.Return ret),last) /\Yl final=Yl last/\clock final=clock last) /\ (forall a,YSD ws bs a ->memory mid a=memory b a) /\ Ycd(YdI(YdB arr)item)b mid/\ (forall p k,YdI(YdB arr)item p k ->YjT b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k(fun c l=>c=p/\l=k)) /\ YZ mid bs tx msg fence first High/\ exists X,(forall p k,seed p k ->X p k) /\Reg mid X/\Ydf mid bs tx buf arr msg owns X/\ exists hp0 outer sources hp old fresh warm,Yn tailfin hp0/\YhW tailfin tx hp0 outer sources/\ YhC tailfin hp0 sources(Ydd sources) /\ (forall w q,Yaz en w q ->Yau(Ydd sources)q) /\ (forall r,List.In r sources ->w2n tx+72<=w2n(Yq r)) /\ (forall r q,List.In r sources ->List.In q sources ->Yq r<>Yq q ->Yau(YV r)q) /\ YgV tailfin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm/\ (forall row,List.In row sources ->Yav row=32 ->Yau(YHd(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)((old++fresh)++warm))row) /\ YhW mid tx hp0 outer sources/\ ((forall row,List.In row sources ->Yav row=32 ->w2n packet+96<=w2n(Yq row)) /\ YjT b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence(w2n hp0-w2n fence) (Ydd sources) /\ YbD mid msg/\ YhC mid hp0 sources(Ydd sources) /\ YhC mid hp0 sources X) /\ Yhy mid ws bs pl(YdB arr)High item/\ (forall p k,High p k ->YLZ buf tx packet p k) /\ Y2j(YdB arr)mid bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item/\ (88<=w2n pl ->(forall p k,High p k ->seed p k) ->Y2k(YdB arr)mid mid bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources).
Proof.
intros owns Reg Tables D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands(ReadEntry&ZoneEntry)LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket Run Site High.
assert(AtBuild:forall w q,Yaz en w q ->Yaz b w q).
{ intros w q Q;exact(YpV en b w q Q(f_equal(@Yx HostMemory.HostMemory)Frame) (f_equal(@memaddrs 64 HostMemory.HostMemory)Frame)(f_equal(@be 64 HostMemory.HostMemory)Frame)). }
assert(Owner:Ykj b bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ destruct Entry as(w&q&Gaps&Placed&Cache&Group).
exists w,q;exact(conj Gaps(conj(YoJ en b w bs Frame Placed)(conj(AtBuild w q Cache) (YvA en b bs tx msg fence first _ Frame Group)))). }
pose proof(layout_same en b dir Frame ReadEntry)as Layout.
pose proof(Yhad en b dir Frame ZoneEntry)as Zones.
pose proof(AtBuild ws item LiveEntry)as Live.
pose proof(YicS bs buf item arr ltac:(unfold lo in L;change(w2n YG)with 2701132496 in L;lia)Order(proj2(Bands ws item LiveEntry)))as Slabs.
destruct(YilF input ctxt s0 fuel out b ws bs pl rows n bo arr tx log buf fence first packet stop nib floor D Root(reached_trans _ _ _ _ _ _ Sys Build)Nib Work ltac:(lia)Before Order(proj1 Ord)L)as(Range&Selected&Words).
assert(C:code en=Yi)by exact(YJ _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(reached_trans _ _ _ _ _ _ Root Sys)).
assert(Walk:forall p k(pieces:word 64->N->Prop), (forall c l,pieces c l ->c=p/\l=k/\w2n buf+64<=w2n c) ->YjT b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k pieces -> (account_snapshot b mid bs tx/\Yj4 b mid tx/\YbG mid msg/\YnW b mid tx/\ (YcM b bs ->YcM mid bs) /\Yoo b bs bo arr tx buf lo mid/\ (forall a,YA tx 72 a ->memory mid a=memory b a) /\ (exists last ret,evaluate(YbH,mid)=(Some(panSem.Return ret),last) /\Yl final=Yl last/\clock final=clock last) /\ Tables mid/\forall a,YSD ws bs a ->memory mid a=memory b a) /\ YjT b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k pieces).
{ intros p k pieces Parts Seed.
destruct(window_handoff_interval reserve input ctxt s0 fuel out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(YSD ws bs)seed p k pieces D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor ltac:(intros c l J;destruct(Parts c l J)as(-> & -> &_);lia) (fun c l J=>proj2(proj2(Parts c l J))) (fun _ _=>Warm)Seed Run)as(y&Visit& (((AtMid&SepAt) &Desc&Keep) &Linked&_&Next&Snapshot&StableB&CarryAt&TxAt) &_&EndTail).
assert(y=mid)by exact(YilM en y mid C(reached_trans _ _ _ _ _ _ Build Visit)(reached_trans _ _ _ _ _ _ Build Site)).
subst y;split;[do 9(split;[assumption|]);exact Keep|exact Next]. }
split.
{ intros p k Above Seed;refine(proj2(Walk p k _ _ Seed)).
intros c l(-> & ->);auto. }
assert(One:forall p k(pieces:word 64->N->Prop),YdW b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun _ ps rs zs=>YcI ps rs zs p k) -> (forall c l,pieces c l ->c=p/\l=k/\YdI(YdB arr)item c l/\w2n buf+64<=w2n c) -> (account_snapshot b mid bs tx/\Yj4 b mid tx/\YbG mid msg/\YnW b mid tx/\ (YcM b bs ->YcM mid bs) /\Yoo b bs bo arr tx buf lo mid/\ (forall a,YA tx 72 a ->memory mid a=memory b a) /\ (exists last ret,evaluate(YbH,mid)=(Some(panSem.Return ret),last) /\Yl final=Yl last/\clock final=clock last) /\ Tables mid/\forall a,YSD ws bs a ->memory mid a=memory b a) /\ YjT b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k pieces).
{ intros p k pieces Slab Parts.
assert(Empty:YjT b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k(fun _ _=>False)).
{ split;[exact Slab|split].
- refine(Yet b bs tx msg fence first _ _(proj1 Slab)_);intros c l[H|[]];exact H.
- split;[intros c l a _ _;reflexivity|].
destruct Slab as(_&hp&ps&rs&zs&old&fresh&index&H&_&_&_&_&_&_&Name&_&_&Ready&_&Scratch&_).
intros top ix Ptr R N c l d j[Bad|Buf]Seg;[destruct Bad|].
assert(E:ix=index).
{ refine(Ya8 b top hp ix index(YaQ b top ix R) (YaQ b hp index Ready)_);rewrite Name in N;now injection N. }
subst ix;exact(Scratch c l d j Buf Seg). }
destruct(YilG b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k _ ws item Empty Owner Layout Live)as(_&Rt&_&Apart).
assert(Seed:YjT b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k pieces).
{ split;[exact Slab|split].
- refine(Yet b bs tx msg fence first _ _ Rt _).
intros c l[O|J];[now left|right;right;exact(proj1(proj2(proj2(Parts c l J))))].
- split;[intros c l a _ _;reflexivity|].
intros h r H R Name c l d j[J|Buf]Seg;refine(Apart h r H R Name c l d j _ Seg).
+left;right;exact(proj1(proj2(proj2(Parts c l J)))).
+now right. }
refine(Walk p k pieces _ Seed).
intros c l J;destruct(Parts c l J)as(-> & -> &_&Above);auto. }
assert(LowKeep:account_snapshot b mid bs tx/\Yj4 b mid tx/\YbG mid msg/\YnW b mid tx/\ (YcM b bs ->YcM mid bs) /\Yoo b bs bo arr tx buf lo mid/\ (forall a,YA tx 72 a ->memory mid a=memory b a) /\ (exists last ret,evaluate(YbH,mid)=(Some(panSem.Return ret),last) /\Yl final=Yl last/\clock final=clock last) /\ Tables mid/\forall a,YSD ws bs a ->memory mid a=memory b a).
{ destruct Init as(X&_& (R&_) &_).
destruct R as(T&hp&ps&rs&zs&old&fresh&ix&Facts).
refine(proj1(One packet(w2n stop-w2n packet) (fun _ _=>False)_ ltac:(intros c l[]))).
split;[exact T|exists hp,ps,rs,zs,old,fresh,ix].
destruct Facts as(A1&A2&A3&A4&A5&A6&A7&A8&A9&A10&A11&A12&A13&A14&A15&A16&A17& ((Pkt&Heat) &_) &IX).
do 17(split;[assumption|]);exact(conj(conj(conj Pkt Heat)Pkt)IX).
}
destruct LowKeep as(StableB&Snapshot&SepAt&Desc&Linked&CarryAt&TxAt&EndTail& (Y&Ext&RegY&WorkY) &Keep).
do 9(split;[assumption|]).
assert(All:forall p k,YdI(YdB arr)item p k ->YjT b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first p k(fun c l=>c=p/\l=k)).
{ intros p k J;pose proof(Slabs p k J)as Above.
pose proof(Yhab b dir ws item Zones Live p k(proj1 J))as Buff.
destruct Init as(X&_& (R&_) &_).
assert(Span:88<=w2n p/\24<=k/\forall h,Yn b h ->w2n p+k<=w2n h).
{ destruct Live as(h&H&_&_&BaseW&_&_&_&Older&Ready).
pose proof(YJa b h item p k(YaQ b h item Ready)(proj1 J))as B.
unfold sourceBase in BaseW;split;[lia|split;[lia|]].
intros top Ptr;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-;lia. }
pose proof(Qcev.history_scan_region b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns p k ws item(Yd6 b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R)Layout Live(proj1 J)Span Buff)as S.
refine(proj2(One p k(fun c l=>c=p/\l=k)S _)).
intros c l(-> & ->);auto. }
split.
- intros p k a J;exact(proj1(proj2(proj2(All p k J)))p k a(conj eq_refl eq_refl)).
- split;[exact All|].
destruct(YilR b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Y item High(proj1 RegY) (fun p l Q=>proj1 Q)All)as(Runtime&Together).
split;[exact Runtime|exists Y;refine(conj Ext(conj RegY(conj WorkY _)))].
destruct Iterator as(h0&outer&sources&hp&old&fresh&warm&SeedParts&Ptr&Dir&Rows&Peer&Floor&Pair&Look&Both).
pose proof(fun r I W=>proj2(Both r I W))as Sep.
exists h0,outer,sources,hp,old,fresh,warm.
refine(conj Ptr(conj Dir(conj Rows(conj Peer(conj Floor(conj Pair(conj Look(conj Sep _)))))))).
destruct(Yiaj tailfin en b tx packet h0 outer sources Published Frame Dir Rows)as(DirB&RowsB).
pose proof(proj1(proj1 RegY))as(_&_&_&_&_&_&_&_&_&_&_&_&_&TsMid&_).
split;[exact(YL4 b mid tx h0 outer sources DirB Snapshot TsMid)|].
split.
{ pose proof(fun r I W=>proj1(Both r I W))as Above;split;[exact Above|].
assert(Packet:Ym1 b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)).
{ destruct Init as(X&_& ((T&h&ps&rs&zs&os&fs&ix&Facts) &_) &_).
exists h,ps,rs,zs,os,fs,ix.
destruct Facts as(A1&A2&A3&A4&A5&A6&A7&A8&A9&A10&A11&A12&A13&A14&A15&A16&A17& ((Pkt&_) &_) &IX).
do 17(split;[assumption|]);exact(conj Pkt IX). }
destruct(Yiai tailfin en b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp old fresh warm h0 sources SourcePub Look Rows Ptr Sep Above Size FitPacket Packet Limits Warm Frame)as(Inside&Seed).
pose proof SourcePub as((h&_&_&_&H&_&_&_&_&MF&Fst&Limit&_) &_).
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
destruct(window_handoff_sources reserve input ctxt s0 fuel out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(YSD ws bs)seed(w2n h0-w2n fence) (Ydd sources)D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor ltac:(intros c l J;destruct(Inside c l J);lia)Warm ltac:(lia)Seed Run)as(y&Visit& (_&_&OrderMid&Next&_) &_).
assert(y=mid)by exact(YilM en y mid C(reached_trans _ _ _ _ _ _ Build Visit)(reached_trans _ _ _ _ _ _ Build Site)).
subst y;refine(conj Next(conj OrderMid _)).
pose proof(proj1(proj2(proj2 Next)))as Saved.
specialize(RowsB ltac:(intros c l J;destruct(Inside c l J);unfold YU;lia)).
split.
- exact(proj2(Yiak b mid tx h0 outer sources _ DirB RowsB Snapshot TsMid(fun _ _ J=>J)Saved)).
- exact(proj2(Yiak b mid tx h0 outer sources Y DirB RowsB Snapshot TsMid(fun p k Part=>Ext p k(Included p k(proj2(SeedParts p k)(or_intror Part))))Saved)). }
assert(PW:w2n pl+64<=w2n ws).
{ refine(Yil3 input ctxt s0 fuel lower out pl Ybp b ws item D U P Root _ PLName(reached_trans _ _ _ _ _ _ Sys Build)Live).
pose proof(Yay _ _ _ _(reached_trans _ _ _ _ _ _ Sys Build)).
pose proof(evaluate_clock _ _ _ _ Run);lia. }
destruct Owner as(w&q&_&Place&Cache&Group).
destruct(live_cache_unique b ws item w q Live Cache)as(-> & ->).
pose proof Group as(_&_&_&_&_&_&_&_&TF&FM&_).
destruct(YicP b ws item bs arr tx packet ltac:(unfold sourceBase in Msg;unfold lo in L;change(w2n YG)with 2701132496 in L;lia)Order ltac:(lia)ltac:(lia)Live Place(proj1(Bands ws item LiveEntry)))as(Data&Out).
assert(MidData:Yhy mid ws bs pl(YdB arr)High item).
{ refine(YicQ b mid ws bs pl(YdB arr)High item Live(YbJ _ _ _ _ Site)(QuH.reached_byte_order _ _ _ _ Site)_ _(Yil4 b ws bs _ pl _ _ item PW Live Data)).
- intros p k a J;exact(proj1(proj2(proj2(All p k J)))p k a(conj eq_refl eq_refl)).
- intros a A1 A2;exact(Keep a(or_introl(conj A1 A2))). }
assert(Band:forall p k,High p k ->YLZ buf tx packet p k).
{ refine(Yikw bs arr buf tx packet(YdB arr)item _(proj1(Bands ws item LiveEntry))Slabs).
unfold lo in L;change(w2n YG)with 2701132496 in L.
rewrite Y9V by lia;lia. }
refine(conj MidData(conj Band _)).
assert(Narrow:Yyd mid dir buf tx High).
{ intros hp1 ix P1 G1 R1 c len S1.
destruct(proj1(proj2 RegY)hp1 ix P1 G1 R1 c len S1)as(A1&B1&C1&D1).
exact(conj A1(conj B1(conj C1(fun p k J=>D1 p k(HighSubset p k J))))). }
pose proof(YilE b mid bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(YdB arr)Y sources item All Narrow(fun p k J q len S=>Peer ws item LiveEntry q len p k S(proj1 J))Runtime Together)as Ready.
split;[exact Ready|].
intros PlLow SeedHigh.
refine(Yil2(YdB arr)mid bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop Y sources ws item PlLow _(fun p k J=>Ext p k(SeedHigh p k J))MidData Band Ready).
pose proof Live as(_&_&_&_&_&Name&_).
pose proof(YJ _ _ C _ _ Build)as Cb0.
rewrite(proj2(Yaj _ _(proj1 ws_pointer_after_init)Ybp b _ _ Cb0 eq_refl Site)).
exact Name.
Qed.
Definition history_account_scan input ctxt s0 fuel out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item mid tailfin(seed:word 64->N->Prop) :=history_account_scan_over input ctxt s0 fuel out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item mid tailfin seed(YdI(YdB arr)item)seed(fun _ _ J=>J)(fun _ _ J=>J).
End QD6.
Module QZa.
Import Q9d.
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
Import lemmas.
Import extra.
Import QT QU Qd6 QQ QwS Qai QJ Qab QVX QN Qau QG Qc2p QaCp Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QuX Qc9P Qfk QcC.
Import Qc96 Qlz Q8b QxB QlA.
Definition YilS(z sys:S)bs(h:word 64) :=exists bound dir,YhZX z bs dir bound/\w2n bound<=w2n h/\ YdF sys dir(YRr bound).
Lemma YilT(s t:S)dir bound:Yl t=Yl s ->YdF s dir(YRr bound) ->YdF t dir(YRr bound).
Proof.
intros Frame(hp&ps&rs&zs&D&Keep).
exists hp,ps,rs,zs;split;[exact(YuO s t hp dir ps rs zs Frame D)|].
change(YhYu(Yl t)hp dir ps rs zs(YRr bound)).
rewrite Frame;exact Keep.
Qed.
  Definition YilU(t:S)bs arr:=exists ws item(z:S)h rows peers oldOwn oldTx(packet:word 64),Yaz t ws item/\ Yh1 z h oldOwn bs oldTx arr rows peers/\ oldOwn(n2w 88:word 64)(w2n bs+80-88) /\oldOwn packet 96/\ (forall b k,Yxt bs item b k ->oldOwn b k) /\ (YhZg z bs arr/\YilS z t bs h/\(forall later:word 64,w2n h<=w2n later ->YtX z h bs later rows peers)) /\ (forall hp,Yn t hp ->w2n h<=w2n hp) /\ w2n bs+80<=w2n packet/\memaddrs t=memaddrs z/\be t=be z/\ (forall a,w2n a+8<=w2n h ->a<>(packet+n2w 40)%w ->memory t a=memory z a).
Lemma YilV(s t:S)bs arr:Yl t=Yl s ->YilU s bs arr ->YilU t bs arr.
Proof.
intros Frame(ws&item&z&h&rows&peers&oldOwn&oldTx&packet&Live&Top&Prefix&Packet&More& (Old& (bound&dir&Front&Small&Reads) &Prior) &Floor&Low&Dom&Byte&Keep).
exists ws,item,z,h,rows,peers,oldOwn,oldTx,packet.
assert(Updated:YilS z t bs h).
{ exists bound,dir;exact(conj Front(conj Small(YilT s t dir bound Frame Reads))). }
refine(conj _(conj Top(conj Prefix(conj Packet(conj More(conj(conj Old(conj Updated Prior))(conj _(conj Low(conj _(conj _ _)))))))))).
- change(Yaz(Yl t)ws item);now rewrite Frame.
- intros hp Ptr;apply Floor;change(Yn(Yl t)hp)in Ptr;now rewrite Frame in Ptr.
- exact(eq_trans(f_equal(@memaddrs 64 HostMemory.HostMemory)Frame)Dom).
- exact(eq_trans(f_equal(@be 64 HostMemory.HostMemory)Frame)Byte).
- intros a B N;exact(eq_trans(f_equal(fun x=>memory x a)Frame)(Keep a B N)).
Qed.
Theorem YilW(start s t:S)lower packet hp rv bs arr ws item:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YoD s ->Ya s(strlit "out")packet ->Yn s hp ->Yuj hp ->evaluate(YoD,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->w2n bs+80<=w2n packet ->Yaz s ws item ->Yaz t ws item -> (forall dir bound,YdF s dir(YRr bound) ->YdF t dir(YRr bound)) ->YhaS s bs arr packet ->YilU t bs arr.
Proof.
intros M Base U P Site Name Ptr Valid Run Cut Low Old New Transfer(w&q&Before&Packet).
destruct(live_cache_unique s ws item w q Old Before)as(-> & ->).
destruct Packet as(z&h&rows&peers&oldOwn&oldTx&Frame&Top&Prefix&Packet&More&Late&Prior).
destruct(YhPS start s t lower packet hp rv M Base U P Site Name Ptr Valid Run Cut)as(stop&Ht&Al&Span&Dom&Byte&_&Write).
pose proof(proj1 Top)as Hz.
change(Yn(Yl s)hp)in Ptr;rewrite Frame in Ptr;change(Yn z hp)in Ptr.
unfold Yn in Ptr,Hz;rewrite Hz in Ptr;injection Ptr as<-.
exists ws,item,z,h,rows,peers,oldOwn,oldTx,packet.
assert(Updated:YilS z t bs h).
{ destruct(proj2 Late)as(bound&dir&Front&Limit).
exists bound,dir;exact(conj Front(conj(Limit h Hz) (Transfer dir bound(YilT z s dir bound Frame(proj1 Front))))). }
refine(conj New(conj Top(conj Prefix(conj Packet(conj More(conj(conj Late(conj Updated Prior))(conj _(conj Low(conj _(conj _ _)))))))))).
- intros x Hx;unfold Yn in Ht,Hx;rewrite Ht in Hx;injection Hx as<-;lia.
- exact(eq_trans Dom(f_equal(@memaddrs 64 HostMemory.HostMemory)Frame)).
- exact(eq_trans Byte(f_equal(@be 64 HostMemory.HostMemory)Frame)).
- intros a B N;exact(eq_trans(Write a B N)(f_equal(fun x=>memory x a)Frame)).
Qed.
End QZa.
Module Qcf0.
Import QbpP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qqb QyE QbW Qzv QU QQ QJ QN Qar Qau QG Qlr Qae Qa7 Qad Qcx.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import alignment.
Theorem YilX {F}(initial s t:state 64 F)hp buf ret bs cut ix ws pl X item:mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial(YhT true)s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->sourceBase<=w2n hp ->88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n buf ->w2n buf+64<=w2n hp -> (forall p k,YdI cut item p k ->YU buf 64 p k) ->aligned 3 buf ->Ya s(strlit "kb")buf ->Yhy s ws bs pl cut X item ->YbY s hp ws item ->FLOOKUP(globals s)(Yaf true)=Some(ValWord(Yq ix)) ->Yav ix=60 ->YaC s hp ix -> (forall b len,YV ix b len ->w2n bs<=w2n b/\ YU buf 64 b len) ->Yau(YV ix)item ->evaluate(YhT true,s)=(Some(panSem.Return ret),t) ->Yhy t ws bs pl cut X item/\ (forall top,Yn t top ->w2n hp<=w2n top).
Proof.
intros M Base Root H Al Limit Low L PL B T Clear Align K Data Cache Named Size Live Floor Gap Run.
set(Z:=fun(b:word 64)len=>(b=n2w 88/\len=w2n bs-88) \/YdI cut item b len).
assert(Valid:forall b n,Z b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp).
{ intros b n[(-> & ->)|(J&_)];[change(w2n(n2w 88:word 64))with 88;lia|].
destruct Cache as(_&_&_&_&Start&_&Str&R).
exact(YhH s hp _ _ _ _ R Start Str b n J). }
assert(Work:forall b n,Z b n ->YU b n buf 64).
{ intros b n[(-> & ->)|J];[left;change(w2n(n2w 88:word 64))with 88;lia|].
destruct(Clear b n J);[now right|now left]. }
assert(Index:YBc s hp buf Z).
{ exists ix;refine(conj Named(conj Size(conj Live _))).
intros b len c w[[(-> & ->)|(J&_)]|(-> & ->)]S.
- left;change(w2n(n2w 88:word 64))with 88;pose proof(proj1(Floor c w S));lia.
- exact(YCG _ _ Gap b len c w J S).
- exact(proj2(Floor c w S)). }
assert(Entry:YeLZ hp buf Z s)by(exists hp;exact(conj H(conj Al(conj(conj(N.le_refl _)Limit)Index)))).
destruct(YeLe initial(YhT true)s hp buf Z M Base Root Valid Work ltac:(lia)ltac:(lia)Align Low s t ret(reached_root _ _)K Entry Run)as(Final&Keep).
split.
2:{ intros top Ptr;destruct Final as(q&Q&_&Grow&_).
unfold Yn in Ptr,Q;rewrite Ptr in Q;injection Q as<-;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(Early:forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a).
{ intros a A E;apply(Keep(n2w 88)(w2n bs-88)a);[left;auto|unfold YA;change(w2n(n2w 88:word 64))with 88;lia]. }
destruct Data as(PW&Placed&Slot&Width&Older&Ready&Loc&High).
assert(Dz:Yhy s ws bs pl cut Z item).
{ refine(conj PW(conj Placed(conj Slot(conj Width(conj Older(conj Ready(conj Loc _))))))).
intros b len J;now right. }
destruct(Yh1B s t ws bs pl cut Z item L D Byte Keep Early Dz)as(_&New&S1&_&_&R1&_).
exact(conj PW(conj New(conj S1(conj Width(conj Older(conj R1(conj Loc High))))))).
Qed.
Lemma YilY {F}(s t:state 64 F)ws bs pl cut X item buf:88<=w2n pl ->w2n bs<=w2n buf ->(forall p k,YdI cut item p k ->YU buf 64 p k) ->Yhy s ws bs pl cut X item ->Yh1F buf s t ->Yhy t ws bs pl cut X item.
Proof.
intros L A B Data(Dom&Byte&Words).
pose proof Data as(_&_&_&_&_&_&_&High).
refine(YwM t ws bs pl cut(YdI cut item)X item _(fun b len J _=>High b len J)).
refine(Yh1B s t ws bs pl cut _ item L Dom Byte _ _(YwM s ws bs pl cut X(YdI cut item)item Data(fun b len J _=>J))).
- intros b len a J C;specialize(B b len J);apply Words;unfold YU in B;unfold YA in C;lia.
- intros a _ E;apply Words;left;lia.
Qed.
End Qcf0.
Module Qcf1.
Import QeJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaC QbpB QbOJ QbW Qat Q70 QbS QzB Qk3 QjQ QVA QaQ Qar Qau QzN QayG Qae Qa7.
Open Scope N_scope.
Import alignment.
Import QbpK QyE Qcem Qcel Qqb.
Definition YilZ {F}(cut:word 64)(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)st item(Y:word 64->N->Prop):=let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let both:=fun b len=>owns b len \/Y b len in FLOOKUP(globals s)(Yaf true)=Some(ValWord(Yq st)) /\Yav st=60/\ (forall h,Yn s h ->YaC s h st) /\ Yk9 pl bs cut item/\Yau(YV st)item/\ (forall p k,Y p k ->w2n arr+128<=w2n p/\YU tx 72 p k/\YU msg 176 p k/\YU buf 64 p k) /\ YdW s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first both(fun h ps rs zs=>(forall p k,Y p k ->YcI ps rs zs p k) /\ forall ix,FLOOKUP(globals s)(Yaf false)=Some(ValWord(Yq ix)) ->YaC s h ix ->Yau Y ix).
Definition Yila {F}(cut:word 64)(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)st item:=YilZ cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item(Yh0b cut st item).
Theorem Yilb {F}(cut:word 64)(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)X sources ws item:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in w2n msg+176<=w2n packet ->w2n bs<w2n arr+128 ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->YkK s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->YjC s bs tx buf arr ->Yh0u s msg ->Yhy s ws bs pl cut X item -> (forall p k,YdI cut item p k ->YLZ buf tx packet p k) ->Y2j cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item ->exists st,Yila cut s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item.
Proof.
intros owns Fit A B T(Base&_& (Pair&_) &_)Prot Warm(_&_&_&_&_&_&Loc&_)Band(Peer&Cache&Group).
set(High:=YdI cut item).
assert(Gap:forall h st,Yn s h ->FLOOKUP(globals s)(Yaf true)=Some(ValWord(Yq st)) ->YaC s h st ->w2n arr+128<=w2n(Yq st) ->Yau(YV st)item).
{ intros h st Ptr N Ready Low b len p k S J.
destruct(Loc p k J)as[(_&Stop)|Upper].
- pose proof(YQK s h st Ready b len S);right;lia.
- apply(proj1(Peer p k(conj J Upper))b len);right;exists h,st;auto. }
assert(Index:forall h ix,Yn s h ->FLOOKUP(globals s)(Yaf false)=Some(ValWord(Yq ix)) ->YaC s h ix ->Yau High ix).
{ intros h ix Ptr N Ready p k b len J I.
destruct(proj2(Peer p k J)h ix Ptr N Ready b len I);[now right|now left]. }
destruct Group as(Runtime&h&ps&rs&zs&os&fs&ix&H&D&Bl&Tr&G&Strong&Sep&Name&Width&Lo&R&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat& (_&st&Named&Size&Live&Cover) &Far) &Last).
destruct(Prot h os fs st H Bl Tr(fun q I=>proj1(proj1 G q I))Named Live)as(Low&Away&Buf).
destruct(Warm h st H Named Live)as(Msg&Rows).
pose proof Runtime as(_&_&_&_&_&_&_&Bt&Tf&Fm&_).
exists st;refine(conj Named(conj Size(conj _(conj Loc(conj(Gap h st H Named Live Low)(conj _ _)))))).
- intros hp P;unfold Yn in H,P;rewrite H in P;injection P as<-;exact Live.
- intros p k[J|J].
2:{ destruct(Yikx buf tx msg packet p k ltac:(lia)Fit(Band p k J))as(Tx&Message&Buffer&_).
split;[pose proof(proj1(Band p k J));lia|exact(conj Tx(conj Message Buffer))]. }
pose proof(YQK s h st Live p k J).
split;[lia|split;[exact(Away tx 72 p k(or_intror(or_introl(conj eq_refl eq_refl)))J)|]].
exact(conj(Msg p k J)(Buf buf 64 p k(conj eq_refl eq_refl)J)).
- split.
+assert(Ext:YZ s bs tx msg fence first(fun b n=>owns b n \/YV st b n)).
{ refine(Yf0N s bs tx msg fence first owns(YV st)Runtime _ _).
*intros hp old fresh warm P Block Tx W Group q I.
assert(hp=h)by(unfold Yn in H,P;rewrite H in P;now injection P);subst hp.
apply YCG;pose proof(proj1(proj1 Group q I))as Q.
apply in_app_or in I as[J|J];[|exact(Rows warm q W J Q)].
destruct(Prot h old fresh st H Block Tx(fun r L=>proj1(proj1 Group r(in_or_app _ _ _(or_introl L))))Named Live)as(_&Peers&_).
intros b len p k S;apply(Peers b len p k);right;right;exists q;auto.
*intros b len I;destruct Live as(BaseSt&_&Str&C);pose proof(YhH s h _ _ _ _ C BaseSt Str b len I).
split;[lia|split;[lia|intros hp P;unfold Yn in H,P;rewrite H in P;injection P as<-;lia]]. }
refine(YdZ s bs tx msg fence first _ _ _(Yrg s bs tx msg fence first _ High Ext Cache)).
intros b len[I|[I|I]];[left;now left|left;now right|now right].
+exists h,ps,rs,zs,os,fs,ix;do 17(split;[assumption|]).
split;[split;[exact Heat|split]|exact Last].
*intros p k[J|J];[exact(Cover p k J)|exact(Far p k J)].
*intros q N S p k b len[J|J]I;[|exact(Index h q H N S p k b len J I)].
pose proof(Pair h q st H N Named S Live b len p k I J);unfold YU in*;lia.
Qed.
End Qcf1.
