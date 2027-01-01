From Candidate Require Import ProofBatch0058 ProofBatch0108 ProofBatch0095 ProofBatch0096 ProofBatch0103 ProofBatch0100 ProofBatch0098 ProofBatch0097 ProofBatch0090 ProofBatch0067 ProofBatch0002 ProofBatch0023 ProofBatch0054 ProofBatch0066 ProofBatch0084 ProofBatch0022 ProofBatch0081 ProofBatch0006 ProofBatch0000 ProofBatch0007 ProofBatch0024 ProofBatch0013 ProofBatch0085 ProofBatch0099 ProofBatch0113 ProofBatch0092 ProofBatch0034 ProofBatch0073 ProofBatch0014 ProofBatch0021 ProofBatch0001 ProofBatch0032 ProofBatch0012 ProofBatch0055 ProofBatch0039 ProofBatch0043 ProofBatch0011 ProofBatch0003 ProofBatch0102 ProofBatch0047 ProofBatch0104 ProofBatch0080 ProofBatch0010 ProofBatch0076 ProofBatch0004 ProofBatch0056 ProofBatch0093 ProofBatch0026 ProofBatch0036 ProofBatch0078 ProofBatch0091 ProofBatch0109 ProofBatch0101 ProofBatch0053 ProofBatch0071 ProofBatch0018 ProofBatch0046 ProofBatch0062 ProofBatch0057 ProofBatch0065 ProofBatch0035 ProofBatch0077 ProofBatch0019 ProofBatch0063 ProofBatch0029 ProofBatch0110 ProofBatch0009 ProofBatch0044 ProofBatch0089 ProofBatch0083 ProofBatch0088 ProofBatch0040 ProofBatch0086 ProofBatch0072 ProofBatch0064 ProofBatch0025 ProofBatch0059 ProofBatch0045 ProofBatch0094 ProofBatch0082 ProofBatch0037 ProofBatch0111 ProofBatch0106 ProofBatch0107 ProofBatch0105 ProofBatch0079 ProofBatch0112 ProofBatch0070 ProofBatch0005 ProofBatch0074 ProofBatch0052 ProofBatch0068 ProofBatch0087 ProofBatch0060 ProofBatch0028 ProofBatch0051 ProofBatch0069 ProofBatch0038 ProofBatch0075 ProofBatch0061.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require HostMemory Ast.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Stdlib.Sorting Require Permutation.
Module Qc7z.
Import string.
Import mlstring.
Import lemmas.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import Qoa Qbwi QbWw Q9A Qbwj Qbno QbgH QEF Qbc8 QE5 QbmT Qbdr Qhh Qb1 Qaa QbJ QaG Qbu Q6B Qa2 Qih Qs7.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhXq(start s pre u t:S)ev rec bs pl rows n bo arr tx log buf address msg fence first lo kb:Yw9 start s bs tx msg fence first ->YXG bs tx msg fence first s ->Yya s msg ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YaE s ev rec ->YCU s pre ev rec ->YfN s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w u ->record_words pre u rec ->YaE t ev rec -> (forall q,w2n rec<=w2n q ->memory t q=memory u q) -> (forall q,88<=w2n q ->w2n q+8<=w2n bs ->memory t q=memory u q) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->Yya t msg.
Proof.
intros FullHead Read Clear Layout((A&C&_) &_)Up(((_&_&_) & ((_&Cache) &_) &_&_&Hi) &_)Keep((Et&Ct&_) &_)High Band World Good r p(e1&rec1&tail1& (A1&C1&Sp) &Edge)Loss.
pose proof FullHead as(((e&top&tail&root&stack& ((Act&Cur&_) &_) &N&Spill&_) &Full) &Chain).
pose proof Layout as(ws&item&labels&_&_&_&Loc&Prefix&_).
unfold YF in Act,A,Et;rewrite A in Act;injection Act as<-.
rewrite C in Cur;injection Cur as<-.
rewrite Et in A1;injection A1 as<-;rewrite Ct in C1;injection C1 as<-.
assert(Cs:YaC s ev rec tail)by exact(conj A(conj C Spill)).
pose proof(YqU s t ev rec _ _ Spill(proj1(Yra _ _ _ _ _ N)))as Trans.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
assert(AboveAll:Yp3 s t ev).
{ intros q I;rewrite High by lia;exact(Hi q I). }
assert(V:spill_chain t ev rec((ev,rec)::tail)).
{ apply Trans;intros q([(i&Small& ->)|Above] &_).
- rewrite High by(rewrite Yq by(pose proof(w2n_lt ev);lia);lia).
exact(eq_trans(Keep i ltac:(lia))(proj1(proj2 Up)i ltac:(lia))).
- exact(AboveAll q Above). }
pose proof(YmQ t ev rec _ V _ Sp)as Same;injection Same as<-.
destruct(Full ev rec tail Cs)as((_&_& (_&Tf&_) &_) &_).
destruct(YhFX start s t bs pl rows n bo arr tx log buf address msg fence first lo kb p World Layout FullHead Read Good Clear Loss)as[Change|[Diff|(_&No)]].
- refine(Ygya s u t ws item pl bs(proj1 Prefix) (proj1(Cache ws item kb Prefix))_ Change).
intros q Low Top;apply Band;[|exact Top].
pose proof(proj1 Prefix)as(_&_&_&_&Floor&_);unfold sourceBase in Floor;lia.
- destruct(YgXG root stack ev rec tail r p N Edge)as(prev&I&_).
destruct(Ymh _ _ _ _ _ N p prev I)as(Gap0&Fr0).
exact(YhFa s t ev p prev AboveAll Fr0 Gap0(Tf p prev I)Diff).
- apply(No r);exists ev,rec,tail;auto.
Qed.
End Qc7z.
Module Qc80.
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
Import Qbcp Qbcq QFf Qblw Qbm0 Qblx QFY QbcI Q9A Qas QZ QU Qap Q7k QaE QQ Qac QJ QY QN Qblz.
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
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Watched:=(creation_watched s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhXr post last ev rec ca o:mapped post ->YH ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->Watched ev rec post ->YgZO s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o -> (exists v,Live ev rec(ev+n2w 112)%w v/\(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yl v ev i=Yl post ev i) /\Yuw ev rec v last) \/YguW s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o.
Proof.
intros M Fr Gap Before After F Old(v&final&At&Key&L&High& (owns&R&Own) &Run&Exit).
pose proof(proj1(proj2(proj1(proj1 L))))as St.
assert(Self:gas_step v v ev)by(repeat split;intros;reflexivity).
destruct(YgZd ev v v final o(path_mapped _ _ _ _ M At)(proj1(proj1 St)) (reached_root _ _)Self(fun _ _=>eq_refl)F Run)as[(G&D&B&W)|(u&stop&Site&Move&Loc&Tail&End)].
- left;exists v.
destruct(YUd post v v ev rec Fr Gap High Self)as(Rec&Fields).
refine(conj L(conj Rec(conj Fields _))).
assert(Back:Yuw ev rec v final).
{ refine(YgXo ev rec Fr Gap v final G D B _ St).
intros a Away;apply W;intros i I;apply Away;cbn[Ykg List.In]in*;tauto. }
exact(YvR ev rec v final last Back(YHl ev rec final last Exit(proj1(proj1 Back)))).
- right;exists u,stop.
destruct(YgZR s bs pl rows n bo arr tx log buf address msg fence first lo ev rec v u Fr Gap Before After Move L)as(Lu&_&Hold).
destruct(YguV post v u ev rec Fr Gap High Move)as(Rec&Fields).
refine(conj(reached_trans _ _ _ _ _ _ At Site)(conj _(conj Lu(conj _(conj Rec(conj Fields(conj _(conj Tail(eq_trans Exit End))))))))).
+unfold Ya;rewrite Loc by(left;reflexivity);exact Key.
+exact(creation_watch_gas s bs pl rows n bo arr tx log buf address msg fence first lo v u ev rec Fr Gap(YguO s bs pl rows n bo arr tx log buf address msg fence first lo post v ev rec Fr Gap Old L High)Lu Move).
+exists owns;exact(conj(Hold owns R)Own).
Qed.
End Loss.
End Qc80.
Module Qc81.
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
Import Qhr QbfW Qbcp Qbcy QbdC QbcY Qbcq QWa QbcU QbdG QBv QbdH Qbdm QXZ QbcX QbcT Qbdo QSI Qc7w Qc7x Qbdq Qbwi QbcP QbcI QbWw Qc7y Qc7z QmB Q9A QbdE Qbgd Qbgj QbgN QbgI Qbgl QbgH Qdl QEF QbmS Qbc7 QE5 QbmU QbmT Qas QZ QT Qag Qaw Qwr Qan QaF Qaa FrameIterationWork QbQ Qap QaG Qah QaE QbFL QcB QaM QQ Qba Qac Qai QJ Qab Q6B QY QN QG.
Import Qbm1 QbmF Qblw Qbm0 Qc80 Qblz.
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
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ready:=(YgiS bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Launch:=(Yfn bs tx msg fence first).
Definition YhXs:=Ygv2 s bs pl rows n bo arr tx log buf address msg fence first lo.
Theorem YhXt(base y d h t:S)rp p r second input ctxt s0 k sys lower kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yw9 start s bs tx msg fence first ->YXG bs tx msg fence first s ->Yya s msg ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->Ygn base bs pl rows n bo arr tx log buf address msg fence first lo y ->Yzf y rp p ->YLG y p msg ->reached YR s Yz d ->Yj d=Yj s ->reached Yz d(creation_body second)h ->Yj h=Yj s ->evaluate(creation_body second,h)=(r,t) -> ((exists v,r=Some(panSem.Return v) /\Yj y=Yj t) \/ (exists ex w q,r=Some(Exception(strlit "EvmErr")ex) /\Yj w=Yj t/\ FLOOKUP(locals w)(strlit "err")=Some ex/\evaluate(Yxl,w)=(None,q) /\Yj y=Yj q)) ->Launch h ->YgjI bs pl rows n bo arr tx log buf address msg fence first lo s h t second r ->YhXs h t second r.
Proof.
intros D start main Sys Iter U P Time Floor Order Before After Layout Full Saved Clean Packet Head Edge Damage Site Frame Via E Run End Good.
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Iter Site)Via)as Handler.
intros(pre&u&ls&rt&mid&o&Exec&Eq&Origin&Entry&At&Out&Setup&Body&Flow&Get).
pose proof Setup as(ev&rec&Fr&Gap&Stack&PreStack&Slot&_&Quiet&_& (Current&_) &_& (tail&root&stack&_&_&hp&_&_&_&_&_&Up&_) &LivePre&Early&Resume&Commit&_).
pose proof(proj1(proj1 PreStack))as Act.
destruct(Get ev Act)as(x&ls' &rt' &z&val&last&addr&Caller&Xsite&Clear&Xentry&Visit&A& (Key&pm&Ptr&MsgAt) &Read&Post&Tail&Exit).
assert(OriginKey:Ycp bs tx msg fence first s addr).
{ pose proof(Yox bs tx msg fence first h s(eq_sym E)Good)as Initial.
destruct(proj1 Initial ev(proj1(proj1 Stack)))as(pm0&addr0&P0&A0&K0&_).
destruct Current as(pm1&addr1&P1&_&A1&B1&_).
unfold Yl in P0,A0,P1,A1,Slot,Ptr,MsgAt,B1.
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
pose proof(YguU s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec pre _ x ls' z val addr D Sys(reached_trans _ _ _ _ _ _ Handler At)U P Time Floor Order Before After Layout Fr Gap Stack Eq LivePre Clear Visit A Key Read)as Slots.
destruct(YgjV s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec pre _ x ls' z val addr D Sys(reached_trans _ _ _ _ _ _ Handler At)U P Time Floor Order Before After Layout Fr Gap Stack Eq LivePre Clear Visit A Key Read)as(L&Record&Fields&Zero&Preserve&Transfer).
assert(AllSlots:forall i,(i=168 \/i=176) \/i=88 \/i=16 \/i=232 ->Yl(set_var(strlit "sender")val(set_locals(locals x)z))ev i=Yl pre ev i).
{ intros i[old|[logslot|roomslot]];[apply Fields;tauto|apply Fields;tauto|apply Slots;assumption]. }
assert(Rpre:forall i,i<=96 ->Yl(set_var(strlit "sender")val(set_locals(locals x)z))rec i=Yl pre rec i).
{ intros i I;apply Record;rewrite Yq by(pose proof(w2n_lt ev);lia);lia. }
pose proof(Resume _ L Rpre(fun i I=>Fields i(or_introl I)))as Go.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Handler))as Mh.
pose proof(path_mapped _ _ _ _ Mh At)as Me.
pose proof(path_mapped _ _ _ _ Me Post)as Mp.
pose proof(proj1(proj2(proj1(proj1 L))))as St.
pose proof(YguK s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec pre _ x ls' z val addr D Sys(reached_trans _ _ _ _ _ _ Handler At)U P Time Floor Order Before After Layout Fr Gap Stack Eq LivePre Clear Visit A Key Read Quiet)as WatchPost.
split;[exact WatchPost|].
assert(NoRefund:forall a,Live ev rec(ev+n2w 112)%w a ->record_words pre a rec ->Yuw ev rec a last ->False).
{ intros a La Ra Reject.
refine(YhXn base h t y u _ mid a last second ev rec r bs pl rows n bo arr tx log buf address msg fence first lo rp p Head Edge Damage Mh Run End Me Fr Gap Out Exit(proj1(proj2(proj1(proj1 La)))) (YhXm start s pre a ev rec bs pl rows n bo arr tx log buf address msg fence first lo kb Full Saved Clean Layout Stack Up La Ra)_ Reject).
destruct Layout as(ws&item&labels&_&_&_&_&Prefix&_).
pose proof(proj1 Prefix)as(_&_&_&_&_&Name&_).
pose proof La as((_& ((_&Cache) &_) &_) &_).
pose proof(proj1(Cache ws item kb Prefix))as(_&_&_&_&_&NameA&_).
now rewrite(f_equal globals E:globals h=globals s),NameA,Name. }
destruct(Ygaf _ _ ev rec o Mp Fr Gap St Flow Tail)as[Reject|Warm].
{ exfalso;exact(NoRefund _ L Rpre Reject). }
assert(Cap:Yl x ev 216=panSem.Word(n2w 0)).
{ refine(YgcJ _ _ _(proj1 Me)_ _ Caller).
- unfold YF;rewrite<-(f_equal globals Eq:globals pre=globals(set_locals ls(dec_clock u)));exact Act.
- unfold empty_word;rewrite<-(f_equal globals Eq:globals pre=globals(set_locals ls(dec_clock u)));exact(proj1(proj2(proj2(proj1 PreStack)))). }
refine(conj(conj L(conj Record(conj Go(conj Warm(conj AllSlots(eq_trans Zero Cap))))))_).
destruct(Ygae h u x z second ls rt val Mh Origin Entry Caller)as(prior&ca&Cut&Hp&Room&Limit&LocalKey).
pose proof(Early prior Cut)as BeforeAlloc.
destruct(proj2(proj2 BeforeAlloc))as(q&fp&sp& (Q&_) &_&Bound&_&_&_&Align&_).
pose proof(Ydo prior ca q Hp Q)as Equal;subst q.
exists prior,ca;refine(conj Cut(conj BeforeAlloc(conj Hp(conj Align(conj(Room Bound)(conj Limit(conj LocalKey(conj Clear _)))))))).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yaa _ _ _ D);reflexivity. }
pose proof(YG8 start _ Yz M0 Base ltac:(vm_compute;reflexivity) (reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Iter Site)))as Scratch.
pose proof(proj1(proj1(proj2(proj2(proj1 BeforeAlloc)))))as PriorHandle.
destruct BeforeAlloc as((_& (_&aa&ak&Link) & ((_&Handle&_) &_) &_) &_).
assert(ScratchH:Yb5 h YcZ YcY YG).
{ unfold Yb5;rewrite(f_equal globals E:globals h=globals s),<-(f_equal globals Frame:globals d=globals s);exact Scratch. }
pose proof(proj1(proj1(proj2(proj2(proj1 LivePre)))))as PreHandle.
destruct(YgcD h u prior pre ca second bs pl rows n bo arr tx log builder msg fence first Mh ScratchH Origin Cut Exec Hp(Room Bound)Floor PriorHandle PreHandle)as(owns&R&Own).
destruct(Preserve owns R)as(more&Rp&Ext).
destruct(YgcH h u prior pre ca second bs pl rows n bo arr tx log builder msg fence first ev aa ak Mh ScratchH Origin Cut Exec Hp(Room Bound)Fr Floor Link Handle)as(Allocated&Safe).
refine(conj Allocated(conj(Transfer ca Safe)_)).
pose proof(YgZP s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ Handler(reached_trans _ _ _ _ _ _ At Post))U P Time Floor Order Before After Layout Mp Fr Gap Stack Align Flow(YgZ1 s bs pl rows n bo arr tx log buf address msg fence first lo _ last ev rec ca o Mp Fr Gap Stack Before After LocalKey(Transfer ca Safe)L Flow(ex_intro _ more(conj Rp(Ext ca 24 Own)))Warm))as Alive.
split;[exact Alive|].
destruct(YhXr s bs pl rows n bo arr tx log buf address msg fence first lo _ last ev rec ca o Mp Fr Gap Before After Flow WatchPost Alive)as[(v&Lv&Rec&Handles&Reject)|Done].
2:{ enough(ExitCase:exists hit,Yguf s bs pl rows n bo arr tx log buf address msg fence first lo(set_var(strlit "sender")val(set_locals(locals x)z))last ev rec ca o hit).
{ destruct ExitCase as([] &Case);[|exact Case].
destruct Case as(q&after&stop&who&Edit&Lq&RecQ&_&_&_&StA&Hi&_&_&_&_&Next&RunA&Last).
pose proof(YhXp s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec _ q after who D(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Iter Site)) (reached_trans _ _ _ _ _ _ Via(reached_trans _ _ _ _ _ _ At Post))Order Before After Layout Fr Gap Mp Lq Edit)as Band.
assert(World:FLOOKUP(globals after)(strlit "ws")=FLOOKUP(globals h)(strlit "ws")).
{ exact(proj2(Yaf _ _(proj1 ws_pointer_after_init) (creation_body second)h _ after(proj1 Mh)ltac:(destruct second;reflexivity) (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Post Next)))). }
assert(OldQ:record_words pre q rec).
{ intros i I;refine(eq_trans _(Rpre i I));apply RecQ;rewrite Yq by(pose proof(w2n_lt ev);lia);lia. }
pose proof(YhXq start s pre q after ev rec bs pl rows n bo arr tx log buf address msg fence first lo kb Full Saved Clean Layout Stack Up Lq OldQ StA Hi Band(eq_trans World(f_equal(fun g=>FLOOKUP g(strlit "ws"))(f_equal globals E:globals h=globals s)))Packet)as SafeA.
pose proof(YggX after stop ev rec o(path_mapped _ _ _ _ Mp Next)Fr Gap StA Flow RunA)as Refund.
exfalso;exact(YhXn base h t y u _ mid after last second ev rec r bs pl rows n bo arr tx log buf address msg fence first lo rp p Head Edge Damage Mh Run End Me Fr Gap Out Exit StA SafeA World(YvR ev rec after stop last Refund(YHl ev rec stop last Last(proj1(proj1 Refund))))). }
refine(Ygug s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec _ last _ ca o D Sys(reached_trans _ _ _ _ _ _ Iter Site) (reached_trans _ _ _ _ _ _ Via(reached_trans _ _ _ _ _ _ At Post))U P Time Floor Order Before After Layout Mp Fr Gap Stack _).
refine(Ygud s bs pl rows n bo arr tx log buf address msg fence first lo x z last ls' rt' val addr ev rec ca o(proj1(path_mapped _ _ _ _ Me Xsite))Xentry A OriginKey Mp Fr Gap Before After Flow _).
refine(Ygub s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ Handler(reached_trans _ _ _ _ _ _ At Post))U P Time Floor Before After Layout Mp Fr Gap Stack Align _).
exact(YguZ s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ Handler(reached_trans _ _ _ _ _ _ At Post))U P Time Floor Order Before After Layout Mp Fr Gap Stack Align Flow Done). }
exfalso;refine(NoRefund v Lv _ Reject).
intros i I;refine(eq_trans _(Rpre i I));apply Rec;rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
Qed.
Theorem YhXu(base y origin:S)rp p input ctxt s0 k sys lower kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yw9 start s bs tx msg fence first ->YXG bs tx msg fence first s ->Yya s msg ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->Ygn base bs pl rows n bo arr tx log buf address msg fence first lo y ->Yzf y rp p ->YLG y p msg ->Launch s ->YzT(s)y(fun op h t r=>(Yzf t rp p/\YLG t p msg/\Y0S h t pl bs msg rp p/\ FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\YhFW origin t pl bs p) /\((op=240/\YgjI bs pl rows n bo arr tx log buf address msg fence first lo s h t false r) \/ (op=245/\YgjI bs pl rows n bo arr tx log buf address msg fence first lo s h t true r))) ->YzT(s)y(fun op h t r=>(Yzf t rp p/\YLG t p msg/\Y0S h t pl bs msg rp p/\ FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\YhFW origin t pl bs p) /\((op=240/\YhXs h t false r) \/ (op=245/\YhXs h t true r))).
Proof.
intros D start main Sys Iter U P Time Floor Order Before After Layout Full Saved Clean Packet Head Edge Damage Old(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run& (Facts&Ops) &End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj(conj Facts _)End))))))))).
pose proof(Yox bs tx msg fence first s h E Old)as Good.
destruct Ops as[(Op&Sender)|(Op&Sender)];rewrite Op in Path,Run.
- left;split;[exact Op|].
exact(YhXt base y _ h t rp p r false input ctxt s0 k sys lower kb D Sys Iter U P Time Floor Order Before After Layout Full Saved Clean Packet Head Edge Damage Site eq_refl Path E Run End Good Sender).
- right;split;[exact Op|].
exact(YhXt base y _ h t rp p r true input ctxt s0 k sys lower kb D Sys Iter U P Time Floor Order Before After Layout Full Saved Clean Packet Head Edge Damage Site eq_refl Path E Run End Good Sender).
Qed.
End Loss.
End Qc81.
Module Qc82.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import Qoa Qbl4 Qbwi QbWw Qbwj Qbno QbgH QZ Qbc8 QE5 QbmT Qhh Qb1 QbJ QaG Qbu Q6B Qa2 Qih Qs7.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhXv(start s t:S)ev rec bs pl rows n bo arr tx log buf address msg fence first lo kb:Yw9 start s bs tx msg fence first ->YXG bs tx msg fence first s ->Yya s msg ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YaE s ev rec ->YaE t ev rec -> (forall i,i<64 ->(rec+n2w i)%w<>(rec+n2w 32)%w ->Yl t rec i=Yl s rec i) ->Yp3 s t ev ->Ygso s t bs pl rows n bo arr tx log buf address msg fence first lo kb ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->Yya t msg.
Proof.
intros FullHead Read Clear Layout((A&C&_) &_) ((Et&Ct&_) &_)Keep AboveAll Step World Good r p(e1&rec1&tail1& (A1&C1&Sp) &Edge)Loss.
pose proof FullHead as(((e&top&tail&root&stack& ((Act&Cur&_) &_) &N&Spill&_) &Full) &Chain).
pose proof Layout as(ws&item&labels&_&_&Placed&Loc&Prefix&Sep&Rows).
unfold YF in Act,A,Et;rewrite A in Act;injection Act as<-.
rewrite C in Cur;injection Cur as<-.
rewrite Et in A1;injection A1 as<-;rewrite Ct in C1;injection C1 as<-.
assert(Cs:YaC s ev rec tail)by exact(conj A(conj C Spill)).
pose proof(YqU s t ev rec _ _ Spill(proj1(Yra _ _ _ _ _ N)))as Trans.
assert(V:spill_chain t ev rec((ev,rec)::tail)).
{ apply Trans;intros q([(i&Small& ->)|Above] &Away).
- exact(Keep i ltac:(lia)Away).
- exact(AboveAll q Above). }
pose proof(YmQ t ev rec _ V _ Sp)as Same;injection Same as<-.
destruct(Full ev rec tail Cs)as((_&_& (_&Tf&_) &_) &_).
destruct(YhFX start s t bs pl rows n bo arr tx log buf address msg fence first lo kb p World Layout FullHead Read Good Clear Loss)as[Change|[Diff|(_&No)]].
- destruct(Step ws item labels Placed Sep Rows Prefix)as(_&End).
exact(Ygya s t t ws item pl bs(proj1 Prefix) (proj1 End) (fun _ _ _=>eq_refl)Change).
- destruct(YgXG root stack ev rec tail r p N Edge)as(prev&I&_).
destruct(Ymh _ _ _ _ _ N p prev I)as(Gap0&Fr0).
exact(YhFa s t ev p prev AboveAll Fr0 Gap0(Tf p prev I)Diff).
- apply(No r);exists ev,rec,tail;auto.
Qed.
End Qc82.
Module Qc83.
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
Import QXZ QbmK QbmF Qc82 Qbwi QbcP QbWw QbgH QbmS Qbc7 QE5 QbmU QbmT Qas QT Qan QaF FrameIterationWork QbS Qah QaE QQ Qba Qac Qai QJ QaU Q6B QY QN QG Qaz.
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
Local Abbreviation Lost:=(Ygv2 s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhXw(y origin:S)rp p input ctxt s0 k sys lower kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YE bs)+64<=w2n log ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yw9 start s bs tx msg fence first ->YXG bs tx msg fence first s ->Yya s msg ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->YzT(s)y(fun op h t r=>(Yzf t rp p/\YLG t p msg/\Y0S h t pl bs msg rp p/\ FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\YhFW origin t pl bs p) /\((op=240/\Lost h t false r) \/ (op=245/\Lost h t true r))) ->YzT(s)y(fun op h t r=>(exists v,r=Some(panSem.Return v)) /\(Yzf t rp p/\YLG t p msg/\Y0S h t pl bs msg rp p/\ FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\YhFW origin t pl bs p) /\((op=240/\Lost h t false r) \/ (op=245/\Lost h t true r))).
Proof.
intros D start main Sys Iter U P Time Floor Order Before After KeyGap Layout Full Saved Clean Packet(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run& (Facts&Ops) &End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj(conj _(conj Facts Ops))End))))))))).
destruct End as[(v&R&_)|(ex&z&u&Err&_)];[now exists v|].
exfalso.
pose proof(reached_trans _ _ _ _ _ _ Iter Site)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Dispatch Path))as Handler.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Handler)as Mh.
destruct Facts as(Edge&Loss&_&World&_).
assert(Reject:forall second,reached Yz(Ybp(YaZ s)pc)(creation_body second)h ->Lost h t second r ->False).
{ intros second Via L.
destruct(YgvC input ctxt s0 k sys _ s h t second r lower kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Via U P Time(N.le_trans _ _ _ Time(YaP _ _ _ _ Dispatch))Layout eq_refl Mh Floor Order KeyGap After L(ex_intro _ ex Err))as(ev&rec&Orig&Now&Keep&High&_&Step).
exact(YhXv start s t ev rec bs pl rows n bo arr tx log buf address msg fence first lo kb Full Saved Clean Layout Orig Now(fun i I _=>Keep i ltac:(lia))High Step(eq_trans World(f_equal(fun g=>FLOOKUP g(strlit "ws"))(f_equal globals E:globals h=globals s)))Packet rp p Edge Loss). }
destruct Ops as[(Op&L)|(Op&L)];rewrite Op in Path.
- exact(Reject false Path L).
- exact(Reject true Path L).
Qed.
End Loss.
End Qc83.
Module Qc84.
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
Import Qhr QCi QXZ Qbnz Qvv QGk QbmF Qbg3 QGl Qbx8 QbxA Qbg2 Qzv QbWw Qbgn QbgV QbgU QbgH Qdl QbZ Qbmo QE5 QbmT QeA Qas QZ QT Qag Qan Qc8 QaF Qaa QbQ Qbk QaG Qah QaE QQ Qba Qac Qai QJ QaU Qab Qaj Q6B QY QN QG Qaz Qae Qbb Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhXx input ctxt s0 k sys d(s h t:S)second r lower kb bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let boot:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in reached QG.entry_call boot main sys ->reached main sys Yz d ->reached Yz d(creation_body second)h ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->lower<=clock(snd(evaluate(main,sys))) ->lower<=clock(snd(evaluate(Yz,d))) ->storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yj d=Yj s ->mapped h ->w2n YG<=w2n bs ->Yaj bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Ygv2 s bs pl rows n bo arr tx log buf address msg fence first lo h t second r -> (exists x,r=Some(panSem.Return x)) ->Yw9 boot s bs tx msg fence first ->YXG bs tx msg fence first s ->Yya s msg ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->Yya t msg.
Proof.
intros D boot main builder Sys Dispatch Via U P Clock Time Layout Eq M Floor SK HighGap After Loss Ret Full Read Clear Packet World.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
destruct(YhGD input ctxt s0 k sys d s h t second r lower kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Via U P Clock Time Layout Eq M Floor SK HighGap After Loss Ret)as(a&z&last&ev&rec&ca&sender&sp&m&v&Reach&Eval&Back&Mz&Fr&Sep&Room&Cap&Empty&Ez&Cz&Ptr&Cm&Kind&Sc&Sp&Off&Size&Ca&From&Target&Tbl&Sender&K&High&Orig&ActiveA&RoomA&Saved&Above&Commit&LayoutZ).
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(Yghf Yz d z last m ca ev rec sp v Mz Cm Kind Sc Sp Off Size Ca Ez Cz Reach Eval)as(op&opened&child&cr&entry&final&out&Path&E&Msg&Tag&Open&At&_&G&Act&C&_&Record&SavedMark&_&Output&_&Other&Call&End).
pose proof(YWY input ctxt s0 k lower _ d z D U P Site Reach Time)as Arena.
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yj op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YVu op opened entry m ca ev rec child cr Mop ltac:(change(YZ(Yj op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Empty)Fr ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)Bound BeforeEv ltac:(unfold Yl;rewrite Me;exact Target)Msg Tag Open G C Other)as(Fc&Bottom&Gap&Cut&Link&To&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yn in Hp;rewrite Ge in Hp.
destruct(YO4 bs pl rows n bo arr tx log buf msg fence first z op ca E Tbl K)as(Tp&Kp).
pose proof(YVt op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop(eq_trans(YbH _ _ _ _ At)(eq_sym(YbH _ _ _ _ Path))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J).
rewrite Ge in J.
assert(Sw:You z entry bs tx msg fence first).
{ destruct Switch as(Preserve&Fields&Links).
split.
- intros owns Rt;exact(Preserve owns(Ya0 z op bs tx msg fence first E owns Rt)).
- split;[|exact Links].
intros i I;rewrite(Fields i I);unfold Yl;now rewrite Me. }
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J,(dispatch_journal input ctxt s0 k d _ z _ D Site Reach(proj1 journal_globals_fixed)).
rewrite(f_equal globals Eq:globals d=globals s).
destruct Layout as(ws&item&L&_&_&_&_&_&_&Seed).
destruct Seed as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
destruct Dir as(_&_&_&_&_&_&J0&_);exact J0. }
assert(Sent:Yl entry m 16=panSem.Word sender).
{ unfold Yl;rewrite Upper by(rewrite Yq by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:Ycp bs tx msg fence first entry sender).
{ exact(YgB z entry _ _ _ _ _ sender(proj1 Sw)Sender). }
assert(Start:Yz1 entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj Journal(conj Sent(conj To(conj SenderEntry(or_intror Ke)))))). }
destruct(Ygit input ctxt s0 k lower entry final child cr m out D U P TimeE(reached_trans _ _ _ _ _ _ Site At)Act C Fc Bottom Gap Link Start Call)as(Active&Continuation&Watch&Extra&ChildMsg).
pose proof(eq_trans(f_equal(@Yx _)Back:Yx t=Yx last)End)as Exit.
pose proof(f_equal fst Exit:memory t=memory final)as Memory.
assert(AboveChild:forall a,w2n m<=w2n a ->memory t a=memory z a).
{ intros q I;rewrite Memory,Watch;[exact(Upper q I)|].
split;[right;lia|].
intro Same;subst q;rewrite Yq in I by lia;lia. }
assert(Live:Yju t cr ev rec(n2w 2)m).
{ assert(Q:forall i,i<64 ->i<>32 ->Yl t cr i=Yl entry cr i).
{ intros i Small Diff;unfold Yl;rewrite Memory;apply Watch.
split;[left;exists i;auto|].
intro Bad;apply(f_equal(@w2n 64))in Bad;rewrite !Yq in Bad by(pose proof(w2n_lt child);lia);lia. }
pose proof(Q 0 ltac:(lia)ltac:(lia))as Base;unfold Yl in Base;rewrite !(proj1 WORD_ADD_0)in Base.
unfold Yju;rewrite Base,!Q by lia;exact Record. }
refine(YhGF boot s a z t ev rec child cr m bs pl rows n bo arr tx log buf address msg fence first lo kb Full Read Clear Layout Orig Saved Above Commit _ _ _ Live LayoutZ _ World Packet).
- intros q I;rewrite AboveChild by lia;apply High;lia.
- unfold YF;rewrite(f_equal snd Exit:globals t=globals final);exact Active.
- rewrite(f_equal snd Exit:globals t=globals final);exact Continuation.
- intros ws item Cache Work PL Top.
destruct Cache as(hp0&_&_&_&Low&Name&_).
assert(M0:mapped boot)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(EntryName:FLOOKUP(globals entry)(strlit "ws")=Some(ValWord ws)).
{ rewrite(proj2(Yaf _ _(proj1 ws_pointer_after_init)Yz d _ _(proj1(path_mapped _ _ _ _ M0 Site))eq_refl At)).
rewrite(f_equal globals Eq:globals d=globals s);exact Name. }
assert(Initial:YsE z entry ws bs).
{ intros q I Jq;apply Lower.
pose proof(proj1 Tbl)as(hp1&old&fresh&warm&_&_&Lim&BT&TF&FM&MF&FH&_).
change(w2n hp1<=scratchStart)in Lim;lia. }
pose proof(creation_child_band z bs pl rows n bo arr tx log builder msg fence first ws sys input ctxt s0 k lower entry final child cr m sender ca out D U P Sys(reached_trans _ _ _ _ _ _ Dispatch At)ltac:(unfold sourceBase in Low;lia)Top Work(proj1 Work)EntryName Initial Call TimeE(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Floor)Act C Fc Bottom Gap Link Order Fresh(conj Te Sw)Journal Sent To SenderEntry Ke)as(_&Band).
intros q I H;rewrite Memory;exact(Band q I H).
Qed.
End Qc84.
Module Qc85.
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
Import QXZ Qc84 QbmF Qc82 Qbwi QbcP QbWw QbgH QbmS Qbc7 QE5 QbmU QbmT Qas QT Qan QaF FrameIterationWork QbS Qah QaE QQ Qba Qac Qai QJ QaU Q6B QY QN QG Qaz.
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
Local Abbreviation Lost:=(Ygv2 s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhXy(y origin:S)rp p input ctxt s0 k sys lower kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YE bs)+64<=w2n log ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yw9 start s bs tx msg fence first ->YXG bs tx msg fence first s ->Yya s msg ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->YzT(s)y(fun op h t r=>(exists v,r=Some(panSem.Return v)) /\(Yzf t rp p/\YLG t p msg/\Y0S h t pl bs msg rp p/\ FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\YhFW origin t pl bs p) /\((op=240/\Lost h t false r) \/ (op=245/\Lost h t true r))) ->False.
Proof.
intros D start main Sys Iter U P Time Floor Order Before After KeyGap Layout Full Saved Clean Packet(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run& (Returned&Facts&Ops) &End).
pose proof(reached_trans _ _ _ _ _ _ Iter Site)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Dispatch Path))as Handler.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Handler)as Mh.
destruct Facts as(Edge&Loss&_&World&_).
assert(Reject:forall second,reached Yz(Ybp(YaZ s)pc)(creation_body second)h ->Lost h t second r ->False).
{ intros second Via L.
exact(YhXx input ctxt s0 k sys _ s h t second r lower kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Via U P Time(N.le_trans _ _ _ Time(YaP _ _ _ _ Dispatch))Layout eq_refl Mh Floor Order KeyGap After L Returned Full Saved Clean Packet(eq_trans World(f_equal(fun g=>FLOOKUP g(strlit "ws"))(f_equal globals E:globals h=globals s)))rp p Edge Loss). }
destruct Ops as[(Op&L)|(Op&L)];rewrite Op in Path.
- exact(Reject false Path L).
- exact(Reject true Path L).
Qed.
End Loss.
End Qc85.
Module Qc86.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbcU QBv QXZ Qbwi QbcP Qbgd QbgN QbgI QbgH QbmS Qbc7 QE5 QbmU QbmT Qbwm QLV Qkq QaF FrameIterationWork QbQ QaG QQ Qbc Qac QJ Qab Qaj Q6B QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import lemmas.
Section Loss.
Context(start s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation Ready:=(YgiS bs pl rows n bo arr tx log buf address msg fence first lo).
Hypotheses(Full:Yw9 start s bs tx msg fence first) (Read:YXG bs tx msg fence first s) (Clear:Yya s msg) (Layout:storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb).
Lemma YhXz h pre second:Ready s h pre second ->forall t,Yj t=Yj pre ->Yya t msg.
Proof.
intros(ev&rec&_&_&St&Stack&_&_&Ok&_&_&_& (tail&root&stack&_&_&hp&_&_&_&_&_&Up&_) &_)t F.
exact(YhFf start s pre t ev rec bs pl rows n bo arr tx log buf address msg fence first lo kb Full Read Clear Layout St Stack Up Ok(eq_sym(f_equal(@Yx _)F)) (f_equal memaddrs F) (f_equal be F)).
Qed.
Lemma YhY0(h t:S)second r rp p:mapped h ->Yzf t rp p ->YLG t p msg ->YgjC bs pl rows n bo arr tx log buf address msg fence first lo s h t second r ->YgjI bs pl rows n bo arr tx log buf address msg fence first lo s h t second r.
Proof.
intros M Edge Bad(pre&u&ls&rt&mid&Exec&_&Path&Entry&Site&Out&Setup).
set(en:=set_locals ls(dec_clock u))in*.
destruct(YBE _ _ _ _ _ Path)as(z&E&Eq).
change(evaluate(creation_prefix second,h)=(None,z))in E;rewrite Exec in E;injection E as<-.
change(Yj pre=Yj en)in Eq.
pose proof Setup as(ev&rec&Fr&_&_& ((Ev&_&Emp&_) &_) &_&_&_&Good&_&_& (tail&root&stack&_&_&hp&_&_&Room&Cap&_) &_).
pose proof(path_mapped _ _ _ _ M Site)as Me.
pose proof(Yox bs tx msg fence first pre en(eq_sym Eq)Good)as Le.
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:empty_word en)by(unfold empty_word;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(Yby,en)=(o,mid) /\ ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\ (forall ex,o=Some(Exception(strlit "EvmErr")ex) ->Yj t=Yj mid))as(o&Body&Flow&Throw).
{ destruct(YgYZ en mid o Me Flow Body)as[(Back&ex&Fail)|Run].
- exfalso;pose proof(eq_trans Eq(eq_sym(eq_trans(Throw ex Fail)Back)))as F.
pose proof(YhXz h pre second Setup)as Clean.
exact(Clean t(eq_sym F)rp p Edge Bad).
- exists pre,u,ls,rt,mid,o.
refine(conj Exec(conj Eq(conj Path(conj Entry(conj Site(conj Out(conj Setup(conj Body(conj Flow _))))))))).
intros other Act;assert(other=ev)by(unfold YF in Act,Ev;rewrite Ev in Act;now injection Act).
subst other;exact(YgjH en mid ev msg bs tx fence first o Me Fr A B(proj1 Le ev A)ltac:(lia)Flow Run). }
destruct Out as[(ex& -> &Body&Back)|(v&w&Body&_)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.
Lemma YhY1 d h t second r rp p:YgiT bs pl rows n bo arr tx log buf address msg fence first lo s ->reached YR s Yz d ->Yj d=Yj s ->reached Yz d(creation_body second)h ->Yj h=Yj s ->mapped h ->creation_trace h t second r ->Yzf t rp p ->YLG t p msg ->YgjI bs pl rows n bo arr tx log buf address msg fence first lo s h t second r.
Proof.
intros Setup Site Frame Hit E M[(ex&Early)|(pre&u&ls&rt&mid&Exec&Data&Origin&Enter&Root&Outcome)]Edge Loss.
- exfalso;exact(YhXz h t second(Setup _ second _ _ _ Site Frame Hit E Early eq_refl)t eq_refl rp p Edge Loss).
- apply(YhY0 h t second r rp p M Edge Loss).
exists pre,u,ls,rt,mid.
exact(conj Exec(conj Data(conj Origin(conj Enter(conj Root(conj Outcome(Setup _ second _ _ _ Site Frame Hit E Exec Logic.I))))))).
Qed.
Lemma YhY2(origin y:S)rp p:mapped s ->YgiT bs pl rows n bo arr tx log buf address msg fence first lo s ->YzT(s)y(fun op h t r=>(Yzf t rp p/\YLG t p msg/\Y0S h t pl bs msg rp p/\ FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\YhFW origin t pl bs p) /\(op=240 \/op=245)) ->YzT(s)y(fun op h t r=>(Yzf t rp p/\YLG t p msg/\Y0S h t pl bs msg rp p/\ FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\YhFW origin t pl bs p) /\((op=240/\YgjI bs pl rows n bo arr tx log buf address msg fence first lo s h t false r) \/ (op=245/\YgjI bs pl rows n bo arr tx log buf address msg fence first lo s h t true r))).
Proof.
intros M Setup(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run& (Facts&Ops) &End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj(conj Facts _)End))))))))).
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite E;exact M).
assert(Flow:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct End as[(v&Eq&_)|(ex&z&q&Eq&_)];[left;now exists v|right;now exists ex]. }
destruct Facts as(Edge&Loss&_).
destruct Ops as[Op|Op];rewrite Op in Path,Run.
- left;split;[exact Op|].
exact(YhY1 _ h t false r rp p Setup Site eq_refl Path E Mh(YRt h t false r Mh Flow Run)Edge Loss).
- right;split;[exact Op|].
exact(YhY1 _ h t true r rp p Setup Site eq_refl Path E Mh(YRt h t true r Mh Flow Run)Edge Loss).
Qed.
End Loss.
End Qc86.
Module Qc87.
Import QnM.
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
Import QbmR Qc7K Qbh0 QbcD Qbgz Qc7I QbWw QA1 Qup QE5 QZ Qcs FrameIterationWork Qa3 QaE Qbp QaP QQ QJ QN.
Import Qc7O QbP Qc7Q QU QPW Qab QbWx Qc7N QtL QbgI QbgH Qbc7 Qbmb QbS0 Qno QbxW QbS4 QAJ Qbma Qas Qbbv QbWv Qc7R Qbxn Qcu QaG Qc7S QbmS QbmT Qgm QbmU Qc7T QbcC Qac QaH QY QG Qbin Qb7 Qcj Qay Qao Qbn7 Qc7U Qbir Qgn Qar QZl Qc7V Qbis Qan Qeb QT Qbn3 Qbj0 Qai Qaz Qc7W Qc7X Qbj4 Qc7Y Qbj6 QdZ Qaw Qc7Z Qbj8 Qc7a Qbj9 QbSK QmB QbWs QbjD Qc7b QbjC Qbbl Qbn4 QbYQ QbcP Qbwi Qbn5 Qbmi Qc7d Qc7e Qc7g Qba Qc7o Qdl Qc7J Qc7p.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qlk Qc7q Qc7s Qc7t Qc7u Qc7v Q6B Qbn3 Qc81 Qc83 Qc85 Qc86 QbgN Qbgd QNA QgV.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Local Abbreviation G:=(YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Layout:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation Good:=(fun x:S=>Yge x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Boundary:=(YCK bs pl rows n bo arr tx log buf address msg fence first lo start).
Local Abbreviation body:=(Qcs.finish_body).
Local Abbreviation Valid:=(fun x:S=>Layout x/\G x/\Good x/\Boundary x/\ Yfn bs tx msg fence first x/\YZ x/\YlF x/\FLOOKUP(globals x)YeE=Some(ValWord kb)).
Lemma YhY3 traceCut input ctxt s0 k sys lower:let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n(YE bs)+64<=w2n log ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->reached QG.entry_call start driver head ->mapped head ->mapped start ->Yis start pl ->w2n pl+64<=w2n bs ->w2n YG<=w2n pl ->w2n kb+128<=w2n pl ->Ybe start pl ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Yaj bs tx ->lo<=w2n stop ->0<traceCut ->(exists depth,YBo 1 head=Some depth) -> (forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->traceCut<clock x ->Valid x) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->traceCut<clock x ->Yya x msg.
Proof.
intros main Sys Path Unpaired Pairs TimeSys KeyGap D Start Seen Mh Mstart Digits PL SP Kpl Nib OutOrder BA Limit OrderK Len Positive(depth&Meter)Prior Pl Bo Fit Before After Low Addr x Trace On Strict.
apply NNPP;intro Fail.
destruct(Ygvl head msg traceCut Valid depth Meter Prior x Trace On ltac:(lia)Fail)as(a&b&r&p0&P&O&I&N&Lt&Rest).
destruct Rest as(Va&Vb&Clear&Edge&Loss).
pose proof Va as(La&Ga&GoodA& (Sep&Bank&Joint) &Ready&Arena&Fuel&Key).
pose proof(proj1(proj2(proj2 Ready)))as Read.
pose proof(proj2(proj1(proj2 Ga)))as Fields.
pose proof(proj1 Sep)as ReservedHead.
pose proof(Ygvn start a b r p0 bs pl tx msg fence first ReservedHead Read Clear Loss)as Writer.
destruct(Yaz YA YR(dec_clock a))as(j&W).
destruct(Yfo a O)as(w&Enter&Pos&Cl).
pose proof(reached_trans _ _ _ _ _ _ Seen(Yck head a P))as Loop.
assert(AtA:reached QG.entry_call start YR(dec_clock a))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Enter Pos Cl)).
pose proof(path_mapped _ _ _ _ Mh(Yck head a P))as Ma.
rewrite Start in AtA,ReservedHead,La,Sep,Bank,Mstart,Digits,Sys,Unpaired,Pairs,Nib.
pose proof(reached_trans _ _ _ _ _ _ Path(Yck head a P))as Sub.
pose proof(reached_child _ _ _ _ _ _ Sub(while_body_run _ _ _ w Enter Pos Cl))as MainIter.
enough(Pending:YsD(dec_clock a)b j Ygpp).
{ destruct(Ygpu _ _ _ Pending)as[Finish|Launch].
- exfalso;pose proof(QbYQ.continuing_cleanup(dec_clock a)b j Ma I N Finish)as Clean.
assert(NoCache:~cache_step a b pl bs msg).
{ intro Keep.
pose proof(proj1(proj2(proj2(proj2 Vb))))as PostB.
unfold Boundary in PostB;rewrite Start in PostB.
exact(YhXK input ctxt s0 k lower sys head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb D Mstart(Yaa guestAst _ s0 D)Sys MainIter Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib(YjX input ctxt s0 k sys driver head D Sys Path)OrderK Fit Low Addr Pl Bo Ga La(conj Sep(conj Bank Joint))PostB Ready Clear Clean Keep r p0 Edge Loss). }
apply(YhXJ input ctxt s0 k lower sys head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb D Mstart(Yaa guestAst _ s0 D)Sys MainIter Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib(YjX input ctxt s0 k sys driver head D Sys Path)OrderK Fit Low Addr Pl Bo Ga La(conj Sep(conj Bank Joint))Ready GoodA r p0).
refine(YhXI start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb a b r p0 Ma Ga(proj1 Va) (proj1 Vb)GoodA(proj1(proj2(proj2(proj2 Va))))Ready Fit Before After Low Addr ltac:(lia)Pl Bo I NoCache _).
exact(Ygww start(dec_clock a)b bs pl rows n bo arr tx log buf address msg fence first lo r p0 Ma Clean(proj1(proj1(proj2(proj2(proj2 Vb)))))Edge Loss).
- pose proof(YhFY start a b bs pl rows n bo arr tx log buf address msg fence first lo kb r p0 Ma Launch(proj1(proj1(proj2(proj2(proj2 Vb))))) (proj1(proj1(proj1(proj2(proj2(proj2 Va))))))Read(proj1 Va)GoodA Clear Edge Loss)as Class.
pose proof(YhXa bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower a kb D Unpaired Pairs Sys MainIter TimeSys ltac:(lia)KeyGap Before After Arena La Sep Bank Joint Fields(Yox bs tx msg fence first a(dec_clock a)eq_refl Ready) (proj1(proj1 GoodA))Clear)as Setup.
pose proof(YhXg bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower a kb D Unpaired Pairs Sys MainIter TimeSys ltac:(lia)KeyGap Before After Arena La Sep Bank Joint Fields(Yox bs tx msg fence first a(dec_clock a)eq_refl Ready)Clear)as Paid.
assert(ArenasAt:forall site,reached YR(dec_clock a)Ybn site ->YZ site).
{ intros site SiteR.
pose proof(reached_trans _ _ _ _ _ _ MainIter SiteR)as AtSite.
refine(YwF input ctxt s0 k lower site D Unpaired Pairs(reached_trans _ _ _ _ _ _ Sys AtSite)_).
exact(N.le_trans _ _ _ TimeSys(Yxt _ _ _ _ AtSite)). }
pose proof(YgiU bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower a kb D Unpaired Pairs Sys MainIter TimeSys ltac:(lia)KeyGap Before After Arena La Sep Bank Joint Fields(Yox bs tx msg fence first a(dec_clock a)eq_refl Ready) (proj1(proj1 GoodA)))as Creation.
pose proof(Yox bs tx msg fence first a(dec_clock a)eq_refl Ready)as TickReady.
pose proof(YfX3(set_clock k s0)a _ _ _ _ _(proj1 Sep))as TickHead.
pose proof(Yj6 _ a(dec_clock a)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl La)as TickLayout.
assert(TickClear:Yya(dec_clock a)msg).
{ intros rp par E0 BadEdge;exact(Clear rp par(Ygwo(dec_clock a)a rp par eq_refl E0)BadEdge). }
refine(YhXy(dec_clock a)bs pl rows n bo arr tx log buf address msg fence first lo b a r p0 input ctxt s0 k sys lower kb D Sys MainIter Unpaired Pairs TimeSys ltac:(lia)OrderK Before After KeyGap TickLayout TickHead(proj1(proj2(proj2 TickReady)))TickClear(Yw3 bs pl rows n bo arr tx log buf address msg fence first lo a(dec_clock a)eq_refl GoodA)_).
refine(YhXw(dec_clock a)bs pl rows n bo arr tx log buf address msg fence first lo b a r p0 input ctxt s0 k sys lower kb D Sys MainIter Unpaired Pairs TimeSys ltac:(lia)OrderK Before After KeyGap TickLayout TickHead(proj1(proj2(proj2 TickReady)))TickClear(Yw3 bs pl rows n bo arr tx log buf address msg fence first lo a(dec_clock a)eq_refl GoodA)_).
refine(YhXu(dec_clock a)bs pl rows n bo arr tx log buf address msg fence first lo start b a r p0 input ctxt s0 k sys lower kb D Sys MainIter Unpaired Pairs TimeSys ltac:(lia)OrderK Before After TickLayout TickHead(proj1(proj2(proj2 TickReady)))TickClear(Yw3 bs pl rows n bo arr tx log buf address msg fence first lo a(dec_clock a)eq_refl GoodA) (proj1(proj1(proj2(proj2(proj2 Vb)))))Edge Loss TickReady _).
refine(YhY2(set_clock k s0) (dec_clock a)bs pl rows n bo arr tx log buf address msg fence first lo kb TickHead(proj1(proj2(proj2 TickReady)))TickClear TickLayout a b r p0 Ma Creation _).
refine(YhXl bs pl rows n bo arr tx log buf address msg fence first lo b r p0 input ctxt s0 k sys lower a kb D Unpaired Pairs Sys MainIter TimeSys ltac:(lia)KeyGap Before After Arena La Sep Bank Joint Fields(Yox bs tx msg fence first a(dec_clock a)eq_refl Ready)ArenasAt _).
refine(YhXj start a b bs pl rows n bo arr tx log buf address msg fence first lo r p0 Ma(proj1(proj1(proj2(proj2(proj2 Vb)))))ArenasAt Paid(conj Edge Loss)_).
exact(YhXe start a b bs pl rows n bo arr tx log buf address msg fence first lo r p0 Ma(proj1(proj1(proj2(proj2(proj2 Vb)))))ArenasAt Setup(conj Edge Loss)Class). }
refine(YhXF input ctxt s0 k sys lower a b bs pl rows n bo arr tx log buf address msg fence first lo kb r p0 j D Sys MainIter Unpaired Pairs TimeSys ltac:(lia) (Yox bs tx msg fence first a(dec_clock a)eq_refl Ready) (proj1(proj2 Ga)) (Yw3 bs pl rows n bo arr tx log buf address msg fence first lo a(dec_clock a)eq_refl GoodA)Before After(Yj6 _ a(dec_clock a)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl La) (proj2(proj2(proj1(proj2(proj2(proj2 Vb)))))) (YZs(set_clock k s0)bs pl rows n bo arr tx log buf address msg fence first lo a Sep) (YtZ _ a(dec_clock a)eq_refl ltac:(change(clock a-1<=clock a);lia)Bank)Joint Edge Writer _).
refine(YhXD(set_clock k s0)a b bs pl rows n bo arr tx log buf address msg fence first lo kb r p0 j Mstart AtA Arena GoodA La Before After Sep Bank Fuel Edge Writer _).
refine(YhXC input ctxt s0 k lower sys head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb r p0 j D Mstart(Yaa guestAst _ s0 D)Unpaired Pairs Sys MainIter TimeSys Sep Bank Fuel Joint SP Nib(YjX input ctxt s0 k sys driver head D Sys Path) (ex_intro _ driver Path)PL Before After OutOrder BA Limit KeyGap Kpl Ga Key Addr ltac:(lia)Len GoodA Ready La Edge Writer _).
refine(YhX8 input ctxt s0 k lower sys head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb r p0 j D Mstart(Yaa guestAst _ s0 D)Unpaired Pairs Sys MainIter TimeSys Sep Bank Fuel Joint SP Nib PL Before After ltac:(lia)BA ltac:(lia)KeyGap Kpl Ga Key Ready La Edge Writer _).
refine(YhX6 input ctxt s0 k sys lower a b bs pl rows n bo arr tx log buf address msg fence first lo kb r p0 j D Sys MainIter Unpaired Pairs TimeSys ltac:(lia)Fields Before After La Sep Bank Joint Ready Edge Writer _).
refine(YhX4 input ctxt s0 k sys lower a b bs pl rows n bo arr tx log buf address msg fence first lo kb r p0 j D Sys MainIter Unpaired Pairs TimeSys Before After Fields Key Kpl PL La Sep Bank Joint Fuel Edge Writer _).
refine(Ygwr input ctxt s0 k sys lower a b bs pl rows n bo arr tx log buf address msg fence first lo kb r p0 j D Sys(reached_child _ _ _ _ _ _ Sub(while_body_run _ _ _ w Enter Pos Cl))Unpaired Pairs TimeSys ltac:(lia)Before After KeyGap Sep Bank Joint La Fuel Edge Writer _).
refine(YhX2 input ctxt s0 k a b bs pl rows n bo arr tx log buf address msg fence first lo kb r p0 j D Mstart Ma AtA Arena Fuel SP PL Sep Bank La Edge Writer _).
refine(YhX1 input ctxt s0 k a b bs pl rows n bo arr tx log buf address msg fence first lo kb r p0 j D Ma AtA Key Arena Before After PL Sep Bank La Edge Writer _).
refine(Ygx5 input ctxt s0 k a b bs pl rows n bo arr tx log buf address msg fence first lo kb r p0 j D Mstart Ma AtA Digits PL ReservedHead La Edge Writer _).
exact(YhX0 input ctxt s0 k a b bs pl rows n bo arr tx log buf address msg fence first lo kb r p0 j D AtA(path_mapped _ _ _ _ Mh(Yck head a P))ReservedHead La I W Edge Writer).
Qed.
Lemma YhY4 cut traceCut input ctxt s0 k sys lower:let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n(YE bs)+64<=w2n log ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->reached QG.entry_call start driver head ->mapped head ->mapped start ->Yis start pl ->w2n pl+64<=w2n bs ->w2n YG<=w2n pl ->w2n kb+128<=w2n pl ->Ybe start pl ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Yaj bs tx ->lo<=w2n stop ->0<traceCut ->cut<=traceCut ->(exists depth,YBo 1 head=Some depth) -> (forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->traceCut<clock x ->Valid x) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YhWk start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb traceCut ->False.
Proof.
intros main Sys Path Unpaired Pairs TimeSys KeyGap D Start Seen Mh Mstart Digits PL SP Kpl Nib OutOrder BA Limit OrderK Len Positive BoundCut(depth&Meter)Prior Pl Bo Fit Before After Low Addr(x&y&en&z&result&Trace&On&Iter&Next&Bound&Cy&Gy&By&Bad&Cx&Gx&Old&Bx&At&M&Ge&Ce&H&R&Run&Time&Lost&Flow&ReturnFrame&View&Cache&child&rec&parent&prev&kind&message&rest&Chain&Link&Nk&Ahead&Cur&Tag&Parked&Calls&Target&ParentLive&Entry&ParentReady&Rows).
assert(ArmLoss:(forall u last,reached body en YeJ u ->Ya u(strlit "child")child ->Ya u(strlit "kind")(n2w 2) ->evaluate(YeJ,u)=(Some result,last) ->Yj last=Yj z ->YKO en u parent prev bs tx msg fence first ->YhWs bs pl rows n bo arr tx log buf msg fence first packet address en u child parent prev)).
{ intros u last Visit Ch Kind Dispatch End(Ev&Rc&_).
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
assert(NotGood:~Good last).
{ intro Ok;apply Lost;exact(Yw3 bs pl rows n bo arr tx log buf address msg fence first lo last z(eq_sym End)Ok). }
destruct(Yfo x On)as(w&Enter&Pos&Cl).
pose proof(reached_trans _ _ _ _ _ _ Seen(Yck head x Trace))as Loop.
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Enter Pos Cl))as BodyAt.
pose proof(reached_trans _ _ _ _ _ _ BodyAt(reached_trans _ _ _ _ _ _ At Visit))as Site.
rewrite Start in Site.
destruct(Ye8 input ctxt s0 k _ _ u(strlit "evm_empty")D Site(or_introl eq_refl))as(empty&Empty).
refine(YhWt start bs pl rows n bo arr tx log buf msg fence first packet address en u last result parent prev child empty Mu Ev Rc Kind Ch Empty Visit Before After Flow Dispatch NotGood _ _).
- intros rv E;exists y;exact(conj By(eq_trans(ReturnFrame rv E)(eq_sym End))).
- destruct(Yb6j u last _(proj1 Mu)Dispatch)as(Evr&Cvr).
refine(YhHW last z parent prev _(View parent prev _ _)).
+intros;rewrite(f_equal memory End:memory last=memory z);reflexivity.
+unfold YF;rewrite<-(f_equal globals End:globals last=globals z),Evr;exact Ev.
+rewrite<-(f_equal globals End:globals last=globals z),Cvr;exact Rc. }
assert(Safe:Yya x msg).
{ pose proof(evaluate_clock _ _ _ _ Iter)as Le;change(clock y<=clock x-1)in Le.
exact(YhY3 traceCut input ctxt s0 k sys lower Sys Path Unpaired Pairs TimeSys KeyGap D Start Seen Mh Mstart Digits PL SP Kpl Nib OutOrder BA Limit OrderK Len Positive(ex_intro _ depth Meter)Prior Pl Bo Fit Before After Low Addr x Trace On ltac:(lia)). }
destruct(classic(kind=n2w 2))as[->|Other].
- pose proof(evaluate_clock _ _ _ _ Iter)as Le;change(clock y<=clock x-1)in Le.
destruct(Prior x Trace On ltac:(lia))as(_&_&_&_&Ready&_).
assert(Matched:Yl x child 112=panSem.Word message).
{ apply NNPP;intro Mismatch;apply(YgXW x(proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto. }
assert(Live:Yh2 bs pl rows n bo arr tx log buf address msg fence first lo en).
{ destruct Ce as(ws&item&L&_&_&_&_&_&_&prior& (rn&Data) &Base).
exists prior;split;[now exists rn,L|exact Base]. }
destruct(Yfo x On)as(w&Enter&Pos&Cl).
pose proof(reached_trans _ _ _ _ _ _ Path(Yck head x Trace))as Loop.
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Enter Pos Cl))as BodyAt.
pose proof Bx as OldBoundary.
rewrite Start in Sys,Mstart,Unpaired,Pairs,Nib,Bx.
refine(YhXX start x rest kb head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result Pl Bo OldBoundary H Safe Cache Parked Target Ge Live Fit Before After Low Addr Ce ParentLive M ArmLoss _ _).
{ intros sn mid Frame Pre Ret.
destruct(YhWm x en(set_clock k s0)bs tx msg fence first child rec parent prev message rest(proj1(proj2 Bx))H Calls R(proj1 Ready child(proj1 Chain))Matched Target)as(LocS&MatchS&ExS).
rewrite Start in Ce.
exact(YhXY kb input ctxt s0 k lower sys head x en sn mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest D Mstart(Yaa guestAst _ s0 D)Sys(reached_trans _ _ _ _ _ _ BodyAt At)Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib(YjX input ctxt s0 k sys driver head D Sys Path)OrderK LocS MatchS ExS Parked Target Frame Pre Ge Live Ret Ce). }
exact(YhWo input ctxt s0 k lower sys head x en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest D Mstart(Yaa guestAst _ s0 D)Sys(reached_trans _ _ _ _ _ _ BodyAt At)Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib(YjX input ctxt s0 k sys driver head D Sys Path)OrderK(proj1(proj2 Bx))H Calls R(proj1 Ready child(proj1 Chain))Matched Parked Target M Ge Live Fit Low Addr Flow Run).
- exfalso.
destruct(Ygw1 start bs pl rows n bo arr tx log buf msg fence first packet address x en child rec _ parent prev kind message Bx H Chain Link)as(Act&LinkEn).
assert(Ok:result<>Error)by(destruct Flow as[(v& ->)|(v& ->)];discriminate).
destruct(Yg8z en z child rec parent prev kind message result Ok Cur Act LinkEn Other Run)as(u&last&Site&Ev&Rc&Ch&K&Ms&Frame&Dispatch&End&Code&Dom&Mark&MemMark&Off&Size&_).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(BadLast:~Good last)by(intro Yes;apply Lost;exact(Yw3 bs pl rows n bo arr tx log buf address msg fence first lo last z(eq_sym End)Yes)).
pose proof(switch_packet_live en u parent prev bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo Frame Before After ParentLive)as LiveU.
pose proof(YhWx en u child rec parent prev kind message bs pl rows n bo arr tx log buf address msg fence first lo(Entry Other)Cur LinkEn Act Ev Frame LiveU)as Active.
assert(Vlast:return_view last parent prev).
{ destruct(Yb6j u last _(proj1 Mu)Dispatch)as(Evr&Cvr).
refine(YhHW last z parent prev _(View parent prev _ _)).
- intros;rewrite(f_equal memory End:memory last=memory z);reflexivity.
- unfold YF;rewrite<-(f_equal globals End:globals last=globals z),Evr;exact Ev.
- rewrite<-(f_equal globals End:globals last=globals z),Cvr;exact Rc. }
destruct(YhWw start bs pl rows n bo arr tx log buf msg fence first packet address en u last result parent prev kind Mu Ev Rc K Other Site Before After Flow Dispatch BadLast(fun rv E=>ex_intro _ y(conj By(eq_trans(ReturnFrame rv E)(eq_sym End))))Vlast)as(p&v&o&Which&ArmSite&Arm&OkArm&Fail).
destruct Fail as[(BadArm&ViewArm)|(-> &Range)].
{
destruct(YhWz bs pl rows n bo arr tx log buf address msg fence first lo start head x en u v child rec parent prev kind message rest p o cell dir floor packet stop kb Bx Chain H Before After M Ge(Entry Other)Act Cur LinkEn Ahead Pl Bo Frame Ch Which Arm OkArm ViewArm Ce Active BadArm Cache)as(Damage&_).
refine(Safe rec parent _ Damage).
exists child,rec,((parent,prev)::rest);split;[exact Chain|now left]. }
apply Range.
exact(YhGw head en u v child rec parent prev kind message p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop M Ge(Entry Other)Act Cur LinkEn Ahead Pl Bo Frame Ch Off Size Which Arm).
Qed.
End Cleanup.
End Qc87.
Module Qc88.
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
Import Qc7D QbWx QbWz QbWw QbWs Qa3 Qbp QaP Qb7 Qab QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section Head.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 F=>Yge x bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhY5 head a b(C G:state 64 F->Prop): (forall x y,Yj y=Yj x ->C x ->G x ->C y/\G y) ->C a ->G a ->Good head ->YgLg head(fun x=>C x/\G x)a b -> (exists pre,Qbp.driver_prefix head pre/\Yam Yap pre=true/\ Yj a=Yj(dec_clock pre) /\clock b<clock pre/\ forall x,Qbp.driver_prefix head x ->clock pre<=clock x ->(C x/\G x) /\Good x) \/exists cut,clock b<cut/\ (forall x,Qbp.driver_prefix head x ->cut<=clock x ->C x/\G x) /\ (forall x,Qbp.driver_prefix head x ->cut<clock x ->Good x) /\ YgM0 bs pl rows n bo arr tx log buf address msg fence first lo head cut C.
Proof.
intros Move Ca Ga Seed(pre&Prefix&On&Frame&Lt).
pose proof Prefix as Trace.
assert(Path:Qbp.driver_prefix head pre).
{ clear Trace On Frame Lt;induction Prefix as[|x y T IH P Guard Z Run].
- constructor.
- exact(Qbp.prefix_next head x y P Guard Run). }
assert(States:forall x,Qbp.driver_prefix head x ->clock pre<=clock x ->C x/\G x).
{ intros x Visit Earlier;exact(YgM2 head _ pre x Prefix Visit(Move a pre(eq_sym Frame)Ca Ga)Earlier). }
pose proof Frame as Entry;pose proof Path as Path0;clear Frame Path Trace.
assert(First:Good pre/\layout_trace head Good pre \/exists cut,clock pre<=cut/\(forall x,Qbp.driver_prefix head x ->cut<clock x ->Good x) /\ YgM0 bs pl rows n bo arr tx log buf address msg fence first lo head cut C).
{ clear States Lt Entry Path0.
induction Prefix as[|x y Trace IH P Guard[Layout State]Run].
- left;split;[exact(Yw3 bs pl rows n bo arr tx log buf address msg fence first lo head(Ydf head)eq_refl Seed)|constructor].
- destruct(IH Guard)as[(Yes&Earlier)|(cut&Bound&Rest)].
+pose proof(layout_next head Good x y Earlier P Guard Yes Run)as Through.
destruct(classic(Good y))as[Ok|No];[left;auto|].
right;exists(clock y);split;[lia|split].
*intros z Path Lt;exact(YhWf head Good y z Through Path Lt).
*exists x,y;exact(conj P(conj Guard(conj Run(conj On(conj(N.le_refl _) (conj Layout(conj(Yw3 bs pl rows n bo arr tx log buf address msg fence first lo x(dec_clock x)eq_refl Yes)No))))))).
+pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
right;exists cut;split;[lia|exact Rest]. }
destruct First as[(Yes&Tr)|(cut&Bound&Rest)].
- left;exists pre;refine(conj Path0(conj On(conj Entry(conj Lt _)))).
intros x P Le;exact(conj(States x P Le)(YgM2 head Good pre x Tr P Yes Le)).
- right;exists cut;split;[lia|split;[|exact Rest]].
intros z P Earlier;exact(States z P ltac:(lia)).
Qed.
End Head.
End Qc88.
Module Qc89.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbfY QbcD Qbep QbgF QNA Qbf1 QbmQ QbWw QeD Qeb QmB Qbf8 QA1 QbgI Qbc7 Qbbk QE5 QbWs QqS QcE Qas QZ QT Qaw QZl Qan Qa3 QaG Qah Qcj QaE QoL Qbp QaP QQ QaH Qba QnJ Qb7 Qbc Qac Qai Qcc QJ QY QN QG Qaz QdB QdZ.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Section LogCases.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 HostMemory.HostMemory=>Yge x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Layout:=(fun start kb(x:S)=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Lemma YhY6 input ctxt s0 k sys head lower bound cut kb(G:S->Prop)dst:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys driver head ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->reached QG.entry_call start driver head ->lower<=bound ->bound<cut ->Yrj head bound ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->bound<clock x ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo x/\Yb4 start x/\ YfD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)) -> (forall x,Qbp.driver_prefix head x ->cut<=clock x ->Layout start kb x/\G x) -> (forall x,Qbp.driver_prefix head x ->cut<=clock x ->Good x) -> (forall x,G x ->Yb7 x tx) -> (forall v,G v ->YbF v msg) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence -> (forall v,G v ->exists cell dir floor packet stop,lo=w2n packet+96/\w2n msg+176<=w2n packet/\lo<=w2n stop/\ w2n log+YP<=w2n bo/\w2n bo+88<=w2n arr/\w2n log+YP<=floor/\ YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop(dec_clock v)) -> (forall v,G v ->YgWK(dec_clock v)bs pl rows n bo arr tx log buf address msg fence first) ->w2n YG<=w2n pl ->Ybe start pl ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs -> (forall p v,reached driver head p v ->FLOOKUP(globals v)YeE=Some(ValWord kb)) ->Yl head msg 32=panSem.Word dst ->w2n dst+20<=w2n bs -> (forall ev,YF head ev ->Yl head ev 112=panSem.Word msg) ->YgC head tx ->Yy1(dec_clock(Ydf head)) ->Yqz bs tx msg fence first(dec_clock(Ydf head)) ->Yaj bs tx ->forall pre,Qbp.driver_prefix head pre ->Yam Yap pre=true ->cut<=clock pre ->Yfn bs tx msg fence first(dec_clock pre).
Proof.
intros D start U P Sys Path Time Sponge KeyGap At LeBound EarlyClock Credit Before After Past States Earlier Orders WarmOrd PlFence BoFence PopState Storage SP Nib Kpl PL StableKey ToDst DstEnd HeadSlot SeedMarks CreationSeed SavedSeed Order.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
intros pre TracePre OnPre CutPre;apply NNPP;intro Paid.
destruct(YgvZ bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower bound head kb G dst pre D At Sys Path Time U P Credit LeBound ltac:(lia)Sponge Before KeyGap After ToDst DstEnd HeadSlot SeedMarks CreationSeed SavedSeed TracePre OnPre(fun z Pz BoundZ=>States z Pz ltac:(lia)) (fun z Pz BoundZ=>Earlier z Pz ltac:(lia))Orders WarmOrd PlFence BoFence PopState Storage SP Nib Kpl PL StableKey(path_mapped _ _ _ _ M At) (fun z Pz GuardZ BoundZ=>Past z Pz GuardZ ltac:(lia))Paid Order)as(TraceLoss&Boundary).
refine(Ygvc bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb head pre(Layout start kb)G D At Sponge(fun en PathEn BoundEn=>Yme start en Yce lower M(Qaw.Yaa guestAst _ s0 D)U P eq_refl PathEn ltac:(lia)) (fun z Pz GuardZ BoundZ=>Credit z Pz GuardZ ltac:(lia))TracePre OnPre Paid(path_mapped _ _ _ _ M At)Boundary(fun z Pz GuardZ BoundZ=>Past z Pz GuardZ ltac:(lia))Sys Path U P Time Before After KeyGap Kpl PL StableKey(fun z Pz BoundZ=>conj(Orders z(proj2(States z Pz ltac:(lia)))) (conj(proj1(proj1(Earlier z Pz ltac:(lia)))) (proj1(States z Pz ltac:(lia)))))SP Nib(fun z Pz BoundZ=>conj(WarmOrd z(proj2(States z Pz ltac:(lia)))) (Storage z(proj2(States z Pz ltac:(lia)))))_ Order).
apply(YgvY bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k lower head(clock pre) (Layout start kb)G D U P ltac:(lia) (path_mapped _ _ _ _ M At)At(fun en PathEn BoundEn=>YwF input ctxt s0 k lower en D U P PathEn ltac:(lia)) (fun z Pz GuardZ BoundZ=>Past z Pz GuardZ ltac:(lia)) (fun z Pz GuardZ BoundZ=>Credit z Pz GuardZ ltac:(lia)) (fun z Pz BoundZ=>Earlier z Pz ltac:(lia))).
- intros z Pz GuardZ BoundZ LayoutZ Gz(Separated&Banked&JointZ)OldZ.
pose proof(reached_trans _ _ _ _ _ _ Path(Yck head z Pz))as SL.
destruct(Yfo z GuardZ)as(wz&EnterZ&PosZ&ClZ).
pose proof(reached_child _ _ _ _ _ _ SL(while_body_run _ _ _ wz EnterZ PosZ ClZ))as SI.
split.
+exact(YgfZ bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower z kb D U P Sys SI Time Sponge KeyGap Before After(Yme start z Yce lower M(Qaw.Yaa guestAst _ s0 D)U P eq_refl(reached_trans _ _ _ _ _ _ Sys SL)ltac:(lia))LayoutZ Separated Banked JointZ(Orders z Gz)OldZ(proj1(proj1(Earlier z Pz ltac:(lia))))).
+split.
*exact(Ygfn bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower z kb D U P Sys SI Time Sponge KeyGap Before After(Yme start z Yce lower M(Qaw.Yaa guestAst _ s0 D)U P eq_refl(reached_trans _ _ _ _ _ _ Sys SL)ltac:(lia))LayoutZ Separated Banked JointZ(Orders z Gz)OldZ(proj1(proj1(Earlier z Pz ltac:(lia)))) (fun h Eq=>proj1(Ysc z h(Credit z Pz GuardZ ltac:(lia))Eq))).
*split.
-- exact(Ygeo bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower z kb D U P Sys SI Time Sponge KeyGap Before After(Yme start z Yce lower M(Qaw.Yaa guestAst _ s0 D)U P eq_refl(reached_trans _ _ _ _ _ _ Sys SL)ltac:(lia))LayoutZ Separated Banked JointZ(Orders z Gz)OldZ(proj1(proj1(Earlier z Pz ltac:(lia))))).
-- split.
2:{ intros yy;exact(Yghu(dec_clock z)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb yy D Sys SI U P Time Sponge(Yj6 start z(dec_clock z)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl LayoutZ)Order Before After). }
exact(Yggd(dec_clock z)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb D Sys SI U P Time Sponge Order Before After(Yj6 start z(dec_clock z)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl LayoutZ)).
- exact TraceLoss.
Qed.
End LogCases.
End Qc89.
Module Qc8A.
Import Q2V.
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
Import QN QA1 Qas QT Qcs.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QbS0 QZ Qup Qab QJ QzL QcK Qgl FrameIterationWork Qdz Qm2 QfD Qlx.
Import QbSF QE5 QbWs Qbbx QbSK QaQ.
Import HostMemory.
Import Qbby QbgI QbgH QbmT Qbc7 QbmS Qbn3.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhY7(s t:S)msg:Yj t=Yj s ->Yya s msg ->Yya t msg.
Proof.
intros Frame Clear r p Edge Bad.
apply(Clear r p(Ygwo t s r p(eq_sym Frame)Edge)).
change(YLG(Yj s)p msg);rewrite<-Frame;exact Bad.
Qed.
Section StorageFinish.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let C:=storage_layout start(F:=HostMemory.HostMemory).
Let Layout:= (fun x=>C x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb).
Definition YhY8(x y:S):Prop:=forall ep en z result,evaluate(epilogue_call,x)=(None,ep) ->eval ep Yl5=Some(ValWord(n2w 0)) ->reached Ybo x Ygx ep ->evaluate(Ygx,ep)=(None,y) ->Yj en=Yj ep ->reached Ygx ep Qcs.finish_body en -> ((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) ->evaluate(Qcs.finish_body,en)=(Some result,z) ->forall ptr,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord ptr) ->Yl en ptr 16=panSem.Word(n2w 2) ->Layout z/\G z.
Lemma YhY9(x y:S):Yfn bs tx msg fence first x ->Yya x msg ->YhY8 x y ->YgWn start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb x y.
Proof.
intros(_&_&Saved&_)Clear Create ep en z result Epi Test At Arm Same Visit Men Ge Ce High Exit Run.
right;split.
- intros child rec parent prev kind message rest Chain Link Kind.
exact(proj1(Saved rec parent(ex_intro _ child(ex_intro _ rec(ex_intro _((parent,prev)::rest) (conj Chain(or_introl eq_refl))))))).
- assert(Flow:(exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)).
{ destruct Exit as[(rv&Eq&_)|(ex&Eq&_)];[left;now exists rv|right;now exists ex]. }
split;[intros ptr Ptr Two;exact(proj1(Create ep en z result Epi Test At Arm Same Visit Flow Run ptr Ptr Two))|].
intros _(child&rec&parent&prev&rest&Chain&Overlap);exfalso.
apply(Clear rec parent);[exists child,rec,((parent,prev)::rest);exact(conj Chain(or_introl eq_refl))|now left].
Qed.
End StorageFinish.
End Qc8A.
Module Qc8B.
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
Import QbcW QbyA QbWv QbWw Qby2 Q9a QbjE QE5 QbWt QbOs QbOt Qbbv Qas QZ QCd Qa4 QU QDD QXI Qmt QbRL Qaa Qap QaG QrX QaE Qbo QQ QPW Qct Qab QN QMy Q74 QbcV QA1 QtD Qb5.
Open Scope N_scope.
Local Example tail_registered:forallb(fun k=>call_global_check k(preserves_key k 8)push_address)(Yag true::Yjt)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhYA(start s t:S)kb ev rec r bs pl rows n bo arr tx log buf address msg fence first lo(head:S)cell dir floor packet stop:let builder:=BuilderKeyBuffer buf in let Good:=fun x:S=>Yge x bs pl rows n bo arr tx log buf address msg fence first lo in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YmA s ev rec ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(YJJ,s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb/\ YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t.
Proof.
intros builder Good Before After M Fr Low Gap Bank Ix Run Flow Layout Gs.
pose proof(proj1 Ix)as(Act&Cur& (empty&Emp) &Stack).
destruct(YgYc s t r ev empty(proj1 M)Act Emp Run Flow M)as(x&z&Mx&G&Dx&Bx&Clear&Push&End).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Slots:forall i,List.In i[8;16;232] ->Yl x ev i=Yl s ev i).
{ intros i I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in I,J;rewrite !Yq in Eq by lia;lia. }
pose proof(YBq s x ev rec Slots Bank)as Bk.
assert(Sx:Ya9 x ev rec).
{ split;[unfold YF;now rewrite G|split;[now rewrite G|split;[exists empty;now rewrite G|]]].
destruct Stack as(base&sp&cap&fp&top&L);exists base,sp,cap,fp,top;rewrite !Slots by(cbn;tauto);now rewrite G. }
assert(Flow':YaX r)by(destruct Flow as[->|(exn& ->)];[exact Logic.I|reflexivity]).
destruct(Yt0 push_address x z ev rec 1 r ltac:(vm_compute;reflexivity)Mx Fr Sx Push Flow')as((Ez&Cz&_) &Keys&Keep).
destruct(evaluate_invariants _ _ _ _ Push)as(D&_&B&_).
assert(W:forall a,w2n a+8<=scratchStart ->memory z a=memory s a).
{ intros a A;rewrite(Keep a A);apply Clear;intros i I Eq;subst a;cbn in I;rewrite Yq in A by lia;lia. }
assert(K:forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;rewrite(f_equal(@globals _ _)End:globals t=globals z),<-G.
refine(YbU k _(YbM k 8)push_address _ x z _(proj1 Mx)Push).
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity. }
split.
2:{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(KeysT:forall k,List.In k(Yag true::Yjt) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;rewrite(f_equal(@globals _ _)End:globals t=globals z),<-G;exact(YbU _ _(YbM _ 8)_((proj1(forallb_forall _ _))tail_registered _ Kk)x z _(proj1 Mx)Push). }
eapply YwU;[exact M|exact Dom|exact Be|intros;apply KeysT;now right|apply KeysT;now left| |exact Gs].
intros;rewrite(f_equal(@memory _ _)End:memory t=memory z);apply W;assumption. }
exact(YgLh start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After s t(eq_trans(f_equal(@memaddrs _ _)End)(eq_trans D Dx)) (eq_trans(f_equal(@be _ _)End)(eq_trans B Bx))K ltac:(intros;rewrite(f_equal(@memory _ _)End:memory t=memory z);apply W;assumption)Layout).
Qed.
Theorem YhYB(start head u v:S)child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb:let builder:=BuilderKeyBuffer buf in let lo:=w2n packet+96 in let Good:=fun s:S=>Yge s bs pl rows n bo arr tx log buf address msg fence first lo in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped u ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YhIB head u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first parent previous ->evaluate(YxR,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb ->active_log_packet u bs pl rows n bo arr tx log buf address msg fence first lo ->storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb/\ YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop v.
Proof.
intros builder lo Good Before After Mu Fr Low Gap Above Ch Pl Bo(Gu&Iu&Bank&Cu&Pu&Logs&Fu&ReservedLog&Clear&Capacity)Arm Ok Lu Active.
assert(Gu0:Good u).
{ refine(conj Active(conj _ Capacity)).
intros ev E;pose proof(proj1(proj1 Iu))as A;unfold YF in E,A.
rewrite A in E;injection E as<-;exact Clear. }
pose proof(YfzS u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu)as Sites.
rewrite create_success_structure in Arm.
destruct(Yqn Ydt YJJ _ _ _ ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (proj1 Mu)Arm Ok)as(c&Succ&Tail).
destruct(YfzP head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(Gc&Ic&Fields).
assert(Bc:YmA c parent previous).
{ apply(YBq u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold YB3;cbn in Hit|- *;tauto. }
pose proof(YI _ _ _ _ Succ Mu)as Mc.
destruct(YhHx start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After u c child parent previous Mu Fr Above Ch Iu Cu Pu Logs Fu Active Lu Succ)as[Lc|Conflict];[|contradiction].
exact(YhYA start c v kb parent previous o bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet stop Before After Mc Fr Low Gap Bc Ic Tail Ok Lc Gc).
Qed.
Lemma YhYC(start head mid u v:S)child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb:let lo:=w2n packet+96 in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped u ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yj u=Yj(YfY mid parent previous) ->YhIB head u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first parent previous ->evaluate(YxR,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->storage_layout start mid bs pl rows n bo arr tx log buf address msg fence first lo kb ->packet_live mid mid parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo ->storage_layout start v bs pl rows n bo arr tx log buf address msg fence first lo kb/\ YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop v.
Proof.
intros lo Before After Mu Fr Low Gap Above Ch Pl Bo Frame Ready Arm Ok Layout Live.
refine(YhYB start head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb Before After Mu Fr Low Gap Above Ch Pl Bo Ready Arm Ok(YgLi start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After mid u parent previous Frame Layout)_).
destruct Ready as(_&Ix&_&_&_&_&_&Res&_).
assert(Unique:forall e,YF u e ->e=parent).
{ intros e E;pose proof(proj1(proj1 Ix))as A;unfold YF in E,A;rewrite A in E;now injection E. }
split;intros ev E;rewrite(Unique ev E);[exact Res|].
exact(switch_packet_live mid u parent previous bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo Frame Before After Live).
Qed.
End Qc8B.
Module Qc8C.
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
Import QcD Qju Qc7m QbmR QbxT Qc7K Qc8B QbyA Qbh4 Qc12 Qc7n Qhe Qno Qbh0 Q5D Qc7l Qbgz QXj QbOf QE5 QbWs QbWt QbmT Qas QZ Qag QjO Qcu Qcs QzB Qvo QbRL QaG QaE QbP QL2 QQ Qac QJ Qab QaS QY QN QG QcL QbOr Qup QA1.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YhYD input ctxt s0 k start before rest kb head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result:w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YCK bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start before ->Yk4 before en ->Yya before msg -> (exists ws item,Yay before ws item/\Yay en ws item) ->YEE bs pl rows n bo arr tx log buf msg fence first en ->Ytb before en child rec parent prev(n2w 2)message rest ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en ->Yh2 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)en ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->storage_layout start en bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb ->packet_live en en parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96) ->mapped en ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->reached QG.entry_call start Qcs.finish_body en -> ((exists rv,result=panSem.Return rv) \/ (exists exn,result=Exception(strlit "EvmErr")exn)) -> (forall sn mid,Yj sn=Yj en ->evaluate(YcH,sn)=(None,mid) ->returned_deposit en sn mid child message ->Yl mid child 160=panSem.Word(n2w 0) /\ (forall low,YaJ low(globals en) ->YaJ low(globals mid)) /\ ((exists L,YbN en bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L/\ ~YbN mid bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L) ->False) /\ (exists ws item,Yay en ws item/\Ycm mid ws bs/\YlC pl bs msg item/\ YbV mid ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)) ->YhWn head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result ->storage_layout start z bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb/\YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros Pl Bo Bx Prot Safe Caches Parked Target Ge Le Fit Before After Low Ord Layout ParentLive M D Boot Root Result Cache(sn&mid&u&last&Site&Frame&K&Ch&Ms&Pre&Gm&Mm&Records&Replay&High&Keys&Choice&At&Child&Kind&Msg&Shift&Dispatch&End&Mark&Mem&Saved).
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(reached_trans _ _ _ _ _ _ Root At)as StartU;rewrite Boot in StartU.
destruct(Ye8 input ctxt s0 k _ _ u(strlit "evm_empty")D StartU(or_introl eq_refl))as(e0&Empty0).
pose proof Target as(_&_&_&_&_&_&_&ParentFrame&_).
assert(Arms:forall t o,evaluate(Yj4,u)=(o,t) -> (o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->storage_layout start t bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb/\YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t).
{ intros t o PrefixRun Flow.
destruct(YhGu _ en u t child e0 o At Kind Child Empty0 PrefixRun Flow)as(p&v&Name&Which&Seen&Run&FrameV).
set(x:=set_var(strlit "empty")(ValWord e0)u)in*.
assert(Eq:Yj x=Yj u)by reflexivity.
enough(BothEnd:storage_layout start v bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb/\YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop v).
{ exact(conj(Yj6 start v t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After FrameV(proj1 BothEnd)) (Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop v t FrameV(proj2 BothEnd))). }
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
pose proof(YhXS start before en bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb child rec parent prev message rest Parked Target sn Before After Layout ParentLive Frame)as Seed.
destruct(YhXV head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start kb en parent en sn mid child message empty(proj1 M)Me(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en sn Frame Ge) (YzM bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)en sn Frame Le)Fit Before After Low Ord Fr Ae Ee Site K Ch Ms Pre(Yj6 start en sn bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb Before After Frame Layout)Seed)as[Returned|(Post&State&Grow)];[exfalso;exact(F(proj1(Cache sn mid Frame Pre Returned)))|].
destruct(Ygl2 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address en sn mid child message empty(proj1 M)Me(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en sn Frame Ge) (YzM bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)en sn Frame Le)Fit Before After Low Ord Fr Ae Ee Site K Ch Ms Pre)as[Returned|(_&Protect&_)];[exfalso;exact(F(proj1(Cache sn mid Frame Pre Returned)))|].
refine(proj1(YhXW start before en mid x v o kb head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest Bx Prot Safe Caches M Mm Gm Replay(Ygl3 en sn mid child Frame Protect)Parked Target High State _(eq_trans Eq Shift)(YgkS en u x parent prev bs tx msg fence first Eq Saved)Before After Post _(path_mapped _ _ _ _ M Seen)Name Run Flow)Pl Bo).
+intros low Al;apply Grow;rewrite(f_equal globals Frame:globals sn=globals en);exact Al.
+exact(YhXT before en bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)child rec parent prev message rest Parked Target mid High State).
- destruct(Cache sn mid Frame Pre Ret)as(_&Grow&Reduce&Prefix).
destruct Rest as(Live&Setter&Words).
pose proof Prefix as(ws&item&Old&_&_&New).
pose proof(YhIC start before en mid x head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest Bx Prot Safe Caches(ex_intro _ ws(ex_intro _ item(conj Old(proj1 New))))M Mm Gm Setter Parked Target High Words Grow(eq_trans Eq Shift)(YgkS en u x parent prev bs tx msg fence first Eq Saved))as Ready.
pose proof Target as(_&_&_&_&Bottom&Room&Ahead&Fr&Gap&_).
subst p.
assert(Both:storage_layout start mid bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb/\ packet_live mid mid parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)).
{ apply NNPP;intro Damage;apply Reduce;exact(YhMq start before en mid bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb child rec parent prev message rest Parked Target High Layout ParentLive Prefix Damage). }
refine(YhYC start head mid x v child parent prev o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb Before After(path_mapped _ _ _ _ M Seen)Fr ltac:(lia)Gap ltac:(lia)Name Pl Bo(eq_trans Eq Shift)Ready Run Flow(proj1 Both) (proj2 Both)).
} }
enough(BothEnd:storage_layout start last bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb/\YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last).
{ exact(conj(Yj6 start last z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(eq_sym End) (proj1 BothEnd)) (Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last z(eq_sym End) (proj2 BothEnd))). }
change(evaluate(Seq Yj4 Yj3,u)=(Some result,last))in Dispatch;rewrite evaluate_eqn in Dispatch;cbn[evaluate_body]in Dispatch;rewrite fix_clock_evaluate in Dispatch.
destruct(evaluate(Yj4,u))as[[q|]t]eqn:Body in Dispatch.
- injection Dispatch as -> ->;destruct Result as[(rv& ->)|(exn& ->)].
+exfalso;exact(YiM Yj4 eq_refl _ _ _ Body).
+exact(Arms last _ Body(or_intror(ex_intro _ exn eq_refl))).
- pose proof(YI _ _ _ _ Body Mu)as Mt.
assert(Ev:YF t parent).
{ unfold YF;rewrite(Yao _ _(proj1 active_writer_table)(Yj4,u)(proj1 Mu)dispatch_before_release_check None t Body);exact(proj1 Saved). }
destruct(Arms t None Body(or_introl eq_refl))as(Lt&Gt).
split;[|exact(YfzK head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t last parent _ Mt ParentFrame Ev Dispatch Gt)].
exact(YgLk start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb Before After t last parent _ Mt ParentFrame Ev Dispatch Lt).
Qed.
End Qc8C.
Module Qc8D.
Import Qc1 Qd4.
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
Import QI5 QbmR QbmZ Qc7H Qbmc Qc7K QbcD Qc8C Qc7J QbkG Qc8A Qno QbWx QbWw QA1 QbgI Qup Qc7p QXj QE5 QbWs QbmT QZ QT Qaw Qan FrameIterationWork QaE QQ Qba Qac Qai QJ Qab QY QN QG QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhYE input ctxt s0 k lower sys head x mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let lo:=w2n packet+96 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys Ybo mid ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->Yaj bs tx ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->Yj mid=Yj(dec_clock x) ->clock mid<=clock x ->G mid ->Yh2 bs pl rows n bo arr tx log buf address msg fence first lo mid ->storage_layout start mid bs pl rows n bo arr tx log buf address msg fence first lo kb ->YCK bs pl rows n bo arr tx log buf address msg fence first lo start x ->Yfn bs tx msg fence first mid ->Yya mid msg ->Yge mid bs pl rows n bo arr tx log buf address msg fence first lo ->forall y,YhY8 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb mid y.
Proof.
intros D start G lo main Mstart Sys Path Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib OriginHead OrderK Pl Bo Fit Low Addr X Cut Gmid L Cmid Bx Rmid Clear Logs y ep en z result Epi Test ArmPath Arm Same Visit Flow Run ptr Ptr Two.
pose proof(path_mapped _ _ _ _ Mstart(reached_trans _ _ _ _ _ _ Sys Path))as Mm.
change(Yj mid=Yj x)in X.
assert(Mx:mapped x)by(change(mapped(Yj x));rewrite<-X;exact Mm).
pose proof(Yox bs tx msg fence first mid x(eq_sym X)Rmid)as Ready.
pose proof(YhY7 mid x msg(eq_sym X)Clear)as Safe.
destruct(Ygw0 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb x mid ep en Mx(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop mid x(eq_sym X)Gmid) (Yj6 start mid x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(eq_sym X)Cmid)Bx(Yw3 bs pl rows n bo arr tx log buf address msg fence first lo mid(dec_clock x) (eq_sym X)Logs)Fit Before After Low Addr X Epi Test Same)as(M&Ge&Ce&H&R&Cache&_).
pose proof Bx as(Sep&Bank&Joint).
destruct(Y0N start x ep en Bank Test Same H)as(child&rec&parent&prev&kind&message&rest&Target).
pose proof Target as(Chain&Link&_&_&_&_&_&_&_&_&Cur&_&_&Tag&_).
rewrite Cur in Ptr;injection Ptr as<-;rewrite Tag in Two;injection Two as ->.
pose proof(Ygw3 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x mid ep en Mm Gmid Ge L Fit Before After Low Addr X Cut Sep Bank Joint Ready Epi Test Same)as Parked.
pose proof(YhWj start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x mid ep en child rec parent prev(n2w 2)message rest Mm Gmid Ge L Fit Before After Low Addr X Cut Sep Bank Joint Ready Epi Test Same Target)as ParentLive.
pose proof(YgrO bs pl rows n bo arr tx log buf msg fence first address lo mid ep Mm L Before After Low Addr Epi)as Restore.
pose proof(YhC x mid en tx msg(YgX x mid tx msg X) (YhC mid ep en tx msg Restore(YgX ep en tx msg Same)))as Calls.
pose proof(reached_trans _ _ _ _ _ _ Path(reached_trans _ _ _ _ _ _ ArmPath Visit))as Here.
assert(Matched:Yl x child 112=panSem.Word message).
{ apply NNPP;intro Mismatch;apply(YgXW x(proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto. }
assert(Live:Yh2 bs pl rows n bo arr tx log buf address msg fence first lo en).
{ destruct Ce as(ws&item&L0&_&_&_&_&_&_&prior& (rn&Data) &Base).
exists prior;split;[now exists rn,L0|exact Base]. }
refine(YhYD input ctxt s0 k start x rest kb head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result Pl Bo Bx H Safe Cache Parked Target Ge Live Fit Before After Low Addr Ce ParentLive M D eq_refl(reached_trans _ _ _ _ _ _ Sys Here)Flow _ _).
{ intros sn post Frame Pre Ret.
destruct(YhWm x en(set_clock k s0)bs tx msg fence first child rec parent prev message rest(proj1(proj2 Bx))H Calls R(proj1 Ready child(proj1 Chain))Matched Target)as(LocS&MatchS&ExS).
exact(YhXY kb input ctxt s0 k lower sys head x en sn post bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest D Mstart(Yaa guestAst _ s0 D)Sys Here Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib OriginHead OrderK LocS MatchS ExS Parked Target Frame Pre Ge Live Ret Ce). }
exact(YhWo input ctxt s0 k lower sys head x en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest D Mstart(Yaa guestAst _ s0 D)Sys Here Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib OriginHead OrderK(proj1(proj2 Bx))H Calls R(proj1 Ready child(proj1 Chain))Matched Parked Target M Ge Live Fit Low Addr Flow Run).
Qed.
End Qc8D.
Module Qc8E.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD Qlu QbNs QZn Qas QZ QT Q9Y QU Qwr Qvo QaE QiN QQ Qhl Qac QbO QJ Qab QcF Qb8s QbM8 QlH QaR QN Qau Qat QG Qaz QaT Qae Q7y Qbbe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition protected_regions {F}(s t:state 64 F)bs tx msg fence first:Prop:=Yfz s t bs tx msg fence first/\ forall extra,Y7 s bs tx msg fence first extra ->forall b len x,extra b len ->w2n msg+176<=w2n b ->YD b len x ->memory t x=memory s x.
Lemma YhYF {F}(s u t:state 64 F)bs tx msg fence first:protected_regions s u bs tx msg fence first ->protected_regions u t bs tx msg fence first ->protected_regions s t bs tx msg fence first.
Proof.
intros(A&K)(B&L);split;[exact(Yrd s u t _ _ _ _ _ A B)|].
intros extra Rt b len x O Low Cell;destruct(A extra Rt)as(more&Ru&Inc).
exact(eq_trans(L more Ru b len x(Inc b len O)Low Cell) (K extra Rt b len x O Low Cell)).
Qed.
Lemma protected_frame {F}(s u t:state 64 F)bs tx msg fence first:Yj t=Yj u ->protected_regions s u bs tx msg fence first ->protected_regions s t bs tx msg fence first.
Proof.
intros E(A&K);split;[exact(YvD s u t _ _ _ _ _ E A)|].
intros;rewrite(f_equal(@memory _ _)E:memory t=memory u);eapply K;eassumption.
Qed.
Theorem YhYG {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first rowfloor kbuf address lo L tab ret:mapped start ->YbN s bs pl rows n bo arr tx rowfloor log kbuf address(BuilderKeyBuffer buf)msg fence first lo L ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yl s tx 64=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")(YE bs) -> ((exists value,Ya s(strlit "value")value/\reached QG.entry_call start(Yh guestFn_jset)s/\ evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t)) \/ (reached QG.entry_call start(Yh guestFn_jdel)s/\ evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t))) ->protected_regions s t bs tx msg fence first.
Proof.
intros Ms Facts Before After Slot T K Cases;split.
{ exact(YgWD start s t bs pl rows n bo arr tx log buf msg fence first rowfloor kbuf address lo L tab ret Ms Facts Before After Slot T K Cases). }
intros extra Rt base len x Item Low Cell.
destruct Facts as(prior& (rn&N&_&D&_&R&O&_) &_).
set(owns:=fun b len=>extra b len \/YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len).
assert(Pair:Y7 s bs tx msg fence first owns)by exact(YrV s bs tx msg fence first extra _ Rt R).
assert(Old:owns base len)by now left.
assert(Outside:forall hp,Yn s hp ->w2n x+8<=w2n hp/\~(w2n log<=w2n x<w2n log+YP)).
{ intros hp H;destruct Pair as(top&old&fresh&warm&Ptr&_&_&_&TF&FM&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
specialize(Bounds base len Old);unfold YD in Cell;lia. }
assert(Own:owns log YP)by(right;left;left;unfold YbE;right;right;right;left;right;split;reflexivity).
pose proof R as(hp&old&fresh&warm&H&Al&Lim&_).
pose proof D as(_&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_).
assert(Fit:w2n log+YP<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct Cases as[(value&V&At&Run)|(At&Run)].
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YEM QG.entry_call start s t hp log tab(YE bs)value ret M H Lim Fit J Cap T K V At Run)as(en&fin&rv&next&nj&AtE&Ev&Ft&_&Te&Ke&Ve&Aln&Span&_&Ge&De&Be&Jf).
destruct(YgWC s en bs tx log msg fence first hp next _ rn tab owns M Pair H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen&Hen&Se&r&A&Tr).
assert(Buf:owns(YE bs)64)by(right;left;left;unfold YbE;right;right;right;left;left;left;split;reflexivity).
destruct(Yf1T en fin bs tx msg fence first(Build_record_table 64 52 56 8)tab(YE bs)value rv owns ltac:(right;left;left;left;auto)ltac:(right;left;right;auto)ltac:(right;right;auto) (path_mapped _ _ _ _ Ms AtE)Pen ltac:(cbn;auto 10) (YfwV en bs tx msg fence first owns tab next r Pen Buf Se Hen A Tr)Se Te Ke Ve Ev)as(_&Words&_).
rewrite(f_equal(@memory _ _)Ft:memory t=memory fin), (Words base len x Old Cell).
destruct(Outside hp H);apply Jf;auto.
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YfrL QG.entry_call start s t hp log tab(YE bs)rn ret M H Lim Fit J Cap T K N At Run)as[Same|(en&fin&rv&next&AtE&Ev&Ft&Te&Ke&Aln&Span&Ge&De&Be&Jf)].
+injection Same as Mem Glob.
now rewrite Mem.
+destruct(YgWC s en bs tx log msg fence first hp next _ rn tab owns M Pair H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen&Hen&Se&r&A&Tr).
rewrite(f_equal(@memory _ _)Ft:memory t=memory fin).
refine(eq_trans _(Jf x(or_introl(proj1(Outside hp H))) (proj2(Outside hp H)))).
refine(proj1(proj2(Yf0q en fin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first transaction_fields(Build_record_table 64 52 56 8)tab rv owns ltac:(intros;now right)Pen ltac:(cbn;auto 10)Se(path_mapped _ _ _ _ Ms AtE)Te Ev _))base len x Old Cell).
intros _ h q _((_&Field) &_)Ready;change(Yl en tx 64=Word(Yo q))in Field;rewrite Se in Field.
assert(q=r)by(apply(Yba en h next q r Ready(proj1 Tr));congruence).
subst q;exact(proj2 Tr).
Qed.
End Qc8E.
Module Qc8F.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QFa Qbbe QbO3 Qas QU QME QwW Qvo QgJ QaE QQ Qk2 Qaf Qaq QbME QJ QN QG Qaz QaA QanS Qc8E.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import ListNotations.
Import list.
Import alist.
Import ListNotations.
Theorem YhYH {F}(start u t:state 64 F)f rest ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L:let args:=Yfwr::Var Local(strlit "k")::rest in let site:=panLang.Call(Some(None,None))f args in let builder:=BuilderKeyBuffer buf in mapped start ->reached QG.entry_call start site u ->f=strlit "jset" \/f=strlit "jdel" ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya u(strlit "k")(YE bs) ->YbN u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->evaluate(Seq site(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->protected_regions u t bs tx msg fence first.
Proof.
intros args site builder M At Kind Before After Key Rows Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid&Call&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
destruct(YbP _ _ u mid None Call Logic.I)as(vs&b&ls&rt&v&z&A&D&Body&_& ->).
assert(En:QJ.entry_call u f args b ls rt).
{ exists vs;exact(conj A(conj D(Y2O _ _ _ _ _ Call))). }
pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof Rows as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_) &_).
pose proof Lay as(_&_&_&_&_&_&_&_&_&Ts&_&Tx&_).
destruct(YeVt u f tx 64 _ b ls rt C Kind Ts En)as(tab&T&Slot).
pose proof(Yfwq u f Yfwr rest b ls rt _ C Kind Key En)as K.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(Yc2 u en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rows)as Inp.
refine(protected_frame u z(empty_locals(set_locals(locals u)z))_ _ _ _ _ eq_refl _).
refine(YhYF u en z _ _ _ _ _ _ _).
{ split;[|intros;reflexivity]. intros owns R;exists owns;split;[exact(YVh u en _ _ _ _ _ owns eq_refl R)|auto]. }
refine(YhYG start en z bs pl rows n bo arr tx log buf msg fence first floor kbuf address lo L tab v M Inp Before After Slot T K _).
assert(Here:YJ site f args)by(split;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(Qk2.call_child _ _ _ _ _ _ _ Here En))as Visit.
destruct Kind as[->| ->].
- pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En YeVv)as ->.
destruct(YfrR false start en(proj1 M)Visit)as(_&_&_&_&Value).
destruct(Value eq_refl)as(val&V).
left;exists val;exact(conj V(conj Visit Body)).
- pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En YeVw)as ->.
right;exact(conj Visit Body).
Qed.
End Qc8F.
Module Qc8G.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaD Qbt Qbf QaB QFa QbO5 QbIo QbFi QeS Qas QT Q9Y QU Qyx Qeu Qwr Qvo QnC QgJ QaE QQ Qba Qax Qx7 Qac QbO QJV Qk2 QJ Qab QbhL QY QaR QN SiteTracker QG Qaz Qbz QIJ Qae Qad.
Import QC5 Qc8E Qc8F Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import ListNotations.
Import lemmas.
Import alignment.
Theorem YhYI {F}(start e t:state 64 F)bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret:let builder:=BuilderKeyBuffer buf in let P:=fun s=>YbN s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in mapped start ->reached QG.entry_call start YAC e ->Yaj bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->sok(params(strlit "set_transient_storage"))e ->P e ->evaluate(YAC,e)=(Some(panSem.Return ret),t) ->protected_regions e t bs tx msg fence first.
Proof.
intros builder P M0 At(Early&_)KeyGap After Sk So Rows Run.
assert(Before:w2n bs+80<=w2n log)by lia.
pose proof(path_mapped _ _ _ _ M0 At)as M.
pose proof Rows as(_& (_&_&_&_&_&R&_) &_).
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv&Lv&Sv).
destruct(shape4 vv Sv)as(w1&w2&w3&w4& ->).
pose proof R as(h&_&_&_&Hp&Al&Hi&_&TxF&FM&MF&FH&_&_&_&_&_&_&_&Bnd).
assert(Fit:w2n(YE bs)+52<=scratchStart)by(change scratchStart with 2952790016;rewrite YGa in Hi;lia).
cbn[YAC Yh guestFn_set_transient_storage body]in Run.
destruct(Yxm YAC e e t _ _ _ _ _ ret(lr0 _ _)Run)as(b1&ls1&rt1&v1&z1&t1&En1&Run1&L1&Post1& ->).
pose proof(QgJ.lookup_body e _ _ _ _ _ _ _ _ C En1 YeVz)as ->.
destruct(YjU(set_locals ls1(dec_clock e))z1(YE bs)v1 C Sk ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Run1)as(G1&W1).
pose proof(YGf(set_locals ls1(dec_clock e))z1(YE bs)v1 C Sk ltac:(pose proof(w2n_lt tx);lia)Run1)as Ekey.
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in*.
destruct(Yxm _ _ _ _ _ _ _ _ _ _ L1 Post1)as(b2&ls2&rt2&v2&z2&t2&En2&Run2&L2&Post2& ->).
pose proof(Ydb _ _ _ _ C L1)as C1.
destruct En2 as(vs2&_&D2&_);rewrite C1 in D2.
pose proof(Yb3 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in*.
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom2&_&B2&_).
assert(W:forall a,w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a ->memory x2 a=memory e a).
{ intros a Good;change(memory z2 a=memory e a);rewrite W2;exact(W1 a Good). }
assert(R2:P x2).
{ exact(YD2 e x2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Early KeyGap After(eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1)W Rows). }
assert(Pair2:protected_regions e x2 bs tx msg fence first).
{ split.
2:{ intros extra Rt b len x Reg Low Cell.
destruct Rt as(_&_&_&_&_&_&_&_&TFp&FMp&_).
unfold YD in Cell;apply W;lia. }
intros extra Rt.
set(owns:=fun b len=>extra b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 e bs tx msg fence first owns)by exact(YrV e bs tx msg fence first extra _ Rt R).
exists owns;split;[|intros;now left].
assert(G:globals x2=globals e)by exact(eq_trans G2 G1).
refine(Yglv e x2 bs tx msg fence first h h owns(YE bs)64 RO Hp _ Al(conj(N.le_refl _)Hi) (or_introl Early)ltac:(lia)_ _ _(eq_trans Dom2 D1) (eq_trans B2 B1)_).
- unfold Yn;now rewrite G.
- exists(YE bs),64;split;[|lia]. right;left;left;unfold YbE;right;right;right;left;left;left;split;reflexivity.
- now rewrite G.
- now rewrite G.
- intros;apply W;lia. }
assert(K2:Ya x2(strlit "k")(YE bs)).
{ unfold Ya,x2,x1;lk;now rewrite Ekey. }
assert(Move:forall x y,Yj y=Yj x ->protected_regions e x bs tx msg fence first ->protected_regions e y bs tx msg fence first)by(intros x y;apply protected_frame).
eapply(Move t2);[reflexivity|].
destruct(YfhA _ _ _ _ _ _ _ L2 Post2)as[(Ly&Ey)|[(Ln&En)|(u&Bad)]].
- refine(YhYF e x2 t2 _ _ _ _ _ Pair2 _).
exact(YhYH start x2 t2(strlit "jdel") []ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(Y8 _ _ _ _(lrs _ _ _ _ _ _ Ly(l_seql _ _ _))))) (or_intror eq_refl)Before After K2 R2 Ey).
- pose proof(Ydb _ _ _ _ C Ln)as C2.
destruct(Yxm _ _ _ _ _ _ _ _ _ _ Ln En)as(b4&ls4&rt4&v4&z4&t4& (vs4&A4&D4&_) &Run4&L4&Post4& ->).
rewrite C2 in D4.
destruct(Yed _ _ _ _ _ _ _ _ Yey D4)as(size& -> &N4& ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as<-.
destruct(Yd8(set_locals ls4(dec_clock x2))z4(n2w 32)v4 C2 N4 Run4)as(p0&Pp&Room&Lim& -> &Mem&G4).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(Yn e p0)in Pp;unfold Yn in Hp,Pp;rewrite Hp in Pp;injection Pp as<-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in*.
destruct(YaG(panLang.Store(Var Local(strlit "v")) (Var Local(strlit "value")))_ x4 t4 ret eq_refl Post4)as(x5&E5&Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
destruct(YeTd _ _ _ _ E5)as(Names&G5&_&Writes).
assert(Keep:forall a,w2n a+8<=w2n h ->memory x5 a=memory x2 a).
{ intros a Earlier.
rewrite Writes;[change(memory z4 a=memory x2 a);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite Ypo in D.
injection D as<-;injection E as<-;apply YeLJ;[exact Earlier|].
change(w2n h+8*4<dimword 64);pose proof(w2n_lt(Yac h(n2w 32)));lia. }
set(stop:=Yac h(n2w 32))in*.
assert(G:globals x5=globals x2|+ (strlit "heap_ptr",ValWord stop))by exact(eq_trans G5 G4).
assert(RestG:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x5)k=FLOOKUP(globals x2)k).
{ intros k Ne;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(evaluate_invariants _ _ _ _ Run4)as(D4' &_&B4&_).
destruct(evaluate_invariants _ _ _ _ E5)as(D5&_&B5&_).
assert(R5:P x5).
{ refine(YxN x2 x5 h stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L R2 _ _ Before After).
- constructor.
+unfold Yn;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
+unfold Yn;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence.
+unfold stop,Yac;apply aligned_align.
+lia.
+apply RestG;discriminate.
+apply RestG;discriminate.
+exact(eq_trans D5 D4').
+exact(eq_trans B5 B4).
+exact Keep.
- intros k In;apply RestG;destruct In as[<-|[<-|[<-|[]]]];discriminate. }
eapply(Move t4);[reflexivity|].
assert(K5:Ya x5(strlit "k")(YE bs))by(unfold Ya;rewrite Names;unfold x4;lk;exact K2).
refine(YhYF e x2 t4 _ _ _ _ _ Pair2 _).
refine(YhYF x2 x5 t4 _ _ _ _ _ _ _).
+split.
2:{ intros own R0 b len x Reg Low Cell.
destruct R0 as(h0&_&_&_&Ptr0&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
assert(Ptr:Yn x2 h).
{ unfold Yn;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp. }
unfold Yn in Ptr0,Ptr;rewrite Ptr in Ptr0;injection Ptr0 as<-.
specialize(Bounds b len Reg);unfold YD in Cell;apply Keep;lia. }
intros owns R0;exists owns;split;[|auto].
refine(YuI x2 x5 _ _ _ _ _ owns h stop R0 _).
constructor.
*unfold Yn;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
*unfold Yn;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence.
*unfold stop,Yac;apply aligned_align.
*lia.
*apply RestG;discriminate.
*apply RestG;discriminate.
*exact(eq_trans D5 D4').
*exact(eq_trans B5 B4).
*exact Keep.
+exact(YhYH start x5 t4(strlit "jset") [Var Local(strlit "v")]ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(Y8 _ _ _ _(lrs _ _ _ _ _ _ L5(l_seql _ _ _))))) (or_introl eq_refl)Before After K5 R5 Rest).
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
End Qc8G.
Module Qc8H.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaD QlK Qfa Qbf Qlu QbZD QCm QbO9 Qtq QMm QbO7 QFa QbIn Qbbe QbO6 QbIq QbOa QbIp Qas QZ QT Q9Y Qa4 QD2 Qvo Qaa Qap QFc QgJ QaE QaV Qfp QsI QQ Qba Qzo Qf2 Qx7 Qac QbO QdF Qk2 QJ Qaj Qfz QbhL Qb5m QY Qnc QaR QN QzW SiteTracker QG QMy Qkh Qaz Qbz Qae Qad.
Import Qc8E Qc8G Qab Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YhYJ {F}(h x:state 64 F)bs tx msg fence first ev rec addr:=protected_regions h x bs tx msg fence first/\cellP x ev rec addr(memory h addr).
Lemma YhYK {F}(h x y:state 64 F)bs tx msg fence first ev rec addr:Yj y=Yj x ->YhYJ h x bs tx msg fence first ev rec addr ->YhYJ h y bs tx msg fence first ev rec addr.
Proof.
intros E(R&C);exact(conj(protected_frame h x y _ _ _ _ _ E R) (cellP_data x y ev rec addr _(f_equal(@Yx _)E)C)).
Qed.
Lemma YhYL {F}(s t:state 64 F)bs tx msg fence first: (forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->Yfz s t bs tx msg fence first ->protected_regions s t bs tx msg fence first.
Proof.
intros Keep Reg;split;[exact Reg|].
intros owns(hp&_&_&_&_&_&Bound&_&_&_&_&_&_&_&_&_&_&_&_&Bounds)b len x O Low Cell.
specialize(Bounds b len O);unfold YD in Cell;change(w2n hp<=scratchStart)in Bound;apply Keep;lia.
Qed.
Theorem YhYM {F}(start h t:state 64 F)bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ev rec kb r addr:let builder:=BuilderKeyBuffer buf in let Q:=fun x=>YbN x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in mapped start ->reached QG.entry_call start(Yh guestFn_op_tstore)h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YDg ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+32<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx -> (forall tab,Yl h tx 64=Word tab ->w2n log+YP<=w2n tab) ->scratchStart<=w2n rec ->Ye0 ev rec addr ->cellP h ev rec addr(memory h addr) ->Q h ->evaluate(Yh guestFn_op_tstore,h)=(r,t) ->Yah r ->YhYJ h t bs tx msg fence first ev rec addr.
Proof.
intros builder Q M0 Site Rh Ev Fr Gap Kb Low Kgap KeyGap After Sk Order Floor Lo Clear Live Rows Run Good.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Rows as(_& (_&_&_& (hp0&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_) &_& (hp&_&_&_&_&_&Max&_&TxEnd&FM&MF&FH&_&_&_&_&_&_&_&Bnd) &_) &_).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Fit:w2n kb+32<=scratchStart)by(change scratchStart with 2952790016;change(w2n Yy)with 2952790016 in Max;lia).
assert(Adr:YD tx 72(tx+n2w 64)%w)by(unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
assert(Tx:forall a,YfyX bs pl rows n bo arr tx log builder fence first kb a ->w2n a+8<=scratchStart)by(intros a(_&_&_&b&len&Rg&Cell);pose proof(Bnd b len Rg);unfold YD in Cell;change scratchStart with 2952790016;change(w2n Yy)with 2952790016 in Max;lia).
set(P:=fun x=>Q x/\protected_regions h x bs tx msg fence first/\(forall a,YfyX bs pl rows n bo arr tx log builder fence first kb a ->memory x a=memory h a) /\cellP x ev rec addr(memory h addr)).
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx E D B(Rx&PairX&Slot&Current).
split;[|split].
2:{ refine(YhYF h x y _ _ _ _ _ PairX _).
apply YhYL;[intros;now rewrite(f_equal fst E:memory y=memory x)|].
intros owns Rt;exists owns;split;[|auto].
apply(Yji x y _ _ _ _ _ owns Rt D B);intros;rewrite ?(f_equal fst E:memory y=memory x), ?(f_equal snd E:globals y=globals x);reflexivity. }
2:{ split;[rewrite(f_equal fst E:memory y=memory x);exact Slot|exact(cellP_data x y ev rec addr _ E Current)]. }
refine(YzW x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After _ Rx).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;rewrite(f_equal fst E:memory y=memory x);reflexivity. }
assert(Out:P t);[|exact(conj(proj1(proj2 Out))(proj2(proj2(proj2 Out))))].
assert(Id:protected_regions h h bs tx msg fence first)by(split;[intros owns Rt;exists owns;auto|intros;reflexivity]).
refine(Y1j(Yh guestFn_op_tstore)h P Move YLJ _ M tstore_checked r t(conj Rows(conj Id(conj(fun _ _=>eq_refl)Live)))Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here.
unfold YLJ in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:YAS f=true \/f=strlit "charge_gas").
{ unfold Yux in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcN f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply Ytz;intros x b ls rt o z At(Rx&PairX&Slot&Current)En Body Flow.
destruct(YDF _ h x ev rec M Fr site f args Stack Here x b ls rt o z At(conj(proj1(proj1 Current))(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(StackZ&Keys&LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split;[|split].
2:{ refine(YhYF h x z _ _ _ _ _ PairX _).
apply YhYL;[exact LowW|].
intros owns Rt;exists owns;split;[|auto].
pose proof Rt as(top&_&_&_&Ptr&A&Lim&_).
refine(YuI x z _ _ _ _ _ owns top top Rt _).
constructor;[exact Ptr|unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|].
intros a End;apply LowW;exact(N.le_trans _ _ _ End Lim). }
2:{ split;[intros i Hi;rewrite LowW by exact(Tx i Hi);exact(Slot i Hi)|].
exact(YD9 _ h ev rec addr _ M Fr Gap(proj1 Clear)site f args Stack Here x b ls rt o z At Current En Body Flow). }
pose proof Rx as(_& (_&_&_&_&_& (top&_&_&_&Ptr&A&Lim&_) &_) &_).
refine(YxN x z top top bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Rx _ _ Before After).
+constructor;[exact Ptr|unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|].
intros a End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+intros key In;destruct En as(vs&_&Lookup&_).
pose proof(path_mapped _ _ _ _ M At)as Mx;rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(YbM key 7 f((proj1(forallb_forall _ _))Check f(YCc f Stack))vs b ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body).
- intros x b ls rt o z At W(vs&A&Lk&_)Body Flow.
pose proof(Ydb _ _ _ _(proj1 M)At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(Move x z(path_mapped _ _ _ _ M(Y8 _ _ _ _ At)) (Yb3 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x))z o C Body)D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx&PairX&Slot&Current)En Body Flow.
destruct(Yxe guestFn_op_tstore h x z site args b ls rt o kb ltac:(unfold YFa;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split;[exact(Y5j x z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L kb Low Kgap Before After G D B Words Rx)|split].
+refine(YhYF h x z _ _ _ _ _ PairX _).
pose proof Rx as(_& (_&_&_&_&_&RM&_) &_).
split.
2:{ intros extra Rt base len a O Above Cell;unfold YD in Cell.
destruct Rt as(_&_&_&_&_&_&_&BTp&TFp&FMp&_).
apply Words;right;lia. }
intros extra Rt.
set(owns:=fun b len=>extra b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 x bs tx msg fence first owns)by exact(YrV x bs tx msg fence first extra _ Rt RM).
exists owns;split;[|intros;now left].
pose proof RO as(top&_&_&_&Ptr&A&Lim&_).
refine(Yglv x z bs tx msg fence first top top owns kb 32 RO Ptr _ A(conj(N.le_refl _)Lim) (or_intror Kgap)ltac:(lia)_ _ _ D B Words).
*unfold Yn;now rewrite G.
*exists(n2w 88),(w2n bs+80-88);split;[right;left;left;unfold YbE;right;right;right;right;right;split;reflexivity|change(w2n(n2w 88:word 64))with 88;lia].
*now rewrite G.
*now rewrite G.
+split.
*intros i Hi;rewrite Words by exact(proj1 Hi);exact(Slot i Hi).
*assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a)by(intros;apply Words;right;lia).
exact(YOS x z ev rec addr _ Fr Gap(proj1(proj2(proj2 Clear)))Current(YKu x z ev rec Fr Gap ltac:(intros;now rewrite G)High(proj1 Current))High).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx&PairX&Slot&Current)En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(YeW8 h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt M Rh Ev Fr Kb Fit64 At Here En)as(_&_&G).
pose proof(Ydb _ _ _ _(proj1 M)At)as C.
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory x a).
{ intros a A;exact(YfhC h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow a ltac:(lia)). }
pose proof(YOS x z ev rec addr _ Fr Gap(proj1(proj2(proj2 Clear)))Current(YKu x z ev rec Fr Gap(Yfh8 x z args b ls rt o C En Body)High(proj1 Current))High)as End.
assert(Quiet:YeU(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(ret& ->).
pose proof(QzW.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En YeW9)as ->.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Site(Y8 _ _ _ _ At))as Hit.
destruct(Yfwu start en z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ret M0(reached_child _ _ _ _ _ _ Hit(Qk2.call_child _ _ _ _ _ _ _ Here En))Order KeyGap After ltac:(rewrite G;exact Sk) (fun tab F0=>Floor tab(eq_trans(eq_sym(Slot(tx+n2w 64)%w(YfyY bs pl rows n bo arr tx log builder fence first kb _ Kgap Before KeyGap After TxEnd(or_introl Adr))))F0))So(Yc2 x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx)Body)as(Rz&PairEn&Keep).
split;[exact Rz|split].
+refine(YhYF h x z _ _ _ _ _ PairX _).
refine(YhYF x en z _ _ _ _ _ _ _).
{ split;[|intros;reflexivity]. intros owns Rt;exists owns;split;[exact(YVh x en _ _ _ _ _ owns eq_refl Rt)|auto]. }
exact(YhYI start en z bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret M0(reached_child _ _ _ _ _ _ Hit(Qk2.call_child _ _ _ _ _ _ _ Here En))Order KeyGap After ltac:(rewrite G;exact Sk)So(Yc2 x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx)Body).
+split;[|exact End].
intros i Hi;pose proof Hi as(_&KeyAway&Away&b0&len&Rg&Cell).
exact(eq_trans(Keep b0 len i Rg Cell Away KeyAway)(Slot i Hi)).
Qed.
End Qc8H.
Module Qc8I.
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
Import Qhr QcD QD4 QYN Qju QCm Qhe QyT QbNd QFa QE5 QbVy QbOa Qc8E Qc8H Qas QZ QT Qag QU QZl QgH QdX QRA QKZ QazB QazA QD2 QKm Qvo QaF Qap QazD Qzs QaE Qaxd QaV Qfp QQ Qbc Qx7 Qac Qai Qay Qct Qaf Qc4 QJ Qab Qaj QtD Qgz QY Qaxc QN QJ8 Qdu QG Qao QaT QfP Qae QdB.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Theorem YhYN input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Ya9 s ev rec ->Yb7 s tx ->FLOOKUP(globals s)YeE=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->eval s Yar=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) ->Ye0 ev rec addr ->Yfq ev rec addr ->cellP s ev rec addr(memory s addr) -> (exists w q,Yay s w q/\Yay t w q) /\ protected_regions s t bs tx msg fence first/\memory t addr=memory s addr.
Proof.
intros D start main builder M Base Sys Path Time U P After Fr Gap Lo Live Fields K0s Kpl PL(ws&cache&items&Work&PW&Placed&Loc&Prefix&Sep&Rows)Fetch Call Clear Hand Cell.
assert(Floor:forall tab,Yl s tx 64=Word tab ->w2n log+YP<=w2n tab).
{ intros tab Slot;pose proof(Fields(Build_record_table 64 52 56 8)tab ltac:(cbn;auto 10)Slot);lia. }
pose proof Rows as(_& (_&_&_& (_&_&_&_&_&_& (_&_&_&_&_&_&Journal&_) &_) &_&R&_) &_).
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof R as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_&_&_&_&_&Bnd).
pose proof(YfT input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YJz input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
destruct(YeWY input ctxt s0 k sys lower D Sys Time U P)as(key&log0&bo0&KeyGap&_&_&Globals).
destruct(Globals _ _ Path)as(J&Cap&Sk).
rewrite Journal in J;injection J as<-.
destruct(All _ _ Path)as(_&K0);rewrite K0 in Sk;injection Sk as<-.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YHw;constructor]. }
destruct(YJc start sys Qc4.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)YeE=Some(ValWord kb0)).
{ rewrite(proj2(Yaf _ _ Stable _ _ _ _(YN _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
rewrite K0s in Key;injection Key as<-;rename K0s into Key.
destruct(YM5 input ctxt s0 k s D Site)as(bs' &kb' &_&B&K&Hi).
rewrite Bs in B;injection B as<-;rewrite Key in K;injection K as<-.
assert(Low88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
split.
{ exists ws,cache;split;[exact(proj1 Prefix)|].
set(Post:=Ycm t ws bs/\YbV t ws cache kb bs pl rows n bo arr tx log builder msg fence first).
set(Q:=fun x:state 64 HostMemory.HostMemory=>memaddrs t=memaddrs x ->be t=be x -> (forall name,List.In name Ynv ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) -> (forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->Post).
assert(KeepQ:forall x y,YW3 x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y Frame W H Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];destruct Frame as[Eq|(_&D' &B' &K' &_)];try assumption.
- exact(f_equal(@memaddrs 64 _)Eq).
- exact(f_equal(@be 64 _)Eq).
- now rewrite(f_equal(@globals 64 _)Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:YbN t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items/\Q t/\Ya9 t ev rec).
2:{ destruct Result as(_&Qt&_);exact(proj1(proj2(Qt eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl)))). }
refine(Yfvr Q KeepQ main sys s t ev rec 93 bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ltac:(cbn;auto 9)Path Fetch(path_mapped _ _ _ _ M Site)Fr Gap Lo Before After _ Call).
intros h y r Hit Eq Body Good.
pose proof(Yc2 s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as H.
pose proof H as(_& (_&_&_&_&_&Rh&_) &_).
pose proof(YRM h bs pl rows n bo arr tx log builder msg fence first kb Low88 Hi)as Apart.
pose proof(YRO h bs pl rows n bo arr tx log builder msg fence first ev kb(YRN h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
pose proof(YiU s h ev rec(f_equal(@Yx _)Eq)Live)as Stack.
pose proof(f_equal(@globals 64 _)Eq:globals h=globals s)as G.
assert(F:forall tab,Yl h tx 64=Word tab ->w2n log+YP<=w2n tab).
{ unfold Yl;rewrite(f_equal(@memory 64 _)Eq:memory h=memory s);exact Floor. }
destruct(YfyZ start h y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ev rec kb r M(reached_trans _ _ _ _ _ _ Sys Hit)Ready(proj1 Stack)Fr Gap ltac:(rewrite G;exact Key)Low88 ltac:(lia)KeyGap After ltac:(rewrite G;exact K0)Order F Stack H Body Good)as(Ry&Py&Saved&St).
split;[exact Ry|split;[|exact St]].
destruct(YgKB start h y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ev rec kb r ws cache ltac:(lia)ltac:(lia)Sep(conj(Ypg s h ws bs Eq Placed) (YcV s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix))M(reached_trans _ _ _ _ _ _ Sys Hit)Ready(proj1 Stack)Fr Gap ltac:(rewrite G;exact Key)Low88 ltac:(lia)KeyGap After ltac:(rewrite G;exact K0)Order F Stack H Body Good)as(Py0&Cy).
intros Dm Byte Keys Words.
assert(Ws:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals y)(strlit "ws")).
{ rewrite(Yao _ _(proj1 ws_pointer_after_init) (Yz,s)(proj1 Ms)eq_refl _ _ Call).
pose proof(proj1 Prefix)as(_&_&_&_&_&Ws&_).
pose proof(proj1 Cy)as(_&_&_&_&_&Wy&_).
exact(eq_trans Ws(eq_sym Wy)). }
split.
- apply(Yhg y t ws bs cache kb pl rows n bo arr tx log builder msg fence first Cy Py0).
intros;apply Words;assert(LimHp:w2n hp<=scratchStart)by exact Top;lia.
- exact(YzN ws cache kb bs pl rows n bo arr tx log builder msg fence first y t Keys Ws Dm Byte Words Cy).
}
set(op:=93).
rename Key into Kbuf.
assert(Byte:List.In op YDf)by(unfold op;cbn;auto 9).
set(en:=Ya2 s(n2w op)).
pose proof(Yjn _ sys s t _(proj1 Ms)Path Fetch Call)as Dispatch.
assert(BodyCell:forall h y r,reached main sys(Yh(YuP op))h ->Yj h=Yj s ->evaluate(Yh(YuP op),h)=(r,y) ->Yah r ->YhYJ s y bs tx msg fence first ev rec addr).
{
intros h y r Hit Eq Body Good.
change(reached main sys(Yh guestFn_op_tstore)h)in Hit.
change(evaluate(Yh guestFn_op_tstore,h)=(r,y))in Body.
pose proof(Yc2 s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as H.
pose proof H as(_& (_&_&_&_&_&Rh&_) &_).
pose proof(YRM h bs pl rows n bo arr tx log builder msg fence first kb Low88 Hi)as Apart.
pose proof(YRO h bs pl rows n bo arr tx log builder msg fence first ev kb(YRN h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
pose proof(YiU s h ev rec(f_equal(@Yx _)Eq)Live)as Stack.
pose proof(f_equal(@globals 64 _)Eq:globals h=globals s)as G.
assert(F:forall tab,Yl h tx 64=Word tab ->w2n log+YP<=w2n tab).
{ unfold Yl;rewrite(f_equal(@memory 64 _)Eq:memory h=memory s);exact Floor. }
assert(Mem:memory h=memory s)by exact(f_equal(@memory 64 _)Eq).
assert(Ch:cellP h ev rec addr(memory h addr))by(rewrite Mem;exact(cellP_data s h ev rec addr _(f_equal(@Yx _)Eq)Cell)).
destruct(YhYM start h y bs pl rows n bo arr tx first log(n2w 0)address buf msg fence first lo items ev rec kb r addr M(reached_trans _ _ _ _ _ _ Sys Hit)Ready(proj1 Stack)Fr Gap ltac:(rewrite G;exact Kbuf)Low88 ltac:(lia)KeyGap After ltac:(rewrite G;exact K0)Order F Lo Clear Ch H Body Good)as(Reg&Cy).
split;[|now rewrite Mem in Cy].
refine(YhYF s h y _ _ _ _ _(protected_frame s s h _ _ _ _ _ Eq _)Reg).
split;[intros owns Q;exists owns;auto|intros;reflexivity]. }
clear - en op main BodyCell Ms Dispatch Fetch Call Byte Fr Gap Lo Hand.
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->YhYJ s z bs tx msg fence first ev rec addr).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YBO main sys en z op _ _ ret(YIc op Byte)(YIb op Byte)(proj1 Ms)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(YhYK s y z _ _ _ _ _ _ _ _ Fin(BodyCell h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YBN main sys en z op _ _ exn(YIc op Byte)(YIb op Byte)(proj1 Ms)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exact(YhYK s y z _ _ _ _ _ _ _ _ Fin(BodyCell h y _ Visit Eq Eval eq_refl)). }
destruct(Yaz YA Yz s)as(kk&W).
destruct(YhL s t(n2w op)kk(proj1 Ms)Fetch Call W)as(z&j&WorkDispatch& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Action z _ Run Logic.I)as(Reg&_&_&Keep).
split;[exact(protected_frame s z(set_locals(locals s)z)_ _ _ _ _ eq_refl Reg)|exact Keep].
- destruct(Action z _ Run eq_refl)as(Reg&Lz&_&Az);pose proof(YI _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(Ypr entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
split.
+refine(protected_frame s u t _ _ _ _ _ End _).
refine(YhYF s z u _ _ _ _ _ Reg _).
destruct(Yvn entry u ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Body)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
apply YhYL;[intros;apply Words;lia|].
intros owns O;exists owns;split;[|auto].
pose proof O as(hp&_&_&_&Hp&Al&Max&_).
refine(YuI z u _ _ _ _ _ owns hp hp O _).
constructor;[exact Hp|unfold Yn;rewrite Keys by(apply in_or_app;left;cbn;tauto);exact Hp|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;apply in_or_app;left;cbn;tauto|apply Keys;apply in_or_app;left;cbn;tauto|exact Dom|exact Be|].
intros loc EndA;apply Words;change(w2n hp<=scratchStart)in Max;lia.
+rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 addr Hand);exact Az.
Qed.
End Qc8I.
Module Qc8J.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import Qwr SiteTracker QaV Qaz Qbz Qba Qk2 QJ QT QQ QaT QN QaE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QD2 Qap.
Import QbIn QbIp Qtq Qzk Qdx Qfz QbCY Qbf Qzo QsI Qaj.
Import Qgp QeY Qfa Qaa QFc.
Import Qac QZ QbIq Qfp Qkh QbD QdU Qak.
Import ListNotations.
Lemma YhYO {F}(x y:state 64 F)ev rec l:Yx y=Yx x ->placeP x ev rec l/\Yad x ev ->placeP y ev rec l/\Yad y ev.
Proof. intros E(A&B);exact(conj(placeP_data x y ev rec l E A)(Yem x y ev E B)). Qed.
Lemma YhYP {F}(x z:state 64 F)ev rec l:YH ev ->w2n rec+104<=w2n ev ->placeP x ev rec l/\Yad x ev -> (forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) -> (forall a,scratchStart<=w2n a ->memory z a=memory x a) ->placeP z ev rec l/\Yad z ev.
Proof.
intros Fr Gap((Live&Pl&Cell) &Buf)Keys Words.
pose proof(YcS x ev rec Live)as Lo.
assert(Same:forall i,i<=232 ->Yl z ev i=Yl x ev i).
{ intros i I;unfold Yl;apply Words;destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- split;[exact(YKu x z ev rec Fr Gap Keys(fun a K=>Words a ltac:(lia))Live)|split].
+intros base cap E D;rewrite Same in E,D by lia;exact(Pl base cap E D).
+now rewrite Same by lia.
- apply(YjP x z ev);[apply Keys;cbn;tauto|intros i I;apply Same;unfold Yn8 in I;lia|exact Buf].
Qed.
Theorem YhYQ {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb l r:mapped h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YDg ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals h)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals h)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->placeP h ev rec l/\Yad h ev ->evaluate(Yh guestFn_op_tstore,h)=(r,t) ->Yah r ->placeP t ev rec l/\Yad t ev.
Proof.
intros M Rh Ev Fr Gap Kb Fit Before After J Cap Sk Order Live Run Good.
refine(YfIB(Yh guestFn_op_tstore)h(fun x=>placeP x ev rec l/\Yad x ev) (fun x y H _ _ W=>YhYO x y ev rec l H W)YLJ _ M tstore_checked r t Live Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here.
unfold YLJ in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:YAS f=true \/f=strlit "charge_gas").
{ unfold Yux in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcN f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply Ytz;intros x b ls rt o z At(Bank&Meter)En Body Flow.
split;[exact(Y8o _ h ev rec l M Fr Gap site f args Stack Here x b ls rt o z At Bank En Body Flow)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1 Bank))as(Ex&Cur&Empty&Sx).
unfold YcN in Stack;repeat rewrite orb_true_iff in Stack;destruct Stack as[[Slot|Pop]|Push].
+exact(YdcJ x z f args b ls rt ev o Slot Mx Ex En Body Meter).
+apply bool_decide_spec in Pop;subst f.
assert(Fn:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(_vs&_&Look&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
exact(YdcK(set_locals ls(dec_clock x))z ev o Mx Fr Ex Body Flow(Yem x _ ev eq_refl Meter)).
+apply bool_decide_spec in Push;subst f;destruct(YFr x args b ls rt(proj1 Mx)En)as(-> &Width).
exact(YdcL(set_locals ls(dec_clock x))z ev o Mx Fr Ex Sx Width Body Flow(Yem x _ ev eq_refl Meter)).
- intros x b ls rt o z At W(vs&A&L&_)Body Flow.
pose proof(Ydb _ _ _ _(proj1 M)At)as C;rewrite C in L.
pose proof(Yb3 8 f Ch vs b ls rt L(set_locals ls(dec_clock x))z o C Body)as D.
exact(YhYO x z ev rec l D W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At W En Body Flow.
destruct(Yxe guestFn_op_tstore h x z site args b ls rt o kb ltac:(unfold YFa;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
apply(YhYP x z ev rec l Fr Gap W);[intros k _;now rewrite G|].
intros a A;exact(Words a(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At W En Body Flow.
apply(YhYP x z ev rec l Fr Gap W).
+exact(Yfh8 x z args b ls rt o(Ydb _ _ _ _(proj1 M)At)En Body).
+assert(Fit64:w2n kb+32<=dimword 64)by(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia).
exact(YfhC h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow).
Qed.
End Qc8J.
Module Qc8K.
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
Import QfY Qas QT Qee QaF QaV Qx8 QQ QbF Qbu Qbc Qay QJ QN Qao Qvx Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Import QKZ QD2 QKm FirstDirectRows Qzk Qap QaJ Qbz Qaz QaE Qba.
Import Qaj Qab QgH QfP QbTa Qc8J Qfp QbD QIo Qb1 QwK QZ Qaa.
Theorem YhYR {F}(s t:state 64 F)ev rec l bs pl rows n bo arr tx log builder msg fence first kb:mapped s ->YH ev ->w2n rec+104<=w2n ev ->placeP s ev rec l/\Yad s ev ->Yak s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->FLOOKUP(globals s)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->eval s Yar=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) ->placeP t ev rec l/\Yad t ev.
Proof.
intros Ms Fr Gap Live R Kb Lo Hi Before After J Cap Sk Order Fetch Run.
pose proof R as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&_).
change(w2n Yy)with scratchStart in Top.
assert(Fit:w2n kb+32<=scratchStart)by lia.
assert(Fn:FLOOKUP Yi(strlit "op_tstore")=Some([],(Yh guestFn_op_tstore,One)))by(vm_compute;reflexivity).
set(h:=set_locals FEMPTY(dec_clock(Ya2 s(n2w 93)))).
pose proof(YgW s h _ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as Rh.
pose proof(YRM h bs pl rows n bo arr tx log builder msg fence first kb Lo Hi)as Apart.
pose proof(YRO h bs pl rows n bo arr tx log builder msg fence first ev kb(YRN h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
assert(Action:forall z r,evaluate(dispatcher,Ya2 s(n2w 93))=(r,z) ->Yah r ->placeP z ev rec l/\Yad z ev).
{ intros z r Step Good.
refine(YAT(Ya2 s(n2w 93))z _ _ _(fun x=>placeP x ev rec l/\Yad x ev)r tstore_route(Yx4 _ _ Fn)eq_refl Ms _ _ Step Good).
- intros x y Eq;exact(YhYO x y ev rec l Eq).
- intros y o Body Flow.
exact(YhYQ h y bs pl rows n bo arr tx log builder msg fence first ev rec kb l o Ms Ready(proj1(proj1(proj1(proj1 Live))))Fr Gap Kb Fit Before After J Cap Sk Order Live Body Flow). }
split.
2:{ refine(proj2(Ydct s t ev rec _ Fetch Ms Fr Gap(conj(proj1(proj1(proj1 Live)))(proj2 Live))_ Run)).
intros z r Step Good;destruct(Action z r Step Good)as((St&_) &Buf);exact(conj(proj1 St)Buf). }
set(en:=Ya2 s(n2w 93)).
rename Ms into M;rename Run into Call.
destruct(Yaz YA Yz s)as(kk&W).
destruct(YhL s t(n2w 93)kk(proj1 M)Fetch Call W)as(z&j&Cost& [(rv&Run& -> &_)|(exn&h0&Run&Handler&H&_)]).
- exact(proj1(Action z _ Run Logic.I)).
- destruct(proj1(Action z _ Run eq_refl))as(Lz&Pz&Lxz);pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(Ypr entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 _)End).
assert(Fk:forall q,List.In q[8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep2;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(YeG u t ev rec(f_equal(@Yx _)End)(YdzT entry u ev rec err v Mz Fr Gap Lz Arg Body))|].
split.
+intros b1 c1 Bb Cc;unfold Yl in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Pz b1 c1 Bb Cc).
+unfold Yl;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.
End Qc8K.
Module Qc8L.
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
Import Qlu QmW Qas QT QaF Qaa QfB QQ QaH Qbu Qbc QwM QJ QN QaT Qap Qau QeY Qc8E Qc29 QtB QdM Qmi Qey QBh Qgb Qs7 Qfp Qgp Qae.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Import Qlu.
Theorem YhYS {F}(s t:state 64 F)root stack ev rec tail l bs tx msg fence first hp:mapped s ->evaluate(Yz,s)=(None,t) ->nested_frames root stack((ev,rec)::tail) ->Yn s hp ->xinv ev rec tail l s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yfz s t bs tx msg fence first -> (forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,YeY s p b len ->forall x,YD b len x ->memory t x=memory s x) ->placeP t ev rec l ->Yeu s t ev rec -> (forall x,YeP s ev x ->scratchStart<=w2n x ->memory t x=memory s x) ->rj_inv s ev rec tail l bs tx msg fence first t.
Proof.
intros M Run N Hp(Stack&Pack&_) (owns&R&Own)Pass Heap(Exec&Place)Obs Hot.
pose proof Pack as(Act&Tl&_).
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_).
assert(High:forall x,w2n ev+280<=w2n x ->memory t x=memory s x).
{ intros x H;apply Obs;split;[now right|intro E;rewrite E in H;rewrite Yq in H by(pose proof(w2n_lt ev);lia);lia]. }
assert(Keep:forall p r,List.In(p,r)((ev,rec)::tail) ->forall x,YeP s p x ->memory t x=memory s x).
{ intros p r I x Cell.
assert(Full:YcG s p r)by exact(Yf96 s ev rec tail Act Tl p r I).
assert(Pr:YH p).
{ destruct I as[E|I];[injection E as<- <-;exact Fr|exact(proj2(Ymh _ _ _ _ _ N p r I))]. }
destruct(Yf8p s p r hp(YfC s p r Full)Hp Pr x Cell)as[H|H].
- destruct(YLi s p r hp x(YfC s p r Full)Pr Hp Cell H)as(b&len&Seg&C).
exact(Heap p r I b len Seg x C).
- destruct I as[E|I].
+injection E as<- <-;apply Hot;[exact Cell|pose proof(YcS s ev rec Stack);lia].
+destruct(Ymh _ _ _ _ _ N p r I)as(A&_);apply High;lia. }
split.
- split;[exact Exec|split;[|exact Place]].
exact(YV8 s t root stack ev rec tail hp N Pack Hp D(YhOj s t M Run) (Keep ev rec(or_introl eq_refl))High(fun p r b len I=>Heap p r(or_intror I)b len)).
- split;[|exact Obs].
destruct(Pass owns R)as(more&T&Add).
exists more;split;[exact T|].
intros p r I b len Seg.
pose proof(YfHP s t p r b len(Yf96 s ev rec tail Act Tl p r I)(Keep p r I)Seg)as Old.
destruct(Own p r I b len Old)as(O&B);exact(conj(Add b len O)B).
Qed.
Theorem YhYT {F}(s t:state 64 F)root stack ev rec tail l bs tx msg fence first hp:mapped s ->evaluate(Yz,s)=(None,t) ->nested_frames root stack((ev,rec)::tail) ->Yn s hp ->xinv ev rec tail l s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->protected_regions s t bs tx msg fence first ->placeP t ev rec l ->Yeu s t ev rec -> (forall x,YeP s ev x ->scratchStart<=w2n x ->memory t x=memory s x) ->rj_inv s ev rec tail l bs tx msg fence first t.
Proof.
intros M Run N Hp Inv Chain(Pass&Safe)Place Obs Hot.
refine(YhYS s t root stack ev rec tail l bs tx msg fence first hp M Run N Hp Inv Chain Pass _ Place Obs Hot).
destruct Chain as(owns&R&Own);intros p r I b len Seg x Cell.
destruct(Own p r I b len Seg)as(A&B).
exact(Safe owns R b len x A B Cell).
Qed.
End Qc8L.
Module Qc8M.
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
Import QYN QbNd QE5 Qc8E Qas QZ QT Qag QZl QRA QazB QazA QD2 QaF Qap QazD Qzs QaE Qaxd Qfp QQ Qbc Qac Qai Qct Qaf Qc4 QJ Qab QY Qaxc QN QG QaT QdB Qaa Qc8I QbTa Qc8K Qc8L QbYz QVS QfB QwM Qee QtB QbD Qbu.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Theorem YhYU input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb root stack tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Ya9 s ev rec ->Yb7 s tx ->FLOOKUP(globals s)YeE=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->eval s Yar=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) ->nested_frames root stack((ev,rec)::tail) ->YdU s ev ->rj_inv s ev rec tail l bs tx msg fence first s ->Yad s ev ->rj_inv s ev rec tail l bs tx msg fence first t/\Yad t ev.
Proof.
intros D start main builder M Base Sys Path Time U P After Fr Gap Lo Live Fields K0s Kpl PL Layout Fetch Call N Align(X&C&_)Buf.
pose proof Layout as(ws&cache&items&Work&PW&Placed&Loc&Prefix&Sep&Rows).
assert(Floor:forall tab,Yl s tx 64=Word tab ->w2n log+YP<=w2n tab).
{ intros tab Slot;pose proof(Fields(Build_record_table 64 52 56 8)tab ltac:(cbn;auto 10)Slot);lia. }
pose proof Rows as(_& (_&_&_& (_&_&_&_&_&_& (_&_&_&_&_&_&Journal&_) &_) &_&R&_) &_).
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof R as(hp&_&_&_&Hp&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_&_&_&_&_&Bnd).
pose proof(YfT input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YJz input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
destruct(YeWY input ctxt s0 k sys lower D Sys Time U P)as(key&log0&bo0&KeyGap&_&_&Globals).
destruct(Globals _ _ Path)as(J&Cap&Sk).
rewrite Journal in J;injection J as<-.
destruct(All _ _ Path)as(_&K0);rewrite K0 in Sk;injection Sk as<-.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YHw;constructor]. }
destruct(YJc start sys Qc4.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)YeE=Some(ValWord kb0)).
{ rewrite(proj2(Yaf _ _ Stable _ _ _ _(YN _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
rewrite K0s in Key;injection Key as<-;rename K0s into Key.
destruct(YM5 input ctxt s0 k s D Site)as(bs' &kb' &_&B&K&HiKey).
rewrite Bs in B;injection B as<-;rewrite Key in K;injection K as<-.
assert(Low88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof X as(Exec&Packet&Place).
destruct(YhYR s t ev rec l bs pl rows n bo arr tx log builder msg fence first kb Ms Fr Gap(conj(conj Exec Place)Buf)R Key Low88 ltac:(lia)Before After Journal Cap K0 Order Fetch Call)as(Post&Bt).
destruct(YgF8 s t ev rec bs pl rows n bo arr tx log builder msg fence first kb Ms Fr Gap(conj Exec Align)R Key Low88 ltac:(lia)Before After Journal Cap K0 Order Fetch Call)as((_&Obs) &_).
split;[|exact Bt].
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
change(w2n hp<=scratchStart)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1 Packet)as Full.
assert(KeepOwned:forall x,YeP s ev x ->scratchStart<=w2n x ->protected_regions s t bs tx msg fence first/\memory t x=memory s x).
{ intros x Own High.
destruct(YGF s root stack ev rec tail l hp N X Hp Top x Own High)as(Cls&Hand&Unt&Rx&Cell).
assert(Skip:x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct(YAd s ev rec hp x(YfC s ev rec Full)Fr Hp Own)as[H|H];[change(w2n hp<=scratchStart)in Top;lia|].
destruct H as[H|[->| ->]];split;intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia. }
exact(proj2(YhYN input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb x D M Base Sys Path Time U P After Fr Gap Lo(proj1(proj1 X))Fields Key Kpl PL Layout Fetch Call(conj Cls(conj Unt(conj Rx Skip)))Hand Cell)). }
refine(YhYT s t root stack ev rec tail l bs tx msg fence first hp Ms Call N Hp X C _ Post Obs(fun x A H=>proj2(KeepOwned x A H))).
destruct Full as(tab&keys&nodes&ord&max&size&stride&Name&_).
refine(proj1(KeepOwned(ev+n2w 88)%w _ ltac:(rewrite Off by lia;change(scratchStart<=w2n ev)in Pf;lia))).
left;exists tab;split;[exact Name|now left].
Qed.
End Qc8M.
Module Qc8N.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QmW QeD QmB Qiq Qbs0 QE5 QbWs QcE Qas QZ QT Qan QaF Qcm FrameIterationWork Qa3 QbS Qam QaG Qah Qcj Qzs Qbp QaP QQ QaH Qb7 Qac Qai Qay QlP QJ Qab QY QN QG Qao QdB.
Import QbvR Qc8M Qeb QbYO QZl Qaw QaE QaT.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import Ast.
Import ListNotations.
Lemma YhYV input ctxt s0 k lower sys head x y j pc edge kb bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->lower<=clock y ->let Head:=Ygn start bs pl rows n bo arr tx log buf address msg fence first lo in Head(dec_clock x) ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->lower<=edge ->edge<clock x ->YAK start head bs pl rows n bo arr tx log buf address msg fence first lo edge ->Yrj head edge ->Yb7 x tx ->YlF x ->FLOOKUP(globals x)YeE=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb -> ~YbS(dec_clock x)y j ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->eval(Ybp(YaZ(dec_clock x))pc)Yar=Some(ValWord(n2w 93)) ->Head y/\Yb4 start y.
Proof.
intros D start U P main Sys Path TimeSys Floor Before After Past On Step Time Head Live Bx W Le Strict Prior Credit Fields Meter Key Kpl PL Layout NC Pc Fetch.
destruct(Prior x Past On Strict)as(_&_&Ix0&W0&_).
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as At.
refine(Yh5w input ctxt s0 k lower head x y j pc bs pl rows n bo arr tx log buf address msg fence first lo D U P At Past On Step Time Live Bx W NC Pc _).
intros root stack ev rec tail l u Cs Site N J Buf Call.
set(en:=Ybp(YaZ(dec_clock x))pc)in*.
destruct(Y35 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl(conj Ix0 W0))as(Ix&child&r&aa&ak&Fr&Lo&Gap& (E' &R' &_) &L).
pose proof(proj1(proj1(proj1 J)))as(E&R&_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&_&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfT input ctxt s0 k en bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(Yfo x On)as(w&G&Pos&Tick).
pose proof(reached_trans _ _ _ _ _ _ Path(Yck head x Past))as Visit.
assert(Iter:reached main sys YR(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick)).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Iter))as Mx.
pose proof(Yk6 _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Here.
pose proof(Yaa guestAst _ s0 D)as Base.
assert(Cut:lower<=clock sys).
{ destruct(evaluate(main,sys))as[o fin]eqn:R0;cbn in TimeSys;pose proof(evaluate_clock _ _ _ _ R0);lia. }
assert(Fen:Yb7 en tx).
{ apply(Yic x en tx Fields);intros;reflexivity. }
pose proof(Yj6 start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Layout)as Len.
pose proof Len as(ws&item&items&_&_&_&_&_&_&Rows).
split.
- refine(YhYU input ctxt s0 k sys en u ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb root stack tail l D M Base Sys Here Cut U P After Fr Gap Lo(proj1(proj1(proj1 J)))Fen Key Kpl PL Len Fetch Call N _ J Buf).
destruct Meter as(base&credit& (_&e&r0&Ev&_&Align&_) &_).
change(YF en e)in Ev;unfold YF in Ev;rewrite E in Ev;injection Ev as<-;exact Align.
- split.
+exact(YhDL input ctxt s0 k sys en u ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items D M Base Sys Here Cut U P After Fr Gap Lo(proj1(proj1 J))Fen Rows(Y35 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl(conj Ix0 W0))Fetch Call).
+right;intros old Ro.
assert(FloorT:forall tab,Yl en tx 64=Word tab ->w2n log+YP<=w2n tab).
{ intros tab Slot;pose proof(Fen(Build_record_table 64 52 56 8)tab ltac:(cbn;auto 10)Slot);lia. }
exact(proj1(YgPi input ctxt s0 k sys en u ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first lower first(n2w 0)address lo old D M Base Sys Here Cut U P After Fr Gap Lo(proj1(proj1(proj1 J)))FloorT Ro Fetch Call)).
Qed.
End Qc8N.
Module Qc8O.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QmW QeD QbvF QmB QbvH QE5 QT Qan FrameIterationWork Qa3 QaE Qbp QaP QaH Qb7 Qbc Qai QJ QN QG QdB.
Import Qbw7 QbvS Qc8N QZl.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Theorem YhYW start head cut bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->lower<=cut ->YAK start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->Yrj head cut -> (forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->cut<clock x ->Yb7 x tx/\exists kb,w2n kb+128<=w2n pl/\FLOOKUP(globals x)YeE=Some(ValWord kb) /\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb) ->w2n pl+64<=w2n bs ->YhEK start head cut bs pl rows n bo arr tx log buf address msg fence first lo YhDM ->YhEK start head cut bs pl rows n bo arr tx log buf address msg fence first lo YhD8.
Proof.
intros D Eq main Sys Path U P Time Floor Before After Le Prior Credit Snap PL Other x y j Pr On Run Next End Meter Sep Bank W Cases.
pose proof(Other x y j Pr On Run Next End Meter Sep Bank W)as Step.
destruct Cases as[Done|(NC&pc&b&Pc&Fetch&NE&NS& [Byte|Bad])].
- apply Step;now left.
- destruct(N.eq_dec(w2n b)93)as[Code|No].
2:{ apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_introl(YhDN _ Byte No))))))]. }
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(Yfo x On)as(w&G&Pos&Tick).
assert(Strict:cut<clock x)by lia.
destruct(Snap x Pr On Strict)as(Fields&kb&Kpl&Key&Layout).
unfold w2w in Fetch;rewrite Code in Fetch.
rewrite Eq in*.
exact(YhYV input ctxt s0 k lower sys head x y j pc cut kb bs pl rows n bo arr tx log buf address msg fence first lo D U P Sys Path Time Floor Before After Pr On Run ltac:(lia)Sep Bank W Le Strict Prior Credit Fields Meter Key Kpl PL Layout NC Pc Fetch).
- apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_intror Bad))))) ].
Qed.
End Qc8O.
Module Qc8P.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbqD Qgl QT Qdz QU QcO FrameIterationWork Qa3 Qbp Q6q QaP QaH Qb7 Qay QaC QbqE QJ Qab QN Qao.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation system_body:= (Yh guestFn_process_unchecked_system_transaction).
  Theorem YhYX {F}(head mid b ep last:state 64 F)rv:code head=Yi ->evaluate(driver,head)=(Some(panSem.Return rv),last) ->reached driver head Ybo mid ->Ya mid(strlit "done")(n2w 1) ->evaluate(Ybo,mid)=(None,b) ->evaluate(Qdz.epilogue_call,mid)=(None,ep) ->evaluate(Ygx,ep)=(None,b) ->exists z,Qbp.driver_prefix head z/\Yam Yap z=true/\Yj z=Yj b/\clock z=clock b.
Proof.
intros C Drive Hit Done Run Epi Arm.
destruct(Yh3H head mid C Hit)as(x&Past&On&Sel).
set(z:=YcX(dec_clock x)b(strlit "done")).
assert(Step:evaluate(YR,dec_clock x)=(None,z)).
{ unfold z.
change YR with(Dec(strlit "done")One(panLang.Const(n2w 0))(Seq Yex Ybo)).
rewrite evaluate_eqn;cbn[evaluate_body eval].
rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate.
lazymatch goal with|-context[evaluate(Yex,?st)]=>change(evaluate(Yex,st)=(None,mid))in Sel end.
rewrite Sel,Run;rewrite(proj2(bool_decide_spec _)eq_refl);reflexivity.
}
assert(Guard:eval z Yap=eval x Yap).
{ pose proof(YfQX(strlit "go")Yex eq_refl _ _ _ Sel Logic.I)as K.
pose proof(YfQX(strlit "go")Qdz.epilogue_call eq_refl _ _ _ Epi Logic.I)as Ke.
pose proof(YfQX(strlit "go")Ygx eq_refl _ _ _ Arm Logic.I)as Ka.
unfold z;cbn[Yap eval];unfold YcX;cbn[set_locals locals res_var].
destruct(FLOOKUP(locals(dec_clock x))(strlit "done"));rewrite FLOOKUP_UPDATE||rewrite DOMSUB_FLOOKUP_THM;rewrite Ka,Ke,K;cbn[YaZ set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
pose proof(prefix_next head x z Past On Step)as Next.
exists z;split;[exact Next|split;[|split;reflexivity]].
destruct(Yaz YA driver head)as(k&Work).
destruct(Yai4 _ _ _ _ Drive Work)as(fin&j&Trace&_).
destruct(Yh3B head fin z j Trace Next)as(cost&Rest).
inversion Rest;subst;try assumption.
destruct(Yfo x On)as(w&G&Pos&_).
match goal with H:eval _ Yap=Some(ValWord(n2w 0)) |- _=>rewrite Guard,G in H;injection H as EqW;contradiction end.
Qed.
End Qc8P.
Module Qc8Q.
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
Import Qc8P QbqD Qno QbSK QmB QA1 Qup QcE Qas Qgl Qdz QU QeY Qcs QfD QzL FrameIterationWork Qa3 Qbp QaP QaH Qbu QJ Qab QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section Finish.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=Yh2(F:=F)bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Definition YhYY(start:state 64 F) (x y:state 64 F):Prop:=forall ep,evaluate(Qdz.epilogue_call,x)=(None,ep) -> (G ep ->Live ep ->Yk4 x ep ->eval ep Yl5=Some(ValWord(n2w 0)) ->reached Ybo x Ygx ep ->evaluate(Ygx,ep)=(None,y) ->Yb4 start y -> (exists next,Qbp.driver_prefix head next/\Yam Yap next=true/\ Yj next=Yj y/\clock next=clock y/\ Ygn start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)next) ->forall en,Yj en=Yj ep ->reached Ygx ep Qcs.finish_body en ->G en ->Live en ->Yk4 x en -> (forall z rv,evaluate(Qcs.finish_body,en)=(Some(panSem.Return rv),z) ->Yj y=Yj z ->Yg9h head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x en z y) /\ (forall z exn,evaluate(Qcs.finish_body,en)=(Some(Exception(strlit "EvmErr")exn),z) ->Yg8V en \/Yg9h head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x en z y)).
Theorem YhYZ start x y last rv lower:code head=Yi ->evaluate(driver,head)=(Some(panSem.Return rv),last) ->reached driver head Ybo x ->Ya x(strlit "done")(n2w 1) ->evaluate(Ybo,x)=(None,y) ->lower<=clock last -> (forall pre,Qbp.driver_prefix head pre ->Yam Yap pre=true ->lower<=clock pre ->Ygn start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre/\Yb4 start pre) ->YhYY start x y ->Yg9k head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y.
Proof.
intros C Run Hit Done Body Time Prefixes Sites ep Epi Ge Le Prot Kind At Arm.
destruct(YhYX head x y ep last rv C Run Hit Done Body Epi Arm)as(z&Trace&On&Eq&T).
pose proof(Yh3D head z lower ltac:(rewrite Run;exact Time)Trace On)as Strict.
destruct(Prefixes z Trace On ltac:(lia))as(Sep&Bank).
pose proof(YtZ start z y(eq_sym Eq)ltac:(lia)Bank)as By.
split.
- destruct By as(ev&rec&tail&root&stack&X&Nest&_).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
exists ev,rec;exact(conj Fr(conj(YcS y ev rec X)(conj Gap(proj1 X)))).
- refine(Sites ep Epi Ge Le Prot Kind At Arm By _).
exists z;auto.
Qed.
End Finish.
End Qc8Q.
Module Qc8R.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb56 QfY QcE QES Qb5 QT Qag Qaw Qan QaF Qa3 QaG Qmq Qbp QaP QQ QaH Qbc Qac Qai Qb4 QJ Qab QtD QY QN QHk QG QEj Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import QbU8 QbW8 QbSK QmB Qc8Q Qiq QeY Qbu.
Theorem YhYa input ctxt s0 k sys head s t lower v hp bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YvN start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->Yn s hp ->w2n hp<=w2n Yy ->Ycs s ->Ynd s v ->eval s Yar=Some(ValWord(n2w v)) ->evaluate(Yz,s)=(None,t) ->Ycs t/\ (forall key,List.In key Yjt ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true) /\ (forall key,List.In key Qb56.rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros D start main M U P Root Path At Time Prefixes H Lim(child&r&Fr&Lo&Gap&E' &R' &_)Kind Fetch Call.
pose proof(Yaa guestAst _ s0 D)as Base.
destruct(Y0g start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time Prefixes)as(Arena&_&rt&stack&ev&rec&tail&l&_& (X&_) &_&Buf).
pose proof(proj1 X)as(E&R&_);unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Path At))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YgEV input ctxt s0 k s t v ev rec hp D Site Kind(YVU start s M Base Site)Ms Arena X Buf Fetch Fr Lo Gap H Lim Call)as(St&Keys&W).
destruct memory_route_keys as(KT&KF&KA).
split;[exists ev,rec;exact(conj Fr(conj Lo(conj Gap St)))|split].
- intros key I;apply in_app_iff in I as[I|[<-|[<-|[]]]].
+exact(Keys key I).
+exact(Yao _ _(proj1 accounts_key_preserved)(Yz,s)(proj1 Ms)KA _ _ Call).
+exact(Yao _ _(proj1 system_account_index_name)(Yz,s)(proj1 Ms)KF _ _ Call).
- split;[exact(Yao _ _(proj1 system_keeps_builder_globals)(Yz,s)(proj1 Ms)KT _ _ Call)|].
exact(conj(YVB s t _ Ms Fetch(YgKS s v Kind)Call)W).
Qed.
Import Qup QA1.
Section Finish.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Theorem YhYb start x y z:Qbp.driver_prefix head z ->Yam Yap z=true ->Yj y=Yj z ->clock y=clock z ->Ygn start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)z ->Yb4 start z ->YhYY head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start x y ->Yg9k head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y.
Proof.
intros Trace On Eq T Sep Bank Sites ep Epi Ge Le Prot Kind At Arm.
pose proof(YtZ start z y Eq ltac:(lia)Bank)as By.
split.
- destruct By as(ev&rec&tail&root&stack&X&Nest&_).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
exists ev,rec;exact(conj Fr(conj(YcS y ev rec X)(conj Gap(proj1 X)))).
- refine(Sites ep Epi Ge Le Prot Kind At Arm By _).
exists z;exact(conj Trace(conj On(conj(eq_sym Eq)(conj(eq_sym T)Sep)))).
Qed.
End Finish.
End Qc8R.
Module Qc8S.
Import Qc1 Qd4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr QVo QbFs Qlu Q7y QfZ QbWG Qbjh QEb QA1 QbhQ Qdl QbkP Qbjp Qbgi Qup Q2r QFa Qas QZ QT Qkq Qan Qvo Qaa Qah QrX QaE Qf8 QaV QtB QdJ QdE QQ Qwm Qba Qbu QeU Qac Qai Qb6K QJ QaU QY QN Qkc QG QMy QdB QdZ.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Theorem YhYc input ctxt s0 k sys h t r lower head root stack ev rec tail l bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first cm target address lo items:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Rows:=fun x:state 64 HostMemory=>YbN x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items in let main:=Yh guestFn_process_unchecked_system_transaction in let body:=Yh guestFn_op_selfbalance in reached QG.entry_call start main sys ->reached main sys body h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->Yaj bs tx ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->nested_frames root stack((ev,rec)::tail) -> (w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Ycp bs tx msg fence first h target ->Yb7 h tx ->let P:=fun s=>G s/\Rows s/\Yfz h s bs tx msg fence first/\ rj_inv h ev rec tail l bs tx msg fence first s/\ Yff s bs pl rows n bo arr tx log builder msg fence first/\ exists a b,Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b in P h ->evaluate(body,h)=(r,t) ->Yah r ->P t.
Proof.
intros D start builder G Rows main body Sys At U V Time Sponge Nib OriginHead Order PL B After O BA LowDir N Lim C Target TK Fields P Live Run End.
assert(Floor:w2n YG<=w2n bs)by lia.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
pose proof Live as(_&_&_&J0&Ix0&_).
refine(Ygm3 body h h t ev cm target r P(reached_root _ _) (path_mapped _ _ _ _ M Root)Fr Lim C Target _ _ _ _ Live Run End).
- intros x(_&_&_&J&_);exact(proj1(proj1(proj1(proj1 J)))).
- intros x y F(Gx&Rows0&Rec&J&Ix&a&b&L).
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y F Gx)|].
split;[exact(Yc2 x y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items B After F Rows0)|].
split;[exact(YvD h x y _ _ _ _ _ F Rec)|].
exact(conj(Ykm x y h root stack ev rec tail l bs tx msg fence first N F J) (conj(proj2(YkO x y ev rec bs pl rows n bo arr tx log builder msg fence first F(conj St Ix))) (ex_intro _ a(ex_intro _ b(proj2(YgQ x y ev rec bs pl rows n bo arr tx log builder msg fence first a b F(conj St L))))))).
- intros stmt x y o fuel Check Mx(Gx&Rows0&Rec&J&Ix&a&b&L)Call Flow.
pose proof(proj1(proj1(proj1 J)))as St.
destruct(Yt0 stmt x y ev rec fuel o Check Mx Fr St Call Flow)as(_&Keys&Words).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
split;[exact(YwU head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Dom Byte(fun k I=>Keys k(in_or_app _ _ _(or_intror I))) (Yev4 stmt x y fuel o Check Mx Call Flow)Words Gx)|].
split;[exact(Yfex stmt x y ev rec fuel o bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Check Mx Fr St Call Flow B After Rows0)|].
split;[exact(YgMa stmt h x y ev rec fuel o _ _ _ _ _ Check Mx Fr St Call Flow Rec)|].
exact(conj(YuY x y h root stack ev rec tail l bs tx msg fence first stmt fuel o Check Mx N J Call Flow) (conj(proj2(Ysa stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first Check Mx Fr(conj St Ix)Call Flow)) (ex_intro _ a(ex_intro _ b(proj2(YtG stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first a b Check Mx Fr(conj St L)Call Flow)))))).
- intros en z v Site(mid&Fee&Eq)Key(Gx&Rows0&Rec&J&Ix&a&b&L)Get.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(YaP _ _ _ _ Visit)as T;rewrite Get in T;cbn[snd]in T.
destruct(Yft en ev rec(proj1(proj1 J)))as(sp&Sp&Low&Cap).
destruct TK as[Sep|TK].
{ assert(Mode:Yet en bs tx target).
{ destruct Sep as[Lo|Hi];[exact(Yp0 en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(Ygo en bs tx target(proj2(proj2(proj1 Ix)))Mode)as(Kp&Kb).
split;[exact(Ygqc input ctxt s0 k lower sys head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first target v D M Sys Visit U V Gx PL B ltac:(lia)O BA LowDir Sponge Nib OriginHead Kp Kb Key Get ltac:(lia))|].
split;[exact(YgKd input ctxt s0 k en z v lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items D(reached_trans _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T)Floor B After target Kp Kb Key Rows0)|].
destruct(YgMW input ctxt s0 k en z v lower ev rec bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T) (proj1(proj1 J)) (proj1 L)Floor target Kp Kb Key)as(Reg&High).
split;[exact(Yrd h en z _ _ _ _ _ Rec Reg)|].
split;[exact(YQF input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(reached_trans _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T)N J(proj1 L)Floor target Kp Kb Key Sp Low Cap)|].
destruct(YfZf input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D Sys Visit U V Time Floor Order Ix Key Mode Fr L Sp ltac:(lia)Get)as(I&Lz).
split;[exact I|now exists a,b]. }
assert(FieldsE:Yb7 en tx).
{ apply(Yic h en tx Fields).
intros spec I;pose proof(YDh spec I)as Small.
pose proof(proj1(proj1 Ix0))as(hp&_&_&_&_&_&Max&_&Tf&Fm&Mf&Fh&_).
change(w2n hp<=scratchStart)in Max.
unfold Yl;rewrite(f_equal(@memory 64 _)Eq:memory en=memory mid).
apply(proj2(proj2(Yt0 YrS h mid ev rec 2%nat None eq_refl(path_mapped _ _ _ _ M Root)Fr(proj1(proj1(proj1 J0)))Fee Logic.I))).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
pose proof(YTV h en bs tx msg fence first target Rec TK)as KeyE.
destruct(YlJ en bs tx msg fence first target KeyE(proj2(proj2(proj1 Ix))))as(Kp&Kb).
destruct(YgjU input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D Sys Visit U V Time Floor Order Ix Key Kp Kb FieldsE Fr L Sp ltac:(lia)Get)as(Iz&Linked&_&Protected&Pass&Marks&Words).
pose proof(Ygm2 en z h root stack ev rec tail l bs tx msg fence first sp N J Sp Low Cap Protected Pass Words)as Jz.
split.
{ refine(proj1(Ygqm input ctxt s0 k lower sys head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo target v D M Sys Visit U V Gx _ PL B After O BA LowDir Sponge Nib OriginHead Kp Kb Key Get ltac:(lia))).
destruct Rows0 as(prior& (rn&State) &Bound);exists prior;split;[exists rn,items;exact State|exact Bound]. }
split;[exact(Ygrd input ctxt s0 k lower sys en z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items target v D M Sys Visit U V Rows0 B After Floor Kp Kb Key Get ltac:(lia))|].
split;[refine(Yrd h en z _ _ _ _ _ Rec _);intros owns Own;exists owns;exact(conj(Pass owns Own)(fun _ _ I=>I))|].
exact(conj Jz(conj Iz Linked)).
Qed.
End Qc8S.
Module Qc8T.
Import QnM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlu Q7y QmW QA1 QbgI Qdl Qup QbNd Qc8S QFa Qas QZ QT Qkq Qan QzU Qvo QaF QaG QrX Qzs QaE QoL QdE QQ QaH Qac Qai Qb4 Qct QJ QY QN QG QdB QdZ QbU8.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Theorem YhYd input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 HostMemory=>Yks x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YvN start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->YfD bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybe start pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->eval s Yar=Some(ValWord(n2w 71)) ->evaluate(Yz,s)=(None,t) ->G s ->Live s ->Yfn bs tx msg fence first s ->G t/\Ycs t/\Live t.
Proof.
intros D start G builder Live main M Base U P Sys Path At Time AtHead(Ix& (child&r&a&b&Fr&Lo&Gap&St&L) &_)Sponge Nib PL B After O BA Low Fetch Call Before(prior& (rn&items&State) &Floor)Ready.
pose proof(YjX input ctxt s0 k sys driver head D Sys Path)as OriginHead.
destruct(Y0g start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Sys Path At Time AtHead)as(_&_&root&stack&ev&rec&tail&l&N&X&C&_).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
pose proof(reached_trans _ _ _ _ _ _ Path At)as Hit.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1(proj1 Before))as(hp&os&fs&ws&H&A&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfT input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(proj1 Ready ev E)as(cm&target&Ptr&Tgt&Key&Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right].
change(w2n hp<=scratchStart)in Hi;lia. }
assert(Keep:forall x y,YW3 x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->G x ->G y).
{ intros x y[Eq|(Mx&Dm&Byte&Keys&Idx)]Words Gx.
- exact(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(YwU head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Dm Byte Keys Idx Words Gx). }
assert(Result:YbN t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items/\G t/\Ya9 t ev rec).
2:{ destruct Result as((next& (count&End) &Bound) &Gt&StT).
split;[exact Gt|split;[exists ev,rec;auto|exists next;split;[exists count,items;exact End|exact Bound]]]. }
refine(Yfvr G Keep main sys s t ev rec 71 bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items(or_introl eq_refl)Hit Fetch Ms Fr Gap Lo B After _ Call).
intros h y result Visit Eq Run Good.
pose proof(f_equal(@memory 64 _)Eq:memory h=memory s)as Mem.
assert(RegH:Yfz s h bs tx msg fence first).
{ refine(YvD s s h _ _ _ _ _ Eq _);intros owns T;exists owns;auto. }
assert(FieldsH:Yb7 h tx).
{ apply(Yic s h tx(proj2(proj1(proj2 Before))));intros;unfold Yl;now rewrite Mem. }
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Before)as Gh.
pose proof(Yc2 s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items B After Eq(ex_intro _ prior(conj(ex_intro _ rn State)Floor)))as Rh.
pose proof(Ykm s h h root stack ev rec tail l bs tx msg fence first N Eq(conj X(conj C(fun addr _=>f_equal(fun st:state 64 HostMemory=>memory st addr)(eq_sym Eq)))))as J.
assert(Id:Yfz h h bs tx msg fence first)by(intros owns Q;exists owns;auto).
destruct(YhYc input ctxt s0 k sys h y result lower head root stack ev rec tail l bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first cm target address lo items D Sys Visit U P Time Sponge Nib OriginHead Order PL B After O BA Low N Lim ltac:(unfold Yl;rewrite Mem;exact Ptr)ltac:(unfold Yl;rewrite Mem;exact Tgt) (Ymd bs tx msg fence first s h target RegH Key)FieldsH(conj Gh(conj Rh(conj Id(conj J(conj(proj2(YkO s h ev rec bs pl rows n bo arr tx log builder msg fence first Eq(conj St Ix))) (ex_intro _ a(ex_intro _ b(proj2(YgQ s h ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq(conj St L))))))))))Run Good)as(Gy&Ry&_&Jy&_).
exact(conj Ry(conj Gy(proj1(proj1(proj1 Jy))))).
Qed.
End Qc8T.
Module Qc8U.
Import Qc1 Qd4.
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
Import QCi QbnV QbnX QDs QbnY QbnZ Qbgb QDQ QbgV Qbng QbgU Qbmi QT Qil Qan Qaa Qbk QaG Qah QbP QQ Qac Qai QJ QaU Qab Qaj QY QN Qc5 QG Qlk QD9 Qbni Qbnj Qbnl Qbnm Qbnh QE5 Qbl5 Qbl6 Qas QaE Qae QbzP QbzQ Qbyf QbzS QA1 Qup QbyM QdZ QbWw Qb5 Qev Qag.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(origin:S)(buf address:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>You pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yzd pre bs pl rows n bo arr tx log builder msg fence first).
Import ListNotations.
Local Abbreviation Step:=(fun x:S=>YoI origin x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Lemma YhYe head cell dir floor packet stop parent sys input ctxt s0 k lower(en t:S)rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ybn en ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n pl ->storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step pre ->Yx en=Yx pre ->memaddrs en=memaddrs pre ->be en=be pre ->lower<=clock(snd(evaluate(Ybn,en))) ->sourceBase<=w2n bs ->Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->Y14 pre en bs tx msg fence first ->YgyP en t rec ->memaddrs t=memaddrs en ->be t=be en ->let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped pre ->G pre ->YF origin parent ->Yge origin bs pl rows n bo arr tx log buf address msg fence first lo ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->(exists q,reached(Yh guestFn_process_unchecked_system_transaction)sys q head) ->Y5w start pl ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->G t.
Proof.
intros D start U P Sys Main Before After Front Layout Prior Data Dom Byte Time Low T J Rows(entry&final&child&cr&cm&out&At&Run&End&Ev&Cur&Fr&Lo&Gap&_&_&Ptr&Mode&Args&Keys&Older&Globals)Dt Bt G Mpre Gpre Parent Packet L0 PL Out BA FL Nib OriginHead HeadPath Input FP FB.
pose proof(reached_trans _ _ _ _ _ _ Sys Main)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mi.
pose proof(reached_trans _ _ _ _ _ _ Root At)as R.
pose proof(Ye8 input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
assert(Di:memaddrs entry=memaddrs en)by(now rewrite(proj2 Mi),(proj2 Me)).
pose proof(reached_byte_order _ _ _ _ At)as Bi.
destruct(evaluate_invariants _ _ _ _ Run)as(Df&_&Bf&_).
refine(YwU head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop final t(YI _ _ _ _ Run Mi) (eq_trans Dt(eq_sym(eq_trans Df Di))) (eq_trans Bt(eq_sym(eq_trans Bf Bi)))_ _ _ _).
{ intros;now rewrite(f_equal snd End:globals t=globals final). }
{ now rewrite(f_equal snd End:globals t=globals final). }
{ intros;now rewrite(f_equal fst End:memory t=memory final). }
refine(YhK9 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry final child cr out Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ At))as TimeE.
pose proof(N.le_trans _ _ _ TimeE(YaP _ _ _ _ Pro))as TimeP.
destruct(Ygj5 pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k lower en entry p child cm D U P Root Data(eq_trans Di Dom) (eq_trans Bi Byte)At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as(Seed&Move).
assert(A:YF p child)by(change(YF(Yj p)child);now rewrite E).
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;pose proof(w2n_lt child);lia).
assert(Initial:Step p).
{ apply(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After entry p E).
pose proof(proj1 T)as(hp&old&fresh&warm&Ptr0&Al&Lim&_).
assert(H:Yn entry hp).
{ unfold Yn;rewrite Keys by(left;reflexivity).
rewrite(f_equal snd Data:globals en=globals pre);exact Ptr0. }
refine(YgyN origin pre entry hp hp bs pl rows n bo arr tx log buf address msg fence first lo kb Ptr0 H Al(conj(N.le_refl _)Lim) (eq_trans Di Dom) (eq_trans Bi Byte)_ Before After _ Prior).
- intros key I0;rewrite(Globals key I0),(f_equal snd Data:globals en=globals pre);reflexivity.
- intros ws item _ _ a _ Bound;change(w2n hp<=scratchStart)in Lim.
rewrite Older by lia;now rewrite(f_equal fst Data:memory en=memory pre). }
assert(Gp:G p).
{ apply(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry p E).
refine(YwU head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre entry Mpre(eq_trans Di Dom) (eq_trans Bi Byte)_ _ _ Gpre).
- intros key I0;rewrite(Keys key I0),(f_equal snd Data:globals en=globals pre);reflexivity.
- assert(Check:forallb(Qag.entry_ok(Yag true)Yht)(functions guestAst)=true)by(vm_compute;reflexivity).
assert(K:keeps_key(Yag true)Yht Ybn=true)by(vm_compute;reflexivity).
rewrite(proj2(Yaf _ _ Check _ _ _ _(proj1 Me)K At)),(f_equal snd Data:globals en=globals pre);reflexivity.
- intros a Bound;rewrite Older by lia;now rewrite(f_equal fst Data:memory en=memory pre). }
pose proof(YhIr pre bs pl rows n bo arr tx log origin buf address lo kb msg fence first head cell dir floor packet stop parent sys input ctxt s0 k lower en entry p child cm D U P Sys Main Layout Initial Data(eq_trans Di Dom) (eq_trans Bi Byte)At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP Parent Packet L0 PL Out BA FL Front Nib OriginHead FP FB Gp)as Frame.
rewrite Body in TimeP;cbn[snd]in TimeP.
refine(proj2(YhKC pre bs pl rows n bo arr tx log head buf cell dir floor packet stop msg fence first input ctxt s0 k p z child(cr+n2w 103)%w lower r D Visit A Fr ltac:(lia)_ _ Before After FP FB(conj Seed Gp)Body Flow TimeP _(YhK7 pre bs pl rows n bo arr tx log buf msg fence first head cell dir floor packet stop input ctxt s0 k p child sys D Sys HeadPath Visit A Fr Low Front Input PL Before After ltac:(lia)ltac:(lia)BA FB))).
- change(Yhy(Yj p)child(cr+n2w 103)%w);rewrite E;exact(proj2(proj2 Mode)).
- intros w High.
exact(Y0C input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
- intros site x args body ls rt Seen Here Enter v y Call Good.
split;[exact(Move site x args body ls rt Seen Here Enter v y Call Good)|].
exact(proj1(Frame site x args body ls rt Seen Here Enter v y Call Good)).
Qed.
End Prologue.
End Qc8U.
Module Qc8V.
Import Qc1 Qd4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCm Qbeq Qbes QNA QbcG Q3c Q9A Qc1a QO0 Qdl QEF QbnH QbZ1 QE5 QbWs QbZ7 Qas QzG QT QeY Qb1 Qan Qap Qbl QaG Qft QbD Q7k QaE QaV Qbo QmL QaM QQ Qba Qai Qb4 QJ QaU Qab Qaj QY QN QG Qaz Qlk Qar Qa7 QA1 QbyZ Qup Qb5 Qev Qag Qbyt QbWw Qbym QdZ.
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
Local Abbreviation Tables:=(Ylc bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhYf head cell dir floor packet stop input ctxt s0 k sys lower h t op r ev rec kb:let f0:=Yax op in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->Yaj bs tx -> (op=241 \/op=242) ->Yj h=Yj s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad s ev ->YZ s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Qb1.YaE s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ykw s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YcA bs tx msg fence first s ev ->let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->w2n pl+64<=w2n bs ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->G s ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo -> (forall pre u en mid val,evaluate(before_mark Yb8(Yh f0),h)=(None,pre) -> (exists target,caller_path Yb8 target u(Yh f0)h) ->Yx pre=Yx u ->r=Some(panSem.Return val) ->reached(Yh f0)h Ybn en ->YF en ev ->Yx en=Yx u ->evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Yj t=Yj mid ->YFe u en ->Live ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->G pre ->G mid) ->G t/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycs t).
Proof.
intros f0 D start main Sys Hit U P Time Sponge KeyGap Order Op H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Target Layout G SP Nib OriginHead PL FL O BA FB Gs Packet Push.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact Mx).
pose proof(YcS s ev rec St)as Lo.
pose proof(YQO s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutS)as Safe.
assert(Prefix:forall pre result,evaluate(before_mark Yb8(Yh f0),h)=(result,pre) ->YaX result ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\Layout pre/\YhJ3 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre).
{ intros pre result Run Fl;exact(YhJF s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet stop input ctxt s0 k sys lower h pre op result ev rec kb D Sys Hit U P Time Sponge Order KeyGap Op H Run Fl Before After Buf Arena Fr Gap St LayoutS Init Safe Seed Target SP Nib OriginHead PL FL O BA FB Gs Packet). }
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
assert(Closed:forallb(Qag.entry_ok(Yag true)Yht)(functions guestAst)=true)by(vm_compute;reflexivity).
assert(Reject:forall pre result,evaluate(before_mark Yb8(Yh f0),h)=(result,pre) ->YaX result ->Live ev rec(ev+n2w 112)%w pre ->G pre ->Ytp pre t ev ->G t/\Ycs t).
{ intros pre result Pre Fl((Watch&_) &_)L Tail.
destruct(YkK s ev rec 112 Fr Gap St eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Cls:Ye0 ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply YdI in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Away:forall i,List.In i Ykg ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply YdI in Eq;cbn[Ykg List.In]in I;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(Tail s bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_& (Stack&_) &_) &Path).
split.
{ refine(YhIj head pre t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop(YI _ _ _ _ Pre Mh)L Path _).
assert(K1:keeps_key(Yag true)Yht(Yh f0)=true)by(unfold f0;destruct Op as[->| ->];vm_compute;reflexivity).
assert(K2:keeps_key(Yag true)Yht(before_mark Yb8(Yh f0))=true)by(unfold f0;destruct Op as[->| ->];vm_compute;reflexivity).
exact(eq_trans(Yao _ _ Closed(Yh f0,h)(proj1 Mh)K1 _ _ Exec) (eq_sym(Yao _ _ Closed(before_mark Yb8(Yh f0),h)(proj1 Mh)K2 _ _ Pre))). }
exists ev,rec;auto. }
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Flow]. }
destruct(Ygeq h t f0 r ev(fun _=>True)Kind Shape Exec(fun _ _=>Logic.I))as[(ex&Early&_)|(target&pre&u&last&Cut&Run&Data&Path&At&Bind&Exit&_)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP&_&L&Q).
destruct(Reject t _ Early eq_refl LiveP(YhJ6 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t Q)(Y2e t ev))as(R&S0);auto. }
destruct(Prefix pre None Run I)as(LiveP&Record&L&Q).
pose proof(YhJ6 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre Q)as Gpre.
destruct(classic(Ytp pre t ev))as[Tail|No].
{ destruct(Reject pre None Run I LiveP Gpre Tail)as(R&S0);auto. }
assert(Arenas:forall en,reached(Yh f0)h Ybn en ->YZ en).
{ intros en Here.
pose proof(reached_trans _ _ _ _ _ _ Hit Here)as A.
refine(YwF input ctxt s0 k lower en D U P(reached_trans _ _ _ _ _ _ Sys A)_).
pose proof(YaP _ _ _ _ A)as T.
destruct(evaluate(Ybn,en))as[res z]eqn:E;cbn[snd]in T;pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(Ygf5 f0 h t r ev Kind Mh Shape Arenas(ex_intro _ target(ex_intro _ pre(ex_intro _ u(ex_intro _ last(conj Cut(conj Run(conj Data(conj Path(conj At(conj Bind(conj Exit(or_intror No)))))))))))))as(p0&u0&R0&Path0&Data0& (en&mid&val&Eq&Reach&Act&E&Call&Back&Args) &_).
rewrite Run in R0;injection R0 as<-.
split;[|rewrite Eq;intros;discriminate].
exact(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop mid t Back(Push pre u0 en mid val Run Path0 Data0 Eq Reach Act E Call Back Args LiveP Record L Gpre)).
Qed.
End Loss.
End Qc8V.
Module Qc8W.
Import QnM.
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
Import Qbe9 QmW Qb8m QNA Qbz8 Q18 QbeJ QbeH Q9A Qbca QDs Qc2S QO0 QbeG QbgK QbgS QbgI Qbno QDQ QbgU QbgW QbZA QE5 Qbe6 QqS Qas QT Qb1 Qan QaF Qbk QbJ QaG Qft Qzs QaE QoL Qbo QmL QQ QaH Qbc Qac Qai QJ QaU Qab Qaj QY QN QG Qaz Qar Qbl5 QbWw Qbnn QD9 Qc8U Qc8V Qbzf QbyM QA1 QdZ QbU8 QbnE.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhYg cell dir floor packet stop op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YvN start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->(op=241 \/op=242) ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->YfD bs pl rows n bo arr tx log builder msg fence first s ->Ysm msg tx s ->Yfn bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n pl ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Ybe start pl ->Y5w start pl ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_&Fields) (Target0&Marks&_)Layout Good SP L0 PL BO BA FL Nib Inp FP FB Gs.
destruct(YgxY start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf&Chain).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof Joint as Joint0;destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(YfT input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Site))as Ms.
refine(YhKS head s t op bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Ms ltac:(tauto)Fetch Call _).
intros h y r LocalHit H Run Fl End.
pose proof(reached_trans _ _ _ _ _ _ Site LocalHit)as Hit.
assert(Kind:Yax op=guestFn_op_call \/Yax op=guestFn_op_callcode)by(destruct Op as[->| ->];[left|right];reflexivity).
pose proof(ex_intro _ aa(ex_intro _ ak L):Ykw s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):Ylc bs pl rows n bo arr tx log buf msg fence first s)as Seed.
pose proof(Target0 ev E)as Target.
refine(YhYf s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet stop input ctxt s0 k sys lower h y op r ev rec kb D Root Hit U P Time Floor KeyGap Order Op H Run Fl Before After Buf Arena Ms Fr Sep(proj1 X)Layout Init Seed Target SP Nib(YjX input ctxt s0 k sys driver head D Root Path)PL ltac:(lia)ltac:(lia)BA FB Gs Good _).
intros pre u en mid value Exec(target&PaidPath)Eq Ret Reach Act Data Gen Out Addresses Live Keep LayoutPre Gpre.
pose proof(reached_trans _ _ _ _ _ _ Root Hit)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Mh.
assert(Eh:YF h ev)by(change(YF(Yj h)ev);rewrite H;exact E).
assert(Flow:YaX(@None(result 64)))by exact Logic.I.
pose proof(YQO s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Root Hit U P Time Floor KeyGap After Order Layout)as Safe.
assert(Ok:YFi s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(YgdW s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Root Hit U P Time Floor Order Before After Layout).
apply(Ygiw s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb h op ev D Root Hit U P Time Floor Order Before After Layout Op Mh Eh H Arena Init Seed Target).
apply(YgdT s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Root Hit U P Time Floor Order Before After Layout).
apply(YgdR s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev lower D Root Hit U P Time Floor Order Op Mh H Arena Init Ix).
apply(YgYv s bs pl rows n bo arr tx log buf address msg fence first lo h op ev Op H Arena Init Mh Before After Safe).
refine(YgSR s bs pl rows n bo arr tx log buf address msg fence first lo start h pre _ None ev root stack rec tail l kb Kind Origin H Exec Flow Before After M Buf Arena Ms N X Layout Init Safe Seed _).
intros(_&_&GoodPre);exact(Missing GoodPre). }
destruct Live as(((Pres&Stack&_&Slot) & (_&a&b&New) & (IxPre&OrderPre&MarkPre) &Msg&High) &_).
pose proof(Ygcw s pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo N X Hp Hi Ok High Keep Slot)as Up.
pose proof(reached_trans _ _ _ _ _ _ Hit Reach)as AtEn.
pose proof(reached_trans _ _ _ _ _ _ Root AtEn)as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ AtEn))as Clock.
assert(Aen:YZ en).
{ refine(YwF input ctxt s0 k lower en D U P Here _).
pose proof Clock as Low;rewrite Gen in Low;cbn[snd]in Low;pose proof(evaluate_clock _ _ _ _ Gen);lia. }
assert(Same:Yx en=Yx pre)by exact(eq_trans Data(eq_sym Eq)).
pose proof(YeG pre en ev rec Same Stack)as St.
pose proof(YVY _ _ _ _ Up(YRT _ _ _(proj1(proj1(proj2 X)))))as Log.
assert(PreChain:YaC pre ev rec tail).
{ exact(conj(proj1(proj1 Stack))(conj(proj1(proj2(proj1 Stack))) (Ygd7 s pre ev rec tail root stack Chain N Up))). }
destruct LayoutPre as(ws&item&labels&Work&PW&Placed&Loc&Prefix&Gap0&Regions).
destruct(Y8J pre bs pl rows n bo arr tx log buf address msg fence first lo labels Regions(proj1 IxPre)OrderPre MarkPre)as(Tables&Journal).
pose proof(Y3D s h pre ev bs pl rows n bo arr tx log buf msg fence first Fr H Seed Target(conj Msg High)Pres)as Input.
assert(Rows:YBm en).
{ refine(Y3o _ _ _ _ _ _ Exec Reach Eq Same Addresses _).
exact(Y0B h pre u ev(Yax op)target bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Kind Mh Fr Eh PaidPath Tables Journal Input). }
pose proof(Ygis pre en mid ev rec tail root stack Men Aen Same Fr Sep Stack PreChain N Log Rows Gen)as Entry.
pose proof(evaluate_invariants _ _ _ _ Exec)as(Dp&_&Bp&_).
pose proof(evaluate_invariants _ _ _ _ Gen)as(Dt&_&Bt&_).
assert(De:memaddrs en=memaddrs pre)by(now rewrite Dp,(proj2 Men),(proj2 Mh)).
assert(Be:be en=be pre)by(rewrite Bp;exact(reached_byte_order _ _ _ _ Reach)).
pose proof(YTe h pre u en ev(Yax op)target bs tx msg fence first Kind Mh Fr Eh PaidPath Eq Addresses Input)as Keys.
assert(BaseLow:sourceBase<=w2n bs)by(unfold sourceBase;change(w2n YG)with 2701132496 in Floor;lia).
assert(Initial:YoI s pre bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ intros w q list0 P0 G0 F0 C0;exact(conj(proj1(proj2 Ok)list0 F0)(proj2(proj2 Ok)w q kb C0)). }
pose proof(YgyR pre en mid ev rec tail root stack Men Aen Same Fr Sep Stack PreChain N Log Rows Gen)as Opened.
exact(YhYe pre bs pl rows n bo arr tx log s buf address lo kb msg fence first head cell dir floor packet stop ev sys input ctxt s0 k lower en mid rec D U P Root AtEn Before After SP Layout Initial Same De Be Clock BaseLow Tables Journal Keys Opened Dt Bt(YI _ _ _ _ Exec Mh)Gpre E Good L0 PL BO BA FL Nib(YjX input ctxt s0 k sys driver head D Root Path) (ex_intro _ driver Path)Inp FP FB).
Qed.
End Qc8W.
Module Qc8X.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCm QNA QbcG Q9A QO0 QbyY QEF QbnH QbZ1 QbZ0 QE5 QbWs QbZ7 Qas QT QeY Qb1 Qan Qap QaG QbD QGj Q7k QaE QbP QaV QbEJ Qbo QmL QaM QQ QbF QjM Qba Qac Qai Qb4 Qq8 QJ QaU Qab Qaj QlI QY QN QG Qaz Qlk Qar Qa7 QA1 QbyZ Qup Qb5 Qev Qag.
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
Local Abbreviation Tables:=(Ylc bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhYh head cell dir floor packet stop input ctxt s0 k sys lower h t f0 r ev rec kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->Yaj bs tx -> (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->Yj h=Yj s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad s ev ->YZ s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Qb1.YaE s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ykw s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in(forall pre result,evaluate(Ydu(Yh f0),h)=(result,pre) ->YaX result ->G pre) -> (forall pre en mid,evaluate(Ydu(Yh f0),h)=(None,pre) ->Yx pre=Yx en ->reached(Yh f0)h Ybn en ->Ymc en ->evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Live ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->G pre ->(exists v,r=Some(panSem.Return v)) ->Yj t=Yj mid ->G mid) ->G t/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycs t).
Proof.
intros D start main Sys Hit U P Time Sponge KeyGap Order Kind H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Layout G Catalog Push.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact Mx).
pose proof(YcS s ev rec St)as Lo.
pose proof(YhIi s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h)as PrefixRule.
assert(Prefix:forall pre result,evaluate(Ydu(Yh f0),h)=(result,pre) ->YaX result ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\Layout pre).
{ intros pre result Run Fl;exact(PrefixRule pre f0 result ev rec kb D Sys Hit U P Time Sponge KeyGap Order Kind H Run Fl Before After Buf Arena Mx Fr Gap St LayoutS Init Seed). }
assert(Closed:forallb(Qag.entry_ok(Yag true)Yht)(functions guestAst)=true)by(vm_compute;reflexivity).
assert(Reject:forall pre result,evaluate(Ydu(Yh f0),h)=(result,pre) ->YaX result ->Live ev rec(ev+n2w 112)%w pre ->Layout pre ->Ytp pre t ev ->G t/\Ycs t).
{ intros pre result Pre Fl((Watch&_) &_)L Tail.
destruct(YkK s ev rec 112 Fr Gap St eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Cls:Ye0 ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply YdI in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Away:forall i,List.In i Ykg ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply YdI in Eq;cbn[Ykg List.In]in I;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(Tail s bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_& (Stack&_) &_) &Path).
split.
{ refine(YhIj head pre t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop(YI _ _ _ _ Pre Mh) (Catalog pre result Pre Fl)Path _).
assert(K1:keeps_key(Yag true)Yht(Yh f0)=true)by(destruct Kind as[->| ->];vm_compute;reflexivity).
assert(K2:keeps_key(Yag true)Yht(Ydu(Yh f0))=true)by(destruct Kind as[->| ->];vm_compute;reflexivity).
exact(eq_trans(Yao _ _ Closed(Yh f0,h)(proj1 Mh)K1 _ _ Exec) (eq_sym(Yao _ _ Closed(Ydu(Yh f0),h)(proj1 Mh)K2 _ _ Pre))). }
exists ev,rec;auto. }
assert(Args:exists op,(op=244 \/op=250) /\fst(Yls(Yh f0))=fst(Yls(YpE op)))by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct Args as(op&Op&Args).
assert(Cut:prefix_target YgI[] (Yh f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yls(Yh f0)))QGj.after_started))by(destruct Kind as[->| ->];reflexivity).
pose proof(YaP _ _ _ _ Hit)as T;rewrite Exec in T;cbn[snd]in T.
destruct r as[[| | | |value|tag exn|evt]|];try contradiction.
- split;[|intros;discriminate].
destruct(YfRT op _ h t value Op Args Cut Mh Exec)as(pre&en&mid&flag&post&fin&Run&Data&R&E&Q&One&Fp&Mp&Tail&Exit).
destruct(Prefix pre None Run I)as(LiveP&Record&L).
destruct(classic(flag=ValWord(n2w 1)))as[Yes|No].
{ apply(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop mid t(One Yes)).
subst flag;exact(Push pre en mid Run Data R Q E LiveP Record L(Catalog pre None Run I) (ex_intro _ _ eq_refl) (One eq_refl)). }
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit R))as ReachG.
destruct(Ye8 input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty&Empty).
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveP))))))).
pose proof(YgRL en mid ev empty flag(proj1(path_mapped _ _ _ _ Mh R))A Empty E No)as Depth.
exact(proj1(Reject pre None Run I LiveP L(YgRS h pre en mid post fin t f0 ev flag value Mh Run Data R Depth Fp Mp Tail Exit))).
- change(tag=strlit "EvmErr")in Flow;subst tag.
enough(Ok:G t/\Ycs t)by exact(conj(proj1 Ok)(fun _ _=>proj2 Ok)).
destruct(YfRU op _ h t exn Op Args Cut Mh Exec)as[Early|(pre&en&mid&Run&Data&R&Q&E&F)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP&_&L);exact(Reject t _ Early eq_refl LiveP L(Y2e t ev)). }
destruct(Prefix pre None Run I)as(LiveP&Record&L).
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit R))as ReachG.
destruct(Ye8 input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty&Empty).
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveP))))))).
pose proof(Ya7 _ _ _ _ _ _ _ _ R Exec E)as Le.
pose proof(evaluate_clock _ _ _ _ E)as Le'.
pose proof(YwF input ctxt s0 k lower en D U P ReachG ltac:(lia))as Ga.
exact(Reject pre None Run I LiveP L(YgRY h pre en mid t f0 ev exn Mh Run Data R A(ex_intro _ empty Empty)Ga E F)).
Qed.
End Loss.
End Qc8X.
Module Qc8Y.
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
Import QbGd QbGt QbGo QbBx QT QbGg Qag QuU QbGU Qan Qap QbI QaW QaG QbHF QNd QbGZ Qbd Qta QbGn QbGm QbHE QbGu QbGw QbH6 QbH7 QbHH QbGT QbGP Qf9 QZE QJ0 Qk2 QbGh QbGK Qaf Qaq QJ QbGx QbH0 QMH QNz QY QN QbGa QG Qv3 Qae QcI QwS.
Open Scope N_scope.
Local Opaque evaluate.
Local Lemma remaining_cases name:List.In name Yfba ->name=Yfbp \/List.In name Yfbu \/name=Y1R \/name=Y0E \/name=pR \/name=mR.
Proof.
unfold Yfba,Yfbp,Yfbu,Y1R,Y0E,pR,mR.
cbn[List.map List.In];intuition congruence.
Qed.
  Import QbzK QzF Qgn.
Theorem YhYi input ctxt s0 k f s head child bs hp a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh f)s -> (f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) ->reached(Yh f)s(Yh guestFn_frame_start)head ->YF head child ->YH child ->w2n YG<=w2n bs ->YOT start bs ->Yis start bs ->Yn head hp ->w2n hp<=scratchStart ->w2n bs<=w2n a ->w2n a+8<=w2n hp ->Yfab head a.
Proof.
intros D start Site Kind Reach ActiveHead Fr Front Key Digits Ptr High Above Bound.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0085.QbGZ.quiet_after_init as(Closed&Init&Static&Delegate&K).
assert(Bad:YfA Yeg ProofBatch0085.QbGZ.Yfb9 ProofBatch0085.QbGZ.YfbA(Yh f)=false)by(destruct Kind as[->| ->];assumption).
destruct(Yfu _ _ _ Closed _ _ _ _ C Init Bad Site)as(q&st&Q&InitAt&Path).
pose proof(Yc7 Yeg _ _ _ _ C InitAt Q)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YhK0 input ctxt s0 k st bs D InitAt Key Digits)as(ws&hdr&Dig&Fit&Header&Limit&Rooms).
pose proof(YN _ _ C _ _ InitAt)as Cs.
pose proof(reached_trans _ _ _ _ _ _ Path Reach)as ToHead.
pose proof(reached_trans _ _ _ _ _ _ Site Reach)as Root.
assert(HeadRooms:YJe head(w2n a)).
{ refine(Yfaw _ _ _ head _ _ Cs K ToHead Rooms _);lia. }
refine(YfdM head hp a(YN _ _ C _ _ Root) (ex_intro _ hp(conj Ptr(conj(N.le_refl _)High)))_).
intros site u args ls rt p name actual als art Visit Here Dispatch entry At Called Family Enter handler Code Same Floor.
assert(G:globals entry=globals head)by exact(f_equal snd Same).
assert(A:YF entry child)by(unfold YF;rewrite G;exact ActiveHead).
assert(Below:w2n a<w2n child)by(destruct Fr as(L&_);lia).
assert(HR:YJe handler(w2n a))by(unfold YJe;change(globals handler)with(globals entry);rewrite G;exact HeadRooms).
assert(Caller:reached QG.entry_call start p entry).
{ eapply reached_trans;[exact Site|];eapply reached_trans;[exact Reach|].
exact(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _ Visit(call_child site u _ args _ ls rt Here Dispatch))At). }
assert(Mark:YO3 p=true).
{ destruct p;cbn[YJ]in Called;try contradiction;destruct Called as[->_];exact Family. }
destruct(YeP4 input ctxt s0 k p entry D Caller Mark)as(M&_&Gsha).
destruct(decide(name=strlit "pre_sha256"))as[->|Different].
{ assert(B:Qf9.bodyof(strlit "pre_sha256")=Yh guestFn_pre_sha256)by(vm_compute;reflexivity).
rewrite B in Enter,Floor|- *.
refine(Yfaj entry actual als art child _(w2n hp)M Gsha Enter A Fr Below ltac:(lia)_ Floor).
all:lia. }
destruct(decide(name=strlit "pre_ripemd160"))as[->|OtherName].
{ assert(Actual:reached QG.entry_call start(Yh guestFn_frame_start)head).
{ exact(reached_trans _ _ _ _ _ _ Site Reach). }
destruct(YeS4 input ctxt s0 k _ head D Actual)as(h&x&pad&RG).
destruct(Yfax head _ h x pad HeadRooms RG)as(H&X&Ppad).
assert(Ge:YGg entry h x pad)by(unfold YGg;rewrite G;exact RG).
assert(B:Qf9.bodyof(strlit "pre_ripemd160")=Yh guestFn_pre_ripemd160)by(vm_compute;reflexivity).
rewrite B in Enter,Floor|- *.
refine(Yfau entry actual als art child _(w2n hp)h x pad Code Ge Enter A Fr Below H X Ppad _ Floor).
lia. }
destruct(decide(name=strlit "pre_blake2f"))as[->|NoBlake].
{ assert(Full:YfJ(Qf9.bodyof b2R)handler a).
{ refine(YfbU entry actual als art child a Code Enter A Fr Below ltac:(lia)HR _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(Yh0 _ handler _ Code Full(Qf9.bodyof b2R,handler) (reached_root _ _)(checked_callee entry _ _ _ _ _(proj1 M)Enter)res final Eval). }
destruct(Yfbb name Family NoBlake OtherName Different)as[ClosedCase|Remaining].
2: {
assert(FrontA:w2n YG<=w2n a)by lia.
assert(Ws:FLOOKUP(globals head)(strlit "u256_ws")=Some(ValWord ws)).
{ rewrite(proj2(Yaf _ _ YePB _ _ _ _ Cs(proj2(proj2(proj2 ws_order_checks)))ToHead));exact Dig. }
assert(W:FLOOKUP(globals entry)(strlit "u256_ws")=Some(ValWord ws))by(rewrite G;exact Ws).
assert(Alloc:forall y sh xs tail' z,reached(Qf9.bodyof name)handler(DecCall y sh(strlit "alloc")xs tail')z ->exists ptr,Yn z ptr/\w2n a+8<=w2n ptr<=scratchStart).
{ intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
destruct(remaining_cases name Remaining)as[->|[InBn|[->|[->|[->| ->]]]]].
- exact(Yfbo Yfbs kzg_in entry actual als art child a(proj1 kzg_check)Yfbt M Gsha FrontA Enter A Fr Below Alloc).
- pose proof(YfcC entry name actual als art child a InBn(proj1 M)Enter A Fr Below Alloc)as Full.
intros res final Eval _;exact(Yh0 _ handler _ Code Full(Qf9.bodyof name,handler) (reached_root _ _)(checked_callee entry _ _ _ _ _(proj1 M)Enter)res final Eval).
- exact(YfcO entry actual als art child a ws M W ltac:(lia)ltac:(lia)Enter A Fr Below Alloc).
- destruct(YeP8 input ctxt s0 k p entry D Caller Mark)as(_&Layout).
exact(Yfca entry actual als art child a ws Layout FrontA M W ltac:(lia)ltac:(lia)Enter A Fr Below Alloc).
- refine(Yfcs entry actual als art child a(proj1 M)Enter A Fr Below Alloc _).
intros sub z VisitZ;apply(YfFh input ctxt s0 k p entry D Caller Mark sub z).
exact(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root p entry) (call_child p entry _ actual _ als art Called Enter))VisitZ).
- assert(MemberH:List.In(header_key,96)statT)by(right;right;left;reflexivity).
unfold root_keeps in K;rewrite forallb_forall in K.
assert(Hh:FLOOKUP(globals head)header_key=Some(ValWord hdr)).
{ rewrite(proj2(Yaf _ _(YIS _ _ MemberH)_ _ _ _ Cs(K _ MemberH)ToHead));exact Header. }
refine(YfdE entry actual als art child a(proj1 M)Enter A Fr Below Alloc _).
intros key span v[Eq|[]]V;injection Eq as<- <-.
change(FLOOKUP(globals handler)header_key=Some(ValWord v))in V.
assert(HG:globals handler=globals head)by exact(f_equal snd Same);rewrite HG in V.
rewrite Hh in V;injection V as<-;unfold Yl1;lia. }
assert(Full:YfJ(Qf9.bodyof name)handler a).
{ refine(YfbZ entry name actual als art child a ClosedCase Family Code Enter A Fr Below _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(Yh0 _ handler _ Code Full(Qf9.bodyof name,handler) (reached_root _ _)(checked_callee entry _ _ _ _ _(proj1 M)Enter)res final Eval).
Qed.
Import Qbe9 QbyT QZ QT Qag Qan Qaa Qft Qah QbP QQ Qac QbGK Qaf QJ Qbv QY QN QG Qlk Qae.
Lemma YhYj input ctxt s0 k op h en t ev rec tail root stack ws hp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0) (Yh(Yax op))h -> (op=244 \/op=250) ->reached(Yh(Yax op))h Ybn en ->YgdB en t ev rec tail root stack ->YOT(set_clock k s0)ws ->Yis(set_clock k s0)ws ->w2n YG<=w2n ws ->Yn en hp ->w2n hp<=scratchStart ->forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory en a.
Proof.
intros D Site Op Path(entry&last&child&cr&cm&out&At&Run&Back&Active&Cur&Fr&Lo&Gap&_&_&Ptr&Q&_&_&_&_&_&_&_&_&_&_&Keys&Low)Key Digits Front Heap Hi a Above Below.
rewrite(f_equal fst Back:memory t=memory last),<-(Low a ltac:(lia)).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Reach.
pose proof(reached_trans _ _ _ _ _ _ Site Reach)as Root.
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Ye8 input ctxt s0 k _ _ _(strlit "evm_empty")D Root(or_introl eq_refl))as Empty.
assert(Kind:Yax op=guestFn_op_staticcall \/Yax op=guestFn_op_delegatecall)by(destruct Op as[->| ->];[right|left];reflexivity).
assert(Hp:Yn entry hp)by(unfold Yn;rewrite Keys;[exact Heap|left;reflexivity]).
pose proof(YhYi input ctxt s0 k(Yax op)h entry child ws hp a D Site Kind Reach Active Fr Front Key Digits Hp Hi Above Below)as Keep.
assert(Link:load_table(memory entry)child 112=cm).
{ unfold load_table;unfold Yl in Ptr;rewrite Ptr;reflexivity. }
refine(Yfad entry last child cr out a(path_mapped _ _ _ _ M Root)Empty Active Cur Fr Gap _ _ Keep Run).
2:{ now rewrite Link. }
destruct Fr as(Base&Fit&_);change(w2n child+280<=2965299200)in Fit.
split.
- intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite Yq in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;subst a;rewrite Yq in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qc8Y.
Module Qc8Z.
Import Qc8Y Qb8p Qb8q QbzN.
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
Import QmW Qb8m Qbz8 Qc46 QaH Qbc.
Import QbeA Qbe9 Qbdv Qbwi QbdW Q18 QmB Q9A QbZJ QbdY Qbwj QbnZ Qbdw Qbdx Qbwk QbgI QbgP QEF QWb QbZA Q7X Qbc7 Qbwl QSf QE5 QbWs Qbn3 QbmT Qbwm Qbdr Qbe6 Qas QZ QT Qb1 Qan QaF FrameIterationWork Qbk QbJ QaG Qft Qzs QaE QoL Qbo QQ Qbu Qac Qhb Qai QJ Qab QlI QY QN QG Qaz.
Import QbnG QbnQ Qbf2 QNA QaU Qad Qae.
Import alignment.
Import Parameters.
Import Qc8X Qbzf QbyN QbyM QbyU QA1 Qaa QbU8 QbnE.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhYk cell dir floor packet limit op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YvN start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->(op=244 \/op=250) ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->YfD bs pl rows n bo arr tx log builder msg fence first s ->Ysm msg tx s ->Yfn bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n YG<=w2n pl -> (exists stop,Yn t stop/\aligned 3 stop/\w2n stop<=w2n Yy) ->let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit in w2n pl+64<=w2n bs ->Y5w start pl ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence -> (forall h pre result,reached Yz s(Yh(Yax op))h ->Yj h=Yj s ->evaluate(Ydu(Yh(Yax op)),h)=(result,pre) ->YaX result ->G pre) ->G t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_&Fields) (_&Marks&_)Layout SP(stop&Hstop&Al&Lim)G PL Input Low O BA FB Pre.
destruct(YgxY start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf&Chain).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof Joint as Joint0;destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(YfT input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Site))as Ms.
refine(YhKS head s t op bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit Ms ltac:(tauto)Fetch Call _).
intros h y r Hit Eq Run Flow End.
assert(Kind:Yax op=guestFn_op_staticcall \/Yax op=guestFn_op_delegatecall)by(destruct Op as[->| ->];[right|left];reflexivity).
refine(YhYh s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower h y(Yax op)r ev rec kb D Root(reached_trans _ _ _ _ _ _ Site Hit)U P Time Floor KeyGap Order Kind Eq Run Flow Before After Buf Arena Ms Fr Sep(proj1 X)Layout(ex_intro _ aa(ex_intro _ ak L)) (conj Ix(conj Fields Marks)) (fun pre result=>Pre h pre result Hit Eq)_).
intros pre en mid Prefix Data Reach Args Launch Live Record LayoutPre Gpre(value&Result)ReturnFrame.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as LocalHit.
pose proof(reached_trans _ _ _ _ _ _ Root LocalHit)as GlobalHit.
assert(Ok:YFi s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(YgbM input ctxt s0 k sys s s op lower bs pl rows n bo arr tx log buf address msg fence first lo D Root Site U P Time Floor Order Arena Joint0).
apply(YgbJ s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys s op lower kb D Root Site U P Time Floor KeyGap After Order Layout).
apply(YgSJ s bs pl rows n bo arr tx log buf address msg fence first lo start s op Ms Before After).
exact(YgS3 s bs pl rows n bo arr tx log buf address msg fence first lo start s op ev root stack rec tail l kb Before After M Buf Arena Ms eq_refl N X Layout(ex_intro _ aa(ex_intro _ ak L))h(Yax op)pre None Kind eq_refl GlobalHit Hit Eq Prefix I Missing). }
destruct Live as(((Pres&Stack&_&Slot) & (_&a&b&New) & (IxPre&OrderPre&Mark) &Msg&High) &_).
pose proof(Ygcw s pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo N X Hp Hi Ok High Record Slot)as Up.
pose proof(reached_trans _ _ _ _ _ _ GlobalHit Reach)as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.
pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ LocalHit Reach))as Le.
rewrite Launch in Le;cbn[snd]in Le.
pose proof(evaluate_clock _ _ _ _ Launch)as Le'.
pose proof(YwF input ctxt s0 k lower en D U P Here ltac:(lia))as Aen.
pose proof(YeG pre en ev rec(eq_sym Data)Stack)as St.
assert(Log:Yqc en ev rec).
{ unfold Yqc,Yl;rewrite<-(f_equal fst Data:memory pre=memory en).
exact(YVY _ _ _ _ Up(YRT _ _ _(proj1(proj1(proj2 X))))). }
pose proof(YgcW en mid ev rec(proj1 Men)Aen Fr Sep St Log Args Launch)as Push.
assert(Cs:YaC en ev rec tail).
{ exact(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St))) (Yhj pre en ev rec _(eq_sym(f_equal fst Data)) (Ygd7 s pre ev rec tail root stack Chain N Up)))). }
pose proof(YgdC en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push)as Entry.
pose proof(YhIT en mid _ Men Launch)as Keys.
pose proof LayoutPre as(w&q&items&_&PW&_&_&Cache&_).
pose proof(proj1 Cache)as(top&Htop&_&HighTop&_).
assert(He:Yn en top)by(unfold Yn;rewrite<-(f_equal snd Data:globals pre=globals en);exact Htop).
assert(Hz:Yn mid stop).
{ change(Yn(Yj mid)stop);rewrite<-ReturnFrame,<-(End value Result);exact Hstop. }
pose proof(Ygfa en mid ev rec tail root stack top stop Men He HighTop Hz Entry)as Growth.
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0&_&B0&_).
destruct(evaluate_invariants _ _ _ _ Launch)as(D1&_&B1&_).
assert(Keep:forall p,w2n pl<=w2n p ->w2n p+8<=w2n top ->memory mid p=memory pre p).
{ intros p Above Below.
rewrite(f_equal fst Data:memory pre=memory en).
exact(YhIe input ctxt s0 k op h en mid ev rec tail root stack pl top D GlobalHit Op Reach Entry Input SP He HighTop p Above Below). }
pose proof Cache as(_&_&_&ptr&_&_&_& (Hptr&_&_&AboveTx&_&_&_&FirstTop&_) &_).
unfold Yn in Hptr;rewrite Htop in Hptr;injection Hptr as<-.
pose proof(w2n_lt top).
destruct Cache as(_&_&_&hpC&oldC&freshC&warmC&Runtime&_).
refine(YhK3 head pre mid top stop bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit(YI _ _ _ _ Prefix(path_mapped _ _ _ _ M GlobalHit))Htop Hz Al(conj Growth Lim)_ _ _ Before ltac:(lia)Low O BA FB _ _(ex_intro _ hpC(ex_intro _ oldC(ex_intro _ freshC(ex_intro _ warmC Runtime))))Gpre).
- rewrite D1,D0,(proj2 Men);symmetry;exact(proj2(path_mapped _ _ _ _ M GlobalHit)).
- rewrite B1,B0;exact(reached_byte_order _ _ _ _ Reach).
- intros key I0;rewrite(f_equal snd Data:globals pre=globals en);exact(Keys key I0).
- intros;apply Keep;lia.
- intros watcha[watchEarly|(watchSmall&watchBound&watchFront&watchWork&_)].
+destruct watchEarly as[<-|[<-|[<-|[<-|[]]]]];apply Keep;rewrite Yq by lia;lia.
+destruct(proj1(Yf0i input ctxt s0 k sys driver head watcha D Root Path)watchWork)as(Dig&KeyA).
rewrite(f_equal fst Data:memory pre=memory en).
exact(YhYj input ctxt s0 k op h en mid ev rec tail root stack watcha top D GlobalHit Op Reach Entry KeyA Dig watchFront He HighTop watcha(N.le_refl _)ltac:(lia)).
Qed.
End Qc8Z.
Module Qc8a.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCm Qbwr QbZ4 QbcG QbX9 Q9A Qbca QO0 QYw QbdR Qbdw QEF QWb QbnH QHf QbZ2 QbZ3 QSf QL7 Qbwv QE5 QbWs QbZG Qas QZ QT Qli Q0X QDc Qb1 Qap Qcf QbD QaE Qfp Qbo Qql QdJ QmL QQ Qf2 QeU Qac Qaq QJ Qab Qaj QlI QN QG QCO Qak QAu QbST Qar Qa7 Qbym QaV QaG Qbyn Qup QA1.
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
Local Abbreviation LiveAt:=(Yx8 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Ywh s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YwM s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Ylc bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhYl head cell dir floor packet stop start h pre f0 r ev rec kb: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached QG.entry_call start(Yh f0)h ->Yj h=Yj s ->evaluate(Ydu(Yh f0),h)=(r,pre) ->YaX r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped start ->Yad s ev ->YZ s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Qb1.YaE s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ykw s bs pl rows n bo arr tx log builder msg fence first ev ->YgSP s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->YgcX bs pl rows n bo arr tx log buf msg fence first h f0 ev ->let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Q:=YhJ3 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb/\Q x in w2n pl+64<=w2n bs ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->G s -> (forall site args x p ls rt v z,mapped x ->Yad x ev ->YZ x ->YaE x ev rec ->YJ site(strlit "extend_memory")args ->reached QG.entry_call start site x ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(v,z) ->Yah v ->G x ->G z) -> (forall args x p ls rt v z,mapped x ->YH ev ->YF x ev ->Ykw x bs pl rows n bo arr tx log builder msg fence first ev ->QJ.entry_call x(strlit "warm_address")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YGQ(set_locals ls(dec_clock x))ev ->G x ->G z) -> (forall site args x p ls rt v z,YaE x ev rec ->Yff x bs pl rows n bo arr tx log builder msg fence first ->YJ site(strlit "ext_code_of")args ->reached(Ydu(Yh f0))h site x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YHd bs tx(set_locals ls(dec_clock x)) ->record_words x z rec/\(Layout x ->Layout z)) ->Tables s ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\Layout pre.
Proof.
intros Kind Hit H Run Flow Before After M0 Buffer Arena M Fr Gap Stack LayoutS Init Safe Price G0 Q0 Layout PL FL O BA FB Gs Expand Warm Lookup Seed.
pose proof(YhJ5 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop)as ShiftQ.
pose proof(YhJ4 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop)as SeedQ.
pose proof(YhJ6 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop)as HereQ.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact M).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YJs x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(YJr x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x z,Ypn x z ev ->(Links ev x/\Tables x/\YmS s x ev msg) ->(Links ev z/\Tables z/\YmS s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(YrG s x z ev msg Saved(YTF x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yze _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YAQ x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
destruct(YkK s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:Ye0 ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.YdI in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(Extra:=fun x=>Layout x/\Links ev x/\Tables x/\YmS s x ev msg).
assert(Shift:forall x z,Ypn x z ev ->Extra x ->Extra z).
{ intros x z D0((Lx&Qx) &T);exact(conj(conj(Y2c start x z bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory x z(proj1 D0))Lx)(ShiftQ x z(proj1 D0)Qx))(Move x z D0 T)). }
enough(Result:((Ylt s pre bs tx msg fence first ev rec a/\Extra pre) /\Yad pre ev/\YZ pre) /\record_words s pre rec).
{ destruct Result as(((W&Lp&Rest) &Bg) &R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
refine(record_step s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here x p ls rt v z Visit(((WaX&Lx0&Other) &BgX) &Rx)Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->Layout z -> ((Ylt s z bs tx msg fence first ev rec a/\Extra z) /\Yad z ev/\YZ z) /\record_words s z rec).
{ intros((W&T) &Bg)R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(Yg4 YgI _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ split;[exact(YhFw start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2 Lx)CellX(proj1 Lx0))|].
exact(SeedQ z(YI _ _ _ _ Body Mx) (Expand site' args x p ls rt v z Mx Bf Ga(proj1(proj2 Wa0))Hc Root Enter Body Good(HereQ x(proj2 Lx0)))). }
2:{ exact(YrM s x z rec Rx(Y8z start x z site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(Y0O start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y8m _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(YrG s x z ev msg Saved(conj Low High))).
- exact(proj2(YHO start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of").
{ apply Ync in Name;cbn in Name;intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeU f=true)by(destruct Fns as[->|[->| ->]];vm_compute;reflexivity).
exact(YjH(p,set_locals ls(dec_clock x))(proj1 Mx)(YsZ x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',YJ q(strlit "ext_code_of")args' ->reached(Ydu(Yh f0))h q y ->Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec/\(Layout y ->Layout z')).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(YHd bs tx(set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(YgcZ s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev Kind Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa&St&_) &_& (Ix&_) &_) &_).
exact(Lookup q args' y p' ls' rt' val' z' St Ix Here' Path Enter' Body' Key). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[YJ]in Here';try contradiction;destruct Here' as[->_];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _(fun _ _=>Miss))));discriminate. }
destruct Fns as[->|[->| ->]].
+assert(Key:YGQ(set_locals ls(dec_clock x))ev).
{ apply NNPP;intro Cold.
assert(Handler:exists opcode,(opcode=244 \/opcode=250) /\Ygd opcode=f0).
{ destruct Kind as[->| ->];[exists 250;split;[now right|reflexivity]|exists 244;split;[now left|reflexivity]]. }
destruct Handler as(opcode&Op&Fn0).
assert(Site:site=delegated_warm/\args=[Var Local(strlit "code_address")]).
{ rewrite<-Fn0 in Visit.
refine(YgS0 opcode h x site args Op Mh Visit Here _).
destruct(wmark(YhS opcode)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(YgS1 x ev ls Fr(proj2(proj2 I0))).
exact(YgRT opcode h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YMB bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init)site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj(fun _=>Cold)_)));discriminate. }
destruct I0 as((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga).
destruct(Y8Q s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz&Dz&Lz) &Bg).
pose proof Key as(addr&Arg&_).
destruct(YgS7 x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low&High&TableZ).
apply Join.
3:{ split;[exact(YhFx start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After Lx Bf Ga CellX Enter Body Good Key(proj1 Lx0))|].
exact(SeedQ z(YI _ _ _ _ Body Mx) (Warm args x p ls rt val z Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Enter Body Key(HereQ x(proj2 Lx0)))). }
2:{ exact(YrM s x z rec Rx(YUN x z ev rec(proj1(proj2 Wa))Gap High)). }
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(YrG s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as Floor;change(scratchStart<=w2n ev)in Floor;lia.
+pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YjG,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Path:reached(Ydu(Yh f0))h YjG en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
enough(Z:Live ev rec a z/\record_words s z rec/\Layout z)by exact(Join(proj1 Z)(proj1(proj2 Z))(proj2(proj2 Z))).
refine(YhJ8 en z val(fun y=>Live ev rec a y/\record_words s y rec/\Layout y)Mx Body _(fun u I=>proj2(proj2(proj1 I)))_ _).
*intros u y E D B(Lu&Ru&Su);split;[exact(Data0 u y Fr Gap Cls Before After E D B Lu)|].
split.
2:{ split;[|refine(ShiftQ u y _(proj2 Su))].
2:{ refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
refine(Y2c start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory u y _) (proj1 Su)).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
intros i I;unfold Yl;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
*intros u y Mu My Fresh(Lu&Ru&Su);split.
-- exact(YgYt s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- split;[|split;[exact(YhFn start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Fresh(proj1 Su))|exact(YhJ7 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop start u y address lo kb Mu My Fresh PL Before ltac:(lia)FL O BA FB(proj1 Su) (proj2 Su))]].
destruct Fresh as(_&_&_&_&Hi).
exact(YrM s u y rec Ru(YUN u y ev rec(proj1(proj2(proj1(proj1 Lu))))Gap Hi)).
*intros b ls0 ty val0 y Ent Run0.
destruct(Ext YjG en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly&Kp&Pass).
exact(conj Ly(conj(YrM s x y rec Rx Kp)(Pass(conj(Yj6 start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl(proj1 Lx0)) (ShiftQ x en(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl)))) (proj2 Lx0)))))).
+destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz&Kp&Pass).
exact(Join Lz(YrM s x z rec Rx Kp)(Pass Lx0)).
- split.
2:{ intros i _;unfold Yl;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H) (conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split;[exact(conj(Yj6 start s h bs pl rows n bo arr tx log buf address msg fence first lo kb Before After H LayoutS)(SeedQ h Mh(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h H Gs)))|].
split.
2:{ split.
2:{ split;[unfold Yl|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yze _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun k _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YEd s h H));split;auto|].
exact(YO5 s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End Qc8a.
Module Qc8b.
Import Qc1 Qd4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QO0 Qbdw QbyX Qbws Qap QbD Qbo QmL Qab Qar Q9A QEF QWb QE5 QbWs Qas QT Qli Qb1 Qan Qah QaE QyM QQ Qba Qac Qai Qaq QJ QaU QlI QY QN QG Qaz Qak Qup QA1 Qc8a Qbyo Qbyp Qbyq Qbym QdZ.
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
Local Abbreviation Tables:=(Ylc bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhYm head cell dir floor packet stop input ctxt s0 k sys lower h pre f0 r ev rec kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->Yaj bs tx -> (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->Yj h=Yj s ->evaluate(Ydu(Yh f0),h)=(r,pre) ->YaX r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad s ev ->YZ s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Qb1.YaE s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ykw s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n bo+72<=w2n fence ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre.
Proof.
intros D start main Sys Hit U P Time Sponge KeyGap Order Kind H Exec Flow Before After Buf Arena Mx Fr Gap St Layout Init Seed SP Nib OriginHead PL O BA Low FB Gs.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YQO s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order Layout)as Safe.
pose proof(YgcY s bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h f0 ev rec lower D Sys Hit U P Time Sponge Order Kind H Arena Fr St Init(proj1 Seed))as Pricing.
assert(Q:YhJ3 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre).
{ refine(proj2(proj2(proj2(YhYl s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet stop start h pre f0 r ev rec kb Kind(reached_trans _ _ _ _ _ _ Sys Hit)H Exec Flow Before After M Buf Arena Mx Fr Gap St Layout Init Safe Pricing PL Low O BA FB Gs _ _ _ Seed)))).
- intros site args x p ls rt v z Map Bf Ga Sx Here Path.
exact(YhJ9 head start x z ev rec bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop site args p ls rt v(proj1 M)Path Here Map Fr Gap Sx Bf Ga).
- intros args x p ls rt v z.
exact(YhJB head x z ev args p ls rt v bs pl rows n bo arr tx log builder msg fence first buf cell dir floor packet stop Before Low ltac:(lia)ltac:(lia)).
- intros site args x p ls rt v z Sx Handles Here At Enter Run Key.
destruct(YhFo address lo kb buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first D Sys Hit U P Time Sponge Order Before KeyGap After Gap Sx Handles Here At Enter Run Key)as(Rec&Pass).
split;[exact Rec|intros(Lay&Cat);split;[exact(Pass Lay)|]].
destruct Key as(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(Yg4 YgI _ _ _ _ _ _ _ _ Hit At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as Map.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Map)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YJ]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(proj1(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Handles eq_refl eq_refl eq_refl))as Idx.
destruct Idx as(RM&C&Idx).
pose proof(YaP _ _ _ _ Path)as T;rewrite Run in T;cbn[snd]in T.
apply(YhJ4 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z(YI _ _ _ _ Run Map)).
exact(YhJC input ctxt s0 k sys en z v lower head buf cell dir floor packet stop bs pl rows n bo arr tx log msg fence first target D Sys Path U P ltac:(lia)Sponge KeyGap After SP Nib OriginHead PL O BA Low(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl(YhJ6 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x Cat))RM C Idx Order Addr Mode Run). }
exact(YhJ6 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre Q).
Qed.
End Loss.
End Qc8b.
Module Qc8c.
Import QnM.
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
Import QmW Qb8m Qbz8 Qc46 QaH Qbc.
Import QbeA Qbe9 Qbdv Qbwi QbdW Q18 QmB Q9A QbZJ Qbwj QbnZ Qbdw Qbdx Qbwk QbgI QbgP QEF QWb QbZA Q7X Qbc7 Qbwl QSf QE5 QbWs Qbn3 QbmT Qbwm Qbdr Qbe6 Qas QT Qan QaF FrameIterationWork QaG Qft Qzs QaE QoL QQ Qbu Qac Qai QJ Qab QY QN QG Qaz.
Import QbnG QbnQ Qbf2 Qad Qae.
Import alignment.
Import Parameters.
Import Qc8X Qbzf QbyN QbyM QbyU QA1 Qc8Z Qc8b QdZ QbU8 QbnE.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhYn cell dir floor packet limit op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YvN start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->(op=244 \/op=250) ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->YfD bs pl rows n bo arr tx log builder msg fence first s ->Ysm msg tx s ->Yfn bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n YG<=w2n pl -> (exists stop,Yn t stop/\aligned 3 stop/\w2n stop<=w2n Yy) ->let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit in w2n pl+64<=w2n bs ->Y5w start pl ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->Ybe start pl ->G s ->G t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint Orders Read Layout SP Heap G PL Input Low O BA FB Nib Gs.
refine(YhYk cell dir floor packet limit op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint Orders Read Layout SP Heap PL Input Low O BA FB _).
destruct Orders as(_&Fields);destruct Read as(_&Marks&_).
destruct(YgxY start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf&Chain).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof Joint as Joint0;destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(YfT input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Site))as Ms.
intros h pre result Hit Eq Run Flow.
assert(Kind:Yax op=guestFn_op_staticcall \/Yax op=guestFn_op_delegatecall)by(destruct Op as[->| ->];[right|left];reflexivity).
exact(YhYm s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower h pre(Yax op)result ev rec kb D Root(reached_trans _ _ _ _ _ _ Site Hit)U P Time Floor KeyGap Order Kind Eq Run Flow Before After Buf Arena Ms Fr Sep(proj1 X)Layout(ex_intro _ aa(ex_intro _ ak L)) (conj Ix(conj Fields Marks))SP Nib(YjX input ctxt s0 k sys driver head D Root Path)PL O BA Low FB Gs).
Qed.
End Qc8c.
Module Qc8d.
Import Qc1 Qd4.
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
Import QbfW Qbns Qbz4 QbdG Qbdm QXZ Qbz9 Qbdo QfZ Qbz0 Qbz1 Qbfj QbzA Qbnt QbzB Qbdq Qbyz Qbz3 Q18 QyV QbzE Qbgj Qdl QbnH QE5 Qas QZ QT Qaw Qhh Qwr Qan QaF Qaa QbQ Qap QaG QaE QbFL QcB Qbo QQ Qba Qbu Qbc Qac Qai QJ Qab QY QN QG Qaz Qih QA1 Qbza Qbzg Qbzh Qbzi Qbzk Qbzl Qbzn Qbzo Qbzp Qbzs QbyZ Qag Qb5 Qev QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhYo head cell dir floor packet limit op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n(YE bs)+64<=w2n log ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->w2n YG<=w2n pl ->w2n bo+72<=w2n fence ->YhKL head cell dir floor packet limit start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->YhKT head cell dir floor packet limit start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap L0 PL OutLog BA FL Nib OriginHead SP FB Next. unfold YhKT.
intros second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep Stack Target Logs(tail&root&stack&Chain&Nest)Early Exec Eq Path0 Enter At0 Out Live Keep Up Read LP Body Flow(x&ls' &rt' &z&val&last&addr&Caller&Xsite&Clear&Xentry&Visit&A&Key&Got&Post&Tail&Exit)Gpre.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Site LocalHit)At0)as At.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Me.
pose proof(path_mapped _ _ _ _ Me Post)as Mp.
pose proof(YhJh s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got LP)as Fresh.
pose proof(YhKV s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got LP PL ltac:(lia)BA ltac:(lia)SP Nib OriginHead Gpre)as Gpost.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Site LocalHit)))as Mh0.
assert(Closed:forallb(Qag.entry_ok(Yag true)Yht)(functions guestAst)=true)by(vm_compute;reflexivity).
assert(Ck:keeps_key(Yag true)Yht(creation_body second)=true)by(destruct second;vm_compute;reflexivity).
assert(Index:forall q v,reached(creation_body second)h q v ->FLOOKUP(globals y)(Yag true)=FLOOKUP(globals v)(Yag true)).
{ intros q v Reach;exact(eq_trans(Yao _ _ Closed(creation_body second,h) (proj1 Mh0)Ck _ _ Run) (eq_sym(proj2(Yaf _ _ Closed _ _ _ _(proj1 Mh0)Ck Reach)))). }
pose proof(reached_trans _ _ _ _ _ _ At0 Post)as ToPost.
destruct(YgjV s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got)as(LivePost&Record&Fields&Zero&Preserve&Transfer).
destruct(Ygym _ _ ev rec o Mp Fr Sep(proj1(proj2(proj1(proj1 LivePost))))Flow Tail)as[(Refund&Steps)|Warm].
- assert(F:YaX r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(Ygyn u en mid y _ last ev rec r Me Fr Sep F Out Exit Refund Steps)as(St&Back).
split;[exact(YhIj head _ y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit Mp Gpost Back(Index _ _ ToPost))|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St)))).
- pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Site LocalHit)))as Mh.
destruct(Ygae h u x z second ls rt val Mh Path0 Enter Caller)as(prior&ca&Cut&Hp&Room&Limit&LocalKey).
pose proof(Early prior Cut)as BeforeAlloc.
destruct(proj2(proj2 BeforeAlloc))as(q&fp&sp& (Q&_) &_&Bound&_&_&_&Align&_).
pose proof(Ydo prior ca q Hp Q)as Equal;subst q.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yaa _ _ _ D);reflexivity. }
pose proof(YG8 start _ Yz M Base ltac:(vm_compute;reflexivity) (reached_trans _ _ _ _ _ _ Sys Site))as Scratch.
pose proof(proj1(proj1(proj2(proj2(proj1 BeforeAlloc)))))as PriorHandle.
destruct BeforeAlloc as((_& (_&aa&ak&Link) & ((_&Handle&_) &_) &_) &_).
assert(ScratchH:Yb5 h YcZ YcY YG).
{ unfold Yb5;rewrite(f_equal globals H:globals h=globals s);exact Scratch. }
pose proof(proj1(proj1(proj2(proj2(proj1 Live)))))as PreHandle.
destruct(YgcD h u prior pre ca second bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Mh ScratchH Path0 Cut Exec Hp(Room Bound)Floor PriorHandle PreHandle)as(owns&R&Own).
destruct(Preserve owns R)as(more&Rp&Ext).
destruct(YgcH h u prior pre ca second bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev aa ak Mh ScratchH Path0 Cut Exec Hp(Room Bound)Fr Floor Link Handle)as(Allocated&Safe).
pose proof(YhKb s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ At Post)U P Time Floor Order Before After Layout Mp Fr Sep Stack Align Flow(YhKY s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb _ last ev rec ca o Mp Fr Sep Stack Before After LocalKey(Transfer ca Safe)LivePost Flow(ex_intro _ more(conj Rp(Ext ca 24 Own)))Fresh Warm ltac:(lia)ltac:(lia)Gpost)PL ltac:(lia)BA ltac:(lia)SP Nib OriginHead)as Alive.
destruct(YhKd s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb _ last ev rec ca o Mp Fr Sep Before After Flow Alive)as[(v&Lv&Sv&Gv&ToV&Rec&Handles&Reject&Path&_)|Deploy].
{ assert(F:YaX r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(Ygyn u en mid y v last ev rec r Me Fr Sep F Out Exit Reject Path)as(St&Back).
split;[exact(YhIj head v y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit(path_mapped _ _ _ _ Mp ToV)Gv Back(Index _ _(reached_trans _ _ _ _ _ _ ToPost ToV)))|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 St)))). }
assert(OriginKey:Ycp bs tx msg fence first s addr).
{ destruct Target as(pm0&addr0&P0&A0&K0&Loc).
destruct Key as(_&pm&Ptr&MsgAt).
pose proof Live as(((_&_&_&Slot) &_&_&Msg&High) &_).
unfold Yl in P0,A0,Slot,Ptr,MsgAt.
rewrite<-(f_equal memory Eq:memory pre=memory en)in Ptr,MsgAt.
rewrite Slot,P0 in Ptr;injection Ptr as<-.
assert(F:Yl pre pm0 32=Yl s pm0 32)by(destruct Loc as[->|Top];[exact Msg|apply High;exact Top]).
unfold Yl in F;rewrite F,A0 in MsgAt;now injection MsgAt as<-. }
pose proof(YhKg s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ At Post)U P Time Floor Order Before After Layout Mp Fr Sep Stack Align Flow Deploy PL ltac:(lia)BA ltac:(lia)SP Nib OriginHead)as Checks.
pose proof(YhKi s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ At Post)U P Time Floor Before After Layout Mp Fr Sep Stack Align Checks PL ltac:(lia)BA ltac:(lia)FB SP Nib OriginHead)as Collision.
pose proof(YhKk s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb x z last ls' rt' val addr ev rec ca o(proj1(path_mapped _ _ _ _ Me Xsite))Xentry A OriginKey Mp Fr Sep Before After Flow Collision)as Nonce.
destruct(YhKp s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb ev rec _ last s ca o D Sys Site(reached_trans _ _ _ _ _ _ LocalHit(reached_trans _ _ _ _ _ _ At0 Post))U P Time Floor Order Before After Layout M KeyGap Mp Fr Sep Stack Nonce L0 PL OutLog BA FL Nib OriginHead SP FB)as(hit&entry&after&stop&sender&Gaft&_&LiveU&Band&Slots&Held&Tables&St&Stored&Step&High&Heap&CA&Sender&KeyA&NextA&RunA&Final).
destruct hit.
{ pose proof(path_mapped _ _ _ _ Mp NextA)as Ma.
pose proof(YggX after stop ev rec o Ma Fr Sep St Flow RunA)as Rf.
pose proof(Ygyl after stop ev rec o Ma Fr Sep St Flow RunA)as Pf.
assert(F:YaX r)by(destruct r;[exact Fl|exact Logic.I]).
destruct(Ygyn u en mid y after stop ev rec r Me Fr Sep F Out(eq_trans Exit Final)Rf Pf)as(Sy&Back).
split;[exact(YhIj head after y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit Ma Gaft Back(Index _ _(reached_trans _ _ _ _ _ _ ToPost NextA)))|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Sep(proj1 Sy)))). }
pose proof(Early prior Cut)as((_&_& (((RM&_) &_) &_) &_) &_).
pose proof(YgUd prior after bs tx msg fence first ca pl rows n bo arr log(BuilderKeyBuffer buf)RM Hp Align Held)as Owner.
assert(Hi:forall i,i<=216 ->Yl after ev i=Yl entry ev i).
{ intros i Small;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Next second h y r ev rec after stop o ca sender K LocalHit H Run Fl End(Ygh3 _ _ _ _ _ _ _ Out Body(eq_trans Exit Final)) (reached_trans _ _ _ _ _ _ At0(reached_trans _ _ _ _ _ _ Post NextA))RunA Flow Fr Lo Sep St Tables Sender KeyA CA Owner _ _ _ Stored Step Gaft).
+intros l L;rewrite Hi,Slots,(Fields 88(or_intror eq_refl))in L by lia;exact(YVY _ _ _ _ Up Logs l L).
+rewrite Hi,Slots by lia;rewrite Zero.
refine(YgcJ _ _ _(proj1 Me)_ _ Caller).
*unfold YF;rewrite<-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 Live)))))).
*unfold empty_word;rewrite<-(f_equal globals Eq:globals pre=globals en);exact(proj1(proj2(proj2(proj1(proj1(proj2(proj1(proj1 Live)))))))).
+exists tail,root,stack;split;[|exact Nest].
pose proof(proj1 St)as(Act&Cur&_);refine(conj Act(conj Cur _)).
refine(YqU s after ev rec _ _(proj2(proj2 Chain)) (proj1(Yra _ _ _ _ _ Nest))_).
intros q0([(i&Small& ->)|Above] &_).
*assert(B:w2n rec<=w2n(rec+n2w i)%w<w2n ev)by(rewrite Yq by(pose proof(w2n_lt ev);lia);lia).
rewrite High by lia;rewrite Band,Record by lia;apply Keep;lia.
*rewrite High by lia.
destruct LiveU as((_&_&_&_&Hu) &_);exact(Hu q0 Above).
Qed.
End Qc8d.
Module Qc8e.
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
Import Qno QbSK QmB QA1 Qup QcE Qas Qgl Qdz Qcs QfD QzL FrameIterationWork Qa3 Qbp QaP QaH Qbu QJ Qab QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qc8Q QbgI QbSF Qb9E Qb2 QaG QZ Qc8A.
Section Finish.
Local Abbreviation F:=HostMemory.HostMemory.
Context(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=Yh2(F:=F)bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Definition YhYp(start:state 64 F) (x y:state 64 F):Prop:=forall ep,evaluate(Qdz.epilogue_call,x)=(None,ep) -> (G ep ->Live ep ->Yk4 x ep ->eval ep Yl5=Some(ValWord(n2w 0)) ->reached Ybo x Ygx ep ->evaluate(Ygx,ep)=(None,y) ->Yb4 start y -> (exists next,Qbp.driver_prefix head next/\Yam Yap next=true/\ Yj next=Yj y/\clock next=clock y/\ Ygn start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)next) ->forall en,Yj en=Yj ep ->reached Ygx ep Qcs.finish_body en ->G en ->Live en ->Yk4 x en ->forall rec,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->Yl en rec 16=panSem.Word(n2w 2) -> (forall z rv,evaluate(Qcs.finish_body,en)=(Some(panSem.Return rv),z) ->Yj y=Yj z -> (G z/\Yg9Q bs pl rows n bo arr tx log buf msg fence first packet address en z)) /\ (forall z exn,evaluate(Qcs.finish_body,en)=(Some(Exception(strlit "EvmErr")exn),z) ->Yg8V en \/(G z/\Yg9Q bs pl rows n bo arr tx log buf msg fence first packet address en z))).
Lemma YhYq start x y:Yfn bs tx msg fence first x ->YMT x bs tx msg ->(forall ev,YF x ev ->Ybi x ev msg) ->YhYp start x y ->YhYY head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start x y.
Proof.
intros(_&_&Saved&_)Reads Links Sites ep Epi Ge Le Prot Kind At Arm By Next en Eq Hit Gen Len Pen.
specialize(Sites ep Epi Ge Le Prot Kind At Arm By Next en Eq Hit Gen Len Pen).
assert(Parent:parent_fields bs tx msg fence first x).
{ refine(conj Reads(conj Links _)).
intros child rec parent prev kind message rest Chain Link Ty.
exact(proj1(Saved rec parent(ex_intro _ child(ex_intro _ rec(ex_intro _((parent,prev)::rest)%list(conj Chain(or_introl eq_refl))))))). }
split.
- intros z rv R Z;right;right;split;[exact Parent|].
intros rec K V;exact(proj1(Sites rec K V)z rv R Z).
- intros z exn R;destruct(classic(Yg8V en))as[Room|No];[now left|].
right;right;right;split;[exact Parent|].
intros rec K V;destruct(proj2(Sites rec K V)z exn R)as[Room|Post];[contradiction|exact Post].
Qed.
Lemma YhYr start kb x y:YhY8 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb x y ->YhYp start x y.
Proof.
intros Exit ep Epi Ge Le Prot Kind At Arm By Next en Eq Hit Gen Len Pen rec K V.
specialize(Exit ep en).
assert(Post:forall z result,((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->evaluate(Qcs.finish_body,en)=(Some result,z) ->G z/\Live z).
{ intros z result Flow Run.
destruct(Exit z result Epi Kind At Arm Eq Hit Flow Run rec K V)as((ws&item&items&_&_&_&_&_&_&prior& (rn&State) &Floor) &Gz).
split;[exact Gz|exists prior;split;[exists rn,items;exact State|exact Floor]]. }
split.
- intros z rv R Z;destruct(Post z _(or_introl(ex_intro _ rv eq_refl))R)as(A&B);exact(conj A(or_introl B)).
- intros z exn R;destruct(Post z _(or_intror(ex_intro _ exn eq_refl))R)as(A&B);right;exact(conj A(or_introl B)).
Qed.
Lemma YhYs start x y: (forall z,Qbp.driver_prefix head z ->Yam Yap z=true ->G z/\Live z) ->YhYY head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start x y.
Proof.
intros Prefix ep Epi Ge Le Prot Kind At Arm By(z&Trace&On&Eq&_)en Same Hit Gen Len Pen.
destruct(Prefix z Trace On)as(Gz&Lz).
assert(Post:G y/\Live y).
{ exact(conj(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z y(eq_sym Eq)Gz) (YzM bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)z y(eq_sym Eq)Lz)). }
split;[intros;now left|intros;right;now left].
Qed.
End Finish.
End Qc8e.
Module Qc8f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QmW Qbs9 QpA Qpv QbWw QeD Qeb QbvF QeJ Qpw QT Qan Qa3 QaE Qbp QaP QaH Qb7 Qbc Qai QJ QY QN QG Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Theorem YhYt start head bs pl rows n bo arr tx log buf address msg fence first lo lower input ctxt s0 k sys cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n YG<=w2n bs ->lower<=cut ->YAK start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->Yrj head cut -> (forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->cut<clock x ->Yge x bs pl rows n bo arr tx log buf address msg fence first lo) ->YhD2 start head cut bs pl rows n bo arr tx log buf address msg fence first lo ->YgBZ start head cut bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros Decl Equal main Sys Path TimeSys U P After Before KeyGap Sponge Le EarlierAt Past Good Pack.
pose proof(YhD3 start head cut bs pl rows n bo arr tx log buf address msg fence first lo Good Pack)as Packet.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Root.
- intros x y j Prefix On Eval Active Time Head Bank Work Pending.
destruct(N.eq_dec(clock y)cut)as[Eq|Gt].
2:{ destruct(EarlierAt y(Qbp.prefix_next head x y Prefix On Eval)Active ltac:(lia))as(Sep&Buf&_);exact(conj Sep Buf). }
destruct(Yfo x On)as(w&G&Pos&Tick).
pose proof(evaluate_clock _ _ _ _ Eval)as T;change(clock y<=clock x-1)in T.
pose proof(Past x Prefix On ltac:(lia))as Bound.
destruct(classical_dec(Yh6M(dec_clock x)y j bs pl rows n bo arr tx log buf address msg fence first lo))as[(NC&pc&b&Pc&Fetch&Range&Scratch)|Other].
{ rewrite Equal in U,P,Root,Head,Bank|- *.
destruct Scratch as[Scratch|Prepared].
2:{ exact(YgDj input ctxt s0 k lower head x y j pc b bs pl rows n bo arr tx log buf address msg fence first lo Decl U P Root Prefix On Eval ltac:(lia)Head Bank Work NC Pc Fetch Range After Bound Prepared). }
exact(Yh63 input ctxt s0 k lower head x y j pc b bs pl rows n bo arr tx log buf address msg fence first lo Decl U P Root Prefix On Eval ltac:(lia)Head Bank Work NC Pc Fetch Before After Range Bound Scratch). }
destruct(classical_dec(Yh5z(dec_clock x)y j bs tx))as[Account|Rest].
{ pose proof(proj2(proj2(EarlierAt x Prefix On ltac:(lia))))as Joint.
rewrite Equal in U,P,Sys,Head,Bank|- *.
exact(Yh60 input ctxt s0 k lower sys head x y j bs pl rows n bo arr tx log buf address msg fence first lo Decl U P Sys Path TimeSys Sponge Before After KeyGap Prefix On Eval ltac:(lia)Head Bank Work Joint Bound Account). }
refine(Packet x y j Prefix On Eval Active Eq Bound Head Bank Work _ Other Rest).
destruct Pending as[Cleanup|(No&pc&b&Pc&Fetch&NE&NS&Kind)];[now left|].
right;split;[exact No|];exists pc,b;split;[exact Pc|split;[exact Fetch|split;[exact NE|split;[exact NS|]]]].
destruct Kind as[Hit|(_&Bad)];[exact Hit|].
exfalso;exact(proj2(proj2(Ysc x(dec_clock x)Bound eq_refl))_ Bad).
Qed.
End Qc8f.
Module Qc8g.
Import QC5.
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
Import list.
Import QaD QbhV QbNn QbNm QA1 QbZ Qup QFa QbO5 QbOC Qas QEo QjU Qb2 QZ QT QEW Qx5 Qeu FirstDirectRows QwW QFl Qvo Qap QaE QJy QQ Qba Qhl Qax QaC Qab Qbv QkM QaJ QN Qat Qaz Qbz QIJ QaT Qy6 Qa9 QaA.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
  Import QGR.
Lemma YhYu {F} sel(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ev fl a b prior kbuf address lo items v:let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbN x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in 216<=w2n bs ->mapped c ->YH ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->YfF c fl ev a b ->Ybi c ev msg ->Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->G c ->R c ->evaluate(Yh guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->Ymb c t bs tx msg fence first sel.
Proof.
intros builder G R Floor M Fr Ev Sk Car Links Order PL Gap After O BA Low Gc Rc Run.
pose proof(proj1 M)as C.
pose proof Car as(_&_&_&Wb0&_).
pose proof(Yk5 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rx.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
cbn[Yh guestFn_warm_storage_key body]in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs1&b1&ls1&rt1&v1&z1&u1&_&L1&Run1&Tail& ->).
assert(Cc:code c=Yi)by exact C.
unfold lookup_code in L1;lazymatch type of L1 with context[code ?st]=>assert(Cst:code st=Yi)by exact C;rewrite Cst,YCn in L1 end;destruct(_&&_)%bool in L1;[injection L1 as<- <- <-|discriminate L1].
set(c1:=set_locals(FEMPTY|++list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs1))(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact Sk.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YGf c1 z1 _ v1 C Sk1 Fit Run1)as ->.
destruct(YjU c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
assert(C1:code z1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
pose proof(YgW c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YIL c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
destruct(YdBt c1 z1 bs pl rows n bo arr tx log builder msg fence first ev fl a b Rc1(Yi5 c c1 fl ev a b eq_refl Car)Links Fr Order D1 B1 U1)as(Car1&Lz1).
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in Tail.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(m&Em&Er).
destruct(YbP _ _ x1 m None Em Logic.I)as(vs2&p2&ls2&rt2&v2&u2&A2&Lk2&Run2&_& ->).
assert(Cx1:code x1=Yi)by exact C1.
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite G1;exact Ev).
assert(Kl:FLOOKUP(locals x1)(strlit "k")=Some(ValWord(YE bs)))by(unfold x1;lk;reflexivity).
destruct(YeXK x1 ev(YE bs)vs2 p2 ls2 rt2 Cx1 Ev1 Kl A2 Lk2)as(tab& -> &Slot&T&K&V).
set(e:=set_locals ls2(dec_clock x1))in*.
pose proof Car1 as(_&Pb1&_).
assert(Tb:Yo b=tab)by(rewrite Pb1;unfold load_table;change(memory z1)with(memory x1);unfold Yl in Slot;rewrite Slot;reflexivity).
assert(Field:Yl e(owner_record warm_fields bs tx msg)(record_offset(Build_record_table 160 52 56 4))=Word(Yo b)).
{ unfold Yl in*;cbn[owner_record record_offset];rewrite Tb;exact(Y82 x1 _ _ tab Slot(proj2 Lz1)). }
assert(Re:Yak e bs pl rows n bo arr tx log builder msg fence first)by exact(YgW z1 e _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl).
pose proof Re as(hp&old&fresh&warm&Layout).
pose proof Layout as(Hp&Al&Lim&_&_&_&_&_&_&_&_&_&Wm&Gr&_&Bounds).
destruct(YWl e hp fl ev msg old fresh warm a b _ Wm Gr(Yi5 z1 e fl ev a b eq_refl Car1)Lz1)as(Warm&_&Tb2).
assert(Me:mapped e)by(split;[exact Cx1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]).
assert(Ge:G e).
{ apply(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 e eq_refl).
exact(Y1D head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)PL BL Gap ltac:(lia)O BA Low G1 D1 B1 U1). }
assert(Rentry:R e).
{ apply(Yc2 z1 e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(YD2 c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1(Yc2 c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)). }
change(Yl e msg 160=Word(Yo b))in Field.
pose proof Ge as(_& (WarmOrder&_) &_).
pose proof(proj1(proj1 Ge))as(_&_&_&_&_&_&_&_&TF&FM&_).
assert(Q:YMH(Yo b)(array_order(table_arrays_at b))(Yde(table_arrays_at b)) (YE bs)hp(Yaw b)).
{ destruct WarmOrder as(A&B).
unfold load_table in B;unfold Yl in Field;rewrite Field in B.
change(w2n(load_table(memory e)msg 152)+88<=w2n(Yo b))in B.
left;left;rewrite Wb0;lia. }
rewrite<-Tb in T.
assert(Final:Yj(YcX c u1(strlit "k"))=Yj u2).
{ change(Yj u1=Yj u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _<-;reflexivity. }
assert(Pre:Ycb c e bs tx msg fence first).
{ refine(YKm c e(n2w 88)bs pl rows n bo arr tx log builder msg fence first Rx(N.le_refl 88)_ Order G1 D1 B1(fun ptr _ _ W=>U1 ptr W)).
change(w2n(n2w 88:word 64))with 88;lia. }
refine(YiS c e _ bs tx msg fence first sel(YhOn c e _ _ _ _ _ _ Pre _)_).
{ intros ptr LoP _;apply U1;right;lia. }
refine(YiS e u2 _ bs tx msg fence first sel _(Ypf u2 _ bs tx msg fence first sel Final)).
intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(Ow:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yi6 e bs tx msg fence first base X Re RX)as Tables.
assert(BsR:Ow bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:Ow tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:Ow fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(Yfx8 e u2 bs tx msg fence first b hp _ _ v2 Ow BsR TxR MsgR Me Tables(or_intror Field)Tb2 Hp Q T K V Run2)as(Post&Keep&_).
split;[exact(Yen u2 bs tx msg fence first Ow X(fun ptr len I=>or_intror I)Post)|].
intros ptr size loc Hit _ _ Cell;exact(Keep ptr size loc(or_intror Hit)Cell).
Qed.
End Qc8g.
Module Qc8h.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QbhV QMm QA1 QbIl Qup QbO8 QbIm QFa QbIn Qas QT Qa4 Qx5 QwW QD2 Qvo Qaa Qap QgJ QaE QdJ QQ Qba Qbe Qac Qkr Qaq QJ QN SiteTracker Qaz Qbz Qad.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Local Example warm_ev:call_global_check(strlit "ev")(preserves_key(strlit "ev")8)(Yh guestFn_warm_storage_key)=true.
Proof. vm_compute;reflexivity. Qed.
Import QGR Qc8g.
Theorem YhYv {F} sel(head h x y:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b site f args body ls rt v:let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbN s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped h ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->lreach(Yh guestFn_op_sload)h site x ->YJ site f args ->YIj f=true ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs)) ->G x ->R x ->Ymb x y bs tx msg fence first sel.
Proof.
intros builder G R M Links Ev Fr Kb K88 Kpl Sk Order PL Gap After O BA Low At Here Allow En Run Ex Sx Gx Rx.
assert(KB:w2n kb+128<=w2n bs)by lia.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Mx.
pose proof(proj1 Mx)as C.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
set(c:=set_locals ls(dec_clock x))in*.
unfold YIj in Allow;apply existsb_exists in Allow as(q&I&E);apply bool_decide_spec in E;subst q.
destruct(classic(f=strlit "warm_storage_key"))as[->|Other].
{ pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En Yxg)as ->.
pose proof(YUr h bs pl rows n bo arr tx log builder msg fence first ev kb a b Links K88 KB)as Cold.
destruct(Y8S h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 Links)Ev Fr(proj2(proj2 Links))Kb K88 KB Sk Order Cold x site _ args At Here(or_introl eq_refl))as((_&_&_&L) &_&Ready).
destruct(Ready eq_refl)as(fl&a' &b' &Car&_).
apply(YiS x c y bs tx msg fence first sel(Ypf x c bs tx msg fence first sel eq_refl)).
exact(YhYu sel head c y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ev fl a' b' prior kbuf address lo items v ltac:(lia)Mx Fr Ex Sx(Yi5 x c fl ev a' b' eq_refl Car)L Order PL Gap After O BA Low(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx) (Yc2 x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run). }
assert(Foot:globals y=globals x/\ ((forall u,w2n u+8<=w2n Yy ->memory y u=memory x u) \/Yeh x y(w2n kb)32 \/Yeh x y(w2n(YE bs))52)).
{ cbn[List.map List.In]in I.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];[ | | | |contradiction].
- destruct(YSx x ev(strlit "stack_pop")args 1 _ ls rt _ y eq_refl Mx Fr Ex En Run Logic.I)as(A&_&_&W).
split;[exact A|left;exact W].
- pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
destruct(Yxe guestFn_op_sload h x y site args body ls rt _ kb(or_introl eq_refl)(proj1 M)Kb Fit At Here En Run Logic.I)as(A&W).
split;[exact A|right;now left].
- pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En YJU)as ->.
destruct(YLe c y v(YE bs)C Sx ltac:(pose proof(w2n_lt log);lia)Run)as(A&_&_&_&W&_).
split;[exact A|right;right;exact W].
- pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En QD2.charge_lookup)as ->.
destruct(YKq c y ev v Ex Run)as(A&W).
split;[exact A|left].
destruct Fr as(Start&Top&_);change scratchEnd with 2965299200 in Top;change scratchStart with(w2n Yy)in Start.
intros u H;apply W;intros ->;rewrite Yq in H by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Foot as(Gl&W).
pose proof Rx as(_& (_&_&_&_&_&RM&_) &_).
refine(YhOn x y bs tx msg fence first sel _ _).
2:{ intros u High End;pose proof RM as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
destruct W as[Heap|[Key|Block]];[apply Heap;exact End|apply Key;right;lia|apply Block;right;lia]. }
refine(YKm x y kb bs pl rows n bo arr tx log builder msg fence first RM K88 KB Order Gl D B _).
intros u End A H;destruct W as[Heap|[Key|Block]];auto.
Qed.
End Qc8h.
Module Qc8i.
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
Import alignment.
Import asm.
Import QaD QbNn QbNf QbNm QA1 QbNh Q8D QbZ Qup QbOM Qas QZ QT QU Qrz FirstDirectRows Qwr QwW Qvo Qap QaE QQ Qba QJ Qab QkM QN Qat SiteTracker Qaz QLj Qae QcU.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Import QeO QaD Qio QbNf QbNg QA1 QbNh QbZ Qup QbOM Qas QZ QT QU Qrz Qvo QaE QQ Qba Qab QkM QN Qat Qaz QLj QaT Qae QbE Qa0 QcU QGR.
Theorem YhYw {F} sel(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L key result:let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp in let R:=fun x=>YbN x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in mapped s ->w2n log+YP<=w2n tx ->Yhw s bs key ->G s ->R s ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return result),t) ->Ymb s t bs tx msg fence first sel.
Proof.
intros builder G R M After Ready Before Rows K Run X Rx.
pose proof Rows as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun b len=>base b len \/X b len).
pose proof(Yi6 s bs tx msg fence first base X RM Rx)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
pose proof Tables as(hp&os&fs&ws&H&A&Lim&_&_&_&_&_&Bsg&_).
destruct(YgmL s bs key hp H A Ready)as(tab&Slot&Target).
destruct(Yp7 s t bs tab result(proj1 M)Bsg Slot Run)as(en&fin&ret&addr&Entry&Exit&Input&T&Key&V&Body).
unfold Ya in K,Input;rewrite K in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(SlotE:Yl en bs 72=Word tab)by(change(Yl(Yj en)bs 72=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h&r&P&Rq&Row&Q);exists h,r;split.
- change(Yn(Yj en)h);now rewrite Entry.
- exact(conj Rq(conj(YiZ s en h r Entry Row)Q)). }
destruct(Yfw8 en fin bs tx msg fence first tab key(n2w 1)ret O BsR TxR MsgR Me(Ywg s en bs tx msg fence first O Entry Tables) (or_introl SlotE) (Yfw2 en O tab key TargetE)T Key V Body)as(Final&Protected&_).
pose proof(Ywg fin t bs tx msg fence first O Exit Final)as Own.
split;[exact(Yen t bs tx msg fence first O X(fun b len P=>or_intror P)Own)|].
intros ptr size loc Hit _ _ Cell.
rewrite(f_equal(@memory _ _)Exit:memory t=memory fin),<-(f_equal(@memory _ _)Entry:memory en=memory s).
exact(Protected ptr size loc(or_intror Hit)Cell).
Qed.
Theorem YhYx {F} sel(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L:let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp in let R:=fun x=>YbN x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in mapped s ->w2n log+YP<=w2n tx ->Yaj bs tx ->G s ->R s ->Ya s(strlit "k")(YE bs) ->evaluate(Yep 24 "k",s)=(None,t) ->Ymb s t bs tx msg fence first sel.
Proof.
intros builder G R M After Order Before Rows K Run X Rx.
pose proof Rows as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun b len=>base b len \/X b len).
pose proof(Yi6 s bs tx msg fence first base X RM Rx)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
pose proof Tables as(hp&os&fs&ws&H&A&Lim&_&_&_&_&_&_&Tsg&_&Tx&_).
destruct(Ybv s tx _ _ spec Tx Member)as(pre&item&post&Parts& (Slot&_)).
set(tab:=Yo item).
set(key:=YE bs).
destruct(Ymj s t 24 "k" tx tab key(proj1 M)Tsg Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(SlotE:Yl en tx 24=Word tab)by(change(Yl(Yj en)tx 24=Word tab);rewrite Entry;exact(proj2 Slot)).
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp s en Entry Before)as Pre.
assert(Mark:Yfw6 en bs tx tab)by(right;exists spec;split;[exact Member|split;[cbn;tauto|exact SlotE]]).
pose proof(active_key_region bs pl rows n bo arr tx log builder)as Reg.
assert(Q:Yfw1 en O tab key).
{ exact(YfxR head en bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp tab O Pre SlotE(or_introl(or_introl Reg))Order). }
destruct(Yfw8 en fin bs tx msg fence first tab key(n2w 1)ret O BsR TxR MsgR Me(Ywg s en bs tx msg fence first O Entry Tables)Mark Q T Key V Body)as(Final&Protected&_).
pose proof(Ywg fin t bs tx msg fence first O Exit Final)as Own.
split;[exact(Yen t bs tx msg fence first O X(fun b len P=>or_intror P)Own)|].
intros ptr size loc Hit _ _ Cell.
rewrite(f_equal(@memory _ _)Exit:memory t=memory fin),<-(f_equal(@memory _ _)Entry:memory en=memory s).
exact(Protected ptr size loc(or_intror Hit)Cell).
Qed.
End Qc8i.
Module Qc8j.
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
Import alignment.
Import asm.
Import QbhV Q9L QD4 Qju QbNn QbNf QbNm QA1 Q8D QbZ Qup QFa QbON QbO5 QbOM QbFk QbFi Qas QT QEW QU Qbg Qeu FirstDirectRows Qwr QwW Qan Qvo Qap QgJ QaE QQ Qba QJ Qab QkM QN Qat SiteTracker Qaz Qbz QIJ QaA.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Import QGR Qc8i.
Theorem YhYy {F} sel(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws cache kb:let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbN x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in w2n YG<=w2n pl ->mapped c ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YbV c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhw c bs addr ->G c ->R c ->evaluate(Ygf,c)=(Some(panSem.Return v),t) ->exists mid last,lreach Ygf c YDz mid/\ evaluate(YDz,mid)=(Some(panSem.Return v),last) /\Yj t=Yj last/\ Ymb c mid bs tx msg fence first sel/\ Ya mid(strlit "addr")addr/\Yhw mid bs addr/\YbV mid ws cache kb bs pl rows n bo arr tx log builder msg fence first/\G mid/\R mid.
Proof.
intros builder G R Sponge M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run.
pose proof(proj1 M)as C.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
cbn[Ygf Yh guestFn_get_storage body]in Run.
destruct(Yxm Ygf c c t _ _ _ _ _ v(lr0 _ _)Run)as(b&ls&rt&val&z1&last&En&Run1&L&Tail& ->).
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En YCn)as ->.
set(c1:=set_locals ls(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact Sk.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YGf c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(YjU c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in*.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid&Mark&End).
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- assert(Mx:mapped x1)by exact(YI _ _ _ _ Run1 M).
pose proof(Yk5 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
assert(Pre:Ycb c x1 bs tx msg fence first).
{ pose proof Rc0 as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
refine(YKm c x1(n2w 88)bs pl rows n bo arr tx log builder msg fence first Rc0(N.le_refl 88)_ Order G1 D1 B1(fun a _ _ W=>U1 a W)).
change(w2n(n2w 88:word 64))with 88;change(2701132496<=w2n pl)in Sponge;lia. }
refine(YiS c x1 mid bs tx msg fence first sel(YhOn c x1 _ _ _ _ _ _ Pre _)_).
{ intros a Lo _;apply U1;right;pose proof Rc0 as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_);lia. }
assert(Gx:G x1).
{ apply(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 x1 eq_refl).
exact(Y1D head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)PL BL Gap ltac:(lia)O BA Low G1 D1 B1 U1). }
refine(YhYx sel head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items Mx After Order Gx _(YaS _ _ _)Mark).
apply(Yc2 z1 x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(YD2 c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1(Yc2 c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)).
- split.
+destruct(YbP _ _ x1 mid None Mark Logic.I)as(vs&p2&ls2&rt2&v2&u2&_&_&_&_& ->).
change(Ya x1(strlit "addr")addr);apply Yat;[discriminate|exact Addr].
+split.
{ pose proof(Yk5 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof(YgW c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YIL c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(YgmP c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1(Yiy c c1 bs addr eq_refl Key))as Kz.
exact(YgmR x1 mid bs pl rows n bo arr tx log builder msg fence first addr(YE bs) (YgW z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl) (Yiy z1 x1 bs addr eq_refl Kz) (YI _ _ _ _ Run1 M) (YaS _ _ _)Mark). }
assert(Mx:mapped x1)by exact(YI _ _ _ _ Run1 M).
assert(Gx:G x1).
{ apply(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 x1 eq_refl).
exact(Y1D head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)PL BL Gap ltac:(lia)O BA Low G1 D1 B1 U1). }
split.
*pose proof(Y68 c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first(YcV c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache)Order G1 D1 B1 U1)as Cz.
exact(YfxV head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ws cache kb Gx(YcV z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz)Order Mx(YaS _ _ _)Mark).
*refine(YfxT head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items Mx After Order Gx _(YaS _ _ _)Mark).
apply(Yc2 z1 x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(YD2 c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1(Yc2 c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)).
Qed.
End Qc8j.
Module Qc8k.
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
Import list.
Import pan_commonProps.
Import QA1 Qas QT Qan Qai Q6S QJ QN Qau QG Qb9y QaT Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcD QbOX QbR Qat QaR QnM QdZ.
  Theorem YhYz input ctxt s0 k sys s t bs pl tx msg fence first ws item lower ret(X:word 64->N->Prop)owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ycy s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->Ybe start pl ->Ya1 start ws ->Yay s ws item ->Yau X item ->Y7 s bs tx msg fence first owns ->evaluate(Ycy,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->forall b len x,X b len ->owns b len ->w2n msg+176<=w2n b ->YD b len x ->memory t x=memory s x.
Proof.
intros D start Sys At U P SP PL Order Work(hp&H&_&Limit&_&Ready)Gap(h&_&_&_&Ptr&_&_&BT&TF&FM&_&_&_&_&_&_&_&_&_&Bounds)Run Time b len x Region Own Above Cell.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof Work as(_&_&_&nib&Nib&_).
pose proof(YjX input ctxt s0 k sys Ycy s D Sys At)as Eq.
pose proof(Order nib Nib)as Low.
pose proof Cell as(L&_).
refine(Yf46 input ctxt s0 k sys s t ret nib hp x lower X D Sys At U P H Limit(eq_trans Eq Nib)ltac:(lia)ltac:(lia)_ _ Run Time).
- exists b,len;exact(conj Region(conj Cell(Bounds b len Own))).
- refine(YEZ input ctxt s0 k sys s hp ws item lower X D Sys At U P H Limit Work Ready Gap _).
rewrite Run;exact Time.
Qed.
End Qc8k.
Module Qc8l.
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
Import list.
Import QD4 Qju QA1 Q8D Qbhk Qbhf Qup QFa QbOK QbFk QbOS QbhY Qas QT QU Qan Qvo QaE QnM QQ Qba Qac Qai Q6S QgV QJ QbR Qab QY QN SiteTracker QG Qaz QbOX Qbz QdZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Import QGR Qc8i Qc8j Qc8k Qat.
Theorem YhZ0 {F} sel(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws cache kb:let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbN x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in w2n YG<=w2n pl ->mapped c ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YbV c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhw c bs addr -> (forall before last,reached Ygf c Ycy before ->Ya before(strlit "addr")addr ->YbV before ws cache kb bs pl rows n bo arr tx log builder msg fence first ->G before ->R before ->evaluate(Ycy,before)=(Some(panSem.Return v),last) ->clock t<=clock last ->Ymb before last bs tx msg fence first sel) ->G c ->R c ->evaluate(Ygf,c)=(Some(panSem.Return v),t) ->Ymb c t bs tx msg fence first sel.
Proof.
intros builder G R Sponge M Addr Sk Order PL Gap After O BA Low Cache Key Witness Gc Rc Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall x y,Yj y=Yj x ->G x/\R x ->G y/\R y).
{ intros x y Eq(Gx&Rx);split.
- exact(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(Yc2 x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(YhYy sel head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws cache kb Sponge M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run)as(mid&last&L&End&Close&Prefix&A&Km&Cm&Gm&Rm).
apply(YiS c mid t bs tx msg fence first sel Prefix).
refine(YiS mid last t bs tx msg fence first sel _(Ypf last t bs tx msg fence first sel Close)).
pose proof(Y8 _ _ _ _ L)as Visit.
destruct(YfyQ Ygf c mid last addr v Visit(proj1(path_mapped _ _ _ _ M Visit))A End)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- exact(Ypf mid last bs tx msg fence first sel Frame).
- destruct(Move mid mark Entry(conj Gm Rm))as(Gk&Rk).
pose proof(Ygmm head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value(path_mapped _ _ _ _ M AtMark)After(Yiy mid mark bs addr Entry Km)Gk Rk K Write)as(Slab&W).
destruct(Move marked before Next W)as(Gb&Rb).
apply(YiS mid mark last bs tx msg fence first sel(Ypf mid mark bs tx msg fence first sel Entry)).
apply(YiS mark marked last bs tx msg fence first sel(YhYw sel head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value(path_mapped _ _ _ _ M AtMark)After(Yiy mid mark bs addr Entry Km)Gk Rk K Write)).
apply(YiS marked before last bs tx msg fence first sel(Ypf marked before bs tx msg fence first sel Next)).
refine(YiS before done_ last bs tx msg fence first sel _(Ypf done_ last bs tx msg fence first sel Exit)).
pose proof(Y6l mark marked bs pl rows n bo arr tx log builder msg fence first ws cache kb addr value(YcV mid mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Cm) (Yiy mid mark bs addr Entry Km) (path_mapped _ _ _ _ M AtMark)K Write)as Ck.
apply(Witness before done_ AtWitness Ab(YcV marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first Next Ck)Gb Rb Read).
assert(Bound:clock(snd(evaluate(Ygf,c)))<=clock(snd(evaluate(Ycy,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(YF5 _ _ _ _ H)]. }
rewrite Run,Read in Bound;exact Bound.
Qed.
Theorem YhZ1 sel input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbN x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys Ygf c ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybe start pl ->Ya1 start ws ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->Yhw c bs addr ->YbV c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yhz bs pl bo tx log msg fence items item ->G c ->R c ->evaluate(Ygf,c)=(Some(panSem.Return v),t) ->lower<=clock t ->Yau sel item ->Ymb c t bs tx msg fence first sel.
Proof.
intros D start main builder G R Map Sys At U P Sponge Order Work Addr Sk KeyOrd PL Gap After O BA Low Key Cache Sep Gc Rc Run Time Apart.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
refine(YhZ0 sel head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb Sponge(path_mapped _ _ _ _ Map Root)Addr Sk KeyOrd PL Gap After O BA Low Cache Key _ Gc Rc Run).
intros before last Site _ Cb Gb Rb Read Cut.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(proj1 Cb)as(hp&Ptr&_&Limit&_&Ready).
pose proof Work as Proj.
destruct Proj as(_&_&_&nib&Nib&_).
pose proof(YjX input ctxt s0 k sys Ycy before D Sys Visit)as Eq.
assert(End:lower<=clock last)by lia.
intros X RX;split.
2:{ intros b len x Own I High Cell.
exact(YhYz input ctxt s0 k sys before last bs pl tx msg fence first ws item lower v sel X D Sys Visit U P Sponge PL Order Work(proj1 Cb)Apart RX Read End b len x I Own High Cell). }
refine(YgmC input ctxt s0 k sys head before last bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items nib lower v D Sys Visit U P Gb Rb PL _ After O BA Low Sponge(eq_trans Eq Nib) (Order nib Nib)_ Read End X RX).
- destruct KeyOrd;lia.
- apply(YEZ input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready(YfxO before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact End.
Qed.
End Qc8l.
Module Qc8m.
Import QbA0 QbOf QnM Qc1 Qd4 Qat Qb9z.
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
Import list.
Import pan_commonProps.
Import QlK Qfa Qbf QbhV QbNa QD4 Qju QbNn QbaA Qtq Qzk QMm QbO7 QA1 QzF Q8D Qbhj Qbhl Qup QbNd QbO8 QbNX QbIr QbOJ QFa QbOK QbIn QbOa QbNW QbIy QbIz QbIx Qh0 Qas QZ QT Qag Qa4 QU QZl QmM QeY QRA QazB QazA Qan Qvo QaF Qap Qzs QaE Qaxd QaV QdJ QQ QbF Qba Qzo Qf2 Qx7 Qac Qai QdF Qct Qaf Qc4 Qaq QJ QaU QbR Qaj Qb5m QY Qaxc Qnc QN SiteTracker Qdu QG QMy Qaz Qbz Qae QdZ Qad.
Import QGR Qc8h Qc8l Qat.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Theorem YhZ2 sel input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbN s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sload)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybe start pl ->Ya1 start ws ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) -> (Yst ev cm kb \/ (w2n cm+40<=scratchStart/\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yhw h bs target ->YbV h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhz bs pl bo tx log msg fence items cache ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->Yau(YLF pl)cache ->Yau sel cache ->G h ->R h ->lreach(Yh guestFn_op_sload)h site x ->YJ site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->Ymb x t bs tx msg fence first sel/\G t/\R t.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Slot Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Apart Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(Ygmi head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache At Here)as(Gx&Rx&Cx&Keys&Shape&Slab).
subst site.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
assert(T:Ya x(strlit "target")target).
{ destruct Slot as[Safe|(Top&Away)].
- exact(YgU1 h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At).
- exact(YfxM h x ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell At). }
destruct(YfxN x target args p ls rt(Ydb _ _ _ _(proj1 M)At)T Here En)as(-> &Addr).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ At)Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
split.
apply(YiS x c t bs tx msg fence first sel(Ypf x c bs tx msg fence first sel eq_refl)).
exact(YhZ1 sel input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low(Yiy x c bs target eq_refl(Keys target Key)) (YcV x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx) (Yc2 x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run Time Apart).
exact(Ygmr input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low(Yiy x c bs target eq_refl(Keys target Key)) (YcV x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep HeadNib InputGap(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx) (Yc2 x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run Time).
Qed.
Local Example stack_ws:forallb(preserves_key(strlit "ws")7)Y5d=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YhZ3 sel input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target rec r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbN s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sload)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybe start pl ->Ya1 start ws ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,reached(Yh guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) -> (Yst ev cm kb \/ (w2n cm+40<=scratchStart/\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yhw h bs target ->YbV h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhz bs pl bo tx log msg fence items cache ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->Yau(YLF pl)cache ->Yau sel cache ->G h ->R h ->w2n rec+104<=w2n ev ->Yiq h ev rec ->YQT h rec bs pl rows n bo arr tx log builder msg fence first ev ->evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yah r ->lower<=clock t ->Ymb h t bs tx msg fence first sel/\R t/\YdX h t ev rec.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Slot Ptr Cell Key Cache Sep HeadNib InputGap Apart Gh Rh Room Live Frames Run Good Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(YfhH h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r M Links Ev Fr Room Kb K88 ltac:(lia)All Order Frames Live Run Good)as(Bank&Meter&Sites).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(LiveCache:=fun y=>Ymb h y bs tx msg fence first sel).
set(Q:=fun y=>LiveCache y/\G y/\R y).
assert(Limit:w2n bs+80<=scratchStart).
{ pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
change(w2n Yy)with scratchStart in Lim;lia. }
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mx Eq Dom Byte(Hx&Gx&Rx).
split.
{ intros X RX;destruct(Hx X RX)as(RXx&Frame).
split;[|intros;rewrite(f_equal fst Eq:memory y=memory x);eapply Frame;eassumption].
refine(Yji x y bs tx msg fence first X RXx Dom Byte _ _).
- intros;now rewrite(f_equal snd Eq:globals y=globals x).
- intros;now rewrite(f_equal fst Eq:memory y=memory x). }
assert(Op:YlR x y).
{ refine(conj(f_equal snd Eq)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Eq:memory y=memory x). }
exact(conj(YQs head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx) (YzW x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Op Rx)). }
assert(Post:Q t).
2:{ exact(conj(proj1 Post)(conj(proj2(proj2 Post))Bank)). }
refine(Y1j(Yh guestFn_op_sload)h Q Move YP8 _ M sload_checked r t(conj(Ypf h h bs tx msg fence first sel eq_refl) (conj Gh Rh))Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here x body ls rt o z Visit(LiveX&Gx&Rx)En Body Flow.
pose proof(Y8 _ _ _ _ Visit)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(Sites site x Visit)))as Current.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
unfold YP8 in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:YAS f=true \/f=strlit "charge_gas").
{ unfold Yux in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcN f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
destruct(YDF _ h x ev rec M Fr site f args Stack Here x body ls rt o z At(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(_&Keys&LowW).
split.
{ refine(YiS h x z bs tx msg fence first sel LiveX _).
refine(YhOn x z bs tx msg fence first sel _(fun u _ H=>LowW u H)).
intros X Tx.
pose proof Tx as(hp&_&_&_&Hp&A&Lim&_).
refine(YuI x z bs tx msg fence first X hp hp Tx _).
constructor;[exact Hp|unfold Yn;rewrite Keys by(cbn;tauto);exact Hp|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros addr End;apply LowW;exact(N.le_trans _ _ _ End Lim). }
split.
{ refine(YwU head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx Dom Byte _ _ LowW Gx).
- intros name In;apply Keys;apply in_or_app;now right.
- destruct En as(vs&_&Lookup&_);rewrite(proj1 Mx)in Lookup.
exact(YbM _ 7 f((proj1(forallb_forall _ _))stack_storage_key f(YCc f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
pose proof Rx as(_& (_&_&_&_&_& (top&_&_&_&Hp&A&Lim&_) &_) &_).
refine(YxN x z top top bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Rx _ _ Before After).
+constructor;[exact Hp|unfold Yn;rewrite Keys by(cbn;tauto);exact Hp|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros addr End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+intros key In;destruct En as(vs&_&Lookup&_).
rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(YbM key 7 f((proj1(forallb_forall _ _))Check f(YCc f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body).
- destruct En as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
exact(Move x z Mx(Yb3 8 f Ch vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)Dom Byte(conj LiveX(conj Gx Rx))).
- apply bool_decide_spec in Ch;subst f.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
destruct(Yxe guestFn_op_sload h x z site args body ls rt o kb(or_introl eq_refl)(proj1 M)Kb Fit Visit Here En Body Flow)as(Gl&Words).
destruct(Ygmg head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte(or_intror(or_introl Words)))as(Gz&Rz&_&Cp).
split;[|exact(conj Gz Rz)].
apply(YiS h x z bs tx msg fence first sel LiveX).
pose proof Rx as(_& (_&_&_&_&_&RM&_) &_).
refine(YhOn x z bs tx msg fence first sel _ _).
2:{ intros u High ExHi;apply Words;right;lia. }
refine(YKm x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 ltac:(lia)Order Gl Dom Byte _).
intros u _ I _;exact(Words u I).
- apply bool_decide_spec in Ch.
assert(Quiet:YeU f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v& ->).
destruct(classic(f=strlit "get_storage"))as[->|Other].
+pose proof(YeF _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya7 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
destruct(YhZ2 sel input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args body ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low(fun q u L=>All q u(Y8 _ _ _ _ L))Slot Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Apart Gh Rh Visit Here En Body ltac:(lia))as(Keep&Rest).
exact(conj(YiS h x z bs tx msg fence first sel LiveX Keep)Rest).
+assert(Allowed:YIj f=true)by(destruct Ch as[->|[->|Bad]];[reflexivity|reflexivity|contradiction]).
destruct(Ygmh head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b site f args body ls rt v M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(reached_root _ _))Order PL Gap After O BA Low Visit Here Allowed En Body(proj1 Current) (All _ _ At)Gx Rx)as(_&Gz&Rz&W&_&Cp).
split;[|exact(conj Gz Rz)].
apply(YiS h x z bs tx msg fence first sel LiveX).
exact(YhYv sel head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b site f args body ls rt v M Links Ev Fr Kb K88 Kpl(All _ _(reached_root _ _))Order PL Gap After O BA Low Visit Here Allowed En Body(proj1 Current) (All _ _ At)Gx Rx).
Qed.
Theorem YhZ4 sel input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b ws kb cache items cm target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybe start pl ->(exists p,reached main sys p head) ->(YOT start pl \/w2n kb+128<=w2n pl) ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YH ev ->w2n rec+104<=w2n ev ->Yiq s ev rec ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals s)YeE=Some(ValWord kb) -> (Yst ev cm kb \/ (w2n cm+40<=scratchStart/\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->Yl s ev 112=Word cm ->Yl s cm 32=Word target ->Yhw s bs target ->Ya1 start ws ->YbV s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhz bs pl bo tx log msg fence items cache ->YlC pl bs msg cache ->Yau sel cache ->YbN s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->G s ->eval s Yar=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->Ymb s t bs tx msg fence first sel.
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib HeadPath Early PL KeyGap After O BA LowFloor Fr Gap Live R Key0 Slot Ptr Cell Account Work Prefix Sep Loc Apart Rows Gs Fetch Run.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfT input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YJz input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YHw;constructor]. }
destruct(YJc start sys Qc4.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)YeE=Some(ValWord kb0)).
{ rewrite(proj2(Yaf _ _ Stable _ _ _ _(YN _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite Key0 in Key;injection Key as<-.
destruct HeadPath as(phead&AtHead).
pose proof(YjX input ctxt s0 k sys phead head D Sys AtHead)as OriginHead.
assert(KeyHead:FLOOKUP(globals head)YeE=Some(ValWord kb)).
{ rewrite(proj2(Yaf _ _ Stable _ _ _ _(YN _ _(proj1 M)_ _ Sys)Keep AtHead));exact Ksys. }
pose proof(YCX pl bs msg cache ltac:(change(2701132496<=w2n pl)in Sponge;lia)ltac:(lia)Loc)as InputGap.
assert(Kpl:w2n kb+128<=w2n pl)by(destruct Early as[BeforeKey|Bound];[exact(BeforeKey kb Init)|exact Bound]).
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Post:=Ymb s t bs tx msg fence first sel).
set(Q:=fun x:state 64 HostMemory.HostMemory=>memaddrs t=memaddrs x ->be t=be x -> (forall name,List.In name Ynv ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) -> (forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->Post).
assert(KeepQ:forall x y,YW3 x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y Frame W H Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];destruct Frame as[Eq|(_&D' &B' &K' &_)];try assumption.
- exact(f_equal(@memaddrs 64 _)Eq).
- exact(f_equal(@be 64 _)Eq).
- now rewrite(f_equal(@globals 64 _)Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:YbN t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items/\Q t/\Ya9 t ev rec).
2:{ destruct Result as(Rt&Qt&St);exact(Qt eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl)). }
refine(Yfvr Q KeepQ main sys s t ev rec 84 bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ltac:(cbn;auto 9)Path Fetch Ms Fr Gap(YcS s ev rec(proj1 Live))Before After _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yh guestFn_op_sload)h)in Body.
change(evaluate(Yh guestFn_op_sload,h)=(r,y))in Eval.
pose proof(f_equal(@Yx _)Eq:Yx h=Yx s)as Data.
pose proof(Ynt s h bs pl rows n bo arr tx log builder msg fence first ev a b Data(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(YrJ s h ev rec Data Live)as Stack.
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Gh.
pose proof(Yc2 s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(YcV s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)YeE=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Key0).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
assert(Entry:Yfvd start h bs pl rows n bo arr tx log builder msg fence first).
{ intros site x args ls rt Visit Here En.
destruct(Ygmi head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b site args ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl(Sk _ _(reached_root _ _))Order PL KeyGap After O BA LowFloor(fun q u L=>Sk q u(Y8 _ _ _ _ L))Gh Rh Ch Visit Here)as(_&_&Cx&_).
split;[exact(Sk _ _(Y8 _ _ _ _ Visit))|exists ws,cache;split;[exact Work|]].
split;[exact(proj1(proj2 Cx))|].
exact(YfZS _ ws cache kb bs pl rows n bo arr tx log builder msg fence first(YcV x(set_locals ls(dec_clock x))ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)). }
pose proof(Yfvf input ctxt s0 k sys h lower bs pl rows n bo arr tx log builder msg fence first D M Sys Body Time U P Order Entry)as Cache.
pose proof(YfvK start _ rec lower M Base(reached_trans _ _ _ _ _ _ Sys Body)U P Cache)as Writers.
pose proof(YfhW start _ rec lower M Base(reached_trans _ _ _ _ _ _ Sys Body) (N.le_trans _ _ _ Time(YaP _ _ _ _ Body))U P(fun x z v sp At Ptr Bound End T=>YfhZ input ctxt s0 k x(w2n rec)D(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Sys Body)At) (YcS s ev rec(proj1 Live))(YfvH input ctxt s0 k sys x z sp lower v bs(w2n rec)D M Base Sys(reached_trans _ _ _ _ _ _ Body At)U P Bs0 ltac:(lia)Ptr T End(YcS s ev rec(proj1 Live))Bound(Writers x z v sp At Ptr Bound End T))))as Sites.
pose proof(YfhU input ctxt s0 k sys _ rec bs pl rows n bo arr tx log builder msg fence first ev D M Sys Body Bs0 ltac:(lia)Sites)as Frames.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Body))as End;rewrite Eval in End.
unfold Yl in Ptr,Cell;rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
destruct(YhZ3 sel input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target rec r D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl Order PL KeyGap After O BA LowFloor Sk Slot Ptr Cell(Yiy s h bs target Eq Account)Ch Sep OriginHead InputGap Apart Gh Rh Gap Stack Frames Eval Good End)as(Reserve&Ry&Bank).
split;[exact Ry|split;[|exact(proj1(proj1 Bank))]].
intros Dm Byte Keys Words.
refine(YiS s h t bs tx msg fence first sel(Ypf s h _ _ _ _ _ _ Eq)_).
refine(YiS h y t bs tx msg fence first sel Reserve _).
refine(YhOn y t bs tx msg fence first sel _(fun u _ H=>Words u H)).
intros X RyX.
pose proof RyX as(top&_&_&_&H&A&Lim&_).
refine(YuI y t bs tx msg fence first X top top RyX _).
constructor;[exact H|unfold Yn;rewrite Keys by(cbn;tauto);exact H|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dm|exact Byte|].
intros addr Bound;apply Words;exact(N.le_trans _ _ _ Bound Lim).
Qed.
End Qc8m.
Module Qc8n.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QbWw Qzk QbYz QA1 Q8D QbgI Qbhm Qov Qbaq Qbar QE5 Qas QT QZl QdM Qan QzU Qco QaF QaG QaE QoL QQ Qbu QwM Qai QJ Qey QN QG Qaz QdZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import Qac QY Qbw9 Qc8L Qc8m QbmT QbJ Qfp QtB Qmi.
Theorem YhZ5 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 HostMemory=>Yks x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->YeD s ->YfD bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybe start pl ->(exists p,reached main sys p head) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n(YE bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yar=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->G s ->FLOOKUP(globals s)YeE=Some(ValWord kb) ->Yfn bs tx msg fence first s ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YaC s ev rec tail ->Yya s msg ->placeP t ev rec l ->rj_inv s ev rec tail l bs tx msg fence first t.
Proof.
intros D start G builder Live main M Base U P Sys Site Time N X C Copy(Ix& (child&r&a&b&Fr&Lo&Gap&St&L) &_)Sponge Nib HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Target((Res&Pack) &Clear&Capacity)Layout Chain Susp Place.
pose proof Layout as(ws&cache&initial&Work&PW&Placed&Loc&Prefix&Sep0&Rows0).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
assert(Align:Yiq s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold YzO in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybx s ev 32)A). }
destruct(YES s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Target ev E))as(cm&target&Ptr&Cell&SlotSafe&Account).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&_).
pose proof(layout_head_cache start s bs pl rows n bo arr tx log buf address msg fence first lo kb Key Layout)as CacheHead.
destruct(YgEh input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower D M Base Sys Site Fr Gap Align L Time U P CacheHead Fetch Call)as((_&Obs) &_).
assert(Keep:forall x,YeP s ev x ->scratchStart<=w2n x ->memory t x=memory s x).
{ intros x Own High.
destruct(YGF s root stack ev rec tail l hp N X Hp Hi x Own High)as(Cls&Hand&Unt&Rx&Watch).
exact(YgUx input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower x D M Base Sys Site Fr Gap Align L Time U P CacheHead Fetch Call Cls Rx Hand Watch). }
pose proof(YhEQ s ev rec tail bs pl tx msg fence first ws cache Chain C(proj1 Prefix)Loc(Clear ev E)Susp)as CacheGap.
refine(YhYS s t root stack ev rec tail l bs tx msg fence first hp(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))Call N Hp X C _ _ Place Obs Keep).
- intros O0 R0;exists O0;split;[|auto].
exact(Ygmw input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b ws kb cache initial cm target D M Base Sys Site Time U P Sponge Nib(or_intror Early)PL KeyGap After O BA Low Fr Gap Align L Key(or_introl SlotSafe)Ptr Cell Account Work Prefix Sep0 Loc Rows0 Before Fetch Call O0 R0).
- intros p q I base len Seg x CellX.
destruct C as(owns&Rt&Protect).
destruct(Protect p q I base len Seg)as(Hit&Above).
exact(proj2(YhZ4(YeY s p)input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b ws kb cache initial cm target D M Base Sys Site Time U P Sponge Nib HeadPath(or_intror Early)PL KeyGap After O BA Low Fr Gap Align L Key(or_introl SlotSafe)Ptr Cell Account Work Prefix Sep0 Loc(CacheGap p q I)Rows0 Before Fetch Call owns Rt)base len x Hit Seg Above CellX).
Qed.
End Qc8n.
Module Qc8o.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import Qfa Qbf Qtq Qzk QbIa QbIm QbFj QbIb QbFk QbIn QbCY QZ QT Qa4 QeY FirstDirectRows Qb9v QwW Qaa Qap QFc QgJ QaV QsI QdJ QQ Qba Qzo Qf2 Qij QdF QJ Qdx Qfz QN SiteTracker Qaz Qbz Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import list.
Import ListNotations.
Local Example warm_globals:forallb(fun k=>call_global_check k(enabled(YHB k))(Yh guestFn_warm_storage_key))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import Qwr SiteTracker QdF Qf2 QaV Qaz Qbz Qba Qk2 QJ QT QQ QaT QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QD2 Qap QgJ.
Import QbIn Qtq Qzk Qdx Qfz QbCY Qbf Qzo QsI.
Import Qgp QeY Qfa Qaa QFc.
Import Qac QZ Qfp Qkh QbD QdU Qak.
Import ListNotations.
Import QbIr Qc8J.
Lemma YhZ6 {F}(x z:state 64 F)ev rec l:YH ev ->w2n rec+104<=w2n ev ->placeP x ev rec l/\Yad x ev -> (forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) -> (forall a,w2n rec<=w2n a ->memory z a=memory x a) ->placeP z ev rec l/\Yad z ev.
Proof.
intros Fr Gap((Live&Pl&Cell) &Buf)Keys Words.
pose proof(YcS x ev rec Live)as Lo.
assert(Same:forall i,i<=232 ->Yl z ev i=Yl x ev i).
{ intros i I;unfold Yl;apply Words;destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- split;[exact(YKu x z ev rec Fr Gap Keys(fun a K=>Words a ltac:(lia))Live)|split].
+intros base cap E D;rewrite Same in E,D by lia;exact(Pl base cap E D).
+now rewrite Same by lia.
- apply(YjP x z ev);[apply Keys;cbn;tauto|intros i I;apply Same;unfold Yn8 in I;lia|exact Buf].
Qed.
Local Transparent Yi.
Local Lemma storage_lookup_body:FLOOKUP Yi(strlit "get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Ygf,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Theorem YhZ7 {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 l r:mapped h ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b0 ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs -> (forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yaj bs tx ->YQT h rec bs pl rows n bo arr tx log builder msg fence first ev ->Yiq h ev rec ->placeP h ev rec l/\Yad h ev ->evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yah r ->placeP t ev rec l/\Yad t ev.
Proof.
intros M Rh Ev Fr Gap Kb Lo Hi All Order Frames Align Live Run Good.
destruct(YfhH h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b0 r M Rh Ev Fr Gap Kb Lo Hi All Order Frames Align Run Good)as(_&_&Sites).
pose proof(All _ _(reached_root _ _))as Sk.
pose proof(proj1 Rh)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
change(w2n Yy)with scratchStart in Lim.
assert(Fit:w2n kb+32<=scratchStart)by lia.
assert(Fits:w2n(YE bs)+52<=scratchStart)by(destruct Order;lia).
refine(YfIB(Yh guestFn_op_sload)h(fun x=>placeP x ev rec l/\Yad x ev) (fun x y H _ _ W=>YhYO x y ev rec l H W)YP8 _ M sload_checked r t Live Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here.
unfold YP8 in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:YAS f=true \/f=strlit "charge_gas").
{ unfold Yux in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcN f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply Ytz;intros x b ls rt o z At(Bank&Meter)En Body Flow.
split;[exact(Y8o _ h ev rec l M Fr Gap site f args Stack Here x b ls rt o z At Bank En Body Flow)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1 Bank))as(Ex&Cur&Empty&Sx).
unfold YcN in Stack;repeat rewrite orb_true_iff in Stack;destruct Stack as[[Slot|Pop]|Push].
+exact(YdcJ x z f args b ls rt ev o Slot Mx Ex En Body Meter).
+apply bool_decide_spec in Pop;subst f.
assert(Fn:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(_vs&_&Look&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
exact(YdcK(set_locals ls(dec_clock x))z ev o Mx Fr Ex Body Flow(Yem x _ ev eq_refl Meter)).
+apply bool_decide_spec in Push;subst f;destruct(YFr x args b ls rt(proj1 Mx)En)as(-> &Width).
exact(YdcL(set_locals ls(dec_clock x))z ev o Mx Fr Ex Sx Width Body Flow(Yem x _ ev eq_refl Meter)).
- intros x b ls rt o z At W(vs&A&L&_)Body Flow.
pose proof(Ydb _ _ _ _(proj1 M)At)as C;rewrite C in L.
pose proof(Yb3 8 f Ch vs b ls rt L(set_locals ls(dec_clock x))z o C Body)as D.
exact(YhYO x z ev rec l D W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At W En Body Flow.
destruct(Yxe guestFn_op_sload h x z site args b ls rt o kb ltac:(unfold YFa;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
apply(YhYP x z ev rec l Fr Gap W);[intros k _;now rewrite G|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch.
intros x b ls rt o z At W En Body Flow.
pose proof(Ydb _ _ _ _(proj1 M)At)as C.
assert(Quiet:YeU f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v& ->).
destruct Ch as[->|Writers].
+pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En YJU)as ->.
pose proof(All _ _(Y8 _ _ _ _ At))as K.
destruct(YLe(set_locals ls(dec_clock x))z v(YE bs)C K ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia)Body)as(G&_&_&_&Words&_).
apply(YhYP x z ev rec l Fr Gap W);[intros k _;rewrite G;reflexivity|].
intros addr A;exact(Words addr(or_intror(N.le_trans _ _ _ Fits A))).
+destruct(Yfh7 h x bs pl rows n bo arr tx log builder msg fence first ev kb a b0 site f args M Rh Ev Fr Kb Lo Hi Sk Order At Here Writers)as(Mx&R& (E&K) &Links).
pose proof(YgW x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as R'.
destruct Writers as[->| ->].
*pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En Yxg)as ->.
apply(YhYP x z ev rec l Fr Gap W).
-- intros k In;exact(YbU k _(@Yoh F k)_(proj1(forallb_forall _ _)warm_globals k In) (set_locals ls(dec_clock x))z _ C Body).
-- exact(YfZA(set_locals ls(dec_clock x))z ev bs pl rows n bo arr tx log builder msg fence first v Mx R' E Fr Links K Order Body).
*pose proof(Frames site x args b ls rt z v At Here En Body(conj Mx(conj R(conj(conj E K)Links)))(Sites site x At))as H.
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En storage_lookup_body)as ->.
destruct(proj1(proj2(proj1(proj1 W))))as(base&cap&top&_&_&Ptr&_).
assert(Scratch:FLOOKUP(globals z)(strlit "scratch_ptr")=FLOOKUP(globals x)(strlit "scratch_ptr")).
{ rewrite Ptr;exact(YfgB(set_locals ls(dec_clock x))z top v Mx Ptr Body). }
apply(YhZ6 x z ev rec l Fr Gap W).
-- exact(YfhG(set_locals ls(dec_clock x))z _ C Body Scratch).
-- exact(YfZE(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first(w2n rec)v Mx R' K Order(YcS x ev rec(proj1(proj1 W))) (YfgL(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first(w2n rec)Mx R' K Order(YcS x ev rec(proj1(proj1 W)))H)Body).
Qed.
End Qc8o.
Module Qc8p.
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
Import Qzk QxI QbNX QbNW QbIz QeY QbIy QbIx QbIr QT Qag QfQ QZl QRA QazB QazA Qee QaF Qap QazD Qzs Qaxd QaV Qx8 QdJ QQ Qba Qbc Qac Qaf Qc4 QJ QY Qaxc QN QG Qaz Qvx Qbz.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Example sload_route:exists cost,Ygr(n2w 84)dispatcher=Some(cost,Some(Ykv(strlit "op_sload"))).
Proof. vm_compute;eexists;reflexivity. Qed.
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
Import QfY Qas QT QfQ Qee QaF QaV Qx8 QQ QbF Qbu Qbc Qac Qai Qay QJ QY QN QG Qao Qvx.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Import QD2 FirstDirectRows Qzk Qap Qbz Qaz Qba.
Import Qaj Qab QgH QfP Qc8J Qfp QbD QIo Qb1 QwK QZ Qaa Qc8o Qov.
Theorem YhZ8 {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first kb a b l:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yiq s ev rec ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->Yaj bs tx ->let h:=set_locals FEMPTY(dec_clock(Ya2 s(n2w 84)))in(forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->YQT h rec bs pl rows n bo arr tx log builder msg fence first ev ->eval s Yar=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->placeP s ev rec l/\Yad s ev ->placeP t ev rec l/\Yad t ev.
Proof.
intros Ms Fr Gap Live R Kb Lo Hi Order h All Frames Fetch Run Init.
assert(Fn:FLOOKUP Yi(strlit "op_sload")=Some([],(Yh guestFn_op_sload,One)))by(vm_compute;reflexivity).
pose proof(Ynt s h bs pl rows n bo arr tx log builder msg fence first ev a b eq_refl eq_refl eq_refl R)as Ready.
assert(Action:forall z r,evaluate(dispatcher,Ya2 s(n2w 84))=(r,z) ->Yah r ->placeP z ev rec l/\Yad z ev).
{ intros z r Step Good.
refine(YAT(Ya2 s(n2w 84))z _ _ _(fun x=>placeP x ev rec l/\Yad x ev)r sload_route(Yx4 _ _ Fn)eq_refl Ms _ _ Step Good).
- intros x y Eq;exact(YhYO x y ev rec l Eq).
- intros y o Body Flow.
exact(YhZ7 h y bs pl rows n bo arr tx log builder msg fence first ev rec kb a b l o Ms Ready(proj1(proj1(proj1 Live)))Fr Gap Kb Lo Hi All Order Frames Live Init Body Flow). }
split.
2:{ refine(proj2(Ydct s t ev rec _ Fetch Ms Fr Gap(conj(proj1(proj1(proj1 Init)))(proj2 Init))_ Run)).
intros z r Step Good;destruct(Action z r Step Good)as((St&_) &Buf);exact(conj(proj1 St)Buf). }
set(en:=Ya2 s(n2w 84)).
rename Ms into M;rename Run into Call.
destruct(Yaz YA Yz s)as(kk&W).
destruct(YhL s t(n2w 84)kk(proj1 M)Fetch Call W)as(z&j&Cost& [(rv&Run& -> &_)|(exn&h0&Run&Handler&H&_)]).
- exact(proj1(Action z _ Run Logic.I)).
- destruct(proj1(Action z _ Run eq_refl))as(Lz&Pz&Lxz);pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(Ypr entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 _)End).
assert(Fk:forall q,List.In q[8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep2;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(YeG u t ev rec(f_equal(@Yx _)End)(YdzT entry u ev rec err v Mz Fr Gap Lz Arg Body))|].
split.
+intros b1 c1 Bb Cc;unfold Yl in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Pz b1 c1 Bb Cc).
+unfold Yl;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.
Import Qai QaU.
Import Q1K QbNa QbIl Qab SiteTracker.
Theorem YhZ9 input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->YH ev ->w2n rec+104<=w2n ev ->Yiq s ev rec ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->lower<=clock(snd(evaluate(main,sys))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YPa start(Yj s)bs pl rows n bo arr tx log builder msg fence first ->eval s Yar=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->placeP s ev rec l/\Yad s ev ->placeP t ev rec l/\Yad t ev.
Proof.
intros D start main M Base Sys Path Fr Gap Live R Time U P Head Fetch Run Init.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfT input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YJz input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YHw;constructor]. }
destruct(YJc start sys Qc4.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb&Low&_&_&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)YeE=Some(ValWord kb)).
{ rewrite(proj2(Yaf _ _ Stable _ _ _ _(YN _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
destruct(YM5 input ctxt s0 k s D Site)as(bs' &kb' &_&B&K&Hi).
rewrite Bs in B;injection B as<-;rewrite Key in K;injection K as<-.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Fn:FLOOKUP Yi(strlit "op_sload")=Some([],(Yh guestFn_op_sload,One)))by(vm_compute;reflexivity).
pose proof(YQK main sys s t _ _ _ sload_route Fn Path Fetch Ms Run)as Body.
set(h:=set_locals FEMPTY(dec_clock(Ya2 s(n2w 84)))).
pose proof(Ynt s h bs pl rows n bo arr tx log builder msg fence first ev a b eq_refl eq_refl eq_refl R)as Ready.
pose proof(YgEg start h bs pl rows n bo arr tx log builder msg fence first ev kb a b Ms Ready(proj1(proj1(proj1 Live)))Fr Key ltac:(change sourceBase with 2701131776 in Low;lia)Hi(proj2(All _ _ Path))Order Head)as Entry.
pose proof(Yfvf input ctxt s0 k sys h lower bs pl rows n bo arr tx log builder msg fence first D M Sys Body Time U P Order Entry)as Cache.
pose proof(YfvK start _ rec lower M Base(reached_trans _ _ _ _ _ _ Sys Body)U P Cache)as Writers.
pose proof(YfhW start _ rec lower M Base(reached_trans _ _ _ _ _ _ Sys Body) (N.le_trans _ _ _ Time(YaP _ _ _ _ Body))U P(fun x z v sp At Ptr Bound End T=>YfhZ input ctxt s0 k x(w2n rec)D(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Sys Body)At) (YcS s ev rec(proj1 Live))(YfvH input ctxt s0 k sys x z sp lower v bs(w2n rec)D M Base Sys(reached_trans _ _ _ _ _ _ Body At)U P Bs0 ltac:(lia)Ptr T End(YcS s ev rec(proj1 Live))Bound(Writers x z v sp At Ptr Bound End T))))as Sites.
pose proof(YfhU input ctxt s0 k sys _ rec bs pl rows n bo arr tx log builder msg fence first ev D M Sys Body Bs0 ltac:(lia)Sites)as Frames.
refine(YhZ8 s t ev rec bs pl rows n bo arr tx log builder msg fence first kb a b l Ms Fr Gap Live R Key ltac:(change sourceBase with 2701131776 in Low;lia)Hi Order _ Frames Fetch Run Init).
intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))).
Qed.
End Qc8p.
Module Qc8q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QbWw Qzk QA1 Q8D QbgI QbkV QbOx Qbaq Qbar QbOK QE5 Qas QT QZl QdM Qan QzU Qco QaF QaG QaE QoL QQ Qbu Qai QJ Qey QN QG Qaz QdZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import QbmT QbJ Qfp QtB Qvo Qc8n QbD Qc8p.
Theorem YhZA input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 HostMemory=>Yks x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->YeD s ->YfD bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybe start pl ->(exists p,reached main sys p head) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n(YE bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yar=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->G s ->FLOOKUP(globals s)YeE=Some(ValWord kb) ->Yfn bs tx msg fence first s ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YaC s ev rec tail ->Yya s msg ->Yad s ev -> (rj_inv s ev rec tail l bs tx msg fence first t/\Yad t ev) /\ forall items,YbN s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->exists kept,YbN t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo kept/\ forall q,List.In q kept ->List.In q items.
Proof.
intros D start G builder Live main M Base U P Sys Site Time N X C Copy Joint Sponge Nib HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Target Pack Layout Chain Susp Buf.
pose proof Joint as(Ix& (child&r&a&b&Fr&Lo&Gap&St&L) &_).
pose proof Layout as(ws&cache&initial&Work&PW&Placed&Loc&Prefix&Sep0&Rows0).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
assert(Align:Yiq s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold YzO in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybx s ev 32)A). }
destruct(YES s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Target ev E))as(cm&target&Ptr&Cell&SlotSafe&Account).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&_).
pose proof(layout_head_cache start s bs pl rows n bo arr tx log buf address msg fence first lo kb Key Layout)as CacheHead.
destruct(YhZ9 input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower l D M Base Sys Site Fr Gap Align L Time U P CacheHead Fetch Call(conj(conj(proj1 X)(proj2(proj2 X)))Buf))as(Place&BufT).
split.
- split;[|exact BufT].
exact(YhZ5 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l D M Base U P Sys Site Time N X C Copy Joint Sponge Nib HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Target Pack Layout Chain Susp Place).
- intros old Rold.
destruct(Yfzu s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial old Rows0 Rold)as(items&Rows&Both).
assert(Sep:Yhz bs pl bo tx log msg fence items cache).
{ intros base len c width J Seg;apply(Sep0 base len c width);[|exact Seg].
destruct J as[J|[J|[J|[J|[J|[J|[J|(row&Hit&S)]]]]]]];try tauto.
do 7 right;exists row;exact(conj(proj1(Both row Hit))S). }
destruct(Ygrn input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b ws kb cache items cm target D M Base Sys Site Time U P Sponge Nib HeadPath(or_intror Early)PL KeyGap After O BA Low Fr Gap Align L Key(or_introl SlotSafe)Ptr Cell Account Work PW Placed Loc Prefix Sep Rows Before Fetch Call)as(_&_&RowsT&_).
exists items;exact(conj RowsT(fun q I=>proj2(Both q I))).
Qed.
End Qc8q.
Module Qc8r.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QmW QeD QmB Qiq QbgI Qbs0 QE5 QbWs QcE Qas QT Qan QaF Qcm FrameIterationWork Qa3 QbS Qam Qah Qcj Qbp QaP QQ QaH Qb7 Qac Qai Qay QlP QJ Qab QY QN QG Qao.
Import Qeb QZl Qaw QaE QaT.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import Ast.
Import ListNotations.
Import Qhb Qaz Qc8q Qbvl QA1 Qup QbWw QbWx Qeb QbgI QbmT Qc8A QoL QdZ.
Lemma YhZB input ctxt s0 k lower sys head x y j pc edge kb bs pl rows n bo arr tx log buf address msg fence first lo cell dir floor packet stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybe start pl ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->lower<=clock y ->let Head:=Ygn start bs pl rows n bo arr tx log buf address msg fence first lo in Head(dec_clock x) ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->lower<=edge ->edge<clock x ->YAK start head bs pl rows n bo arr tx log buf address msg fence first lo edge ->Yrj head edge ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->Yfn bs tx msg fence first x ->Yge x bs pl rows n bo arr tx log buf address msg fence first lo -> (1<clock x ->Yya x msg) ->YlF x ->FLOOKUP(globals x)YeE=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb -> ~YbS(dec_clock x)y j ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->eval(Ybp(YaZ(dec_clock x))pc)Yar=Some(ValWord(n2w 84)) ->Head y/\Yb4 start y.
Proof.
intros D start U P main Sys Path TimeSys SP Nib O BA Low KeyGap Before After Past On Step Time Head Live Bx W Le Strict Prior Credit Gx Targets Pack Clear Meter Key Kpl PL Layout NC Pc Fetch.
destruct(Prior x Past On Strict)as(_&_&Joint).
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as At.
refine(Yh5v input ctxt s0 k lower head x y j pc bs pl rows n bo arr tx log buf address msg fence first lo D U P At Past On Step Time Live Bx W NC Pc _).
intros root stack ev rec tail l u Cs Site N J Buf Call.
set(en:=Ybp(YaZ(dec_clock x))pc)in*.
assert(Nonzero:clock en<>0).
{ intro Zero;pose proof Call as E.
rewrite evaluate_eqn in E;cbn[Yz evaluate_body extra.OPT_MMAP]in E;rewrite Fetch in E.
change(extra.OPT_MMAP(eval en) [])with(@Some(list(panSem.v 64)) [])in E.
cbn[option.OPTION_BIND]in E.
lazymatch type of E with context[lookup_code ?c ?f ?vs]=>destruct(lookup_code c f vs)as[[? [? ?]]|];[rewrite Zero in E|];discriminate E end. }
change(clock x-1<>0)in Nonzero;specialize(Clear ltac:(lia)).
destruct(Yfo x On)as(w&G&Pos&Tick).
pose proof(reached_trans _ _ _ _ _ _ Path(Yck head x Past))as Visit.
assert(Iter:reached main sys YR(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick)).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Iter))as Mx.
pose proof(Yk6 _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Here.
pose proof(Yaa guestAst _ s0 D)as Base.
assert(FromHead:reached driver head Yz en).
{ refine(Yk6 _ _ _ _ j pc(proj1 Mx)_ Step W NC Pc).
exact(reached_child _ _ _ _ _ _(Yck head x Past)(while_body_run _ _ _ w G Pos Tick)). }
pose proof(Yj6 start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Layout)as Len.
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl Gx)as Ge.
pose proof(YpY bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl Joint)as Je.
pose proof(Yox bs tx msg fence first x en eq_refl Targets)as Ready.
destruct(YhZA input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l D M Base U P Sys Here TimeSys N(proj1 J) (proj1(proj2 J)) (proj1(Ysc x en Meter eq_refl))Je SP Nib(ex_intro _ driver Path)PL Before After O BA Low KeyGap Kpl Fetch Call Ge Key Ready(Yw3 bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Pack)Len(conj(proj1 Cs)(conj(proj1(proj2 Cs))(Yhj(dec_clock x)en ev rec((ev,rec)::tail)eq_refl(proj2(proj2 Cs))))) (YhY7 x en msg eq_refl Clear)Buf)as(Post&Rows).
split;[exact Post|split;[|now right]].
refine(YhDm input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb D M Base U P Sys Path FromHead TimeSys _ Je SP Nib PL Before After O BA Low KeyGap Kpl Fetch Call Ge Key ltac:(lia)Ready Len).
exists edge,x;exact(conj Le(conj Past(conj On(conj Strict(conj eq_refl(conj Prior Credit)))))).
Qed.
End Qc8r.
Module Qc8s.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QmW QbWw QeD QbvF QmB QbvH QbgI QE5 QT Qan FrameIterationWork Qa3 QaE Qbp QaP QaH Qb7 Qbc Qai QJ QN QG.
Import Qbw7 QbvS QZl.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Import Qc8r Qbvm QA1 QbmT Qup QdZ Qaz.
Theorem YhZC start head cut bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower cell dir floor packet stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybe start pl ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->lower<=cut ->YAK start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->Yrj head cut -> (forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->cut<clock x ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x/\ Yfn bs tx msg fence first x/\Yge x bs pl rows n bo arr tx log buf address msg fence first lo/\ (1<clock x ->Yya x msg) /\exists kb,w2n kb+128<=w2n pl/\FLOOKUP(globals x)YeE=Some(ValWord kb) /\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb) ->w2n pl+64<=w2n bs ->YhEK start head cut bs pl rows n bo arr tx log buf address msg fence first lo YhDn ->YhEK start head cut bs pl rows n bo arr tx log buf address msg fence first lo YhDM.
Proof.
intros D Eq main Sys Path U P Time Floor Nib O BA Low Gap Before After Le Prior Credit Snap PL Other x y j Pr On Run Next End Meter Sep Bank W Cases.
pose proof(Other x y j Pr On Run Next End Meter Sep Bank W)as Step.
destruct Cases as[Done|(NC&pc&b&Pc&Fetch&NE&NS& [Byte|Bad])].
- apply Step;now left.
- destruct(N.eq_dec(w2n b)84)as[Code|No].
2:{ apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_introl(sload_partition _ Byte No))))))]. }
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(Yfo x On)as(w&G&Pos&Tick).
assert(Strict:cut<clock x)by lia.
destruct(Snap x Pr On Strict)as(Gx&Targets&Pack&Clear&kb&Kpl&Key&Layout).
unfold w2w in Fetch;rewrite Code in Fetch.
rewrite Eq in*.
exact(YhZB input ctxt s0 k lower sys head x y j pc cut kb bs pl rows n bo arr tx log buf address msg fence first lo cell dir floor packet stop D U P Sys Path Time Floor Nib O BA Low Gap Before After Pr On Run ltac:(lia)Sep Bank W Le Strict Prior Credit Gx Targets Pack Clear Meter Key Kpl PL Layout NC Pc Fetch).
- apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_intror Bad))))) ].
Qed.
End Qc8s.
Module Qc8t.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbSg QmB QbSI QbSG Qiq Qbs0 QcE Qas Qkq Qgp Qhh Qb1 QdM QaF Qcm FrameIterationWork Qa3 QbS Qam QbJ QaG QbD Qah Qcj QtB Qbp QaP QQ QaH Qbu Qb7 Qac Qai Qay QoY QlP QJ Qab Qaj Q6B Qey QY QN QG Qao Qa2.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Import ListNotations.
  Lemma YhZD input ctxt s0 k lower head x y j pc bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->lower<=clock y ->let Head:=Ygn start bs pl rows n bo arr tx log buf address msg fence first lo in Head(dec_clock x) ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j -> ~YbS(dec_clock x)y j ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->let en:=Ybp(YaZ(dec_clock x))pc in(forall root stack ev rec tail l u,YaC(dec_clock x)ev rec tail ->reached QG.entry_call start Yz en ->nested_frames root stack((ev,rec)::tail) ->rj_inv en ev rec tail l bs tx msg fence first en ->Yad en ev ->evaluate(Yz,en)=(None,u) -> (rj_inv en ev rec tail l bs tx msg fence first u/\Yad u ev) /\ Yvr bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first u/\ (Y4E en tail bs pl rows n bo arr tx log buf address msg fence first lo ->Y4E u tail bs pl rows n bo arr tx log buf address msg fence first lo)) ->Head y/\Yb4 start y.
Proof.
intros D start U P At Past On Step Time Head Live Bx W NC Pc en Body.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ At(Yck head x Past))as Visit.
pose proof Live as(Rd&_&_).
pose proof Rd as((B&X) &CR).
pose proof B as(ev&rec&tail&root&stack&L&Nest&Spill&Launch&_).
pose proof(proj1 L)as(Ev&Cur&_).
assert(Cs:YaC(dec_clock x)ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(X ev rec tail Cs)as((l&Xs) &_).
destruct(Ykm(dec_clock x)en(dec_clock x)root stack ev rec tail l bs tx msg fence first Nest eq_refl(conj Xs(conj(CR ev rec tail Cs)(fun addr _=>eq_refl))))as(Xen&Cen&_).
assert(Buf:Yad en ev).
{ destruct Bx as(e&r&tl&rt&st&L' &_&_&_&_&Buf&_).
pose proof(proj1(proj1 L'))as E;unfold YF in E,Ev;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev))in Ev.
rewrite Ev in E;injection E as<-;exact Buf. }
pose proof(fun u Site=>Body root stack ev rec tail l u Cs Site Nest(conj Xen(conj Cen(fun a _=>eq_refl)))Buf)as Effects.
split.
2:{ apply(YgAu input ctxt s0 k lower head x y j pc D U P At Past On Step Time Bx W NC Pc).
intros u Site Call Men Ba child prev S Buf' Fe Gap.
pose proof(proj1(proj1 Xen))as(E&R&_).
change(YaE en child prev)in S.
pose proof(proj1 S)as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
destruct(Effects u Site Call)as((((St&_) &_&Obs) &Buffer) &_).
exact(conj(conj St Obs)Buffer). }
destruct(Yfo x On)as(w&G&Pos&Tick).
assert(Iter:reached QG.entry_call start YR(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick)).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
pose proof(Yk6 _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Site.
destruct(Ym9(dec_clock x)y j(proj1 Mx)Step W)as[Clean|(p&u&byte&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
destruct(Effects u Site Call)as(((Xu&Cu&Ob) &_) &Owned&Rows).
assert(MG:Yx y=Yx u)by exact(f_equal(@Yx _)End).
assert(Cy:Ycx y bs tx msg fence first((ev,rec)::tail))by exact(Yib u y _ _ _ _ _ _(f_equal fst MG)(f_equal snd MG)(f_equal(@memaddrs 64 _)End)(f_equal(@be 64 _)End)Cu).
assert(Xy:xinv ev rec tail l y)by exact(YfR u y root stack ev rec tail l Nest MG(f_equal(@memaddrs 64 _)End)Xu).
assert(Oy:Yeu(dec_clock x)y ev rec)by(intros a Cond;change(memory(Yj y)a=memory(dec_clock x)a);rewrite End;exact(Ob a Cond)).
split;[exact(YfX5 start(dec_clock x)y ev rec tail l bs tx msg fence first Rd Cs(evaluate_clock _ _ _ _ Step)Oy Xy Cy)|].
destruct(YZa start(dec_clock x)y root stack ev rec tail Nest Spill Launch(evaluate_clock _ _ _ _ Step)Oy)as(Sp&_).
split.
{ exact(owned_packet_frame u y _ _ _ _ _ End(Yh5u u _ _ _ _ _ _ _ _ _ _ _ _ Owned)). }
intros e r tail'(E&R&Ch).
pose proof(proj1(proj1 Xy))as(Et&Crt&_).
unfold YF in Et;rewrite Et in E;injection E as<-;rewrite Crt in R;injection R as<-.
pose proof(YmQ y ev rec _ Sp _ Ch)as Agree;injection Agree as<-.
apply(Yg9a u y tail bs pl rows n bo arr tx log buf address msg fence first lo End).
apply Rows.
exact(Yg9a(dec_clock x)en tail bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(proj2(proj2 Live)ev rec tail Cs)).
Qed.
End Qc8t.
Module Qc8u.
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
Import QaD QGR QbZ Q00 QT QU Qan Qah QS3 QQ QbF QtJ Qnz Q2b Qac Qai QJ QkM Qnu QY QSv QaJ QaR QQ6 QN Qau QG QzD.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem YhZE sel input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account_optional)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,account_key_phase true s tx key ->Yfv s bs key ->Ya s(strlit "addr")key ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Ymb s t bs tx msg fence first sel.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yi6 s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qah.YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
assert(W:YIM(Yh guestFn_get_account_optional)s(fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first/\Y7 u bs tx msg fence first O/\frozen O bs s u)).
{ intros en last v AtW(Rm&Ro&Fz)Read.
pose proof(QY.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya7 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(YyS input ctxt initial k en last lower bs hp nib v D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
split;[exact(Y6y en last bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn Aln Span BG TG Dom Be Keep)|].
split;[exact(Yf4c en last bs tx msg fence first O hp next Ro P88 H Hn Aln Span BG TG Dom Be Keep)|].
intros a T;rewrite(Keep a(proj1 T)(tracked_below en bs tx msg fence first O hp a Ro H T));exact(Fz a T). }
destruct(tri_optional_account_tables(Yh guestFn_get_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O Ms(reached_root _ _)RM Tables(fun a _=>eq_refl)BsR TxR MsgR Kp Kb Ka W Run)as(Post&Own&Keep).
split;[exact(Yen t bs tx msg fence first O X(fun ptr len I=>or_intror I)Own)|].
intros ptr len a Part _ High Cell.
pose proof RM as(_&_&_&_&_&_&_&BT&TF&FM&_).
apply Keep;split;[unfold YD in Cell;lia|exists ptr,len;exact(conj(or_intror Part)Cell)].
Qed.
Theorem YhZF sel input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account_optional)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,Yfp s tx 8 20 key ->Yfp s bs 72 20 key ->Ya s(strlit "addr")key ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Ymb s t bs tx msg fence first sel.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yi6 s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
destruct(resident_layout input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Run Time Sponge key Kp Kb Ka RM O Tables BsR TxR MsgR P88)as(Post&Own&Keep).
split;[exact(Yen t bs tx msg fence first O X(fun ptr len I=>or_intror I)Own)|].
intros ptr len a Part _ High Cell.
pose proof RM as(_&_&_&_&_&_&_&BT&TF&FM&_).
apply Keep;split;[unfold YD in Cell;lia|exists ptr,len;exact(conj(or_intror Part)Cell)].
Qed.
End Qc8u.
Module Qc8v.
Import Qc1 Qd4.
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
Import list.
Import pan_commonProps.
Import QfZ Qbhu QbUr QbNm Qc8u QGR QA1 QbZ Qup QbUf QFa QbUO Qas QT QU Qan Qvo QaE QQ QbF QtJ Qnz QbA4 Qac Qai QJ Qec Qab QY QN QG QH6 QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_set_storage).
Theorem YhZG sel input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbN x bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys body s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->account_key_phase true s tx target ->Yfv s bs target ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists en fin hp outer registry count,(YHa s ->YHa en) /\Ymb s en bs tx msg fence first sel/\mapped en/\G en/\R en/\Ya en(strlit "addr")target/\ Ya en(strlit "key")kb/\Ya en(strlit "outer")address/\ YHr en tx prior log kb address lo items hp outer registry count/\ evaluate(YrQ,en)=(Some(panSem.Return ret),fin) /\Yj t=Yj fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Phase Block Addr Key Run Time.
pose proof(path_mapped _ _ _ _ Map(QY.reached_trans _ _ _ _ _ _ Sys Path))as M.
destruct(YgHo s t target kb ret M Addr Key Run)as(account&after&v&en&fin&At&Arg&Read&Entry&Frame&Exit&Width&Ad&K&Outer&Tail).
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Read)as Cut.
pose(MoveG:=Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(MoveR:forall x y,Yj y=Yj x ->R x ->R y).
{ intros x y;exact(Yc2 x y bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items B L). }
destruct(YgIY input ctxt s0 k lower sys head account after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v D Map Sys(QY.reached_trans _ _ _ _ _ _ Path At)U P(MoveG s account Entry Tables) (MoveR s account Entry Rows)PL B L O BA Low Sponge Order OriginHead(account_key_phase_frame true s account tx target Entry Phase) (Yi7 s account bs target Entry Block)Arg Read ltac:(lia))as(Ga&Ra).
assert(Save:Ymb s after bs tx msg fence first sel).
{ apply(YiS s account after bs tx msg fence first sel(Ypf s account bs tx msg fence first sel Entry)).
exact(YhZE sel input ctxt s0 k account after v lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D(QY.reached_trans _ _ _ _ _ _(QY.reached_trans _ _ _ _ _ _ Sys Path)At)U P Read ltac:(lia)ltac:(lia)target(account_key_phase_frame true s account tx target Entry Phase) (Yi7 s account bs target Entry Block)Arg(Yk5 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account(MoveG s account Entry Tables))). }
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc&Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:Ya en(strlit "outer")address).
{ destruct Ra as(reg& (rn&_&_& (hp&outer&members&_&_&Id& (Ts&Slot&_) &_) &_) &_).
subst address;exact(Outer tx _ Ts Slot). }
destruct(YgIF head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret Me(MoveG after en Frame Ga) (MoveR after en Frame Ra)B L Ad K Ox Tail)as(x&y&hp&outer&registry&count&W&Eq&Rest).
exists x,y,hp,outer,registry,count;split;[intro A;exact(W(Width A))|].
pose proof(eq_trans Eq Frame)as E.
split;[exact(YiS s after x bs tx msg fence first sel Save(Ypf after x bs tx msg fence first sel E))|].
destruct Rest as(A&X&Y&Z&I&J&Q&T&F).
exact(conj A(conj X(conj Y(conj Z(conj I(conj J(conj Q(conj T(eq_trans Exit F))))))))).
Qed.
Theorem YhZH sel input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbN x bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys body s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->Yci s bs tx msg fence first target ->Yb0 s bs tx ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists en fin hp outer registry count,(YHa s ->YHa en) /\Ymb s en bs tx msg fence first sel/\mapped en/\G en/\R en/\Ya en(strlit "addr")target/\ Ya en(strlit "key")kb/\Ya en(strlit "outer")address/\ YHr en tx prior log kb address lo items hp outer registry count/\ evaluate(YrQ,en)=(Some(panSem.Return ret),fin) /\Yj t=Yj fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Created Ix Addr Key Run Time.
pose proof(path_mapped _ _ _ _ Map(QY.reached_trans _ _ _ _ _ _ Sys Path))as M.
destruct(YgHo s t target kb ret M Addr Key Run)as(account&after&v&en&fin&At&Arg&Read&Entry&Frame&Exit&Width&Ad&K&Outer&Tail).
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Read)as Cut.
pose(MoveG:=Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(MoveR:forall x y,Yj y=Yj x ->R x ->R y).
{ intros x y;exact(Yc2 x y bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items B L). }
pose proof(Ya0 s account bs tx msg fence first Entry)as Pre.
destruct(YlJ account bs tx msg fence first target(Yca s account bs tx msg fence first target Pre Created) (Yek s account bs tx Entry Ix))as(Phase&Block).
destruct(YgnI input ctxt s0 k lower sys head account after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v D Map Sys(QY.reached_trans _ _ _ _ _ _ Path At)U P(MoveG s account Entry Tables) (MoveR s account Entry Rows)PL B L O BA Low Sponge Order OriginHead Phase Block Arg Read ltac:(lia))as(Ga&Ra).
assert(Save:Ymb s after bs tx msg fence first sel).
{ apply(YiS s account after bs tx msg fence first sel(Ypf s account bs tx msg fence first sel Entry)).
exact(YhZF sel input ctxt s0 k account after v lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D(QY.reached_trans _ _ _ _ _ _(QY.reached_trans _ _ _ _ _ _ Sys Path)At)U P Read ltac:(lia)ltac:(lia)target Phase Block Arg(Yk5 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account(MoveG s account Entry Tables))). }
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc&Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:Ya en(strlit "outer")address).
{ destruct Ra as(reg& (rn&_&_& (hp&outer&members&_&_&Id& (Ts&Slot&_) &_) &_) &_).
subst address;exact(Outer tx _ Ts Slot). }
destruct(YgIF head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret Me(MoveG after en Frame Ga) (MoveR after en Frame Ra)B L Ad K Ox Tail)as(x&y&hp&outer&registry&count&W&Eq&Rest).
exists x,y,hp,outer,registry,count;split;[intro A;exact(W(Width A))|].
pose proof(eq_trans Eq Frame)as E.
split;[exact(YiS s after x bs tx msg fence first sel Save(Ypf after x bs tx msg fence first sel E))|].
destruct Rest as(A&X&Y&Z&I&J&Q&T&F).
exact(conj A(conj X(conj Y(conj Z(conj I(conj J(conj Q(conj T(eq_trans Exit F))))))))).
Qed.
End Qc8v.
Module Qc8w.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import extra.
Import QaD QbUX Qbki Qbhr QbUk QbUj QbUf QU QPU QQ9 Qvo QaE Qaxh QQ QcF QaJ QaR QN Qau Qat QH6 Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Theorem YhZI {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret X:Y7 s bs tx msg fence first X ->(forall q,List.In q items ->Yau X q) ->mapped s ->YbN s bs pl rows n bo arr tx floor log kb address builder msg fence first lo items ->YHr s tx floor log kb address lo items hp outer registry count ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address -> (eval s YFV=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/YBS s hp outer target) ->evaluate(YrQ,s)=(Some(panSem.Return ret),t) ->forall b len x,X b len ->YU b len log YP ->YD b len x ->memory t x=memory s x.
Proof.
intros RX Away M(prior& (rn&_&_&_&_& (top&old&fresh&warm&Lay) &Owners&Ext&_) &_) (Count&_&Id&Live&Targets&Ptr&Keys&Inner&_&Cover&Choice)Addr K Table Query Run.
subst address.
pose proof Live as(_&Slot&Base&Al&H&Fit&J&Cap& (Ro&_&Each&_) &_).
pose proof Lay as(P&_).
unfold Yn in H,P;rewrite H in P;injection P as<-.
destruct(Ext hp old fresh warm Lay)as(_&Ne).
destruct(YgnD s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm items X Lay Ext RX Away)as(Gr&Bounds).
set(owns:=fun b len=>YS bs pl rows n bo arr tx log builder fence first b len \/X b len).
set(active:=(old++fresh)++warm)in*.
assert(Log:owns log YP)by(left;left;left;right;right;right;left;right;split;reflexivity).
destruct Choice as[Miss|(r&I&W&Pair)].
- destruct(YeXi s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO&Apart).
assert(Q:YBS s hp outer target).
{ destruct(Query Miss)as[Early|Q];[left;exact(YgIK s tx hp log kb outer registry target Live Early)|exact Q]. }
set(rest:=YTp outer active).
assert(Group:Ydn s hp owns(outer::(items++rest))).
{ apply(YxY s hp owns(items++active));[|exact Gr].
intros q[<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(YrZ _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->Yo outer<>Yo q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(YrZ _ _ _)I0)))]. }
destruct(Ygs9 s t hp log outer target kb ret owns(items++rest)M H Base Al Fit J Cap Ro Q Table Addr Group Diff Bounds Log K Miss Run)as(stop&row&src&Pt&_&Grow&Id&_&New&_&_&Gt&Unique&Keep&_).
intros b len x Part;exact(Keep b len x(or_intror Part)).
- destruct(Each r I)as(Tr&Earlier&_).
destruct(Cover(Yo r)(ex_intro _ r(conj I(conj eq_refl W))))as(q&Iq&Eq).
assert(Iq':List.In q(items++active))by(apply List.in_or_app;left;exact Iq).
pose proof(Yba s hp hp q r(proj1(proj1 Gr q Iq'))(proj1 Tr)Eq)as ->.
set(rest:=YTp r items).
assert(Group:Ydn s hp owns(r::(rest++active))).
{ apply(YxY s hp owns(items++active));[|exact Gr].
intros q[<-|I0];[exact Iq'|];apply List.in_or_app.
apply List.in_app_or in I0 as[I0|I0];[left;exact(proj1(proj1(YrZ _ _ _)I0))|right;exact I0]. }
assert(Diff:forall q,List.In q(rest++active) ->Yo r<>Yo q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(proj2(proj1(YrZ _ _ _)I0)))|exact(Ne r q Iq I0)]. }
pose proof(YeJS s hp kb r Al Tr Earlier)as Q.
destruct(YgI0 s t hp log r kb ret owns(rest++active)M H Fit J Cap Tr Q Pair K Group Diff Bounds Log Run)as(stop&row&Pt&_&Grow&Id&_&_&Gt&Keep&_).
intros b len x Part;exact(Keep b len x(or_intror Part)).
Qed.
End Qc8w.
Module Qc8x.
Import Qc1 Qd4.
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
Import list.
Import pan_commonProps.
Import QfZ Qbku Qc8v QA1 Qc8w Qbah Qas QT QU Qan Qvo QmG QaE QQ QtJ Qnz Qai QJ Qec QaR QN Qau Qat QG QaT Qa0 QdZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem YhZJ input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let R:=fun s rows'=>YbN s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in mapped start ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_set_storage)y ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->Yb0 y bs tx ->Ycv bs target ->Ya y(strlit "addr")target ->Ya y(strlit "key")kb ->Y7 y bs tx msg fence first X ->(forall q,List.In q L ->Yau X q) ->w2n kb+128<=w2n pl ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->evaluate(Yh guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->forall b len x,X b len ->w2n msg+176<=w2n b ->YD b len x ->memory z x=memory y x.
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Addr Arg RY Sep Kpl Older Above Packet Body Bound.
assert(Keys:account_key_phase true y tx target/\Yfv y bs target).
{ destruct Position as[Early|Hi].
- exact(YgUk y bs pl rows n bo arr tx log builder msg fence first target(YpV y bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gy))) (proj2(proj1(proj2 Gy)))Iy Early).
- split;left;[exact(conj(proj1 Iy)Hi)|exact(conj(proj2 Iy)Hi)]. }
destruct Keys as(Phase&Block).
destruct(YhZG X input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v D Map Sys Path U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Phase Block Addr Arg Body Bound)as(en&fin&hp&outer&registry&count&_&Save&Me&Ge&We&A&K&T&Selected&Update&Frame).
destruct(YgsZ head en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo L hp outer registry count target v Me Ge We Selected PL Before After O BA Low Above Position A K T Update)as(Gf&Query).
destruct(Save X RY)as(RX&Keep).
intros b len x Part High Cell.
pose proof RY as(_&_&_&_&_&_&_&_&TF&FM&_).
rewrite(f_equal(@memory _ _)Frame:memory z=memory fin),<-(Keep b len x Part Part High Cell).
exact(YhZI en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo L hp outer registry count target v X RX Sep Me We Selected A K T(fun _=>Query)Update b len x Part ltac:(right;lia)Cell).
Qed.
Theorem YhZK input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let R:=fun s rows'=>YbN s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in mapped start ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_set_storage)y ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->Yb0 y bs tx ->Yci y bs tx msg fence first target ->Ya y(strlit "addr")target ->Ya y(strlit "key")kb ->Y7 y bs tx msg fence first X ->(forall q,List.In q L ->Yau X q) ->w2n kb+128<=w2n pl ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->evaluate(Yh guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->forall b len x,X b len ->w2n msg+176<=w2n b ->YD b len x ->memory z x=memory y x.
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Addr Arg RY Sep Kpl Older Above Packet Body Bound.
destruct(YhZH X input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v D Map Sys Path U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Position Iy Addr Arg Body Bound)as(en&fin&hp&outer&registry&count&_&Save&Me&Ge&We&A&K&T&Selected&Update&Frame).
pose proof Selected as(_&_&_& (_&Slot&_&_&Ptr&_&_&_& (Ro&_) &_) &_).
pose proof(YgUf en bs tx msg fence first target(Build_record_table 32 20 24 8)hp outer(Yca y en bs tx msg fence first target(fun O H=>proj1(Save O H))Position)ltac:(cbn[tx_rows List.In];tauto)eq_refl(proj2 Slot)Ptr(proj1 Ro))as Query.
destruct(Save X RY)as(RX&Keep).
intros b len x Part High Cell.
pose proof RY as(_&_&_&_&_&_&_&_&TF&FM&_).
rewrite(f_equal(@memory _ _)Frame:memory z=memory fin),<-(Keep b len x Part Part High Cell).
exact(YhZI en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo L hp outer registry count target v X RX Sep Me We Selected A K T(fun _=>(or_intror(or_introl(or_intror Query))))Update b len x Part ltac:(right;lia)Cell).
Qed.
End Qc8x.
Module Qc8y.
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
Import list.
Import pan_commonProps.
Import QD4 Qju QbTc QGR QA1 Q8D Qbhk Qbhf Qup QFa QbOK Qc8i QbhY Qc8k Qas QT QU Qan Qvo QaE QnM QQ Qba Qac Qai Q6S QgV QJ QbR Qab QY QN Qat QG Qaz QbOX Qbz QdZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Local Abbreviation original:=(Yh guestFn_get_storage_original).
Theorem YhZL {F} sel(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws cache kb:let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbN x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped c ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YbV c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhw c bs addr -> (forall before last,reached original c Ycy before ->Ya before(strlit "addr")addr ->YbV before ws cache kb bs pl rows n bo arr tx log builder msg fence first ->G before ->R before ->evaluate(Ycy,before)=(Some(panSem.Return v),last) ->clock t<=clock last ->Ymb before last bs tx msg fence first sel) ->G c ->R c ->evaluate(original,c)=(Some(panSem.Return v),t) ->Ymb c t bs tx msg fence first sel.
Proof.
intros builder G R M Addr Sk Order PL Gap After O BA Low Cache Key Witness Gc Rc Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall x y,Yj y=Yj x ->G x/\R x ->G y/\R y).
{ intros x y Eq(Gx&Rx);split.
- exact(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(Yc2 x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(Y3O original c c t addr v(reached_root _ _) (proj1 M)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- exact(Ypf c t bs tx msg fence first sel Frame).
- destruct(Move c mark Entry(conj Gc Rc))as(Gk&Rk).
pose proof(Ygmm head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value(path_mapped _ _ _ _ M AtMark)After(Yiy c mark bs addr Entry Key)Gk Rk K Write)as(Slab&W).
destruct(Move marked before Next W)as(Gb&Rb).
apply(YiS c mark t bs tx msg fence first sel(Ypf c mark bs tx msg fence first sel Entry)).
apply(YiS mark marked t bs tx msg fence first sel(YhYw sel head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value(path_mapped _ _ _ _ M AtMark)After(Yiy c mark bs addr Entry Key)Gk Rk K Write)).
apply(YiS marked before t bs tx msg fence first sel(Ypf marked before bs tx msg fence first sel Next)).
refine(YiS before done_ t bs tx msg fence first sel _(Ypf done_ t bs tx msg fence first sel Exit)).
pose proof(Y6l mark marked bs pl rows n bo arr tx log builder msg fence first ws cache kb addr value(YcV c mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Cache) (Yiy c mark bs addr Entry Key) (path_mapped _ _ _ _ M AtMark)K Write)as Ck.
apply(Witness before done_ AtWitness Ab(YcV marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first Next Ck)Gb Rb Read).
assert(Bound:clock(snd(evaluate(original,c)))<=clock(snd(evaluate(Ycy,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(YF5 _ _ _ _ H)]. }
rewrite Run,Read in Bound;exact Bound.
Qed.
Theorem YhZM sel input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbN x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys original c ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybe start pl ->Ya1 start ws ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->Yhw c bs addr ->YbV c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yhz bs pl bo tx log msg fence items item ->G c ->R c ->evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->Yau sel item ->Ymb c t bs tx msg fence first sel.
Proof.
intros D start main builder G R Map Sys At U P Sponge Order Work Addr Sk KeyOrd PL Gap After O BA Low Key Cache Sep Gc Rc Run Time Apart.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
refine(YhZL sel head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb(path_mapped _ _ _ _ Map Root)Addr Sk KeyOrd PL Gap After O BA Low Cache Key _ Gc Rc Run).
intros before last Site _ Cb Gb Rb Read Cut.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(proj1 Cb)as(hp&Ptr&_&Limit&_&Ready).
pose proof Work as Proj.
destruct Proj as(_&_&_&nib&Nib&_).
pose proof(YjX input ctxt s0 k sys Ycy before D Sys Visit)as Eq.
assert(End:lower<=clock last)by lia.
intros X RX;split.
2:{ intros b len x Own I High Cell.
exact(YhYz input ctxt s0 k sys before last bs pl tx msg fence first ws item lower v sel X D Sys Visit U P Sponge PL Order Work(proj1 Cb)Apart RX Read End b len x I Own High Cell). }
refine(YgmC input ctxt s0 k sys head before last bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items nib lower v D Sys Visit U P Gb Rb PL _ After O BA Low Sponge(eq_trans Eq Nib) (Order nib Nib)_ Read End X RX).
- destruct KeyOrd;lia.
- apply(YEZ input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready(YfxO before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact End.
Qed.
End Qc8y.
Module Qc8z.
Import QbA0 Qc1 Qd4 Qat Qb9z.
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
Import list.
Import QD4 Qju Qc8l Qhe QbaA Qc8y QyT QGR QA1 Q8D Qbho Qbhp Qbhl Qup QbOf QbUv QbUw QbV3 QbVc QFa QbOK Qh0 Qas QZ QT QU Qan Qvo Qap QaE QdJ QQ Qba Qac Qai Qaq QJ QbR Qab QY QaR QN Qat SiteTracker QG Qaz Qbz Qae QdZ Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem YhZN sel input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbN s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybe start pl ->Ya1 start ws ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yst ev cm kb ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yhw h bs target ->YbV h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhz bs pl bo tx log msg fence items cache ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->Yau(YLF pl)cache ->G h ->R h ->lreach(Yh guestFn_op_sstore)h site x ->YJ site(strlit "get_storage_original")args ->QJ.entry_call x(strlit "get_storage_original")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->(G t/\R t) /\(Yau sel cache ->Ymb x t bs tx msg fence first sel).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(Ygn9 head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache At Here)as(_&Gx&Rx&Cx&Keys&Shape).
subst site.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(YZy h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At)as T.
destruct(YPc x target args p ls rt(Ydb _ _ _ _(proj1 M)At)T Here En)as(-> &Addr).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ At)Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
split.
- exact(Ygmz input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low(Yiy x c bs target eq_refl(Keys target Key)) (YcV x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep HeadNib InputGap(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx) (Yc2 x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run Time).
- intros Apart.
apply(YiS x c t bs tx msg fence first sel(Ypf x c bs tx msg fence first sel eq_refl)).
exact(YhZM sel input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low(Yiy x c bs target eq_refl(Keys target Key)) (YcV x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx) (Yc2 x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run Time Apart).
Qed.
Theorem YhZO sel input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbN s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->Ya1 start ws ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yst ev cm kb ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yhw h bs target ->YbV h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhz bs pl bo tx log msg fence items cache ->w2n pl+64<=w2n ws ->Ycm h ws bs ->YlC pl bs msg cache ->Yhw x bs target ->G h ->R h ->lreach(Yh guestFn_op_sstore)h site x ->YJ site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->Y7 h bs tx msg fence first sel ->Yau sel cache -> (G t/\R t) /\Ymb x t bs tx msg fence first sel.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep PW Placed Loc Position Gh Rh At Here En Run Time Own Away.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(YOl h x site args At Here)as(-> &u&op&ol&ort&value&z&Visit&Called&Enter&Read&Resume).
assert(Close:Yj x=Yj z)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock t<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock z)by(rewrite Resume;reflexivity);lia. }
destruct(Ygn9 head h u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b Yqv read_args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache Visit Called)as(Slab&Gu&Ru&Cu&Keys&_).
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(YZy h u ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell Visit)as Tu.
destruct(YPc u target read_args op ol ort(Ydb _ _ _ _(proj1 M)Visit)Tu Called Enter)as(-> &Addr).
set(e:=set_locals ol(dec_clock u))in*.
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ Visit)Called Enter)as Original.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(proj1 Links)as(hp0&_&_&_&_&_&Lim0&BT0&TF0&FM0&MF0&FH0&_).
pose proof(YCX pl bs msg cache ltac:(lia)ltac:(lia)Loc)as InputGap.
destruct(Ygmz input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target value ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Original)U P Sponge Nib Work Addr(All _ _ Visit)Order PL Gap After O BA Low(Yiy u e bs target eq_refl(Keys target Key)) (YcV u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Sep OriginHead InputGap(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu) (Yc2 u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)Read Tz)as(Gz&Rz).
pose proof(Yhg h e ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed(fun a L H=>Slab a ltac:(lia)H))as Pe.
destruct(Ygn3 input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target value ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Original)U P Sponge Nib Work Addr Order PL Gap After O BA Low(Yiy u e bs target eq_refl(Keys target Key)) (YcV u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Sep K88 ltac:(lia)PW Pe Loc(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu) (Yc2 u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)Read Tz)as(Pz&next&Cz&GapZ&LocZ&First).
pose proof(Yiy x z bs target(eq_sym Close)Position)as Kz.
assert(Tx:Ya x(strlit "target")target)by(rewrite Resume;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tu).
destruct(YgIj x target args p ls rt(Ydb _ _ _ _(proj1 M)At)Tx Here En)as(-> &Ax).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ At)Here En)as Body.
split.
{ exact(Ygmr input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws next kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Ax(All _ _ At)Order PL Gap After O BA Low(Yiy z c bs target Close Kz) (YcV z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)GapZ OriginHead(YCX pl bs msg next ltac:(lia)ltac:(lia)LocZ) (Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz) (Yc2 z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)Run Time). }
{
destruct Own as(base&_&_&_&Hbase&_&_&_&_&_&_&_&_&_&_&_&_&_&_&FitX).
assert(Apart:Yau sel next).
{ refine(First base _ sel Away FitX).
intros u0 Path.
pose proof(proj1 Cache)as(cursor&Pcursor&_&Bound&_).
unfold Yn in Hbase,Pcursor;rewrite Hbase in Pcursor;injection Pcursor as<-.
destruct(YgJb h u0 base(proj1 M)Hbase Bound(reached_trans _ _ _ _ _ _ Original Path))as(top&Pt&Growth&_).
exists top;auto.
}
apply(YiS x c t bs tx msg fence first sel(Ypf x c bs tx msg fence first sel eq_refl)).
exact(YhZ1 sel input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws next kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Ax(All _ _ At)Order PL Gap After O BA Low(Yiy z c bs target Close Kz) (YcV z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)GapZ(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz) (Yc2 z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)Run Time Apart). }
Qed.
End Qc8z.
Module Qc90.
Import QbA0 Qc1 Qd4.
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
Import list.
Import pan_commonProps.
Import Qju QbNn QfZ Qhe QbaA Qbkv QbNm QGR QA1 QbrP QbvJ QbrR Q8D Qbhw Qbhp QbZ Qup Qbhy Qbi1 QbOB QbOf QbUv QbUy QbVJ QbUz QFa QbOK Qc8g QbvT Qc8z Qbvf Qas QZ QT Qx5 Qcu QwW Qan Qvo Qap QgJ QmG QaE QaV Qzp QdJ QQ Qba Qac Qai Qaq QJ QbR QY QaR QN Qau Qat SiteTracker QG Qaz Qbz QdZ Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).
Theorem YhZP sel base len loc origin input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s L=>YbN s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->Ya1 start ws ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yst ev cm kb ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yhw h bs target ->YbV h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhz bs pl bo tx log msg fence items cache -> (Yci h bs tx msg fence first target \/Ycv bs target) ->w2n pl+64<=w2n ws ->Ycm h ws bs ->YlC pl bs msg cache ->Y7 h bs tx msg fence first sel ->Yau sel cache ->sel base len ->w2n msg+176<=w2n base ->YD base len loc ->G h ->R h items ->let Live:=fun u=>G u/\Ypz origin u bs tx msg/\memory u loc=memory h loc/\Y3V h u bs pl rows n bo arr tx log builder msg fence first in Ypz origin h bs tx msg -> (forall site args x p ls rt v z,lreach opcode h site x ->YJ site(strlit "set_storage")args ->Live x ->QJ.entry_call x(strlit "set_storage")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Live z) ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->memory t loc=memory h loc.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep Position PW Placed Loc Own Away Part High CellX Gh Rh Live Ih Write Run Good Time.
pose proof(proj1 Links)as(gp&_&_&_&_&_&gtop&gbt&gtf&gfm&gmf&gfh&_).
pose proof(YCX pl bs msg cache ltac:(lia)ltac:(lia)Loc)as InputGap.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose(RM:=Yk5 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
pose proof Own as(top0&_&_&_&_&_&Hi0&_&TF0&FM0&_&_&_&_&_&_&_&_&_&Bounds).
pose proof(Bounds base len Part)as(_&_&End0).
destruct CellX as[Lx Hx].
change(w2n top0<=scratchStart)in Hi0.
assert(Done:Live t);[|exact(proj1(proj2(proj2 Done)))].
refine(YgJD h t ev Live r lower M Ev Fr _ _(conj Gh(conj Ih(conj eq_refl(fun _ _ RX=>RX))))Run Good Time).
- intros x y Mx Op(Gx&Ix&Mem&Pre).
pose proof(YQs head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)as Gy.
assert(My:memory y loc=memory h loc)by(rewrite(proj2(proj2(proj2 Op))loc ltac:(lia));exact Mem).
refine(conj Gy(conj _(conj My(YgnU h x y kb bs pl rows n bo arr tx log builder msg fence first K88 ltac:(lia)Order Op Pre)))).
destruct Op as(_&Dm&B&W).
pose proof(RM x Gx)as(hp&_&_&_&H&_&Lim&_).
refine(Y8n origin x y bs pl rows n bo arr tx log builder msg fence first(RM x Gx)(RM y Gy) (proj2(Yh53 bs pl rows n bo arr tx log builder msg fence first x y hp(RM x Gx)(RM y Gy)H Dm B _))Dm Ix).
change(w2n hp<=scratchStart)in Lim;intros;apply W;lia.
- intros site f args x p ls rt v z In At Here(Gx&Ix&Mem&Pre)En Body Bound.
cbn[YX3 List.map List.In]in In.
assert(Split:prefix_call f=true \/f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage").
{ destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[left;reflexivity|left;reflexivity| | | | ];right;auto. }
destruct Split as[Allowed|[->|[->|[->| ->]]]].
+ {
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(Yo2 _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YBu At))Ev)as Ex.
destruct(YHi h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)At Here Allowed En Body Ex(All site x At))as(Gl&Eff).
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
assert(Gz:G z).
{ destruct Eff as[S|[W|W]].
- refine(YQs head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx(conj Gl(conj Dom(conj Byte _)))Gx).
intros ptr H;change scratchStart with(w2n Yy)in H;apply S;intro Bad;pose proof(Yul ev ptr Fr Bad);lia.
- exact(Yfx3 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z kb Mx Gx PL KeyHead K88 ltac:(lia)Before ltac:(lia)O BA Low Gl Dom Byte W).
- exact(Y1D head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx Gx PL(proj1 Order)Gap ltac:(lia)O BA Low Gl Dom Byte W). }
split;[exact Gz|split].
{ refine(Y8n origin x z bs pl rows n bo arr tx log builder msg fence first(RM x Gx)(RM z Gz)_ Dom Ix).
pose proof(RM x Gx)as(top&_&_&_&H&_&Cap&_).
destruct Eff as[S|[W|W]].
- refine(proj2(Yh53 bs pl rows n bo arr tx log builder msg fence first x z top(RM x Gx)(RM z Gz)H Dom Byte _)).
intros ptr A B;apply S;intro Bad;pose proof(Yul ev ptr Fr Bad);lia.
- refine(proj2(Yh53 bs pl rows n bo arr tx log builder msg fence first x z top(RM x Gx)(RM z Gz)H Dom Byte _)).
intros;apply W;right;lia.
- exact(YhDC x z bs pl rows n bo arr tx log builder msg fence first(proj1 Order)(proj2 Order)Gl Dom Byte W(RM x Gx)). }
split.
{ rewrite<-Mem;destruct Eff as[S|[W|W]].
- apply S;intro Bad;pose proof(Yul ev loc Fr Bad)as LL;change(scratchStart<=w2n loc)in LL;lia.
- apply W;right;lia.
- apply W;right;lia. }
refine(YgnT h x z kb bs pl rows n bo arr tx log builder msg fence first K88 ltac:(lia)Order Gl Dom Byte _ Pre).
intros ptr H Buf Block;destruct Eff as[S|[W|W]];[apply S;intro Bad;pose proof(Yul ev ptr Fr Bad);lia|exact(W ptr Buf)|exact(W ptr Block)]. }
+destruct(YgnX head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache x site args At Here)as(_&Rx).
destruct(proj2(Ygn8 head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache)x site args p ls rt v z At Here En Body)as(Post&Iwarm&c&d&_& (fl&Car) &ML).
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Mx.
pose proof(eq_trans(proj2(Yo2 _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YBu At))Ev)as Ex.
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yxg)as ->.
set(e:=set_locals ls(dec_clock x))in*.
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)as Ge.
split;[exact(proj1 Post)|split].
{ exact(YhDP origin e z bs pl rows n bo arr tx log builder msg fence first ev fl c d v Mx Fr Ex(All site x At) (Yi5 x e fl ev c d eq_refl Car)ML Order(RM e Ge) (proj1(proj1(proj2 Ge))) (pinned_frame origin x e bs tx msg eq_refl Ix)Body). }
pose proof(YhYu sel head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ev fl c d prior kbuf address lo items v ltac:(lia)Mx Fr Ex(All site x At) (Yi5 x e fl ev c d eq_refl Car)ML Order PL Gap After O BA Low Ge(Yc2 x e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Body)as Wp.
assert(Next:Ymb x z bs tx msg fence first sel)by exact(YiS x e z bs tx msg fence first sel(Ypf x e bs tx msg fence first sel eq_refl)Wp).
split.
{ rewrite<-Mem;exact(proj2(Next sel(Pre(RM x Gx)sel Own))base len loc Part Part High(conj Lx Hx)). }
intros _ X RX;exact(proj1(Next X(Pre(RM x Gx)X RX))).
+destruct(YgnO input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep Gh Rh At Here En Body Bound)as(Rx&Step).
destruct(YhZN sel input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep OriginHead KeyHead InputGap Gh Rh At Here En Body Bound)as(_&Next).
destruct(YhDe origin input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep OriginHead KeyHead InputGap Gh Rh At Here En Body Bound)as((Gz&_) &Keep). refine(conj Gz(conj(Keep Ix) (conj _ _))).
*rewrite<-Mem;exact(proj2(Next Away sel(Pre Rx sel Own))base len loc Part Part High(conj Lx Hx)).
*intros _;exact(Yfr h x z bs tx msg fence first(Pre Rx)Step).
+pose proof(proj1(proj2(proj1 Ix)))as Index.
assert(Q:Yhw x bs target).
{ destruct Position as[Created|Pos].
- destruct(proj2(YlJ x bs tx msg fence first target(Yca h x bs tx msg fence first target(Pre(RM x Gx))Created)Index))as(hq&item&Pq&Sq&Rq&Wq&Q).
exists hq,item;exact(conj Pq(conj Sq(conj Rq(conj Wq(or_intror Q))))).
- exact(Ygsc x bs pl rows n bo arr tx log builder msg fence first target(RM x Gx)Index Pos). }
destruct(YhZO sel input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep PW Placed Loc Q Gh Rh At Here En Body Bound Own Away)as(_&Next).
destruct(YhDf origin input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep PW Placed Loc Q Gh Rh At Here En Body Bound Ix)as((Gz&_) &Iz).
refine(conj Gz(conj Iz(conj _ _))).
*rewrite<-Mem;exact(proj2(Next sel(Pre(RM x Gx)sel Own))base len loc Part Part High(conj Lx Hx)).
*intros _ X RX;exact(proj1(Next X(Pre(RM x Gx)X RX))).
+exact(Write site args x p ls rt v z At Here(conj Gx(conj Ix(conj Mem Pre)))En Body Bound).
Qed.
End Qc90.
Module Qc91.
Import Qc1 Qd4.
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
Import list.
Import pan_commonProps.
Import Qju QfZ Qbvh Qbhu Qbhz Qhe Qbvd QbaA Qbkv QbNm QA1 QbrR Q8D QbZ Qup QbiC Qc8x QbOf QbaP QbVf QFa QbOK Qc90 QqS Qh0 Qas QZ QT Qan Qvo Qap QmG QaE QaV QdJ QQ Qba Qac Qai QJ QbR Qec QY QaJ QaR QN Qau Qat SiteTracker QG Qaz Qbz QdZ Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).
Theorem YhZQ sel base len loc origin input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s L=>YbN s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->Ya1 start ws ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yst ev cm kb ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yhw h bs target ->YbV h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhz bs pl bo tx log msg fence items cache -> (Yci h bs tx msg fence first target \/Ycv bs target) ->w2n pl+64<=w2n ws ->Ycm h ws bs ->YlC pl bs msg cache ->YgC h tx ->Y7 h bs tx msg fence first sel ->Yau sel cache -> (forall q,List.In q items ->Yau sel q) ->lo<=w2n stop ->sel base len ->w2n msg+176<=w2n base ->YD base len loc ->G h ->R h items ->Ypz origin h bs tx msg ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->memory t loc=memory h loc.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep Position PW Placed Loc Marks Own Away Apart Packet Part High CellX Gh Rh Reads Older Above Run Good Time.
pose proof(proj1(proj2(proj1 Reads)))as Ih.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose(RM:=Yk5 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
refine(YhZP sel base len loc origin input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target r D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After ltac:(lia)BA ltac:(lia)All Safe Ptr Cell Key Cache Sep Position PW Placed Loc Own Away Part High CellX Gh Rh Reads _ Run Good Time).
intros site args x p ls rt v z At Here(Gx&Pins&Mem&Pre)En Body Bound.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
destruct(YRS h x ev cm target kb site args p ls rt M Fr Ev Kb Fit Safe Ptr Cell At Here En)as(-> &Addr&KeyArg).
set(y:=set_locals ls(dec_clock x))in*.
assert(R0:R x items).
{ destruct Position as[Created|Pos].
- destruct(YgnV input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After ltac:(lia)BA ltac:(lia)All Safe Ptr Cell Key Cache Sep Created PW Placed Loc Marks Gh Rh Ih Run Time At Here)as((_&Rows&_) &_);exact Rows.
- destruct(Ygsd input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After ltac:(lia)BA ltac:(lia)All Safe Ptr Cell Key Cache Sep Pos Marks PW Placed Loc Gh Rh Ih Run Time At Here)as(_&Rows&_);exact Rows. }
pose proof(proj1(proj2(proj1 Pins)))as Ix.
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ At)Here En)as Site.
pose proof(Yc2 x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl R0)as Ry.
pose proof(YCQ y bs pl rows n bo arr tx prior log kbuf kb address builder msg fence first lo items ltac:(lia)Ry)as Wy.
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)as Gy.
pose proof(Yek x y bs tx eq_refl Ix)as Iy.
assert(Result:G z/\Ypz origin z bs tx msg/\ (Yak z bs pl rows n bo arr tx log builder msg fence first ->Ycb y z bs tx msg fence first)).
{ destruct Position as[Position|Pos].
- pose proof(YgnK input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v D Map Sys(reached_trans _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Iy(Yca h y bs tx msg fence first target(Yfr h x y bs tx msg fence first(Pre(RM x Gx)) (Ya0 x y bs tx msg fence first eq_refl))Position)Addr KeyArg Older Body Bound)as Post.
destruct(YhDi origin input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v D Map Sys(reached_trans _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy(Yca h y bs tx msg fence first target(Yfr h x y bs tx msg fence first(Pre(RM x Gx)) (Ya0 x y bs tx msg fence first eq_refl))Position) (pinned_frame origin x y bs tx msg eq_refl Pins)Addr KeyArg Older Above Body Bound)as(Gz&Iz).
exact(conj Gz(conj Iz Post)).
- destruct(YhDc origin input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v D Map Sys(reached_trans _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Pos(pinned_frame origin x y bs tx msg eq_refl Pins)Addr KeyArg Older Above Body Bound)as(Gz&Iz).
exact(conj Gz(conj Iz(Ygnu input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v D Map Sys(reached_trans _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Iy Pos Addr KeyArg Older Body Bound))). }
destruct Result as(Gz&Iz&Post).
refine(conj Gz(conj Iz(conj _ _))).
{ rewrite<-Mem.
pose proof(Ya0 x y bs tx msg fence first eq_refl sel(Pre(RM x Gx)sel Own))as RY.
destruct Position as[Position|Pos].
- exact(YhZK input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v sel D Map Sys(reached_trans _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy(Yca h y bs tx msg fence first target(Yfr h x y bs tx msg fence first(Pre(RM x Gx)) (Ya0 x y bs tx msg fence first eq_refl))Position)Addr KeyArg RY Apart Kpl Older Above Packet Body Bound base len loc Part High CellX).
- exact(YhZJ input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v sel D Map Sys(reached_trans _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Pos Addr KeyArg RY Apart Kpl Older Above Packet Body Bound base len loc Part High CellX). }
intro Rt;refine(Yfr h x z bs tx msg fence first(Pre(RM x Gx))_).
exact(Yfr x y z bs tx msg fence first(Ya0 x y bs tx msg fence first eq_refl) (Post Rt)).
Qed.
End Qc91.
Module Qc92.
Import QnM.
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
Import list.
Import pan_commonProps.
Import QD4 Qju QI5 QfZ QbYR Qhe Qzk QyT QA1 QbrR Qb9E Q8D Qdl QbZ Qup QbOf QFa QbOK Qc91 QqS Qas QZ QT Qag QZl QeY QRA QazB QazA Qan Qvo QaF Qaa Qap Qzs QmG QaE Qf8 Qaxd QdJ QQ Qac Qai Qaf Qc4 QJ QaU QbR Qaj QY Qaxc QaR QN Qau Qat SiteTracker QG Qaz Qbz QdZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).
Theorem sstore_dispatch_word sel base len watch ws cache items input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec a b kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybe start pl ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->Yiq s ev rec ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->Yd5 s bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first s ev ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n tx+72<=w2n address ->YgC s tx ->w2n msg+176<=lo ->YMT s bs tx msg ->FLOOKUP(globals s)YeE=Some(ValWord kb) ->Ya1 start ws ->w2n pl+64<=w2n ws ->Ycm s ws bs ->YlC pl bs msg cache ->YbV s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhz bs pl bo tx log msg fence items cache ->YbN s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->Y7 s bs tx msg fence first sel ->Yau sel cache -> (forall q,List.In q items ->Yau sel q) ->lo<=w2n stop ->sel base len ->w2n msg+176<=w2n base ->YD base len watch ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->memory t watch=memory s watch.
Proof.
intros D start main builder M Base Sys Path Time U P Sponge Nib Kpl PL Fr Gap Live R Ix Loc Gs GapK After O BA LowF Older Marks Above Reads K Work PW Placed Location Prefix Sep Rows Own Away Apart Packet Part High CellX Fetch Run.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfT input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YJz input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YHw;constructor]. }
destruct(YJc start sys Qc4.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)YeE=Some(ValWord kb0)).
{ rewrite(proj2(Yaf _ _ Stable _ _ _ _(YN _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K in Key;injection Key as<-.
pose proof Loc as(pm0&addr0&P0&C0&K0&L0).
destruct(YES s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix(ex_intro _ pm0(ex_intro _ addr0(conj P0(conj C0(conj K0 L0))))))as(cm&target&Ptr&Cell&Safe&Account).
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof Top as Ceiling;change(w2n hp<=scratchStart)in Ceiling.
pose proof(YcS s ev rec(proj1 Live))as Lrec.
pose proof Own as(top&_&_&_&_&_&Hi&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof(Bounds base len Part)as(_&_&Less).
pose proof(proj2 CellX)as EndWord.
change(w2n top<=scratchStart)in Hi.
refine(proj2(YgPm 85(or_introl eq_refl)main sys s t ev rec watch(proj1(proj1 Live))Path Fetch Ms Fr Gap _ _ Run)).
{ pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
split;[intros i I E;cbn[List.In]in I|intro E];subst watch;rewrite Yq in EndWord by lia;lia. }
intros h y r Body Eq Eval Good.
change(reached main sys(Yh guestFn_op_sstore)h)in Body.
change(evaluate(Yh guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal(@Yx _)Eq:Yx h=Yx s)as Data.
pose proof(Ynt s h bs pl rows n bo arr tx log builder msg fence first ev a b Data(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(YrJ s h ev rec Data Live)as Stack.
pose proof(YcV s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)YeE=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact K).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yh guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Body))as End;rewrite Eval in End.
destruct Loc as(pm&addr&Ep&Ec&Position&_).
rewrite Ptr in Ep;injection Ep as<-;rewrite Cell in Ec;injection Ec as<-.
unfold Yl in Ptr,Cell;rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
pose proof(YjX input ctxt s0 k sys _ h D Sys Body)as HeadNib.
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Prev.
assert(HereG:YbG h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h).
{ exact(conj(proj1 Prev)(conj(proj1(proj2 Prev))(fun _ _=>eq_refl))). }
assert(Hm:YgC h tx)by(exact(proj2(YgX s h tx msg Eq)Marks)).
assert(Mode:Yci h bs tx msg fence first target \/QmG.Ycv bs target).
{ destruct Position as[Pos|Created];[now right|left].
exact(Yca s h bs tx msg fence first target(Ya0 s h bs tx msg fence first Eq)Created). }
rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s).
exact(YhZQ sel base len watch s input ctxt s0 k lower sys h h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target r D M Sys Body U P Sponge Nib HeadNib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL GapK After O BA LowF(fun p u A=>Sk p u(Y8 _ _ _ _ A))Safe Ptr Cell(Yiy s h bs target Eq Account)Ch Sep Mode PW(Ypg s h ws bs Eq Placed)Location Hm(Ya0 s h bs tx msg fence first Eq sel Own)Away Apart Packet Part High CellX HereG(Yc2 s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ltac:(pose proof(proj1 Order);lia)After Eq Rows) (pinned_frame s s h bs tx msg Eq(conj Reads(fun _ _=>eq_refl)))Older Above Eval Good End).
Qed.
End Qc92.
Module Qc93.
Import Qc1 Qd4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qbi2 Qzk QA1 Qc8L QbgI QbiG QE5 QbwS QqS Qas QT QZl QdM Qan QzU Qco QaF QaG QbD QaE QoL QtB QQ Qbu Qac Qai QJ Qec Qey Qmi QY QaJ QN Qau QG Qaz QdZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Theorem YhZR input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 HostMemory=>Yks x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->YeD s ->YfD bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->(exists p,reached main sys p head) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n(YE bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->G s ->FLOOKUP(globals s)YeE=Some(ValWord kb) ->YgC s tx ->Yb0 s bs tx ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->Yfn bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yad s ev ->Yak t bs pl rows n bo arr tx log builder msg fence first -> (forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,YeY s p b len ->forall x,YD b len x ->memory t x=memory s x) ->rj_inv s ev rec tail l bs tx msg fence first t/\Yad t ev.
Proof.
intros D start G builder Live main M Base U P Sys Site Time N X C Copy Joint Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout Buf Tables Heap.
destruct(YhF3 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l D M Base U P Sys Site Time N X C Copy Joint Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout Buf)as(Obs&Place&Buffer&Hot).
pose proof Joint as(Ix& (child&r&a&b&Fr&Lo&Gap&St&L) &_).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
assert(Align:Yiq s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold YzO in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybx s ev 32)A). }
pose proof(proj1 L)as(hp&_&_&_&Hp&_).
split;[|exact Buffer].
refine(YhYS s t root stack ev rec tail l bs tx msg fence first hp(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))Call N Hp X C _ Heap Place Obs Hot).
intros owns Init;exists owns;split;[|auto].
destruct(proj1 Target ev E)as(pm&addr&Ptr&Cell& [K|K] &Where).
- refine(proj1(Ygo0 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec a b kb D M Base Sys Site Time U P Sponge Nib OriginHead Early PL Fr Gap Align L(proj1 Ix)_ Before KeyGap After ltac:(lia)BA ltac:(lia)Older Marks Key Layout Fetch Call)Tables owns Init).
exists pm,addr;auto.
- refine(proj1(Ygna input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec a b kb D M Base Sys Site Time U P Sponge Nib Early PL Fr Gap Align L(proj1 Ix)_ Before KeyGap After ltac:(lia)BA ltac:(lia)Older Marks Key Layout Fetch Call)Tables owns Init).
exists pm,addr;auto.
Qed.
End Qc93.
Module Qc94.
Import Qc1 Qd4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qoa BBCopy Qbw9 Qbkd Qbkx QbcG Qzk QbSh QbSI QA1 Q8D QbgI Qbkg QbOx Qbc7 Qba2 QbOK QE5 QqS Qas QT QZl Qgp QdM Qan QzU QbRL Qmj Qco QaF Qaa QbJ QaG QaE QoL QQ Qbu Qai QJ Qec Qey QN QG Qaz Qs7 QdZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Theorem YhZS input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 HostMemory=>Yks x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->YeD s ->YfD bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n(YE bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->G s ->FLOOKUP(globals s)YeE=Some(ValWord kb) ->YgC s tx ->Yb0 s bs tx ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->Yfn bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YaC s ev rec tail ->Y4E s tail bs pl rows n bo arr tx log buf address msg fence first lo ->Yeu s t ev rec ->Y4E t tail bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start G builder Live main M Base U P Sys Site Time N X C Copy(Ix& (child&r&a&b&Fr&Lo&Gap&St&L) &_)Sponge Nib OriginHead PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout Chain Old Obs.
pose proof Layout as(ws&cache&initial&Work&PW&Placed&Loc&Prefix&Sep0&Rows0).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
assert(Align:Yiq s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold YzO in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybx s ev 32)A). }
destruct(YES s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Target ev E))as(cm&target&Ptr&Cell&Slot&Account).
destruct(proj1 Target ev E)as(pm&addr&Ep&Ec&Position&_).
rewrite Ptr in Ep;injection Ep as<-;rewrite Cell in Ec;injection Ec as<-.
intros p prev I.
destruct(YhEP p prev rec tail I)as(ch&J).
assert(Edge:Yzf s ch p)by(exists ev,rec,tail;exact(conj Chain J)).
pose proof(proj2(proj2(proj1(proj1(proj2(proj2 Target))ch p Edge))))as LogP.
assert(Single:Ycx s bs tx msg fence first[(p,prev)]).
{ destruct C as(owns&Rt&All);exists owns;split;[exact Rt|].
intros q r[Eq|Bad];[injection Eq as<- <-;exact(All p prev(or_intror I))|contradiction]. }
pose proof(Ygs7 s bs tx msg fence first p prev[]Single LogP)as RX.
destruct(Ymh _ _ _ _ _ N p prev I)as(AboveP&Fp).
assert(Hi:Yp3 s t ev).
{ pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
intros x Xhi;apply Obs;split;[right;exact Xhi|].
intro Ex;subst x;rewrite Yq in Xhi by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(Y54 s t ev p prev Hi Fp AboveP(proj1(proj2(proj1(proj2 X)))p prev I))as Back.
destruct(YkK s ev rec 112 Fr Gap(proj1 X)eq_refl)as(_&_&_&Lev&_).
assert(Off112:YNw ev(ev+n2w 112)%w).
{ intros i Im Eq;apply(f_equal w2n)in Eq.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
cbn[List.In]in Im;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YN6 s s p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(Old p prev I))as(L0&Live0&Safe).
destruct(Yfzu s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial L0 Rows0 Live0)as(items&Rows&Both).
assert(Sep:Yhz bs pl bo tx log msg fence items cache).
{ intros base len c width J0 Seg;apply(Sep0 base len c width);[|exact Seg].
destruct J0 as[Y|[Y|[Y|[Y|[Y|[Y|[Y|(row&Hit&S)]]]]]]];try tauto.
do 7 right;exists row;exact(conj(proj1(Both row Hit))S). }
destruct Position as[K0|K0].
- destruct(Ygsf input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target(YcF s p)items ws cache(ev+n2w 112)%w D M Base Sys Site Time U P Sponge Nib OriginHead Early PL KeyGap After O BA Low Older Above Packet Marks Reads Fr Gap Align L Key Slot Ptr Cell K0 Work PW Placed Loc Prefix Sep Rows Before Fetch Call RX(fun q H=>Safe q(proj2(Both q H)))Off112 ltac:(lia)Lev)as(_&RT&advanced&RowsT&Apart).
apply(Y8k t p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo advanced RowsT).
intros q Hit base len c width Alloc;exact(Apart q Hit base len c width(Back base len Alloc)).
- destruct(Ygs3 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target(YcF s p)items ws cache(ev+n2w 112)%w D M Base Sys Site Time U P Sponge Nib OriginHead Early PL KeyGap After O BA Low Older Above Packet Marks Reads Fr Gap Align L Key Slot Ptr Cell K0 Work PW Placed Loc Prefix Sep Rows Before Fetch Call RX(fun q H=>Safe q(proj2(Both q H)))Off112 ltac:(lia)Lev)as(_&RT&advanced&RowsT&Apart).
apply(Y8k t p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo advanced RowsT).
intros q Hit base len c width Alloc;exact(Apart q Hit base len c width(Back base len Alloc)).
Qed.
End Qc94.
Module Qc95.
Import Qc1 Qd4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qbw9 QbWw Qzk QbSI QA1 QbRJ QbgI QbOx QbOK QE5 Qc92 Qc93 Qc94 QbmT QqS Qas QT QZl QdM Qan QzU QbRL Qco QaF QbJ QaG QbD QaE QoL QtB QQ Qbu Qai QJ Qec QkM Qey Qmi QaJ QN QG Qaz QdZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Theorem YhZT input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 HostMemory=>Yks x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->YeD s ->YfD bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->(exists p,reached main sys p head) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n(YE bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->G s ->FLOOKUP(globals s)YeE=Some(ValWord kb) ->YgC s tx ->Yb0 s bs tx ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->Yfn bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yad s ev ->Yak t bs pl rows n bo arr tx log builder msg fence first ->YaC s ev rec tail ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->Yya s msg ->Y4E s tail bs pl rows n bo arr tx log buf address msg fence first lo -> (rj_inv s ev rec tail l bs tx msg fence first t/\Yad t ev) /\ Y4E t tail bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start G builder Live main M Base U P Sys Site Time N X C Copy Joint Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout Buf Tables Chain((Res&Pack) &Clear&_)Susp OldTail.
assert(Post:rj_inv s ev rec tail l bs tx msg fence first t/\Yad t ev).
2:{ split;[exact Post|].
exact(YhZS input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l D M Base U P Sys Site Time N X C Copy Joint Sponge Nib OriginHead PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout Chain OldTail(proj2(proj2(proj1 Post)))). }
refine(YhZR input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l D M Base U P Sys Site Time N X C Copy Joint Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout Buf Tables _).
pose proof Joint as(Ix& (child&r&a&b&Fr&Lo&Gap&St&L) &_).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
assert(Align:Yiq s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold YzO in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybx s ev 32)A). }
destruct Layout as(ws&cache&initial&Work&PW&Placed&Loc&Prefix&Sep0&Rows0).
intros p prev I base len Seg watch CellX.
pose proof(YhEQ s ev rec tail bs pl tx msg fence first ws cache Chain C(proj1 Prefix)Loc(Clear ev E)Susp p prev I)as Away.
destruct C as(owns&Rt&Protect).
pose proof(Yen s bs tx msg fence first owns(YeY s p) (fun u v H=>proj1(Protect p prev I u v H))Rt)as RX.
assert(Old:packet_live s s p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo).
{ destruct I as[Eq|InTail];[injection Eq as<- <-;exact(Pack ev E)|exact(OldTail p prev InTail)]. }
destruct(YN6 s s p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo Old)as(L0&Live0&Safe).
destruct(Yfzu s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial L0 Rows0 Live0)as(items&Rows&Both).
assert(Sep:Yhz bs pl bo tx log msg fence items cache).
{ intros b0 l0 c width J0 Seg0;apply(Sep0 b0 l0 c width);[|exact Seg0].
destruct J0 as[Y|[Y|[Y|[Y|[Y|[Y|[Y|(row&Hit&S)]]]]]]];try tauto.
do 7 right;exists row;exact(conj(proj1(Both row Hit))S). }
refine(sstore_dispatch_word(YeY s p)base len watch ws cache items input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec a b kb D M Base Sys Site Time U P Sponge Nib Early PL Fr Gap Align L(proj1 Ix) (proj1 Target ev E)Before KeyGap After O BA Low Older Marks Above(YRL s bs pl rows n bo arr tx log builder msg fence first Joint)Key Work PW Placed Loc Prefix Sep Rows RX Away _ Packet Seg(proj2(Protect p prev I base len Seg))CellX Fetch Call).
intros q J u v c width H;exact(Safe q(proj2(Both q J))u v c width(or_introl H)).
Qed.
End Qc95.
Module Qc96.
Import QnM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QmW Qc8A Qc8t QbWx QbWw QeD Qeb QmB QbSI QA1 Qiq QbgI Qup QE5 QbWs Qbvk Qc95 QbmT QcE Qas QT Qaw QZl Qan QaF Qcm FrameIterationWork Qa3 QbS Qam Qah Qcj QaE QoL Qbp QaP QQ QaH Qb7 Qac Qhb Qai Qay QlP QJ QY QN QG Qao Qaz QdZ.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import Ast.
Import ListNotations.
Lemma YhZU input ctxt s0 k lower sys head x y j pc edge kb bs pl rows n bo arr tx log buf address msg fence first lo cell dir floor packet stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybe start pl ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->lower<=clock y ->let Head:=Ygn start bs pl rows n bo arr tx log buf address msg fence first lo in Head(dec_clock x) ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->lower<=edge ->edge<clock x ->YAK start head bs pl rows n bo arr tx log buf address msg fence first lo edge ->Yrj head edge ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->Yfn bs tx msg fence first x ->Yge x bs pl rows n bo arr tx log buf address msg fence first lo -> (1<clock x ->Yya x msg) ->YlF x ->FLOOKUP(globals x)YeE=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb -> ~YbS(dec_clock x)y j ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->eval(Ybp(YaZ(dec_clock x))pc)Yar=Some(ValWord(n2w 85)) ->Head y/\Yb4 start y.
Proof.
intros D start U P main Sys Path TimeSys SP Nib O BA Low KeyGap Before After Older Above Packet Past On Step Time Head Live Bx W Le Strict Prior Credit Gx Targets Pack Clear Meter Key Kpl PL Layout NC Pc Fetch.
pose proof(YjX input ctxt s0 k sys driver head D Sys Path)as OriginHead.
destruct(Prior x Past On Strict)as(_&_&Joint).
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as At.
refine(YhZD input ctxt s0 k lower head x y j pc bs pl rows n bo arr tx log buf address msg fence first lo D U P At Past On Step Time Live Bx W NC Pc _).
intros root stack ev rec tail l u Cs Site N J Buf Call.
set(en:=Ybp(YaZ(dec_clock x))pc)in*.
assert(Nonzero:clock en<>0).
{ intro Zero;pose proof Call as E.
rewrite evaluate_eqn in E;cbn[Yz evaluate_body extra.OPT_MMAP]in E;rewrite Fetch in E.
change(extra.OPT_MMAP(eval en) [])with(@Some(list(panSem.v 64)) [])in E.
cbn[option.OPTION_BIND]in E.
lazymatch type of E with context[lookup_code ?c ?f ?vs]=>destruct(lookup_code c f vs)as[[? [? ?]]|];[rewrite Zero in E|];discriminate E end. }
change(clock x-1<>0)in Nonzero;specialize(Clear ltac:(lia)).
destruct(Yfo x On)as(w&G&Pos&Tick).
pose proof(reached_trans _ _ _ _ _ _ Path(Yck head x Past))as Visit.
assert(Iter:reached main sys YR(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick)).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Iter))as Mx.
pose proof(Yk6 _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Here.
pose proof(Yaa guestAst _ s0 D)as Base.
assert(FromHead:reached driver head Yz en).
{ refine(Yk6 _ _ _ _ j pc(proj1 Mx)_ Step W NC Pc).
exact(reached_child _ _ _ _ _ _(Yck head x Past)(while_body_run _ _ _ w G Pos Tick)). }
pose proof(Yj6 start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Layout)as Len.
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl Gx)as Ge.
pose proof(YpY bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl Joint)as Je.
pose proof(Yox bs tx msg fence first x en eq_refl Targets)as Ready.
assert(HeadU:Yvr bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first u).
{ refine(YhDl input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb D M Base U P Sys Path FromHead TimeSys _ Je SP Nib PL Before After O BA Low Older Above Packet KeyGap Kpl Fetch Call Ge Key ltac:(lia)Ready Len).
exists edge,x;exact(conj Le(conj Past(conj On(conj Strict(conj eq_refl(conj Prior Credit)))))). }
assert(Old:Y4E en tail bs pl rows n bo arr tx log buf address msg fence first lo)by exact(Yg9a(dec_clock x)en tail bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(proj2(proj2 Live)ev rec tail Cs)).
destruct(YhZT input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l D M Base U P Sys Here TimeSys N(proj1 J) (proj1(proj2 J)) (proj1(Ysc x en Meter eq_refl))Je SP Nib OriginHead(ex_intro _ driver Path)PL Before After O BA Low KeyGap Kpl Fetch Call Ge Key(proj1(proj2 Ready)) (proj2(proj2(proj1(proj1 Je))))Older Above Packet Ready Len Buf(proj1(proj1(proj1 HeadU))) (conj(proj1 Cs)(conj(proj1(proj2 Cs))(Yhj(dec_clock x)en ev rec((ev,rec)::tail)eq_refl(proj2(proj2 Cs))))) (Yw3 bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Pack) (YhY7 x en msg eq_refl Clear)Old)as(Post&Rows).
exact(conj Post(conj HeadU(fun _=>Rows))).
Qed.
End Qc96.
Module Qc97.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QmW QbWw QeD QA1 QbgI Qc8s QE5 Qc96 Qbvn QbmT QbvS Qbw7 QT QZl Qan Qa3 QaE Qbp QaP QaH Qb7 Qbc Qai QJ QN QG Qaz QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Theorem YhZV start head cut bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower cell dir floor packet stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybe start pl ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->lower<=cut ->YAK start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->Yrj head cut -> (forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->cut<clock x ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x/\ Yfn bs tx msg fence first x/\Yge x bs pl rows n bo arr tx log buf address msg fence first lo/\ (1<clock x ->Yya x msg) /\exists kb,w2n kb+128<=w2n pl/\FLOOKUP(globals x)YeE=Some(ValWord kb) /\storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb) ->w2n pl+64<=w2n bs ->YhEK start head cut bs pl rows n bo arr tx log buf address msg fence first lo YhDp ->YhEK start head cut bs pl rows n bo arr tx log buf address msg fence first lo YhDM.
Proof.
intros D Eq main Sys Path U P Time Floor Nib O BA Low Gap Before After Older Above Packet Le Prior Credit Snap PL Other.
refine(YhZC start head cut bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower cell dir floor packet stop D Eq Sys Path U P Time Floor Nib ltac:(lia)BA ltac:(lia)Gap Before After Le Prior Credit Snap PL _).
intros x y j Pr On Run Next End Meter Sep Bank W Cases.
pose proof(Other x y j Pr On Run Next End Meter Sep Bank W)as Step.
destruct Cases as[Done|(NC&pc&b&Pc&Fetch&NE&NS& [Byte|Bad])].
- apply Step;now left.
- destruct(N.eq_dec(w2n b)85)as[Code|No].
2:{ apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_introl(YhDq _ Byte No))))))]. }
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(Yfo x On)as(w&G&Pos&Tick).
assert(Strict:cut<clock x)by lia.
destruct(Snap x Pr On Strict)as(Gx&Targets&Pack&Clear&kb&Kpl&Key&Layout).
unfold w2w in Fetch;rewrite Code in Fetch.
rewrite Eq in*.
exact(YhZU input ctxt s0 k lower sys head x y j pc cut kb bs pl rows n bo arr tx log buf address msg fence first lo cell dir floor packet stop D U P Sys Path Time Floor Nib O BA Low Gap Before After Older Above Packet Pr On Run ltac:(lia)Sep Bank W Le Strict Prior Credit Gx Targets Pack Clear Meter Key Kpl PL Layout NC Pc Fetch).
- apply Step;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(or_intror Bad))))) ].
Qed.
End Qc97.
Module Qc98.
Import QeR.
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
Import Qau Qae Qaa Qat QQ QJ.
Open Scope N_scope.
Import QaR Qbi QbE Qbm.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Qat Qbi Qau Qae Qa9 QQ QJ Qbh QaR Qbm QbE Qdq.
Import Base.
Import words alignment.
Import Qaa QQ QJ Qau Qae Qbh Qbi Qbm QbE Qdq Qa9 QaR.
Import QeR Qbpq QuJ QqA QBX Qb8k QMz Qc3B Qbq9 Qb5.
Theorem YhZW {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first(owns:word 64->N->Prop):Y7 s bs tx msg fence first owns ->YFP s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->w2n msg+176<=w2n packet ->owns packet bytes ->memaddrs t=memaddrs s ->be t=be s -> (forall h,Yn s h ->forall a,w2n a+8<=w2n h ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->Ye3 s bs arr ->Ye3 t bs arr.
Proof.
intros Runtime(hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&_)After Own Dom Byte WriteAll R0.
pose proof Runtime as(h&os&fs&ws&Ptr&Al&Max&BsTx&TxF&FM&MF&FH&_&_&Bl&Tr&Warm&Gr&_).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(WriteAll hp H)as Write.
assert(Frame:forall a,Yi1 bs tx msg((os++fs)++ws)a ->memory t a=memory s a).
{ intros a[BB|[TT|[Msg| (r&b&size&I&Seg&Cell)]]];apply Write;unfold YD in*;try lia;try(left;lia).
- destruct(proj1(proj1 Gr r I))as(Base&Width&Wide&Live).
destruct(YcE s hp _ _ _ _ Live Base Wide b size Seg)as(_&_&End);lia.
- pose proof(proj2(proj1 Gr r I)packet bytes b size Own Seg)as Ext;unfold YU in Ext;destruct Ext;[right|left];lia. }
assert(BoEq:old=os).
{ apply(Yif s hp hp bs _ _ _ B Bl);intros r I;[exact(proj1(proj1 G r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
subst os.
assert(BlT:List.Forall2(YaU t bs)(block_rows++[YaL])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a C;apply Frame;left;exact C]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity]. }
assert(ReadyT:forall r,List.In r old ->YaB t hp r).
{ intros r I;destruct(Strong r(in_or_app _ _ _(or_introl I))(or_introl I))as(L&W&Wide&Live).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(Ygu s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl Dom Byte).
intros b len a Seg C;apply Frame;right;right;right;exists r,b,len;split;[apply in_or_app;left;apply in_or_app;left;exact I|exact(conj Seg C)]. }
exact(rows_transfer_same_old s t hp hp bs arr old B BlT(fun r I=>Strong r(in_or_app _ _ _(or_introl I))(or_introl I))ReadyT R0).
Qed.
Theorem YhZX {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:mapped s ->YDm bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->w2n msg+176<=w2n packet ->owns packet bytes ->96<=bytes ->memaddrs t=memaddrs s ->be t=be s -> (forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory t a=memory s a) -> (forall k,List.In k Ysi ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true) ->YDm bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t.
Proof.
intros M(T&C&S)After Own Len D B Keep Keys St.
pose proof T as(h&os&fs&ws&H&_&_&Bs&Tx&Fence&_&_&_&_&_&_&_&_&_&Limit).
pose proof(Limit packet bytes Own)as(_&_&End).
pose proof(w2n_lt h).
assert(Hp:forall p,Yn s p ->Yn t p)by(intros p P;unfold Yn;rewrite Keys by(cbn;tauto);exact P).
split.
- apply(Yh31 s t bs tx msg fence first owns packet bytes T Own Len ltac:(lia)ltac:(lia)After ltac:(lia));try assumption;apply Keys;cbn;tauto.
- split.
+apply(YhQQ s t bs pl rows n bo arr tx log buf cell dir floor(w2n fence)h h msg fence first owns packet bytes M C H(Hp h H)(N.le_refl _)T Own After ltac:(lia));try assumption;try(apply Keys;cbn;tauto).
intros a _ Apart;apply Keep;intros i I E;subst a;rewrite Yq in Apart by lia;lia.
+apply(Yf0M s t bs tx buf arr msg fence first owns T S D B Hp St).
intros p P a _ A;apply Keep;intros i I E;subst a.
destruct A as[Early|(b&len&Cell&Away)].
*rewrite Yq in Early by lia;lia.
*specialize(Away packet bytes Own);unfold YU in Away;unfold YD in Cell;rewrite Yq in Cell by lia;lia.
Qed.
End Qc98.
Module Qc99.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QqW Qzj Qas QT Qaa QJ QfF Qau Qa9.
Open Scope N_scope.
Import lemmas.
Import list.
Import extra.
Import QbqN QbqA QcF QgR Qr3 Qat Qab.
Lemma YhZY {F}(s:state 64 F)ws bs pl msg X Y item q:YhF s ws bs pl msg X item ->YhF s ws bs pl msg Y q ->q=item.
Proof.
intros(_&_& (_&P) &_&_& (top&B' &W' &S' &T') &_) (_&_& (_&Slot) &_&_& (stop&B&W&S&T) &_).
refine(Yba s stop top q item(conj B(conj W(conj S(YL9 _ _ _ _ _ _ T)))) (conj B'(conj W'(conj S'(YL9 _ _ _ _ _ _ T'))))_).
congruence.
Qed.
Definition YhZZ {F}(b:state 64 F)bs pl msg sources:=forall ws item X,FLOOKUP(globals b)(strlit "ws")=Some(ValWord ws) ->YhF b ws bs pl msg X item ->forall p k,YdL msg item p k ->forall q l,Yc9 sources q l ->YU q l p k.
Lemma YhZa {F}(s t b:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet sources:Yh32 s bs pl rows n bo arr tx log buf msg fence first packet -> (forall r,List.In r sources ->Yaw r=32 ->cache_safe_row s r) ->88<=w2n pl ->w2n bs<=w2n packet ->w2n packet+96<=dimword 64 ->memaddrs t=memaddrs s ->be t=be s -> (forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory t a=memory s a) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->Yj b=Yj t ->YhZZ b bs pl msg sources.
Proof.
intros(ws&item&kb&PW& (Live&_) &Placed&Loc&Gap)Rows Low Bound Fit D Byte Keep Name Frame.
pose proof Live as(h&Ptr&_&_&_&W&Slot&Width&Older&Ready).
assert(Data:YhF s ws bs pl msg(YdL msg item)item).
{ exact(conj PW(conj Placed(conj Slot(conj Width(conj Older(conj(ex_intro _ h Ready)(conj Loc(fun _ _ J=>J)))))))). }
change(YhZZ(Yj b)bs pl msg sources);rewrite Frame.
change(YhZZ t bs pl msg sources).
intros w q X Key At p k High u l(r&I&Size&Seg).
rewrite Name,W in Key;injection Key as<-.
assert(Next:YhF t ws bs pl msg(YdL msg item)item).
{ refine(Yh29 s t ws bs pl msg _ item Low D Byte _ _ Data).
- intros c len a J C;apply Keep;intros i Lt E;subst a.
pose proof(Gap c len J)as Apart;unfold YD in C;unfold YU in Apart.
rewrite Yq in C by lia;lia.
- intros a _ E;apply Keep;intros i Lt Eq;subst a;rewrite Yq in E by lia;lia. }
pose proof(YhZY t ws bs pl msg _ _ item q Next At)as Eq;subst q.
exact(Rows r I Size ws item Live u l p k Seg(proj1 High)).
Qed.
End Qc99.
Module Qc9A.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QdO QrT Qau QeX.
Open Scope N_scope.
  Definition YhZb(z y:YAR):YAR:=fun ad k b len=>Yyy(z ad k)b len/\Yyy(y ad k)b len.
Lemma YhZc(z:word 64->N->Prop)b n m:Yyy z b n ->m<=n ->Yyy z b m.
Proof. intros(p&l&H&A&B)L;exists p,l;split;[exact H|lia]. Qed.
Lemma YhZd(z:word 64->N->Prop)b n:z b n ->Yyy z b n.
Proof. intros H;exists b,n;split;[exact H|lia]. Qed.
Lemma YhZe {F}(s:state 64 F)z y ad k off width:YNq s(z ad k)ad off width ->YNq s(y ad k)ad off width ->YNq s(YhZb z y ad k)ad off width.
Proof.
intros(l&d&n&c&A&W&B&C&D&E&G&H&L&R) (l' &d' &n' &c' &A' &W' &B' &C' &D' &E' &G' &H' &L' &R').
rewrite A in A';injection A' as<-.
pose proof(proj1 W')as J;rewrite(proj1 W)in J;injection J as<-.
assert(Header:Yyy(YhZb z y ad k)l 24)by(apply YhZd;exact(conj L L')).
destruct(N.le_ge_cases c c')as[U|U].
- exists l,d,n,c;do 9(split;[assumption|]).
apply YhZd;split;[exact R|exact(YhZc _ _ _ _ R' (N.mul_le_mono_r _ _ width U))].
- exists l,d,n',c';do 9(split;[assumption|]).
apply YhZd;split;[exact(YhZc _ _ _ _ R(N.mul_le_mono_r _ _ width U))|exact R'].
Qed.
Definition joined_parts(a b:word 64->N->Prop)p k:=a p k \/b p k.
Definition YhZf(r t:word 64->Prop)ad:=r ad/\t ad.
Lemma YhZg {F}(s:state 64 F)hp a b r t z y:account_list_catalog s hp a r z ->account_list_catalog s hp b t y ->account_list_catalog s hp(joined_parts a b)(YhZf r t)(YhZb z y).
Proof.
intros[L R C D E H] [L' R' C' D' E' H'];constructor.
- intros ad[A B]k;exact(YhZe s z y ad k _ _(L ad A k)(L' ad B k)).
- intros ad[A B];destruct(R ad A)as(p&l&S&U).
exists p,l;split;[now left|exact U].
- intros ad k p n[A B] [(q&l&S&U&V)_].
destruct(C ad k q l A S)as(w&m&T&X&Y);exists w,m;split;[now left|lia].
- intros ad peer k p n[A _] [B _] [(q&l&S&U&V)_].
destruct(D ad peer k q l A B S);unfold YU;lia.
- intros ad peer k j[A _] [B _]N0 p n q m[(u&i&S&X&Y)_] [(v&l&T&U&V)_].
destruct(E ad peer k j A B N0 u i v l S T);unfold YU;lia.
- intros ad k p n[A _] [(q&l&S&U&V)_];pose proof(H ad k q l A S);lia.
Qed.
Lemma YhZh a b r t z y p n:YcP a r z p n \/YcP b t y p n ->YcP(joined_parts a b)(YhZf r t)(YhZb z y)p n.
Proof.
intros[((q&m&Q&X) &D&E)|((q&m&Q&X) &D&E)].
- split;[exists q,m;split;[now left|exact X]|split].
+intros ad[A _];exact(D ad A).
+intros ad k u l[A _] [(v&i&S&U&V)_].
destruct(E ad k v i A S);unfold YU;lia.
- split;[exists q,m;split;[now right|exact X]|split].
+intros ad[_ A];exact(D ad A).
+intros ad k u l[_ A] [_(v&i&S&U&V)].
destruct(E ad k v i A S);unfold YU;lia.
Qed.
End Qc9A.
Module Qc9B.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qc9A QdO QCz Qb5C QdQ QeE.
Open Scope N_scope.
Lemma YhZi {F}(s:state 64 F)(hp:word 64)tab k n o pos cap nx k' n' o' pos' cap' nx':YdN s tab k n o pos 20 24 cap ->Ydd s tab(n2w 0)nx cap 24 ->w2n o+(cap+1)*8<=w2n hp ->YdN s tab k' n' o' pos' 20 24 cap' ->Ydd s tab(n2w 0)nx' cap' 24 ->w2n o'+(cap'+1)*8<=w2n hp ->k=k' /\n=n' /\o=o' /\cap=cap'.
Proof.
intros(_&_&_&_&_&_&_&K&N0&_&O)H B(_&_&_&_&_&_&_&K' &N' &_&O')H' B'.
refine(conj(YesU _ _ _ _ _ K K')(conj(YesU _ _ _ _ _ N0 N')(conj(YesU _ _ _ _ _ O O')_))).
pose proof(w2n_lt hp);apply YesV;[lia|lia|].
exact(YesU s tab 80 _ _(H 80 _(or_intror(or_intror(or_introl eq_refl)))) (H' 80 _(or_intror(or_intror(or_introl eq_refl))))).
Qed.
Lemma YhZj {F}(s:state 64 F)hp tab a b(r t:word 64->Prop):Yo6 s hp tab 20 24 a(fun _ ad=>r ad) ->Yo6 s hp tab 20 24 b(fun _ ad=>t ad) ->Yo6 s hp tab 20 24(joined_parts a b)(fun _ ad=>YhZf r t ad).
Proof.
intros[(k&n&o&h&L&H&R&J&K&N0&O&B&S)| ((k&n&o&h&pos&nx&S& ((L&H) &U) &D&E&J&K&N0&O&B) &T)] [(q&m&w&i&L' &H' &R' &J' &Q&M&W&B' &S')| ((q&m&w&i&pos' &nx' &S' & ((L' &H') &U') &D' &E' &J' &Q&M&W&B') &T')];destruct(YhZi s hp tab _ _ _ _ _ _ _ _ _ _ _ _ L H B L' H' B')as(Ek&En&Eo&Ec);subst q m w.
- left;exists k,n,o,h;do 8(split;[assumption|]).
intros u l[A|A];[exact(S u l A)|rewrite Ec;exact(S' u l A)].
- left;exists k,n,o,h;do 8(split;[assumption|]).
intros u l[A|A];[exact(S u l A)|rewrite Ec;exact(S' u l A)].
- left;exists k,n,o,i;do 8(split;[assumption|]).
intros u l[A|A];[rewrite<-Ec;exact(S u l A)|exact(S' u l A)].
- right;split.
+exists k,n,o,h,pos,nx;split.
*intros u l[A|A];[exact(S u l A)|rewrite Ec;exact(S' u l A)].
*split;[exact(conj(conj L H)U)|];do 6(split;[assumption|]);exact B.
+destruct T as(ns&next&A&C&Values),T' as(ns' &next' &A' &C' &Values').
pose proof(YesU _ _ _ _ _ A A')as Eq;subst ns'.
pose proof(YesU _ _ _ _ _ C C')as Eq;subst next'.
exists ns,next;split;[exact A|split;[exact C|]].
intros j v Valid Link Value u Agree;split.
*apply(Values j v Valid Link Value u);intros b0 len x P;apply Agree;now left.
*apply(Values' j v Valid Link Value u);intros b0 len x P;apply Agree;now right.
Qed.
Lemma YhZk {F}(s:state 64 F)hp tab a b r t z y:YcW s hp tab a r z ->YcW s hp tab b t y ->YcW s hp tab(joined_parts a b)(YhZf r t)(YhZb z y).
Proof.
intros(H&N0&L&B&I&C)(_&_&_&B' &I' &C').
refine(conj H(conj N0(conj L(conj _(conj(YhZj s hp tab a b r t I I') (YhZg s hp a b r t z y C C')))))).
intros p n[A|A];[exact(B p n A)|exact(B' p n A)].
Qed.
End Qc9B.
Module Qc9C.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qc9A Qc9B QdO QB5 Qlq Qae QeX Qau.
Open Scope N_scope.
  Lemma YhZl {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X(extra:word 64->N->Prop):Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YlV X s dir packet) ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun _ ps rs zs=>forall p l,extra p l ->YcP ps rs zs p l) ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun h ps rs zs=>YlV X s dir packet h ps rs zs/\ forall p l,extra p l ->YcP ps rs zs p l).
Proof.
intros(T&hp&parts&records&zones&old&fresh&index&A&D&B&Y&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& ((Packet&Warm) & (origin&registry&regions&Inv&Ac&Private) &ix&Ix&Size&Rd&Prot) &IX) (_&h&b&t&y&_&_&_&H&Dir&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_&More) &_).
assert(h=hp)by(unfold Yn in A,H;rewrite A in H;now injection H);subst h.
pose proof(YhZk s hp dir parts b records t zones y D Dir)as Joint.
pose proof(YhZh parts b records t zones y)as Both.
assert(Ret:forall p l,YcP parts records zones p l ->YcP(joined_parts parts b)(YhZf records t)(YhZb zones y)p l).
{ intros p l P;apply Both;now left. }
split;[exact T|exists hp,(joined_parts parts b),(YhZf records t),(YhZb zones y),old,fresh,index].
do 18(split;[shelve|]);exact IX.
Unshelve. all:try assumption.
- intros r I p len S;apply Ret;exact(Sep r I p len S).
- intros p len S;apply Ret;exact(Safe p len S).
- destruct Floor as(L&M&N0);split;[exact L|split].
+intros ad[R _];exact(M ad R).
+intros ad k p l[R _] [(q&i&Z&U&V)_];pose proof(N0 ad k q i R Z);lia.
- destruct Regions as(Bs&Tr&Cell&Buf&Key);exact(conj(Ret _ _ Bs)(conj(Ret _ _ Tr)(conj(Ret _ _ Cell)(conj(Ret _ _ Buf)(Ret _ _ Key))))).
- split;[split;[exact(Ret _ _ Packet)|]|split;[split|]].
+destruct Warm as(M&warm&Rows&Peers);split;[exact(Ret _ _ M)|exists warm;split;[exact Rows|]].
intros r I;destruct(Peers r I)as(R&P);split;[exact R|intros p len S;exact(Ret _ _(P p len S))].
+exists origin,registry,regions;split;[exact Inv|split;[exact Ac|]].
intros p len Owned;destruct(Private p len Owned)as(Rec&Cat);split.
*intros ad[R _];exact(Rec ad R).
*intros q m(ad&k& [R _] & (u&i&Z&U&V) &_).
destruct(Cat u i(ex_intro _ ad(ex_intro _ k(conj R Z))));unfold YU;lia.
+exists ix;split;[exact Ix|split;[exact Size|split;[exact Rd|]]].
intros p l S;exact(Ret _ _(Prot p l S)).
+intros p l S;apply Both;right;exact(More p l S).
Qed.
End Qc9C.
Module Qc9D.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaD Qzj Qas Qb3 QB5 Qlq Qau Qat.
Open Scope N_scope.
Import alignment.
Import Parameters.
Import Qc9C QNk QeK QMP Qr3 QH0 QB0.
  Lemma YhZm {F}(b s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)X sources item len0 segs:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in Yjo b s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence len0 segs ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV X s dir packet) ->YPR s dir buf ->w2n buf+64<=w2n tx -> (forall p k,YdL msg item p k ->segs p k) -> (forall p k,segs p k ->w2n fence<=w2n p/\ w2n p+k<=w2n fence+len0) -> (forall p k,YdL msg item p k ->forall q l,Yc9 sources q l ->YU q l p k) ->Yh4Y s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item.
Proof.
intros owns(Slab&Runtime&_&Kai)Reg Span Hi Incl Inside Peer.
split.
- intros p k High;split.
+intros q l[I|(h&ix&Pt&Name&R&S)].
*exact(Peer p k High q l I).
*pose proof(proj2(Span h ix Pt Name R q l S)).
pose proof(proj1(Inside p k(Incl p k High))).
destruct Runtime as(_&_&_&_&_&_&_&_&TX&_).
left;lia.
+intros h ix Pt Name R q l S.
destruct(Kai h ix Pt R Name p k q l(or_introl(Incl p k High))S);[now right|now left].
- split.
+exact(YeA s bs tx msg fence first _ _ Runtime(fun p k H=>or_intror(Incl p k H))).
+apply(YhZl s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X _ Reg).
destruct Slab as(T&hp&parts&records&zones&old&fresh&index&A&B&C&D&E&F1&G&H&I&J&K&L&M&N1&O&P&Q& (Heat&Protect) &IX).
split;[exact T|exists hp,parts,records,zones,old,fresh,index];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact IX].
intros p k High;destruct(Inside p k(Incl p k High))as(Low&Upper).
exact(YenX _ _ _ _ _ _ _ Protect Low Upper).
Qed.
End Qc9D.
Module QMu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaD QqW Qzj Qas Qb3 QB5 Qlq Qat.
Open Scope N_scope.
Import alignment.
Import Parameters.
Import QNk QMP QB0.
Import Qc99 Qc9D Qbpj Qbq6 QzC.
Definition YOa {F}(mid s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources:=88<=w2n pl/\exists ws item,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws) /\ YhF s ws bs pl msg X item/\ Yh4Y s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item.
Lemma YhZn {F}(b s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)X sources item len0 segs ws seed:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in Yjo b s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence len0 segs ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV X s dir packet) ->YPR s dir buf ->w2n buf+64<=w2n tx -> (forall p k,YdL msg item p k ->segs p k) -> (forall p k,segs p k ->w2n fence<=w2n p/\ w2n p+k<=w2n fence+len0) ->YhZZ b bs pl msg sources ->88<=w2n pl ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord ws) ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->YhF b ws bs pl msg seed item ->(forall p l,seed p l ->X p l) ->memaddrs s=memaddrs b ->be s=be b ->Ymf b s tx(Yh2q pl bs) ->YOa s s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources.
Proof.
intros owns Src Reg Span Hi Incl Inside Peer Low W W' Data Ext Dom Byte(_&Keep).
split;[exact Low|exists ws,item;split;[exact W'|split]].
- pose proof Data as(_&_&_&_&_&_&_&InX).
refine(Yxv s ws bs pl msg(YdL msg item)X item _(fun p l J _=>Ext p l(InX p l J))).
refine(Yh2p b s ws bs pl msg _ item Low Dom Byte _(fun a A E=>Keep a(conj A E))(Yxv b ws bs pl msg seed _ item Data(fun p l J _=>J))).
intros p k a J;exact(proj1(proj2(proj2 Src))p k a(Incl p k J)).
- exact(YhZm b s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item len0 segs Src Reg Span Hi Incl Inside(Peer ws item seed W Data)).
Qed.
End QMu.
Module QsY.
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
Import QdO QeB QlO Qat Qa9.
Open Scope N_scope.
  Definition Yud {F}(s:state 64 F)hp tab(v:word 64):=forall ps rs zs,YcW s hp tab ps rs zs ->rs v.
Lemma YNb {F}(s:state 64 F)hp tab parts records zones:YcW s hp tab parts records zones ->YcW s hp tab parts(Yud s hp tab)zones.
Proof.
intros D;pose proof D as(H&N0&L&B&Index&Lists).
assert(Sub:forall v,Yud s hp tab v ->records v)by(intros v R;exact(R _ _ _ D)).
refine(conj H(conj N0(conj L(conj B(conj _ _))))).
- destruct Index as[E|(Live&ns&nx&Nodes&Next&Values)];[now left|right;split;[exact Live|]].
exists ns,nx;split;[exact Nodes|split;[exact Next|]].
intros i v Range Tag Val t Agree ps rs zs(_&_&_&_&Alt&_).
destruct Alt as[(ks&ms&ord&half&_&Header&_)|(_&ms&mx&M&X&Entries)].
+pose proof(proj2(Header 64(n2w 1) (or_intror(or_introl eq_refl))))as One.
rewrite(proj2 Next)in One;injection One as ->.
change(0<w2n i<1)in Range;lia.
+pose proof(proj2 M)as N;rewrite(proj2 Nodes)in N;injection N as<-.
pose proof(proj2 X)as P;rewrite(proj2 Next)in P;injection P as<-.
exact(Entries i v Range Tag Val s(fun _ _ _ _ _=>eq_refl)).
- destruct Lists as[A C D0 E G I];constructor.
+intros v R;exact(A v(Sub v R)).
+intros v R;exact(C v(Sub v R)).
+intros v k b len R;exact(D0 v k b len(Sub v R)).
+intros v q k b len R Q;exact(E v q k b len(Sub v R)(Sub q Q)).
+intros v q k j R Q;exact(G v q k j(Sub v R)(Sub q Q)).
+intros v k b len R;exact(I v k b len(Sub v R)).
Qed.
Lemma YHR {F}(s:state 64 F)hp tab a b t z y p n:YcW s hp tab b t y ->YeW s hp tab a(Yud s hp tab)z p n ->YeW s hp tab b t y p n.
Proof.
intros D[Piece|[(R&E)|(ad&k&R&Slot&E)]].
- exact(YxF s s hp hp tab b a t y D ltac:(intros;reflexivity)p n(or_introl Piece)).
- right;left;exact(conj(R _ _ _ D)E).
- right;right;exists ad,k;exact(conj(R _ _ _ D)(conj Slot E)).
Qed.
End QsY.
Module QxT.
Import Base Classical.
Import words.
Import finite_map.
Import panSem.
Import QlO QeB QdO Qat Qau Qa9 Qb5 QcF QcC.
Import QrT QCf Qgw QZ Qaa.
Open Scope N_scope.
  Definition YhZo {F}(s:state 64 F)(records:word 64->Prop)(region:word 64->N->Prop):=forall ad,records ad ->forall k,YNq s region ad(Yvu k)(YtM k).
Lemma YhZp {F}(s t:state 64 F)hp tab parts records zones area:YhZo s records area -> (forall b len,YeW s hp tab parts records zones b len ->forall a,YD b len a ->memory t a=memory s a) ->YhZo t records area.
Proof.
intros Lists Same;intros ad A k;destruct(Lists ad A k)as(l&d&n&cap&Slot&Words&Used&Cap&Width&Order&Before&Span&Head&Buf).
assert(Field:Yl t ad(Yvu k)=Word l).
{ unfold Yl;rewrite(Same ad 40(or_intror(or_introl(conj A eq_refl))));[exact Slot|unfold YD].
assert(O:Yvu k<=32)by(destruct k;cbn;lia);rewrite Yq by(pose proof(w2n_lt l);lia);lia. }
assert(Header:forall off,off<=16 ->Yl t l off=Yl s l off).
{ intros off O;unfold Yl;apply(Same l 24);[right;right;exists ad,k;auto|unfold YD;rewrite Yq by(pose proof(w2n_lt d);lia);lia]. }
exists l,d,n,cap;split;[exact Field|split;[unfold YeR;rewrite !Header by lia;exact Words|]].
exact(conj Used(conj Cap(conj Width(conj Order(conj Before(conj Span(conj Head Buf))))))).
Qed.
  Definition YhZq {F}(s:state 64 F)hp directory segments records zones(region:word 64->N->Prop) := (forall b len,YeW s hp directory segments records zones b len ->region b len) /\ (forall item,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo item)) ->YaB s hp item ->forall b len,YV item b len ->region b len) /\YhZo s records region.
Lemma YhZr {F}(s t:state 64 F)hp top directory segments more records zones region index:YcW s hp directory segments records zones ->YhZq s hp directory segments records zones region -> (forall b len,YeW s hp directory segments records zones b len ->forall a,YD b len a ->memory t a=memory s a) ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo index)) ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->YaB s hp index ->YaB t top index ->YhZq t top directory more records zones region.
Proof.
intros Dir(Directory&Index&Lists)Keep Global Same Old New;split.
- intros b len Piece;apply Directory.
exact(YxF s t hp top directory segments more records zones Dir Keep b len Piece).
- split;[|exact(YhZp s t hp directory segments records zones region Lists Keep)].
intros item Name Ready b len Piece.
assert(At:Yo item=Yo index).
{ rewrite Same,Global in Name;now injection Name. }
pose proof(Yba t top top item index(YaQ t top item Ready)(YaQ t top index New)At)as ->.
exact(Index index Global Old b len Piece).
Qed.
Import Qe2 Qgq QeH QdO Qkv Qas Qab Ql7 QWe.
Definition YpG {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor region:=let builder:=BuilderKeyBuffer buf in exists hp segments records zones,YcW s hp directory segments records zones/\ Ymp s hp bs pl rows n bo arr tx log builder segments records zones/\ Yrl s bs pl rows n bo arr tx log builder buf segments records zones/\ YxE directory records zones floor/\floor<=w2n hp/\ YU5 segments records zones bs tx buf cell/\ YhZq s hp directory segments records zones region.
Lemma YhZs {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor region:YpG s bs pl rows n bo arr tx log buf cell directory floor region ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros(hp&segments&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&_).
exists hp,segments,records,zones;exact(conj Dir(conj Snap(conj Ix(conj Floor(conj Bound Regions))))).
Qed.
Lemma Y0X {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor region:Yj t=Yj s ->YpG s bs pl rows n bo arr tx log buf cell directory floor region ->YpG t bs pl rows n bo arr tx log buf cell directory floor region.
Proof.
intros Same(hp&segments&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&Reads).
exists hp,segments,records,zones;split.
- exact(YuX s t hp directory segments records zones Same Dir).
- split.
+change(Ymp(Yj t)hp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)segments records zones).
now rewrite Same.
+split.
*exact(YeC2 s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf segments records zones Same Ix).
*split;[exact Floor|split;[exact Bound|split;[exact Regions|]]].
change(YhZq(Yj t)hp directory segments records zones region).
now rewrite Same.
Qed.
End QxT.
Module Qc9E.
Import Ql7.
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
Import QdO Qld QeB QlO QQ Qau Qat Qae Qa9 QsY QxT Qab.
Open Scope N_scope.
  Definition YhZt {F}(s:state 64 F)tab area:=exists hp ps rs zs,YcW s hp tab ps rs zs/\YhZo s rs area.
Definition Y69 {F}(s t:state 64 F)tab:=forall area,YhZt s tab area ->YhZt t tab area.
Lemma YhZu {F}(s t:state 64 F)tab:Yj t=Yj s ->Y69 s t tab.
Proof.
intros E area(hp&ps&rs&zs&Dir&R).
exists hp,ps,rs,zs;split;[exact(YuX s t hp tab ps rs zs E Dir)|].
change(YhZo(Yj t)rs area);now rewrite E.
Qed.
Lemma YhZv {F}(s t:state 64 F)hp top tab ps rs zs:YcW s hp tab ps rs zs ->mapped s ->memaddrs t=memaddrs s ->be t=be s ->Yn t top ->w2n hp<=w2n top ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") -> (forall p n,YeW s hp tab ps rs zs p n ->forall x,YD p n x ->memory t x=memory s x) ->Y69 s t tab.
Proof.
intros Dir M Dom Byte Ptr Grow Name Same area(h&a&r&z&D&Lists).
pose proof(proj1 D)as H;unfold Yn in H;rewrite(proj1 Dir)in H;injection H as<-.
set(required:=Yud s hp tab).
assert(Keep:forall p n,YeW s hp tab ps required zs p n ->forall x,YD p n x ->memory t x=memory s x).
{ intros p n P;exact(Same p n(YHR s hp tab ps ps rs zs zs p n Dir P)). }
exists top,ps,required,zs;split.
- exact(YqC s t hp top tab ps ps required zs(YNb s hp tab ps rs zs Dir)M Dom Byte Ptr Grow(or_introl eq_refl)Name Keep).
- refine(YhZp s t hp tab ps required zs area _ Keep).
intros ad A k;exact(Lists ad(A _ _ _ D)k).
Qed.
End Qc9E.
Module Qc9F.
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
Import QDG QhP Qat Qa9 Qau Qae Qc2 QbO Qa0 Qdq QbE QaT Qbm QZ QQ QG QJ Qaf Qab Qac QU QT QpZ.
Open Scope N_scope.
Import Qkv QdO QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import Qawt QJq QlO QqA Qe2 QBC QaR QaJ QaD QLc Qb3 Qaws Qawu Qawn QVv QUI.
Import Qc9E Qab.
Theorem YhZw {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br tr dst src ret:let regular:=YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped initial ->reached QG.entry_call initial union_body s ->Y7 s bs tx msg fence first owns ->YAv s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet) ->List.In br(block_rows++[YaL]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->Yl s bs(record_offset br)=Word dst ->Yl s tx(record_offset tr)=Word src ->Ya s(strlit "dst")dst ->Ya s(strlit "src")src ->evaluate(union_body,s)=(Some(panSem.Return ret),t) ->Y69 s t directory.
Proof.
intros regular owns M At(h&os&fs&warm&Ptr&Al&Limit&BsFit&TxFit&MF&Fst&Top&Bs&Ts&Bl&Tr&Warm&Gr&ND&Bounds) (hp&parts&records&zones&old&fresh&index&H&Dir&Block&Tx&Group&Strong&SX&IndexName&IndexWidth&IndexOrder&IndexReady&IndexApart&IndexBuf&IndexCatalog&Floor&Bound&Regions&DirGap&IndexGap)Bin Tin Sizes D S Dst Src Run.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(OS:old=os).
{ apply(Yif s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(Yif s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>regular b len \/YV index b len).
assert(WithIndex:Ydn s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy&Apart);split;[exact Rdy|intros b len p bytes[O|Ix]Part].
- exact(Apart b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YU in*;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[O|Part];[exact(Bounds b len(or_introl(or_introl O)))|].
destruct IndexReady as(L&W&Wide&Live);exact(Yh1 _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Ybv s bs _ _ br Block Bin)as(pre&item&post&OldEq& ((_&Dptr) &Dsize&_)).
destruct(Ybv s tx _ _ tr Tx Tin)as(before&other&after&FreshEq& ((_&Sptr) &Ssize&_)).
rewrite D in Dptr;injection Dptr as Di;rewrite S in Sptr;injection Sptr as Si.
set(peers:=pre++(post++fresh)).
assert(ListEq:old++fresh=pre++item::(post++fresh))by(rewrite OldEq,<-app_assoc;reflexivity).
assert(Peer:List.In other peers)by(unfold peers;apply in_or_app;right;apply in_or_app;right;rewrite FreshEq;apply in_elt).
assert(Item:List.In item old)by(rewrite OldEq;apply in_elt).
pose proof(Strong item(in_or_app _ _ _(or_introl Item))(or_introl Item))as Rdy.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yo item<>Yo q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yo pre)(map Yo(post++fresh))(Yo item)Unique);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members pre(post++fresh)item r))as Incl.
destruct(YeGU initial s t hp extended item peers other directory parts records zones ret M At ltac:(congruence)ltac:(congruence)Peer ltac:(congruence)Ne ExtBounds Dir Al Limit Rdy(YDc s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)as(top&arrays&P&Align&Span&FinalDir&Growth&New&GrNew&SepNew&ReadCells&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(YhZv s t hp top directory parts records zones Dir(path_mapped _ _ _ _ M At)Dom Byte P(proj1 Span) (eq_trans(proj1(proj2 FinalDir))(eq_sym(proj1(proj2 Dir)))) (fun p n J x C=>ReadCells p n x J C)).
Qed.
Theorem YhZx {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop off:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Inv:=YOQ bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)in mapped initial ->reached QG.entry_call initial(YNB off)s ->List.In off[24;8;40;16;48] ->Inv s ->evaluate(YNB off,s)=(None,t) ->Y69 s t dir.
Proof.
intros owns Inv M At Off Init Run.
destruct Init as[Groups Catalog].
pose proof Groups as(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds).
destruct(YeGX off Off)as(br&tr&Br&Tr&Bo&To&Width).
assert(Brow:List.In br(block_rows++[YaL]))by(apply in_or_app;auto).
destruct(Ybv s bs _ _ br Block Brow)as(pre&target&post&_& (DS&_)).
destruct(Ybv s tx _ _ tr Tx Tr)as(pre1&source&post1&_& (SS&_)).
rewrite Bo in DS;rewrite To in SS.
destruct(YcQW s t off bs tx(Yo source)(Yo target)(YN _ _(proj1 M)_ _ At)Bs Ts DS SS Run)as(en&end_&val&Edge&Dst&Src&Entry&Body&Exit).
pose proof(Y7J s en bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet _ Entry(conj Groups Catalog))as[Ge Ce].
assert(De:Yl en bs(record_offset br)=Word(Yo target))by(change(Yl(Yj en)bs(record_offset br)=Word(Yo target));rewrite Entry,Bo;exact(proj2 DS)).
assert(Se:Yl en tx(record_offset tr)=Word(Yo source))by(change(Yl(Yj en)tx(record_offset tr)=Word(Yo source));rewrite Entry,To;exact(proj2 SS)).
pose proof(reached_child _ _ _ _ _ _ At Edge)as Site.
intros area R.
apply(YhZu end_ t dir Exit area).
exact(YhZw initial en end_ bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr _ _ val M Site Ge Ce Brow Tr Width De Se Dst Src Body area(YhZu s en dir Entry area R)).
Qed.
End Qc9F.
Module Qc9G.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qc9A QdO QeB QlO Qld Qau QQ Qae.
Open Scope N_scope.
  Lemma YhZy {F}(s:state 64 F)hp tab a b r t z y p n:YcW s hp tab b t y ->YeW s hp tab(joined_parts a b) (YhZf r t) (YhZb z y)p n ->YeW s hp tab b t y p n.
Proof.
intros D[Piece|[([_ R] &E)|(ad&k& [_ R] &Slot&E)]].
- exact(YxF s s hp hp tab b(joined_parts a b)t y D ltac:(intros;reflexivity)p n(or_introl Piece)).
- right;left;exact(conj R E).
- right;right;exists ad,k;auto.
Qed.
Definition YhZz {F}(s:state 64 F)tab limit:=exists hp parts records zones,YcW s hp tab parts records zones/\ forall p n,YeW s hp tab parts records zones p n ->w2n p+n<=limit.
Lemma Yha0 {F}(s:state 64 F)hp tab parts records zones:YcW s hp tab parts records zones ->YhZz s tab(w2n hp).
Proof.
intro Dir;exists hp,parts,records,zones;split;[exact Dir|].
intros p n P;exact(proj2(proj2(Yon s hp tab parts records zones Dir p n P))).
Qed.
Lemma Yha1 {F}(s t:state 64 F)hp top tab limit:mapped s ->Yn s hp ->Yn t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") -> (forall p n x,88<=w2n p ->24<=n ->w2n p+n<=limit ->YD p n x ->memory t x=memory s x) ->YhZz s tab limit ->YhZz t tab limit.
Proof.
intros M H Stop Grow Dom Byte Key Keep(h&a&r&z&D&Low).
assert(h=hp)by(destruct D as(P&_);unfold Yn in H,P;rewrite H in P;now injection P);subst h.
assert(Read:forall p n,YeW s hp tab a r z p n ->forall x,YD p n x ->memory t x=memory s x).
{ intros p n P x X;destruct(Yon s hp tab a r z D p n P)as(L&N&_).
exact(Keep p n x L N(Low p n P)X). }
exists top,a,r,z;split.
- exact(YqC s t hp top tab a a r z D M Dom Byte Stop Grow(or_introl eq_refl)Key Read).
- intros p n P;exact(Low p n(YxF s t hp top tab a a r z D Read p n P)).
Qed.
End Qc9G.
Module Qc9H.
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
Import Qe2 Qat Qbi QbO Qa0 QeX Qc2 Qau QfS Qae QaJ QaT Qa9 QQ QT QJ QZ QaQ Qb5 Qld QeB Qbh QiN QdO Qbm QbE Qdq QeH Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT Qaa QiN QQ QbO Qab QJ QaJ Qau Qae.
Open Scope N_scope.
Import Qbh Qbi Qbm QbE Qdq Qa0 Qa9 Qmu QlO QLc Qc4G Qc9G Qc9A Qc9B QeX.
Theorem Yha2 {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor hp packet bytes limit:YhZz s dir limit ->mapped s ->Yn s hp ->w2n bs+80<=w2n hp ->w2n tx+72<=w2n hp ->YAv s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->exists parts records zones old fresh index,let members:=old++fresh in let reg:=YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in YcW s hp dir parts records zones/\ (forall p n,YeW s hp dir parts records zones p n ->w2n p+n<=limit) /\ List.Forall2(YaU s bs)(block_rows++[YaL])old/\List.Forall2(YaU s tx)tx_rows fresh/\ Ydn s hp reg members/\FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo index)) /\YaB s hp index/\ forall(t:state 64 F)top,Yn t top ->w2n hp<=w2n top ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->memaddrs t=memaddrs s ->be t=be s -> (forall b len a,YhSY s hp bs tx dir parts records zones members index b len ->YD b len a ->memory t a=memory s a) ->YAv t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros(h2&b&t0&y&D2&Low2)M Ptr Before TxEnd(h&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&DirAway&IndexAway).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
assert(h2=hp)by(destruct D2 as(A2&_);unfold Yn in A2;rewrite Ptr in A2;now injection A2);subst h2.
assert(Joined:exists parts records zones,YcW s hp dir parts records zones/\ (forall p n,YeW s hp dir parts records zones p n ->w2n p+n<=limit) /\ (forall r,List.In r(old++fresh) ->YvK parts records zones r) /\ YvK parts records zones index/\YxE dir records zones floor/\ YU5 parts records zones bs tx buf cell/\ (forall p n,YeW s hp dir parts records zones p n ->YU p n packet bytes)).
{ pose proof(YhZh parts b records t0 zones y)as Both.
assert(Ret:forall p l,YcP parts records zones p l ->YcP(joined_parts parts b)(YhZf records t0)(YhZb zones y)p l).
{ intros p l P;apply Both;now left. }
exists(joined_parts parts b),(YhZf records t0),(YhZb zones y).
split;[exact(YhZk s hp dir parts b records t0 zones y Dir D2)|].
split;[intros p n0 P;exact(Low2 p n0(YhZy s hp dir parts b records t0 zones y p n0 D2 P))|].
split;[intros r I p len S;apply Ret;exact(Sep r I p len S)|].
split;[intros p len S;apply Ret;exact(Safe p len S)|].
split.
- destruct Floor as(L&M0&N0);split;[exact L|split].
+intros ad[R _];exact(M0 ad R).
+intros ad k p l[R _] [(q&i&Z&U&V)_];pose proof(N0 ad k q i R Z);lia.
- split.
+destruct Regions as(Bs&Tr&Cell&Buf&Key);exact(conj(Ret _ _ Bs)(conj(Ret _ _ Tr)(conj(Ret _ _ Cell)(conj(Ret _ _ Buf)(Ret _ _ Key))))).
+intros p n0 P;apply DirAway.
destruct P as[Piece|[([R _] &E)|(ad&k& [R _] &Slot&E)]].
*exact(YxF s s hp hp dir parts(joined_parts parts b)records zones Dir ltac:(intros;reflexivity)p n0(or_introl Piece)).
*right;left;exact(conj R E).
*right;right;exists ad,k;auto. }
clear Dir D2 Low2 Sep Safe Floor Regions DirAway parts records zones b t0 y.
destruct Joined as(parts&records&zones&Dir&Ceiling&Sep&Safe&Floor&Regions&DirAway).
set(reg:=YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in*.
exists parts,records,zones,old,fresh,index;cbn zeta;split;[exact Dir|split;[exact Ceiling|]]. refine((conj B(conj T(conj Group(conj Name(conj Ready _)))))).
intros t top Stop Grow Accounts K Dom Byte Write.
assert(BsRead:forall a,YD bs 80 a ->memory t a=memory s a)by(intros;apply(Write bs 80);[left;auto|assumption]).
assert(TxRead:forall a,YD tx 72 a ->memory t a=memory s a)by(intros;apply(Write tx 72);[right;left;auto|assumption]).
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,YV r b len ->YD b len a ->memory t a=memory s a)by(intros r I b len a Seg W;apply(Write b len);[right;right;left;exists r;auto|exact W]).
assert(Parts:forall b len,YeW s hp dir parts records zones b len ->forall a,YD b len a ->memory t a=memory s a)by(intros b len Part a W;apply(Write b len);[right;right;right;left;exact Part|exact W]).
assert(Ix:YaB t top index).
{ destruct Ready as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg Wd;apply(Write b len);[right;right;right;right;exact Seg|exact Wd]. }
pose proof(YqC s t hp top dir parts parts records zones Dir M Dom Byte Stop Grow(or_introl eq_refl)Accounts Parts)as Dt.
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split;[exact Dt|]].
split.
+apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|exact BsRead]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity].
+split.
*apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|exact TxRead]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
*split;[exact(YlZ s t hp top reg _ Group Grow Dom Byte(fun r b len a I=>RowWords r I b len a))|split].
-- intros r I Case;assert(Pre:List.In r old \/exists i,List.In i[8;24;40;56] /\Yl s tx i=Word(Yo r)).
{ destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yl in*;rewrite<-Slot;symmetry;apply TxRead;unfold YD;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r I Pre)as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte);exact(RowWords r I).
-- split;[exact Sep|split;[now rewrite K|split;[exact Width|split;[exact Start|split;[exact Ix|split;[exact Apart|split;[exact Scratch|split;[exact Safe|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]]]]]]].
split;[intros b len Q;apply DirAway;exact(YxF s t hp top dir parts parts records zones Dir Parts b len Q)|exact IndexAway].
Qed.
End Qc9H.
Module Qc9I.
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
Import Qat Qbi QbO Qa0 Qau QfS Qae QaJ QaD QaT Qa9 QQ QT QJ QZ QaQ Qb5 QeB Qbh QiN QdO Qbm Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaD QZ QT Qaa QiN QQ QbO Qab QJ QaJ Qau Qae Qad.
Open Scope N_scope.
Import Qbi Qbm Qa0 Qa9 QlO QWs Qc4J Qawn QqA Qbh Qb3 QfA Qc4K Qc9G Qc9H.
Theorem Yha3 {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop dst src limit:let bytes:=w2n stop-w2n packet in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Inv:=YOQ bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in YhZz s dir limit ->mapped s ->Inv s ->YhSc s bs tx dst src ->exists hp old fresh warm parts records zones ix,let members:=(old++fresh)++warm in let reads:=YhSf s hp owns members dir parts records zones ix in Yn s hp/\aligned 3 hp/\w2n hp<=w2n Yy/\YcW s hp dir parts records zones/\ (forall p n,YeW s hp dir parts records zones p n ->w2n p+n<=limit) /\ List.Forall2(YaU s bs)(block_rows++[YaL])old/\List.Forall2(YaU s tx)tx_rows fresh/\ List.Forall2(YaU s msg)message_access_rows warm/\Ydn s hp owns members/\ FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ix)) /\YaB s hp ix/\ (forall b len,reads b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) /\ forall(t:state 64 F)top,Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->(forall b len a,reads b len ->YD b len a ->memory t a=memory s a) -> (Inv t/\YhSc t bs tx dst src) /\forall a,Yf6 pl bo a ->memory t a=memory s a.
Proof.
intros bytes owns Inv LowDir Map[G C] (Ds&Ss).
pose proof G as(hp&os&fs&ws&H&A&Fit&BL&TL&MF&Fst&Limit&Bs&Ts&Bl&Tr&W&Gr&ND&Bounds).
destruct(YBr s bs tx msg fence first hp owns G H)as(old&fresh&warm&B&T&Warm&RG&Runtime).
destruct(Yha2 s bs pl rows n bo arr tx log buf cell dir floor hp packet bytes limit LowDir Map H ltac:(lia)ltac:(lia)C)as(parts&records&zones&os' &fs' &ix&Dir&Low&CB&CT&CG&Name&Ready&Catalog).
assert(O:os'=old).
{ apply(Yif s hp hp bs _ _ _ CB B);intros q I;[apply(proj1(proj1 CG q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 RG q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fs'=fresh).
{ apply(Yif s hp hp tx _ _ _ CT T);intros q I;[apply(proj1(proj1 CG q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 RG q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os' fs';exists hp,old,fresh,warm,parts,records,zones,ix;cbn zeta.
refine(conj H(conj A(conj Fit(conj Dir(conj Low(conj B(conj T(conj Warm(conj RG(conj Name(conj Ready(conj _ _)))))))))))).
- intros b len[[Owned|(r&I&Seg)]|[Piece|Ix]].
+exact(Bounds b len Owned).
+destruct(proj1(proj1 RG r I))as(Base&Width&Wide&Live);exact(YcE s hp _ _ _ _ Live Base Wide b len Seg).
+exact(Yon s hp dir parts records zones Dir b len Piece).
+destruct Ready as(Base&Width&Wide&Live);exact(Yh1 _ _ _ _ _ _ Live Base Wide b len Ix).
- intros t top P Al Span Globals Dom Byte Keep.
assert(Out:forall b len a,owns b len ->YD b len a ->memory t a=memory s a)by(intros b len a O Wd;exact(Keep b len a(or_introl(or_introl O))Wd)).
assert(BO:owns bs 80)by(left;left;left;left;auto).
assert(TO:owns tx 72)by(left;left;right;auto).
assert(Next:Inv t).
{ split.
- apply(Runtime t top P Al Span(Globals _ ltac:(cbn;tauto))(Globals(strlit "ts")ltac:(cbn;tauto))Dom Byte).
intros a[B0|[T0|[M0|(r&b&len&I&Seg&Wd)]]].
+exact(Out bs 80 a BO B0).
+exact(Out tx 72 a TO T0).
+apply(Out fence(w2n first-w2n fence)a);[left;right;auto|unfold YD in*;lia].
+exact(Keep b len a(or_introl(or_intror(ex_intro _ r(conj I Seg))))Wd).
- apply(Catalog t top P(proj1 Span)(Globals(strlit "bal_accounts")ltac:(cbn;tauto))(Globals(Yag false)ltac:(cbn;tauto))Dom Byte).
intros b len a[(-> & ->)|[(-> & ->)|[(r&I&Seg)|[Piece|Ix]]]]Wd.
+exact(Out bs 80 a BO Wd).
+exact(Out tx 72 a TO Wd).
+exact(Keep b len a(or_introl(or_intror(ex_intro _ r(conj(in_or_app _ _ _(or_introl I))Seg))))Wd).
+exact(Keep b len a(or_intror(or_introl Piece))Wd).
+exact(Keep b len a(or_intror(or_intror Ix))Wd). }
split;[split;[exact Next|split;unfold Yl;[rewrite(Out bs 80 _ BO);[exact Ds|]|rewrite(Out tx 72 _ TO);[exact Ss|]];unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]|].
assert(PO:YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx pl 64)by(right;left;auto).
assert(BB:YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx bo 72)by(right;right;right;left;left;right;left;auto).
pose proof(Bounds pl 64(or_introl(or_introl(or_introl PO))));pose proof(Bounds bo 72(or_introl(or_introl(or_introl BB)))).
intros a Field;apply(YeFY s t bs pl rows n log bo arr(BuilderKeyBuffer buf)tx);[pose proof(w2n_lt hp);lia|pose proof(w2n_lt hp);lia| |exact Field].
intros b len x R Wd;exact(Out b len x(or_introl(or_introl(or_introl R)))Wd).
Qed.
End Qc9I.
Module Qc9J.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qat Qek QoC QmI Qa9 Qau QQ QG QJ Qaf QY Qab Qac QU Qad Qae QT.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qawr QaJ QEH Q2U QacR QayT.
Section Older.
Context {F:Type}(initial start:state 64 F)(hp:word 64)(owns:word 64->N->Prop)(dst:table_instance)(rows:list table_instance)(src:table_instance).
Hypothesis M:mapped initial.
Hypothesis Root:reached QG.entry_call initial union_body start.
Hypothesis Src:Ya start(strlit "src")(Yo src).
Hypothesis Dst:Ya start(strlit "dst")(Yo dst).
Hypothesis Peer:List.In src rows.
Hypothesis Width:Yaw src=Yaw dst.
Hypothesis Unique:forall q,List.In q rows ->Yo dst<>Yo q.
Hypothesis Bounds:forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp.
  Definition Yha4(s:state 64 F):=YeGP start hp owns dst rows s/\ forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n(Yo dst) ->YD b len x ->memory s x=memory start x.
Lemma Yha5 s t rv:reached union_body start setter s ->evaluate(setter,s)=(Some(panSem.Return rv),t) ->Yha4(Yj s) ->Yha4(Yj t).
Proof.
intros At Run(Inv&Same);split.
- exact(YeGQ initial start hp owns dst rows src M Root Src Dst Peer Width Unique Bounds s t rv At Run Inv).
- destruct Inv as(h&a&H&A& (Low&Hi) &Origin&Strong&Group&Keep).
apply(YWk(Yj s)s h owns _ eq_refl)in Group.
pose proof(proj1(proj1 Group src(or_intror Peer)))as Ready.
pose proof(YeGO s h src Ready s eq_refl ltac:(reflexivity))as Rows.
destruct(Yblg initial start s(Yo src)(Yo dst)_(proj1 M)Root Src Dst At Rows)as(key&value&T&K&V&Fit&Query).
intros b len x B L End Cell.
set(r:=Yd7 dst a)in*.
change(YaB s h r)in Strong.
pose proof Strong as(Base&_&Str&Cont).
pose proof(Yh1 _ _ _ _ _ _ Cont Base Str(Yo r)88(or_introl(conj eq_refl eq_refl)))as(_&_&Limit).
change(w2n b+len<=w2n(Yo r))in End.
transitivity(memory s x);[|exact(Same b len x B L End Cell)].
refine(Yd7N s t h r key value rv b len Strong(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root At))H Hi T K V B L ltac:(lia)_ Run x Cell).
intros c n Seg;left;exact(N.le_trans _ _ _ End(ready_segments_above s h r Strong c n Seg)).
Qed.
Theorem Yha6 t rv:Yn start hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YaB start hp dst ->Ydn start hp owns(dst::rows) ->evaluate(union_body,start)=(Some(panSem.Return rv),t) ->forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n(Yo dst) ->YD b len x ->memory t x=memory start x.
Proof.
intros H A Hi Strong G Run.
assert(Seed:Yha4(Yj start)).
{ split;[|intros;reflexivity].
exists hp,(table_arrays_at dst);split;[exact H|split;[exact A|split;[lia|split;[left;destruct dst;reflexivity|split;[destruct dst;exact Strong|split;[|intros;reflexivity]]]]]].
destruct dst;exact(YWk start(Yj start)hp owns _ eq_refl G). }
exact(proj2(YblH start Yha4(YN _ _(proj1 M)_ _ Root)Yha5 t rv Run Seed)).
Qed.
End Older.
End Qc9J.
Module Qc9K.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qat Qek QoC QmI Qa9 Qau QQ QG QJ Qab QU Qae QT.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QaJ QEH Qwm QO7.
Import Classical.
Import panProps.
Import Qc9J.
Theorem Yha7 {F}(initial s en fin t:state 64 F)hp owns bs ts arr old o1 dst o2 src rv:mapped initial ->reached QG.entry_call initial union_body en ->Yj en=Yj s ->Yj t=Yj fin ->Ya en(strlit "src")(Yo src) ->Ya en(strlit "dst")(Yo dst) ->List.In src(old++o1++o2) ->Yaw src=Yaw dst ->YaB s hp dst ->Yh7 s hp owns bs ts arr old(o1++dst::o2) ->evaluate(union_body,en)=(Some(panSem.Return rv),fin) ->forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n(Yo dst) ->YD b len x ->memory t x=memory s x.
Proof.
intros M Root Fen Ft Src Dst Peer Width ReadyD(H&Ah&Hi&Bs&Ts&Bind&TxB&ReadyOld&Grp&ND&Gap&Bounds&KL&KR&Top&OB&OT)Eu.
set(rows:=old++o1++o2).
assert(InEq:forall x,List.In x(old++o1++dst::o2) <->List.In x(dst::rows)).
{ intros x;unfold rows;rewrite !List.in_app_iff;cbn[List.In];rewrite !List.in_app_iff;tauto. }
assert(Hen:Yn en hp)by(change(Yn(Yj en)hp);rewrite Fen;exact H).
assert(ReadyDst:YaB en hp dst)by(change(YaB(Yj en)hp dst);rewrite Fen;exact ReadyD).
assert(GrpE:Ydn en hp owns(dst::rows)).
{ apply(YWk s en hp owns _ Fen);exact(YeXR s hp owns _ _ InEq Grp). }
assert(Unique:forall q,List.In q rows ->Yo dst<>Yo q).
{ intros q I E.
rewrite List.app_assoc,List.map_app in ND;cbn[List.app List.map]in ND.
apply List.NoDup_remove_2 in ND;apply ND.
rewrite E,<-List.map_app;apply List.in_map;unfold rows in I;rewrite List.app_assoc in I;exact I. }
intros b len x B L End Cell.
change(memory(Yj t)x=memory(Yj s)x);rewrite Ft,<-Fen.
exact(Yha6 initial en hp owns dst rows src M Root Src Dst Peer Width Unique Bounds fin rv Hen Ah Hi ReadyDst GrpE Eu b len x B L End Cell).
Qed.
End Qc9K.
Module Qc9L.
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
Open Scope N_scope.
Import alignment.
Import Qat Qbi Qa0 QfS Qae QaJ QaD QaT Qa9 QU QQ QT Qaf QJ QaQ Qb5 QiN QdO Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaD QT QU QiN QQ Qac Qab QJ QaJ Qae.
Open Scope N_scope.
Import Qbi Qa0 Qa9 QlO Qc4J Qawn QqA Qb3 QfA Qc9G Qag QJq Qawp QGd.
Local Abbreviation body:=(Yh guestFn_htab_union_into).
Import Qc9I Qc9K Qwm Qb9b.
Definition Yha8 {F}(s:state 64 F)tx msg(owns:word 64->N->Prop)limit:= (forall b len,owns b len ->w2n b+len<=limit) /\ (forall hp fresh warm,List.Forall2(YaU s tx)tx_rows fresh ->List.Forall2(YaU s msg)message_access_rows warm -> (forall r,List.In r(fresh++warm) ->Ybl s hp r) ->forall r,List.In r(fresh++warm) ->forall b len,YV r b len ->w2n b+len<=limit) /\ (forall hp ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ix)) ->YaB s hp ix ->forall b len,YV ix b len ->w2n b+len<=limit).
Theorem Yha9 {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit hp regions old o1 dst o2 src rv:let bytes:=w2n stop-w2n packet in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Inv:=YOQ bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in mapped initial ->reached QG.entry_call initial body s ->Ya s(strlit "src")(Yo src) ->Ya s(strlit "dst")(Yo dst) ->List.In src(old++o1++o2) ->Yaw src=Yaw dst ->YaB s hp dst ->Yh7 s hp regions bs tx arr old(o1++dst::o2) ->evaluate(body,s)=(Some(panSem.Return rv),t) ->limit<=w2n(Yo dst) ->Yha8 s tx msg owns limit ->YhZz s dir limit ->Inv s ->YhSc s bs tx bw ow -> (Inv t/\YhSc t bs tx bw ow) /\forall a,Yf6 pl bo a ->memory t a=memory s a.
Proof.
intros bytes owns Inv M At S D Peer Width Ready Top Run Age(Own&Side&Index)OldDir Live Cells.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Yha3 s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit OldDir Ms Live Cells)as(h&os&fs&ws&parts&records&zones&ix&H&A&Fit&Dir&Low&B&T&W&Group&Name&Ix&Bounds&Restore).
pose proof Top as(Ptr&_&_&_&_&Bind&_&_&G&_).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite Ptr in H;now injection H);subst h.
assert(os=old).
{ apply(Yif s hp hp bs _ _ _ B Bind);intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- exact(proj1(proj1 G q(in_or_app _ _ _(or_introl I)))). }
subst os.
assert(R:forall r,List.In r(fs++ws) ->Ybl s hp r).
{ intros r I;refine(proj1(proj1 Group r _));rewrite<-List.app_assoc;apply in_or_app;right;exact I. }
pose proof(Yha7 initial s s t t hp regions bs tx arr old o1 dst o2 src rv M At eq_refl eq_refl S D Peer Width Ready Top Run)as Older.
destruct(Yf35 initial s s t t hp regions bs tx arr old o1 dst o2 src rv M At eq_refl eq_refl S D Peer Width Ready Top Run)as(top&a&Grow& (P&Al&Max&_) &_&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Restore t top P Al(conj Grow Max)_ Dom Byte _).
- intros k InK;pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct InK as[<-|[<-|[<-|[<-|[]]]]].
+exact(YeGJ s t rv C Run _(or_introl eq_refl)).
+exact(YeGJ s t rv C Run _(or_intror(or_introl eq_refl))).
+exact(Yao _ _(proj1 union_preserves_directory_name)(body,s)C(proj2 union_preserves_directory_name)_ _ Run).
+exact(Yao _ _(proj1 union_preserves_builder_index)(body,s)C(proj2 union_preserves_builder_index)_ _ Run).
- intros b len x Read Cell.
destruct(Bounds b len Read)as(L&Size&_).
destruct Read as[[O|(r&I&Seg)]|[Piece|Seg]].
+exact(Older b len x L Size(N.le_trans _ _ _(Own b len O)Age)Cell).
+rewrite<-List.app_assoc in I;apply in_app_or in I as[I|I].
*exact(Keep b len x(or_intror(ex_intro _ r(conj(in_or_app _ _ _(or_introl I))Seg)))Cell).
*exact(Older b len x L Size(N.le_trans _ _ _(Side hp fs ws T W R r I b len Seg)Age)Cell).
+exact(Older b len x L Size(N.le_trans _ _ _(Low b len Piece)Age)Cell).
+exact(Older b len x L Size(N.le_trans _ _ _(Index hp ix Name Ix b len Seg)Age)Cell).
Qed.
End Qc9L.
Module Qc9M.
Import Base Classical.
Import words.
Import finite_map.
Import panSem.
Import Qbq3 QZv Qc9L Qa9 Qau Qat Qb5 Qae.
Open Scope N_scope.
Lemma YhaA {F}(s t:state 64 F)hp top ix:Yn s hp ->Yn t top ->w2n hp<=w2n top ->YaB s hp ix ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ix)) ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) -> (forall b len a,YV ix b len ->YD b len a ->memory t a=memory s a) ->YOA s t.
Proof.
intros H P Grow Ready Name Dom Byte Key Keep.
refine(Yh2k s t hp top ix H Ready Name P _(eq_trans Key Name)).
destruct Ready as(Base&Width&Wide&Live).
exact(conj Base(conj Width(conj Wide(Ygu s t hp top _ _ _(table_lanes ix)_ Live Grow Width eq_refl Dom Byte Keep)))).
Qed.
Lemma YhaB {F}(s t:state 64 F)tx msg owns limit hp top ix:Yn s hp ->Yn t top ->w2n hp<=w2n top ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ix)) ->YaB s hp ix ->Yha8 s tx msg owns limit ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) -> (forall p n x,88<=w2n p ->24<=n ->w2n p+n<=limit ->YD p n x ->memory t x=memory s x) ->YOA s t.
Proof.
intros H P Grow Name Ready(_&_&Index)Dom Byte Key Keep.
refine(YhaA s t hp top ix H P Grow Ready Name Dom Byte Key _).
intros b n x B;pose proof Ready as(Base&_&Wide&Live).
destruct(Yh1 _ _ _ _ _ _ Live Base Wide b n B)as(L&Size&_).
exact(Keep b n x L Size(Index hp ix Name Ready b n B)).
Qed.
End Qc9M.
Module Qc9N.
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
Import QDG QhP Qat Qa9 Qau Qae Qc2 QbO Qa0 Qdq QbE QaT Qbm QZ QQ QG QJ Qaf Qab QU QT Qag QpZ.
Open Scope N_scope.
Import Qkv QdO QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import Qawt QJq QlO QqA Qe2 QBC QaR QaJ QaD QLc Qb3 Qaws Qawu Qawn QVv QUI.
Import Qab Qc9M QZv Qag.
Theorem YhaC {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br tr dst src ret:let regular:=YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped initial ->reached QG.entry_call initial union_body s ->Y7 s bs tx msg fence first owns ->YAv s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet) ->List.In br(block_rows++[YaL]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->Yl s bs(record_offset br)=Word dst ->Yl s tx(record_offset tr)=Word src ->Ya s(strlit "dst")dst ->Ya s(strlit "src")src ->evaluate(union_body,s)=(Some(panSem.Return ret),t) ->YOA s t.
Proof.
intros regular owns M At(h&os&fs&warm&Ptr&Al&Limit&BsFit&TxFit&MF&Fst&Top&Bs&Ts&Bl&Tr&Warm&Gr&ND&Bounds) (hp&parts&records&zones&old&fresh&index&H&Dir&Block&Tx&Group&Strong&SX&IndexName&IndexWidth&IndexOrder&IndexReady&IndexApart&IndexBuf&IndexCatalog&Floor&Bound&Regions&DirGap&IndexGap)Bin Tin Sizes D S Dst Src Run.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(OS:old=os).
{ apply(Yif s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(Yif s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>regular b len \/YV index b len).
assert(WithIndex:Ydn s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy&Apart);split;[exact Rdy|intros b len p bytes[O|Ix]Part].
- exact(Apart b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YU in*;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[O|Part];[exact(Bounds b len(or_introl(or_introl O)))|].
destruct IndexReady as(L&W&Wide&Live);exact(Yh1 _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Ybv s bs _ _ br Block Bin)as(pre&item&post&OldEq& ((_&Dptr) &Dsize&_)).
destruct(Ybv s tx _ _ tr Tx Tin)as(before&other&after&FreshEq& ((_&Sptr) &Ssize&_)).
rewrite D in Dptr;injection Dptr as Di;rewrite S in Sptr;injection Sptr as Si.
set(peers:=pre++(post++fresh)).
assert(ListEq:old++fresh=pre++item::(post++fresh))by(rewrite OldEq,<-app_assoc;reflexivity).
assert(Peer:List.In other peers)by(unfold peers;apply in_or_app;right;apply in_or_app;right;rewrite FreshEq;apply in_elt).
assert(Item:List.In item old)by(rewrite OldEq;apply in_elt).
pose proof(Strong item(in_or_app _ _ _(or_introl Item))(or_introl Item))as Rdy.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yo item<>Yo q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yo pre)(map Yo(post++fresh))(Yo item)Unique);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members pre(post++fresh)item r))as Incl.
destruct(YeGU initial s t hp extended item peers other directory parts records zones ret M At ltac:(congruence)ltac:(congruence)Peer ltac:(congruence)Ne ExtBounds Dir Al Limit Rdy(YDc s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)as(top&arrays&P&Align&Span&FinalDir&Growth&New&GrNew&SepNew&ReadCells&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YhaA s t hp top index H P(proj1 Span)IndexReady IndexName Dom Byte(Yao _ _(proj1 union_preserves_builder_index)(union_body,s)(YN _ _(proj1 M)_ _ At) (proj2 union_preserves_builder_index)_ _ Run)_).
intros b n0 a Seg Cell;exact(Keep b n0 a(or_introl(or_intror Seg))Cell).
Qed.
Theorem YhaD {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop off:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Inv:=YOQ bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)in mapped initial ->reached QG.entry_call initial(YNB off)s ->List.In off[24;8;40;16;48] ->Inv s ->evaluate(YNB off,s)=(None,t) ->YOA s t.
Proof.
intros owns Inv M At Off Init Run.
destruct Init as[Groups Catalog].
pose proof Groups as(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds).
destruct(YeGX off Off)as(br&tr&Br&Tr&Bo&To&Width).
assert(Brow:List.In br(block_rows++[YaL]))by(apply in_or_app;auto).
destruct(Ybv s bs _ _ br Block Brow)as(pre&target&post&_& (DS&_)).
destruct(Ybv s tx _ _ tr Tx Tr)as(pre1&source&post1&_& (SS&_)).
rewrite Bo in DS;rewrite To in SS.
destruct(YcQW s t off bs tx(Yo source)(Yo target)(YN _ _(proj1 M)_ _ At)Bs Ts DS SS Run)as(en&end_&val&Edge&Dst&Src&Entry&Body&Exit).
pose proof(Y7J s en bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet _ Entry(conj Groups Catalog))as[Ge Ce].
assert(De:Yl en bs(record_offset br)=Word(Yo target))by(change(Yl(Yj en)bs(record_offset br)=Word(Yo target));rewrite Entry,Bo;exact(proj2 DS)).
assert(Se:Yl en tx(record_offset tr)=Word(Yo source))by(change(Yl(Yj en)tx(record_offset tr)=Word(Yo source));rewrite Entry,To;exact(proj2 SS)).
pose proof(reached_child _ _ _ _ _ _ At Edge)as Site.
refine(Yyw s en t(YAG s en Entry) (Yyw en end_ t _(YAG end_ t Exit))).
exact(YhaC initial en end_ bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr _ _ val M Site Ge Ce Brow Tr Width De Se Dst Src Body).
Qed.
End Qc9N.
Module Qe9.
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
Import QdO Qb5 QCz Qld QeX QoW QeB QlO Qk3 QQ Qau Qat Qae Qa9.
Open Scope N_scope.
  Lemma YhaE {F}(s:state 64 F)hp tab parts records more others:Yo6 s hp tab 20 24 parts(fun _ v=>records v) ->Yo6 s hp tab 20 24 more(fun _ v=>others v) ->Yo6 s hp tab 20 24 parts(fun _ v=>records v/\ others v).
Proof.
intros[E|(Live&ns&nx&Nodes&Next&Values)]Alt;[now left|right;split;[exact Live|]].
exists ns,nx;split;[exact Nodes|split;[exact Next|]].
intros i v Range Tag Val t Agree;split;[exact(Values i v Range Tag Val t Agree)|].
destruct Alt as[(ks&ms&ord&half&_&Header&_)|(_&ms&mx&M&X&Entries)].
- pose proof(proj2(Header 64(n2w 1) (or_intror(or_introl eq_refl))))as One.
rewrite(proj2 Next)in One;injection One as ->.
change(0<w2n i<1)in Range;lia.
- pose proof(proj2 M)as N;rewrite(proj2 Nodes)in N;injection N as<-.
pose proof(proj2 X)as P;rewrite(proj2 Next)in P;injection P as<-.
exact(Entries i v Range Tag Val s(fun _ _ _ _ _=>eq_refl)).
Qed.
Lemma YhaF {F}(s:state 64 F)hp tab parts records zones more others zs:YcW s hp tab parts records zones ->YcW s hp tab more others zs ->YcW s hp tab parts(fun v=>records v/\others v)zones.
Proof.
intros(H&N&L&B&Index&Lists)(_&_&_&_&Alt&_).
refine(conj H(conj N(conj L(conj B(conj(YhaE s hp tab parts records more others Index Alt)_))))).
destruct Lists as[A C D E G I];constructor.
- intros v[R _];exact(A v R).
- intros v[R _];exact(C v R).
- intros v k b len[R _];exact(D v k b len R).
- intros v q k b len[R _][Q _];exact(E v q k b len R Q).
- intros v q k j[R _][Q _];exact(G v q k j R Q).
- intros v k b len[R _];exact(I v k b len R).
Qed.
Lemma YhaG parts records(others:word 64->Prop)zones b len:YcP parts records zones b len ->YcP parts(fun v=>records v/\others v)zones b len.
Proof.
intros(C&A&B);split;[exact C|split].
- intros ad[P _];exact(A ad P).
- intros ad k q n[P _];exact(B ad k q n P).
Qed.
Definition YAP {F}(s:state 64 F)dir ceiling:=exists hp parts records zones,YcW s hp dir parts records zones/\ Y9y s hp dir parts records zones ceiling.
Theorem YhaH {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes lo ceiling:YnC s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->YAP s dir lo ->lo<=ceiling ->YXx s bs pl rows n bo arr tx log buf cell dir floor packet bytes(fun hp parts records zones=>YcP parts records zones packet bytes/\ Y9y s hp dir parts records zones ceiling).
Proof.
intros(hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Packet&IX) (top&more&others&zs&Alt&Pieces&Idx)Le.
assert(E:top=hp)by(pose proof(proj1 Alt)as A;unfold Yn in A,H;rewrite H in A;now injection A).
subst top.
pose proof(YhaG parts records others zones)as Shrink.
exists hp,parts,(fun v=>records v/\others v),zones,old,fresh,index.
split;[exact H|split;[exact(YhaF s hp dir parts records zones more others zs Dir Alt)|]].
split;[exact B|split;[exact T|split;[exact Group|split;[exact Strong|split]]]].
- intros r I b len P;exact(Shrink b len(Sep r I b len P)).
- split;[exact Name|split;[exact Width|split;[exact Start|split;[exact Ready|split;[exact Apart|split;[exact Scratch|split]]]]]].
+intros b len P;exact(Shrink b len(Safe b len P)).
+split.
*destruct Floor as(L&R&Z);split;[exact L|split].
-- intros ad[A _];exact(R ad A).
-- intros ad k b len[A _];exact(Z ad k b len A).
*split;[exact Bound|split].
-- destruct Regions as(C&D&E&G&I).
exact(conj(Shrink _ _ C)(conj(Shrink _ _ D)(conj(Shrink _ _ E)(conj(Shrink _ _ G)(Shrink _ _ I))))).
-- split;[split;[exact(Shrink _ _ Packet)|split]|exact IX].
++intros b len P;apply N.le_trans with lo;[apply Pieces|exact Le].
apply(YxF s s hp hp dir more parts others zs Alt(fun _ _ _ _ _=>eq_refl)).
destruct P as[J|[([_ A] &L)|(ad&k& [_ A] &V&L)]].
**now left.
**right;left;auto.
**right;right;exists ad,k;auto.
++intros r A R b len P;exact(N.le_trans _ _ _(Idx r A R b len P)Le).
Qed.
  Definition Yr9 {F}(s:state 64 F)dir ceiling parts records zones index:=exists hp,YcW s hp dir parts records zones/\ Y9y s hp dir parts records zones ceiling/\ FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo index)) /\ YaB s hp index.
Lemma YhaI {F}(s:state 64 F)dir ceiling parts records zones index:Yr9 s dir ceiling parts records zones index ->YAP s dir ceiling.
Proof.
intros(hp&D&B&_);exists hp,parts,records,zones;auto.
Qed.
Lemma YPL {F}(s t:state 64 F)dir ceiling parts records zones index hp top:Yr9 s dir ceiling parts records zones index ->mapped s ->Yn s hp ->Yn t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) -> (forall b len,YeW s hp dir parts records zones b len \/YV index b len ->forall a,YD b len a ->memory t a=memory s a) ->Yr9 t dir ceiling parts records zones index.
Proof.
intros(h&Dir&Reads&Name&Ready)M H Pt Grow Dom Byte Ac Id Keep.
pose proof(proj1 Dir)as A;unfold Yn in A,H;rewrite H in A;injection A as<-.
assert(New:YaB t top index).
{ destruct Ready as(Base&W&Wide&Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg Inside;exact(Keep b len(or_intror Seg)a Inside). }
exists top;split.
- refine(YqC s t hp top dir parts parts records zones Dir M Dom Byte Pt Grow(or_introl eq_refl)Ac _).
intros b len P;exact(Keep b len(or_introl P)).
- split;[|rewrite Id;auto].
refine(YeDn s t hp top dir parts parts records zones ceiling index Dir Reads _ Name Id Ready New).
intros b len P;exact(Keep b len(or_introl P)).
Qed.
End Qe9.
Module Qla.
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
Import QdO Qb5 QoW QeB QlO QQ Qau Qat Qae Qa9 Qe9 Qe2 Qcb QjP Qc4 QJ QG Qac Qai Qag Qcx Qas Qab QN QT QxT QCf.
Open Scope N_scope.
Definition Ydp {F}(s:state 64 F)dir area:=exists hp ps rs zs,YcW s hp dir ps rs zs/\YhZq s hp dir ps rs zs area.
Definition Yin {F}(s:state 64 F)(plan:word 64->word 64->N->Prop):=forall hp dir,Yn s hp ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord dir) ->Ydp s dir(plan hp).
Definition YSW(hp b:word 64)len:=w2n b+len<=w2n hp.
Lemma YhaJ {F}(s:state 64 F)bo arr pl rows n bs cell:YbR s bo arr pl rows n bs cell ->Yin s YSW.
Proof.
intros(_&_&_&h&tab&ps&rs&zs&buf&lo&D&_)hp dir H Name.
destruct D as(P&N&Rest);unfold Yn in H,P;rewrite H in P;injection P as<-.
rewrite Name in N;injection N as<-.
exists hp,ps,rs,zs;split;[exact(conj H(conj Name Rest))|].
destruct(YeDm s hp dir ps rs zs(w2n hp)(conj H(conj Name Rest))(N.le_refl _))as(B&I).
refine(conj B(conj I _)).
destruct Rest as(_&_&_& [Lists _ _ _ _ Limit]).
intros ad A k;exact(YEL s(zs ad k) (YSW hp)ad _ _(fun p n Z=>Limit ad k p n A Z) (Lists ad A k)).
Qed.
Local Opaque evaluate Yi guestAst.
Lemma history_scan_region {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor area:withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->Ydp s dir area ->YpG s bs pl rows n bo arr tx log buf cell dir floor area.
Proof.
intros(hp&parts&records&zones&Dir& (old&fresh&B&T&Group&Sep) &Ix&Floor&Bound&Regions) (top&more&others&zs&Alt&Pieces&Idx&Lists).
assert(E:top=hp)by(pose proof(proj1 Alt)as A;unfold Yn in A;rewrite(proj1 Dir)in A;now injection A).
subst top.
pose proof(YhaG parts records others zones)as Shrink.
exists hp,parts,(fun v=>records v/\others v),zones.
split;[exact(YhaF s hp dir parts records zones more others zs Dir Alt)|].
split.
- exists old,fresh;split;[exact B|split;[exact T|split;[exact Group|]]].
intros r I b len P;exact(Shrink b len(Sep r I b len P)).
- split.
+intros h xs ys H X Y G.
destruct(Ix h xs ys H X Y G)as(r&Name&Width&Start&Ready&Apart&Scratch&Safe).
exists r;split;[exact Name|split;[exact Width|split;[exact Start|split;[exact Ready|split;[exact Apart|split;[exact Scratch|]]]]]].
intros b len P;exact(Shrink b len(Safe b len P)).
+split.
*destruct Floor as(L&R&Z);split;[exact L|split].
-- intros ad[A _];exact(R ad A).
-- intros ad k b len[A _];exact(Z ad k b len A).
*split;[exact Bound|split].
-- destruct Regions as(C&D&E&G&I).
exact(conj(Shrink _ _ C)(conj(Shrink _ _ D)(conj(Shrink _ _ E)(conj(Shrink _ _ G)(Shrink _ _ I))))).
-- split;[|exact(conj Idx(fun ad R k=>Lists ad(proj2 R)k))].
intros b len P;apply Pieces.
apply(YxF s s hp hp dir more parts others zs Alt(fun _ _ _ _ _=>eq_refl)).
destruct P as[J|[([_ A] &L)|(ad&k& [_ A] &V&L)]].
++now left.
++right;left;auto.
++right;right;exists ad,k;auto.
Qed.
Theorem YhaK {F}(start s t:state 64 F)lower bs pl rows n bo arr tx log buf cell dir floor plan:Yin s plan ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc4.fresh_tx_call s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock s ->evaluate(Qc4.fresh_tx_call,s)=(None,t) ->YbR s bo arr pl rows n bs cell ->Ya6 t bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell dir floor ->YpG t bs pl rows n bo arr tx log buf cell dir floor(plan tx).
Proof.
intros SeedArea M B At U P Time Run(_&_&Ix&hp&tab&parts&records&zones&buf0&lo&Dir&_) (top&old&fresh&Pt&_&_&_&Room&_&T&_)Scan.
destruct(Ys3 start s t lower M B At U P Time Run)as(base&H&Ts&_&Dom&Byte&Keep).
rewrite T in Ts;injection Ts as<-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Keys:forall key,List.In key Yha ->FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intros key In;pose proof checked_fresh_catalog_globals as Keys.
rewrite List.forallb_forall in Keys;specialize(Keys key In);apply Bool.andb_true_iff in Keys as(C&K).
exact(Yao _ _ C(Qc4.fresh_tx_call,s)(proj1 Ms)K _ _ Run). }
pose proof(Keys(strlit "bal_accounts")ltac:(unfold Yha;cbn;tauto))as Ac.
pose proof(Keys(Yag false)ltac:(unfold Yha;cbn;tauto))as Id.
apply(history_scan_region t bs pl rows n bo arr tx log buf cell dir floor _ Scan).
destruct Scan as(_&_&_&_& (_&Name&_) &_).
rewrite Ac,(proj1(proj2 Dir))in Name;injection Name as<-.
destruct Ix as(h&_&_&_&r&Ptr&_&_&_&_&_&_&_&_&_&Index&_&_&Ready&_).
pose proof(proj1 Dir)as A;unfold Yn in A,Ptr;rewrite H in A,Ptr;injection A as<-;injection Ptr as<-.
destruct(SeedArea tx tab H(proj1(proj2 Dir)))as(h0&ps&rs&zs&Alt&Within).
pose proof(proj1 Alt)as A0;unfold Yn in A0;rewrite H in A0;injection A0 as<-.
assert(Seed:Yr9 s tab(w2n tx)ps rs zs r).
{ exists tx;exact(conj Alt(conj(YeDm _ _ _ _ _ _ _ Alt(N.le_refl _))(conj Index Ready))). }
assert(Frame:forall b len,YeW s tx tab ps rs zs b len \/YV r b len ->forall a,YD b len a ->memory t a=memory s a).
{ intros b len[Piece|Seg]a Cell;unfold YD in Cell.
- destruct(Yon _ _ _ _ _ _ Alt b len Piece)as(L&_&End);apply Keep;lia.
- destruct Ready as(L&_&Wide&Content).
destruct(Yh1 _ _ _ _ _ _ Content L Wide b len Seg)as(Lb&_&End);apply Keep;lia. }
destruct(YPL s t tab _ ps rs zs r tx top Seed Ms H Pt ltac:(lia)Dom Byte Ac Id Frame)as(final&Done&_&_&New).
exists final,ps,rs,zs;split;[exact Done|].
exact(YhZr s t tx final tab ps ps rs zs _ r Alt Within(fun b len J=>Frame b len(or_introl J))Index Id Ready New).
Qed.
End Qla.
Module Qc9O.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QdO QeB QlO Qau QQ Qae.
Open Scope N_scope.
  Import Qc9G Qc9E Qab.
Definition YhaL {F}(origin s:state 64 F)tab limit:=YhZz s tab limit/\Y69 origin s tab.
Lemma YhaM {F}(s t:state 64 F)hp tab parts records zones:Yj t=Yj s ->YcW t hp tab parts records zones ->YhaL s t tab(w2n hp).
Proof.
intros Same Dir;exact(conj(Yha0 _ _ _ _ _ _ Dir)(YhZu s t tab Same)).
Qed.
Lemma YhaN {F}(origin s t:state 64 F)hp top tab limit:mapped s ->Yn s hp ->Yn t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") -> (forall p n x,88<=w2n p ->24<=n ->w2n p+n<=limit ->YD p n x ->memory t x=memory s x) ->YhaL origin s tab limit ->YhaL origin t tab limit.
Proof.
intros M H Stop Grow Dom Byte Key Keep(Old&Carry).
split;[exact(Yha1 s t hp top tab limit M H Stop Grow Dom Byte Key Keep Old)|].
destruct Old as(h&a&r&z&D&Low).
assert(h=hp)by(destruct D as(P&_);unfold Yn in H,P;rewrite H in P;now injection P);subst h.
assert(Read:forall p n,YeW s hp tab a r z p n ->forall x,YD p n x ->memory t x=memory s x).
{ intros p n P x X;destruct(Yon s hp tab a r z D p n P)as(L&N&_).
exact(Keep p n x L N(Low p n P)X). }
intros area R;exact(YhZv s t hp top tab a r z D M Dom Byte Stop Grow Key Read area(Carry area R)).
Qed.
End Qc9O.
Module Qc9P.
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
Open Scope N_scope.
Import alignment.
Import QcC QcF Qat Qbi Qa0 Qau QfS Qae QaJ QaD QaT Qa9 QT QJ QaQ Qb5 Qbh QaR QiN QdO QbE Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaD QT QiN Qab QJ QaJ Qau Qae.
Open Scope N_scope.
Import Qbi QbE Qa0 Qa9 QaR QlO QqA Qbh QfA Qawp.
Local Abbreviation body:=(Yh guestFn_htab_union_into).
Import Qwm Qc9L Qpl QcC QcF.
Lemma YhaO {F}(s:state 64 F)tx msg(owns:word 64->N->Prop)limit hp fs ws ix: (forall b len,owns b len ->w2n b+len<=limit) ->List.Forall2(YaU s tx)tx_rows fs ->List.Forall2(YaU s msg)message_access_rows ws -> (forall r,List.In r(fs++ws) ->Ybl s hp r) ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ix)) ->Ybl s hp ix -> (forall r,List.In r(ix::fs++ws) ->forall b len,YV r b len ->w2n b+len<=limit) ->Yha8 s tx msg owns limit.
Proof.
intros O T W R Name Ready Low;split;[exact O|split].
- intros top f w T' W' R'.
assert(f=fs).
{ apply(Yif s top hp tx _ _ _ T' T);intros q I; [apply R'|apply R];apply in_or_app;now left. }
assert(w=ws).
{ apply(Yif s top hp msg _ _ _ W' W);intros q I; [apply R'|apply R];apply in_or_app;now right. }
subst f w;intros r I;exact(Low r(or_intror I)).
- intros top q N Q;rewrite Name in N;injection N as Eq.
pose proof(Yba s hp top ix q Ready(YaQ s top q Q)Eq)as E.
subst q;exact(Low ix(or_introl eq_refl)).
Qed.
Lemma YhaP {F}(s:state 64 F)bs tx msg fence first owns hp ix:Y7 s bs tx msg fence first owns ->Yn s hp ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ix)) ->YaB s hp ix ->Yha8 s tx msg owns(w2n hp).
Proof.
intros(h&os&fs&ws&H&_&_&_&_&_&_&_&_&_&_&T&W&G&_&Bounds)Ptr Name Ready.
assert(h=hp)by(unfold Yn in Ptr,H;rewrite Ptr in H;now injection H);subst h.
assert(R:forall r,List.In r(fs++ws) ->Ybl s hp r).
{ intros r I;refine(proj1(proj1 G r _));rewrite<-List.app_assoc;apply in_or_app;right;exact I. }
pose proof(YaQ s hp ix Ready)as Ix.
apply(YhaO s tx msg owns _ hp fs ws ix(fun b len O=>proj2(proj2(Bounds b len O)))T W R Name Ix).
intros r I b len Seg.
assert(Y:Ybl s hp r)by(destruct I as[<-|I];[exact Ix|exact(R r I)]).
destruct Y as(Base&_&Wide&Live);exact(proj2(proj2(YcE s hp _ _ _ _ Live Base Wide b len Seg))).
Qed.
Lemma YhaQ {F}(s t:state 64 F)bs tx msg fence first owns limit hp ix:Y7 s bs tx msg fence first owns ->Yn s hp ->owns tx 72 ->owns fence(w2n first-w2n fence) ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ix)) ->YaB s hp ix ->Yha8 s tx msg owns limit ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) -> (forall p n x,88<=w2n p ->24<=n ->w2n p+n<=limit ->YD p n x ->memory t x=memory s x) ->Yha8 t tx msg owns limit.
Proof.
intros(h&os&fs&ws&H&_&_&_&TF&FM&MF&End&_&_&_&T&W&G&_&Bounds)Ptr TX FN Name Ready(O&S&Idx)Dom Byte Key Keep.
assert(h=hp)by(unfold Yn in Ptr,H;rewrite Ptr in H;now injection H);subst h.
assert(R:forall r,List.In r(fs++ws) ->Ybl s hp r).
{ intros r I;refine(proj1(proj1 G r _));rewrite<-List.app_assoc;apply in_or_app;right;exact I. }
assert(Low:forall r,List.In r(ix::fs++ws) ->forall b len,YV r b len ->w2n b+len<=limit).
{ intros r[<-|I];[exact(Idx hp ix Name Ready)|exact(S hp fs ws T W R r I)]. }
assert(Post:forall r,List.In r(ix::fs++ws) ->Ybl t hp r).
{ intros r I;assert(Y:Ybl s hp r)by(destruct I as[<-|I];[exact(YaQ s hp ix Ready)|exact(R r I)]).
destruct Y as(Base&Width&Wide&Live);refine(conj Base(conj Width(conj Wide _))).
apply(Ymt s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)Width eq_refl Dom Byte).
intros b len x Seg Cell;destruct(YcE s hp _ _ _ _ Live Base Wide b len Seg)as(B&L&_).
exact(Keep b len x B L(Low r I b len Seg)Cell). }
pose proof(w2n_lt hp);destruct(Bounds tx 72 TX)as(B&_).
refine(YhaO t tx msg owns limit hp fs ws ix O _ _(fun r I=>Post r(or_intror I)) (eq_trans Key Name)(Post ix(or_introl eq_refl))Low).
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(lia));[exact YDh| |exact T].
split;[exact Dom|intros x Cell;exact(Keep tx 72 x B ltac:(lia)(O tx 72 TX)Cell)].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(lia));[| |exact W].
+intros r[<-|[<-|[]]];cbn;lia.
+split;[exact Dom|intros x Cell].
pose proof(O _ _ FN);exact(Keep msg 176 x ltac:(lia)ltac:(lia)ltac:(lia)Cell).
Qed.
End Qc9P.
Module Qc9Q.
Import QZv Qc9M Qc9O.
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
Open Scope N_scope.
Import alignment.
Import Qat Qau QfS Qae QaD QaT Qa9 QU QQ QT QJ QaQ QiN QdO Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaD QT QU QiN QQ Qac Qab QJ Qau Qae.
Open Scope N_scope.
Import Qa9 QlO Qc4J Qawn Qb3 QfA Qag QJq Qawp.
Local Abbreviation body:=(Yh guestFn_htab_union_into).
Import Qc9K Qwm Qb9b Qc9L Qc9P Qb9h Qb9g Qpa.
Definition YhaR {F}(origin:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit(s:state 64 F):=let bytes:=w2n stop-w2n packet in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in YOQ bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes s/\ YhSc s bs tx bw ow/\(Yha8 s tx msg owns limit/\YOA origin s) /\YhaL origin s dir limit/\ (forall hp,Yn s hp ->limit<=w2n hp) /\ Yhr s bw(n2w 20*n2w 8)%w(fun v=>limit<=w2n v) /\ (forall a,Yf6 pl bo a ->memory s a=memory origin a).
Theorem YhaS {F}(initial origin:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit(x s t:state 64 F)hp regions old o1 dst o2 src rv:let More:=YhaR origin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit in mapped initial ->reached QG.entry_call initial body s ->Yj s=Yj x ->Ya s(strlit "src")(Yo src) ->Ya s(strlit "dst")(Yo dst) ->List.In src(old++o1++o2) ->Yaw src=Yaw dst ->YaB x hp dst ->Yh7 x hp regions bs tx arr old(o1++dst::o2) ->evaluate(body,s)=(Some(panSem.Return rv),t) ->limit<=w2n(Yo dst) ->More(Yj x) ->More(Yj t).
Proof.
intros More M At Frame S D Peer Width ReadyX TopX Run Age Before.
rewrite<-Frame in Before.
destruct Before as(Live0&Cells& (Side0&Orig0) &OldDir0&Floor&Values&Early).
pose proof(path_mapped _ _ _ _ M At)as MapS.
pose proof TopX as(Hx&_).
assert(Ptr0:Yn s hp)by(change(Yn(Yj s)hp);rewrite Frame;exact Hx).
pose proof(Y7J(Yj s)s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live0)as Live.
pose proof(YhaN origin(Yj s)s hp hp dir limit MapS Ptr0 Ptr0(N.le_refl _)eq_refl eq_refl eq_refl ltac:(intros;reflexivity)OldDir0)as OldDir.
pose proof Live0 as(G0&h0&_&_&_&_&_&ix0&H0&_&_&_&_&_&_&Name0&_&_&Ix0&_).
pose proof(YhaQ(Yj s)s bs tx msg fence first _ limit h0 ix0 G0 H0 ltac:(left;left;right;auto)ltac:(left;right;auto)Name0 Ix0 Side0 eq_refl eq_refl eq_refl ltac:(intros;reflexivity))as Side.
change(Yhr s bw(n2w 20*n2w 8)%w(fun v=>limit<=w2n v))in Values.
pose proof(Yf3g x s hp regions bs tx arr old(o1++dst::o2)(eq_sym Frame)TopX)as Top.
assert(Ready:YaB s hp dst).
{ change(YaB(Yj s)hp dst);rewrite Frame;exact ReadyX. }
destruct(Yha9 initial s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit hp regions old o1 dst o2 src rv M At S D Peer Width Ready Top Run Age Side(proj1 OldDir)Live Cells)as((LiveT&CellsT) &Same).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof Top as(Ptr&_).
pose proof(Yha7 initial s s t t hp regions bs tx arr old o1 dst o2 src rv M At eq_refl eq_refl S D Peer Width Ready Top Run)as Older.
assert(Low:forall p n x,88<=w2n p ->24<=n ->w2n p+n<=limit ->YD p n x ->memory t x=memory s x).
{ intros p n0 a L N U;exact(Older p n0 a L N(N.le_trans _ _ _ U Age)). }
destruct(Yf35 initial s s t t hp regions bs tx arr old o1 dst o2 src rv M At eq_refl eq_refl S D Peer Width Ready Top Run)as(top&a&Grow& (P&Al&Max&_) &_&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(proj1 Ms)as C.
split;[exact(Y7J t(Yj t)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl LiveT)|split;[exact CellsT|split]].
- destruct Live as(G&h&parts&records&zones&os&fs&ix&H&_&_&_&_&_&_&Name&_&_&Ix&_).
split.
2:{ refine(Yyw origin(Yj s) (Yj t)Orig0(Yyw(Yj s)s(Yj t) (YAG _ _ eq_refl)_)).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite Ptr in H;now injection H);subst h.
exact(YhaB s(Yj t)tx msg _ limit hp top ix Ptr P Grow Name Ix Side Dom Byte(Yao _ _(proj1 union_preserves_builder_index)(body,s)C(proj2 union_preserves_builder_index)_ _ Run)Low). }
exact(YhaQ s(Yj t)bs tx msg fence first _ limit h ix G H ltac:(left;left;right;auto)ltac:(left;right;auto)Name Ix Side Dom Byte(Yao _ _(proj1 union_preserves_builder_index)(body,s)C(proj2 union_preserves_builder_index)_ _ Run)Low).
- split;[exact(YhaN origin s(Yj t)hp top dir limit Ms Ptr P Grow Dom Byte(Yao _ _(proj1 union_preserves_directory_name)(body,s)C(proj2 union_preserves_directory_name)_ _ Run)Low OldDir)|].
split;[|split].
+intros q Q;change(Yn t q)in Q;unfold Yn in Q,P;rewrite P in Q;injection Q as<-;exact(N.le_trans _ _ _(Floor hp Ptr)Grow).
+destruct(YZM s hp regions bs tx arr old(o1++dst::o2)bw Top(proj1 Cells))as(rb&I&Addr&Sz&Rb).
rewrite<-Addr in Values|-*.
apply(Y50 s t hp rb _ _ Rb Values Dom).
intros p len y Seg;exact(Keep p len y(or_intror(ex_intro _ rb(conj(in_or_app _ _ _(or_introl I))Seg)))).
+intros y Y;exact(eq_trans(Same y Y)(Early y Y)).
Qed.
End Qc9Q.
Module Qc9R.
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
Import QdO QlO Qat Qae Qa9 QJ Qas Qab QT QCf.
Open Scope N_scope.
Import Qla QsY Qc9E Qc9Q Qpa QZ.
Definition YhaT {F}(s:state 64 F)bs dir(bound:word 64):=Ydp s dir(YSW bound) /\ exists bw,Yl s bs 32=panSem.Word bw/\ Yhr s bw(n2w 20*n2w 8)%w(fun v=>w2n bound<=w2n v).
  Theorem YhaU {F}(origin s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow bound ps rs zs:YcW origin bound dir ps rs zs ->YhaR origin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow(w2n bound)s ->w2n tx+72<=w2n bound/\YhaT s bs dir bound.
Proof.
intros D(_& (Slot&_) & ((Below&_&Index) &_) & ((top&parts&records&zones&Alt&Read) &Carry) &_&Term&_).
split;[apply Below;left;left;right;auto|].
split;[|exists bw;auto].
assert(Seed:YhZt origin dir(YSW bound)).
{ exists bound,ps,rs,zs;split;[exact D|].
destruct D as(_&_&_&_&_& [Lists _ _ _ _ Limit]).
intros ad A k;exact(YEL origin(zs ad k) (YSW bound)ad _ _(fun p n Z=>Limit ad k p n A Z) (Lists ad A k)). }
destruct(Carry _ Seed)as(h&more&others&extra&Later&Live).
assert(h=top)by(pose proof(proj1 Alt)as P;pose proof(proj1 Later)as H;unfold Yn in H,P;rewrite H in P;now injection P).
subst h.
exists top,more,(Yud s top dir),extra.
split;[exact(YNb _ _ _ _ _ _ Later)|].
split;[intros c l J;exact(Read c l(YHR _ _ _ _ _ _ _ _ _ _ Alt J))|].
split;[exact(Index top)|].
intros ad A;exact(Live ad(A _ _ _ Later)).
Qed.
End Qc9R.
Module Qc9S.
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
Import alignment.
Import QZ QT QU QZU QFU QzI Qvg QQ Q56 Qax5 Qwm QbX Qaf QJ Qab Qgj QN Qat QG Qb9g Qb9f.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation YqM:=(Yh guestFn_htab_get).
Definition YhaV {F}(initial:state 64 F)owns bs ts arr o b(More:state 64 F->Prop):=forall u2 v2 r2 flag key src,reached QG.entry_call initial Y2q u2 ->FLOOKUP(locals u2)(strlit "bouter")=Some b ->FLOOKUP(locals u2)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->eval u2 YKP=Some(ValWord(n2w 1)) ->evaluate(Y2q,u2)=(r2,v2) ->YXt r2 ->Yf3N owns bs ts arr o b key src(Yj u2) ->More(Yj u2) ->More(Yj v2).
Theorem YhaW {F}(initial:state 64 F)owns bs ts arr o b(More:state 64 F->Prop) (lower:N):mapped initial ->YhaV initial owns bs ts arr o b More -> (forall x bw,More(Yj x) ->b=ValWord bw ->Yl x bs 32=panSem.Word bw ->YmE x bw(fun v=>lower<=w2n v)) -> (forall x en fin h old o1 q o2 qs rv,reached QG.entry_call initial union_body en ->Yj en=Yj x ->Ya en(strlit "src")(Yo qs) ->Ya en(strlit "dst")(Yo q) ->List.In qs(old++o1++o2) ->Yaw qs=Yaw q ->YaB x h q ->Yh7 x h owns bs ts arr old(o1++q::o2) ->evaluate(union_body,en)=(Some(panSem.Return rv),fin) ->lower<=w2n(Yo q) ->More(Yj x) ->More(Yj fin)) ->forall u v r flag key src,reached QG.entry_call initial YHK u ->FLOOKUP(locals u)(strlit "outer")=Some o ->FLOOKUP(locals u)(strlit "bouter")=Some b ->FLOOKUP(locals u)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->flag<>n2w 0 ->evaluate(YHK,u)=(r,v) ->YXt r ->Yf3N owns bs ts arr o b key src(Yj u) ->More(Yj u) ->More(Yj v).
Proof.
intros M Miss Floor Hit u v r flag key src R Lo Lb Ls Nf E N Arm Given.
pose proof(YN _ _(proj1 M)_ _ R)as C.
pose proof R as R0;unfold YHK in R0,E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;exact(False_ind _ N)].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as<- <-;exact(False_ind _ N)].
destruct(clock u=?0)eqn:Cl;[injection E as<- <-;exact(False_ind _ N)|apply N.eqb_neq in Cl].
assert(Entry:QJ.entry_call u(strlit "htab_get")[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"))]pc ls sh)by(exists vs;auto).
destruct(Yf3T u pc ls sh C Entry)as(-> &bw' &key' &Lbw&Ek&Lt&Lk).
rewrite fix_clock_evaluate in E.
set(eg:=set_locals ls(dec_clock u))in*.
destruct(evaluate(YqM,eg))as[res g0]eqn:Run.
destruct res as[[| | | |m| |]|];try solve[injection E as<- <-;exact(False_ind _ N)].
destruct(_&&_)%bool eqn:Sh;[|injection E as<- <-;exact(False_ind _ N)].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1,S2.
pose proof(continuation_run(strlit "m")(Comb[One;One])_ _ Y7H u _ _ _ m g0 Entry Run S1 S2)as Step1.
destruct(YIa m S1)as(f&val& ->).
set(u1:=set_var(strlit "m")(panSem.RStruct[ValWord f;ValWord val])(set_locals(locals u)g0))in*.
destruct(evaluate(Y7H,u1))as[r1 z]eqn:Cont;injection E as<- <-.
assert(Ru1:reached QG.entry_call initial Y7H u1)by exact(reached_child _ _ _ _ _ _ R0 Step1).
assert(Fg:Yj g0=Yj eg)by exact(Ysl eg g0 _ C Run).
set(u2:=set_var(strlit "binner")(ValWord(n2w 0))u1).
assert(Ru2:reached QG.entry_call initial Y2q u2)by(eapply reached_child;[exact Ru1|exact(dec_run(strlit "binner")One(panLang.Const(n2w 0))Y2q u1(ValWord(n2w 0))eq_refl eq_refl)]).
unfold Y7H in Cont;rewrite evaluate_eqn in Cont;cbn[evaluate_body eval]in Cont.
rewrite(proj2(bool_decide_spec _)eq_refl)in Cont.
change(set_locals(locals u1|+(strlit "binner",ValWord(n2w 0)))u1)with u2 in Cont.
change(Seq(If(Cmp Equal(RField 0(Var Local(strlit "m")))(panLang.Const(n2w 0)))miss_arm(Assign Local(strlit "binner")(RField 1(Var Local(strlit "m"))))) (Call(Some(None,None))(strlit "htab_union_into")[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))]))with Y2q in Cont.
destruct(evaluate(Y2q,u2))as[r2 z2]eqn:Body;injection Cont as<- <-.
change(More(Yj z2)).
assert(Lu2:forall k,k<>strlit "binner" ->k<>strlit "m" ->FLOOKUP(locals u2)k=FLOOKUP(locals u)k).
{ intros k K1 K2;unfold u2,u1;rewrite Y3i by congruence;rewrite Y3i by congruence;reflexivity. }
assert(Mloc:FLOOKUP(locals u2)(strlit "m")=Some(panSem.RStruct[ValWord f;ValWord val])).
{ unfold u2;rewrite Y3i by discriminate;apply Yf3X. }
assert(G:eval u2 YKP=Some(ValWord(if word_cmp Equal f(n2w 0)then n2w 1 else n2w 0))).
{ unfold YKP;cbn[eval];rewrite Mloc;reflexivity. }
destruct(word_cmp Equal f(n2w 0))eqn:Fz.
{   assert(Back:Yj u=Yj u2)by(change(Yj u=Yj g0);rewrite Fg;reflexivity).
rewrite Back in Given;apply(Miss u2 z2 r2 flag key src Ru2);[rewrite Lu2 by discriminate;exact Lb|rewrite Lu2 by discriminate;exact Ls|exact G|exact Body|exact N| |exact Given].
destruct Arm as(x0&h&old&others&Src&bw&ow&Fx&Rest);exists x0,h,old,others,Src,bw,ow;split;[|exact Rest].
rewrite Fx;change(Yj u=Yj g0);rewrite Fg;reflexivity. }
pose proof Body as Body0;unfold Y2q in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(If YKP Y5r Y3c,u2))as[ri zi]eqn:Br.
pose proof Br as Br0.
rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite G in Br.
cbn[ValWord]in Br;rewrite(proj2(bool_decide_spec(n2w 0=n2w 0))eq_refl)in Br;cbn[negb]in Br.
unfold Y3c in Br;rewrite evaluate_eqn in Br;cbn[evaluate_body eval]in Br;rewrite Mloc in Br.
replace(if 1<? list.LENGTH[ValWord f;ValWord val]then Some(list.EL 1[ValWord f;ValWord val])else None)with(Some(ValWord val))in Br by reflexivity.
assert(Valid:is_valid_value u2 Local(strlit "binner")(ValWord val)=true).
{ unfold is_valid_value;change(match FLOOKUP(locals u2)(strlit "binner")with Some w=>bool_decide(shape_of(ValWord val)=shape_of w)|None=>false end=true).
unfold u2;rewrite Yf3X;apply(proj2(bool_decide_spec _));reflexivity. }
rewrite Valid in Br;injection Br as<- <-.
set(u3:=set_var(strlit "binner")(ValWord val)u2)in Body.
assert(Ru3:reached QG.entry_call initial Ybms u3)by(eapply reached_child;[exact Ru2|exact(seq_right_run _ _ u2 u3 Br0)]).
assert(C3:code u3=Yi)by exact(YN _ _(proj1 M)_ _ Ru3).
unfold Ybms in Body;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite ?fix_clock_evaluate in Body.
destruct(extra.OPT_MMAP(eval u3)[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))])as[vs2|]eqn:A2;[|injection Body as<- <-;exact(False_ind _ N)].
destruct(lookup_code(code u3)(strlit "htab_union_into")vs2)as[[pc2[ls2 sh2]]|]eqn:L2;[|injection Body as<- <-;exact(False_ind _ N)].
destruct(clock u3=?0)eqn:Cl2;[injection Body as<- <-;exact(False_ind _ N)|apply N.eqb_neq in Cl2].
assert(Entry2:QJ.entry_call u3(strlit "htab_union_into")[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))]pc2 ls2 sh2)by(exists vs2;auto).
destruct(Yf3U u3 pc2 ls2 sh2 C3 Entry2)as(-> &dw&sw&Ldw&Esw&Ld&Lsr).
rewrite ?fix_clock_evaluate in Body.
set(en2:=set_locals ls2(dec_clock u3))in*.
destruct(evaluate(union_body,en2))as[res2 fin]eqn:Run2.
destruct res2 as[[| | | |rv| |]|];try solve[injection Body as<- <-;exact(False_ind _ N)].
destruct(negb _);[injection Body as<- <-;exact(False_ind _ N)|injection Body as<- <-].
change(More(Yj fin)).
assert(Ren:reached QG.entry_call initial union_body en2)by(eapply reached_child;[exact Ru3|exact(called_run _ _ _ u3 _ _ _ Entry2)]).
assert(Fu3:Yj u3=Yj u)by(change(Yj g0=Yj u);rewrite Fg;reflexivity).
destruct Arm as(x0&h&old&others&Src&bw&ow&Fx&T&Eb&Cb&Eo&Co&SrcP&Own&Iv&Lnk&Psrc&Krow).
assert(Fx0:Yj en2=Yj x0)by(rewrite Fx;change(Yj u3=Yj u);exact Fu3).
assert(Ebw:bw'=bw)by(rewrite Lb,Eb in Lbw;injection Lbw as ->;reflexivity);subst bw'.
set(P:=fun v=>YH6 x0 h others v/\~Src v/\v<>ow)in Own.
destruct(YZM x0 h owns bs ts arr old others bw T Cb)as(rb&Irb&Arb&Brb&Rrb).
assert(Ov:YmE x0 bw P).
{ pose proof(Yf3K x0 h rb P Rrb)as Oo;rewrite Arb,Brb in Oo;exact(Oo Own). }
assert(Oven:YmE eg bw P)by(apply(Yf3V x0 eg bw P);[rewrite Fx;reflexivity|exact Ov]).
assert(F1:f=n2w 1).
{ destruct(YHP eg g0 _ Run)as[E0|(st&vl&_&_&E1)].
- injection E0 as ->_;exfalso;cbn in Fz;discriminate Fz.
- injection E1 as ->_;reflexivity. }
subst f.
destruct(YJ0 eg g0 bw key' val P C Lt Lk Oven Run)as((q&Iq&Aq&Bq&Rq) &NSrc&Nw).
destruct(SrcP src Psrc)as((qs&Iqs&Aqs&Bqs) &Nsw).
destruct(List.in_split q others Iq)as(o1&o2&Eoth).
assert(Peer:List.In qs(old++o1++o2)).
{ rewrite Eoth in Iqs;apply List.in_app_or in Iqs;apply List.in_or_app;right;apply List.in_or_app.
destruct Iqs as[I|[<-|I]];[left;exact I|exfalso;apply NSrc;rewrite<-Aq,Aqs;exact Psrc|right;exact I]. }
assert(Edw:dw=val).
{ unfold u3 in Ldw;rewrite Yf3X in Ldw;injection Ldw as ->;reflexivity. }
assert(Es3:eval u3(RField 2(Var Local(strlit "s")))=Some(ValWord src)).
{ cbn[eval];unfold u3;rewrite Y3i by discriminate;rewrite Lu2 by discriminate;rewrite Ls;reflexivity. }
assert(Esw':sw=src)by(rewrite Es3 in Esw;injection Esw as ->;reflexivity).
assert(HS:Ya en2(strlit "src")(Yo qs))by(unfold Ya;rewrite Aqs,<-Esw';exact Lsr).
assert(HD:Ya en2(strlit "dst")(Yo q))by(unfold Ya;rewrite Aq,<-Edw;exact Ld).
rewrite Eoth in T.
assert(Start:More(Yj x0))by(now rewrite Fx).
pose proof(Yf3V x0 eg bw _ ltac:(rewrite Fx;reflexivity) (Floor x0 bw Start Eb Cb))as Age.
pose proof(YJ0 eg g0 bw key' val _ C Lt Lk Age Run)as Older.
exact(Hit x0 en2 fin h old o1 q o2 qs rv Ren Fx0 HS HD Peer ltac:(now rewrite Bqs,Bq)Rq T Run2 ltac:(now rewrite Aq)Start).
Qed.
End Qc9S.
Module Qc9T.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import Parameters.
Import Qa9 Qat QT QU QN Qha Qab QaT QJ Qaf.
Import Qef Qax5.
Import SiteTracker.
Import Permutation.
Import Qax8.
Import lemmas.
Import Qb9c Qb9d Qb9e.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qax8 Qax5 Qgj Qdb Qab Qwm Qb9f QlC.
  Theorem YhaX {F}(root:prog 64)(start:state 64 F)owns bs ts arr o b(P:state 64 F->Prop):code start=Yi -> (forall u v r flag key src,reached root start YHK u ->FLOOKUP(locals u)(strlit "outer")=Some o ->FLOOKUP(locals u)(strlit "bouter")=Some b ->FLOOKUP(locals u)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->flag<>n2w 0 ->evaluate(YHK,u)=(r,v) ->YXt r ->Yf3N owns bs ts arr o b key src(Yj u) ->P(Yj u) ->P(Yj v) /\YKV owns bs ts arr o b(Yj v) /\Ycf owns(Yj u)(Yj v)) ->forall s t r,reached root start storage_body s ->FLOOKUP(locals s)(strlit "outer")=Some o ->FLOOKUP(locals s)(strlit "bouter")=Some b ->evaluate(storage_body,s)=(r,t) ->YXt r ->YKV owns bs ts arr o b(Yj s) ->P(Yj s) ->P(Yj t) /\YKV owns bs ts arr o b(Yj t) /\Ycf owns(Yj s)(Yj t).
Proof.
intros C0 Arm s t r R Lo Lb E N Inv More.
rewrite storage_body_iteration in R,E.
pose proof(YN _ _ C0 _ _ R)as C.
unfold YS6 in R,E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;exact(False_ind _ N)].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as<- <-;exact(False_ind _ N)].
destruct(clock s=?0)eqn:Cl;[injection E as<- <-;exact(False_ind _ N)|apply N.eqb_neq in Cl].
assert(Entry:QJ.entry_call s(strlit "htab_item")[Var Local(strlit "outer");Var Local(strlit "i")]pc ls sh)by(exists vs;auto).
destruct(YeH0 s pc ls sh C Entry)as(-> &aw&idx&Ho&Lt&Li).
rewrite fix_clock_evaluate in E.
destruct(evaluate(Yh guestFn_htab_item,set_locals ls(dec_clock s)))as[res u0]eqn:Run.
destruct res as[[| | | |v| |]|];try solve[injection E as<- <-;exact(False_ind _ N)].
destruct(_&&_)%bool eqn:Sh;[|injection E as<- <-;exact(False_ind _ N)].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1,S2.
destruct(evaluate(YeGz,set_var(strlit "s")v(set_locals(locals s)u0)))as[r' z]eqn:Tail;injection E as<- <-.
set(en:=set_locals ls(dec_clock s))in*.
assert(Same:Yj u0=Yj en)by exact(YCM(fun x:state 64 F=>x)no_reads(fun _ bad=>False_rect _(Bool.diff_false_true bad))_ Qb9e.item_read_only en u0 _ C Run).
set(u:=set_var(strlit "s")v(set_locals(locals s)u0))in*.
assert(Fu:Yj u=Yj s)by(change(Yj u0=Yj s);rewrite Same;reflexivity).
assert(Ru:reached root start YeGz u)by(eapply reached_child;[exact R|exact(continuation_run _ _ _ _ _ s _ _ _ v u0 Entry Run S1 S2)]).
assert(Back:forall z',Yj z'=Yj u ->YKV owns bs ts arr o b(Yj z')).
{ intros z' Fz;apply(Yf3M _ _ _ _ _ _ s z');[rewrite Fz;exact Fu|exact Inv]. }
change(P(Yj z) /\YKV owns bs ts arr o b(Yj z) /\Ycf owns(Yj s)(Yj z)).
destruct(Yf3H u z r' Tail N)as[Fz|(w&r1&z1&G&Nz&Arm1&N1&Fz)]; [refine(conj _(conj(Back z Fz)_));rewrite Fz,Fu;[exact More|unfold Ycf;intros;reflexivity]|].
destruct Inv as(x0&Fx&h&old&others&Src&bw&ow&Tx&Eb&Cb&Eo&Co&SrcP&Ov&Iv&Lnk).
assert(Ea:aw=ow)by(unfold Ya in Ho;rewrite Lo,Eo in Ho;injection Ho as ->;reflexivity).
subst aw.
destruct(Yf3Q x0 en(eq_trans Fx eq_refl))as(Dm&Mm).
destruct(Yf3P x0 h owns bs ts arr old others ow Tx Co)as(q&_&Aq&Rq).
destruct(Yf3O x0 h q Rq)as(keys&stride&K&S);rewrite Aq in K,S.
assert(Ien:Yf36 en ow Src)by exact(Yf38 x0 en ow Src Dm Mm Iv).
destruct(Yf3J en u0 ow idx keys stride Src v Lt Li(slot_same _ _ _ _ _ Dm Mm K)(slot_same _ _ _ _ _ Dm Mm S)Ien Run)as[->|(key&src& -> &Psrc&Krow)].
- exfalso;apply Nz;cbn[YeGy eval u set_var set_locals locals]in G;rewrite FLOOKUP_UPDATE in G.
cbn in G;injection G as<-;reflexivity.
- assert(Rg:reached root start YHK u).
{ assert(Hb:bool_decide(w=n2w 0)=false)by(destruct(bool_decide(w=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|reflexivity]).
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ Ru(seq_left_run _ _ _)) (branch_run _ YHK panLang.Skip u w G))as Rb.
rewrite Hb in Rb;exact Rb. }
assert(Lu:forall k,k<>strlit "s" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k)by(intros k K';cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
change(P(Yj z) /\YKV owns bs ts arr o b(Yj z) /\Ycf owns(Yj s)(Yj z));rewrite Fz,<-Fu.
apply(Arm u z1 r1(n2w 1)key src Rg);[rewrite Lu;[exact Lo|discriminate]|rewrite Lu;[exact Lb|discriminate]| |exact Qb9e.one_nonzero|exact Arm1|exact N1| |rewrite Fu;exact More].
+cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+destruct(Yf3Q en x0(eq_sym(eq_trans Fx eq_refl)))as(Dx&Mx).
exists x0,h,old,others,Src,bw,ow;split;[rewrite Fu;exact Fx|].
do 9(split;[assumption|]);split;[exact Psrc|exact(Yf3R en x0 _ _ Dx Mx Krow)].
Qed.
End Qc9T.
Module Qc9U.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qat QJ Qaf QQ QY QbY Qab Qh5 Qaz QhN QN QT QaX QvP QG.
Import finite_map.
Import string.
Import mlstring.
Import Qa9 Qkk Qbm Qaz QaT Qat QhN QJ Qgj Qef.
Import alignment.
Import Q2U.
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
Import QN QT QQ QaQ QiF Qef QJ Qaf Qnj QG Qha QgV QY Qkb Qab.
Import alignment.
Import QiP QmI Qpi Qpj.
Import QrA Qvg QZ4 QZI QaNF Qok Qkb QpZ Qa0 Qa9 Qat Qbm QaT QaX QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qwm Qb9b Qb9d Qb9f Qax5 QZU Qvg Qgj QbX QFU.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation YqM:=(Yh guestFn_htab_get).
Import Qb9g Qb9h.
Import Qb9i.
Import Qb9j Qc67 Qc9T.
Theorem YhaY {F}(initial x y z:state 64 F)h owns bs ts arr old others Src bw ow ret(P:state 64 F->Prop):mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)x ->reached(Yh guestFn_merge_tx_into_block)x Yuo y ->Yh7 y h owns bs ts arr old others ->YUV y h old others Src bs ts bw ow ->P(Yj y) ->let o:=ValWord ow in let b:=ValWord bw in(forall u v r flag key src,reached QG.entry_call initial YHK u ->FLOOKUP(locals u)(strlit "outer")=Some o ->FLOOKUP(locals u)(strlit "bouter")=Some b ->FLOOKUP(locals u)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->flag<>n2w 0 ->evaluate(YHK,u)=(r,v) ->YXt r ->Yf3N owns bs ts arr o b key src(Yj u) ->P(Yj u) ->P(Yj v)) ->evaluate(Yuo,y)=(Some(panSem.Return ret),z) ->P(Yj z).
Proof.
intros M At Ry Ty(Cb&Co&SrcP&Own&Iv&Lnk)Init o0 b0 Arm Run.
pose proof(YN _ _(proj1 M)_ _ At)as Cx.
destruct storage_declarations as(_&Eo&Eb).
destruct(Yf3F _ x y z(fun o b st=>P st/\YKV owns bs ts arr o b st)ret Cx Ry)as(o&b&Final&_);[|exact Run|].
- intros o b Ro Rb.
destruct(load_word y _ o ltac:(rewrite<-Eo;exact Ro))as(ow2& ->).
destruct(load_word y _ b ltac:(rewrite<-Eb;exact Rb))as(bw2& ->).
pose proof Ty as(_&_&_&Gb&Gt&_).
pose proof(Yf3G y _ bs bw2 Gb ltac:(rewrite<-Eb;exact Rb))as Cb2.
pose proof(Yf3G y _ ts ow2 Gt ltac:(rewrite<-Eo;exact Ro))as Co2.
rewrite Cb in Cb2;injection Cb2 as<-;rewrite Co in Co2;injection Co2 as<-.
split.
+split;[exact Init|]. exists y;split;[reflexivity|].
exists h,old,others,Src,bw,ow;exact(conj Ty(conj eq_refl(conj Cb(conj eq_refl(conj Co(conj SrcP(conj Own(conj Iv Lnk)))))))).
+intros s t r Rs Lo Lb E N(Prior&Inv).
destruct(YhaX _ x owns bs ts arr(ValWord ow) (ValWord bw)P Cx(fun u v r' flag key src Ru L1 L2 L3 Nf Eval Nr Rg Old=>let Site:=reached_trans _ _ _ _ _ _ At Ru in conj(Arm u v r' flag key src Site L1 L2 L3 Nf Eval Nr Rg Old) (Yf3a initial owns bs ts arr _ _ M(miss_arm initial owns bs ts arr _ _ M)u v r' flag key src Site L1 L2 L3 Nf Eval Nr Rg))s t r Rs Lo Lb E N Inv Prior)as(End&Next&_).
exact(conj End Next).
- exact Final.
Qed.
End Qc9U.
Module Qc9V.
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
Import alignment.
Import QZ QT QU QzI QKz Qawz Qsd QQ Qc9S Qax1 Q56 Qax2 Qwm Qac Qaf QJ Qab Qbh QaJ QN Qau Qat QG Qb9g Qb9e Qb9f Qb9h QaT Qae Qpa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation YqM:=(Yh guestFn_htab_get).
Import Permutation.
Local Abbreviation set_body:=(Yh guestFn_htab_set).
Theorem YhaZ {F}(initial:state 64 F)owns bs ts arr o b(More:state 64 F->Prop) (lower:N):mapped initial -> (forall u w en fin h bw ow key rv,mapped u ->More(Yj u) ->b=ValWord bw ->o=ValWord ow ->Yn u h ->Yl u bs 32=panSem.Word bw ->Yl u ts 32=panSem.Word ow ->evaluate(YRh,u)=(None,w) ->Yj en=Yj w ->YiB w ow key ->Ya en(strlit "t")bw ->Ya en(strlit "key")key ->Ya en(strlit "value")h ->evaluate(set_body,en)=(Some(panSem.Return rv),fin) -> (forall Pred:word 64->Prop,Yhr u bw(n2w 20*n2w 8)%w Pred ->Pred h ->Yhr fin bw(n2w 20*n2w 8)%w Pred) ->lower<=w2n h/\More(Yj fin)) -> (forall x en fin h old o1 q o2 qs rv,reached QG.entry_call initial union_body en ->Yj en=Yj x ->Ya en(strlit "src")(Yo qs) ->Ya en(strlit "dst")(Yo q) ->List.In qs(old++o1++o2) ->Yaw qs=Yaw q ->YaB x h q ->Yh7 x h owns bs ts arr old(o1++q::o2) ->evaluate(union_body,en)=(Some(panSem.Return rv),fin) ->lower<=w2n(Yo q) ->More(Yj x) ->More(Yj fin)) ->YhaV initial owns bs ts arr o b More.
Proof.
intros M Publish Hit u2 v2 r2 flag key src Ru2 Lb Ls G Body N Arm Given.
pose proof(YN _ _(proj1 M)_ _ Ru2)as C2.
assert(Hb:bool_decide(@n2w 64 1=n2w 0)=false)by(destruct(bool_decide(@n2w 64 1=n2w 0))eqn:X;[apply bool_decide_spec in X;exfalso;exact(Qb9e.one_nonzero X)|reflexivity]).
unfold Y2q in Body;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(If YKP Y5r Y3c,u2))as[ri w2]eqn:Br.
pose proof Br as Br0.
rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite G in Br;cbn[ValWord]in Br;rewrite Hb in Br;cbn[negb]in Br.
rewrite miss_names in Br;rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite fix_clock_evaluate in Br.
destruct(evaluate(YRh,u2))as[ra w1]eqn:Ba.
destruct ra as[ra|].
{ exfalso;injection Br as E1 E2;subst ri w2;injection Body as E3 E4;subst r2 v2.
pose proof(Yf3h u2 w1 _ _ _ _ Ba N)as X;discriminate X. }
destruct ri as[ri|].
{ exfalso;injection Body as E3 E4;subst r2 v2.
pose proof(Yf3h w1 w2 _ _ _ _ Br N)as X;discriminate X. }
assert(Rif:reached QG.entry_call initial(If YKP Y5r Y3c)u2)by(eapply reached_child;[exact Ru2|apply seq_left_run]).
assert(Rfresh:reached QG.entry_call initial Y5r u2).
{ pose proof(reached_child _ _ _ _ _ _ Rif(branch_run _ Y5r Y3c u2(n2w 1)G))as Rb.
exact Rb. }
rewrite miss_names in Rfresh.
assert(Ralloc:reached QG.entry_call initial YRh u2)by(eapply reached_child;[exact Rfresh|apply seq_left_run]).
assert(Rpub:reached QG.entry_call initial YeGm w1)by(eapply reached_child;[exact Rfresh|exact(seq_right_run _ _ _ _ Ba)]).
assert(Runion:reached QG.entry_call initial Ybms w2)by(eapply reached_child;[exact Ru2|exact(seq_right_run _ _ _ _ Br0)]).
pose proof(path_mapped _ _ _ _ M Ru2)as M2.
destruct Arm as(x0&h&old&others&Src&bw&ow&Fx&T&Eb&Cb&Eo&Co&SrcP&Own&Iv&Lnk&Psrc&Krow).
assert(Fx2:Yj x0=Yj u2)by(rewrite Fx;reflexivity).
destruct(Yf3Q x0 u2 Fx2)as(Dm2&Mm2).
assert(Be2:be u2=be x0)by exact(eq_sym(f_equal(@be 64 F)Fx2)).
pose proof(Yf3g x0 u2 h owns bs ts arr old others Fx2 T)as Tu.
destruct(alloc_step u2 w1 h owns bs ts arr old others M2 Tu Ba)as(top1&dst&G1&T1&Lbin&Adst&Bdst&Rdst&Ne1&Below1&Loc1&Dom1&Byte1).
pose proof T as(H0&_&_&_&_&Bind&TxB&ReadyOld&Grp&ND&_&Bounds&_&_&_&OB&OT).
  assert(K1:forall a,w2n a+8<=w2n h ->memory w1 a=memory x0 a)by(intros a L;rewrite Below1 by exact L;exact(Mm2 a)).
assert(D1:memaddrs w1=memaddrs x0)by(rewrite Dom1;exact Dm2).
assert(B1:be w1=be x0)by(rewrite Byte1;exact Be2).
assert(SegBelow:forall q c n a,List.In q(old++others) ->YV q c n ->YD c n a ->w2n a+8<=w2n h).
{ intros q c n a I Seg Cw;destruct(proj1(proj1 Grp q I))as(Bq&_&Wq&Cq).
destruct(YcE x0 h _ _ _ _ Cq Bq Wq c n Seg)as(_&_&Up);unfold YD in Cw;lia. }
destruct(YZM x0 h owns bs ts arr old others bw T Cb)as(rb&Irb&Arb&Brb&Rrb).
destruct(TxB(Build_record_table 32 20 24 8)ltac:(cbn;tauto))as(qt&Iqt& ((_&Sqt) &Bqt&_)).
assert(Aqt:Yo qt=ow)by(cbn[record_offset]in Sqt;rewrite Co in Sqt;injection Sqt as ->;reflexivity).
cbn[record_key_size]in Bqt.
assert(Iqt':List.In qt(old++others))by(apply List.in_or_app;right;exact Iqt).
assert(Irb':List.In rb(old++others))by(apply List.in_or_app;left;exact Irb).
assert(Rqt:Ybl x0 h qt)by exact(proj1(proj1 Grp qt Iqt')).
assert(KeepX1:forall q c n a,List.In q(old++others) ->YV q c n ->YD c n a ->memory w1 a=memory x0 a)by(intros q c n a I Seg Cw;exact(K1 a(SegBelow q c n a I Seg Cw))).
  pose proof(YI _ _ _ _ Ba M2)as Mw1.
assert(Cw1:code w1=Yi)by exact(proj1 Mw1).
unfold YeGm in Br;rewrite evaluate_eqn in Br;cbn[evaluate_body]in Br;rewrite ?fix_clock_evaluate in Br.
destruct(extra.OPT_MMAP(eval w1)[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")])as[vs|]eqn:A;[|discriminate Br].
destruct(lookup_code(code w1)(strlit "htab_set")vs)as[[pc[ls sh]]|]eqn:L;[|discriminate Br].
destruct(clock w1=?0)eqn:Cl;[discriminate Br|apply N.eqb_neq in Cl].
assert(Es:QJ.entry_call w1(strlit "htab_set")[Var Local(strlit "bouter");RField 1(Var Local(strlit "s"));Var Local(strlit "binner")]pc ls sh)by(exists vs;auto).
destruct(Yf3f w1 pc ls sh Cw1 Es)as(-> &tw&kw&vw&Ltw&Ekw&Lvw&Lt&Lk&Lv).
rewrite ?fix_clock_evaluate in Br.
set(es:=set_locals ls(dec_clock w1))in*.
destruct(evaluate(set_body,es))as[res fs]eqn:Rs.
destruct res as[[| | | |rv| |]|];try discriminate Br.
destruct(negb _);[discriminate Br|injection Br as<-].
assert(Ls1:FLOOKUP(locals w1)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]))by(rewrite Loc1 by discriminate;exact Ls).
assert(Etw:tw=bw)by(rewrite Loc1 in Ltw by discriminate;rewrite Lb,Eb in Ltw;injection Ltw as ->;reflexivity).
assert(Ekw':kw=key)by(cbn[eval]in Ekw;rewrite Ls1 in Ekw;injection Ekw as ->;reflexivity).
assert(Evw:vw=h)by(rewrite Lbin,Adst in Lvw;injection Lvw as ->;reflexivity).
subst tw kw vw.
destruct(List.in_split rb old Irb)as(pre&post&Eold).
set(P:=fun v=>YH6 x0 h others v/\~Src v/\v<>ow)in Own.
set(Q:=fun v=>YH6 w1 top1(dst::others)v/\~Src v/\v<>ow).
assert(Own1:Yhr w1(Yo rb)(n2w 20*n2w 8)%w Q).
{ apply(owned_mono w1 _ _ P Q);[|apply(Y50 x0 w1 h rb _ P Rrb);[rewrite Arb;exact Own|exact D1|exact(fun c n a=>KeepX1 rb c n a Irb')]].
intros v((q&Iq&Aq&Bq&Rq) &NS&NO);split;[|split;[exact NS|exact NO]].
exists q;split;[right;exact Iq|split;[exact Aq|split;[exact Bq|]]].
apply(Ys0 x0 w1 h top1 q Rq ltac:(lia)D1 B1(fun c n a=>KeepX1 q c n a(List.in_or_app _ _ _(or_intror Iq)))). }
assert(Qh:Q h).
{ split;[exists dst;split;[left;reflexivity|split;[exact Adst|split;[exact Bdst|exact Rdst]]]|split].
- intros Sh;destruct(SrcP h Sh)as((q&Iq&Aq&_) &_);exact(Ne1 q(List.in_or_app _ _ _(or_intror Iq))Aq).
- intros E;apply(Ne1 qt Iqt');rewrite Aqt;exact(eq_sym E). }
assert(Key1:YiB w1(Yo qt)key)by(apply(YeGj x0 w1 h qt key Rqt);[rewrite Aqt;exact Krow|exact D1|exact K1]).
assert(Lnk1:YEv w1 rb)by exact(Y0i x0 w1 h rb Rrb(Lnk rb Irb Arb)D1 B1(fun c n a=>KeepX1 rb c n a Irb')).
rewrite Eold in T1.
destruct(Yf3e w1 es fs top1 owns bs ts arr pre rb post(dst::others)qt key h rv Q Mw1 eq_refl T1 Lnk1 Own1 Qh Brb(or_intror Iqt)Bqt Key1 ltac:(unfold Ya;rewrite Arb;exact Lt)Lk Lv Rs)as(stop&new&Gs&T2&Lnk2&Own2&Keep2&Dom2&Byte2).
  set(w2:=set_locals(locals w1)fs)in*.
assert(Cw2:code w2=Yi)by exact(YN _ _(proj1 M)_ _ Runion).
unfold Ybms in Body;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite ?fix_clock_evaluate in Body.
destruct(extra.OPT_MMAP(eval w2)[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))])as[vs2|]eqn:A2;[|injection Body as<- <-;exact(False_ind _ N)].
destruct(lookup_code(code w2)(strlit "htab_union_into")vs2)as[[pc2[ls2 sh2]]|]eqn:L2;[|injection Body as<- <-;exact(False_ind _ N)].
destruct(clock w2=?0)eqn:Cl2;[injection Body as<- <-;exact(False_ind _ N)|apply N.eqb_neq in Cl2].
assert(Eu:QJ.entry_call w2(strlit "htab_union_into")[Var Local(strlit "binner");RField 2(Var Local(strlit "s"))]pc2 ls2 sh2)by(exists vs2;auto).
destruct(Yf3U w2 pc2 ls2 sh2 Cw2 Eu)as(-> &dw&sw&Ldw&Esw&Ld&Lsr).
rewrite ?fix_clock_evaluate in Body.
set(eu:=set_locals ls2(dec_clock w2))in*.
destruct(evaluate(union_body,eu))as[res2 fu]eqn:Ru.
destruct res2 as[[| | | |rv2| |]|];try solve[injection Body as<- <-;exact(False_ind _ N)].
destruct(negb _);[injection Body as<- <-;exact(False_ind _ N)|injection Body as<- <-].
change(More(Yj fu)).
assert(Edw:dw=h)by(change(FLOOKUP(locals w1)(strlit "binner")=Some(ValWord dw))in Ldw;rewrite Lbin,Adst in Ldw;injection Ldw as ->;reflexivity).
assert(Esw':sw=src)by(change(eval w1(RField 2(Var Local(strlit "s")))=Some(ValWord sw))in Esw;cbn[eval]in Esw;rewrite Ls1 in Esw;injection Esw as ->;reflexivity).
subst dw sw.
destruct(SrcP src Psrc)as((qs&Iqs&Aqs&Bqs) &Nsw).
assert(Ren:reached QG.entry_call initial union_body eu)by(eapply reached_child;[exact Runion|exact(called_run _ _ _ w2 _ _ _ Eu)]).
set(old':=pre++Yd7 rb new::post).
assert(InRows2:forall q,List.In q others ->List.In q(pre++post++dst::others))by(intros q I;rewrite !List.in_app_iff;cbn[List.In];tauto).
assert(ReadyD:YaB fs stop dst).
{ apply(Ys0 w1 fs top1 stop dst Rdst Gs Dom2 Byte2).
intros c n a Seg Cw;apply(Keep2 c n a);[right;exists dst;split;[rewrite !List.in_app_iff;cbn[List.In];tauto|exact Seg]|exact Cw]. }
assert(Values:forall Pred:word 64->Prop,Yhr u2 bw(n2w 20*n2w 8)%w Pred ->Pred h ->Yhr fs bw(n2w 20*n2w 8)%w Pred).
{ intros Pred V0 Vh.
assert(Old:Yhr x0 bw(n2w 20*n2w 8)%w Pred).
{ change(Yhr(Yj x0)bw(n2w 20*n2w 8)%w Pred);rewrite Fx2;exact V0. }
assert(Before:Yhr w1(Yo rb)(n2w 20*n2w 8)%w Pred).
{ apply(Y50 x0 w1 h rb _ Pred Rrb);[rewrite Arb;exact Old|exact D1|exact(fun c n a=>KeepX1 rb c n a Irb')]. }
destruct(Yf3e w1 es fs top1 owns bs ts arr pre rb post(dst::others)qt key h rv Pred Mw1 eq_refl T1 Lnk1 Before Vh Brb(or_intror Iqt)Bqt Key1 ltac:(unfold Ya;rewrite Arb;exact Lt)Lk Lv Rs)as(_&_&_&_&_&After&_).
rewrite Arb in After;exact After. }
rewrite Aqt in Key1.
destruct(Publish u2 w1 es fs h bw ow key rv M2 Given Eb Eo ltac:(change(Yn(Yj u2)h);rewrite<-Fx2;exact H0)ltac:(change(Yl(Yj u2)bs 32=panSem.Word bw);rewrite<-Fx2;exact Cb)ltac:(change(Yl(Yj u2)ts 32=panSem.Word ow);rewrite<-Fx2;exact Co)Ba eq_refl Key1 Lt Lk Lv Rs Values)as(Age&Next).
exact(Hit fs eu fu stop old' []dst others qs rv2 Ren eq_refl ltac:(unfold Ya;rewrite Aqs;exact Lsr)ltac:(unfold Ya;rewrite Adst;exact Ld)ltac:(apply List.in_or_app;right;exact Iqs)ltac:(rewrite Bqs,Bdst;reflexivity)ReadyD T2 Ru ltac:(now rewrite Adst)Next).
Qed.
End Qc9V.
Module Qc9W.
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
Import alignment.
Import QZ QT QU QpZ QKz Qvg QQ Qc9S Qax1 Qc9U Qc9V Qwm QJ Qab QN Qat QG Qb9j Qae Qpa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation YqM:=(Yh guestFn_htab_get).
Local Abbreviation set_body:=(Yh guestFn_htab_set).
Theorem Yhaa {F}(initial x y z:state 64 F)h owns bs ts arr old others Src bw ow ret(More:state 64 F->Prop) (lower:N):mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)x ->reached(Yh guestFn_merge_tx_into_block)x Yuo y ->Yh7 y h owns bs ts arr old others ->YUV y h old others Src bs ts bw ow ->More(Yj y) ->let o:=ValWord ow in let b:=ValWord bw in(forall x bw,More(Yj x) ->b=ValWord bw ->Yl x bs 32=panSem.Word bw ->YmE x bw(fun v=>lower<=w2n v)) -> (forall u w en fin h bw ow key rv,mapped u ->More(Yj u) ->b=ValWord bw ->o=ValWord ow ->Yn u h ->Yl u bs 32=panSem.Word bw ->Yl u ts 32=panSem.Word ow ->evaluate(YRh,u)=(None,w) ->Yj en=Yj w ->YiB w ow key ->Ya en(strlit "t")bw ->Ya en(strlit "key")key ->Ya en(strlit "value")h ->evaluate(set_body,en)=(Some(panSem.Return rv),fin) -> (forall Pred:word 64->Prop,Yhr u bw(n2w 20*n2w 8)%w Pred ->Pred h ->Yhr fin bw(n2w 20*n2w 8)%w Pred) ->lower<=w2n h/\More(Yj fin)) -> (forall x en fin h old o1 q o2 qs rv,reached QG.entry_call initial union_body en ->Yj en=Yj x ->Ya en(strlit "src")(Yo qs) ->Ya en(strlit "dst")(Yo q) ->List.In qs(old++o1++o2) ->Yaw qs=Yaw q ->YaB x h q ->Yh7 x h owns bs ts arr old(o1++q::o2) ->evaluate(union_body,en)=(Some(panSem.Return rv),fin) ->lower<=w2n(Yo q) ->More(Yj x) ->More(Yj fin)) ->evaluate(Yuo,y)=(Some(panSem.Return ret),z) ->More(Yj z).
Proof.
intros M At Ry Top Seed Init o b Floor Publish Hit Run.
exact(YhaY initial x y z h owns bs ts arr old others Src bw ow ret More M At Ry Top Seed Init(YhaW initial owns bs ts arr o b More lower M(YhaZ initial owns bs ts arr o b More lower M Publish Hit)Floor Hit)Run).
Qed.
End Qc9W.
Module Q9B.
Import QZv Qc9O Qc9E.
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
Import Qat Ql7 QfS Qae QaD QaT Qa9 QU QQ QT QJ QZ QaQ QiN QdO Qbm Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaD QZ QT QU QiN QQ Qab QJ Qae.
Open Scope N_scope.
Import Qbm Qa9 QlO Qawn Qb3 QfA Qawp.
Local Abbreviation body:=(Yh guestFn_htab_union_into).
Import Qwm Qc9L Qc9P Qb9h Qb9g Qpa.
Import Qc9Q Qc9W Qb9j Qc64 Qb9f Qawl Qvg QKz Qax1 QpZ Qdr.
Local Abbreviation set_body:=(Yh guestFn_htab_set).
Lemma Yhab {F}(origin s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit:YhaR origin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit s ->YmE s bw(fun v=>limit<=w2n v).
Proof.
intros((_&h&parts&records&zones&os&fs&ix&H&_&B&_&_&Strong&_) & (Slot&_) &_&_&_&Values&_).
destruct(YeGA s bs _ _(Build_record_table 32 20 24 32)B ltac:(apply in_or_app;left;cbn[block_rows List.In];tauto))as(rb&I& (_&Addr) &Width&_).
change(Yl s bs 32=panSem.Word(Yo rb))in Addr;rewrite Slot in Addr;injection Addr as ->.
change(Yaw rb=20)in Width.
apply(Yf3K s h rb);[exact(Strong rb(in_or_app _ _ _(or_introl I))(or_introl I))|].
rewrite Width;exact Values.
Qed.
  Import Qc9R Ql7.
Definition Yhac {F}(s:state 64 F)bs(arr:word 64):= (exists bw,Yl s bs 32=panSem.Word bw/\ Yhr s bw(n2w 20*n2w 8)%w(fun v=>w2n arr+128<=w2n v)) /\ exists bound dir,YhaT s bs dir bound/\ forall hp,Yn s hp ->w2n bound<=w2n hp.
Theorem Yhad {F}(initial x y z:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h regions old others Src bw ow ret:let bytes:=w2n stop-w2n packet in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Inv:=YOQ bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in let More:=YhaR y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow(w2n h)in mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)x ->reached(Yh guestFn_merge_tx_into_block)x Yuo y ->Yh7 y h regions bs tx arr old others ->YUV y h old others Src bs tx bw ow ->Inv y ->YeB y bw -> (forall u w en fin new bw0 ow0 key rv,mapped u ->More(Yj u) ->bw=bw0 ->ow=ow0 ->Yn u new ->Yl u bs 32=panSem.Word bw0 ->Yl u tx 32=panSem.Word ow0 ->evaluate(YRh,u)=(None,w) ->Yj en=Yj w ->YiB w ow0 key ->Ya en(strlit "t")bw0 ->Ya en(strlit "key")key ->Ya en(strlit "value")new ->evaluate(set_body,en)=(Some(panSem.Return rv),fin) -> (forall Pred:word 64->Prop,Yhr u bw0(n2w 20*n2w 8)%w Pred ->Pred new ->Yhr fin bw0(n2w 20*n2w 8)%w Pred) ->w2n h<=w2n new/\More(Yj fin)) ->evaluate(Yuo,y)=(Some(panSem.Return ret),z) ->YhaT z bs dir h/\(forall top,Yn z top ->w2n h<=w2n top) /\Yhac z bs arr/\Inv z/\Y69 y z dir/\YOA y z/\forall a,Yf6 pl bo a ->memory z a=memory y a.
Proof.
intros bytes owns Inv More M At Ry Top Seed Live Empty Publish Run.
pose proof Top as(Ptr&_).
pose proof Seed as(Cb&Co&_).
assert(Init:More(Yj y)).
{ pose proof(Y7J y(Yj y)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live)as Ly.
destruct(YZM y h regions bs tx arr old others bw Top Cb)as(rb&I&Addr&Sz&Rb).
split;[exact Ly|split;[exact(conj Cb Co)|]].
destruct Ly as(G&hp&parts&records&zones&os&fs&ix&H&Dir&_&_&_&_&_&Name&_&_&Ix&_).
assert(hp=h)by(change(Yn y hp)in H;unfold Yn in Ptr,H;rewrite Ptr in H;now injection H);subst hp.
split;[exact(conj(YhaP _ _ _ _ _ _ _ h ix G H Name Ix)(YAG y(Yj y)eq_refl))|].
split;[exact(YhaM y(Yj y)_ _ _ _ _ eq_refl Dir)|split].
- intros q Q;unfold Yn in Q,H;rewrite H in Q;injection Q as<-;lia.
- split;[|intros;reflexivity].
rewrite<-Addr in Empty|-*;exact(proj1(YhV2 y h rb _ _ Rb Empty)). }
assert(End:More(Yj z)).
{ refine(Yhaa initial x y z h regions bs tx arr old others Src bw ow ret More(w2n h)M At Ry Top Seed Init _ _ _ Run).
- intros w v V E _;injection E as<-.
exact(Yhab y(Yj w)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow _ V).
- intros u w en fin new b o key rv Mu U B O;injection B as<-;injection O as<-.
exact(Publish u w en fin new bw ow key rv Mu U eq_refl eq_refl).
- intros st en fin hp os o1 dst o2 src rv.
exact(YhaS initial y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow _ st en fin hp regions os o1 dst o2 src rv M). }
assert(Front:YhaT z bs dir h).
{ pose proof Live as(_&hp&parts&records&zones&_&_&_&H&Dir&_).
assert(hp=h)by(unfold Yn in Ptr,H;rewrite Ptr in H;now injection H).
subst hp;destruct(YhaU y(Yj z)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow h parts records zones Dir End)as(_& (m&ps&rs&zs&D&Read) &Target).
split;[exists m,ps,rs,zs;exact(conj(YuX(Yj z)z m dir ps rs zs eq_refl D)Read)|exact Target]. }
destruct End as(Final& (Tab&_) & (_&Trace) & (_&Carry) &Limit&Term&Keep).
split;[exact Front|split;[exact Limit|split]].
{ split;[|exists h,dir;exact(conj Front Limit)].
exists bw;split;[exact Tab|].
pose proof Top as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bound&_).
destruct Term as(nodes&next&N1&N2&Terms).
exists nodes,next;split;[exact N1|split;[exact N2|]].
intros i v It Leaf Link;exact(N.le_trans _ _ _ Bound(Terms i v It Leaf Link)). }
exact(conj(Y7J(Yj z)z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Final)(conj(fun area R=>YhZu(Yj z)z dir eq_refl area(Carry area R)) (conj(Yyw y(Yj z)z Trace(YAG _ _ eq_refl))Keep))).
Qed.
End Q9B.
Module Qc9X.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qau Qat QZ QJ QQ QbY Qab Qh5 Qaz QhN QN QT QaX QvP QG.
Import finite_map.
Import string.
Import mlstring.
Import Qa9 Qkk Qau Qbm Qaz Qaa QaT Qat QhN QJ Qef.
Import alignment.
Import Q2U.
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
Import QN QT QQ QaQ Qaa QiF Qef QJ Qnj QG Qha QgV Qdr Qkb Qab.
Import alignment.
Import QiP QmI Qpi Qpj QZ.
Import QaZ QrA Qau Qvg QZ4 QZI QaNF Qok Qkb QNJ QpZ Qa0 Qa9 Qat Qbm QaT QaX QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qwm Qb9b Qb9f QZU Qvg QbX QFU.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation YqM:=(Yh guestFn_htab_get).
Import Qb9g Qb9h.
Import Qb9i.
Import Qb9j Qdr.
Theorem Yhae {F}(initial s t:state 64 F)hp owns bs ts arr old others off bspec tspec Src bw ow:mapped initial ->reached QG.entry_call initial(Yy3 off)s ->List.In bspec(block_rows++[YaL]) ->record_offset bspec=off ->List.In tspec tx_rows ->record_offset tspec=off ->record_key_size tspec=record_key_size bspec ->off<>32 ->Yh7 s hp owns bs ts arr old others ->YUV s hp old others Src bs ts bw ow ->YeB s bw ->evaluate(Yy3 off,s)=(None,t) ->exists h old',w2n hp<=w2n h/\Yh7 t h owns bs ts arr old' others/\YUV t h old' others Src bs ts bw ow/\YeB t bw.
Proof.
intros M At Ib Ob It Ot Wd Off T(Cb&Co&SrcP&Own&Iv&Lnk)Empty Run.
destruct(Yf3j initial s t hp owns bs ts arr old others off bspec tspec M At Ib Ob It Ot Wd T Run)as(h&pre&dst&post&a&Eold&Sdst&G&T2&Keep&Dom&Byte).
pose proof T as(H&_&_&_&_&Bind&TxB&ReadyOld&Grp&ND&_&Bounds&_&_&_&OB&OT).
assert(NDold:List.NoDup(map Yo old))by(rewrite List.map_app in ND;exact(List.NoDup_app_remove_r _ _ ND)).
destruct(Yf3l s bs _ old(Build_record_table 32 20 24 32)Bind ltac:(cbn;tauto))as(r32&_& (S32&_)).
assert(A32:Yo r32=bw)by(cbn[record_offset]in S32;pose proof(proj2 S32)as E;rewrite Cb in E;injection E as ->;reflexivity).
rewrite A32 in S32.
assert(Dne:Yo dst<>bw).
{ apply(Yf3m s bs _ old Bind NDold bspec(Build_record_table 32 20 24 32)_ _ Ib ltac:(cbn;tauto)); [rewrite Ob;cbn[record_offset];exact Off|rewrite Ob;exact Sdst|exact S32]. }
destruct(YZM s hp owns bs ts arr old others bw T Cb)as(rb&Irb&Arb&Brb&Rrb).
set(rows:=pre++post++others).
assert(Irbr:List.In rb rows).
{ rewrite Eold in Irb;apply List.in_app_or in Irb;unfold rows;rewrite !List.in_app_iff.
destruct Irb as[I|[E|I]];[tauto|exfalso;apply Dne;rewrite E;exact Arb|tauto]. }
assert(KeepOf:forall q,List.In q rows ->forall c n x,YV q c n ->YD c n x ->memory t x=memory s x)by(intros q I c n x Seg Cw;exact(Keep c n x(or_intror(ex_intro _ q(conj I Seg)))Cw)).
assert(Oth:forall q,List.In q others ->List.In q rows)by(intros q I;unfold rows;rewrite !List.in_app_iff;tauto).
destruct(TxB(Build_record_table 32 20 24 8)ltac:(cbn;tauto))as(qt&Iqt& ((_&Sqt) &_&_)).
assert(Aqt:Yo qt=ow)by(cbn[record_offset]in Sqt;rewrite Co in Sqt;injection Sqt as ->;reflexivity).
exists h,(pre++Yd7 dst a::post);split;[exact G|split;[exact T2|split]].
2:{ unfold YeB,Yl in*.
rewrite(KeepOf rb Irbr(Yo rb)88 _(or_introl(conj eq_refl eq_refl)));[exact Empty|].
destruct Rrb as(Base&_&Wide&Live).
pose proof(Yh1 _ _ _ _ _ _ Live Base Wide(Yo rb)88(or_introl(conj eq_refl eq_refl)))as(_&_&End).
unfold YD;rewrite Arb in*;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[rewrite(Yf3Y s t hp owns bs ts arr old others rows bs 80 32 T OB ltac:(lia)Keep);exact Cb|].
split;[rewrite(Yf3Y s t hp owns bs ts arr old others rows ts 72 32 T OT ltac:(lia)Keep);exact Co|].
split;[exact SrcP|split].
{ apply(owned_mono t _ _(fun v=>YH6 s hp others v/\~Src v/\v<>ow)).
- intros v((q&Iq&Aq&Bq&Rq) &NS&NO);split;[|split;[exact NS|exact NO]].
exists q;split;[exact Iq|split;[exact Aq|split;[exact Bq|]]].
exact(Ys0 s t hp h q Rq G Dom Byte(KeepOf q(Oth q Iq))).
- rewrite<-Arb;apply(Y50 s t hp rb _ _ Rrb);[rewrite Arb;exact Own|exact Dom|exact(KeepOf rb Irbr)]. }
split.
{ destruct T2 as(_&_&_&_&_&_&_&_&Grp2&_).
rewrite<-Aqt;apply(Yf3I s t h qt Src);[rewrite Aqt;exact Iv| |exact Dom|exact(KeepOf qt(Oth qt Iqt))].
exact(proj1(proj1 Grp2 qt(List.in_or_app _ _ _(or_intror Iqt)))). }
intros r Ir Ar;apply List.in_app_or in Ir;destruct Ir as[Ir|[E|Ir]].
- assert(Io:List.In r old)by(rewrite Eold;apply List.in_or_app;left;exact Ir).
exact(Y0i s t hp r(ReadyOld r Io)(Lnk r Io Ar)Dom Byte(KeepOf r ltac:(unfold rows;rewrite !List.in_app_iff;tauto))).
- exfalso;apply Dne;rewrite<-Ar,<-E;reflexivity.
- assert(Io:List.In r old)by(rewrite Eold;apply List.in_or_app;right;right;exact Ir).
exact(Y0i s t hp r(ReadyOld r Io)(Lnk r Io Ar)Dom Byte(KeepOf r ltac:(unfold rows;rewrite !List.in_app_iff;tauto))).
Qed.
End Qc9X.
Module Qc9Y.
Import QZv Qbq3 Qc9O Qc9E Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG QhP Qat Qa9 Qau Qae Qa0 Qdq QbE QaT Qbm QZ QQ QJ Qab QU QT QpZ.
Open Scope N_scope.
Import Qkv QdO QcC QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QaR QaJ QLc Qawl QcF QcC QKz Qax3 Qek.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Q0I Qc9L Qc9P Qc9G QacR Qc9B Qc9A QeB QlO Qld.
Theorem Yhaf {F}(origin s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)br dst key value ret limit(owns:word 64->N->Prop):owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->mapped s ->Y7 s bs tx msg fence first owns ->YAv s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->List.In br(block_rows++[YaL]) ->Yl s bs(record_offset br)=Word dst ->YenE s tx br owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) -> (Yha8 s tx msg owns limit/\YOA origin s) ->YhaL origin s dir limit ->YAv t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) -> (Yha8 t tx msg owns limit/\YOA origin t) /\YhaL origin t dir limit/\ forall h h',Yn s h ->Yn t h' ->w2n h<=w2n h'.
Proof.
intros BsO TxO FenceO M(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds) (h&parts&records&zones&os&fs&index&H&Dir&CatalogB&_&_&Strong&Sep&Name&_&_&IR&IA&_)Bin D Operand ArgD Key Val Run((OldBound&Sides&Idx) &PrevIx) ((h0&b0&t0&z0&Dir0&Low0) &Carry) (_&_&_&_&_&_&_&_& (_&Acc&_) &_).
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
destruct(Ybv s bs _ _ br Block Bin)as(pre&target&post&Old& ((_&Dptr) &Dw&_)).
rewrite D in Dptr;injection Dptr as Di.
set(tail:=post++fresh++warm).
assert(Eq:(old++fresh)++warm=pre++target::tail)by(unfold tail;rewrite Old;repeat rewrite<-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
destruct(YeGA s bs _ _ br CatalogB Bin)as(q&I& (_&Slot) &_).
rewrite D in Slot;injection Slot as Match.
pose proof(Strong q(in_or_app _ _ _(or_introl I))(or_introl I))as Rq.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
assert(q=target)by(apply(Yba s hp hp q target(YaQ s hp q Rq)Rt);congruence);subst q.
assert(FreshPeer:forall r,List.In r fresh ->List.In r(pre++tail) /\Ybl s hp r).
{ intros r InR;assert(Peer:List.In r(pre++tail))by(unfold tail;repeat rewrite in_app_iff;tauto).
exact(conj Peer(proj1(proj1 Gr r(proj2(middle_members pre tail target r)(or_intror Peer))))). }
destruct(YenF s hp tx br owns key owns(pre++tail)target fresh Operand Dw(fun _ _ H=>H)Tx FreshPeer)as(Fit&Q).
destruct(YeGp s t hp owns pre target tail key value ret M ltac:(congruence)Key Val ND Bounds Q Fit Ptr A Max Rq Gr Run)as(top&arrays&P&Al&Span&Origin&Ready&Group&Keep).
assert(W:forall b len a,owns b len ->YD b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Arg:Ya s(strlit "t")(Yo target))by congruence.
assert(SR:forall r,List.In r(fresh++warm) ->Ybl s hp r).
{ intros r J;refine(proj1(proj1 Gr r _));apply in_or_app;right;right;unfold tail;apply in_or_app;now right. }
split.
- assert(IX:YaB t top index).
{ destruct IR as(L&Wd&Wide&Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes index)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros c k x Seg Cell.
destruct(Yh1 _ _ _ _ _ _ Live L Wide c k Seg)as(CL&CK&CE).
refine(Yd7N s t hp target key value ret c k Rq M Ptr Max Arg Key Val CL CK CE _ Run x Cell).
intros d l J;destruct(IA d l c k(or_intror(or_intror(ex_intro _ target(conj(in_or_app _ _ _(or_introl I))J))))Seg);[now right|now left]. }
split.
2:{ refine(Yyw origin s t PrevIx(Yh2k s t hp top index Ptr IR Name P IX _)).
rewrite(YEl s t ret M Run)by(cbn;tauto);exact Name. }
refine(YhaO t tx msg owns limit top fresh warm index OldBound _ _ _ _(YaQ t top index IX)_).
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxO|exact C]]|exact Tx].
intros row J;unfold tx_rows in J;cbn[List.In]in J;repeat destruct J as[<-|J];try contradiction;reflexivity|| (vm_compute;discriminate).
+apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L U];apply(W fence(w2n first-w2n fence)x);[exact FenceO|unfold YD;lia]]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
+intros r J;refine(proj1(proj1 Group r _));apply in_or_app;right;right;unfold tail;apply in_or_app;now right.
+rewrite(YEl s t ret M Run)by(cbn;tauto);exact Name.
+intros r[<-|J];[exact(Idx hp index Name IR)|exact(Sides hp fresh warm Tx Warm SR r J)].
- split.
2:{ intros u v U V;unfold Yn in U,V,P;rewrite Ptr in U;rewrite P in V;injection U as<-;injection V as<-;exact(proj1 Span). }
assert(h0=hp)by(destruct Dir0 as(A0&_);unfold Yn in A0;rewrite Ptr in A0;now injection A0);subst h0.
pose proof(YhZk s hp dir parts b0 records t0 zones z0 Dir Dir0)as Both.
set(ps:=joined_parts parts b0)in*;set(rs:=YhZf records t0)in*;set(zs:=YhZb zones z0)in*.
assert(Read:forall c k,YeW s hp dir ps rs zs c k ->forall x,YD c k x ->memory t x=memory s x).
{ intros c k J x Cell;destruct(Yon s hp dir ps rs zs Both c k J)as(CL&CK&CE).
refine(Yd7N s t hp target key value ret c k Rq M Ptr Max Arg Key Val CL CK CE _ Run x Cell).
intros d l Seg.
destruct(YhZh parts b0 records t0 zones z0 d l(or_introl(Sep target(in_or_app _ _ _(or_introl I))d l Seg)))as(Cover&Rows&Lists).
destruct Both as(_&_&_&_&_&Cat).
exact(YDN s hp dir ps rs zs d l Cat Cover Rows Lists c k J). }
split.
2:{ intros area StartArea;exact(YhZv s t hp top dir ps rs zs Both M Dom Byte P(proj1 Span) (eq_trans Acc(eq_sym(proj1(proj2 Dir))))Read area(Carry area StartArea)). }
exists top,ps,rs,zs;split.
+exact(YqC s t hp top dir ps ps rs zs Both M Dom Byte P(proj1 Span) (or_introl eq_refl)(eq_trans Acc(eq_sym(proj1(proj2 Dir))))Read).
+intros c k J;apply Low0;apply(YhZy s hp dir parts b0 records t0 zones z0 c k Dir0).
exact(YxF s t hp top dir ps ps rs zs Both Read c k J).
Qed.
End Qc9Y.
Module Qc9Z.
Import QZv Qc9M Qc9O Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat Qa9 Qau Qae Qa0 Qdq QaT Qbm QQ QJ Qab QT QN Qag QpZ.
Open Scope N_scope.
Import Qawp Qkv QdO Qb5 QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QaD Qb3 Qaws Qawu Qawn QVv QUI QfA Qbh QaEj Qcq Qawm Qag Qab Qawx Qc9L Qc9P Qc9Q Qc4J Qbj Qax1 Qax0.
Theorem Yhag {F}(origin u w en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit:let bytes:=w2n stop-w2n packet in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Inv:=YOQ bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in mapped u ->w2n msg+176<=w2n packet ->YhaR origin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit(Yj u) ->evaluate(YRh,u)=(None,w) ->Yj en=Yj w ->mapped en/\Inv en/\YhSc en bs tx bw ow/\(Yha8 en tx msg owns limit/\YOA origin en) /\YhaL origin en dir limit/\ (forall top,Yn en top ->limit<=w2n top) /\ (forall a,Yf6 pl bo a ->memory en a=memory origin a).
Proof.
intros bytes owns Inv Mu Gap(Live&Cells& (Side&Orig) &Old&Floor&_&Early)Alloc Fr.
destruct(Ydh u w(Some(strlit "binner"))_ _ Alloc)as(body&ls&rt&rv&t& (vs&Args&Lookup&Tick) &Run&Frame&Loc).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
rewrite(proj1 Mu)in Lookup.
assert(D:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
destruct(YeGk _ _ _ _ _ _ D Lookup)as(-> &K&C).
set(s:=set_locals ls(dec_clock u))in*.
assert(M:mapped s)by exact Mu.
assert(I:Inv s)by exact(Y7J(Yj u)s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live).
destruct(YeGe s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop rv M Gap I K C Run)as(Final&Same).
pose proof(YhSe s t bs tx msg fence first owns bw ow rv M(proj1 I)Cells Run)as Rec.
pose proof(proj1 I)as Groups.
pose proof Groups as(hp&old&fresh&warm&H&A&Hi&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds).
destruct(YeGD s bs tx msg fence first owns Groups)as(h&r&d&ac&sc&H' &_&_&_& (Base&Width&Wide&Rep) &_).
unfold Yn in H,H';rewrite H in H';injection H' as<-.
destruct(YcE s hp _ _ _ _ Rep Base Wide(Yo r)88(or_introl(conj eq_refl eq_refl)))as(_&_&Fit).
destruct(Y6v s t hp 32 32 4 rv M H ltac:(lia)Hi A ltac:(vm_compute;reflexivity)K C Run)as(_&top&End&Al&Size&New).
pose proof(Ybo2 s t hp rv M H Hi Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Names:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intros key InK;pose proof((proj1(forallb_forall _ _))YeGd key InK)as E.
apply Bool.andb_true_iff in E as[Closed Checked];exact(Yao key _ Closed(_,s)(proj1 M)Checked _ _ Run). }
assert(E:Yj en=Yj t)by(now rewrite Fr).
assert(Grow:w2n hp<=w2n top)by lia.
assert(Stop:Yn en top)by(change(Yn(Yj en)top);rewrite E;exact End).
assert(De:memaddrs en=memaddrs u)by exact(eq_trans(f_equal(@memaddrs 64 F)E)Dom).
assert(Be:be en=be u)by exact(eq_trans(f_equal(@be 64 F)E)Byte).
assert(Keys:globals en=globals t)by exact(f_equal(@globals 64 F)E).
assert(Low:forall p n x,88<=w2n p ->24<=n ->w2n p+n<=limit ->YD p n x ->memory en x=memory u x).
{ intros p l x _ _ L Wd;rewrite(f_equal(fun st=>memory st x)E:memory en x=memory t x).
apply Keep;unfold YD in Wd;pose proof(Floor hp H);lia. }
split;[change(mapped(Yj en));rewrite E;exact(YI _ _ _ _ Run M)|].
split;[exact(Y7J t en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Final)|].
split;[change(YhSc(Yj en)bs tx bw ow);rewrite E;exact Rec|].
split.
- destruct Live as(G&h0&_&_&_&_&_&ix&P&_&_&_&_&_&_&Name&_&_&Ix&_).
split.
2:{ refine(Yyw origin(Yj u)en Orig _).
assert(h0=hp)by(change(Yn s h0)in P;unfold Yn in P,H;rewrite H in P;now injection P);subst h0.
exact(YhaB(Yj u)en tx msg owns limit hp top ix H Stop Grow Name Ix Side De Be ltac:(rewrite Keys;exact(Names(Yag false)ltac:(cbn;tauto)))Low). }
exact(YhaQ(Yj u)en bs tx msg fence first owns limit h0 ix G P ltac:(left;left;right;auto)ltac:(left;right;auto)Name Ix Side De Be ltac:(rewrite Keys;exact(Names(Yag false)ltac:(cbn;tauto)))Low).
- split;[exact(YhaN origin(Yj u)en hp top dir limit Mu H Stop Grow De Be ltac:(rewrite Keys;exact(Names(strlit "bal_accounts")ltac:(cbn;tauto)))Low Old)|split].
+intros q Q;unfold Yn in Stop,Q;rewrite Stop in Q;injection Q as<-;exact(N.le_trans _ _ _(Floor hp H)Grow).
+intros x X;exact(eq_trans(f_equal(fun st=>memory st x)E)(eq_trans(Same x X)(Early x X))).
Qed.
End Qc9Z.
Module Qc9a.
Import QZv Qc9R Qc9O Qc9E.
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
Open Scope N_scope.
Import alignment.
Import Qat Qa0 QfS Qae QaD QaT Qa9 QQ QT QJ QaQ QiN QdO Qbm Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaD QT QiN QQ Qab QJ Qae.
Open Scope N_scope.
Import Qbm Qa0 Qa9 QlO Qc4J Qawn Qb3 QfA Qawp.
Local Abbreviation body:=(Yh guestFn_htab_union_into).
Import Qwm Qc9L Qc9P Qb9h.
Import Qc9Q Qc9W Qb9j QKz QpZ Qdr.
Local Abbreviation set_body:=(Yh guestFn_htab_set).
Import Q9B Qc9Y Qc9Z Qc4I.
Theorem Yhah {F}(initial x y z:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h regions old others Src bw ow ret:let bytes:=w2n stop-w2n packet in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Inv:=YOQ bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in let More:=YhaR y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow(w2n h)in mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)x ->reached(Yh guestFn_merge_tx_into_block)x Yuo y ->Yh7 y h regions bs tx arr old others ->YUV y h old others Src bs tx bw ow ->Inv y ->YeB y bw ->w2n msg+176<=w2n packet ->evaluate(Yuo,y)=(Some(panSem.Return ret),z) ->YhaT z bs dir h/\(forall top,Yn z top ->w2n h<=w2n top) /\Yhac z bs arr/\Inv z/\Y69 y z dir/\YOA y z/\forall a,Yf6 pl bo a ->memory z a=memory y a.
Proof.
intros bytes owns Inv More M At Ry Top Seed Live Empty Gap Run.
refine(Yhad initial x y z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h regions old others Src bw ow ret M At Ry Top Seed Live Empty _ Run).
intros u w en fin new bw0 ow0 key rv Mu Start<- <- Hp B T Alloc Frame Row Tab K V StoreRun Values.
destruct(Yhag y u w en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow(w2n h)Mu Gap Start Alloc Frame)as(Me&Before&Cells&Side&Old&Limit&Early).
assert(Key:YiB en ow key).
{ change(YiB(Yj en)ow key);rewrite Frame;exact Row. }
destruct(YhSb en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow key new rv Me Before(proj1 Cells)(proj2 Cells)Key Tab K V StoreRun)as(After&Same).
pose proof(YhSd en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow key new rv Me Before Cells Key Tab K V StoreRun)as Rec.
destruct(Yhaf y en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(Build_record_table 32 20 24 32)bw key new rv(w2n h)owns ltac:(left;left;left;left;auto)ltac:(left;left;right;auto)ltac:(left;right;auto)Me(proj1 Before)(proj2 Before)ltac:(apply in_or_app;left;cbn[block_rows List.In];tauto)(proj1 Cells)ltac:(right;exists(Build_record_table 32 20 24 8),ow;split;[cbn[tx_rows List.In];tauto|exact(conj eq_refl(conj(proj2 Cells)Key))])Tab K V StoreRun Side Old(proj2 After))as((SideT&TraceT) &OldT&Grow).
destruct Start as(_&_&_&_&Floor&Term&_).
pose proof(Floor new Hp)as Age.
pose proof After as(G&hp&_&_&_&_&_&ix&H&_&_&_&_&_&_&Name&_&_&Ix&_).
split;[exact Age|].
split;[exact(Y7J fin(Yj fin)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl After)|split;[exact Rec|split]].
- split;[|exact(Yyw y fin(Yj fin)TraceT(YAG _ _ eq_refl))].
exact(YhaQ fin(Yj fin)bs tx msg fence first owns(w2n h)hp ix G H ltac:(left;left;right;auto)ltac:(left;right;auto)Name Ix SideT eq_refl eq_refl eq_refl ltac:(intros;reflexivity)).
- split;[exact(YhaN y fin(Yj fin)hp hp dir(w2n h) (YI _ _ _ _ StoreRun Me)H H(N.le_refl _)eq_refl eq_refl eq_refl ltac:(intros;reflexivity)OldT)|].
split;[|split].
+destruct(proj1 Before)as(h0&_&_&_&Ptr&_).
intros q Q;exact(N.le_trans _ _ _(Limit h0 Ptr)(Grow h0 q Ptr Q)).
+exact(Values _ Term Age).
+intros a A;exact(eq_trans(Same a A)(Early a A)).
Qed.
End Qc9a.
Module Qc9b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QGd Qbm QZ QT QU Qaa Qgo QKz QQ Qax3 Qek QcF Qawl QaJ QaR Qau QLc Qat QhP Qb9j QaT Qae QbE Qa0 Qfu QcU QcC.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Q0I.
Theorem Yhai {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)br dst key value ret(owns:word 64->N->Prop):owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->mapped s ->Y7 s bs tx msg fence first owns ->YAv s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->List.In br(block_rows++[YaL]) ->Yl s bs(record_offset br)=Word dst ->YenE s tx br owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->record_offset br<>72 ->YcB s bs ->YcB t bs.
Proof.
intros BsO TxO FenceO M(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds) (h&parts&records&zones&os&fs&index&H&_&CatalogB&_&_&Strong&_)Bin D Operand ArgD Key Val Run.
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
destruct(Ybv s bs _ _ br Block Bin)as(pre&target&post&Old& ((Ddom&Dptr) &Dw&_)).
rewrite D in Dptr;injection Dptr as Di.
set(tail:=post++fresh++warm).
assert(Eq:(old++fresh)++warm=pre++target::tail)by(unfold tail;rewrite Old;repeat rewrite<-app_assoc;reflexivity).
assert(NDold:List.NoDup(map Yo old)).
{ rewrite List.map_app in ND;apply List.NoDup_app_remove_r in ND.
rewrite List.map_app in ND;exact(List.NoDup_app_remove_r _ _ ND). }
rewrite Eq in Gr,ND.
destruct(YeGA s bs _ _ br CatalogB Bin)as(q&I& (_&Slot) &_).
rewrite D in Slot;injection Slot as Match.
pose proof(Strong q(in_or_app _ _ _(or_introl I))(or_introl I))as Rq.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
assert(q=target)by(apply(Yba s hp hp q target(YaQ s hp q Rq)Rt);congruence);subst q;clear I.
assert(FreshPeer:forall r,List.In r fresh ->List.In r(pre++tail) /\Ybl s hp r).
{ intros r InR;assert(Peer:List.In r(pre++tail))by(unfold tail;repeat rewrite in_app_iff;tauto).
exact(conj Peer(proj1(proj1 Gr r(proj2(middle_members pre tail target r)(or_intror Peer))))). }
destruct(YenF s hp tx br owns key owns(pre++tail)target fresh Operand Dw(fun _ _ H=>H)Tx FreshPeer)as(Fit&Q).
destruct(YeGp s t hp owns pre target tail key value ret M ltac:(congruence)Key Val ND Bounds Q Fit Ptr A Max Rq Gr Run)as(top&arrays&P&Al&Span&Origin&Ready&Group&Keep).
assert(W:forall b len a,owns b len ->YD b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
intros Off(h0&item&Entry&Slot&R&Size).
unfold Yn in Entry;rewrite Ptr in Entry;injection Entry as<-.
assert(In:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ _ _ Block In)as(xs&r&ys&E&Sq&_).
assert(Member:List.In r old)by(rewrite E;apply in_elt).
assert(Ir:List.In r(pre++target::tail))by(rewrite<-Eq;apply in_or_app;left;apply in_or_app;auto).
assert(Id:item=r).
{ apply(Yba s hp hp item r(proj1 R)(proj1(proj1 Gr r Ir))).
pose proof(proj2 Sq)as Qs;pose proof(proj2 Slot)as V;cbn[YaL record_offset]in Qs;congruence. }
subst item.
assert(Ne:Yo target<>Yo r).
{ refine(Yf3m s bs _ old Block NDold br YaL _ _ Bin In Off _ Sq).
split;[exact Ddom|congruence]. }
assert(Peers:List.In r(pre++tail)).
{ apply in_app_or in Ir as[I0|[I0|I0]];[apply in_or_app;auto|congruence|apply in_or_app;auto]. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(L:YaT t hp r).
{ apply(Yfc s t hp r R Dom Byte).
intros b len x Seg C;apply(Keep b len x);[right;exists r;auto|exact C]. }
assert(J:List.In r(pre++Yd7 target arrays::tail)).
{ apply in_app_or in Peers;apply in_or_app;cbn[List.In];tauto. }
exists top,r;split;[exact P|split;[|exact(conj(conj(proj1(proj1 Group r J))(proj2 L))Size)]].
split;[rewrite Dom;exact(proj1 Slot)|].
unfold Yl;rewrite(W bs 80 _ BsO);[exact(proj2 Slot)|].
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qc9b.
Module Qc9c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qbm QZ QT QU Qaa Qgo Qb9b QQ Qwm QJ Qab QcF QN Qau Qat QG QaT Qae QbE Qfu QcU QcC.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Import extra.
Import asm.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
  Theorem Yhaj {F}(initial s en fin t:state 64 F)hp owns bs ts arr old o1 dst o2 src rv:mapped initial ->reached QG.entry_call initial union_body en ->Yj en=Yj s ->Yj t=Yj fin ->Ya en(strlit "src")(Yo src) ->Ya en(strlit "dst")(Yo dst) ->List.In src(old++o1++o2) ->Yaw src=Yaw dst ->YaB s hp dst ->Yh7 s hp owns bs ts arr old(o1++dst::o2) ->evaluate(union_body,en)=(Some(panSem.Return rv),fin) ->YcB s bs ->YcB t bs.
Proof.
intros M Root Fen Ft Src Dst Peer Width ReadyD Top Run(h&item&Entry&Slot&R&Size).
destruct(Yf35 initial s en fin t hp owns bs ts arr old o1 dst o2 src rv M Root Fen Ft Src Dst Peer Width ReadyD Top Run)as(top&a&Grow& (P&_&_&_&_&_&_&Post&_) &_&Keep).
destruct Top as(Ptr&_&_&_&_&Block&_&_&Gr&_&_&Bounds&_&_&_&O&_).
unfold Yn in Entry,Ptr;rewrite Ptr in Entry;injection Entry as<-.
assert(In:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ _ _ Block In)as(xs&r&ys&E&Sq&_).
assert(Member:List.In r old)by(rewrite E;apply in_elt).
assert(Id:item=r).
{ apply(Yba s hp hp item r(proj1 R)(proj1(proj1 Gr r(in_or_app _ _ _(or_introl Member))))).
pose proof(proj2 Sq)as Q;pose proof(proj2 Slot)as V;cbn[YaL record_offset]in Q;congruence. }
subst item.
destruct(evaluate_invariants _ _ _ _ Run)as(D0&_&B0&_).
assert(Dom:memaddrs t=memaddrs s)by(change(memaddrs(Yj t)=memaddrs(Yj s));rewrite Ft,<-Fen;exact D0).
assert(Byte:be t=be s)by(change(be(Yj t)=be(Yj s));rewrite Ft,<-Fen;exact B0).
assert(L:YaT t hp r).
{ apply(Yfc s t hp r R Dom Byte).
intros b len x Seg C;apply(Keep b len x);[right;exists r;split;[apply in_or_app;auto|exact Seg]|exact C]. }
exists top,r;split;[exact P|split;[|exact(conj(conj(YaQ t top r(Post r Member))(proj2 L))Size)]].
split;[rewrite Dom;exact(proj1 Slot)|].
unfold Yl;rewrite(Keep bs 80 _(or_introl O));[exact(proj2 Slot)|].
pose proof(Bounds bs 80 O);unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qc9c.
Module Qc9d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaD Qas QZ QlN QT QaEj Qb3 Qaa Qawx Qawn Qgo QQ Qax0 Qax1 Qc9Q Qc4J Qab Qcq Qbj Qawm Qbh QN Qau Qat Qae Qfu.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Theorem Yhak {F}(origin u w en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit:let bytes:=w2n stop-w2n packet in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Inv:=@YOQ F bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in mapped u ->w2n msg+176<=w2n packet ->YhaR origin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow limit(Yj u) ->evaluate(YRh,u)=(None,w) ->Yj en=Yj w ->YcB u bs ->YcB en bs.
Proof.
intros bytes owns Inv Mu Gap(Live&Cells&Side&Old&Floor&_&Early)Alloc Fr.
destruct(Ydh u w(Some(strlit "binner"))_ _ Alloc)as(body&ls&rt&rv&t& (vs&Args&Lookup&Tick) &Run&Frame&Loc).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
rewrite(proj1 Mu)in Lookup.
assert(D:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
destruct(YeGk _ _ _ _ _ _ D Lookup)as(-> &K&C).
set(s:=set_locals ls(dec_clock u))in*.
assert(M:mapped s)by exact Mu.
assert(I:Inv s)by exact(Y7J(Yj u)s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live).
destruct(YeGe s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop rv M Gap I K C Run)as(Final&Same).
pose proof(YhSe s t bs tx msg fence first owns bw ow rv M(proj1 I)Cells Run)as Rec.
pose proof(proj1 I)as Groups.
pose proof Groups as(hp&old&fresh&warm&H&A&Hi&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds).
destruct(YeGD s bs tx msg fence first owns Groups)as(h&r&d&ac&sc&H' &_&_&_& (Base&Width&Wide&Rep) &_).
unfold Yn in H,H';rewrite H in H';injection H' as<-.
destruct(YcE s hp _ _ _ _ Rep Base Wide(Yo r)88(or_introl(conj eq_refl eq_refl)))as(_&_&Fit).
destruct(Y6v s t hp 32 32 4 rv M H ltac:(lia)Hi A ltac:(vm_compute;reflexivity)K C Run)as(_&top&End&Al&Size&New).
pose proof(Ybo2 s t hp rv M H Hi Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
intro Link.
apply(Yov t en bs ltac:(now rewrite Fr)).
destruct(Yov u s bs eq_refl Link)as(h0&item&P0&Slot&R&W).
unfold Yn in P0;rewrite H in P0;injection P0 as<-.
exists top,item;split;[exact End|split].
- split;[rewrite Dom;exact(proj1 Slot)|].
unfold Yl;rewrite Keep;[exact(proj2 Slot)|].
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split;[|exact W].
apply(YrR t hp top item ltac:(lia)).
apply(Yfc s t hp item R Dom Byte).
intros b len x Seg Cx.
destruct(proj1 R)as(Bi&_&Si&Ri).
pose proof(YcE s hp _ _ _ _ Ri Bi Si b len Seg).
apply Keep;unfold YD in Cx;lia.
Qed.
End Qc9d.
Module Qc9e.
Import QZv Qc9O.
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
Import QaD Qbm Qc9b Qas QT QpZ Qdr Qb3 Qawn Qgo QKz Qc9c QQ Qc9d Qc9W Qc9Z Qc9Q Q9B Qc9Y Qc9P Qc4J Qwm QJ Qab QG Qc64 Qb9g Qc4I Qb9j QaT Qae Qa0.
Open Scope N_scope.
Import alignment.
Import Base.
Import words alignment.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_htab_union_into).
Local Abbreviation set_body:=(Yh guestFn_htab_set).
Theorem Yhal {F}(initial x y z:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h regions old others Src bw ow ret:let bytes:=w2n stop-w2n packet in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Inv:=YOQ bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes in let More:=YhaR y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow(w2n h)in mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)x ->reached(Yh guestFn_merge_tx_into_block)x Yuo y ->Yh7 y h regions bs tx arr old others ->YUV y h old others Src bs tx bw ow ->Inv y ->YeB y bw ->w2n msg+176<=w2n packet ->evaluate(Yuo,y)=(Some(panSem.Return ret),z) ->YcB y bs ->YcB z bs.
Proof.
intros bytes owns Inv More M At Ry Top Seed Live Empty Gap Run Link.
pose proof Top as(Ptr&_).
pose proof Seed as(Cb&Co&_).
assert(Init:More(Yj y)).
{ pose proof(Y7J y(Yj y)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live)as Ly.
destruct(YZM y h regions bs tx arr old others bw Top Cb)as(rb&I&Addr&Sz&Rb).
split;[exact Ly|split;[exact(conj Cb Co)|]].
destruct Ly as(G&hp&parts&records&zones&os&fs&ix&H&Dir&_&_&_&_&_&Name&_&_&Ix&_).
assert(hp=h)by(change(Yn y hp)in H;unfold Yn in Ptr,H;rewrite Ptr in H;now injection H);subst hp.
split;[exact(conj(YhaP _ _ _ _ _ _ _ h ix G H Name Ix)(YAG y(Yj y)eq_refl))|].
split;[exact(YhaM y(Yj y)_ _ _ _ _ eq_refl Dir)|split].
- intros q Q;unfold Yn in Q,H;rewrite H in Q;injection Q as<-;lia.
- split;[|intros;reflexivity].
rewrite<-Addr in Empty|-*;exact(proj1(YhV2 y h rb _ _ Rb Empty)). }
clear Ptr. set(J:=fun st=>More st/\YcB st bs).
assert(End:J(Yj z)).
{ refine(Yhaa initial x y z h regions bs tx arr old others Src bw ow ret J(w2n h)M At Ry Top Seed(conj Init(Yov y(Yj y)bs eq_refl Link))_ _ _ Run).
- intros w v(V&_)E _;injection E as<-.
exact(Yhab y(Yj w)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow _ V).
- intros u w en fin new b o key rv Mu(Start&Li)B0 O0;injection B0 as<-;injection O0 as<-.
intros Hp B T Alloc Frame Row Tab K V StoreRun Values.
destruct(Yhag y u w en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow(w2n h)Mu Gap Start Alloc Frame)as(Me&Before&Cells&Side&Old&Limit&Early).
assert(Key:YiB en ow key).
{ change(YiB(Yj en)ow key);rewrite Frame;exact Row. }
assert(ReadIx:YcB(Yj fin)bs).
{ apply(Yov fin(Yj fin)bs eq_refl).
refine(Yhai en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(Build_record_table 32 20 24 32)bw key new rv owns ltac:(left;left;left;left;auto)ltac:(left;left;right;auto)ltac:(left;right;auto)Me(proj1 Before)(proj2 Before)ltac:(apply in_or_app;left;cbn[block_rows List.In];tauto)(proj1 Cells)ltac:(right;exists(Build_record_table 32 20 24 8),ow;split;[cbn[tx_rows List.In];tauto|exact(conj eq_refl(conj(proj2 Cells)Key))])Tab K V StoreRun ltac:(discriminate)_).
exact(Yhak y u w en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow(w2n h)Mu Gap Start Alloc Frame(Yov(Yj u)u bs eq_refl Li)). }
assert(Step:w2n h<=w2n new/\More(Yj fin)).
{
destruct(YhSb en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow key new rv Me Before(proj1 Cells)(proj2 Cells)Key Tab K V StoreRun)as(After&Same).
pose proof(YhSd en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow key new rv Me Before Cells Key Tab K V StoreRun)as Rec.
destruct(Yhaf y en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(Build_record_table 32 20 24 32)bw key new rv(w2n h)owns ltac:(left;left;left;left;auto)ltac:(left;left;right;auto)ltac:(left;right;auto)Me(proj1 Before)(proj2 Before)ltac:(apply in_or_app;left;cbn[block_rows List.In];tauto)(proj1 Cells)ltac:(right;exists(Build_record_table 32 20 24 8),ow;split;[cbn[tx_rows List.In];tauto|exact(conj eq_refl(conj(proj2 Cells)Key))])Tab K V StoreRun Side Old(proj2 After))as((SideT&TraceT) &OldT&Grow).
destruct Start as(_&_&_&_&Floor&Term&_).
pose proof(Floor new Hp)as Age.
pose proof After as(G&hp&_&_&_&_&_&ix&H&_&_&_&_&_&_&Name&_&_&Ix&_).
split;[exact Age|].
split;[exact(Y7J fin(Yj fin)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl After)|split;[exact Rec|split]].
- split;[|exact(Yyw y fin(Yj fin)TraceT(YAG _ _ eq_refl))].
exact(YhaQ fin(Yj fin)bs tx msg fence first owns(w2n h)hp ix G H ltac:(left;left;right;auto)ltac:(left;right;auto)Name Ix SideT eq_refl eq_refl eq_refl ltac:(intros;reflexivity)).
- split;[exact(YhaN y fin(Yj fin)hp hp dir(w2n h) (YI _ _ _ _ StoreRun Me)H H(N.le_refl _)eq_refl eq_refl eq_refl ltac:(intros;reflexivity)OldT)|].
split;[|split].
+destruct(proj1 Before)as(h0&_&_&_&Ptr&_).
intros q Q;exact(N.le_trans _ _ _(Limit h0 Ptr)(Grow h0 q Ptr Q)).
+exact(Values _ Term Age).
+intros a A;exact(eq_trans(Same a A)(Early a A)).
}
exact(conj(proj1 Step)(conj(proj2 Step)ReadIx)).
- intros st en fin hp os o1 dst o2 src rv Site Frame S D Peer Width Ready Tx Body Age(A&I).
split;[exact(YhaS initial y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop bw ow _ st en fin hp regions os o1 dst o2 src rv M Site Frame S D Peer Width Ready Tx Body Age A)|].
exact(Yhaj initial st en fin(Yj fin)hp regions bs tx arr os o1 dst o2 src rv M Site Frame eq_refl S D Peer Width Ready Tx Body(Yov(Yj st)st bs eq_refl I)). }
exact(Yov(Yj z)z bs eq_refl(proj2 End)).
Qed.
End Qc9e.
Module Qc9f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaD Qbm Qas QZ QT QU Qb3 Qaa Qgo QQ QBC QJ QcF Qawl QaR Qau QLc Qat QG Qb9j QaT Qae QbE Qa0 Qfu QcU QcC.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Theorem Yham {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src ret:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped initial ->reached QG.entry_call initial union_body s ->Y7 s bs tx msg fence first owns ->YAv s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->List.In br(block_rows++[YaL]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->Yl s bs(record_offset br)=Word dst ->Yl s tx(record_offset tr)=Word src ->Ya s(strlit "dst")dst ->Ya s(strlit "src")src ->evaluate(union_body,s)=(Some(panSem.Return ret),t) ->record_offset br<>72 ->YcB s bs ->YcB t bs.
Proof.
intros owns M At(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds) (h&parts&records&zones&os&fs&index&H&_&CatalogB&_&_&Strong&_)Bin Tin Width D S ArgD ArgS Run.
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
destruct(Ybv s bs _ _ br Block Bin)as(pre&target&post&Old& ((Ddom&Dptr) &Dw&_)).
destruct(Ybv s tx _ _ tr Tx Tin)as(before&source&after&Fresh& ((_&Sptr) &Sw&_)).
rewrite D in Dptr;injection Dptr as Di;rewrite S in Sptr;injection Sptr as Si.
set(tail:=post++fresh++warm).
assert(Eq:(old++fresh)++warm=pre++target::tail)by(unfold tail;rewrite Old;repeat rewrite<-app_assoc;reflexivity).
assert(Peer:List.In source(pre++tail))by(unfold tail;rewrite Fresh;repeat rewrite in_app_iff;cbn[List.In];tauto).
assert(NDold:List.NoDup(map Yo old)).
{ rewrite List.map_app in ND;apply List.NoDup_app_remove_r in ND.
rewrite List.map_app in ND;exact(List.NoDup_app_remove_r _ _ ND). }
rewrite Eq in Gr,ND.
destruct(YeGA s bs _ _ br CatalogB Bin)as(q&I& (_&Slot) &_).
rewrite D in Slot;injection Slot as Match.
pose proof(Strong q(in_or_app _ _ _(or_introl I))(or_introl I))as Rq.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
assert(q=target)by(apply(Yba s hp hp q target(YaQ s hp q Rq)Rt);congruence);subst q;clear I.
destruct(YeGS initial s t hp owns pre target tail source ret M At ltac:(congruence)ltac:(congruence)Peer ltac:(congruence)ND Bounds Ptr A Max Rq Gr Run)as(top&arrays&P&Al&Span&Origin&Ready&Group&Keep).
assert(W:forall b len a,owns b len ->YD b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
intros Off(h0&item&Entry&Slot&R&Size).
unfold Yn in Entry;rewrite Ptr in Entry;injection Entry as<-.
assert(In:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ _ _ Block In)as(xs&r&ys&E&Sq&_).
assert(Member:List.In r old)by(rewrite E;apply in_elt).
assert(Ir:List.In r(pre++target::tail))by(rewrite<-Eq;apply in_or_app;left;apply in_or_app;auto).
assert(Id:item=r).
{ apply(Yba s hp hp item r(proj1 R)(proj1(proj1 Gr r Ir))).
pose proof(proj2 Sq)as Q;pose proof(proj2 Slot)as V;cbn[YaL record_offset]in Q;congruence. }
subst item.
assert(Ne:Yo target<>Yo r).
{ refine(Yf3m s bs _ old Block NDold br YaL _ _ Bin In Off _ Sq).
split;[exact Ddom|congruence]. }
assert(Peers:List.In r(pre++tail)).
{ apply in_app_or in Ir as[I0|[I0|I0]];[apply in_or_app;auto|congruence|apply in_or_app;auto]. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(L:YaT t hp r).
{ apply(Yfc s t hp r R Dom Byte).
intros b len x Seg C;apply(Keep b len x);[right;exists r;auto|exact C]. }
assert(J:List.In r(pre++Yd7 target arrays::tail)).
{ apply in_app_or in Peers;apply in_or_app;cbn[List.In];tauto. }
exists top,r;split;[exact P|split;[|exact(conj(conj(proj1(proj1 Group r J))(proj2 L))Size)]].
split;[rewrite Dom;exact(proj1 Slot)|].
unfold Yl;rewrite(W bs 80 _ ltac:(left;left;left;left;auto));[exact(proj2 Slot)|].
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qc9f.
Module Qc9g.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaD QVv Qbm Qc9f Qas QZ QT QpZ Qb3 Qawn Qgo QQ Qaf QJ Qab Qat QG QaT QbE QUI.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Theorem Yhan {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop off:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Inv:=YOQ bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)in mapped initial ->reached QG.entry_call initial(YNB off)s ->List.In off[24;8;40;16;48] ->Inv s ->evaluate(YNB off,s)=(None,t) ->YcB s bs ->YcB t bs.
Proof.
intros owns Inv M At Off Init Run.
destruct Init as[Groups Catalog].
pose proof Groups as(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds).
destruct(YeGX off Off)as(br&tr&Br&Tr&Bo&To&Width).
assert(Brow:List.In br(block_rows++[YaL]))by(apply in_or_app;auto).
destruct(Ybv s bs _ _ br Block Brow)as(pre&target&post&_& (DS&_)).
destruct(Ybv s tx _ _ tr Tx Tr)as(pre1&source&post1&_& (SS&_)).
rewrite Bo in DS;rewrite To in SS.
destruct(YcQW s t off bs tx(Yo source)(Yo target)(YN _ _(proj1 M)_ _ At)Bs Ts DS SS Run)as(en&end_&val&Edge&Dst&Src&Entry&Body&Exit).
pose proof(Y7J s en bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet _ Entry(conj Groups Catalog))as[Ge Ce].
assert(De:Yl en bs(record_offset br)=Word(Yo target))by(change(Yl(Yj en)bs(record_offset br)=Word(Yo target));rewrite Entry,Bo;exact(proj2 DS)).
assert(Se:Yl en tx(record_offset tr)=Word(Yo source))by(change(Yl(Yj en)tx(record_offset tr)=Word(Yo source));rewrite Entry,To;exact(proj2 SS)).
pose proof(reached_child _ _ _ _ _ _ At Edge)as Site.
intro Link.
assert(Ne:record_offset br<>72).
{ rewrite Bo;cbn[List.In]in Off;repeat destruct Off as[<-|Off];[discriminate|discriminate|discriminate|discriminate|discriminate|contradiction]. }
apply(Yov end_ t bs Exit).
exact(Yham initial en end_ bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr _ _ val M Site Ge Ce Brow Tr Width De Se Dst Src Body Ne(Yov s en bs Entry Link)).
Qed.
End Qc9g.
Module Qc9h.
Import QZv Qc9N Qae Qc9R Q9B Qc9E Qc9F Qbw Qb3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qae QlO QfA QY Qab QQ QG QT QN QJ Qat.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import panLang.
Import Qawn.
Import QpZ QaX Qawv QaD Qas.
  Import QaT Qc9X Qc9a Qb9j Qwm Qdr Qc9e Qc9g Qgo.
Theorem Yhao {F}(initial x y z:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ret hp regions old others Src bw ow:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Inv:=YOQ bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)in mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)x ->follows_route Yex6(Yh guestFn_merge_tx_into_block)x Yuo y ->evaluate(Yuo,y)=(Some(panSem.Return ret),z) ->w2n msg+176<=w2n packet ->Inv x ->Yh7 x hp regions bs tx arr old others ->YUV x hp old others Src bs tx bw ow ->YeB x bw -> (YcB x bs ->YcB z bs) /\ (exists bound,w2n hp<=w2n bound/\YhaT z bs dir bound/\forall top,Yn z top ->w2n bound<=w2n top) /\ Yhac z bs arr/\Inv z/\Y69 x z dir/\YOA x z/\forall a,Yf6 pl bo a ->memory z a=memory x a.
Proof.
intros owns Inv M At Route Run Room G0 T0 F0 Empty0.
pose proof At as At0;pose proof(YdD _ _ _ _ _ Route)as Ry.
pose proof(reached_trans _ _ _ _ _ _ At(YdD _ _ _ _ _ Route))as Site.
rewrite installed_union_order in At,Route;cbn[fold_right YT1]in At,Route.
destruct Route as(q1&u1&D1&E1&q2&u2&D2&E2&q3&u3&D3&E3&q4&u4&D4&E4&q5&u5&D5&E5&Q& <-).
cbn[descend]in D1;injection D1 as<-.
destruct(YOo initial x u1 24 _ _ At E1 eq_refl ltac:(vm_compute;discriminate))as(A1&R1).
destruct(YeGZ initial x u1 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 24 M A1 ltac:(cbn[List.In];tauto)G0 R1)as(G1&K1).
pose proof(reached_child _ _ _ _ _ _ At E1)as At1.
cbn[descend]in D2;injection D2 as<-.
destruct(YOo initial u1 u2 8 _ _ At1 E2 eq_refl ltac:(vm_compute;discriminate))as(A2&R2).
destruct(YeGZ initial u1 u2 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 8 M A2 ltac:(cbn[List.In];tauto)G1 R2)as(G2&K2).
pose proof(reached_child _ _ _ _ _ _ At1 E2)as At2.
cbn[descend]in D3;injection D3 as<-.
destruct(YOo initial u2 u3 40 _ _ At2 E3 eq_refl ltac:(vm_compute;discriminate))as(A3&R3).
destruct(YeGZ initial u2 u3 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 40 M A3 ltac:(cbn[List.In];tauto)G2 R3)as(G3&K3).
pose proof(reached_child _ _ _ _ _ _ At2 E3)as At3.
cbn[descend]in D4;injection D4 as<-.
destruct(YOo initial u3 u4 16 _ _ At3 E4 eq_refl ltac:(vm_compute;discriminate))as(A4&R4).
destruct(YeGZ initial u3 u4 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 16 M A4 ltac:(cbn[List.In];tauto)G3 R4)as(G4&K4).
pose proof(reached_child _ _ _ _ _ _ At3 E4)as At4.
cbn[descend]in D5;injection D5 as<-.
destruct(YOo initial u4 u5 48 _ _ At4 E5 eq_refl ltac:(vm_compute;discriminate))as(A5&R5).
destruct(YeGZ initial u4 u5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 48 M A5 ltac:(cbn[List.In];tauto)G4 R5)as(G5&K5).
destruct(Yhae initial x u1 hp regions bs tx arr old others 24(Build_record_table 24 52 56 128)(Build_record_table 24 52 56 32)Src bw ow M A1 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T0 F0 Empty0 R1)as(h1&o1&L1&T1&F1&Empty1).
destruct(Yhae initial u1 u2 h1 regions bs tx arr o1 others 8(Build_record_table 8 20 24 128)(Build_record_table 8 20 24 32)Src bw ow M A2 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T1 F1 Empty1 R2)as(h2&o2&L2&T2&F2&Empty2).
destruct(Yhae initial u2 u3 h2 regions bs tx arr o2 others 40(Build_record_table 40 52 56 32)(Build_record_table 40 52 56 8)Src bw ow M A3 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T2 F2 Empty2 R3)as(h3&o3&L3&T3&F3&Empty3).
destruct(Yhae initial u3 u4 h3 regions bs tx arr o3 others 16(Build_record_table 16 20 24 128)(Build_record_table 16 20 24 32)Src bw ow M A4 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T3 F3 Empty3 R4)as(h4&o4&L4&T4&F4&Empty4).
destruct(Yhae initial u4 u5 h4 regions bs tx arr o4 others 48(Build_record_table 48 32 32 32)(Build_record_table 48 32 32 8)Src bw ow M A5 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T4 F4 Empty4 R5)as(h5&o5&L5&T5&F5&Empty5).
split.
{ intro Index0.
pose proof(Yhan initial x u1 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 24 M A1 ltac:(cbn[List.In];tauto)G0 R1 Index0)as Index1.
pose proof(Yhan initial u1 u2 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 8 M A2 ltac:(cbn[List.In];tauto)G1 R2 Index1)as Index2.
pose proof(Yhan initial u2 u3 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 40 M A3 ltac:(cbn[List.In];tauto)G2 R3 Index2)as Index3.
pose proof(Yhan initial u3 u4 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 16 M A4 ltac:(cbn[List.In];tauto)G3 R4 Index3)as Index4.
pose proof(Yhan initial u4 u5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 48 M A5 ltac:(cbn[List.In];tauto)G4 R5 Index4)as Index5.
exact(Yhal initial x u5 z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h5 regions o5 others Src bw ow ret M At0 Ry T5 F5 G5 Empty5 Room Run Index5). }
destruct(Yhah initial x u5 z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h5 regions o5 others Src bw ow ret M At0 Ry T5 F5 G5 Empty5 Room Run)as(Frontier&FinalBound&Band&Final&Carry&Trace&K).
split;[exists h5;split;[lia|exact(conj Frontier FinalBound)]|].
split;[exact Band|].
split;[exact Final|split].
{ intros area Areas0.
pose proof(YhZx initial x u1 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 24 M A1 ltac:(cbn[List.In];tauto)G0 R1 area Areas0)as Areas1.
pose proof(YhZx initial u1 u2 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 8 M A2 ltac:(cbn[List.In];tauto)G1 R2 area Areas1)as Areas2.
pose proof(YhZx initial u2 u3 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 40 M A3 ltac:(cbn[List.In];tauto)G2 R3 area Areas2)as Areas3.
pose proof(YhZx initial u3 u4 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 16 M A4 ltac:(cbn[List.In];tauto)G3 R4 area Areas3)as Areas4.
pose proof(YhZx initial u4 u5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 48 M A5 ltac:(cbn[List.In];tauto)G4 R5 area Areas4)as Areas5.
exact(Carry area Areas5). }
split.
{
pose proof(YhaD initial x u1 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 24 M A1 ltac:(cbn[List.In];tauto)G0 R1)as O1.
pose proof(YhaD initial u1 u2 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 8 M A2 ltac:(cbn[List.In];tauto)G1 R2)as O2.
pose proof(YhaD initial u2 u3 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 40 M A3 ltac:(cbn[List.In];tauto)G2 R3)as O3.
pose proof(YhaD initial u3 u4 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 16 M A4 ltac:(cbn[List.In];tauto)G3 R4)as O4.
pose proof(YhaD initial u4 u5 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop 48 M A5 ltac:(cbn[List.In];tauto)G4 R5)as O5.
exact(Yyw x u1 z O1(Yyw u1 u2 z O2(Yyw u2 u3 z O3(Yyw u3 u4 z O4(Yyw u4 u5 z O5 Trace))))). }
intros a W;now rewrite(K a W),(K5 a W),(K4 a W),(K3 a W),(K2 a W),(K1 a W).
Qed.
Theorem Yhap {F}(initial x y z:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ret hp regions old others Src bw ow:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Inv:=YOQ bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)in mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)x ->follows_route Yex6(Yh guestFn_merge_tx_into_block)x Yuo y ->evaluate(Yuo,y)=(Some(panSem.Return ret),z) ->w2n msg+176<=w2n packet ->Inv x ->Yh7 x hp regions bs tx arr old others ->YUV x hp old others Src bs tx bw ow ->YeB x bw -> (YcB x bs ->YcB z bs) /\ Inv z/\Y69 x z dir/\YOA x z/\forall a,Yf6 pl bo a ->memory z a=memory x a.
Proof.
intros owns Inv M At Route Run Room G T Seed Empty.
destruct(Yhao initial x y z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ret hp regions old others Src bw ow M At Route Run Room G T Seed Empty)as(Index&_&_&Rest).
exact(conj Index Rest).
Qed.
End Qc9h.
Module Qc9i.
Import QZv Qc9E Qc9F.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qat QZ Qae QJ QQ QbY Qab Qh5 Qaz QhN QN QT QaX QvP QG.
Import finite_map.
Import string.
Import mlstring.
Import Qa9 Qkk QuJ QcC QcF Qbm Qaz QaT Qat QhN QJ Qef.
Import alignment.
Import Q2U QaJ QuJ.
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
Import QN QT QQ QaQ QiF Qef QJ Qnj QG Qha QgV Qdr Qae Qkb Qab.
Import alignment.
Import QiP QmI Qpi Qpj QZ.
Import QrA QZ4 QZI QaNF Qok Qkb QNJ QpZ Qa0 Qa9 Qat Qbm QaT QaX QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import Qwm QdB QQf QhN Qaz.
Import Qyg Qr3 Qc63 QuJ.
Import QJG Qb9j Qc64 Qtz Qdr.
Import Qc65 Qc66 QaR QJ2 Qyq Qlq Qpl Qae.
Definition merge_records(bs tx b:word 64)(n:N):=(b=bs/\n=80) \/ (b=tx/\n=72).
Import Qc5p QB8 QvS QB5 QbpE QcF Qa9 Qc67 Qc69 QlC QfO Qc9h Qawn QaD Qb3 Qas QfA Qlq Qgo QeK.
Definition merge_protected(bs tx:word 64)(extra:word 64->N->Prop) (b:word 64)k:=merge_records bs tx b k \/ (b=n2w 88/\k=w2n bs+80-88) \/extra b k.
Import QLc.
Theorem Yhaq {F}(initial s z:state 64 F)ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X(extra:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let bytes:=w2n stop-w2n packet in w2n msg+176<=w2n packet ->mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)s ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YlV X s dir packet) ->Yc3 s bs tx buf arr msg owns X ->YX4 s bs tx sources ->Yll s bs bo buf(Yc9 sources) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->owns bs 80 ->owns tx 72 ->88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->Ye3 s bs arr ->Yb7 s tx ->Yhu s tx hp0 outer sources ->Yhf s hp0 sources X -> (forall r,List.In r sources ->w2n tx+72<=w2n(Yo r)) -> (forall r q,List.In r sources ->List.In q sources ->Yo r<>Yo q ->Yau(YV r)q) -> (forall bw,Yl s bs 32=panSem.Word bw ->YeB s bw) ->evaluate(Yh guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->Y7 s bs tx msg fence first extra -> (forall r,List.In r sources ->Yaw r=32 ->Yau extra r) -> (forall p k,extra p k ->w2n msg+176<=w2n p ->YAv s bs pl rows n bo arr tx log buf cell dir floor p k ->YAv z bs pl rows n bo arr tx log buf cell dir floor p k) /\ (exists region:word 64->N->Prop,(forall b k,merge_protected bs tx extra b k ->region b k) /\ Ycf region s z/\YhVB z region bs tx arr) /\ Ye3 z bs arr/\Ycf(YEz bs arr)s z/\ (YcB s bs ->YcB z bs) /\ YOQ bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)z/\ Y69 s z dir/\YOA s z/\forall a,Yf6 pl bo a ->memory z a=memory s a.
Proof.
intros owns bytes Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Extra Sep.
destruct(YVS s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X Reg Work Order Front Small Before Fit)as(origin&registry&reg&ks&ns&ord&half&parts1&records1&zones1&hpt&row&st&Name&Size& (Live&_) &Ht&_&_&_&_&_&SlotRow&ReadyRow&_&_&_&_&_&RetRow&_).
destruct(Peers hpt row st Ht RetRow Name Size Live)as(End&_&ReadApart&_).
pose proof(YZg s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(YdV s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as Begin.
pose proof(YHp s bs tx msg fence first owns(fun _ _=>False)extra(YeA s bs tx msg fence first(fun b k=>owns b k \/False)owns(proj1 Reg)ltac:(intros b k[J|J];[exact J|contradiction]))Extra)as Combined.
destruct Reg as(_&top&parts&records&zones&os&fs&ix&Pt&_&Os&_&Gr&Strong&_).
pose proof Combined as(hp&old&fresh&warm&H&A&Max&BL&_&_&_&_&Bs&Ts&Old&Fresh&_&Group&ND&Bounds).
assert(Eh:hpt=hp)by(unfold Yn in Ht,H;rewrite H in Ht;now injection Ht);subst hpt.
assert(Et:top=hp)by(unfold Yn in Pt,H;rewrite H in Pt;now injection Pt);subst top.
assert(Eo:os=old).
{ refine(YtW s hp hp bs _ os old Os Old _ _).
- intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))).
- intros r I;exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))). }
subst os.
assert(Rd:forall r,List.In r old ->YaB s hp r).
{ intros r I;exact(Strong r(in_or_app _ _ _(or_introl I))(or_introl I)). }
set(Rgn:=merge_protected bs tx extra).
assert(Inc:forall b k,Rgn b k ->owns b k \/False \/extra b k).
{ intros b k[[(-> & ->)|(-> & ->)]|[(-> & ->)|J]];[now left|now left| |now right;right].
left;left;left;left;right;right;right;right;right;split;reflexivity. }
assert(Avoid:forall r,List.In r(old++fresh) ->Yau(Yc9 sources)r).
{ destruct(List.Forall2_app_inv_l _ _ Old)as(o1&o2&B1&B2& ->).
inversion B2 as[|spec r' sl ol Br Bnil];subst;inversion Bnil;subst.
assert(Er:r'=row).
{ apply(Yba s hp hp r' row(proj1(proj1 Group r' ltac:(apply in_or_app;left;apply in_or_app;left;apply in_or_app;right;left;reflexivity)))(YaQ s hp row ReadyRow)).
destruct Br as((_&S1) &_);destruct SlotRow as(_&S2);change(Yl s bs 72=panSem.Word(Yo r'))in S1;rewrite S1 in S2;now injection S2. }
subst r'.
assert(R1:forall r,List.In r(o1++fresh) ->Ybl s hp r).
{ intros r I;refine(proj1(proj1 Group r _));apply in_or_app;left;apply in_app_or in I as[J|J];apply in_or_app;[left;apply in_or_app;now left|now right]. }
pose proof(YhUb s bs tx sources hp o1 fresh St B1 Fresh R1)as Gap.
intros r I;apply in_app_or in I as[J|J];[apply in_app_or in J as[J|[<-|[]]]|].
- exact(Gap r(in_or_app _ _ _(or_introl J))).
- exact ReadApart.
- exact(Gap r(in_or_app _ _ _(or_intror J))). }
assert(Sub:Ydn s hp(fun b k=>Rgn b k \/Yc9 sources b k)(old++fresh)).
{ split.
- intros r I;destruct(proj1 Group r(in_or_app _ _ _(or_introl I)))as(G&Apart).
split;[exact G|intros b k c l[O|S];[exact(Apart b k c l(Inc b k O))|exact(Avoid r I b k c l S)]].
- intros r q I J;exact(proj2 Group r q(in_or_app _ _ _(or_introl I))(in_or_app _ _ _(or_introl J))). }
assert(U:List.NoDup(map Yo(old++fresh))).
{ rewrite map_app in ND;exact(proj1(YOZ _ _ ND)). }
assert(Src:forall r,List.In r sources ->Yaw r=32 ->Ybl s hp r/\w2n tx+72<=w2n(Yo r)).
{ intros r I W;split;[|exact(Floor r I)].
destruct(proj1(R r I W))as(B&Key&Str&Cont).
split;[exact B|split;[exact Key|split;[exact Str|]]].
destruct Cont as(Min&Ak&An&Ao&_&Shape).
split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[|exact Shape]]]]].
exact(proj1(proj2(proj2(End _ _(ex_intro _ r(conj I(conj W(or_intror(or_intror(or_intror(conj eq_refl eq_refl))))))))))). }
assert(Away:forall r,List.In r sources ->Yaw r=32 ->Yau Rgn r).
{ intros r I W b k c l J Seg.
destruct(Src r I W)as(Ready&Lo).
pose proof(YtX s hp r c l Ready Seg).
destruct J as[[(-> & ->)|(-> & ->)]|[(-> & ->)|E]].
- left;lia.
- left;lia.
- left;change(w2n(n2w 88:word 64))with 88;lia.
- exact(Sep r I W b k c l E Seg). }
destruct(YhV0 s hp Rgn bs tx arr old fresh sources H A Max Bs Ts Old Fresh Rd Sub U(fun b k O=>Bounds b k(Inc b k O))K L T(or_introl(or_introl(conj eq_refl eq_refl)))(or_introl(or_intror(conj eq_refl eq_refl)))Rows Fields Src Pair Away)as(others&Top&Cover).
destruct(YhV5 s hp _ bs tx arr old others hp0 outer sources Top D Cover Empty)as(bw&Seed).
destruct(YhV6 s z ret Run)as(y&Route&Tail).
destruct(YhVD initial s y hp _ bs tx arr old others _ bw _ M At Route(YhV7 s hp _ bs tx arr old others Top)Seed z ret Tail)as(EndRows&Words&Final&Zero).
  split.
{ intros p k J LowP GapP.
pose proof(Bounds p k(or_intror(or_intror J)))as(_&_&Below).
set(last:=n2w(w2n p+k):word 64).
assert(Len:w2n last-w2n p=k)by(unfold last;rewrite w2n_n2w,N.mod_small by(pose proof(w2n_lt hp);lia);lia).
assert(Tables:Y7 s bs tx msg fence first(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)p last)).
{ refine(YeA s bs tx msg fence first _ _ Combined _).
intros a l[Q|[-> ->]];[left;now left|rewrite Len;right;now right]. }
rewrite<-Len in GapP|-*.
exact(proj2(proj1(proj2(Yhap initial s y z bs pl rows n bo arr tx log buf cell dir floor msg fence first p last ret hp Rgn old others(YgF sources)bw(Yo outer)M At Route Tail LowP(conj Tables GapP)Top Seed(Empty bw(proj1 Seed)))))). }
split;[exists(fun b k=>Rgn b k \/YEz bs arr b k);exact(conj(fun b k J=>or_introl J)(conj Words Final))|].
split;[exact EndRows|split;[intros b k a G C;exact(Words b k a(or_intror G)C)|]].
exact(Yhap initial s y z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ret hp Rgn old others(YgF sources)bw(Yo outer)M At Route Tail Room Begin Top Seed(Empty bw(proj1 Seed))).
Qed.
End Qc9i.
Module QmH.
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
Import QdO QcD Qb5 QeB QlO QcF Qab Ql7 QN Qau Qat QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QqW QMu QeH QbV.
Definition YMW(s:S)dir:=exists hp parts records zones index,YcW s hp dir parts records zones/\ FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo index)) /\ YaB s hp index/\ forall ws item,Yay s ws item ->forall b len,YeW s hp dir parts records zones b len \/YV index b len ->forall c k,YV item c k ->YU b len c k.
  Lemma Yhar(s:S)ws bs pl msg X item:FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->YhF s ws bs pl msg X item ->forall w q,Yay s w q ->q=item.
Proof.
intros Name(_&_& (_&Slot) &_&_& (h&Ready) &_)w q(hp&_&_&_&_&W& (_&Ptr) &_&_&R).
rewrite Name in W;injection W as<-.
refine(Yba s hp h q item(YaQ _ _ _ R) (YaQ _ _ _ Ready)_).
rewrite Slot in Ptr;now injection Ptr.
Qed.
Theorem Yhas(mid s:S)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources:YOa mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->FLOOKUP(globals s)(strlit "ws")=FLOOKUP(globals mid)(strlit "ws") ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->YMW s dir.
Proof.
intros(_&ws&item&W&Data&Peer&_&_&hp&parts&records&zones&old&fresh&index&H&Dir&_&_&_&_&_&Name&_&Start&Ready&_&_&_&Floor&_&_& (_&_&Protect) &_)Keys Low Above.
pose proof Dir as(_&_&_&_&_&Lists).
exists hp,parts,records,zones,index;refine(conj Dir(conj Name(conj Ready _))).
intros w q Live b len Read c k Seg.
pose proof(Yhar s ws bs pl msg X item(eq_trans Keys W)Data w q Live)as ->.
pose proof Data as(_&_&_&_&_&_&Loc&_).
destruct(Loc c k Seg)as[(_&Small)|High].
- right;destruct Read as[P|I].
+pose proof(Ywb s hp dir _ _ _ floor Lists Floor b len P);lia.
+pose proof(Ydw s hp index b len Ready I);lia.
- destruct Read as[P|I].
+destruct(Protect c k(conj Seg High))as(Cover&Rows&Zones).
exact(YDN s hp dir parts records zones c k Lists Cover Rows Zones b len P).
+exact(proj2(Peer c k(conj Seg High))hp index H Name Ready b len I).
Qed.
Lemma layout_same(s t:S)dir:Yj t=Yj s ->YMW s dir ->YMW t dir.
Proof.
intros E(h&ps&rs&zs&ix&Dir&N&R&Gap).
exists h,ps,rs,zs,ix;split;[exact(YuX s t h dir ps rs zs E Dir)|].
change(FLOOKUP(globals(Yj t))(Yag false)=Some(ValWord(Yo ix)) /\ YaB(Yj t)h ix/\ forall ws item,Yay(Yj t)ws item ->forall b len,YeW(Yj t)h dir ps rs zs b len \/YV ix b len ->forall c k,YV item c k ->YU b len c k).
rewrite E;exact(conj N(conj R Gap)).
Qed.
End QmH.
Module Q4x.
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
Import QcD QMu Qb5 Qab QmH QN Qau Qat Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition Yhat(s:S) (bs:word 64) :=exists hp ix,Yn s hp/\ FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo ix)) /\ YaB s hp ix/\ forall w q,Yay s w q ->forall b len c k,YV ix b len ->YV q c k ->w2n bs<w2n c+k ->YU b len c k.
Theorem Yhau(mid s:S)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources:YOa mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->FLOOKUP(globals s)(strlit "ws")=FLOOKUP(globals mid)(strlit "ws") ->Yhat s bs.
Proof.
intros(_&ws&item&W&Data&Peer&_&_&hp&parts&records&zones&old&fresh&index&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& (_&ix&Key&_&Ready&_) &_) &_)Keys.
exists hp,ix;split;[exact H|split;[exact Key|split;[exact Ready|]]].
intros w q Live b len c k I Seg Above.
pose proof(Yhar s ws bs pl msg X item(eq_trans Keys W)Data w q Live)as ->.
pose proof Data as(_&_&_&_&_&_&Loc&_).
destruct(Loc c k Seg)as[(_&Small)|High];[lia|].
apply(proj1(Peer c k(conj Seg High))b len);right.
exists hp,ix;auto.
Qed.
Lemma Yhav(s t:S)bs:Yj t=Yj s ->Yhat s bs ->Yhat t bs.
Proof.
intro Frame;change(Yhat(Yj s)bs ->Yhat(Yj t)bs).
now rewrite Frame.
Qed.
End Q4x.
Module Q2N.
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
Import QcD Qe5 QF5 Qb5 QZ Qab QcF Q4x QaR QN Qau Qat Qyq Qae Qa9 QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition YGk(s:S) (bs:word 64) :=exists ix,FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo ix)) /\ YEc s(Yo ix)=ix/\ forall w q,Yay s w q ->forall b len c k,YV ix b len ->YV q c k ->w2n bs<w2n c+k ->YU b len c k.
Lemma Yhaw(s t:S)bs:Yj t=Yj s ->YGk s bs ->YGk t bs.
Proof.
intro Frame;change(YGk(Yj s)bs ->YGk(Yj t)bs).
now rewrite Frame.
Qed.
Lemma Yhax(s:S)bs:Yhat s bs ->YGk s bs.
Proof.
intros(h&ix&H&Name&Ready&Apart).
exists ix;exact(conj Name(conj(YrX s h ix(YaQ s h ix Ready))Apart)).
Qed.
Lemma Yhay(s t:S)bs ws item:YGk s bs ->Yay s ws item ->Yay t ws item ->FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true) -> (forall tab,FLOOKUP(globals s)(Yag true)=Some(ValWord tab) ->forall i,i<=80 ->Yl t tab i=Yl s tab i) ->YGk t bs.
Proof.
intros(ix&Name&Read&Apart)Before After Key Keep.
exists ix;split;[now rewrite Key|split].
- rewrite<-Read at 2;unfold YEc,YQU.
now rewrite !Keep by(first[exact Name|lia]).
- intros w q Q;destruct(live_cache_unique t ws item w q After Q)as(-> & ->).
exact(Apart ws item Before).
Qed.
Lemma Yhaz(s:S)bs tx msg fence first owns buf arr hp ix:Y7 s bs tx msg fence first owns ->Yjp s bs tx buf arr ->YlA s msg ->Yn s hp ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo ix)) ->YaB s hp ix ->Y7 s bs tx msg fence first(YV ix).
Proof.
intros(h&old&fresh&warm&H&Al&Cap&B&T&F&M&End&Bs&Ts&Bl&Tr&W&Group&ND&Bounds)Protected Headers Ptr Key Ready.
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
destruct(Protected hp old fresh ix Ptr Bl Tr(fun r I=>proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))Key Ready)as(_&Lower&_).
destruct(Headers hp ix Ptr Key Ready)as(_&_&Upper).
exists hp,old,fresh,warm;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Group)]|split;[exact ND|]].
- intros r I;pose proof(proj1(proj1 Group r I))as R;split;[exact R|].
apply YCx;apply in_app_or in I as[L|U].
+intros b len c k Seg;apply(Lower b len c k);right;right;exists r;auto.
+exact(Upper warm r W U R).
- destruct Ready as(Base&Width&Stride&Contents).
exact(Yh1 _ _ _ _ _ _ Contents Base Stride).
Qed.
End Q2N.
Module QXk.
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
Import alignment.
Import QZ QT Qyg Qsd QQ Qc9i Qc66 QJG Qwm Qc69 QJ Qab Qks Qb8x QN Qpa Qat QG Qc64 QlC Qtz Qb9f Qb9j QaT Qa9.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
  Definition YtT {F}(s:state 64 F)hp bs(tx:word 64)old others:=forall bw,Yl s bs 32=panSem.Word bw ->Yhr s bw(n2w 20*n2w 8)%w(fun v=>YH6 s hp others v/\w2n v<w2n tx) /\ (forall r,List.In r old ->Yo r=bw ->YEv s r).
Theorem Yhb0 {F}(s:state 64 F)hp owns bs tx arr old others hp0 outer sources:Yh7 s hp owns bs tx arr old others ->Yhu s tx hp0 outer sources -> (forall v,YgF sources v ->Y5v others v) ->YtT s hp bs tx old others -> (forall r,List.In r sources ->w2n tx+72<=w2n(Yo r)) ->w2n tx<=w2n(Yo outer) ->exists bw,YUV s hp old others(YgF sources)bs tx bw(Yo outer).
Proof.
intros(_&_&_&_&_&Old&Fresh&Ready&_&ND&_) (_& (_&Slot) &R&Terminals)Members Prior Floor Bound.
destruct(YA2 _ _ _ Old(Build_record_table 32 20 24 32)ltac:(cbn;tauto))as(br&InB& (_&B) &_).
change(Yl s bs 32=panSem.Word(Yo br))in B.
destruct(Fresh(Build_record_table 32 20 24 8)ltac:(cbn;tauto))as(tr&InT& (_&T) &Width&_).
change(Yl s tx 32=panSem.Word(Yo tr))in T.
change(Yaw tr=20)in Width.
rewrite Slot in T;injection T as E.
exists(Yo br);split;[exact B|split;[exact Slot|split]].
- intros v V;pose proof(Members v V)as M;split;[exact M|].
destruct M as(q&I&Addr&W);intro Eq.
assert(Same:q=tr)by(exact(Yf14 _ q tr ND(in_or_app _ _ _(or_intror I)) (in_or_app _ _ _(or_intror InT))(eq_trans Addr(eq_trans Eq E)))).
subst q;lia.
- destruct(Prior _ B)as(Entries&Links).
split.
+refine(YeHv s _ _ _ _ _ Entries).
intros v(Here&Early);split;[exact Here|split;[|intro Eq;rewrite Eq in Early;lia]].
intros(q&I&Addr&_);specialize(Floor q I);rewrite Addr in Floor;lia.
+split;[|exact Links].
exact(Yf3o s hp0 outer sources(proj1 R) (YeHZ s hp0 outer sources R Terminals)).
Qed.
Theorem Yhb1 {F}(initial s z:state 64 F)ret hp owns bs tx arr old others hp0 outer sources:mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)s ->Yh7 s hp owns bs tx arr old others ->Yhu s tx hp0 outer sources -> (forall v,YgF sources v ->Y5v others v) ->YtT s hp bs tx old others -> (forall r,List.In r sources ->w2n tx+72<=w2n(Yo r)) ->w2n tx<=w2n(Yo outer) ->evaluate(Yh guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->Ycf owns s z/\YhVB z owns bs tx arr.
Proof.
intros M At Top Directory Members Prior Floor Bound Run.
destruct(Yhb0 s hp owns bs tx arr old others hp0 outer sources Top Directory Members Prior Floor Bound)as(bw&Seed).
destruct(YhV6 s z ret Run)as(y&Route&Tail).
destruct(YhVD initial s y hp owns bs tx arr old others _ bw _ M At Route Top Seed z ret Tail)as(_&Words&Final&_).
exact(conj Words Final).
Qed.
  Theorem Yhb2 {F}(initial s z:state 64 F)ret hp owns bs tx arr old others Src bw ow:mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)s ->Yh7 s hp owns bs tx arr old others ->YUV s hp old others Src bs tx bw ow ->evaluate(Yh guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->exists h rows peers,Yh7 z h owns bs tx arr rows peers/\ forall later:word 64,w2n h<=w2n later ->YtT z h bs later rows peers.
Proof.
intros M At Top Seed Run.
destruct(YhV6 s z ret Run)as(y&Route&Tail).
destruct(YhV4 initial s y hp owns bs tx arr old others Src bw ow M At Route Top Seed z ret Tail)as(h&rows&peers&src&b&o&Final&Slot&Entries&Links).
exists h,rows,peers;split;[exact Final|].
intros later Limit tab Name;rewrite Slot in Name;injection Name as<-.
split;[|exact Links].
refine(YeHv z _ _ _ _ _ Entries).
intros v(Here&_);split;[exact Here|].
destruct Here as(r&I&Addr&Width&Base&Key&Stride&Contents).
destruct(Yh1 z h(Yo r) (Yaw r) (table_stride r) (table_arrays_at r)Contents Base Stride(Yo r)88(or_introl(conj eq_refl eq_refl)))as(_&_&End).
rewrite Addr in End;lia.
Qed.
End QXk.
Module Q7m.
Import Qpa.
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
Import QZ Qa9 Qb9g Qat Qks QlC QT.
Open Scope N_scope.
Import Qc9R Qwm QaT QJG.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yhb3(sys:S)bs(low:word 64):=exists bw,Yl sys bs 32=panSem.Word bw/\ Yhr sys bw(n2w 20*n2w 8)%w(fun v=>w2n low<=w2n v).
  Lemma Yhb4(z sys:S)h oldOwn bs oldTx arr previous prior dir bound low:Yh7 z h oldOwn bs oldTx arr previous prior ->YhaT z bs dir bound ->w2n low<=w2n bound ->Yl sys bs 32=Yl z bs 32 ->memaddrs sys=memaddrs z -> (forall r,List.In r previous ->Yl z bs 32=panSem.Word(Yo r) ->Ycf(YV r)z sys) ->Yhb3 sys bs low.
Proof.
intros(_&_&_&_&_&Rows&_&Good&_) (_&bw&Slot&Terms)Age Eq Dom Keep.
destruct(YA2 _ _ _ Rows(Build_record_table 32 20 24 32)ltac:(cbn;tauto))as(br&Ib& (_&Field) &_).
change(Yl z bs 32=panSem.Word(Yo br))in Field.
rewrite Field in Slot;injection Slot as<-.
exists(Yo br);split;[exact(eq_trans Eq Field)|].
refine(YeHv sys _ _ _ _ _(Y50 z sys h br _ _(Good br Ib)Terms Dom(Keep br Ib Field))).
intros v Above;exact(N.le_trans _ _ _ Age Above).
Qed.
End Q7m.
Module Q2O.
Import QCP.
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
Import Qas QT QJ Q2N Q4x QN Qat QvS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q7m QqW QqU QtM QBD Qya Qae.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition Yhb5(sys:S)bs pl(arr:word 64)buf item registry regions:=exists(last:S)origin hp packet X ws msg,Yd6 X origin last hp registry regions packet/\ YhF last ws bs pl msg X item/\ X(n2w 88)(w2n arr+128-88) /\X buf 64/\ named_storage_index_covered last X/\YrP last sys/\ Yhb3 sys bs hp/\ (forall top,Yn sys top ->w2n hp<=w2n top).
Theorem Yhb6(last sys:S)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ws item:Yj9 last bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->Yc3 last bs tx buf arr msg owns X ->YhF last ws bs pl msg X item ->YrP last sys -> (forall h,Yn last h ->Yhb3 sys bs h) -> (forall h top,Yn last h ->Yn sys top ->w2n h<=w2n top) ->exists registry regions hp,Yn last hp/\YgV last hp dir registry regions X/\ Yhb5 sys bs pl arr buf item registry regions.
Proof.
intros((Runtime&hp&parts&records&zones&old&fresh&index&A&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& (origin&registry&regions&Group&Accounts&Private) &Named) &IX) &Covered&_) (_&Buffer&Prefix&_)Data Back Floor Grow.
exists registry,regions,hp;split;[exact A|split;[exact Accounts|]].
exists last,origin,hp,packet,X,ws,msg.
exact(conj Group(conj Data(conj Prefix(conj Buffer(conj Covered(conj Back(conj(Floor hp A) (fun top=>Grow hp top A)))))))).
Qed.
End Q2O.
Module Qc9j.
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
Import QaD QbV QcD QF5 Qb5 Qev Qas QB8 QZ QT Qag Qdr Qb3 Qaa QbpE QQ Qc9i Qaf QJ Q2N Q4x QB5 Qlq QN Qau Qat QG Qc5p Qaz QvS Qyq Qtz Qr3 QuJ QaCw QdB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Example storage_header_checks:forallb(Qag.entry_ok(Yag true)Yht)(functions guestAst)=true/\ keeps_key(Yag true)Yht(Yh guestFn_merge_tx_into_block)=true/\ keeps_key(Yag true)Yht Yn5=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import QBD QcF QcC.
  Definition Yhb7(s t:state 64 HostMemory.HostMemory):=FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true) /\ forall tab,FLOOKUP(globals s)(Yag true)=Some(ValWord tab) ->forall i,i<=80 ->Yl t tab i=Yl s tab i.
Lemma Yhb8(s t:state 64 HostMemory.HostMemory)bs:Yhat s bs ->Yhb7 s t ->YrP s t.
Proof.
intros(h&ix&Ptr&Name&Live&_) (Key&Keep)top q _ Named Ready.
rewrite Key,Name in Named;injection Named as Eq.
assert(Read:YEc t(Yo ix)=ix).
{ rewrite<-(YrX s h ix(YaQ s h ix Live))at 2.
unfold YEc,YQU.
now rewrite !Keep by(first[exact Name|lia]). }
rewrite Eq,(YrX t top q(YaQ t top q Ready))in Read.
subst q;exists h;auto.
Qed.
Lemma Yhb9(s t u:state 64 HostMemory.HostMemory):Yhb7 s t ->Yhb7 t u ->Yhb7 s u.
Proof.
intros(A&B)(C&D);split;[exact(eq_trans C A)|].
intros tab Name i L;exact(eq_trans(D tab(eq_trans A Name)i L)(B tab Name i L)).
Qed.
Theorem YhbA(initial s z:state 64 HostMemory.HostMemory)ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let bytes:=w2n stop-w2n packet in w2n msg+176<=w2n packet ->mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)s ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YlV X s dir packet) ->Yc3 s bs tx buf arr msg owns X ->YX4 s bs tx sources ->Yll s bs bo buf(Yc9 sources) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->owns bs 80 ->owns tx 72 ->88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->Ye3 s bs arr ->Yb7 s tx ->Yhu s tx hp0 outer sources ->Yhf s hp0 sources X -> (forall r,List.In r sources ->w2n tx+72<=w2n(Yo r)) -> (forall r q,List.In r sources ->List.In q sources ->Yo r<>Yo q ->Yau(YV r)q) -> (forall bw,Yl s bs 32=panSem.Word bw ->YeB s bw) ->evaluate(Yh guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->Yjp s bs tx buf arr ->YlA s msg ->Yhb7 s z.
Proof.
intros owns bytes Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Protected Headers.
destruct(YVS s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X Reg Work Order Front Small Before Fit)as(origin&registry&reg&ks&ns&ord&half&parts1&records1&zones1&hpt&row&st&Name&Size& (Live&_) &Ht&_&_&_&_&_&SlotRow&ReadyRow&_&_&_&_&_&RetRow&_).
destruct(Peers hpt row st Ht RetRow Name Size Live)as(End&_&ReadApart&Apart).
pose proof(Yhaz s bs tx msg fence first owns buf arr hpt st(proj1 Reg)Protected Headers Ht Name Live)as Reserve.
assert(Sep:forall r,List.In r sources ->Yaw r=32 ->Yau(YV st)r).
{ intros r I Width;apply YCx;intros b k c l Seg.
apply(Apart b k c l);exists r;auto. }
destruct(Yhaq initial s z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X(YV st)Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Reserve Sep)as(_& (region&Inc&Keep&_) &_).
destruct storage_header_checks as(Closed&Check&_).
split;[exact(Yao _ _ Closed(Yh guestFn_merge_tx_into_block,s)(YN _ _(proj1 M)_ _ At)Check _ z Run)|].
intros tab Named i I;rewrite Name in Named;injection Named as<-.
unfold Yl;apply(Keep(Yo st)88 _(Inc _ _(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))).
pose proof(Ydw s hpt st _ _ Live(or_introl(conj eq_refl eq_refl)))as(_&Bound).
unfold YD;rewrite Yq by(pose proof(w2n_lt hpt);lia);lia.
Qed.
Import QU Qae Qc39 Qex Qai QcF QcC.
Import Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Theorem YhbB(initial s z:state 64 HostMemory.HostMemory)ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let bytes:=w2n stop-w2n packet in w2n msg+176<=w2n packet ->mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)s ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YlV X s dir packet) ->Yc3 s bs tx buf arr msg owns X ->YX4 s bs tx sources ->Yll s bs bo buf(Yc9 sources) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->owns bs 80 ->owns tx 72 ->88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->Ye3 s bs arr ->Yb7 s tx ->Yhu s tx hp0 outer sources ->Yhf s hp0 sources X -> (forall r,List.In r sources ->w2n tx+72<=w2n(Yo r)) -> (forall r q,List.In r sources ->List.In q sources ->Yo r<>Yo q ->Yau(YV r)q) -> (forall bw,Yl s bs 32=panSem.Word bw ->YeB s bw) ->evaluate(Yh guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->Yjp s bs tx buf arr ->YlA s msg ->Yhat s bs ->forall ws item,Yay s ws item ->Yay z ws item ->YGk z bs.
Proof.
intros owns bytes Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Protected Headers Seed ws item LiveS LiveZ.
destruct(YhbA initial s z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Protected Headers)as(Key&Keep).
exact(Yhay s z bs ws item(Yhax s bs Seed)LiveS LiveZ Key Keep).
Qed.
Theorem YhbC(start s t:S)lower packet hp rv:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yn5 s ->Ya s(strlit "out")packet ->Yn s hp ->Yt2 hp ->evaluate(Yn5,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->w2n packet+96<=w2n hp -> (forall tab,FLOOKUP(globals t)(Yag true)=Some(ValWord tab) ->w2n tab+88<=w2n packet) ->Yhb7 s t.
Proof.
intros M Base U P Site Name Ptr Valid Run Cut Fit Early.
destruct(YhQO start s t lower packet hp rv M Base U P Site Name Ptr Valid Run Cut)as(_&_&_&_&_&_&_&Write).
destruct storage_header_checks as(Closed&_&Check).
pose proof(Yao _ _ Closed(Yn5,s)(YN _ _(proj1 M)_ _ Site)Check _ t Run)as Eq.
split;[exact Eq|].
intros tab Named i I;specialize(Early tab(eq_trans Eq Named)).
unfold Yl;apply Write.
- rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros Bad;apply(f_equal w2n)in Bad;rewrite !Yq in Bad by(pose proof(w2n_lt hp);lia);lia.
Qed.
Theorem YhbD(start s t:S)lower packet hp rv bs ws item:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yn5 s ->Ya s(strlit "out")packet ->Yn s hp ->Yt2 hp ->evaluate(Yn5,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->w2n packet+96<=w2n hp ->YGk s bs ->Yay s ws item ->Yay t ws item -> (forall tab,FLOOKUP(globals t)(Yag true)=Some(ValWord tab) ->w2n tab+88<=w2n packet) ->YGk t bs.
Proof.
intros M Base U P Site Name Ptr Valid Run Cut Fit Seed Old New Early.
destruct(YhbC start s t lower packet hp rv M Base U P Site Name Ptr Valid Run Cut Fit Early)as(Key&Keep).
exact(Yhay s t bs ws item Seed Old New Key Keep).
Qed.
Lemma YhbE(s:S)bs(buf:word 64):YGk s bs ->w2n bs<=w2n buf ->forall v prev,Yay s v prev ->forall h ix,Yn s h ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo ix)) ->YaB s h ix ->forall b len c k,YV ix b len ->YV prev c k ->w2n buf+64<=w2n c ->YU b len c k.
Proof.
intros(q&Name&Read&Apart)Low v prev Live h ix Ptr Key I b len c k Seg Cache High.
rewrite Name in Key;injection Key as Same.
rewrite Same,(YrX s h ix(YaQ s h ix I))in Read.
subst ix;exact(Apart v prev Live b len c k Seg Cache ltac:(lia)).
Qed.
End Qc9j.
Module Q2B.
Import QF5 QZv Qab.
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
Import QaD QbV QcD QF5 Qb5 Qev Qas QB8 QZ QT Qdr Qb3 Qaa QQ QJ Q2N Q4x QN Qau Qat QG Qc5p Qaz QvS Qyq Qtz Qr3 QuJ QdB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q7m Qc9R QqW QtM QBD Qya Qae.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q2O Qc9j Qwm Qa9 Q4x.
Lemma YhbF(s t:S):Yj t=Yj s ->Yhb7 s t.
Proof.
intros Frame;split.
- now change(FLOOKUP(globals(Yj t))(Yag true)=FLOOKUP(globals(Yj s))(Yag true));rewrite Frame.
- intros tab Name i L;exact(f_equal(fun x=>Yl x tab i)Frame).
Qed.
  Theorem YhbG(last en z mark sys:S)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ws item h oldOwn previous prior:Yj9 last bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->Yc3 last bs tx buf arr msg owns X ->YhF last ws bs pl msg X item ->Yhat last bs ->Yj en=Yj last ->Yhb7 en z ->Yj mark=Yj z ->Yhb7 mark sys ->Yh7 z h oldOwn bs tx arr previous prior ->oldOwn packet 96 ->w2n bs+80<=w2n packet -> (exists bound,YhaT z bs dir bound/\w2n bound<=w2n h/\ forall start,Yn en start ->w2n start<=w2n bound) -> (forall top,Yn sys top ->w2n h<=w2n top) ->memaddrs sys=memaddrs z -> (forall a,w2n a+8<=w2n h ->a<>(packet+n2w 40)%w ->memory sys a=memory z a) -> (forall p,Yn last p ->Yhb3 sys bs p) /\ exists registry regions hp,Yn last hp/\YgV last hp dir registry regions X/\ Yhb5 sys bs pl arr buf item registry regions.
Proof.
intros Loop Work Data Layout E Merge Exit Mark Top Packet Low(bound&Front&LimitH&Age)End Dom Write.
pose proof(Yhb9 last en sys(YhbF last en E) (Yhb9 en z sys Merge(Yhb9 z mark sys(YhbF z mark Exit)Mark)))as Identity.
assert(Entry:forall p,Yn last p ->Yn en p).
{ intros p P;change(Yn(Yj en)p);now rewrite E. }
enough(forall p,Yn last p ->Yhb3 sys bs p)as Floors.
{ split;[exact Floors|].
refine(Yhb6 last sys bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ws item Loop Work Data(Yhb8 last sys bs Layout Identity)Floors(fun p t P T=>N.le_trans _ _ _(N.le_trans _ _ _(Age p(Entry p P))LimitH)(End t T))). }
intros p P.
pose proof Top as(_&_&_&_&_&_&_&Ready& (Group&_) &_&_&Bounds&_).
pose proof(proj2(proj2(Bounds packet 96 Packet)))as Limit.
pose proof(w2n_lt h)as Cap.
refine(Yhb4 z sys h oldOwn bs tx arr previous prior dir bound p Top Front(Age p(Entry p P))_ Dom _).
- unfold Yl;apply Write.
+rewrite Yq by lia;lia.
+intros Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia.
- intros r I Slot b len a Seg Cell.
pose proof(proj2(Ydw z h r b len(Ready r I)Seg))as Fit.
pose proof(proj2(Group r(in_or_app _ _ _(or_introl I)))packet 96 b len Packet Seg)as Away.
unfold YD in Cell;unfold YU in Away.
apply Write;[lia|]. intros ->;rewrite Yq in Cell by lia;lia.
Qed.
Import Qb3.
  Definition YhbH(sys:S)bs arr buf item:=exists(initial last en z finish:S)ret pl rows n bo tx log cell dir floor packet stop msg fence first hp0 outer sources X ws h,let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped initial/\reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)en/\ Yj en=Yj last/\evaluate(Yh guestFn_merge_tx_into_block,en)=(Some(panSem.Return ret),z) /\ Yj9 last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\ Yc3 last bs tx buf arr msg owns X/\YhF last ws bs pl msg X item/\ Yhf last hp0 sources X/\Yhu last tx hp0 outer sources/\ YX4 last bs tx sources/\Yll last bs bo buf(Yc9 sources) /\ Yjp last bs tx buf arr/\Ye3 last bs arr/\Yb7 en tx/\ w2n msg+176<=w2n packet/\96<=w2n stop-w2n packet/\w2n bs<=w2n arr+128/\w2n arr+128<=floor/\ 88<=w2n bs/\w2n bs+80<=w2n bo/\w2n bo+72<=dimword 64/\ 88<=w2n(YE bs) /\w2n(YE bs)+24<=w2n arr+128/\w2n arr+128<=w2n tx/\ (forall r,List.In r sources ->w2n tx+72<=w2n(Yo r)) /\ (forall r q,List.In r sources ->List.In q sources ->Yo r<>Yo q ->Yau(YV r)q) /\ (forall r,List.In r sources ->Yaw r=32 ->w2n packet+96<=w2n(Yo r)) /\ (forall bw,Yl last bs 32=panSem.Word bw ->YeB last bw) /\ Yj sys=Yj finish/\Yn z h/\YOA last finish/\ Yhat last bs/\YlA last msg/\Yhb7 last finish/\ FLOOKUP(globals finish)(strlit "bal_accounts")=Some(ValWord dir) /\ (forall p,Yn last p ->Yhb3 finish bs p/\ w2n p<=w2n h) /\ (forall top,Yn finish top ->w2n h<=w2n top) /\ memaddrs finish=memaddrs z/\be finish=be z/\ (forall a,w2n a+8<=w2n h ->a<>(packet+n2w 40)%w ->memory finish a=memory z a).
  Definition YhbI(mark:S)bs arr(packet:word 64)buf:=forall sys h,Yn mark h ->Yhb7 mark sys ->YOA mark sys ->FLOOKUP(globals sys)(strlit "bal_accounts")=FLOOKUP(globals mark)(strlit "bal_accounts") -> (forall top,Yn sys top ->w2n h<=w2n top) ->memaddrs sys=memaddrs mark ->be sys=be mark -> (forall a,w2n a+8<=w2n h ->a<>(packet+n2w 40)%w ->memory sys a=memory mark a) ->forall ws item,Yay mark ws item -> (exists pl registry regions,Yhb5 sys bs pl arr buf item registry regions) /\ YhbH sys bs arr buf item.
Definition YhbJ(sys:S)bs arr buf:=forall ws item,Yay sys ws item -> (exists pl registry regions,Yhb5 sys bs pl arr buf item registry regions) /\ YhbH sys bs arr buf item.
Definition YhbK(keys sys:S)bs arr:=YGk sys bs/\ forall buf,FLOOKUP(globals keys)Ybm=Some(ValWord buf) ->YhbJ sys bs arr buf.
Lemma YhbL(s t:S)bs arr buf:Yj t=Yj s ->YhbJ s bs arr buf ->YhbJ t bs arr buf.
Proof.
intros Frame Old ws item Live.
assert(L:Yay s ws item)by(change(Yay(Yj t)ws item)in Live;now rewrite Frame in Live).
destruct(Old ws item L)as(Weak&Trace).
split.
2:{ destruct Trace as(initial&last&en&z&finish&ret&pl0&rows&n&bo&tx&log&cell&dir&floor&packet&stop&msg&fence&first&hp0&outer&sources&X&world&h&Facts).
exists initial,last,en,z,finish,ret,pl0,rows,n,bo,tx,log,cell,dir,floor,packet,stop,msg,fence,first,hp0,outer,sources,X,world,h.
cbv zeta in Facts|- *.
now rewrite Frame. }
destruct Weak as(pl&registry&regions&last&origin&hp&packet&X&w&msg&Group&Data&Prefix&Buffer&Covered&Back&Floor&Grow).
exists pl,registry,regions,last,origin,hp,packet,X,w,msg.
refine(conj Group(conj Data(conj Prefix(conj Buffer(conj Covered(conj(YFU last s t Back(YCR s t Frame))(conj _ _))))))).
- change(Yhb3(Yj t)bs hp);now rewrite Frame.
- intros h H;apply Grow;change(Yn(Yj t)h)in H;now rewrite Frame in H.
Qed.
Lemma YhbM(s t u v:S)bs arr:Yj t=Yj s ->FLOOKUP(globals v)Ybm=FLOOKUP(globals u)Ybm ->YhbK u s bs arr ->YhbK v t bs arr.
Proof.
intros F K(Header&A);split;[exact(Yhaw s t bs F Header)|].
intros buf Name;rewrite K in Name;exact(YhbL s t bs arr buf F(A buf Name)).
Qed.
End Q2B.
Module Qc9k.
Import Q9B.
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
Import QT Qwm QJ Qab QXk QN Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhbN(s:S) (bs arr packet:word 64) (extra:word 64->N->Prop) :=exists z h rows peers oldOwn oldTx,Yj s=Yj z/\ Yh7 z h oldOwn bs oldTx arr rows peers/\ oldOwn(n2w 88:word 64)(w2n bs+80-88) /\oldOwn packet 96/\ (forall b k,extra b k ->oldOwn b k) /\ Yhac z bs arr/\(forall later:word 64,w2n h<=w2n later ->YtT z h bs later rows peers).
End Qc9k.
Module Qti.
Import Q9B.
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
Import QcD Qzj QbOf Qwm QJ Qab QXk Qc9k QN Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YxA(bs:word 64)item b len:=YV item b len/\w2n bs<w2n b+len.
Definition YhbO(s:S)bs arr packet:=exists ws item,Yay s ws item/\YhbN s bs arr packet(YxA bs item).
Lemma YhbP(s z:S)h rows peers oldOwn oldTx ws item bs pl arr msg packet:Yj s=Yj z ->Yay s ws item ->YlC pl bs msg item ->Yh7 z h oldOwn bs oldTx arr rows peers ->oldOwn(n2w 88:word 64)(w2n bs+80-88) ->oldOwn packet 96 -> (forall b k,YdL msg item b k ->oldOwn b k) -> (Yhac z bs arr/\(forall later:word 64,w2n h<=w2n later ->YtT z h bs later rows peers)) ->YhbO s bs arr packet.
Proof.
intros Frame Live Loc Top Prefix Packet More Prior.
exists ws,item;split;[exact Live|].
exists z,h,rows,peers,oldOwn,oldTx.
refine(conj Frame(conj Top(conj Prefix(conj Packet(conj _ Prior))))).
intros b k(Seg&High);apply More;split;[exact Seg|].
destruct(Loc b k Seg)as[(_&Small)|L];[lia|exact L].
Qed.
End Qti.
Module QLD.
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
Import alignment.
Import Qat QeX Qau QfS Qae QaT Qa9 QN QT QJ QZ QaQ QeB QiN QdO Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT QiN Qab QJ QN Qau Qae Qad.
Import Qa9 QlO QCf QUE QxX QgU QdQ QCz Qha Qkk QrT Qgw QsY QeB QmH QcD.
Import HostMemory.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Lemma YhbQ {F}(s:state 64 F)hp tab size stride parts(records:word 64->Prop)b len: (forall p n,YT2 s hp tab size stride parts p n ->YU p n b len) ->Yo6 s hp tab size stride parts(fun _ p=>records p) ->Yo6 s hp tab size stride(YeZ6 parts b len)(fun _ p=>records p).
Proof.
intros Ceiling Index.
assert(Widen:forall ks ns ord pos cap,YdN s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n hp ->2<=cap ->Yl s tab 80=Word(n2w cap) ->Yxb parts tab stride ks ns ord cap ->Yxb(YeZ6 parts b len)tab stride ks ns ord cap).
{ intros ks ns ord pos cap Layout End Min Installed Apart q n[Q|(-> & ->)];[exact(Apart q n Q)|].
assert(Sep:forall c k,Yr5 tab ks ns ord cap stride c k ->YU b len c k).
{ intros c k S;destruct(Ceiling c k(ex_intro _ ks(ex_intro _ ns(ex_intro _ ord(ex_intro _ pos(ex_intro _ cap(conj Layout(conj End(conj Min(conj Installed(conj Apart S)))))))))))as[L|R];[now right|now left]. }
unfold YoY;repeat split;apply Sep;unfold Yr5;auto 6. }
destruct Index as[(ks&ns&ord&half&Layout&Head&Root&Min&Ak&An&Ao&End&Apart)|(Pop&Rows)].
- left;exists ks,ns,ord,half;split;[exact Layout|split;[exact Head|split;[exact Root|split;[exact Min|]]]].
split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|]]]].
exact(Widen _ _ _ _ _ Layout End ltac:(lia)(proj2(Head 80(n2w(2*half))ltac:(auto)))Apart).
- right;destruct Pop as(ks&ns&ord&half&pos&next&Apart&Ready&Nx&Twice&Min&Ak&An&Ao&End).
split.
+exists ks,ns,ord,half,pos,next;split;[|exact(conj Ready(conj Nx(conj Twice(conj Min(conj Ak(conj An(conj Ao End)))))))].
exact(Widen _ _ _ _ _(proj1(proj1 Ready))End ltac:(lia)(proj2(proj2(proj1 Ready)80(n2w(2*half))ltac:(auto)))Apart).
+destruct Rows as(nodes&next0&N0&N1&Values);exists nodes,next0;split;[exact N0|split;[exact N1|]].
intros i v R Tag V future Same;apply(Values i v R Tag V future);intros p n x Q Cell;apply(Same p n x(or_introl Q)Cell).
Qed.
  Definition YhbR(zones:YAR)p len:YAR:=fun ad k b n=>Yyy(zones ad k)b n/\YU b n p len.
Definition YhbS {F}(s:state 64 F)hp dir p len:=forall ad k l data count cap,Yud s hp dir ad ->Yl s ad(Yvu k)=Word l ->YeR s l data count cap ->w2n data+cap*YtM k<=w2n Yy ->YU data(cap*YtM k)p len.
Lemma YhbT(s:state 64 HostMemory.HostMemory)hp dir parts records zones p len ws item:YcW s hp dir parts records zones ->YMW s dir ->Yay s ws item ->YV item p len ->YhbS s hp dir p len ->88<=w2n p ->24<=len ->w2n p+len<=w2n hp ->let more:=YeZ6 parts p len in let rs:=Yud s hp dir in let zs:=YhbR zones p len in YcW s hp dir more rs zs/\YcP more rs zs p len/\ forall c k,YcP parts records zones c k ->YcP more rs zs c k.
Proof.
intros D(top&ps&vs&us&ix&Dir&_&_&Gap)Live Seg Buff Low Size End more rs zs.
assert(top=hp)by(pose proof(proj1 D)as H;pose proof(proj1 Dir)as T;unfold Yn in H,T;rewrite H in T;now injection T).
subst top.
assert(Away:forall c k,YeW s hp dir parts rs zones c k ->YU c k p len).
{ intros c k J;exact(Gap ws item Live c k(or_introl(YHR _ _ _ _ _ _ _ _ _ _ Dir J))p len Seg). }
destruct(YNb _ _ _ _ _ _ D)as(H&Name&Base&Bounds&Index&Lists).
split.
- refine(conj H(conj Name(conj Base(conj _(conj _ _))))).
+intros c k[J|(-> & ->)];[exact(Bounds c k J)|lia].
+exact(YhbQ s hp dir 20 24 parts rs p len(fun c k J=>Away c k(or_introl J))Index).
+destruct Lists as[At Rc Cov Sep Pair Fit];constructor.
*intros ad A k;destruct(At ad A k)as(l&data&n&cap&Slot&W&Used&Cap&Width&Order&Next&Span&Hd&Buf).
exists l,data,n,cap;do 8(split;[assumption|]);split.
-- exists l,24;split;[split;[exact Hd|apply Away;right;right;exists ad,k;auto]|lia].
-- exists data,(cap*YtM k);split;[split;[exact Buf|exact(Buff ad k l data n cap A Slot W Span)]|lia].
*intros ad A;destruct(Rc ad A)as(c&n&J&B);exists c,n;split;[now left|exact B].
*intros ad k c n A((b&m&J&L&U) &_).
destruct(Cov ad k b m A J)as(q&r&Old&Q&R);exists q,r;split;[now left|lia].
*intros ad peer k c n A B((b&m&J&L&U) &_).
specialize(Sep ad peer k b m A B J);unfold YU in*;lia.
*intros ad peer k j A B Diff c n q r((b&m&J&L&U) &_) ((v&t&V&X&Y) &_).
specialize(Pair ad peer k j A B Diff b m v t J V);unfold YU in*;lia.
*intros ad k c n A((b&m&J&L&U) &_);specialize(Fit ad k b m A J);lia.
- split.
+split;[exists p,len;split;[right;auto|lia]|split].
*intros ad A;apply Away;right;left;auto.
*intros ad k c n A(_&Clear);exact Clear.
+intros c n((b&m&J&L&U) &Ad&Zone);split;[exists b,m;split;[now left|lia]|split].
*intros ad A;exact(Ad ad(A _ _ _ D)).
*intros ad k q r A((v&t&V&X&Y) &_).
specialize(Zone ad k v t(A _ _ _ D)V);unfold YU in*;lia.
Qed.
End QLD.
Module QGq.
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
Import QdO QeB Qau Qae QLD QsY Qld QQ Qad QCf QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition YSX {F}(s:state 64 F)dir p len:=exists hp ps rs zs,YcW s hp dir ps rs zs/\ forall ad k b n,rs ad ->zs ad k b n ->YU b n p len.
Lemma YhbU {F}(s t:state 64 F)dir p len hp top parts records zones:YSX s dir p len ->YcW s hp dir parts records zones ->mapped s ->memaddrs t=memaddrs s ->be t=be s ->Yn t top ->w2n hp<=w2n top ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") -> (forall b n,YeW s hp dir parts records zones b n ->forall a,YD b n a ->memory t a=memory s a) ->YSX t dir p len.
Proof.
intros(h&ps&rs&zs&D&Gap)Dir M Dom Byte H G Tab Keep.
pose proof(proj1 D)as P;pose proof(proj1 Dir)as Q;unfold Yn in P,Q;rewrite Q in P;injection P as<-.
exists top,ps,(Yud s hp dir),zs;split.
- refine(YqC s t hp top dir ps ps _ zs(YNb s hp dir ps rs zs D)M Dom Byte H G(or_introl eq_refl)Tab _).
intros b n R;exact(Keep b n(YHR s hp dir ps parts records zs zones b n Dir R)).
- intros ad k b n A;exact(Gap ad k b n(A _ _ _ D)).
Qed.
Lemma YhbV {F}(s:state 64 F)dir p len:YSX s dir p len ->forall h,Yn s h ->YhbS s h dir p len.
Proof.
intros(hp&ps&rs&zs&D&Gap)h H ad k l data count cap A Slot(Base&_&Size)End.
pose proof(proj1 D)as P;unfold Yn in P,H;rewrite H in P;injection P as<-.
pose proof(A _ _ _ D)as R.
destruct D as(_&_&_&_&_& [Lists _ _ _ _ _]).
destruct(Lists ad R k)as(q&d&m&c&S& (B&_&C) &_&_&Width&_&_&Bound&_&b&n&Z&Low&High).
rewrite Slot in S;injection S as<-.
rewrite Base in B;injection B as<-.
rewrite Size in C;injection C as E.
assert(c=cap).
{ pose proof(w2n_lt Yy);rewrite !N.mod_small in E by nia;lia. }
subst c;specialize(Gap ad k b n R Z);unfold YU in*;lia.
Qed.
End QGq.
Module QJK.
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
Import QdO QcD QeB QlO Qab Ql7 QN Qau Qat Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QMu.
Import QmH QGq QLD QsY Qld QQ Qe5.
  Definition YhbW(s:S)dir:=exists hp ps rs zs,YcW s hp dir ps rs zs/\ forall w q,Yay s w q ->forall c k,YV q c k ->forall ad j b n,rs ad ->zs ad j b n ->YU b n c k.
Lemma YhbX(s:S)dir ws item:YhbW s dir ->Yay s ws item ->forall p k,YV item p k ->forall h,Yn s h ->YhbS s h dir p k.
Proof.
intros(hp&ps&rs&zs&D&Gap)Live p k Seg.
apply YhbV;exists hp,ps,rs,zs;exact(conj D(Gap ws item Live p k Seg)).
Qed.
Theorem YhbY(mid s:S)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources:YOa mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->FLOOKUP(globals s)(strlit "ws")=FLOOKUP(globals mid)(strlit "ws") ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->YhbW s dir.
Proof.
intros(_&ws&item&W&Data&Peer&_&_&hp&parts&records&zones&old&fresh&index&H&Dir&_&_&_&_&_&Name&_&Start&Ready&_&_&_&Floor&_&_& (_&_&Protect) &_)Keys Low Above.
exists hp,parts,records,zones;split;[exact Dir|].
intros w q Live c k Seg ad j b bytes R Z.
pose proof(Yhar s ws bs pl msg X item(eq_trans Keys W)Data w q Live)as ->.
pose proof Data as(_&_&_&_&_&_&Loc&_).
destruct(Loc c k Seg)as[(_&Small)|High].
- right;pose proof(proj2(proj2 Floor)ad j b bytes R Z);lia.
- exact(proj2(proj2(Protect c k(conj Seg High)))ad j b bytes R Z).
Qed.
Lemma YhbZ(s t:S)dir:Yj t=Yj s ->YhbW s dir ->YhbW t dir.
Proof.
intros E(h&ps&rs&zs&Dir&Gap).
exists h,ps,rs,zs;split;[exact(YuX s t h dir ps rs zs E Dir)|].
intros w q Live;apply(Gap w q);change(Yay(Yj s)w q);now rewrite<-E.
Qed.
Lemma Yhba(s t:S)dir hp top parts records zones ws item:YhbW s dir ->Yay s ws item ->Yay t ws item ->YcW s hp dir parts records zones ->mapped s ->memaddrs t=memaddrs s ->be t=be s ->Yn t top ->w2n hp<=w2n top ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") -> (forall b n,YeW s hp dir parts records zones b n ->forall a,YD b n a ->memory t a=memory s a) ->YhbW t dir.
Proof.
intros(h&ps&rs&zs&D&Gap)Before After Dir M Dom Byte H G Tab Keep.
pose proof(proj1 D)as P;pose proof(proj1 Dir)as Q;unfold Yn in P,Q;rewrite Q in P;injection P as<-.
exists top,ps,(Yud s hp dir),zs;split.
- refine(YqC s t hp top dir ps ps _ zs(YNb s hp dir ps rs zs D)M Dom Byte H G(or_introl eq_refl)Tab _).
intros b n R;exact(Keep b n(YHR s hp dir ps parts records zs zones b n Dir R)).
- intros w q Live c k Seg ad j b n A.
destruct(live_cache_unique t ws item w q After Live)as(-> & ->).
exact(Gap ws item Before c k Seg ad j b n(A _ _ _ D)).
Qed.
End QJK.
Module QpH.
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
Import QdO QlO Qab QN Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QqW.
Import QmH.
Import QJK Qab.
Definition YkY(s:S)dir:=YMW s dir/\YhbW s dir.
Lemma Yhbb(s t:S)dir:Yj t=Yj s ->YkY s dir ->YkY t dir.
Proof.
intros E(L&Z);exact(conj(layout_same s t dir E L)(YhbZ s t dir E Z)).
Qed.
Definition YhB(bs buf:word 64)item:=forall p k,YV item p k ->w2n p+k<=w2n bs \/w2n buf+64<=w2n p.
Lemma Yhbc(s:S)ws bs pl msg X item buf:w2n buf+64<=w2n msg+176 ->YhF s ws bs pl msg X item ->YhB bs buf item.
Proof.
intros Low(_&_&_&_&_&_&Loc&_)p k Seg.
destruct(Loc p k Seg)as[(_&Small)|High];[now left|right;lia].
Qed.
End QpH.
