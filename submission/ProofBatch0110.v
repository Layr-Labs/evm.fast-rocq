From Candidate Require Import ProofBatch0047 ProofBatch0044 ProofBatch0099 ProofBatch0104 ProofBatch0109 ProofBatch0098 ProofBatch0097 ProofBatch0102 ProofBatch0100 ProofBatch0103 ProofBatch0090 ProofBatch0054 ProofBatch0006 ProofBatch0000 ProofBatch0034 ProofBatch0067 ProofBatch0073 ProofBatch0014 ProofBatch0002 ProofBatch0021 ProofBatch0007 ProofBatch0023 ProofBatch0036 ProofBatch0035 ProofBatch0084 ProofBatch0032 ProofBatch0055 ProofBatch0066 ProofBatch0004 ProofBatch0024 ProofBatch0039 ProofBatch0077 ProofBatch0013 ProofBatch0062 ProofBatch0022 ProofBatch0080 ProofBatch0076 ProofBatch0092 ProofBatch0095 ProofBatch0085 ProofBatch0058 ProofBatch0086 ProofBatch0108 ProofBatch0093 ProofBatch0057 ProofBatch0010 ProofBatch0011 ProofBatch0003 ProofBatch0037 ProofBatch0107 ProofBatch0043 ProofBatch0064 ProofBatch0065 ProofBatch0001 ProofBatch0045 ProofBatch0089 ProofBatch0012 ProofBatch0094 ProofBatch0105 ProofBatch0063 ProofBatch0056 ProofBatch0071 ProofBatch0018 ProofBatch0078 ProofBatch0081 ProofBatch0082 ProofBatch0046 ProofBatch0106 ProofBatch0026 ProofBatch0040 ProofBatch0019 ProofBatch0091 ProofBatch0101 ProofBatch0009 ProofBatch0083 ProofBatch0072 ProofBatch0025 ProofBatch0096 ProofBatch0069 ProofBatch0088 ProofBatch0005 ProofBatch0070 ProofBatch0049 ProofBatch0059 ProofBatch0029.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list.
Module Qbzu.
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
Import QbfW Qbns Qbz4 QbdG Qbdm QXZ Qbz9 Qbdo QfZ Qbz0 Qbz1 Qbfj QbzA Qbnt QbzB Qbdq Qbyz Qbz3 Qbl5 Q18 QyV QbzE Qbgj Qdl QbnH QE5 Qas QZ QT QU Qaw Qhh Qb1 Qwr Qan QaF Qaa QbQ Qap QbJ QaG Qft QaE QaV QbFL QcB Qbo QQ Qba Qbu Qbc Qac Qai QJ Qab QY QN Qc5 QG Qaz Qih QA1 Qbza Qbzg Qbzh Qbzi Qbzk Qbzl Qbzn Qbzo Qbzp Qbzs QbyZ QdZ Qiq Qbzr Qbyb Qblt Qblv Qbzt.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhKr(head:S)cell dir floor packet limit(start s t:S)op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in forall second h y r ev rec after stop o ca sender,Yh(Yax op)=creation_body second ->reached Yz s(creation_body second)h ->Yj h=Yj s ->evaluate(creation_body second,h)=(r,y) ->Yah r -> (forall v,r=Some(panSem.Return v) ->Yj t=Yj y) ->Ygh1 y r stop o ->reached(creation_body second)h(nonce_tail false)after ->evaluate(nonce_tail false,after)=(o,stop) -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YaE after ev rec ->Ybu after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Ya after(strlit "sender_address")sender ->Ycp bs tx msg fence first after sender ->Ya after(strlit "contract_address")ca ->Yci after bs tx msg fence first ca ->Yqc after ev rec ->Yl after ev 216=panSem.Word(n2w 0) -> (exists tail root stack,YaC after ev rec tail/\nested_frames root stack((ev,rec)::tail)) ->Q after ->YoI s after bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yvr bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first after ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet limit after ->Yvr bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first y.
Theorem YhKs head cell dir floor packet limit op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n(YE bs)+64<=w2n log ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->w2n YG<=w2n pl ->w2n bo+72<=w2n fence ->YhKr head cell dir floor packet limit start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb ->YhKq head cell dir floor packet limit start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap L0 PL OutLog BA FL Nib OriginHead SP FB Next. unfold YhKq.
intros second h y r ev rec pre u ls rt mid o K LocalHit H Run Fl End Fr Lo Sep Stack Target Logs(tail&root&stack&Chain&Nest)Early Exec Eq Path0 Enter At0 Out Live Keep Up Read LP Body Flow(x&ls' &rt' &z&val&last&addr&Caller&Xsite&Clear&Xentry&Visit&A&Key&Got&Post&Tail&Exit)Gpre.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Site LocalHit)At0)as At.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Me.
pose proof(path_mapped _ _ _ _ Me Post)as Mp.
pose proof(YhJh s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got LP)as Fresh.
pose proof(YhKV s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got LP PL ltac:(lia)BA ltac:(lia)SP Nib OriginHead Gpre)as Gpost.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Site LocalHit)))as Mh0.
destruct(YgjV s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec pre en x ls' z val addr D Sys At U P Time Floor Order Before After Layout Fr Sep Stack Eq Live Clear Visit A(proj1 Key)Got)as(LivePost&Record&Fields&Zero&Preserve&Transfer).
destruct(YguH _ _ ev o Mp Flow Tail)as[Reject|Warm].
- assert(F:YaX r)by(destruct r;[exact Fl|exact Logic.I]).
exact(YhIn s _ y bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Lo Sep LivePost(creation_packet_exit u en mid y _ last ev r Me F Out Exit Reject)).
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
destruct(YhKd s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit start kb _ last ev rec ca o Mp Fr Sep Before After Flow Alive)as[(v&Lv&Sv&Gv&ToV&Rec&Handles&Reject&Path&TailR)|Deploy].
{ assert(F:YaX r)by(destruct r;[exact Fl|exact Logic.I]).
exact(YhIn s v y bs pl rows n bo arr tx log buf address msg fence first lo ev rec _ Fr Lo Sep Lv(creation_packet_exit u en mid y v last ev r Me F Out Exit TailR)). }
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
destruct(YhKp s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet limit input ctxt s0 k sys lower kb ev rec _ last s ca o D Sys Site(reached_trans _ _ _ _ _ _ LocalHit(reached_trans _ _ _ _ _ _ At0 Post))U P Time Floor Order Before After Layout M KeyGap Mp Fr Sep Stack Nonce L0 PL OutLog BA FL Nib OriginHead SP FB)as(hit&entry&after&stop&sender&Gaft&ReadA&LiveU&Band&Slots&Held&Tables&St&Stored&Step&High&Heap&CA&Sender&KeyA&NextA&RunA&Final).
destruct hit.
{ pose proof(path_mapped _ _ _ _ Mp NextA)as Ma.
assert(F:YaX r)by(destruct r;[exact Fl|exact Logic.I]).
exact(YhKn after y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev rec St ReadA(creation_packet_exit u en mid y after last ev r Me F Out Exit(YguF after stop last ev(YguJ after stop ev o Ma Flow RunA) (YguE _ _ _ Final)))). }
pose proof(Early prior Cut)as((_&_& (((RM&_) &_) &_) &_) &_).
pose proof(YgUd prior after bs tx msg fence first ca pl rows n bo arr log(BuilderKeyBuffer buf)RM Hp Align Held)as Owner.
assert(Hi:forall i,i<=216 ->Yl after ev i=Yl entry ev i).
{ intros i Small;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Next second h y r ev rec after stop o ca sender K LocalHit H Run Fl End(Ygh3 _ _ _ _ _ _ _ Out Body(eq_trans Exit Final)) (reached_trans _ _ _ _ _ _ At0(reached_trans _ _ _ _ _ _ Post NextA))RunA Flow Fr Lo Sep St Tables Sender KeyA CA Owner _ _ _ Stored Step ReadA Gaft).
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
End Qbzu.
Module Qbzv.
Import Qc1 Qd4.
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
Import Qbfb QbgD Qbyy Qbo1 QbzF QGM Qbfu QbmJ Qzv QbWs Qhw Qbk QFc QzN QaU Qnc Qkc Qbb QbzU QbzZ QA1 Qup QdZ QbfW Qbns Qbz4 QbdG Qbdm QXZ Qbz9 Qbdo QfZ Qbz0 Qbz1 Qbfj QbzA Qbnt QbzB Qbdq Qbyz Qbz3 Qbl5 Q18 QyV QbzE Qbgj Qdl QbnH QE5 Qas QZ QT QU Qb1 Qwr Qan QaF Qaa QbQ Qap QbJ QaE QQ Qba Qbu Qac Qai QJ Qab QY QN Qc5 QG Qaz Qiq Qbzu QbxL QbUN Qct.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhKt(head:S)cell dir floor packet stop(start s:S)bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=forall(a z last:S)ev rec ca sender sp m v,reached Yz s YeQ z/\evaluate(YeQ,z)=(Some(panSem.Return v),last) /\ mapped z/\YH ev/\w2n rec+104<=w2n ev/\ w2n m+176<=w2n sp/\w2n sp<=w2n rec/\ empty_word z/\FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\ FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\ Ya z(strlit "cm")m/\Ya z(strlit "kind")(n2w 2) /\ Yiz z(strlit "csnap"::YfL) /\Ya z(strlit "child_mark")sp/\ Ya z(strlit "out_start")(n2w 0) /\Ya z(strlit "out_size")(n2w 0) /\ Ya z(strlit "contract_address")ca/\ Yl z m 16=panSem.Word sender/\Yl z m 32=panSem.Word ca/\ Ybu z bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ Ycp bs tx msg fence first z sender/\Yci z bs tx msg fence first ca/\ (forall q,w2n sp<=w2n q ->memory z q=memory a q) /\ scratchStart<=w2n rec/\YaE a ev rec/\YaE z ev rec/\ Yqc a ev rec/\Yl a ev 216=panSem.Word(n2w 0) /\ (exists tail root stack,YaC a ev rec tail/\nested_frames root stack((ev,rec)::tail)) /\ storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb/\ YoI s z bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yl z m 152=Yl z ev 168 ->Yl z m 160=Yl z ev 176 -> (exists e c,Ya9 last e c) ->Yvr bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first z ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z ->Yvr bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first last.
Theorem YhKu head cell dir floor packet limit op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n(YE bs)+64<=w2n log ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->w2n YG<=w2n pl ->w2n bo+72<=w2n fence -> (exists e c,Ya9 t e c) ->YhKt head cell dir floor packet limit start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YhKr head cell dir floor packet limit start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap L0 PL Out BA FL Nib OriginHead SP FB Post Next. unfold YhKr.
intros second h y r ev rec a stop o ca sender K LocalHit Hframe Run Fl End Return Path Exec Flow Fr Lo Gap Stack Tables Sender Key Ca New Between Zero Chain Stored Step Ra Ga.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Entry.
pose proof(reached_trans _ _ _ _ _ _ LocalHit Path)as At.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Entry At))as Ma.
destruct(YgzF a stop y ev rec ca sender bs tx msg fence first o r Ma Return Exec Flow Fr Gap Stack Sender Ca New)as(sp&fp&m&en&fin&child&Back&Result&NextA&FlowA&RunA&Cm&Kind&Contract&Mark&Mem&Off&Size&Scalars&Low&Bound&Room&Parent&Gl&From&Cell&AtA&AtB&Outside&Kc&Sp&Fp).
pose proof(YghC a en _ _ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first m fp sp NextA Tables Gl Low Outside)as Te.
pose proof(reached_trans _ _ _ _ _ _ At NextA)as Reach.
pose proof(path_mapped _ _ _ _ Ma NextA)as Me.
destruct(YghW en fin m ca child(proj1 Me)Cm Kind Cell FlowA RunA)as(z&last&Loc&Trace&Guard&Rest&Exit).
assert(Gm:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(YgvB input ctxt s0 k s kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo D Entry Reach U P(N.le_trans _ _ _ Time(YaP _ _ _ _ Site))Floor Layout Order Before After Me Te Kc Gm Trace)as(Tz&Kz&Keys&Pass&Keep).
destruct(YhJM input ctxt s0 k sys s s a en z z ca lower kb m fp _ _ bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After NextA Gl Low(fun q I=>Outside q(or_introl I))Trace eq_refl Stored Step)as(Sz&Dz).
pose proof(YhKK head cell dir floor packet limit input ctxt s0 k sys s s a en z z ca lower kb m fp _ _ bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After NextA Gl Low(fun q I=>Outside q(or_introl I))Trace eq_refl Stored Step L0 PL Out BA FL Nib OriginHead SP FB Ga Ma)as(Gz&Replay).
destruct(Yft a ev rec Stack)as(ptr&Ptr&_&Top).
rewrite Sp in Ptr;injection Ptr as<-.
assert(Hi:forall q,w2n rec<=w2n q ->memory z q=memory a q).
{ intros q I;rewrite Keep by lia;apply Outside;right;lia. }
pose proof(Yghp a en z ev rec m fp Fr Gap Gl Keys Fp Bound ltac:(lia)Hi Stack)as Ready.
pose proof(guard_reads a z bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev rec Ra(proj1(proj1 Stack)) (proj1 Tz)Ready Fr Lo Gap Hi(proj1(proj1(proj2 Gz)))Replay)as Rz.
destruct(Yggn en z last m child(proj1(path_mapped _ _ _ _ Me Guard))Loc Cm FlowA Rest)as[(fault&Fail&Same)|(v&depth&Done&_&_&Open&Eval)].
{ pose proof(eq_trans Back(eq_trans Exit Same))as E.
exact(Y35 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first z y E Rz). }
apply(Y35 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first last y(eq_trans Back Exit)).
rewrite Done in Eval.
pose proof(reached_trans _ _ _ _ _ _ Reach(reached_trans _ _ _ _ _ _ Guard Open))as Start.
pose proof Stack as((Ev&Cur& (empty&Em) &_) &_).
assert(Names:forall key val,List.In key YfL ->Ya en key val ->Ya z key val).
{ intros key val I Hv;unfold Ya;rewrite(proj2 Loc)by auto;exact Hv. }
pose proof(proj1(proj2 Fr))as TopEv;change scratchEnd with 2965299200 in TopEv.
refine(Next a z last ev rec ca sender sp m v _ _ _ _ Rz Gz).
2:{ unfold Yl;rewrite(Hi(ev+n2w 168)%w)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite Keep by(rewrite Yq by(pose proof(w2n_lt sp);lia);lia);exact AtA. }
2:{ unfold Yl;rewrite(Hi(ev+n2w 176)%w)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite Keep by(rewrite Yq by(pose proof(w2n_lt sp);lia);lia);exact AtB. }
2:{ destruct Result as[(rv&w&Value&Ret)|(ex0&Err&Same)];[|congruence].
destruct Post as(e&c&S0).
exists e,c;exact(YrO t last e c(eq_sym(eq_trans(End w Ret)(eq_trans Back Exit)))S0). }
refine(conj Start(conj Eval(conj(path_mapped _ _ _ _ Me Guard)(conj Fr(conj Gap(conj Room(conj Top _))))))).
split;[exists empty;rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Em|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Ev|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Cur|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);exact Gm|].
split;[unfold Ya;rewrite(proj2 Loc)by auto;exact Cm|].
split;[unfold Ya;rewrite(proj2 Loc)by auto;exact Kind|].
split.
{ intros key[<-|In];[exact(proj1 Loc)|].
destruct(Scalars key In)as(w0&H0);exists w0;now apply Names. }
split;[apply Names;[left;reflexivity|exact Mark]|].
split;[apply Names;[cbn[YfL List.map List.In];auto 8|exact Off]|].
split;[apply Names;[cbn[YfL List.map List.In];auto 8|exact Size]|].
split;[apply Names;[cbn[YfL List.map List.In];auto 8|exact Contract]|].
split;[unfold Yl;rewrite Keep by(rewrite Yq by(pose proof(w2n_lt sp);lia);lia);exact From|].
split;[unfold Yl;rewrite Keep by(rewrite Yq by(pose proof(w2n_lt sp);lia);lia);exact Cell|].
split;[exact Tz|].
split.
{ refine(YgB a z bs tx msg fence first sender _ Key).
intros owns R;apply Pass.
refine(Yji a en bs tx msg fence first owns R(YbH _ _ _ _ NextA) (reached_byte_order _ _ _ _ NextA)_ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
split;[exact Kz|].
split;[intros q I;rewrite Keep by lia;apply Outside;right;exact I|].
exact(conj Lo(conj Stack(conj Ready(conj Between(conj Zero(conj Chain(conj Sz Dz))))))).
Qed.
End Qbzv.
Module Qbzw.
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
Import QZ QT QU Qaa Qap QQ Qnk QjY QN Qar Qwz QiK Qil QJ QHM Qng Qbv Qco QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhKv input ctxt s0 k(s opened entry:S)m ev child cr aa ak:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)(Yh guestFn_frame_open)s ->mapped s ->YZ s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->Ya s(strlit "msg")m ->Ya s(strlit "kind")(n2w 2) ->Yl s m 152=panSem.Word aa ->Yl s m 160=panSem.Word ak ->w2n aa+32<=scratchStart ->w2n ak+32<=scratchStart ->evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return(ValWord child)),opened) ->YH child ->w2n cr+104<=w2n child -> (forall a,~YIJ cr a ->memory entry a=memory opened a) ->Yl entry child 168=panSem.Word aa/\Yl entry child 176=panSem.Word ak.
Proof.
intros D Site M(hp&fp&sp& (Hp&Fp&Sp) &Ord)Ev Ptr Room Msg Kind AA AK BA BK Open Fr Gap Keep.
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp))in Sp.
rewrite Ptr in Sp;injection Sp as<-.
pose proof Ord as(_&_&Floor&Low&_).
assert(P:YaH s hp fp m)by(exact(conj Hp(conj Fp Ptr))).
pose proof(YH7 s opened ev m fp m _ _ M Ev Msg Fp Ptr Low(or_intror(N.le_refl _))Room(Ybx s m 120)Open)as CodeRoom.
assert(LA:load_table(memory s)m 152=aa)by(unfold load_table;unfold Yl in AA;rewrite AA;reflexivity).
assert(LK:load_table(memory s)m 160=ak)by(unfold load_table;unfold Yl in AK;rewrite AK;reflexivity).
destruct(Yd0A input ctxt s0 k s opened m(n2w 2) (ValWord child)hp fp m D Site Kind Msg P Ord(N.le_refl _)Room CodeRoom ltac:(intros i[-> | ->];[rewrite LA;exact BA|rewrite LK;exact BK])Open)as(c& [= <-] &_& (CA&CK) &_&_).
assert(Above:forall i,i=168 \/i=176 ->Yl entry child i=Yl opened child i).
{ intros i I;apply Keep;intros(j&J&Eq);apply(f_equal w2n)in Eq.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite !Above by auto;rewrite !Ybx,CA,CK,LA,LK;auto.
Qed.
End Qbzw.
Module Qbzx.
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
Import QCi QfZ QGK Qbl5 Qbl6 Qzv Qbnm Qbnj QDs Qbni Qdl QbZ QE5 Qas QZ QT QcS Qca QcK Qil Qan Qaa Qap QaG Qah QaE QbP QQ QbF Qac Qai Qy5 Qaf QJ Qab QY QN Qc5 QG Qbye QbzP QbzQ QbzS QA1 Qup QbyM QdZ QbWw Qb9E Qbyg Qbyj Qbyi.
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
Lemma YhKw head cell dir floor packet stop parent sys input ctxt s0 k lower(entry final:S)child cr cm sender recipient out:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_frame_start)entry ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n pl ->storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step entry ->evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->lower<=clock final ->sourceBase<=w2n bs ->YF entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yl entry child 112=panSem.Word cm ->YeK(w2n cr)(globals entry) ->Yhy entry child(cr+n2w 103)%w ->Ready entry ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->Yl entry cm 16=panSem.Word sender ->Yl entry cm 32=panSem.Word recipient ->Ycp bs tx msg fence first entry sender ->Yci entry bs tx msg fence first recipient ->YF origin parent ->Yge origin bs pl rows n bo arr tx log buf address msg fence first lo ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->Y5w start pl ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry ->YMT entry bs tx msg ->YhIs pre bs pl rows n bo arr tx log builder msg fence first final.
Proof.
intros D start U P Sys Main Before After Front Layout Prior Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C Parent Packet L0 PL Out BA FL Nib OriginHead Input FP FB Gentry Reads.
pose proof(reached_trans _ _ _ _ _ _ Sys Main)as R.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M R)as Mi.
pose proof(Ye8 input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
refine(YhJ0 pre bs pl rows n bo arr tx log builder msg fence first entry final child cr out Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ Pro Run Body))as Cut.
pose proof(YR5 pre bs pl rows n bo arr tx log builder msg fence first entry p E Init)as Seed.
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Act:YF p child)by(change(YF(Yj p)child);now rewrite E).
assert(Cells:forall q i,Yl p q i=Yl entry q i)by(intros;unfold Yl;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
pose proof(Yca entry p _ _ _ _ _ _(Ya0 entry p _ _ _ _ _ E)C)as Key.
pose proof(Yghk input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient D U P Visit Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgB entry p _ _ _ _ _ sender(Ya0 entry p _ _ _ _ _ E)A) (or_intror Key))as Move.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;pose proof(w2n_lt child);lia).
pose proof(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After entry p E Prior)as Initial.
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry p E Gentry)as Gp.
pose proof(YhIq head cell dir floor packet stop parent origin buf address lo kb sys input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log msg fence first sender recipient D U P Sys(reached_trans _ _ _ _ _ _ Main Pro)Layout Initial Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgB entry p _ _ _ _ _ sender(Ya0 entry p _ _ _ _ _ E)A) (or_intror Key)Parent Packet L0 PL Out BA FL Front Nib OriginHead FP FB Gp)as KeepCatalog.
refine(YhIx pre bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k p z child(cr+n2w 103)%w lower r D Visit Act Fr ltac:(lia)_ _ Low(YhIy pre bs pl rows n bo arr tx log builder msg fence first entry p E(conj Init Reads))Body Flow Cut _).
- change(Yhy(Yj p)child(cr+n2w 103)%w);now rewrite E.
- intros w High site s args b ls rt Reach Here Enter outcome t Call Good.
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(_&_&Keep).
refine(Keep w ltac:(lia)_).
intros u y rv Seen Exit.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Reach Here Enter)as At.
pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Visit Reach))as Cs.
assert(B:b=Yh guestFn_move_ether)by(rewrite(Qca.entry_body s _ _ _ _ _ Cs Enter);reflexivity).
rewrite B in At.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Read.
refine(YfuO input ctxt s0 k p u y rv w lower D U P(N.le_trans _ _ _ Cut(Ya7 _ _ _ _ _ _ _ _ Read Body Exit))Visit Read ltac:(lia)_ Exit).
rewrite G;destruct Order as(fp&sp&Fp&Sp&Le);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
- intros site s args b ls rt Reach Here Enter outcome t Call Good.
split.
2:exact(proj2(KeepCatalog site s args b ls rt Reach Here Enter outcome t Call Good)).
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(Tt& (Rt&Kt&Lt) &_).
destruct Seed as(_&Rp&Kp&_).
split;[exact Tt|split;[intros owns H;exact(Rt owns(Rp owns H))|]].
split;[intros i I;exact(eq_trans(Kt i I)(Kp i I))|exact Lt].
Qed.
End Prologue.
End Qbzx.
Module Qbzy.
Import Qc1 Qd4.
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
Import QCi Qbnz Qbo0 QGk QbzG Qbg3 QGl Qbg2 Qbl6 QbWw Qxd Qbgn QbZ Qbnh Qag Qj1 Qb4 Qab Qae Qar QbgD Qbyy Qbo1 QbzF Qbfu QbmJ Qbl5 Qzv Q18 Qdl QE5 QbWs Qas QZ QT Qan QaF Qaa QbQ Qap Qbk QaE QQ Qbu Qai QJ QaU QY QN QG Qbb Qah QH8 QA1 QbyM QbzT QdZ Qb5 Qbzv Qbzw QbxL Qbzx Qbyw Qbyg Qbtv QbgU Qup QbrY QeR QaG Qng Qco Qbv QbP.
Open Scope N_scope.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate guestAst Yi.
Theorem YhKx head cell dir floor packet stop input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let boot:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->reached QG.entry_call boot main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n YG<=w2n pl ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->Ycs s ->lo=w2n packet+96 ->w2n pl+64<=w2n bs ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Ybe boot pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC boot))YaF ->Y5w boot pl ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YhKt head cell dir floor packet stop boot s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D boot main builder U P Sys Dispatch Clock Floor Front Before After Layout Good(parent&pr&_&_&_&E0&_)L0 PL Out BA FL Nib OriginHead Input FP FB.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
pose proof(N.le_trans _ _ _ Clock(YaP _ _ _ _ Dispatch))as Time.
unfold YhKt.
intros a z last ev rec ca sender sp m v(Reach&Eval&Mz&Fr&Sep&Room&Cap&Empty&Ez&Cz&Ptr&Cm&Kind&Sc&Sp&Off&Size&Ca&From&Target&Tbl&Sender&K&High&_&_&_&_&_&_&Stored&Prior)AA AK Post ReadZ Gz.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(Yghf Yz s z last m ca ev rec sp v Mz Cm Kind Sc Sp Off Size Ca Ez Cz Reach Eval)as(op&opened&child&cr&entry&final&out&Path&E&Msg&Tag&Open&At&_&G&Act&C&_&Record&SavedMark&_&Output&_&Other&Call&End).
pose proof(YWY input ctxt s0 k lower _ s z D U P Site Reach Time)as Arena.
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
{ rewrite J.
pose proof Stored as(_&_&LL&_&_&_&_&_&_&Seed).
destruct Seed as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
destruct Dir as(_&_&_&_&_&_&J0&_);exact J0. }
assert(Sent:Yl entry m 16=panSem.Word sender).
{ unfold Yl;rewrite Upper by(rewrite Yq by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:Ycp bs tx msg fence first entry sender).
{ exact(YgB z entry _ _ _ _ _ sender(proj1 Sw)Sender). }
assert(Keys:forall key,In key Yr3 ->FLOOKUP(globals entry)key=FLOOKUP(globals z)key).
{ intros key I0.
pose proof(proj1(forallb_forall _ _)QH8.YVv key I0)as Pass;apply andb_true_iff in Pass as[Cl B].
rewrite G,(Yao _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge. }
pose proof(proj1 Tbl)as(hp&old&fresh&warm&H&Al&Lim&_).
change(w2n hp<=scratchStart)in Lim.
assert(Initial:YoI s entry bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ refine(YgyN s z entry hp hp bs pl rows n bo arr tx log buf address msg fence first lo kb H(Hp hp H)Al(conj(N.le_refl _)Lim) (eq_trans(YbH _ _ _ _ At)(eq_sym(YbH _ _ _ _ Reach))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Reach)))Keys Before After _ Prior).
intros;apply Lower;lia. }
assert(Low:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Floor).
assert(Ge0:YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop entry).
{ refine(YwU head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z entry Mz(eq_trans(YbH _ _ _ _ At)(eq_sym(YbH _ _ _ _ Reach))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Reach)))_ _ _ Gz).
- intros key I0;rewrite G,<-Ge.
refine(Yao key Yd2F _(Yh guestFn_frame_open,op) (proj1 Mop)_ _ _ Open);destruct I0 as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity.
- rewrite G,<-Ge.
refine(Yao(Yag true)Yd2F _(Yh guestFn_frame_open,op) (proj1 Mop)_ _ _ Open);vm_compute;reflexivity.
- intros;apply Lower;lia. }
assert(Map:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YhGW z bs pl rows n bo arr tx log builder msg fence first ev ReadZ Ez)as(aa&ak&Linked).
destruct(YhJJ z bs pl rows n bo arr tx log builder msg fence first ev aa ak Linked)as(BA0&BK0).
destruct(YhKv input ctxt s0 k op opened entry m ev child cr(load_table(memory z)ev 168) (load_table(memory z)ev 176)D(reached_trans _ _ _ _ _ _ Site Path)Mop ltac:(change(YZ(Yj op));now rewrite E)ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Ptr)Bound Msg Tag ltac:(unfold Yl;rewrite Me;exact(eq_trans AA(Ybx z ev 168)))ltac:(unfold Yl;rewrite Me;exact(eq_trans AK(Ybx z ev 176)))BA0 BK0 Open Fc Gap Other)as(AddrA&AddrK).
assert(Mode:Yz1 entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj Journal(conj Sent(conj To(conj SenderEntry(or_intror Ke)))))). }
pose proof(reached_trans _ _ _ _ _ _ Site At)as Root.
pose proof(Ye8 input ctxt s0 k _ _ entry(strlit "evm_empty")D Root(or_introl eq_refl))as Emp.
destruct(YhA1 input ctxt s0 k lower entry final child cr out m D Map Root Emp Act C Fc Gap Bottom Link Mode U P TimeE Call)as(Ef&Cf&_&KeepF).
assert(Reads:Yr0 z entry bs tx msg).
{ destruct(proj1 Tbl)as(p&old0&fresh0&warm0&Lay).
pose proof(proj1 Lay)as Ptr0;unfold Yn in Ptr0,H;rewrite H in Ptr0;injection Ptr0 as<-.
refine(Yh5I z entry bs pl rows n bo arr tx log builder msg fence first hp hp old0 fresh0 warm0 Lay(Hp hp H) (N.le_refl _) (eq_trans(YbH _ _ _ _ At)(eq_sym(YbH _ _ _ _ Reach))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Reach)))_).
intros q I;apply Lower;pose proof(YuH z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay q I);lia. }
pose proof(YhKw z bs pl rows n bo arr tx log s buf address lo kb msg fence first head cell dir floor packet stop parent sys input ctxt s0 k lower entry final child cr m sender ca out D U P Sys(reached_trans _ _ _ _ _ _ Dispatch At)Before After Front Layout Initial Call TimeE Low Act C Fc Bottom Gap Link Order Fresh(conj Te Sw)Journal Sent To SenderEntry Ke E0 Good L0 PL Out BA FL Nib OriginHead Input FP FB Ge0(proj1(Reads(head_reads z bs pl rows n bo arr tx log builder msg fence first ReadZ))))as Final.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dl&_&Bl&_).
destruct(evaluate_invariants _ _ _ _ Call)as(Df&_&Bf&_).
assert(L:forall i,i=168 \/i=176 ->Yl last child i=Yl entry child i).
{ intros i I;destruct(YfS0 child cr i Fc Gap I)as(Away&Hi).
unfold Yl;rewrite(f_equal fst End:memory last=memory final).
apply KeepF;first[lia|now right|left;right;exists i;auto|exact Away]. }
refine(YhJK z last bs pl rows n bo arr tx log builder msg fence first ev child cr _(proj1(proj1(proj2 Gz))) (proj2(proj2 Linked))_ _ Fc Bottom Gap(eq_trans(L 168(or_introl eq_refl))AddrA)(eq_trans(L 176(or_intror eq_refl))AddrK)Post).
- refine(YhIu z bs pl rows n bo arr tx log builder msg fence first final last End _ _ Final).
+rewrite Dl,Df,(YbH _ _ _ _ At);exact(YbH _ _ _ _ Reach).
+rewrite Bl,Bf,(reached_byte_order _ _ _ _ At);exact(reached_byte_order _ _ _ _ Reach).
- unfold YF;now rewrite(f_equal snd End:globals last=globals final).
- now rewrite(f_equal snd End:globals last=globals final).
Qed.
End Qbzy.
Module Qbzz.
Import QnM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbmR Qbvo Qbw8 QbwE QbwF QbwC QbwB QmB QE5 QcE QT Qaw Qan FrameIterationWork Qa3 Qcj QaE Qbp QaP QQ QaH Qai Qay QJ QY QN QG Qao Qaz QdZ.
Import Qas Qiq QbvH QbwZ Qac Qbwa QbxK Qba Qcm QbU8 QeD QmW QbyM QbWs Qbyd Qb8m QbgI QoL Qbbl Qae Qab Qb7 QbS Qup Qbyx QbWx QbWw QbUN QA1 Qbzy Qbzv Qbzu Qbzt Q6B.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Switch.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation lo:=(w2n packet+96).
Lemma YhKy input ctxt s0 k lower sys cut x y kb j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->mapped head ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybe start pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n(YE bs)+64<=w2n log ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->Yaj bs tx ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->lower<=cut ->Y5w start pl ->YAK start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->Yrj head cut ->Qbp.driver_prefix head x ->Yam Yap x=true ->cut<clock x ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->Yfn bs tx msg fence first x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yge x bs pl rows n bo arr tx log buf address msg fence first lo ->Yw9 start y bs tx msg fence first ->Yb4 start y ->evaluate(YR,dec_clock x)=(None,y) ->source_work YA YR(dec_clock x)=Some j ->YhEj YhDs(dec_clock x)y j -> (YbS(dec_clock x)y j ->Yvr bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first y) ->Yvr bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first y.
Proof.
intros D Start main M Mh U P Sys Path Time SP Nib PL B After O BA Low KeyGap Older Above Stop Order Fit LogLow Pl Bo Le Input Earlier Past Pr On Lt G Ready Layout Logs Sep Bank Run W Case Rest.
pose proof(path_mapped _ _ _ _ Mh(Yck head x Pr))as Ma.
destruct(YhFG(dec_clock x)y j Ma Run W Case)as[Finish|(pc&b&u&Pc&Fetch&Price&Kind&Site&Call&End)].
{ exact(Rest Finish). }
set(en:=Ybp(YaZ(dec_clock x))pc)in*.
destruct(Yfo x On)as(w&Enter&Pos&Cl).
pose proof(reached_child _ _ _ _ _ _(Yck head x Pr)(while_body_run _ _ _ w Enter Pos Cl))as Iter.
pose proof(proj2(proj2(Earlier x Pr On Lt)))as Joint.
assert(Fund:YvN start head en lower bs pl rows n bo arr tx log buf address msg fence first lo).
{ exists cut,x;exact(conj Le(conj Pr(conj On(conj Lt(conj eq_refl(conj Earlier Past)))))). }
rewrite Start in M,U,P,Sys,Input,Layout,Fund,Nib.
destruct(classic(w2n b=244 \/w2n b=250))as[Quiet|Other].
2:destruct(classic(w2n b=241 \/w2n b=242))as[Paid|Last].
all:apply(Y35 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first u y End).
3:{ assert(Create:w2n b=240 \/w2n b=245)by lia.
destruct Bank as(ev&rec&tail&root&stack& (St&_) &_).
pose proof(reached_trans _ _ _ _ _ _ Iter Site)as Hit.
pose proof(reached_trans _ _ _ _ _ _ Path Hit)as Sub.
pose proof(YpY _ _ _ _ _ _ _ _ _ _ _ _(dec_clock x)en eq_refl Joint)as J.
pose proof(Yj6 _ x en bs pl rows n bo arr tx log buf address msg fence first lo kb B After eq_refl Layout)as L.
pose proof(Yw3 bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Logs)as H.
assert(Floor:w2n YG<=w2n bs)by lia.
refine(creation_dispatch_reads cell dir floor packet stop(w2n b)input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M(Yaa guestAst _ s0 D)U P Sys Path Hit Time Fund Floor KeyGap Create Fetch Call After B J(Y8f msg tx x en eq_refl(proj1(proj2 G))) (Yox bs tx msg fence first x en eq_refl Ready)L H SP PL ltac:(lia)ltac:(lia)BA Bo Nib(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl G)_).
refine(YhKs head cell dir floor packet stop(w2n b)input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M U P Sys Sub Time Floor Order B After L KeyGap eq_refl PL O BA Low Nib(YjX input ctxt s0 k sys _ head D Sys Path)SP Bo _).
refine(YhKu head cell dir floor packet stop(w2n b)input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M U P Sys Sub Time Floor Order B After L KeyGap eq_refl PL O BA Low Nib(YjX input ctxt s0 k sys _ head D Sys Path)SP Bo(ex_intro _ ev(ex_intro _ rec(YrO y u ev rec(eq_sym End)St)))_).
refine(YhKx head cell dir floor packet stop input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf address msg fence first lo kb D U P Sys Sub Time Floor SP B After L H _ eq_refl PL O BA Low Nib(YjX input ctxt s0 k sys _ head D Sys Path)Input Pl Bo).
destruct J as(_& (c&r&a&d&Fr&Lo&Gap&Stack&_) &_).
exists c,r;auto. }
2:{
destruct Bank as(ev&rec&tail&root&stack& (St&_) &_).
exact(YhJL cell dir floor packet stop(w2n b)input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M(Yaa guestAst _ s0 D)U P Sys Path(reached_trans _ _ _ _ _ _ Iter Site)Time Fund ltac:(lia)KeyGap Paid Fetch Call After B(YpY _ _ _ _ _ _ _ _ _ _ _ _(dec_clock x)en eq_refl Joint) (Y8f msg tx x en eq_refl(proj1(proj2 G))) (Yox bs tx msg fence first x en eq_refl Ready) (Yj6 _ x en bs pl rows n bo arr tx log buf address msg fence first lo kb B After eq_refl Layout) (Yw3 bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Logs)SP eq_refl PL O BA Low Nib Input Pl Bo(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl G) (ex_intro _ ev(ex_intro _ rec(YrO y u ev rec(eq_sym End)St)))). }
destruct Bank as(ev&rec&tail&root&stack& ((E&R&_) &_) &Nest&Spill&_).
destruct(proj2 Sep ev rec tail(conj E(conj R Spill)))as(owns& (hp&_&_&_&Ptr&Al&Cap&_) &_).
assert(Hp:Yn u hp)by(change(Yn(Yj u)hp);rewrite<-End;exact Ptr).
exact(YhIp(w2n b)input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M(Yaa guestAst _ s0 D)U P Sys Path(reached_trans _ _ _ _ _ _ Iter Site)Time Fund ltac:(lia)KeyGap Quiet Fetch Call After B(YpY _ _ _ _ _ _ _ _ _ _ _ _(dec_clock x)en eq_refl Joint) (Y8f msg tx x en eq_refl(proj1(proj2 G))) (Yox bs tx msg fence first x en eq_refl Ready) (Yj6 _ x en bs pl rows n bo arr tx log buf address msg fence first lo kb B After eq_refl Layout)SP(ex_intro _ hp(conj Hp(conj Al Cap)))PL Input).
Qed.
End Switch.
End Qbzz.
Module Qc00.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbwB QbSI QbgI Qgp Qaa QfB QbJ QaG Qbu Qbc QBh Qct QN Qa2 Qae Qs7 QbwA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Import QbwD Qbgz Qbxk Qbxj Qup QQ QZ Qap Qad Qb4 Q6B Qbxl Qab Qgl.
Import Qbxm Qbwd QZV Qbxn QuV.
Definition YhKz(s t:S):Prop:=forall child rec p r tail,YaC s child rec((p,r)::tail) ->Ya9 t p r/\ Yv8 t p r/\YcG t p r/\YzI t tail/\ exists l,YEY t p r l/\Yl t p 88=panSem.Word l.
Lemma YhL0(start s en z t:S)child top ev rec tail bs tx msg fence first hp:Yw9 start s bs tx msg fence first ->YhKz s t ->YaC s child top((ev,rec)::tail) ->Yk4 s en ->Yfn bs tx msg fence first s ->Ys7 s ->Yn s hp ->w2n msg+176<=scratchStart ->mapped z -> (Yj t=Yj z \/exists h u,Yj h=Yj z/\ evaluate(Yyh,h)=(None,u) /\Yj t=Yj u) ->YKO en z ev rec bs tx msg fence first -> (return_view z ev rec ->YhHT s z ev hp) ->YvQ t ev rec tail.
Proof.
intros(((c&r&frames&root&stack&Live&Nest&Ch&_) &X) &CR)Next Current(High&_)Read Old Hp Low M End Exit Origin.
destruct(Next child top ev rec tail Current)as(New&Ex&Full&Tail&l&Place&Slot).
pose proof Current as(E&R&Chain).
pose proof(proj1 Live)as(V&C&_);unfold YF in V,E.
rewrite V in E;injection E as<-;rewrite C in R;injection R as<-.
pose proof(YmQ s _ _ _ Ch _ Chain)as Eq;injection Eq as Eq;subst frames.
destruct(X c r _ Current)as((old&_& (_&Tl&_) &_) &_).
pose proof(YhEX s c r _ bs tx msg fence first hp Current Read(CR c r _ Current)Hp)as Below.
inversion Nest as[|root' stack0 p' pr' tl ch rc NP Frc BelowC Gapc];subst.
destruct(YaK _ _ _ NP)as((Fr&Gap&_) &_).
pose proof(proj1 Frc)as Bottom.
assert(St:Ycs t).
{ exists ev,rec;refine(conj Fr(conj _(conj Gap New)));lia. }
destruct(YgkT en z t ev rec bs tx msg fence first Low M St End Exit)as((_&Obs&_) &_).
assert(Post:forall a,YhHP ev rec a ->memory t a=memory z a).
{ intros a Watch.
destruct End as[F|(h&u&H&Run&U)].
- now rewrite(f_equal(@memory 64 _)F:memory t=memory z).
- assert(Mh:mapped h)by(change(mapped(Yj h));now rewrite H).
assert(L:Ya9 u ev rec)by(change(Ya9(Yj u)ev rec);now rewrite<-U).
rewrite(f_equal(@memory 64 _)U:memory t=memory u),<-(f_equal(@memory 64 _)H:memory h=memory z).
exact(proj2(proj2(YhHQ h u ev rec Mh Fr Gap L Run))a Watch). }
specialize(Origin(ex_intro _ t(ex_intro _ l(conj Full(conj Slot(conj Place Post)))))).
split;[exact Full|split;[exact Tail|]].
refine(YhFM t ev rec tail _ Full Tail).
refine(YhEY s t ev rec tail hp(proj1(proj1(Old c r _ Current)))_ _ _).
- intros p q I;exact(Below p q(or_intror I)).
- intros p q I.
destruct(Ymh _ _ _ _ _ NP p q I)as(Above&Fp).
refine(Y54 s t ev p q _ Fp Above(Tl p q(or_intror I))).
intros a A;rewrite Obs;[apply High;change(w2n Yy)with scratchStart;lia|].
split;[now right|intro Bad;subst a;rewrite Yq in A by(pose proof(w2n_lt ev);lia);lia].
- intros b len Alloc;apply Origin.
exact(proj1(YhHO z t ev rec Fr Full(fun a W=>Post a(or_introl W)))b len Alloc).
Qed.
End Qc00.
Module Qc01.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import Qfa Q9a Qhi QZ QT Qaa Qap QaG QaV QaY QQ QdT Qes Qct QJ QCG Qnw QN Qa2.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QuV.
Definition Y0G(s t:S)ev:Prop:= (forall i,i=8 \/i=88 \/i=232 ->Yl t ev i=Yl s ev i) /\ exists sp cap,Yl t ev 16=panSem.Word sp/\Yl t ev 232=panSem.Word cap/\w2n sp<=w2n cap.
Lemma push_slots(s t:S)ev r:mapped s ->YH ev ->YF s ev ->Yhs s ev ->Yjb s ev -> (forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yah r -> (exists rv,r=Some(panSem.Return rv)) /\globals t=globals s/\Y0G s t ev.
Proof.
intros M Fr Ev(base&sp&cap&fp&top&B&Sp&Cap&Size&Limit&Low&Gap&Hi&Lo&Floor&Ordered&Top)Fit Width Run Flow.
unfold Yjb,Ybw in Fit;rewrite Sp,Cap in Fit;cbn in Fit.
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(YSB s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(Full&_);lia. }
destruct(Ydfg s t ev base sp cap fp top rv M Fr Ev B Sp Cap(proj1 Fit) (proj2 Fit)Low Gap Hi Lo Floor Ordered Top Width Run)as(G&_).
split;[now exists rv|split;[exact G|split]].
- intros i I;unfold Yl;apply(Y2j s t ev base cap sp rv M Fr Ev B Sp Cap(proj1 Fit) (proj2 Fit)ltac:(pose proof(w2n_lt ev);lia)Width Run).
+unfold Ymy;rewrite Yq by(pose proof(proj1(proj2 Fr));change scratchEnd with 2965299200 in*;change(dimword 64)with 18446744073709551616;lia);lia.
+intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;destruct I as[->|[->| ->]];discriminate Eq.
- destruct(Yd9F s t ev base sp cap fp top rv M Fr Ev B Sp Cap(proj1 Fit) (proj2 Fit)Low Gap Hi Lo Floor Ordered Top Width Run)as(b&h&c&_&_&_&H&C&L&_).
exists h,c;auto.
Qed.
Lemma YhL1(s t:S)args ev rec r:mapped s ->YH ev ->Ya9 s ev rec ->Yjb s ev ->evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->r=None/\globals t=globals s/\Y0G s t ev.
Proof.
intros M Fr(Ev&Cur&Empty&Stack)Bank Run Flow;unfold discard in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(clock s=?0)eqn:Clock in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
assert(Enter:QJ.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(YFr s args p ls sh(proj1 M)Enter)as(-> &Width).
rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in*.
destruct(evaluate(Yh guestFn_stack_push,en))as[[res|]z]eqn:Body in Run; [destruct res|];try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
- destruct(negb _)in Run;[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate|injection Run as<- <-].
split;[reflexivity|exact(proj2(push_slots en z ev _ M Fr Ev Stack Bank Width Body Logic.I))].
- injection Run as<- <-;destruct Flow as[Bad|(exn&Eq)];[discriminate|injection Eq as -> ->].
destruct(push_slots en z ev _ M Fr Ev Stack Bank Width Body eq_refl)as((rv&Bad) &_);discriminate Bad.
Qed.
End Qc01.
Module Qc02.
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
Import panSem.
Import lemmas.
Import SourceSemantics Parameters.
Import asm.
Import alignment.
Import ffi.
Import QuV QZV QZ Qgp Qhh Q0R Qaa QbJ QaG QQ Qbu QCW QBh Qai QbEN QAK Qct QN QG Qa2 QDP.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Lemma YhL2 {F}(start s y:state 64 F)lower ev rec parent prev rest:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock s ->clock y<=clock s ->Yv2 start s ->YaC s ev rec((parent,prev)::rest) ->Yeu s y parent prev ->Ya9 y parent prev ->Yv8 y parent prev ->YvQ y parent prev rest -> (exists l,YEY y parent prev l/\Yl y parent 88=panSem.Word l) ->Yv2 start y.
Proof.
intros M Base U0 P0 Low Clk((c&r&frames&root&stack& ((Ec&Rc&_) &_) &N&Sp&L&PB) &X)Chain Obs St Ex Packet(l&Place&Slot).
assert(U:YC QG.entry_call start(lower+1)).
{ intros p s0 f args b ls sh Ok At C Q Time;exact(U0 p s0 f args b ls sh Ok At C Q ltac:(lia)). }
assert(P:YB QG.entry_call start(lower+1)).
{ intros tag a scratch frame At Time;exact(P0 tag a scratch frame At ltac:(lia)). }
pose proof St as(Act&Cur&_).
destruct(X ev rec _ Chain)as((old&_& (_&Tl&_) &_) &_&_&Parked).
destruct Chain as(E&R&Chain).
unfold YF in E,Ec;rewrite E in Ec;injection Ec as<-;rewrite R in Rc;injection Rc as<-.
pose proof(YmQ _ _ _ _ Sp _ Chain)as Eq;injection Eq as Eq;subst frames.
inversion N as[|root' stack0 p' pr' tl ch rc NP Frc Below Gapc];subst.
inversion Sp as[|e r p0 q0 kind msg tl Kind Link SpP];subst.
destruct(spill_head _ _ _ _ SpP)as(t0&Ht);injection Ht as<- <- <-.
inversion L as[|r p1 kind1 st1 R8 R16 K1 Launched LP];subst.
assert(Ep:p1=prev).
{ destruct Link as(_&V&_);unfold Yl in*;congruence. }
subst p1.
destruct(YaK _ _ _ NP)as((FrP&GapP&_) &_).
assert(Obs16:forall i,List.In i[16;48;56] ->Yl y prev i=Yl s prev i).
{ intros i I;unfold Yl;apply Obs;apply(Y9t parent prev prev i GapP(or_introl eq_refl)); [destruct I as[<-|[<-|[<-|[]]]];lia|destruct I as[<-|[<-|[<-|[]]]];discriminate]. }
pose proof(YfEl start s y lower root stack0 ev rec parent prev rest M Base U P Low N LP Act Cur Obs16)as Rec.
destruct(YZa start s y root stack0 parent prev rest NP SpP LP Clk(fun a A=>Obs a A))as(SpY&LY).
assert(High:forall a,w2n parent+280<=w2n a ->memory y a=memory s a).
{ intros a Hi;apply Obs;split;[right;exact Hi|].
intro Collision;subst a;rewrite Yq in Hi by(pose proof(proj1(proj2 FrP));change scratchEnd with 2965299200 in*;change(dimword 64)with 18446744073709551616;lia);lia. }
assert(PBy:parked_banks(memory y)rest=true).
{ rewrite(YfEb s y root stack0 parent prev rest NP High).
cbn[parked_banks]in PB;apply andb_true_iff in PB as(_&Ok);exact Ok. }
split.
- exists parent,prev,rest,root,stack0.
exact(conj(conj St(conj Ex Rec))(conj NP(conj SpY(conj LY PBy)))).
- intros q v tail(Q&V&Ch).
unfold YF in Q,Act;rewrite Act in Q;injection Q as<-;rewrite Cur in V;injection V as<-.
pose proof(YmQ _ _ _ _ Ch _ SpY)as Eq1;injection Eq1 as ->.
split;[exists l;exact(conj(conj St(conj Ex Rec))(conj Packet(conj Place Slot)))|].
exact(YfRb s y root stack0 parent prev rest NP(fun p b I=>Tl p b(or_intror I))Parked High).
Qed.
End Qc02.
Module Qc03.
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
Import QuV QZV QbsY QA1 Qup Qbgz QXj QZ Qcs Qaa FrameIterationWork Qa3 QaP QQ QCW QBh Qct Qab QN Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qc01 Qbh0 Q9a QTf Qag QA4 Qwd QaG Qap Qa2 Qbv.
Lemma YhL3(start x en z:S)child rec parent prev kind message rest rv bs pl rows n bo arr tx log buf msg fence first:Yv2 start x ->Ytb x en child rec parent prev kind message rest ->Yk4 x en ->YEE bs pl rows n bo arr tx log buf msg fence first en ->YmA en parent prev ->mapped en ->evaluate(Qcs.finish_body,en)=(Some(panSem.Return rv),z) ->YF z parent ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord prev) ->w2n(load_table(memory x)rec 48)<=w2n prev ->Y0G en z parent ->Ya9 z parent prev/\Yv8 z parent prev/\ exists l,YEY z parent prev l/\Yl z parent 88=panSem.Word l.
Proof.
intros(_&All) (Chain&Link&NZ&Fc&Lo&Gap&Above&Fr&Room&Act&Cur&EnLink) (High&Keys&_) (_&e&q&p&r&tag&m& (Ev&R& (ew&Empty) &_) &L&_& (base&old&cap&B&_&C&_&Limit&Bottom&End) &_) (_&Apart)M Run A Rc Mark(Keep&sp&cap' &H&Cp&Size).
unfold YF in Ev,Act;rewrite Act in Ev;injection Ev as<-;rewrite Cur in R;injection R as<-.
destruct L as(Eq&_);rewrite(proj1 EnLink)in Eq;injection Eq as<-.
rewrite Keep,C in Cp by auto;injection Cp as<-.
destruct(All child rec _ Chain)as((l0& ((_&_&a&b&E&D&_&_&_&Tag) &_) ) & (l&Place&Slot) &_).
unfold YF in E;rewrite(proj1 Chain)in E;injection E as<-;rewrite(proj1(proj2 Chain))in D;injection D as<-.
destruct Tag as[Bad|Valid];[rewrite(proj1(proj2(proj2 Link)))in Bad;injection Bad as Eq;contradiction|].
destruct(Ydyx _ _ Valid)as(_&_&Low&Ordered&_).
destruct(Yg8f en z rec rv(proj1 M)Cur Run)as(Fp&Top).
assert(Word:forall i,i<=56 ->load_table(memory en)rec i=load_table(memory x)rec i).
{ intros i Sm;unfold load_table;rewrite High;[reflexivity|].
change(w2n Yy)with scratchStart;rewrite Yq by(pose proof(w2n_lt child);lia);lia. }
rewrite Word in Fp,Top by lia.
assert(Bz:Yl z parent 8=panSem.Word base)by(rewrite Keep by auto;exact B).
assert(Cz:Yl z parent 232=panSem.Word cap)by(rewrite Keep by auto;exact C).
split.
- split;[exact A|split;[exact Rc|split]].
+exists ew;rewrite(Yao _ _ empty_key_call_graph(Qcs.finish_body,en)(proj1 M)eq_refl _ _ Run);exact Empty.
+exists base,sp,cap,(load_table(memory x)rec 56),(load_table(memory x)rec 48).
refine(conj Bz(conj H(conj Cz(conj Size(conj Limit(conj Bottom(conj End(conj Top(conj Fp(conj Low(conj Ordered _)))))))))));lia.
- split.
+exists base,cap,(load_table(memory x)rec 48);exact(conj Bz(conj Cz(conj Top(conj Mark(Apart base cap B C))))).
+assert(Q:forall i,i=8 \/i=88 \/i=232 ->Yl z parent i=Yl x parent i).
{ intros i I;rewrite Keep by exact I;unfold Yl;apply High;change(w2n Yy)with scratchStart.
pose proof(proj1 Fr);pose proof(proj1(proj2 Fr));change scratchEnd with 2965299200 in*.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
exists l;split;[intros b c;rewrite !Q by auto;apply Place|rewrite Q by auto;exact Slot].
Qed.
End Qc03.
Module Qc04.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QPQ Qbgz QXj Qcs Qaa QfB QaG QQ Qbu QCW Qmi Qme QN Qau Qa2.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhL4(s t:S)p:Prop:=forall b len,YeY s p b len ->forall a,YD b len a ->memory t a=memory s a.
Lemma YhL5(start x en z:S)child rec parent prev rest kind message bs tx msg fence first rv:Yv2 start x ->Ytb x en child rec parent prev kind message rest ->mapped en ->evaluate(Qcs.finish_body,en)=(Some(panSem.Return rv),z) ->YKO en z parent prev bs tx msg fence first ->YzI en((parent,prev)::rest) -> (forall p r,List.In(p,r)rest ->YhL4 en z p) ->YzI z rest.
Proof.
intros((c&r&frames&root&stack& ((Ec&Rc&_) &_) &N&Sp&_) &_) ((E&R&Chain) &_)M Run Exit Packets Keep.
unfold YF in Ec,E;rewrite E in Ec;injection Ec as<-;rewrite R in Rc;injection Rc as<-.
pose proof(YmQ _ _ _ _ Sp _ Chain)as Eq;injection Eq as ->.
inversion N as[|root' stack0 p' pr' tl ch rc NP Frc Below Gapc];subst.
pose proof(Packets parent prev(or_introl eq_refl))as(tab&keys&nodes&ord&cap&size&stride&_&Ready&_).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp&H&_).
refine(Yf97 en z root stack0 parent prev rest hp NP(fun p r I=>Packets p r(or_intror I))H(proj1(evaluate_invariants _ _ _ _ Run))_ _(fun p r b len I=>Keep p r I b len)).
- intros low A.
refine(YGM Qcs.finish_body en z low _(proj1 M)_ _ _ A Run Logic.I);vm_compute;reflexivity.
- intros a Above;apply(proj1(proj2(proj2 Exit))).
split;[now right|];intro Eq;subst a.
destruct(YaK _ _ _ NP)as((_&Gap&_) &_).
rewrite Yq in Above by(pose proof(w2n_lt parent);lia);lia.
Qed.
End Qc04.
Module Qc05.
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
Import QuV QZV QbsY QbYQ Qno QA1 Qbh0 Qup Qc00 Qc01 Qc03 Q9a QXj QcE QZ Qgl Qcs QfD Qlx Qcm FrameIterationWork Qa3 QfB QaE QaP QQ Qct QJ Qab Q6B QN Qa2.
Import QbwB QbwA Qc04.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(Yh2 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Theorem YhL6(x y:S)j:mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n msg+176<=scratchStart ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->Yb4 start x ->Yw9 start x bs tx msg fence first ->Ys7 x ->Yh75 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->YbS(dec_clock x)y j -> (forall mid ep en z result child rec p r kind m tail,reached YR(dec_clock x)Ybo mid ->Yj mid=Yj x ->evaluate(epilogue_call,mid)=(None,ep) ->eval ep Yl5=Some(ValWord(n2w 0)) ->reached Ybo mid Ygx ep ->Yj en=Yj ep ->reached Ygx ep Qcs.finish_body en ->mapped en ->G en ->Yk4 x en ->Ytb x en child rec p r kind m tail ->evaluate(Qcs.finish_body,en)=(Some result,z) -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->YmA en p r/\YEE bs pl rows n bo arr tx log buf msg fence first en/\ (exists rv,result=panSem.Return rv) /\Y0G en z p/\YcG z p r/\ YzI en((p,r)::tail) /\(forall q pr,List.In(q,pr)tail ->YhL4 en z q)) ->YhKz x y.
Proof.
intros M Gx Lx Fit Small Before After Low Addr Bank Full Ord Credit Run On Clean Site.
destruct(continuing_cleanup(dec_clock x)y j M Run On Clean)as(mid&fin&ep&en&z&Hit&Eq&Done&Body&Go&Out&Epi&Test&A&Arm&Same&At&Result).
change(Yj mid=Yj x)in Eq.
assert(Mid:mapped mid)by(change(mapped(Yj mid));now rewrite Eq).
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Eq Gx)as Gm.
pose proof(YzM bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x mid Eq Lx)as Lm.
destruct(Yf23 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address mid ep Mid Gm Lm Fit Before After Low Addr Epi)as((Ge&_) &Prot&_).
pose proof(YpL x mid en(Ynq x mid Eq) (YpL mid ep en Prot(Ynq ep en Same)))as Protection.
destruct(Y0N start x ep en Bank Test Same Protection)as(child&rec&p&r&kind&m&tail&Parent).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Same;exact(YI _ _ _ _ Epi Mid)).
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(End:Yj y=Yj fin)by(rewrite Out;reflexivity).
destruct Result as[(rv&Call&Back)|(exn&Call&h&u&H&Catch&U)].
2:{ destruct(Site mid ep en z _ child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call(or_intror(ex_intro _ exn eq_refl)))as(_&_& (rv&Bad) &_);discriminate Bad. }
pose proof(Credit mid ep en z _ child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call(or_introl(ex_intro _ rv eq_refl)))as(Exit&_).
destruct(Site mid ep en z _ child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call(or_introl(ex_intro _ rv eq_refl)))as(Room&Entry&_&Slots&PacketZ&AllEn&Keep).
intros c b e q others Current.
pose proof(proj1 Parent)as(C1&R1&Sp).
pose proof Current as(C2&R2&Sp2).
rewrite C1 in C2;injection C2 as<-;rewrite R1 in R2;injection R2 as<-.
pose proof(YmQ _ _ _ _ Sp _ Sp2)as EqSp;injection EqSp as<- <- <-.
assert(Older:YzI y tail).
{ change(YzI(Yj y)tail);rewrite End,Back.
exact(YhL5 start x en z child rec p r tail kind m bs tx msg fence first rv(proj1 Full)Parent Me Call Exit AllEn Keep). }
assert(Packet:YcG y p r).
{ change(YcG(Yj y)p r);rewrite End,Back;exact PacketZ. }
pose proof(YhET x rec p r kind m(proj2(Ord child rec _ Current)child rec(or_introl eq_refl)) (proj1(proj2 Parent))(proj1(proj2(proj2 Parent))))as Mark.
pose proof(YhL3 start x en z child rec p r kind m tail rv bs pl rows n bo arr tx log buf msg fence first(proj1 Full)Parent Protection Entry Room Me Call(proj1 Exit) (proj1(proj2 Exit))Mark Slots)as Shape.
assert(Post:Ya9 y p r/\Yv8 y p r/\exists l,YEY y p r l/\Yl y p 88=panSem.Word l).
{ change(Ya9(Yj y)p r/\Yv8(Yj y)p r/\ exists l,YEY(Yj y)p r l/\Yl(Yj y)p 88=panSem.Word l).
rewrite End,Back;exact Shape. }
destruct Post as(St&Ex&L).
exact(conj St(conj Ex(conj Packet(conj Older L)))).
Qed.
End Cleanup.
End Qc05.
Module Qc06.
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
Import QbOx Qbbu QbOt Qbbt Qas Qa4 QU Qmt QDW Qvo QbRL Qmj Qap QfB QrX QaE QnT QUO QeR QQ QY5 QcF Qey Qbh QN Qau Qat QbAX.
Open Scope N_scope.
Local Opaque Yi evaluate.
Lemma YhL7 {F}(x s:state 64 F)parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:YbN s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L -> (forall r,List.In r L ->Yau(YcF x parent)r) ->packet_live x s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros(prior& (rn&N&Cap&Dir&T&Rt&O&Ext&Cv) &Floor)Apart.
exists prior;split;[exists rn,L;exact(conj N(conj Cap(conj Dir(conj T(conj Rt(conj O(conj Ext Cv)))))))|].
split;[exact Floor|].
intros hp r H Ready Reg.
destruct(Cv _ Reg)as(q&I&E).
destruct Rt as(h&old&fresh&warm&Lay).
pose proof(proj1(YE6 s bs pl rows n bo arr tx log builder msg fence first L q Ext I h old fresh warm Lay))as Rq.
assert(q=r)by exact(Yba s h hp q r Rq Ready E);subst q;exact(Apart r I).
Qed.
Theorem YhL8 {F}(x s t:state 64 F)child parent previous bs pl rows n bo arr tx log buf address msg fence first lo p:let builder:=BuilderKeyBuffer buf in mapped s ->YH parent ->w2n child+280<=w2n parent ->Ya s(strlit "child")child ->YeN s parent previous bs pl rows n bo arr tx log builder msg fence first ->Ycx s bs tx msg fence first[(parent,previous)] ->YcG s parent previous ->YLj s parent bs pl rows n bo arr tx log builder msg fence first ->Ywe s parent fence ->w2n log+YP<=w2n tx ->packet_live s s parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->packet_live x s p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->evaluate(Ydt,s)=(None,t) ->packet_live x t p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo.
Proof.
intros builder M Fr Above Ch Ix Chain Pk Logs Floor After Current Older E.
destruct(YN6 s s parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo Current)as(L0&R0&A0).
destruct(YN6 x s p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo Older)as(L1&R1&A1).
destruct(Yfzu s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L0 L1 R0 R1)as(L&Rows&Sub).
assert(RowAway:forall r,List.In r L ->Yau(YcF s parent)r)by(intros r I;exact(A0 r(proj1(Sub r I)))).
destruct(YCH s _ _ _ _ _ _ _ _ _ _ _ _(proj2 Ix))as(hp&old&fresh&warm&Lay&_).
pose proof Lay as(H&A&Max&BT&TF&FM&MF&FH&_).
pose proof(YgWf s t child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Chain(or_introl eq_refl)Pk M Fr Above Ch Ix Logs Floor hp old fresh warm(conj Lay(proj2 Ix))E)as Keep.
destruct(Yf74 s t hp M H A Max E)as(top&Pt&Al&Span).
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
assert(Keys:forall k,List.In k[strlit "ws";journal_key;strlit "journal";strlit "journal_cap";strlit "bs";strlit "ts"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;refine(YbU k _(YbM k 12)_ _ s t _(proj1 M)E).
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];vm_compute;reflexivity. }
assert(Early:forall a,w2n a+8<=w2n fence ->memory t a=memory s a)by(intros;apply Keep;left;now right).
assert(LK:forall a,Yi1 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a)by(intros;apply Keep;left;left;left;now left).
assert(Protected:forall r,Yau(YcF s parent)r ->forall b len a,YV r b len ->YD b len a ->w2n b+len<=w2n hp ->memory t a=memory s a).
{ intros r Away b len a Seg Cell End;apply Keep;right;unfold YD in Cell;split;[lia|].
intros base0 k Alloc;pose proof(Away base0 k b len Alloc Seg)as Clear;unfold YU in Clear;lia. }
refine(YhL7 x t p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L _ _).
2:{ intros r I;exact(A1 r(proj2(Sub r I))). }
refine(YgWg s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo hp top old fresh warm L Rows Lay After Dom Byte _(Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))_ Pt Al Span).
+intros k I;apply Keys;cbn in I|-*;tauto.
+intros a[[B|[T|[Msg|(r&b&len&I&S&W)]]]|J].
*apply Early;unfold YD in B;lia.
*apply Early;unfold YD in T;lia.
*apply LK;right;right;now left.
*apply in_app_or in I as[Inner|Outer].
2:{ apply LK;do 3 right;exists r,b,len;auto. }
pose proof Rows as(_& (_&_&_&_&_&_&_&Ext&_) &_).
destruct(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl Inner)))as((Base&Width&Wide&Rep) &_).
exact(Protected r(RowAway r Inner)b len a S W(proj2(proj2(YcE s hp _ _ _ _ Rep Base Wide b len S)))).
*apply Early;unfold YD in J;lia.
Qed.
End Qc06.
Module Qc07.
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
Import Qbbq Qb56 Qc06 QFa QbWt Qas QjU Qb2 QJn QT QU Qx5 Qvo QbRL Qap QaE QQ QvD Qab QN Qae Qby.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Storage.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Let builder:=BuilderKeyBuffer buf.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Local Abbreviation frozen:=(fun x s:state 64 F=>fun p=>packet_live x s p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo).
Lemma YhL9(x s t:state 64 F)p hp top:table_heap_frame s t hp top -> (forall key,List.In key rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->frozen x s p ->frozen x t p.
Proof.
intros Frame Keys Live.
destruct(YN6 x s p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Live)as(L&Rows&Sep).
exact(YhL7 x t p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L(YxN s t hp top _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L Rows Frame Keys Before After)Sep).
Qed.
Lemma frozen_frame(x s t:state 64 F)p:Yj t=Yj s ->frozen x s p ->frozen x t p.
Proof.
intros Frame Live.
destruct(YN6 x s p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Live)as(L&Rows&Sep).
exact(YhL7 x t p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L(Yc2 s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L Before After Frame Rows)Sep).
Qed.
Lemma YhLA(x s t:state 64 F)child bound account storage p:mapped s ->Ya s(strlit "child")child ->YH child ->YfF s bound child account storage ->Ybi s child msg ->evaluate(YiJ,s)=(None,t) ->frozen x s p ->frozen x t p.
Proof.
intros M Ch Fr Access Links Call Live.
destruct(YN6 x s p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Live)as(L&R0&Sep).
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(YYa s t _ _ _ child _ Fn Arg Call)as(ret&last&Body& ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:Ya en(strlit "child")child)by(unfold Ya,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Yi5 s en bound child account storage eq_refl Access)as Ra.
assert(R1:YbN en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L)by exact(Yc2 s en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Before After eq_refl R0).
refine(YhL7 x(set_locals(locals s)last)p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L _ Sep).
refine(Yc2 last(set_locals(locals s)last)bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Before After eq_refl _).
exact(YgWa en last bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L child bound account storage ret M After R1 Name Fr Ra Links Body).
Qed.
Lemma YhLB(x s t:state 64 F)p:memaddrs t=memaddrs s ->be t=be s -> (forall key,List.In key storage_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) -> (forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->frozen x s p ->frozen x t p.
Proof.
intros D B G W Live.
pose proof Live as(_& (_&_&_&_&_&_& (h&_&_&_&H&A&Cap&_) &_) &_).
refine(YhL9 x s t p h h _ _ Live).
- constructor;[exact H|unfold Yn;rewrite G by(cbn;tauto);exact H|exact A|exact(conj(N.le_refl _)Cap)|apply G;cbn;tauto|apply G;cbn;tauto|exact D|exact B|].
intros;apply W;change(w2n h<=scratchStart)in Cap;lia.
- intros k I;apply G;cbn in I|-*;tauto.
Qed.
End Storage.
End Qc07.
Module Qc08.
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
Import QZ QT QCd QUR QDD QzB Qap Qakt QaG QrX QQ QU4 QXw QAJ QvD QSY Qtl Qct QJ QbEX QN QSt Qad QbxP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbcW Qc07 Q9a QbjE QbWt Qas QZ QCd QDD QzB Qaa Qap QaG QrX QQ QAJ QvD Qct QN QbcV QSt Qc01 QCG Qa2 Qab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YbJv(s u t:S)ev: (forall i,i=8 \/i=88 \/i=232 ->Yl u ev i=Yl s ev i) ->Y0G u t ev ->Y0G s t ev.
Proof. intros Keep(H&Z);split;[intros i I;rewrite H,Keep by exact I;reflexivity|exact Z]. Qed.
Lemma YhLC {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yl s ev 216=Word(n2w 0) ->evaluate(Yqd,s)=(None,t) ->forall i,i=8 \/i=16 \/i=88 \/i=232 ->Yl t ev i=Yl s ev i.
Proof.
intros M Fr Ix Zero Run.
destruct(YfS8 s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix(or_introl Zero)Run)as(hp&top&Ptr&Hst&Al&Span&BG&TG).
intros i I;unfold Yl;set(a:=(ev+n2w i)%w).
assert(Above:w2n ev<=w2n a)by(unfold a;rewrite frame_offset by(first[exact Fr|lia]);lia).
destruct Ix as((Ev&Cur& (empty&Empty) &Pl) &Ix).
pose proof Fr as(Low&Roof&_);change(w2n ev+280<=2965299200)in Roof.
destruct(YdfP s t M Run)as(len&Len&Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
assert(Sep:forall j,List.In j[144;152;216] ->a<>(ev+n2w j)%w).
{ intros j J Eq;apply(f_equal w2n)in Eq;unfold a in Eq;cbn in J;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(YcNn s t ev empty(proj1 M)Len Ev Empty Run)as(_&Keep);exact(Keep a Sep).
- pose proof(YWg s ev 216(n2w 0)M Fr Ev ltac:(cbn;auto)Zero)as Cap.
assert(Grow:w2n(n2w 0:word 64)<w2n len).
{ change(0<w2n len);assert(w2n len<>0)by(intro E;apply NZ;rewrite<-(n2w_w2n len),E;reflexivity);lia. }
destruct(Ydeg s t ev hp len(n2w 0) (proj1 M)Ev Ptr ltac:(lia)Low ltac:(change(dimword 64)with 18446744073709551616;lia)Len Cap Grow Fit Run)as(_&Room&_&_&_&Keep).
apply Keep;[right;change(w2n Yy<=w2n ev)in Low;lia|exact Sep].
Qed.
Theorem YhLD(s t:S)p ev rec r bs pl rows n bo arr tx log builder msg fence first: (p=YAM \/p=YuE) ->mapped s ->YH ev ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yl s ev 216=Word(n2w 0) ->evaluate(p,s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Yjb s ev ->r=None/\Y0G s t ev.
Proof.
intros Q M Fr I V E Flow;assert(Shape:p=Seq Yqd(YBg p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in E at 1;destruct(Yqn Yqd(YBg p)s t r ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (proj1 M)E Flow)as(u&SetData&Push).
destruct(Ydfa s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I(or_introl V)SetData)as(Iu&Vu).
pose proof(YI _ _ _ _ SetData M)as Mu.
intro Fit.
pose proof(YhLC s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I V SetData)as Keep.
assert(Fu:Yjb u ev)by(unfold Yjb,Ybw in*;rewrite !Keep by auto;exact Fit).
assert(Paid:r=None/\globals t=globals u/\Y0G u t ev).
{ destruct Q as[->| ->].
- exact(YhL1 u t[Y1K 0]ev rec r Mu Fr(proj1 Iu)Fu Push Flow).
- exact(YhL1 u t[Y1K 1]ev rec r Mu Fr(proj1 Iu)Fu Push Flow). }
split;[exact(proj1 Paid)|exact(YbJv s u t ev(fun i J=>Keep i ltac:(tauto))(proj2(proj2 Paid)))].
Qed.
Theorem creation_result_slots(s t:S)ev rec r bs pl rows n bo arr tx log buf msg fence first:let builder:=BuilderKeyBuffer buf in mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YmA s ev rec ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(YJJ,s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->r=None/\Y0G s t ev.
Proof.
intros builder M Fr Low Gap Bank Ix Run Flow.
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
destruct(YhL1 x z[Var Local(strlit "av")]ev rec r Mx Fr Sx(proj1 Bk)Push Flow)as(E&_&Z).
split;[exact E|].
change(Y0G s(Yj t)ev);rewrite End.
refine(YbJv s x z ev _ Z).
intros i I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;rewrite !Yq in Eq by lia;lia.
Qed.
End Qc08.
Module Qc09.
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
Import QbmR QbWw QA1 QbS0 Qup Qbmf Qbxu Qc01 Qc08 Q9a QbOt Qb5 Qas Qb2 QZ QU QDD QzB Qmt Qc8 Qaa Qap QfB QbJ QaG QbD QrX QaE QoL QUO QQ QL9 QPW QAJ QvD QbAh Qay QY5 Qab QtD Qey QN Qdu Qao QdU QVK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:S=>Yge x bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhLE(s u v:S)child parent previous o:let builder:=BuilderKeyBuffer buf in YfD bs pl rows n bo arr tx log builder msg fence first s ->YF s child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybi s parent msg ->mapped u ->Ya u(strlit "child")child ->YeN u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yad u parent ->YmA u parent previous ->Yl u parent 216=Word(n2w 0) -> (memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->evaluate(YjW,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->o=None/\Y0G s v parent.
Proof.
intros builder Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow.
destruct(Ygw8 s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow)as(a&c&Roll&Account&Tail&Mc&Bc&Ic&FC).
destruct(Yaz YA YiJ u)as(k&W).
destruct(Yf6u s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first Joint Act Fr Low Gap Parent Mu Ch Iu Bu(or_introl Zero)View Roll W)as(_&Ja&Ia&_&High&_).
destruct(YhLD c v YAM parent previous o bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)Mc Fr Ic FC Tail Flow(proj1 Bc))as(NoneR&Done).
split;[exact NoneR|refine(YbJv s c v parent _ Done)].
pose proof(YI _ _ _ _ Roll Mu)as Ma.
pose proof(YNQ a c parent None(proj1 Ma)(proj1(proj1 Ia))Account)as Keep.
pose proof Fr as(Pf&Roof&_);change(w2n parent+280<=2965299200)in Roof.
intros j J;unfold Yl;rewrite Keep.
- apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YhLF(u c:S)child parent previous:let builder:=BuilderKeyBuffer buf in YH parent ->mapped u ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->YeN u parent previous bs pl rows n bo arr tx log builder msg fence first ->Ycx u bs tx msg fence first[(parent,previous)] ->YcG u parent previous ->YLj u parent bs pl rows n bo arr tx log builder msg fence first ->Ywe u parent fence ->evaluate(Ydt,u)=(None,c) ->forall i,i=8 \/i=88 \/i=232 ->Yl c parent i=Yl u parent i.
Proof.
intros builder Fr Mu Above Ch Iu Cu Pu Logs Fu Succ.
assert(Site:QbAh.Yf7b u parent bs pl rows n bo arr tx log builder msg fence first).
{ intros hp old fresh warm L.
refine(YfzR u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu hp old fresh warm L(fun _=>False)_ _ _ _ _).
- intros q H;left;now left.
- intros q[].
- intros l d k T U V W X q[].
- intros base len Seg q[]. }
destruct(YCH u _ _ _ _ _ _ _ _ _ _ _ _(proj2 Iu))as(hp&old&fresh&warm&L).
destruct(Yf7c u c child parent previous _ _ _ _ _ _ _ _ _ _ _ _ hp old fresh warm Mu Fr Above Ch(proj1 Iu)L(Site _ _ _ _ L)Succ)as(top&_&_&_&Fields&_).
pose proof(proj1 L)as(H&Al&Max&_).
destruct(YhHh u c parent previous hp child Mu Fr Above(proj1(proj1 Iu))Ch H Max Al Pu Succ)as(_&l&Sl&Sc&_).
intros i[->|[->| ->]];[apply Fields;cbn;tauto|congruence|apply Fields;cbn;tauto].
Qed.
Theorem accounting_slots(start head x s u v:S)child rec parent previous kind message rest p o cell dir floor packet stop:let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in YCK bs pl rows n bo arr tx log buf address msg fence first lo start x ->YaC x child rec((parent,previous)::rest) ->Yk4 x s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->G s ->Yg8o bs pl rows n bo arr tx log buf msg fence first s ->YF s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Yju s rec parent previous kind message ->w2n child+280<=w2n previous ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yj u=Yj(YfY s parent previous) ->Ya u(strlit "child")child -> (p=YjW \/p=YlG) ->evaluate(p,u)=(o,v) -> (o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->o=None/\Y0G s v parent.
Proof.
intros builder G Bx Chain Prot Before After M Gs(Joint&c&r&par&prev&kind0&m&Stack&Link&Kind&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&C&Pk&Logs&Floor&_)Act Cur(Pa&Pr&Ki&Ms)Ahead Pl Bo Frame Ch Which Arm Flow.
pose proof Stack as(Ev&Rc&_);unfold YF in Ev,Act;rewrite Act in Ev;injection Ev as<-.
rewrite Cur in Rc;injection Rc as<-.
pose proof Link as(P0&P8&_);rewrite Pa in P0;injection P0 as<-;rewrite Pr in P8;injection P8 as<-.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs _ _)Frame).
assert(Code:code u=code s)by exact(f_equal(@code _ _)Frame).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(Mem:memory u=memory s)by exact(f_equal(@memory _ _)Frame).
assert(Byte:be u=be s)by exact(f_equal(@be _ _)Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k(Yag true::Yjt) ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfY s parent previous)).
unfold YfY;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yjt,Ynv in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply YwU;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:YeN u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(YTf s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia)Saved(proj1 Joint))). }
assert(Bu:Yad u parent).
{ apply(YjP s u parent);[rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfY s parent previous));unfold YfY;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yl;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:Ycx u bs tx msg fence first[(parent,previous)]).
{ eapply YfHL;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p0 r0[E|[]];injection E as<- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:YcG u parent previous).
{ apply(YoF s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h&H&B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:Ywe u parent fence)by(unfold Ywe,Yl;rewrite Mem;exact Floor).
pose proof(Ygw7 start x s u child rec parent previous rest bs pl rows n bo arr tx log buf address msg fence first lo Bx Chain Prot Mem Fr)as Bank.
assert(Zero:Yl u parent 216=Word(n2w 0))by(unfold Yl;rewrite Mem;exact(proj1 SO)).
destruct Which as[->| ->].
- exact(YhLE s u v child parent previous o Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow).
- destruct(Ygw9 head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu(YXy s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Arm Flow)as(c&Succ&Tail&Mc&Bc&Ic&FC).
destruct(YhLD c v YuE parent previous o bs pl rows n bo arr tx log builder msg fence first(or_intror eq_refl)Mc Fr Ic FC Tail Flow(proj1 Bc))as(NoneR&Done).
split;[exact NoneR|refine(YbJv s c v parent _ Done)].
intros i I;rewrite(YhLF u c child parent previous Fr Mu Above Ch Iu Cu Pu(YXy s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Succ i I).
unfold Yl;now rewrite Mem.
Qed.
End Return.
End Qc09.
Module Qc0A.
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
Import QPQ Qa4 QzB Qaa Qap Qcf QfB QbE9 QbI QaG QQ QbB0 QJ QN QSh Qae QcI.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example release_writes_checked:YqZ Yj3=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhLG(x s t:S) (ev rec:word 64)r:mapped x ->YH ev ->YF s ev ->w2n rec+104<=w2n ev ->Yyr x scratchStart(w2n rec) ->evaluate(YtP,x)=(None,s) ->evaluate(Yj3,s)=(r,t) ->YcG x ev rec ->YcG t ev rec.
Proof.
intros Mx Fe Ev Gap Range Copy Run Gi.
pose proof(YI _ _ _ _ Copy Mx)as M.
destruct(evaluate_invariants _ _ _ _ Copy)as(Dx&_&Bx&_).
assert(End:w2n rec+32<dimword 64)by(pose proof(w2n_lt ev);lia).
pose proof(YdeT x s scratchStart(w2n rec)(proj1 Mx)End Range Copy)as K.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n ev ->memory t a=memory s a).
{ intros a A.
assert(Safe:YfJ Yj3 s a).
{ destruct Yaxb as(Calls&Glob&Body).
apply(YDT _ _ _ _ _ _(proj1 M)Ev(YA1 _ _ Glob)(Yx9 _ _ Calls)Body).
intros i[<-|[]]E;apply A;rewrite E,Off by lia;lia. }
exact(Yh0 Yj3 s a(proj1 M)Safe(Yj3,s)(reached_root _ _)release_writes_checked r t Run). }
assert(HK1:FLOOKUP(globals s)(strlit "heap_ptr")=FLOOKUP(globals x)(strlit "heap_ptr")).
{ exact(YbU _ _(YbM(strlit "heap_ptr")8)YtP ltac:(vm_compute;reflexivity)x s _(proj1 Mx)Copy). }
assert(HK2:FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ exact(YbU _ _(YbM(strlit "heap_ptr")8)Yj3 ltac:(vm_compute;reflexivity)s t _(proj1 M)Run). }
refine(YoF x t ev rec Gi(eq_trans Dom Dx)_ _).
- intros low(h&Ph&B);exists h;split;[unfold Yn;rewrite HK2,HK1;exact Ph|exact B].
- pose proof Gi as(tab&keys&nodes&ord&cap&size&stride&_&Ready&_).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp&H&_).
intros a A;rewrite HK.
+apply K;destruct(Yf9R x ev rec hp a(YfC _ _ _ Gi)Fe H A);lia.
+destruct(YfR6 x ev rec hp a(YfC _ _ _ Gi)Fe H A)as[->|[->|Lo]];try rewrite Off by lia;lia.
Qed.
End Qc0A.
Module Qc0B.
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
Import QbZ Qmj QaR QN Qau.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhLH(s:S)parent bs tx msg fence first q:Prop:=exists owns b len,Y7 s bs tx msg fence first owns/\ owns b len/\w2n msg+176<=w2n b/\YD b len q/\ forall d k,YcF s parent d k ->w2n b+len<=w2n d.
Definition YhLI(s t:S)parent bs tx msg fence first:Prop:=forall q,YhLH s parent bs tx msg fence first q ->memory t q=memory s q.
Lemma YhLJ(s:S)parent bs tx msg fence first q:YhLH s parent bs tx msg fence first q ->w2n q+8<=scratchStart.
Proof.
intros(owns&b&len& (h&os&fs&ws&H&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Bounds) &Held&_& (Lo&Hi) &_).
destruct(Bounds b len Held)as(_&_&Limit);change(w2n h<=scratchStart)in Max;lia.
Qed.
Lemma YhLK(s u t:S)parent bs tx msg fence first:Ycb s u bs tx msg fence first -> (forall b len,YcF u parent b len ->YcF s parent b len) ->YhLI s u parent bs tx msg fence first ->YhLI u t parent bs tx msg fence first ->YhLI s t parent bs tx msg fence first.
Proof.
intros Pass Back First Second q Old.
rewrite<-(First q Old);apply Second.
destruct Old as(owns&b&len&R&Held&High&Cell&Gap).
exists owns,b,len;split;[exact(Pass owns R)|split;[exact Held|split;[exact High|split;[exact Cell|]]]].
intros d k A;exact(Gap d k(Back d k A)).
Qed.
End Qc0B.
Module Qc0C.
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
Import QzB Qaa Qap Qcf QbI QaG QQ QJ QN QSh QcI.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example release_writes_checked:YqZ Yj3=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhLL(s t:S)ev r:mapped s ->YH ev ->YF s ev ->evaluate(Yj3,s)=(r,t) ->forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros M Fe Ev Run.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n ev ->memory t a=memory s a).
{ intros a A.
assert(Safe:YfJ Yj3 s a).
{ destruct Yaxb as(Calls&Glob&Body).
apply(YDT _ _ _ _ _ _(proj1 M)Ev(YA1 _ _ Glob)(Yx9 _ _ Calls)Body).
intros i[<-|[]]E;apply A;rewrite E,Off by lia;lia. }
exact(Yh0 Yj3 s a(proj1 M)Safe(Yj3,s)(reached_root _ _)release_writes_checked r t Run). }
intros;apply HK;lia.
Qed.
Lemma YhLM(x s t:S) (ev rec:word 64)r:mapped x ->YH ev ->YF s ev ->w2n rec+104<=w2n ev ->Yyr x scratchStart(w2n rec) ->evaluate(YtP,x)=(None,s) ->evaluate(Yj3,s)=(r,t) ->forall a,w2n a+8<=scratchStart ->memory t a=memory x a.
Proof.
intros Mx Fe Ev Gap Range Copy Run.
pose proof(YI _ _ _ _ Copy Mx)as M.
destruct(evaluate_invariants _ _ _ _ Copy)as(Dx&_&Bx&_).
assert(End:w2n rec+32<dimword 64)by(pose proof(w2n_lt ev);lia).
pose proof(YdeT x s scratchStart(w2n rec)(proj1 Mx)End Range Copy)as K.
intros a Low;rewrite(YhLL s t ev r M Fe Ev Run a Low);apply K;now left.
Qed.
End Qc0C.
Module Qc0D.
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
Import Qc01 QZ QCd Qag QU Qcu Qcs QtL QzB Qmt Qaa Qap Qcf QbI QaG QL2 QQ QAJ QvD QJ QN QCo QSh QcI QcL QfB Qc0A Qc0B Qc0C.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma slots_after(base0 x t:S)ev:Y0G base0 x ev -> (forall i,i=8 \/i=16 \/i=88 \/i=232 ->Yl t ev i=Yl x ev i) ->Y0G base0 t ev.
Proof.
intros(K&h&c&H&C&L)Keep;split.
- intros i I;rewrite Keep by tauto;apply K;exact I.
- exists h,c;rewrite !Keep by auto;auto.
Qed.
Local Example release_writes_checked:YqZ Yj3=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhLN(base0 x s t:S) (ev rec:word 64)r:mapped x ->YH ev ->YF s ev ->w2n rec+104<=w2n ev ->Yyr x scratchStart(w2n rec) ->evaluate(YtP,x)=(None,s) ->evaluate(Yj3,s)=(r,t) ->Y0G base0 x ev ->Y0G base0 t ev.
Proof.
intros Mx Fe Ev Gap Range Copy Run Gi.
pose proof(YI _ _ _ _ Copy Mx)as M.
destruct(evaluate_invariants _ _ _ _ Copy)as(Dx&_&Bx&_).
assert(End:w2n rec+32<dimword 64)by(pose proof(w2n_lt ev);lia).
pose proof(YdeT x s scratchStart(w2n rec)(proj1 Mx)End Range Copy)as K.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n ev ->memory t a=memory s a).
{ intros a A.
assert(Safe:YfJ Yj3 s a).
{ destruct Yaxb as(Calls&Glob&Body).
apply(YDT _ _ _ _ _ _(proj1 M)Ev(YA1 _ _ Glob)(Yx9 _ _ Calls)Body).
intros i[<-|[]]E;apply A;rewrite E,Off by lia;lia. }
exact(Yh0 Yj3 s a(proj1 M)Safe(Yj3,s)(reached_root _ _)release_writes_checked r t Run). }
refine(slots_after base0 x t ev Gi _).
intros i I;unfold Yl;rewrite HK by(rewrite Off by lia;lia);apply K;right;rewrite Off by lia;lia.
Qed.
Lemma YhLO(en s last:S)result parent prev kind bs tx msg fence first:mapped s ->YF s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached Qcs.finish_body en YeJ s ->YH parent ->w2n prev+104<=w2n parent -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(YeJ,s)=(Some result,last) -> (forall p v,(p=YjW \/p=YlG) ->evaluate(p,s)=(None,v) ->Yyr v scratchStart(w2n prev)) -> (forall p v o,(p=YjW \/p=YlG) ->evaluate(p,s)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->o=None/\Y0G en v parent/\YcG v parent prev/\YhLI en v parent bs tx msg fence first) -> (exists rv,result=panSem.Return rv) /\Y0G en last parent/\YcG last parent prev/\YhLI en last parent bs tx msg fence first.
Proof.
intros M A Cur K NC At Fr Gap Result Dispatch Range Account.
assert(Split:exists t r,evaluate(Yj4,s)=(r,t) /\ ((r=None/\evaluate(Yj3,t)=(Some result,last) /\exists rv,result=panSem.Return rv) \/ (r=Some result/\t=last/\exists exn,result=Exception(strlit "EvmErr")exn))).
{ change(evaluate(Seq Yj4 Yj3,s)=(Some result,last))in Dispatch.
rewrite evaluate_eqn in Dispatch;cbn[evaluate_body]in Dispatch;rewrite fix_clock_evaluate in Dispatch.
destruct(evaluate(Yj4,s))as[[q|]t]eqn:Pref in Dispatch.
- injection Dispatch as -> ->;destruct Result as[(rv& ->)|(exn& ->)].
+exfalso;exact(YiM Yj4 eq_refl _ _ _ Pref).
+exists last,(Some(Exception(strlit "EvmErr")exn));split;[exact Pref|].
right;split;[reflexivity|split;[reflexivity|now exists exn]].
- destruct Result as[(rv& ->)|(exn& ->)].
+exists t,None;split;[exact Pref|left;split;[reflexivity|split;[exact Dispatch|now exists rv]]].
+exfalso;exact(YnA Yj3 ltac:(unfold Ynh;cbn[List.In];tauto)t last exn(proj1(YI _ _ _ _ Pref M))Dispatch). }
destruct Split as(t&r&Run&Cases).
pose proof Run as Prefix.
assert(Flow:r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)).
{ destruct Cases as[(H&_)|(-> &_&exn& ->)];[now left|right;now exists exn]. }
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity. }
unfold Yj4 in Run;apply(YaxS _ _ _ _ _ _ G)in Run.
pose proof(YbOA _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in*end.
assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->exists p,(p=YjW \/p=YlG) /\evaluate(p,s)=(o,u)).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn& ->)];discriminate Pick];pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm.
- exists YjW;now split;[left|].
- exists YlG;now split;[right|]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
- injection Run as<- <-.
destruct Cases as[(E&_)|(_&Eq&_)];[discriminate E|subst last].
destruct(Transfer u(Some q)Pick Flow)as(p&Which&Arm).
pose proof(proj1(Account p u _ Which Arm Flow))as Bad;discriminate Bad.
- destruct(Transfer u None Pick(or_introl eq_refl))as(p&Which&Arm).
destruct Flow as[->|(exn& ->)].
2:{ exfalso;exact(YnA YtP ltac:(unfold Ynh;cbn[List.In];tauto)u t exn(eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M))Run). }
destruct Cases as[(_&Release&rv& ->)|(E&_)];[|discriminate E].
assert(Ev:YF t parent).
{ unfold YF;rewrite(Yao _ _(proj1 active_writer_table)(Yj4,s)(proj1 M)dispatch_before_release_check None t Prefix);exact A. }
destruct(Account p u None Which Arm(or_introl eq_refl))as(_&Slots&Packet&Keep).
split;[now exists rv|split].
2:{ split.
2:{ intros q Old;rewrite(YhLM u t last parent prev _(YI _ _ _ _ Pick M)Fr Ev Gap(Range p u Which Arm)Run Release(q:word 64) (YhLJ en parent bs tx msg fence first q Old)).
exact(Keep q Old). }
exact(YhLG u t last parent prev _(YI _ _ _ _ Pick M)Fr Ev Gap(Range p u Which Arm)Run Release Packet). }
exact(YhLN en u t last parent prev _(YI _ _ _ _ Pick M)Fr Ev Gap(Range p u Which Arm)Run Release Slots).
Qed.
End Qc0D.
Module Qc0E.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QPQ Qfa QuV QZV Qc01 QZ QT Qaa Qap QfB QaG QaY QQ QdT Qes QBh QbB0 Qct QJ QCG Qnw QN Qa2.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YGe(s:S)ev rec:=exists l,Yl s ev 88=panSem.Word l/\YEY s ev rec l.
Lemma push_full(s t:S)ev rec rv:mapped s ->YH ev ->YF s ev ->Yhs s ev ->Yjb s ev ->YGe s ev rec ->YcG s ev rec -> (forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yh guestFn_stack_push,s)=(Some(panSem.Return rv),t) ->YcG t ev rec.
Proof.
intros M Fr Ev(base&sp&cap&fp&top&B&Sp&Cap&Size&Limit&Low&Gap&Hi&Lo&Floor&Ordered&Top)Fit(l&Slot&Place)Full Width Run.
unfold Yjb,Ybw in Fit;rewrite Sp,Cap in Fit;cbn in Fit.
destruct(Ydfg s t ev base sp cap fp top rv M Fr Ev B Sp Cap(proj1 Fit) (proj2 Fit)Low Gap Hi Lo Floor Ordered Top Width Run)as(G&_).
pose proof Full as(tab&keys&nodes&ord&c&size&stride&_&Ready&_).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp&H&_).
pose proof(YfC s ev rec Full)as Pair.
refine(YoF s t ev rec Full(proj1(evaluate_invariants _ _ _ _ Run))_ _).
- intros low;rewrite G;auto.
- intros a Own.
apply(Y2j s t ev base cap sp rv M Fr Ev B Sp Cap(proj1 Fit) (proj2 Fit)ltac:(pose proof(w2n_lt ev);lia)Width Run).
+assert(Apart:(forall q,Yl s ev 88=panSem.Word q ->w2n q+24<=w2n base) \/w2n base+32*w2n cap<=w2n rec+104).
{ destruct(Place base cap B Cap)as[Bound|Bound];[left|now right].
intros q Q;rewrite Slot in Q;injection Q as<-;exact Bound. }
destruct(YVg s ev rec base(w2n cap)hp Pair Fr H Low Gap Apart a Own);unfold Ymy;lia.
+destruct(Yf9R s ev rec hp a Pair Fr H Own)as[Below|(_&Away)];[|apply Away;cbn;auto].
intro Eq;subst a;destruct Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
change(scratchStart<=w2n ev)in Pf.
rewrite Yq in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YhLP(s t:S)args ev rec r:mapped s ->YH ev ->Ya9 s ev rec ->Yjb s ev ->YGe s ev rec ->YcG s ev rec ->evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->YcG t ev rec.
Proof.
intros M Fr(Ev&Cur&Empty&Stack)Bank Place Full Run Flow;unfold discard in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(clock s=?0)eqn:Clock in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
assert(Enter:QJ.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(YFr s args p ls sh(proj1 M)Enter)as(-> &Width).
rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in*.
destruct(evaluate(Yh guestFn_stack_push,en))as[[res|]z]eqn:Body in Run; [destruct res|];try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
- destruct(negb _)in Run;[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate|injection Run as<- <-].
pose proof(push_full en z ev rec _ M Fr Ev Stack Bank Place Full Width Body)as Post.
refine(YoF z _ ev rec Post eq_refl _ _);intros;assumption||reflexivity.
- injection Run as<- <-;destruct Flow as[Bad|(exn&Eq)];[discriminate|injection Eq as -> ->].
destruct(push_slots en z ev _ M Fr Ev Stack Bank Width Body eq_refl)as((rv&Bad) &_);discriminate Bad.
Qed.
End Qc0E.
Module Qc0F.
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
Import QPQ QbcW Qc08 Qc0E Q9a QbjE Qas QVS QZ QCd QUR QDD QzB Qaa Qap Qakt QfB QbE9 QaG QrX QQ QU4 QXw QAJ QvD QwM QSY Qct Qab QCG QbEX QN Qa2 QbcV Qae QSt Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhLQ(s t:S)ev rec: (forall i,i=8 \/i=88 \/i=232 ->Yl t ev i=Yl s ev i) ->YGe s ev rec ->YGe t ev rec.
Proof.
intros Keep(l&Slot&Pl);exists l;split;[rewrite Keep by auto;exact Slot|].
intros base cap;rewrite !Keep by auto;apply Pl.
Qed.
Lemma YhLR(s:S)ev rec hp a:YcG s ev rec ->YH ev ->Yn s hp ->YeP s ev a ->forall j,List.In j[144;152;216] ->a<>(ev+n2w j)%w.
Proof.
intros F Fr Hp A j J Eq;subst a.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
destruct(YfR6 s ev rec hp _(YfC _ _ _ F)Fr Hp A)as[E|[E|E]];try apply(f_equal w2n)in E;cbn in J;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YhLS(s t:S)ev rec bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yl s ev 216=Word(n2w 0) ->evaluate(Yqd,s)=(None,t) ->YcG s ev rec ->YcG t ev rec.
Proof.
intros M Fr Ix Zero Run.
destruct(YfS8 s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix(or_introl Zero)Run)as(hp&top&Ptr&Hst&Al&Span&BG&TG).
intro Full.
refine(YoF s t ev rec Full(proj1(evaluate_invariants _ _ _ _ Run))_ _).
- intros low(h&Ph&B);unfold Yn in Ptr,Ph;rewrite Ptr in Ph;injection Ph as<-.
exists top;split;[exact Hst|lia].
- intros a Own.
pose proof(YhLR s ev rec hp a Full Fr Ptr Own)as Sep.
destruct Ix as((Ev&Cur& (empty&Empty) &Pl) &Ix).
pose proof Fr as(Low&Roof&_);change(w2n ev+280<=2965299200)in Roof.
destruct(YdfP s t M Run)as(len&Len&Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct(decide(len=n2w 0))as[->|NZ].
+destruct(YcNn s t ev empty(proj1 M)Len Ev Empty Run)as(_&Keep);exact(Keep a Sep).
+pose proof(YWg s ev 216(n2w 0)M Fr Ev ltac:(cbn;auto)Zero)as Cap.
assert(Grow:w2n(n2w 0:word 64)<w2n len).
{ change(0<w2n len);assert(w2n len<>0)by(intro E;apply NZ;rewrite<-(n2w_w2n len),E;reflexivity);lia. }
destruct(Ydeg s t ev hp len(n2w 0) (proj1 M)Ev Ptr ltac:(lia)Low ltac:(change(dimword 64)with 18446744073709551616;lia)Len Cap Grow Fit Run)as(_&Room&_&_&_&Keep).
apply Keep;[|exact Sep].
destruct(YAd s ev rec hp a(YfC _ _ _ Full)Fr Ptr Own)as[H|[H|[->| ->]]].
*now left.
*right;change scratchStart with(w2n Yy)in H;lia.
*right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);change(w2n Yy<=w2n ev)in Low;lia.
*right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);change(w2n Yy<=w2n ev)in Low;lia.
Qed.
Theorem YhLT(s t:S)p ev rec r bs pl rows n bo arr tx log builder msg fence first: (p=YAM \/p=YuE) ->mapped s ->YH ev ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yl s ev 216=Word(n2w 0) ->evaluate(p,s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Yjb s ev ->YGe s ev rec ->YcG s ev rec ->YcG t ev rec.
Proof.
intros Q M Fr I V E Flow;assert(Shape:p=Seq Yqd(YBg p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in E at 1;destruct(Yqn Yqd(YBg p)s t r ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (proj1 M)E Flow)as(u&SetData&Push).
destruct(Ydfa s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I(or_introl V)SetData)as(Iu&Vu).
pose proof(YI _ _ _ _ SetData M)as Mu.
intro Fit.
pose proof(YhLC s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I V SetData)as Keep.
assert(Fu:Yjb u ev)by(unfold Yjb,Ybw in*;rewrite !Keep by auto;exact Fit).
intros Log Full.
pose proof(YhLQ s u ev rec(fun i J=>Keep i ltac:(tauto))Log)as L.
pose proof(YhLS s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr I V SetData Full)as F.
destruct Q as[->| ->].
- exact(YhLP u t[Y1K 0]ev rec r Mu Fr(proj1 Iu)Fu L F Push Flow).
- exact(YhLP u t[Y1K 1]ev rec r Mu Fr(proj1 Iu)Fu L F Push Flow).
Qed.
Theorem YhLU(s t:S)ev rec r bs pl rows n bo arr tx log buf msg fence first:let builder:=BuilderKeyBuffer buf in mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YmA s ev rec ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(YJJ,s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->YGe s ev rec ->YcG s ev rec ->YcG t ev rec.
Proof.
intros builder M Fr Low Gap Bank Ix Run Flow.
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
intros Log Full.
assert(Lx:YGe x ev rec).
{ refine(YhLQ s x ev rec _ Log);intros i I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;rewrite !Yq in Eq by lia;lia. }
assert(Fx:YcG x ev rec).
{ pose proof Full as(tab&keys&nodes&ord&c&size&stride&_&Ready&_).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp&H&_).
refine(YoF s x ev rec Full Dx _ _);[intros low;rewrite G;auto|].
intros a A;exact(Clear a(YhLR s ev rec hp a Full Fr H A)). }
change(YcG(Yj t)ev rec);rewrite End.
exact(YhLP x z[Var Local(strlit "av")]ev rec r Mx Fr Sx(proj1 Bk)Lx Fx Push Flow).
Qed.
End Qc0F.
Module Qc0G.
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
Import QPQ Qa4 QzB Qaa Qap Qcf QfB QbE9 QbI QaG QQ QJ QN Qae QcI.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example release_writes_checked:YqZ Yj3=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhLV(s t:S)ev rec r:mapped s ->YH ev ->YF s ev ->evaluate(Yj3,s)=(r,t) ->YcG s ev rec ->YcG t ev rec.
Proof.
intros M Fe Ev Run Gi.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n ev ->memory t a=memory s a).
{ intros a A.
assert(Safe:YfJ Yj3 s a).
{ destruct Yaxb as(Calls&Glob&Body).
apply(YDT _ _ _ _ _ _(proj1 M)Ev(YA1 _ _ Glob)(Yx9 _ _ Calls)Body).
intros i[<-|[]]E;apply A;rewrite E,Off by lia;lia. }
exact(Yh0 Yj3 s a(proj1 M)Safe(Yj3,s)(reached_root _ _)release_writes_checked r t Run). }
assert(HK2:FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ exact(YbU _ _(YbM(strlit "heap_ptr")8)Yj3 ltac:(vm_compute;reflexivity)s t _(proj1 M)Run). }
refine(YoF s t ev rec Gi Dom _ _).
- intros low(h&Ph&B);exists h;split;[unfold Yn;rewrite HK2;exact Ph|exact B].
- pose proof Gi as(tab&keys&nodes&ord&cap&size&stride&_&Ready&_).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp&H&_).
intros a A;apply HK.
destruct(YfR6 s ev rec hp a(YfC _ _ _ Gi)Fe H A)as[->|[->|Lo]];try rewrite Off by lia;lia.
Qed.
End Qc0G.
Module Qc0H.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaMn QT Qag QU Qcu Qmt Qap QfB QaG Q4N Qd0 QQ Qac Qaf QbAZ QJ QbK Qab Qaj Qmx Qny QaMg QN QaT Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
  Lemma YhLW {F}(x y:state 64 F)parent prev:mapped x ->mapped y ->Yx y=Yx x ->YcG x parent prev ->YcG y parent prev.
Proof.
intros M N Data Full.
refine(YoF x y parent prev Full(YCh x y M N)_ _).
- intros low;rewrite(f_equal snd Data:globals y=globals x);auto.
- intros;now rewrite(f_equal fst Data:memory y=memory x).
Qed.
Theorem YhLX {F}(start s t:state 64 F)parent prev hp:mapped start ->YH parent ->YF start parent ->Yn start hp ->w2n hp<=w2n Yy ->reached Ydt start YoK s ->YcG s parent prev ->evaluate(YoK,s)=(None,t) ->YcG t parent prev.
Proof.
intros M Fr Ev Hp Limit At Initial Run.
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(I:=fun u:state 64 F=>forall x:state 64 F,mapped x ->Yx x=Yx u ->YcG x parent prev).
assert(Same:forall x y:state 64 F,Yx y=Yx x ->I x ->I y).
{ intros x y Data Old a Ma E;apply Old;[exact Ma|now rewrite E]. }
refine(YbNK Ydt start I Yaah YMi Same eq_refl _ s None t At _ Run Logic.I t(YI _ _ _ _ Run Ms)eq_refl).
2:{ intros a Ma E;exact(YhLW s a parent prev Ms Ma E Initial). }
unfold YMi,Yaag;cbn[fst snd];apply YbND.
- apply YbNH;[exact Same|reflexivity|].
intros x body ls rt r z Site Before Enter Body Flow;pose proof(path_mapped _ _ _ _ M Site)as Mx.
pose proof Enter as(vs&Args&Look&Tick).
assert(Check:keeps_key(strlit "ev")YnL Ydt=true)by(vm_compute;reflexivity).
pose proof(eq_trans(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Check Site))Ev)as Ex.
lazymatch type of Args with extra.OPT_MMAP _[_;?arg]=_=>cbn[extra.OPT_MMAP]in Args;change(eval x(Var Global(strlit "ev"))=Some(ValWord parent))in Ex;rewrite Ex in Args;destruct(eval x arg)as[log|]eqn:Log in Args;[injection Args as<-|discriminate Args]end.
assert(Fn:FLOOKUP Yi(strlit "log_append")=Some([(strlit "e",One);(strlit "log",One)],(Yh guestFn_log_append,One)))by(vm_compute;reflexivity).
destruct(two_word_entry x(strlit "log_append")(strlit "e")(strlit "log")(Yh guestFn_log_append)_ body ls rt ltac:(discriminate)Fn(proj1 Mx)Enter)as(-> &e&entry&Arg&Lg).
assert(AtBody:reached Ydt start(Yh guestFn_log_append)(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact Site|eapply called_run;exact Enter]. }
destruct(Yf7A start _ _ hp M Hp Limit AtBody(proj1 collection_observers))as(cursor&H&Ord&Hi).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
+unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <-|discriminate Look].
lazymatch type of AtBody with reached _ _ _ ?u=>set(en:=u)in*end.
assert(Earg:Ya en(strlit "e")parent)by(unfold en,Ya;change(FLOOKUP((FEMPTY|+ (strlit "e",ValWord parent)) |+ (strlit "log",log))(strlit "e")=Some(ValWord parent));rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(Yf92 en z parent prev entry cursor rv(Before en Mx eq_refl)Mx Fr H Hi Earg Lg Body)as Post.
intros a Ma E;exact(YhLW z a parent prev(YI _ _ _ _ Body Mx)Ma E Post).
+change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;destruct Enter as(v&_&Def&_);rewrite(proj1 Mx)in Def.
exact(Yn9 18(strlit "log_append")(proj2(proj2(proj2 repayment_syntax)))v _ _ _ Def(set_locals ls(dec_clock x))z exn(proj1 Mx)Body).
- intros x r z Site Before Step Flow;apply(Same x z);[|exact Before].
refine(@YCM F _ Yx(fun _=>false)_ _ _ x z r(YN _ _(proj1 M)_ _ Site)Step);try reflexivity;intros f Bad;discriminate Bad.
Qed.
End Qc0H.
Module Qc0I.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QkZ QV8 QaB Qc0H QaMn QZ Que QT Qag Q8e Qcu Qmt Qaa Qap QfB Qam QbE9 QaG Qd0 QQ Qac Qay QoY Qaf QJ Qaj Qbv Q3y Qny QN Qao QaT QbAX Qjf Qae QaA Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition union_site:=match Yu2 with Seq _(Seq p _)=>p|_=>panLang.Skip end.
Local Lemma discard_clock_live {F}(b z:state 64 F)f args:evaluate(Call(Some(None,None))f args,b)=(None,z) ->clock b<>0.
Proof. intros E Zero;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]in E;try discriminate E;destruct(lookup_code _ _ _)as[[p[ls sh]]|]in E;try discriminate E;rewrite Zero in E;discriminate E. Qed.
Lemma YhLY(start s t:S)parent previous hp rv:mapped start ->YH parent ->YF start parent ->Yn start hp ->w2n hp<=w2n Yy ->reached Ydt start YYl s ->Yn s hp ->aligned 3 hp ->YcG s parent previous ->evaluate(YYl,s)=(Some(panSem.Return rv),t) ->YcG t parent previous.
Proof.
intros M Fr Ev Hp Hi At H Al Full Run.
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct(YfRG _ _ _ _ _ _ _ _ _ At Run)as(x1&u1&A1&B1&Me1&G1&D1&E1).
destruct(YfRG _ _ _ _ _ _ _ _ _ A1 B1)as(x2&u2&A2&B2&Me2&G2&D2&E2).
destruct(YfRG _ _ _ _ _ _ _ _ _ A2 B2)as(x3&u3&A3&B3&Me3&G3&D3&E3).
destruct(YfRG _ _ _ _ _ _ _ _ _ A3 B3)as(x4&u4&A4&B4&Me4&G4&D4&E4).
lazymatch type of B4 with evaluate(_,?st)=_=>set(entry:=st)in*end.
change(evaluate(Seq YoK Yu2,entry)=(Some(panSem.Return rv),u4))in B4.
change(reached Ydt start(Seq YoK Yu2)entry)in A4.
assert(Men:mapped entry)by exact Mu.
assert(MemE:memory entry=memory s)by reflexivity.
assert(GE:globals entry=globals s)by reflexivity.
destruct(YdO YoK Yu2 _ _ _ ltac:(intros a b v E;exact(YfU YoK eq_refl a b _ E))B4)as(mid&Loop&Tail).
pose proof(reached_child _ _ _ _ _ _ A4(seq_left_run _ _ _))as ALoop.
pose proof(reached_child _ _ _ _ _ _ A4(seq_right_run _ _ _ _ Loop))as ATail.
destruct(Yc4 _ _ _ _ _ _ Tail)as(b&Store&Next).
assert(Check:keeps_key(strlit "ev")YnL Ydt=true)by(vm_compute;reflexivity).
pose proof(eq_trans(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Check ATail))Ev)as Emid.
pose proof(YaL1 _ _ _ _ _ _(YdQ mid _ parent 96 Emid)Store)as Cell.
pose proof(reached_child _ _ _ _ _ _ ATail(seq_right_run _ _ _ _ Store))as ANext.
destruct(YaG union_site(panLang.Return(Const(n2w 0)))_ _ _ eq_refl Next)as(z&Call&End).
pose proof(reached_child _ _ _ _ _ _ ANext(seq_left_run _ _ _))as AU.
apply Yqg in End;subst u4.
destruct(Yaz YA union_site b)as(j&W).
destruct(YCb _ _ _ _ _ Call W)as(vs&fn&ls&sh&val&fin&k&Args&Look&Body&_& -> &_).
assert(Enter:QJ.entry_call b(strlit "htab_union_into") (match union_site with Call _ _ es=>es|_=>[]end)fn ls sh).
{ exists vs;split;[exact Args|split;[exact Look|]];exact(discard_clock_live _ _ _ _ Call). }
assert(Fn:FLOOKUP Yi(strlit "htab_union_into")=Some([(strlit "dst",One);(strlit "src",One)],(Yh guestFn_htab_union_into,One)))by(vm_compute;reflexivity).
destruct(two_word_entry b(strlit "htab_union_into")(strlit "dst")(strlit "src")_ _ _ _ _ ltac:(discriminate)Fn(YN _ _(proj1 M)_ _ AU)Enter)as(-> &dst&src&D&S).
set(en:=set_locals ls(dec_clock b))in*.
assert(AUbody:reached Ydt start(Yh guestFn_htab_union_into)en)by(eapply reached_child;[exact AU|eapply called_run;exact Enter]).
assert(Ge:globals en=globals mid)by exact(proj1(store_keeps _ _ _ _ Store)).
assert(De:memaddrs en=memaddrs mid)by exact(proj1(evaluate_invariants _ _ _ _ Store)).
destruct(Yf8V start en parent dst(proj1 M)Ev AUbody D)as(caller&_&Mem&_&Eq).
assert(Target:Yl en parent 136=panSem.Word dst).
{ unfold Yl;rewrite Eq,Mem;apply Qbv.loaded_word. }
assert(Fe:YcG entry parent previous).
{ refine(YoF s entry parent previous Full eq_refl _ _);intros;assumption||reflexivity. }
pose proof(YhLX start entry mid parent previous hp M Fr Ev Hp Hi ALoop Fe Loop)as Pmid.
destruct(Yf73 YoK entry mid hp None ltac:(vm_compute;reflexivity)Men H Al Hi Loop Logic.I)as(cursor&Ptr&Align&Span).
assert(Fen:YcG en parent previous).
{ refine(YoF mid en parent previous Pmid De _ _).
- intros low;rewrite Ge;auto.
- intros a Own;apply Cell.
destruct(YfR6 mid parent previous cursor a(YfC _ _ _ Pmid)Fr Ptr Own)as[->|[->|Low]].
+intro Eq0;apply WORD_EQ_ADD_LCANCEL in Eq0;discriminate.
+intro Eq0;apply WORD_EQ_ADD_LCANCEL in Eq0;discriminate.
+intro Eq0;subst a;pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
rewrite Yq in Low by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(path_mapped _ _ _ _ M AUbody)as Me.
pose proof(Yf9E en fin parent previous dst val Me Fr D Target Fen Body)as Post.
assert(Mt:memory t=memory fin)by(rewrite Me1,Me2,Me3,Me4;reflexivity).
assert(Gt:globals t=globals fin)by(rewrite G1,G2,G3,G4;reflexivity).
refine(YhLW fin t parent previous(YI _ _ _ _ Body Me) (YI _ _ _ _ Run Mu)_ Post).
unfold Yx;now rewrite Mt,Gt.
Qed.
End Qc0I.
Module Qc0J.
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
Import QkZ Qc0H Qc0I Quw QZ QT QU Qmt Qaa Qap QfB QbE9 QQ QwM Qac Qay Qbr QJ Qaj QaS Q3y QY QN QCo Qao QbEA QPS Qjf Qae Qbb Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhLZ(s t:S)parent prec hp0 child:mapped s ->YH parent ->w2n child+280<=w2n parent ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->Ya s(strlit "child")child ->Yn s hp0 ->w2n hp0<=w2n Yy ->aligned 3 hp0 ->YcG s parent prec ->evaluate(Ydt,s)=(None,t) ->YcG t parent prec.
Proof.
intros Ms Fr Gap Ev Ch H0 Lim0 Al0 Pk Run.
pose proof(YbOB Ydt s s t child None(proj1 Ms)Ch(reached_root _ _)Run(or_introl eq_refl))as Visit.
destruct(Yaz YA Ydt s)as(k&W).
destruct(YCb _ _ _ _ _ Run W)as(vs&body&ls&sh&rv&z&cost&Args&Lk&Call&Work& -> &_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ch in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(Yh guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite(proj1 Ms),Fn in Lk;destruct(_&&_)%bool in Lk;[injection Lk as<- <- <-|discriminate Lk].
set(en:=YaxT s child)in*;change(evaluate(Yh guestFn_incorporate_child_on_success,en)=(Some(panSem.Return rv),z))in Call.
pose proof(path_mapped _ _ _ _ Ms Visit)as Me.
pose proof(proj1(proj2 Fr))as Roof;change(w2n parent+280<=2965299200)in Roof.
assert(Sep:YaLB parent child).
{ intros i j I J Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];destruct J as[<-|[<-|[<-|[]]]];rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Evc:FLOOKUP(globals en)(strlit "ev")=Some(ValWord parent))by exact Ev.
assert(Chc:Ya en(strlit "child")child)by(unfold Ya,en,YaxT;cbn[set_locals locals set_var];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YfR9 en z parent child rv(proj1 Me)Evc Chc Sep)as(u&last&Cut&Mz&Gz&Dz&Bz&Cu&_&At&_).
- intros i I Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I;apply(Ycr en parent i Me Fr);destruct I as[<-|[<-|[<-|[]]]];vm_compute;congruence.
- exact Call.
- pose proof(reached_trans _ _ _ _ _ _ Visit At)as Au.
destruct(YfR1 s u parent child YYl(proj1 Ms)Ev Ch Sep Au ltac:(vm_compute;reflexivity))as(Keep&G&_&_).
pose proof(YbH _ _ _ _ Au)as Dom;pose proof(reached_byte_order _ _ _ _ Au)as Be.
pose proof Fr as(Pf&_&_);change(scratchStart<=w2n parent)in Pf.
assert(Offp:forall j,j<=232 ->w2n(parent+n2w j)%w=w2n parent+j)by(intros j J;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Num:forall a,(w2n a<w2n parent \/w2n parent+280<=w2n a) ->YC9 parent a).
{ intros a A i I E;subst a;rewrite Offp in A by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(H136:YC9 parent(parent+n2w 136)%w/\YC9 parent(parent+n2w 88)%w).
{ split;intros i I E;apply(f_equal(@w2n 64))in E;rewrite !Offp in E by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(Mono:forall low,YaJ low(globals s) ->YaJ low(globals u))by(intros low Lw;unfold YaJ in*;rewrite G;exact Lw).
assert(KO:forall a,YeP s parent a ->memory u a=memory s a).
{ intros a A;apply Keep.
destruct(YfR6 s parent prec hp0 a(YfC _ _ _ Pk)Fr H0 A)as[->|[->|Lo]];[exact(proj2 H136)|exact(proj1 H136)|apply Num;left;exact Lo]. }
pose proof(YoF s u parent prec Pk Dom Mono KO)as Pku.
assert(Hu:Yn u hp0)by(unfold Yn;rewrite G;exact H0).
pose proof(YhLY s u last parent prec hp0 rv Ms Fr Ev H0 Lim0 Au Hu Al0 Pku Cut)as Post.
refine(YhLW last _ parent prec(YI _ _ _ _ Cut(path_mapped _ _ _ _ Ms Au)) (YI _ _ _ _ Run Ms)_ Post).
unfold Yx;cbn[set_locals memory globals];rewrite Mz,Gz;reflexivity.
Qed.
End Qc0J.
Module Qc0K.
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
Import QaD QbcW Qbxz Q9a QbjE Qas QjU Qb2 QJn QZ QT QCd Q9Y QU Qx5 Q7x QDD QzB Qaa Qap QaG QrX Qbo QQ QAJ QvD QbEB Qay Qct QaJ Qnc QaR QN Qau Qao QMy QbcV Qae QSt Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhLa(s t:S)p ev rec r bs pl rows n bo arr tx log buf msg fence first:let builder:=BuilderKeyBuffer buf in(p=YAM \/p=YuE) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YmA s ev rec ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yl s ev 216=Word(n2w 0) ->evaluate(p,s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->forall a h,Yn s h ->w2n a+8<=w2n h ->memory t a=memory s a.
Proof.
intros builder Q M Fr Low Gap Bank Ix Zero Run Flow.
assert(Shape:p=Seq Yqd(YBg p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(Yqn Yqd(YBg p)s t r ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (proj1 M)Run Flow)as(u&SetData&Push).
destruct(YhHs s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix Zero SetData)as(hp&top&Step&Saved).
pose proof(YI _ _ _ _ SetData M)as Mu.
destruct(Ydfa s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix(or_introl Zero)SetData)as(Iu&Vu).
assert(Flow':YaX r)by(destruct Flow as[->|(exn& ->)];[exact Logic.I|reflexivity]).
destruct(Yt0(YBg p)u t ev rec 1 r(YdfJ p Q)Mu Fr(proj1 Iu)Push Flow')as((Et&Ct&_) &Keys&Keep).
destruct(evaluate_invariants _ _ _ _ Push)as(D&_&B&_).
intros a h H Bound.
destruct Step as[Ptr _ _ Span _ _ _ _ Older].
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
change(w2n Yy)with scratchStart in Span.
rewrite(Keep a ltac:(lia));exact(Older a Bound).
Qed.
Theorem YhLb(s t:S)ev rec r bs pl rows n bo arr tx log buf msg fence first:let builder:=BuilderKeyBuffer buf in mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YmA s ev rec ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(YJJ,s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros builder M Fr Low Gap Bank Ix Run Flow.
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
intros a Fit;rewrite(f_equal(@memory _ _)End:memory t=memory z);exact(W a Fit).
Qed.
Lemma YhLc {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child bound account storage:mapped s ->Ya s(strlit "child")child ->YH child ->YfF s bound child account storage ->Ybi s child msg ->evaluate(YiJ,s)=(None,t) ->Yak s bs pl rows n bo arr tx log builder msg fence first ->forall owns,Y7 s bs tx msg fence first owns ->forall b len a,owns b len ->YD b len a ->memory t a=memory s a.
Proof.
intros M Ch Fr Access Links Call L owns Rt b len a Held Cell.
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(YYa s t _ _ _ child _ Fn Arg Call)as(ret&last&Body& ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:Ya en(strlit "child")child)by(unfold Ya,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yaz YA(Yh guestFn_rollback_child_access)en)as(k&Debit).
set(R:=YS bs pl rows n bo arr tx log builder fence first).
pose proof(YrV s bs tx msg fence first owns R Rt L)as Rc.
destruct(YfRA en last bs tx msg fence first _ child bound account storage ret k M Name Fr(Yi5 s en bound child account storage eq_refl Access)Links(Yji s en bs tx msg fence first _ Rc eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))ltac:(right;left;left;left;split;reflexivity)ltac:(right;left;right;split;reflexivity)ltac:(right;right;split;reflexivity)Body Debit)as(_&Post&Keep&_).
exact(Keep b len a(or_introl Held)Cell).
Qed.
End Qc0K.
Module Qc0L.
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
Import QbxT QA1 Qc09 Qc0D Qc01 Qc08 Q9a QbjE QbOs QbOt Qas QZ QCd Qag QU QDD QXI Qcu Qcs QtL QzB Qmt Qaa Qap Qcf QfB QbI QaG QrX QL2 QQ QvD QY5 QJ Qab Qey QN Q74 QbcV QcL Qc0E Qc0F Qc0G Qc0J QUO Qc0B Qc0C Qc0K Qbbt Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example release_writes_checked:YqZ Yj3=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhLd(en s last:S)result parent prev child empty bs tx msg fence first(Q:word 64->Prop):mapped s ->YF s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->reached Qcs.finish_body en YeJ s ->YH parent -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(YeJ,s)=(Some result,last) -> (forall p x v o,Yj x=Yj s ->Ya x(strlit "child")child -> ((Yl s child 160<>panSem.Word(n2w 0) /\p=YjW) \/ (Yl s child 160=panSem.Word(n2w 0) /\p=YxR)) ->reached Qcs.finish_body en p x ->evaluate(p,x)=(o,v) -> (o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->o=None/\Y0G en v parent/\YcG v parent prev/\(forall q,YhLH en parent bs tx msg fence first q ->Q q ->memory v q=memory en q)) -> (exists rv,result=panSem.Return rv) /\Y0G en last parent/\YcG last parent prev/\(forall q,YhLH en parent bs tx msg fence first q ->Q q ->memory last q=memory en q).
Proof.
intros M A Cur K Child Empty At Fr Result Dispatch Account.
assert(Split:exists t r,evaluate(Yj4,s)=(r,t) /\ ((r=None/\evaluate(Yj3,t)=(Some result,last) /\exists rv,result=panSem.Return rv) \/ (r=Some result/\t=last/\exists exn,result=Exception(strlit "EvmErr")exn))).
{ change(evaluate(Seq Yj4 Yj3,s)=(Some result,last))in Dispatch.
rewrite evaluate_eqn in Dispatch;cbn[evaluate_body]in Dispatch;rewrite fix_clock_evaluate in Dispatch.
destruct(evaluate(Yj4,s))as[[q|]t]eqn:Pref in Dispatch.
- injection Dispatch as -> ->;destruct Result as[(rv& ->)|(exn& ->)].
+exfalso;exact(YiM Yj4 eq_refl _ _ _ Pref).
+exists last,(Some(Exception(strlit "EvmErr")exn));split;[exact Pref|].
right;split;[reflexivity|split;[reflexivity|now exists exn]].
- destruct Result as[(rv& ->)|(exn& ->)].
+exists t,None;split;[exact Pref|left;split;[reflexivity|split;[exact Dispatch|now exists rv]]].
+exfalso;exact(YnA Yj3 ltac:(unfold Ynh;cbn[List.In];tauto)t last exn(proj1(YI _ _ _ _ Pref M))Dispatch). }
destruct Split as(t&r&Run&Cases).
pose proof Run as Prefix.
assert(Flow:r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)).
{ destruct Cases as[(H&_)|(-> &_&exn& ->)];[now left|right;now exists exn]. }
destruct(YhGu Qcs.finish_body en s t child empty r At K Child Empty Run Flow)as(p&v&C&CasesP&Site&Arm&Frame).
pose proof(Account p(set_var(strlit "empty")(ValWord empty)s)v r eq_refl C CasesP Site Arm Flow)as(E0&Live&Packet&Keep).
destruct Cases as[(-> &Release&rv&Return)|(E& -> &_)];[|congruence].
split;[now exists rv|].
assert(Ev:YF t parent).
{ unfold YF;rewrite(Yao _ _(proj1 active_writer_table)(Yj4,s)(proj1 M)dispatch_before_release_check None t Run);exact A. }
pose proof(YI _ _ _ _ Run M)as Mt.
split;[refine(slots_after en v last parent Live _)|].
2:{ split.
2:{ intros q Old Sel;rewrite(YhLL t last parent _ Mt Fr Ev Release q(YhLJ en parent bs tx msg fence first q Old)).
rewrite(f_equal memory Frame:memory t=memory v);exact(Keep q Old Sel). }
refine(YhLV t last parent prev _ Mt Fr Ev Release _).
change(YcG(Yj t)parent prev);rewrite Frame;exact Packet. }
intros i I;unfold Yl;rewrite<-(f_equal memory Frame:memory t=memory v).
refine(Yh0 Yj3 t _(proj1 Mt)_(Yj3,t)(reached_root _ _)release_writes_checked _ last Release).
destruct Yaxb as(Calls&Glob&Checked).
apply(YDT _ _ _ _ _ _(proj1 Mt)Ev(YA1 _ _ Glob)(Yx9 _ _ Calls)Checked).
intros j[<-|[]]Eq;apply(f_equal w2n)in Eq.
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem YhLe(head u v:S)child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:let builder:=BuilderKeyBuffer buf in mapped u ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->YeN u parent previous bs pl rows n bo arr tx log builder msg fence first ->YmA u parent previous ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u ->Ycx u bs tx msg fence first[(parent,previous)] ->YcG u parent previous ->YLj u parent bs pl rows n bo arr tx log builder msg fence first ->Ywe u parent fence ->evaluate(YxR,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->YGe u parent previous ->o=None/\Y0G u v parent/\YcG v parent previous/\YhLI u v parent bs tx msg fence first.
Proof.
intros builder Mu Fr Low Gap Above Ch Iu Bank Pl Bo Gu Cu Pu Logs Fu Arm Ok.
pose proof(YfzS u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu)as Sites.
rewrite create_success_structure in Arm.
destruct(Yqn Ydt YJJ _ _ _ ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (proj1 Mu)Arm Ok)as(c&Succ&Tail).
destruct(YfzP head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(_&Ic&Fields).
assert(Bc:YmA c parent previous).
{ apply(YBq u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold YB3;cbn in Hit|- *;tauto. }
pose proof(YI _ _ _ _ Succ Mu)as Mc.
intro L.
pose proof(YhLF bs pl rows n bo arr tx log buf msg fence first u c child parent previous Fr Mu Above Ch Iu Cu Pu Logs Fu Succ)as S0.
destruct(creation_result_slots c v parent previous o bs pl rows n bo arr tx log buf msg fence first Mc Fr Low Gap Bc Ic Tail Ok)as(E&End).
split;[exact E|split;[exact(YbJv u c v parent S0 End)|]].
split.
2:{ intros q Old.
rewrite(YhLb c v parent previous o bs pl rows n bo arr tx log buf msg fence first Mc Fr Low Gap Bc Ic Tail Ok q(YhLJ u parent bs tx msg fence first q Old)).
destruct Old as(owns&b&len& (h&os&fs&ws&Ph&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds) &Held&_& (Lo&Hi) &BeforeParent).
destruct(YCH u _ _ _ _ _ _ _ _ _ _ _ _(proj2 Iu))as(hp&old&fresh&warm&Lay).
pose proof(proj1 Lay)as(H&_).
unfold Yn in H,Ph;rewrite H in Ph;injection Ph as<-.
destruct(Bounds b len Held)as(_&_&Limit).
refine(YgWf u c child parent previous bs pl rows n bo arr tx log builder msg fence first _ Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu hp old fresh warm Lay Succ q _).
right;split;[lia|];intros d k Alloc;left;specialize(BeforeParent d k Alloc);lia. }
refine(YhLU c v parent previous o bs pl rows n bo arr tx log buf msg fence first Mc Fr Low Gap Bc Ic Tail Ok(YhLQ u c parent previous S0 L)_).
destruct(YCH u _ _ _ _ _ _ _ _ _ _ _ _(proj2 Iu))as(hp&old&fresh&warm&Lay).
pose proof(proj1 Lay)as(H&Al&Max&_).
exact(YhLZ u c parent previous hp child Mu Fr Above(proj1(proj1 Iu))Ch H Max Al Pu Succ).
Qed.
End Qc0L.
Module Qc0M.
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
Import QaD QPQ QVS QjU Qb2 QJn QT Q9Y Qa4 QU Qx5 Qaa Qap QfB QQ QvD QbEB Qay Qey Qmi QaJ Qnc QN Qao Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.
Lemma YhLf {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child bound account storage:mapped s ->Ya s(strlit "child")child ->YH child ->YfF s bound child account storage ->Ybi s child msg ->evaluate(YiJ,s)=(None,t) ->Yak s bs pl rows n bo arr tx log builder msg fence first ->forall p r,YH p ->YcG s p r ->Ycx s bs tx msg fence first[(p,r)] -> (forall a,scratchStart<=w2n a ->memory t a=memory s a) ->YcG t p r.
Proof.
intros M Ch Fr Access Links Call L p r Fp Full(owns&Rt&Res)High.
pose proof Full as(tab&keys&nodes&ord&c&size&stride&_&Ready&_).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp&H&_).
assert(Heap:FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ exact(YbU _ _(YbM(strlit "heap_ptr")10)YiJ ltac:(vm_compute;reflexivity)s t _(proj1 M)Call). }
refine(YoF s t p r Full(proj1(evaluate_invariants _ _ _ _ Call))_ _).
- intros low(h&Ph&B);exists h;split;[unfold Yn;rewrite Heap;exact Ph|exact B].
- intros a Own.
pose proof(YfC s p r Full)as Pair.
destruct(YAd s p r hp a Pair Fp H Own)as[Old|[Band|[->| ->]]].
2:{ apply High;lia. }
2,3:apply High;pose proof Fp as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
destruct(YLi s p r hp a Pair Fp H Own Old)as(b&len&Seg&Cell).
pose proof(proj1(Res p r(or_introl eq_refl)b len Seg))as Held.
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(YYa s t _ _ _ child _ Fn Arg Call)as(ret&last&Body& ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:Ya en(strlit "child")child)by(unfold Ya,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yaz YA(Yh guestFn_rollback_child_access)en)as(k&Debit).
set(R:=YS bs pl rows n bo arr tx log builder fence first).
pose proof(YrV s bs tx msg fence first owns R Rt L)as Rc.
destruct(YfRA en last bs tx msg fence first _ child bound account storage ret k M Name Fr(Yi5 s en bound child account storage eq_refl Access)Links(Yji s en bs tx msg fence first _ Rc eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))ltac:(right;left;left;left;split;reflexivity)ltac:(right;left;right;split;reflexivity)ltac:(right;right;split;reflexivity)Body Debit)as(_&Post&Keep&_).
exact(Keep b len a(or_introl Held)Cell).
Qed.
End Qc0M.
Module Qc0N.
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
Import QPQ QbWw Qbmf Qc0E Qc0F Qc0M Q9a Qas QjU Qb2 QZ QU QDD Qaa Qap QfB QbE9 QaG QbD QrX QoL QQ QvD Qay Qey QN Qao QVK Qae QcU.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:S=>Yge x bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhLg(s u v:S)child parent previous o:let builder:=BuilderKeyBuffer buf in YfD bs pl rows n bo arr tx log builder msg fence first s ->YF s child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybi s parent msg ->mapped u ->Ya u(strlit "child")child ->YeN u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yad u parent ->YmA u parent previous ->Yl u parent 216=Word(n2w 0) -> (memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->evaluate(YjW,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Ycx u bs tx msg fence first[(parent,previous)] ->YGe u parent previous ->YcG u parent previous ->YcG v parent previous.
Proof.
intros builder Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow.
destruct(Ygw8 s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow)as(a&c&Roll&Account&Tail&Mc&Bc&Ic&FC).
destruct(Yaz YA YiJ u)as(k&W).
destruct(Yf6u s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first Joint Act Fr Low Gap Parent Mu Ch Iu Bu(or_introl Zero)View Roll W)as(_&Ja&Ia&_&High&_).
intros Res Log Full.
assert(Keep:forall p,scratchStart<=w2n p ->memory a p=memory u p).
{ injection View as Mem Dom Be;intros;rewrite Mem;now apply High. }
assert(Fa:YcG a parent previous).
{ injection View as Mem Dom Be.
destruct Joint as(_& (ev&rec&x&y&Fc&_&_& (Ev&_) &_& (bound&Rows) &Links) &_).
unfold YF in Ev,Act;rewrite Act in Ev;injection Ev as<-.
assert(Ru:YfF u bound child x y).
{ destruct Rows as(A&B&Wa&Wb&Ra&Rb&Sep).
unfold YfF;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb(conj(Yh6 s u bound x Mem Dom Be Ra)(conj(Yh6 s u bound y Mem Dom Be Rb)Sep)))))). }
exact(YhLf u a bs pl rows n bo arr tx log builder msg fence first child bound x y Mu Ch Fc Ru(YoC s u child msg Mem Links)Roll(proj1(proj1(proj2 Iu)))parent previous Fr Full Res Keep). }
pose proof(YI _ _ _ _ Roll Mu)as Ma.
pose proof(YNQ a c parent None(proj1 Ma)(proj1(proj1 Ia))Account)as Wc.
pose proof Fr as(Pf&Roof&_);change(w2n parent+280<=2965299200)in Roof.
assert(Ord:forall i,i<=232 ->w2n(parent+n2w i)%w=w2n parent+i).
{ intros;apply Yq;change(dimword 64)with 18446744073709551616;lia. }
refine(YhLT c v YAM parent previous o bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)Mc Fr Ic FC Tail Flow(proj1 Bc)_ _).
- refine(YhLQ u c parent previous _ Log).
intros j J;unfold Yl;rewrite Wc.
+apply Keep;rewrite Ord by lia;lia.
+intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Ord in Eq by lia;lia.
- refine(YoF a c parent previous Fa(proj1(evaluate_invariants _ _ _ _ Account))_ _).
+intros low(h&Ph&B);exists h;split;[unfold Yn;rewrite(Y7A a c None _(proj1 Ma)Account);exact Ph|exact B].
+pose proof Fa as(tab&keys&nodes&ord&cap&size&stride&_&Ready&_).
destruct(ready_heap _ _ _ _ _ _ _ _ Ready)as(hp&H&_).
intros q Own;apply Wc;intros i I Eq;subst q.
destruct(YfR6 a parent previous hp _(YfC _ _ _ Fa)Fr H Own)as[E|[E|E]];try apply(f_equal w2n)in E;cbn in I;rewrite !Ord in E by lia;lia.
Qed.
End Return.
End Qc0N.
Module Qc0O.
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
Import QbmR QbWw QA1 QbS0 Qup Qbmf Qc09 Qc0J Qc0N Qc0E Qc0F QbOt Qb5 Qas QZ QU QzB Qc8 Qaa QfB QbJ QaG QbD QrX QaE QUO QQ QL9 QPW QAJ QvD QY5 Qab QtD Qey QN Qdu QdU Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:S=>Yge x bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhLh(start head x s u v:S)child rec parent previous kind message rest p o cell dir floor packet stop:let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in YCK bs pl rows n bo arr tx log buf address msg fence first lo start x ->YaC x child rec((parent,previous)::rest) ->Yk4 x s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->G s ->Yg8o bs pl rows n bo arr tx log buf msg fence first s ->YF s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Yju s rec parent previous kind message ->w2n child+280<=w2n previous ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yj u=Yj(YfY s parent previous) ->Ya u(strlit "child")child -> (p=YjW \/p=YlG) ->evaluate(p,u)=(o,v) -> (o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->YcG v parent previous.
Proof.
intros builder G Bx Chain Prot Before After M Gs(Joint&c&r&par&prev&kind0&m&Stack&Link&Kind&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&C&Pk&Logs&Floor&_)Act Cur(Pa&Pr&Ki&Ms)Ahead Pl Bo Frame Ch Which Arm Flow.
pose proof Stack as(Ev&Rc&_);unfold YF in Ev,Act;rewrite Act in Ev;injection Ev as<-.
rewrite Cur in Rc;injection Rc as<-.
pose proof Link as(P0&P8&_);rewrite Pa in P0;injection P0 as<-;rewrite Pr in P8;injection P8 as<-.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs _ _)Frame).
assert(Code:code u=code s)by exact(f_equal(@code _ _)Frame).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(Mem:memory u=memory s)by exact(f_equal(@memory _ _)Frame).
assert(Byte:be u=be s)by exact(f_equal(@be _ _)Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k(Yag true::Yjt) ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfY s parent previous)).
unfold YfY;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yjt,Ynv in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply YwU;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:YeN u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(YTf s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia)Saved(proj1 Joint))). }
assert(Bu:Yad u parent).
{ apply(YjP s u parent);[rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfY s parent previous));unfold YfY;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yl;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:Ycx u bs tx msg fence first[(parent,previous)]).
{ eapply YfHL;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p0 r0[E|[]];injection E as<- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:YcG u parent previous).
{ apply(YoF s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h&H&B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:Ywe u parent fence)by(unfold Ywe,Yl;rewrite Mem;exact Floor).
pose proof(Ygw7 start x s u child rec parent previous rest bs pl rows n bo arr tx log buf address msg fence first lo Bx Chain Prot Mem Fr)as Bank.
assert(Zero:Yl u parent 216=Word(n2w 0))by(unfold Yl;rewrite Mem;exact(proj1 SO)).
assert(Lu:YGe u parent previous).
{ pose proof(proj1(proj1(proj1 Bx)))as(_&All).
destruct(All child rec _ Chain)as(_& (l&Place&Slot) &_).
refine(YhLQ x u parent previous _(ex_intro _ l(conj Slot Place))).
intros i J;unfold Yl;rewrite Mem;apply(proj1 Prot).
destruct Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
change(w2n Yy)with scratchStart.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Which as[->| ->].
- exact(YhLg bs pl rows n bo arr tx log buf msg fence first s u v child parent previous o Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow Cu Lu Pu).
- destruct(Ygw9 head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu(YXy s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Arm Flow)as(c&Succ&Tail&Mc&Bc&Ic&FC).
refine(YhLT c v YuE parent previous o bs pl rows n bo arr tx log builder msg fence first(or_intror eq_refl)Mc Fr Ic FC Tail Flow(proj1 Bc)_ _).
+refine(YhLQ u c parent previous _ Lu).
exact(YhLF bs pl rows n bo arr tx log buf msg fence first u c child parent previous Fr Mu Above Ch Iu Cu Pu(YXy s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Succ).
+destruct(YCH u _ _ _ _ _ _ _ _ _ _ _ _(proj2 Iu))as(hp&old&fresh&warm&L).
pose proof(proj1 L)as(H&Al&Max&_).
exact(YhLZ u c parent previous hp child Mu Fr Above(proj1(proj1 Iu))Ch H Max Al Pu Succ).
Qed.
End Return.
End Qc0O.
Module Qc0P.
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
Import QbWw Qbmf Qc0K Q9a Qas QjU Qb2 QZ Qa4 QU QDD Qap QaG QbD QrX QoL QQ Qka QvD Qay QaR QN Qau Qao QVK Qae QcU.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:S=>Yge x bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhLi(s u v:S)child parent previous o:let builder:=BuilderKeyBuffer buf in YfD bs pl rows n bo arr tx log builder msg fence first s ->YF s child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybi s parent msg ->mapped u ->Ya u(strlit "child")child ->YeN u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yad u parent ->YmA u parent previous ->Yl u parent 216=Word(n2w 0) -> (memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->evaluate(YjW,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->forall owns,Y7 u bs tx msg fence first owns ->forall b len q,owns b len ->YD b len q ->memory v q=memory u q.
Proof.
intros builder Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow.
destruct(Ygw8 s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow)as(a&c&Roll&Account&Tail&Mc&Bc&Ic&FC).
destruct(Yaz YA YiJ u)as(k&W).
destruct(Yf6u s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first Joint Act Fr Low Gap Parent Mu Ch Iu Bu(or_introl Zero)View Roll W)as(_&Ja&Ia&_&High&_).
intros owns Rt b len q Held Cell.
pose proof Rt as(h&os&fs&ws&H&Al&Max&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof(Bounds b len Held)as(_&_&Limit).
assert(Below:w2n q+8<=w2n h)by(unfold YD in Cell;lia).
change(w2n h<=scratchStart)in Max.
assert(Keep:memory a q=memory u q).
{ injection View as Mem Dom Be.
destruct Joint as(_& (ev&rec&x&y&Fc&_&_& (Ev&_) &_& (bound&Rows) &Links) &_).
unfold YF in Ev,Act;rewrite Act in Ev;injection Ev as<-.
assert(Ru:YfF u bound child x y).
{ destruct Rows as(A&B&Wa&Wb&Ra&Rb&Sep).
unfold YfF;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb(conj(Yh6 s u bound x Mem Dom Be Ra)(conj(Yh6 s u bound y Mem Dom Be Rb)Sep)))))). }
exact(YhLc u a bs pl rows n bo arr tx log builder msg fence first child bound x y Mu Ch Fc Ru(YoC s u child msg Mem Links)Roll(proj1(proj1(proj2 Iu)))owns Rt b len q Held Cell). }
pose proof(YI _ _ _ _ Roll Mu)as Ma.
assert(Hc:Yn c h).
{ unfold Yn;rewrite(Y7A a c None _(proj1 Ma)Account).
rewrite(YbU _ _(YbM(strlit "heap_ptr")10)YiJ ltac:(vm_compute;reflexivity)u a _(proj1 Mu)Roll);exact H. }
rewrite(YhLa c v YAM parent previous o bs pl rows n bo arr tx log buf msg fence first(or_introl eq_refl)Mc Fr Low Gap Bc Ic FC Tail Flow q h Hc Below).
rewrite<-Keep;apply(YNQ a c parent None(proj1 Ma)(proj1(proj1 Ia))Account).
intros i I;apply Yrv;[exact Fr|cbn in I;lia|lia].
Qed.
End Return.
End Qc0P.
Module Qc0Q.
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
Import QbmR QbWw Qby9 QA1 QbS0 Qup Qbmf Qc0P Qc0K QbOt Qbbt Qb5 Qas QZ QU QzB Qmj Qc8 QfB QbJ QaG QbD QrX QaE QUO QQ QL9 QPW QAJ QvD QY5 Qab QtD Qey Qnc QaR QN Qau Qdu QdU QbAX Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:S=>Yge x bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhLj(start head x s u v:S)child rec parent previous kind message rest p o cell dir floor packet stop:let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in YCK bs pl rows n bo arr tx log buf address msg fence first lo start x ->YaC x child rec((parent,previous)::rest) ->Yk4 x s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->G s ->Yg8o bs pl rows n bo arr tx log buf msg fence first s ->YF s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Yju s rec parent previous kind message ->w2n child+280<=w2n previous ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yj u=Yj(YfY s parent previous) ->Ya u(strlit "child")child -> (p=YjW \/p=YlG) ->evaluate(p,u)=(o,v) -> (o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->forall owns,Y7 s bs tx msg fence first owns ->forall b len q,owns b len ->YD b len q -> (forall d k,YcF s parent d k ->w2n b+len<=w2n d) ->memory v q=memory s q.
Proof.
intros builder G Bx Chain Prot Before After M Gs(Joint&c&r&par&prev&kind0&m&Stack&Link&Kind&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&C&Pk&Logs&Floor&_)Act Cur(Pa&Pr&Ki&Ms)Ahead Pl Bo Frame Ch Which Arm Flow.
pose proof Stack as(Ev&Rc&_);unfold YF in Ev,Act;rewrite Act in Ev;injection Ev as<-.
rewrite Cur in Rc;injection Rc as<-.
pose proof Link as(P0&P8&_);rewrite Pa in P0;injection P0 as<-;rewrite Pr in P8;injection P8 as<-.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs _ _)Frame).
assert(Code:code u=code s)by exact(f_equal(@code _ _)Frame).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(Mem:memory u=memory s)by exact(f_equal(@memory _ _)Frame).
assert(Byte:be u=be s)by exact(f_equal(@be _ _)Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k(Yag true::Yjt) ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfY s parent previous)).
unfold YfY;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yjt,Ynv in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply YwU;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:YeN u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(YTf s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia)Saved(proj1 Joint))). }
assert(Bu:Yad u parent).
{ apply(YjP s u parent);[rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfY s parent previous));unfold YfY;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yl;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:Ycx u bs tx msg fence first[(parent,previous)]).
{ eapply YfHL;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p0 r0[E|[]];injection E as<- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:YcG u parent previous).
{ apply(YoF s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h&H&B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:Ywe u parent fence)by(unfold Ywe,Yl;rewrite Mem;exact Floor).
pose proof(Ygw7 start x s u child rec parent previous rest bs pl rows n bo arr tx log buf address msg fence first lo Bx Chain Prot Mem Fr)as Bank.
assert(Zero:Yl u parent 216=Word(n2w 0))by(unfold Yl;rewrite Mem;exact(proj1 SO)).
intros owns Rt b len q Held Cell BeforeParent.
assert(Ru:Y7 u bs tx msg fence first owns).
{ refine(Yji s u _ _ _ _ _ _ Rt Dom Byte _(fun a _=>ltac:(now rewrite Mem))).
intros k I;apply Keys;right;exact I. }
rewrite<-Mem.
destruct Which as[->| ->].
- exact(YhLi bs pl rows n bo arr tx log buf msg fence first s u v child parent previous o Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow owns Ru b len q Held Cell).
- destruct(Ygw9 head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu(YXy s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Arm Flow)as(c&Succ&Tail&Mc&Bc&Ic&FC).
destruct(YCH u _ _ _ _ _ _ _ _ _ _ _ _(proj2 Iu))as(hp&old&fresh&warm&L).
pose proof(proj1 L)as(H&Al&Max&_).
destruct(Yf74 u c hp Mu H Al Max Succ)as(top&Pt&_&Span).
assert(Below:w2n q+8<=w2n hp).
{ destruct Ru as(h&os&fs&ws&Ph&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yn in H,Ph;rewrite H in Ph;injection Ph as<-.
destruct(Bounds b len Held)as(_&_&Limit);unfold YD in Cell;lia. }
rewrite(YhLa c v YuE parent previous o bs pl rows n bo arr tx log buf msg fence first(or_intror eq_refl)Mc Fr Low Gap Bc Ic FC Tail Flow q top Pt ltac:(lia)).
refine(YgWf u c child parent previous bs pl rows n bo arr tx log builder msg fence first _ Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu(YXy s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu hp old fresh warm L Succ q _).
right;split;[exact Below|];intros d k Alloc;left.
specialize(BeforeParent d k(YhI8 u s parent d k(eq_sym Mem)Alloc)).
unfold YD in Cell;lia.
Qed.
End Return.
End Qc0Q.
Module Qc0R.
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
Import QbmR QbxW QA1 QbS0 Qup Qc09 Qc0D Qc01 QXj Qcs QaE QQ QbS4 Qab QN QfB Qc0O Qc0B Qc0Q.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Theorem YhLk(start head x en z:S)child rec parent prev kind message rest result cell dir floor packet stop:let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in YCK bs pl rows n bo arr tx log buf address msg fence first lo start x ->Ytb x en child rec parent prev kind message rest ->Yk4 x en ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped en ->G en ->Yg8o bs pl rows n bo arr tx log buf msg fence first en ->kind<>n2w 2 ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->evaluate(Qcs.finish_body,en)=(Some result,z) -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) -> (exists rv,result=panSem.Return rv) /\Y0G en z parent/\YcG z parent prev/\YhLI en z parent bs tx msg fence first.
Proof.
intros G Bx(Chain&Link&NZ&Child&Low&Gap&Ahead&Fr&Room&Act&Cur&LinkEn)H Before After M Ge Entry Other Pl Bo Run Flow.
assert(Ok:result<>Error)by(destruct Flow as[(v& ->)|(v& ->)];discriminate).
destruct(Yg8z en z child rec parent prev kind message result Ok Cur Act LinkEn Other Run)as(u&last&Site&Ev&Rc&Ch&K&Ms&Frame&Dispatch&End&Code&Dom&Mark&MemMark&Off&Size&_).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
change((exists rv,result=panSem.Return rv) /\Y0G en(Yj z)parent/\YcG(Yj z)parent prev/\YhLI en(Yj z)parent bs tx msg fence first).
rewrite<-End.
refine(YhLO en u last result parent prev kind bs tx msg fence first Mu Ev Rc K Other Site Fr Room Flow Dispatch _ _).
- intros p v Which Arm.
exact(YhGw head en u v child rec parent prev kind message p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop M Ge Entry Act Cur LinkEn Ahead Pl Bo Frame Ch Off Size Which Arm).
- intros p v o Which Arm OkArm.
destruct(accounting_slots bs pl rows n bo arr tx log buf address msg fence first lo start head x en u v child rec parent prev kind message rest p o cell dir floor packet stop Bx Chain H Before After M Ge Entry Act Cur LinkEn Ahead Pl Bo Frame Ch Which Arm OkArm)as(N&Slots).
split;[exact N|split;[exact Slots|]].
split.
+exact(YhLh bs pl rows n bo arr tx log buf address msg fence first lo start head x en u v child rec parent prev kind message rest p o cell dir floor packet stop Bx Chain H Before After M Ge Entry Act Cur LinkEn Ahead Pl Bo Frame Ch Which Arm OkArm).
+intros q(owns&b&len&R&Held&_&Cell&Gap0).
exact(YhLj bs pl rows n bo arr tx log buf address msg fence first lo start head x en u v child rec parent prev kind message rest p o cell dir floor packet stop Bx Chain H Before After M Ge Entry Act Cur LinkEn Ahead Pl Bo Frame Ch Which Arm OkArm owns R b len q Held Cell Gap0).
Qed.
End Return.
End Qc0R.
Module Qc0S.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaD Qml QcD Qbh3 QbXh QbXg Qb55 Qno QyT QA1 QbZ Qup QbOf QE5 Qbbm Qas QZ Qag QU QD7 QjO QzU Qb51 Qyg QaE QnT QQ Qab QcF QjJ QaJ QN Qau Qat Qo3 Qae.
Open Scope N_scope.
Import alignment.
Local Opaque evaluate Yi.
Section Replay.
Context {F:Type}(x y:state 64 F)(bs pl rows n bo arr tx log address:word 64)(builder:builder_region)(msg fence first:word 64)(lo:N).
Local Abbreviation R:= (fun s prior=>YsC s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior).
Lemma YhLl prior e w:mapped x ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->YS bs pl rows n bo arr tx log builder fence first log YP ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yj e=Yj x ->witer QnT.journal_guard QnT.journal_body e w ->Yj y=Yj w ->R x prior ->R y prior.
Proof.
intros M Tx Ord Low Regs Before After Fe W Fw Rm.
apply(YLw w y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fw).
destruct(YLw x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fe Rm)as(rn&L&N&Cap&D&T&R&O&E&Cv).
assert(Me:mapped e)by(split;[rewrite<-(proj1 M);exact(f_equal(@code 64 F)Fe)|rewrite<-(proj2 M);exact(f_equal(@memaddrs 64 F)Fe)]).
exact(Yes5 e w tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L Me Tx Ord Low Cap N D T Regs Before After R O E Cv W).
Qed.
End Replay.
Import Parameters.
Theorem YhLm {F}(start x y e w:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb:mapped x ->88<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n tx+72<=w2n address ->Yj e=Yj x ->witer QnT.journal_guard QnT.journal_body e w ->Yj y=Yj w ->be y=be x ->FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") ->Yk4 x y ->YLa x y log ->Ycb x y bs tx msg fence first ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start y bs pl rows n bo arr tx log buf address msg fence first lo kb/\ exists ws item,Yay x ws item/\Yay y ws item/\YlC pl bs msg item.
Proof.
intros M Low Before After Ord Fe W Fw Byte Key(_&_&Dom&Mono)Pass Preserve(ws&item&L&Work&PW&Placed&Loc&C&Gap&prior& (rn&State) &Floor).
pose(builder:=BuilderKeyBuffer buf).
pose(owns:=YnU ws item bs pl rows n bo arr tx log builder fence first).
pose proof(YG4 x ws item kb bs pl rows n bo arr tx log builder msg fence first C)as Rt.
assert(Rx:YsC x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior)by(exists rn,L;exact State).
assert(Reg:YS bs pl rows n bo arr tx log builder fence first log YP)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof(YhLl x y bs pl rows n bo arr tx log address builder msg fence first prior e w M ltac:(lia)Ord Low Reg Before After Fe W Fw Rx)as Ry.
destruct(YgWR y bs pl rows n bo arr tx log address builder msg fence first lo prior Ry Floor)as(L' &Rows&Only).
pose proof State as(_&_&_&_& (h&old&fresh&warm&Lay) &_&Ext&Cv).
pose proof(proj1(Ext h old fresh warm Lay))as(Each&_).
pose proof(proj1 C)as(hp&H&Al&Lim&Base&Cache).
pose proof Cache as(_& (_&Slot) &_&Earlier&_).
pose proof Placed as(l&u&_&tab&_&_&_&_&Id&End&_).
unfold Yl in Slot;rewrite Id in Slot;injection Slot as Eq;subst tab.
assert(WS:88<=w2n ws)by(unfold sourceBase in Base;lia).
set(early:=n2w 88:word 64).
set(span:=w2n bs+80-88).
assert(E:YS bs pl rows n bo arr tx log builder fence first early span)by(left;left;right;right;right;right;right;split;reflexivity).
assert(Replay:forall b len, (b=early/\len=span) \/YoH ws item b len -> (forall a,YD b len a ->memory y a=memory x a) /\ (forall top r,Yn y top ->Ybl y top r ->YgF prior(Yo r) ->forall c k,YV r c k ->YU b len c k)).
{ intros b len O.
refine(YgWT x y bs pl rows n bo arr tx log address builder msg fence first prior owns b len Rx Rt _ Pass _).
- destruct O as[(-> & ->)|S];[left;exact E|now right].
- intros top r P Ready Registered c k Seg.
destruct(Cv _ Registered)as(q&I&A).
destruct(Each q(in_or_app _ _ _(or_introl I)))as(Q&Away).
assert(q=r)by exact(Yba x h top q r Q Ready A);subst q.
destruct O as[(-> & ->)|[(-> & ->)|S]].
+exact(Away _ _ _ _ E Seg).
+pose proof(Away _ _ _ _ E Seg)as Clear.
unfold YU,early,span in*;change(w2n(n2w 88:word 64))with 88 in Clear;lia.
+pose proof(Gap c k b len ltac:(do 7 right;exists r;auto)S)as Clear.
unfold YU in*;tauto. }
assert(New:Yay y ws item).
{ pose proof Ry as(_&_&_&_&_&_& (stop&os&fs&wm&Ptr&Align&Bound&_) &_).
destruct(Mono(w2n hp)(ex_intro _ hp(conj H(conj(N.le_refl _)Lim))))as(p&P&Grow&_).
unfold Yn in Ptr;rewrite Ptr in P;injection P as<-.
exists stop;refine(conj Ptr(conj Align(conj Bound(conj Base _)))).
refine(Yjd x y hp stop ws item Cache Grow Key Dom Byte _).
+intros b len a S;exact(proj1(Replay b len(or_intror S))a). }
split.
2:{ exists ws,item;exact(conj(proj1 C)(conj New Loc)). }
exists ws,item,L';refine(conj Work(conj PW(conj _(conj Loc(conj _(conj _ Rows)))))).
- apply(Yhg x y ws bs item kb pl rows n bo arr tx log builder msg fence first C Placed).
intros a A B;apply(proj1(Replay early span(or_introl(conj eq_refl eq_refl)))).
unfold YD,span,early;change(w2n(n2w 88:word 64))with 88;lia.
- refine(YRo y ws item kb bs pl rows n bo arr tx log builder msg fence first New(proj1(proj2 C))(proj1(proj2(proj2 C)))(Preserve owns Rt)).
- intros b len c k O S.
destruct O as[O|[O|[O|[O|[O|[O|[O|(r&I&Seg)]]]]]]];try solve[apply(Gap b len c k);[tauto|exact S]].
pose proof Rows as(_& (_&_&_&_&_& (top&os&fs&wm&Layout) &_&ExtY&_) &_).
pose proof(proj1(proj1(proj1(ExtY top os fs wm Layout))r(in_or_app _ _ _(or_introl I))))as Ready.
pose proof(proj2(Replay c k(or_intror(or_intror S)))top r(proj1 Layout)Ready(Only r I)b len Seg)as Clear.
unfold YU in*;tauto.
Qed.
Section Restore.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@Yh2 F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Theorem YhLn(start x y:state 64 F)kb p:mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address -> (p=Y1u \/ (p=YcH/\exists child,Ya x(strlit "kind")(n2w 2) /\ Ya x(strlit "child")child/\Yl x child 160<>panSem.Word(n2w 0))) ->evaluate(p,x)=(None,y) ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb ->storage_layout start y bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb/\ exists ws item,Yay x ws item/\Yay y ws item/\YlC pl bs msg item.
Proof.
intros M Gx Lx Fit Before After Low Ord Which Run Layout.
assert(Path:exists e w,Yj e=Yj x/\ witer QnT.journal_guard QnT.journal_body e w/\Yj y=Yj w).
{ destruct Which as[->|(-> &child&K&Ch&Flag)].
- exact(Ygks x y M Run).
- exact(YgNY x y child M K Ch Flag Run). }
destruct Path as(e&w&E&W&T).
destruct(YgNW head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y e w M Gx Lx Fit Before After Low Ord E W T)as((_&Pres) &Prot&_&_&Pass).
destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Byte&_).
refine(YhLm start x y e w bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb M Low Before After Ord E W T Byte _ Prot Pass Pres Layout).
refine(Yao _ _(proj1 decoder_keeps_ws) (p,x)(proj1 M)_ _ _ Run).
destruct Which as[->|(-> &_)];vm_compute;reflexivity.
Qed.
End Restore.
End Qc0S.
Module Qc0T.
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
Import QaD Qbh3 Qc0S Qb55 Qb9S QFa QT QDW Qvo QbRL Qmj Qap Qyg QaE QnT QQ Qab QcF QjJ QaR QN Qau Qat Qae.
Open Scope N_scope.
Import alignment.
Local Opaque evaluate Yi.
Lemma YhLo {F}(p x:state 64 F)parent bs pl rows n bo arr tx log address builder msg fence first lo b len:packet_live p x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->YcF p parent b len ->YGC x tx log b len.
Proof.
intros(prior&Rm&Fl&Clear)Old.
intros count i top q Name Lt Slot P R No d m S.
destruct Rm as(rn&inners&N&_& (_&outer&_&_&_&Id& (_& (_&SlotO) &_) &_) &Hist&_).
rewrite Name in N;injection N as<-.
destruct(Hist i Lt)as(t&key&val&Sl&_&_&Known);rewrite Slot in Sl;injection Sl as<-.
destruct Known as[(off&Io&_&Word)|[Eq|RegQ]].
- exfalso;apply No;exists off;split;[cbn in Io|-*;tauto|exact Word].
- exfalso;apply No;exists 32;split;[cbn;auto|congruence].
- exact(Clear top q P R RegQ b len d m Old S).
Qed.
  Lemma YhLp {F}(p s:state 64 F)parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:YbN s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L -> (forall r,List.In r L ->Yau(YcF p parent)r) ->packet_live p s parent bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros(prior& (rn&N&Cap&Dir&T&Rt&O&Ext&Cv) &Floor)Apart.
exists prior;split;[exists rn,L;exact(conj N(conj Cap(conj Dir(conj T(conj Rt(conj O(conj Ext Cv)))))))|].
split;[exact Floor|].
intros hp r H Ready Reg.
destruct(Cv _ Reg)as(q&I&E).
destruct Rt as(h&old&fresh&warm&Lay).
pose proof(proj1(YE6 s bs pl rows n bo arr tx log builder msg fence first L q Ext I h old fresh warm Lay))as Rq.
assert(q=r)by exact(Yba s h hp q r Rq Ready E);subst q;exact(Apart r I).
Qed.
Lemma YhLq {F}(p x en e w:state 64 F)parent bs pl rows n bo arr tx log address builder msg fence first lo:mapped x ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->YS bs pl rows n bo arr tx log builder fence first log YP ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yj e=Yj x ->witer QnT.journal_guard QnT.journal_body e w ->Yj en=Yj w ->YLa x en log -> (forall b len,YcF p parent b len ->exists owns,Y7 x bs tx msg fence first owns/\owns b len) ->packet_live p x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->packet_live p en parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo/\ (forall b len,YcF p parent b len ->forall a,YD b len a ->memory en a=memory x a).
Proof.
intros M Tx Ord Low Regs Before After E W T Pass Own(prior&Rm&Fl&Clear).
assert(Keep:forall b len,YcF p parent b len ->YesB en log b len(YgF prior) /\ forall a,YD b len a ->memory en a=memory x a).
{ intros b len Old.
destruct(Own b len Old)as(owns&Rt&O).
pose proof Rt as(h&os&fs&ws&Ph&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds b len O)as(Lo&Size&Fit).
assert(Sep:YGC x tx log b len).
{ apply(YhLo p x parent bs pl rows n bo arr tx log address builder msg fence first lo b len);[|exact Old].
exists prior;auto. }
pose proof(Yf2b x bs pl rows n bo arr tx log address builder msg fence first prior owns b len(YgF prior)Rm Rt O Sep(fun _ T=>T) (fun top q P R Q d m S=>Clear top q P R Q b len d m Old S))as G.
assert(FitAll:forall u,Yn x u ->w2n b+len<=w2n u).
{ intros u Hu;unfold Yn in Ph,Hu;rewrite Ph in Hu;injection Hu as<-;exact Fit. }
exact(Pass b len _ Lo Size FitAll G). }
split;[|intros b len A;exact(proj2(Keep b len A))].
exists prior;split;[|split;[exact Fl|]].
- exact(YhLl x en bs pl rows n bo arr tx log address builder msg fence first prior e w M Tx Ord Low Regs Before After E W T Rm).
- intros hp r Hp Ready Reg b len c k Alloc Seg.
exact(Yf2d en log b len _ hp r(proj1(Keep b len Alloc))Hp Ready Reg c k Seg).
Qed.
Lemma YhLr {F}(p x y:state 64 F)parent child bs pl rows n bo arr tx log address builder msg fence first lo:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YH child ->YNo x y child ->packet_live p x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->packet_live p y parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo.
Proof.
intros Before After Fr R Live.
pose proof R as(G0&D&B&W).
destruct(YN6 p x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo Live)as(L&Rx&Apart).
pose proof Rx as(_& (_&_&_&_&_& (hp&os&fs&ws&H&Al&Cap&_) &_) &_).
refine(YhLp p y parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L _ Apart).
refine(YxN x y hp hp bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Rx _ ltac:(intros;now rewrite G0)Before After).
constructor;[exact H|unfold Yn;now rewrite G0|exact Al|exact(conj(N.le_refl _)Cap)|now rewrite G0|now rewrite G0|exact D|exact B|].
intros a A;apply(Ygkq _ _ _ Fr R);change(w2n hp<=scratchStart)in Cap;lia.
Qed.
End Qc0T.
Module Qc0U.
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
Import QaD Qbh3 QbXh Qc0T QbXg Q8L Qbh4 Q2k Qno QA1 Qas QZ QT QU QPO Q5Z QD7 QWF QjO Qcs QbRL Qmj Qap QaG Qtb QaE QQ QJ Qab QaS QaR QN Qau.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section Handler.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@Yh2 F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Context(origin:state 64 F)(parked:word 64).
Let Good:=fun v:state 64 F=>packet_live origin v parked bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96).
Let Own:=fun v:state 64 F=>Y7 v bs tx msg fence first(YcF origin parked).
Local Lemma journal_region:YS bs pl rows n bo arr tx log builder fence first log YP.
Proof. left;left;right;right;right;left;right;split;reflexivity. Qed.
Let LowFrame:=fun x y:state 64 F=> (forall low,YaJ low(globals x) ->YaJ low(globals y)) /\ (forall b len,YcF origin parked b len ->forall a,YD b len a ->w2n a+8<=scratchStart ->memory y a=memory x a).
Theorem YhLs(s en z h last t:state 64 F)child err empty:mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YH child ->YF s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->Yj en=Yj s ->evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->Yj h=Yj z ->Ya h(strlit "err")err ->evaluate(Yf27,h)=(None,last) ->Yj t=Yj last ->Good s ->Own s ->LowFrame s t.
Proof.
intros M Gs Ls Fit Before After Low Ord Fr Act Empty Pre Run Caught Err Handler End Prior O.
destruct(Ygkr s en z h child err M Act Pre Run Caught)as(NZ&Fee).
pose proof(Ygkt head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h child M Fr Fee Gs)as Gh.
pose proof(Ygku head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s h child Fr Fee Gs Ls Before After)as Lh.
assert(Mh:mapped h).
{ change(mapped(Yj h));rewrite Caught;apply(YI _ _ _ _ Run).
change(mapped(Yj en));rewrite Pre;exact M. }
rewrite deposit_exception_shape in Handler.
destruct(YNv _ _ _ _ Handler)as(u&Restore&Tail).
destruct(Ygks h u Mh Restore)as(e&w&E&W&T).
destruct(YgNW head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address h u e w Mh Gh Lh Fit Before After Low Ord E W T)as((Gu&Pres) &High&Replay&Records&Pass).
pose proof(YI _ _ _ _ Restore Mh)as Mu.
pose proof(proj1 Fee)as Keys;pose proof(proj1(proj2 High))as K.
assert(Au:YF u child)by(unfold YF;rewrite K by(cbn;tauto);now rewrite Keys).
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord empty))by(rewrite K by(cbn;tauto);now rewrite Keys).
assert(Erru:Ya u(strlit "err")err)by(unfold Ya;rewrite(Yl4 _ Y1u eq_refl _ _ _ Restore Logic.I);exact Err).
destruct(Ygkp u last child err empty Mu Fr Au Erru Eu Tail)as(G0&Flag&Keep).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&B&_).
assert(Change:YNo u t child).
{ refine(conj(eq_trans(f_equal(@globals _ _)End)G0)(conj(eq_trans(f_equal(@memaddrs _ _)End)D) (conj(eq_trans(f_equal(@be _ _)End)B)_))).
intros a A;rewrite(f_equal(@memory _ _)End:memory t=memory last);exact(Keep a A). }
assert(Rt:Y7 h bs tx msg fence first(YcF origin parked)).
{ exact(proj1(Ygl1 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h child Fr Fee Gs)_ O). }
pose proof(proj2(YhLq origin h u e w parked bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96)Mh ltac:(lia)Ord Low journal_region Before After E W T Pass(fun b len A=>ex_intro _ _(conj Rt A)) (YhLr origin s h parked child bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96)Before After Fr Fee Prior)))as Words.
split.
- rewrite(proj1 Change),<-(proj1 Fee);exact(proj2(proj2(proj2 High))).
- intros b len A a Cell L;rewrite(Ygkq _ _ _ Fr Change a L),(Words b len A a Cell).
exact(Ygkq _ _ _ Fr Fee a L).
Qed.
Theorem YhLt(s en mid:state 64 F)child message empty:code s=Yi ->mapped en ->G en ->Live en ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YH child ->YF en child ->FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->reached finish_body s YcH en ->Ya en(strlit "kind")(n2w 2) ->Ya en(strlit "child")child ->Ya en(strlit "msg")message ->evaluate(YcH,en)=(None,mid) ->Good en ->Own en ->returned_deposit s en mid child message \/LowFrame en mid.
Proof.
intros Code Me Ge Le Fit Before After Low Ord Fr A E Path K Ch Ms Pre La O.
destruct(classic(Yl en child 160=panSem.Word(n2w 0)))as[Zero|Fail].
2:{ right;destruct(YgNY en mid child Me K Ch Fail Pre)as(e&w&E0&W&T).
destruct(YgNW head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address en mid e w Me Ge Le Fit Before After Low Ord E0 W T)as(_&High&_&_&Pass).
split;[exact(proj2(proj2(proj2 High)))|].
intros b len Alloc a Cell L.
exact(proj2(YhLq origin en mid e w parked bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96)Me ltac:(lia)Ord Low journal_region Before After E0 W T Pass(fun c k T=>ex_intro _ _(conj O T))La)b len Alloc a Cell). }
destruct(Ygl0 _ _ _ _ _ _ Path Code K Ch Ms Zero Pre)as(d&done&Site&C&M&Same& [(rv&Run&End)|(err&h&last&Run&_&Err&H&Handler&End)]).
- left;split;[exact Zero|exists d,done,rv;exact(conj Site(conj C(conj M(conj Same(conj Run End))))) ].
- right;exact(YhLs en d done h last mid child err empty Me Ge Le Fit Before After Low Ord Fr A E Same Run H Err Handler End La O).
Qed.
End Handler.
End Qc0U.
Module Qc0V.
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
Import HostMemory.
Import QuV QI5 QbmR QbjO Qbh5 Qbsc Qno Qbso Qbsy QA1 Qbh0 QbRJ Qdl Q5D QI8 Qup Qc09 Qc0L Qc0R Qc01 Qc08 Qbgz Q9a QbjE QXj QcE Qb5 Qas QZ QT Qcs Qan Qaa QaG QbD QrX QoL QQ QL9 QPW Qba Qai Qct QJ QaS QtD QN Qdu QG QdU QdZ Qad QfB Qc0U Qc0E Qc0F Qc0N Qc07 Qbkg QbZ Qbh4 QV8 QBh QaE Qab Qc0B Qc0P QbSI Qmj QaR Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhLu(s:S) (rest:list(word 64*word 64))bs tx msg fence first q:Prop:=exists p pr b len,List.In(p,pr)rest/\Y7 s bs tx msg fence first(YcF s p) /\ YcF s p b len/\YD b len q.
Definition YhLv(s z:S)parent rest bs tx msg fence first:Prop:=forall q,YhLH s parent bs tx msg fence first q ->YhLu s rest bs tx msg fence first q ->memory z q=memory s q.
Theorem YhLw(before s z head:S)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address child rec parent prev message result rest:mapped s ->YmA s parent prev ->YEE bs pl rows n bo arr tx log buf msg fence first s ->Ytb before s child rec parent prev(n2w 2)message rest -> ((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->Yh7j head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result -> ~YS8 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->Y4E s((parent,prev)::rest)bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) ->YGe s parent prev -> (exists rv,result=panSem.Return rv) /\Y0G s z parent/\YcG z parent prev/\YhLv s z parent rest bs tx msg fence first.
Proof.
intros M Bank(Joint&ev&r&p&pr&k&m&Stack&Link&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&Chain&Pk&Logs&FloorL&Rlog) (_&_&_&Fc&Rlo&Rhi&Ahead&Fp&Top&A&R&EnLink)Flow(en&mid&Path&Frame&K&Ch&Ms&Pre&Le&Ge&Failed)Fail Fit Before After LogLow Addr Tail LogPlace.
pose proof Stack as(Ev0&Cur0& (ew&Empty) &Pl);unfold YF in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&_).
pose proof EnLink as(L0&L8&_).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
destruct(Failed Fail)as(ChildPay&Gm&Protection&Records&Flag&Pres&Replay&u&last&At&Cu&Ku&Mu&U&Dispatch&End&Mark&Buffer&Initial).
assert(NoDep:~returned_deposit s en mid child message).
{ intro Dep;apply Fail;exists en,mid;refine(conj Path(conj Frame(conj K(conj Ch(conj Ms(conj Pre(conj Le(conj Ge(conj Dep _))))))))).
intro Unused;exists u,last;exact(conj At(conj(proj1 Initial)(conj(proj1(proj2 Initial))(conj Cu(conj Ku(conj Mu(conj U(conj Dispatch(conj End(conj Mark Buffer)))))))))). }
assert(Me:mapped en)by(change(mapped(Yj en));now rewrite Frame).
assert(Ae:YF en child)by(change(YF(Yj en)child);now rewrite Frame).
assert(Ee:FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord ew))by(rewrite(f_equal globals Frame:globals en=globals s);exact Empty).
pose proof(Ygs7 s bs tx msg fence first parent prev[]Chain Rlog)as Own0.
destruct(YhLt head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s parent s en mid child message ew(proj1 M)Me Ge Le Fit Before After LogLow Addr Fc Ae Ee Path K Ch Ms Pre(frozen_frame bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Before After s s en parent Frame(Tail parent prev(or_introl eq_refl))) (Ya0 s en bs tx msg fence first Frame _ Own0))as[Bad|(Grow&LowCells)];[contradiction|].
pose proof(Ygl3 s en mid child Frame Protection)as Safe.
pose proof Safe as(Keep&Keys).
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)by(intros a H L;exact(Keep a H(YOe child a Fc(or_intror L)))).
assert(St:Ya9 mid child rec).
{ split;[unfold YF;rewrite Keys by(cbn;tauto);exact A|split;[rewrite Keys by(cbn;tauto);exact R|split]].
- exists ew;rewrite Keys by(cbn;tauto);exact Empty.
- exact(Ygl5 s mid child child Safe Fc(or_introl eq_refl)Pl). }
set(builder:=BuilderKeyBuffer buf)in*.
destruct(YBX s en mid bs tx msg(YAX s en bs tx msg Frame)Replay(YRL s bs pl rows n bo arr tx log builder msg fence first Joint))as(Reads&Cells).
assert(Jm:YfD bs pl rows n bo arr tx log builder msg fence first mid).
{ pose proof(YpV mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
refine(Yg6H mid child rec bs pl rows n bo arr tx log builder msg fence first Tables(proj1(proj1(proj2 Gm)))Reads Fc Rlo Rhi St _ _).
- destruct Joint as(_&_& (e&rr&_&_& (E&_) &B)).
unfold YF in E;rewrite A in E;injection E as<-.
exact(recovery_buffer s mid child child Safe Fc(or_introl eq_refl)B).
- destruct Joint as(_& (e&rr&a&b&_&_&_& (E&_) &_&_&Links) &_).
unfold YF in E;rewrite A in E;injection E as<-.
exact(Ygl6 s mid child child Safe Fc(or_introl eq_refl)msg Cells Links). }
pose proof(Ygl6 s mid child parent Safe Fr(or_intror Above)msg Cells Parent)as Pm.
assert(Mid:mapped mid)by(exact(YI _ _ _ _ Pre ltac:(change(mapped(Yj en));rewrite Frame;exact M))).
assert(Um:mapped u)by(change(mapped(Yj u));rewrite U;exact Mid).
assert(Mem:memory u=memory mid)by exact(f_equal(@memory _ _)U).
assert(Slot:forall i,i<=232 ->Yl mid parent i=Yl s parent i).
{ intros i L;unfold Yl;apply Hi;destruct Fr as(H&EndP&_);rewrite Yq by(assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:YX7 mid parent).
{ apply(YdfF s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(YTf mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first St ltac:(lia)Placed(proj1 Jm))as Idx.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h&o&f&w&_&_&Cap&_&_&_&MF&FH&_).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite(f_equal(@globals _ _)U:globals u=globals(YfY mid parent prev)).
unfold YfY;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE,Keys by(cbn;tauto);exact Empty. }
assert(Fu:Yl u child 160<>panSem.Word(n2w 0)).
{ unfold Yl;rewrite Mem;exact Flag. }
change((exists rv,result=panSem.Return rv) /\Y0G s(Yj z)parent/\YcG(Yj z)parent prev/\YhLv s(Yj z)parent rest bs tx msg fence first);rewrite<-End.
refine(YhLd s u last result parent prev child ew bs tx msg fence first(YhLu s rest bs tx msg fence first)Um(proj1 Initial) (proj1(proj2 Initial))Ku Cu Eu At Fr Flow Dispatch _).
intros p0 x y o Eq Name Which Seen Arm Ok.
destruct Which as[(_& ->)|(Ze&_)];[|contradiction].
pose proof(eq_trans Eq U)as X.
assert(Mx:mapped x)by(change(mapped(Yj x));rewrite Eq;exact Um).
assert(MemX:memory x=memory mid)by exact(f_equal(@memory _ _)X).
assert(Ix:YeN x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Bx:Yad x parent).
{ apply(YjP mid x parent);[rewrite(f_equal(@globals _ _)X:globals x=globals(YfY mid parent prev));unfold YfY;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yl;rewrite MemX;reflexivity|].
exact(recovery_buffer s mid child parent Safe Fr(or_intror Above)Buf). }
assert(Rx:YmA x parent prev).
{ apply(YBq s x parent prev);[|exact Bank].
intros i I;unfold Yl;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Zero:Yl x parent 216=panSem.Word(n2w 0)).
{ unfold Yl;rewrite MemX;exact(eq_trans(Slot 216 ltac:(lia))(proj1 SO)). }
assert(View:(memory x,memaddrs x,be x)=(memory mid,memaddrs mid,be mid)).
{ rewrite MemX,(f_equal(@memaddrs _ _)X:memaddrs x=memaddrs mid),(f_equal(@be _ _)X:be x=be mid);reflexivity. }
destruct(YhLE bs pl rows n bo arr tx log buf msg fence first mid x y child parent prev o Jm(proj1 St)Fr Low Gap Pm Mx Name Ix Bx Rx Zero View Arm Ok)as(E0&Slots).
split;[exact E0|split].
2:{ pose proof(YgkS s u x _ _ _ _ _ _ _ Eq Initial)as Ix0.
split.
2:{ intros q Old(park&pr0&b&len&InRest&Own&Alloc&Cell).
destruct(YhLt head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s park s en mid child message ew(proj1 M)Me Ge Le Fit Before After LogLow Addr Fc Ae Ee Path K Ch Ms Pre(frozen_frame bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Before After s s en park Frame(Tail park pr0(or_intror InRest))) (Ya0 s en bs tx msg fence first Frame _ Own))as[Bad|(_&Cells0)];[contradiction|].
rewrite(YhLi bs pl rows n bo arr tx log buf msg fence first mid x y child parent prev o Jm(proj1 St)Fr Low Gap Pm Mx Name Ix Bx Rx Zero View Arm Ok _((proj1(proj2(proj2(proj2 Ix0))))_ Own)b len q Alloc Cell).
rewrite MemX,(Cells0 b len Alloc q Cell(YhLJ s parent bs tx msg fence first q Old)).
now rewrite(f_equal memory Frame:memory en=memory s). }
assert(GrowX:forall low,YaJ low(globals s) ->YaJ low(globals x)).
{ intros low Bound;rewrite(f_equal globals Frame:globals en=globals s)in Grow.
destruct(Grow low Bound)as(h&H&B);exists h;split;[|exact B].
rewrite(f_equal globals X:globals x=globals(YfY mid parent prev)).
unfold YfY;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;exact H. }
assert(Dx:memaddrs x=memaddrs s)by exact(eq_trans(f_equal(@memaddrs _ _)X) (eq_trans(proj1(evaluate_invariants _ _ _ _ Pre))(f_equal(@memaddrs _ _)Frame))).
assert(KeepLow:forall b len,Qmi.YeY s parent b len ->forall a,Qau.YD b len a ->QwM.YeP s parent a ->memory x a=memory s a).
{ intros b len Rel a C W;rewrite MemX,(LowCells b len(or_introl Rel)a C).
- now rewrite(f_equal memory Frame:memory en=memory s).
- destruct(YJt s parent prev b len a(YfC _ _ _ Pk)Rel C)as(h&_&Bound&Cap).
change(w2n h<=scratchStart)in Cap;lia. }
destruct(YgqA s x bs tx msg fence first parent prev Fr Dx GrowX(proj1(proj2(proj2(proj2 Ix0))))Chain Pk Rlog ltac:(intros a H;rewrite MemX;apply Hi;lia)KeepLow)as(Cx&Px&_).
refine(YhLg bs pl rows n bo arr tx log buf msg fence first mid x y child parent prev o Jm(proj1 St)Fr Low Gap Pm Mx Name Ix Bx Rx Zero View Arm Ok Cx _ Px).
refine(YhLQ s x parent prev _ LogPlace);intros i I;unfold Yl;rewrite MemX;apply Slot;lia. }
refine(YbJv s mid y parent _ Slots).
intros i I;apply Slot;lia.
Qed.
Theorem YhLx input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@Yh2 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->Yaj bs tx ->YcA bs tx msg fence first s child ->Yl s child 112=panSem.Word message ->Yv8 s child rec ->YEE bs pl rows n bo arr tx log buf msg fence first s ->Ytb before s child rec parent prev(n2w 2)message rest ->YS8 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result ->YmA s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence -> ((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->YGe s parent prev -> (exists rv,result=panSem.Return rv) /\Y0G s z parent/\YcG z parent prev/\YhLv s z parent rest bs tx msg fence first.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg Exclusion Parked Return Normal Bank Pl Bo Flow LogPlace.
destruct(Yh7y input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg Exclusion Parked Return Normal)as(mid&u&last&ChildPay&_&LowCells&Domain&Grow&Gm&Lm& (St&Bm&Links&Reads) &Zero&Mid&Records&Replay&High&Keys&At&Cu&Ku&Mu&U&Dispatch&End&Mark&Buffer&Initial).
destruct Parked as(Joint&ev&r&p&pr&tag&m&Stack&Link&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&Chain&Pk&Logs&FloorL&Rlog).
destruct Return as(_&_&_&Fc&Rlo&Rhi&Ahead&Fp&Top&A&R&EnLink).
pose proof Stack as(Ev0&Cur0& (ew&Empty) &Stack0);unfold YF in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&_).
pose proof EnLink as(L0&L8&_).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)by(intros a H L;exact(High a ltac:(lia)(YOe child a Fc(or_intror L)))).
set(builder:=BuilderKeyBuffer buf)in*.
pose proof(YpV mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
pose proof(Yg6H mid child rec bs pl rows n bo arr tx log builder msg fence first Tables(proj1(proj1(proj2 Gm)))Reads Fc Rlo Rhi St Bm Links)as Jm.
assert(Um:mapped u)by(change(mapped(Yj u));rewrite U;exact Mid).
assert(Mem:memory u=memory mid)by exact(f_equal(@memory _ _)U).
assert(Slot:forall i,i<=232 ->Yl mid parent i=Yl s parent i).
{ intros i L;unfold Yl;apply Hi;destruct Fr as(H&EndP&_);rewrite Yq by(assert(DimBound:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:YX7 mid parent).
{ apply(YdfF s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(YTf mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first St ltac:(lia)Placed(proj1 Jm))as Idx.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h&o&f&w&_&_&Cap&_&_&_&MF&FH&_).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite(f_equal(@globals _ _)U:globals u=globals(YfY mid parent prev)).
unfold YfY;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE,Keys by(cbn;tauto);exact Empty. }
assert(Fu:Yl u child 160=panSem.Word(n2w 0)).
{ unfold Yl;rewrite Mem;exact Zero. }
change((exists rv,result=panSem.Return rv) /\Y0G s(Yj z)parent/\YcG(Yj z)parent prev/\YhLv s(Yj z)parent rest bs tx msg fence first);rewrite<-End.
refine(YhLd s u last result parent prev child ew bs tx msg fence first(YhLu s rest bs tx msg fence first)Um(proj1 Initial) (proj1(proj2 Initial))Ku Cu Eu At Fr Flow Dispatch _).
intros p0 x y o Eq Name Which Seen Arm Ok.
destruct Which as[(Ne&_)|(_& ->)];[contradiction|].
pose proof(eq_trans Eq U)as X.
assert(Mx:mapped x)by(change(mapped(Yj x));rewrite Eq;exact Um).
assert(MemX:memory x=memory mid)by exact(f_equal(@memory _ _)X).
assert(Ix:YeN x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Rx:YmA x parent prev).
{ apply(YBq s x parent prev);[|exact Bank].
intros i I;unfold Yl;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Dom:memaddrs x=memaddrs mid)by exact(f_equal(@memaddrs _ _)X).
assert(Byte:be x=be mid)by exact(f_equal(@be _ _)X).
assert(Names:forall name,List.In name(Yag true::Yjt) ->FLOOKUP(globals x)name=FLOOKUP(globals mid)name).
{ intros name InK;rewrite(f_equal(@globals _ _)X:globals x=globals(YfY mid parent prev)).
unfold YfY;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yjt,Ynv in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gx:G x).
{ eapply YwU;[exact Mid|exact Dom|exact Byte|intros;apply Names;now right|apply Names;now left|intros;now rewrite MemX|exact Gm]. }
pose proof(YgkS s u x _ _ _ _ _ _ _ Eq Initial)as Ix0.
assert(GrowX:forall low,YaJ low(globals s) ->YaJ low(globals x)).
{ intros low Bound;destruct(Grow low Bound)as(h&H&B);exists h;rewrite Names by(right;now left);auto. }
destruct(YgqA s x bs tx msg fence first parent prev Fr(eq_trans Dom Domain)GrowX(proj1(proj2(proj2(proj2 Ix0))))Chain Pk Rlog ltac:(intros a H;rewrite MemX;apply Hi;lia)ltac:(intros b len Rel a C W;rewrite MemX;destruct Chain as(owns&Rt&Seg);destruct(Seg parent prev(or_introl eq_refl)b len Rel)as(O&Lb);exact(LowCells owns Rt b len O Lb a C)))as(Cx&Px&Lx).
pose proof Tables as(h&os&fs&ws&_&_&_&_&_&FM&_).
destruct(YfzT x bs pl rows n bo arr tx log builder msg fence first parent prev Fr Px FM ltac:(lia)Lx)as(Own&Fl).
assert(Lx0:YGe x parent prev).
{ refine(YhLQ s x parent prev _ LogPlace);intros i I;unfold Yl;rewrite MemX;apply Slot;lia. }
destruct(YhLe head x y child parent prev o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Mx Fr Low Gap Above Name Ix Rx Pl Bo Gx Cx Px Own Fl Arm Ok Lx0)as(E0&Slots&PacketY&KeepY).
split;[exact E0|split;[refine(YbJv s x y parent _ Slots)|split;[exact PacketY|]]].
2:{ intros q Old _.
refine(YhLK s x y parent bs tx msg fence first(proj1(proj2(proj2(proj2 Ix0))))_ _ KeepY q Old).
- refine(Y54 s x child parent prev _ Fr Ahead Pk).
intros a Bound;rewrite MemX;apply Hi;[destruct Fc as(Pf&_);lia|exact Bound].
- intros a(owns&b&len&Rt&O&H&C&_);rewrite MemX;exact(LowCells owns Rt b len O H a C). }
intros i I;unfold Yl;rewrite MemX;apply Slot;lia.
Qed.
Theorem YhLy input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@Yh2 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->Yaj bs tx ->Yb4 start before ->Yk4 before s ->Ygc before s tx msg ->Ycb before s bs tx msg fence first ->YcA bs tx msg fence first before child ->Yl before child 112=panSem.Word message ->YEE bs pl rows n bo arr tx log buf msg fence first s ->Ytb before s child rec parent prev(n2w 2)message rest ->YS8 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result ->YmA s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence -> ((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->YGe s parent prev -> (exists rv,result=panSem.Return rv) /\Y0G s z parent/\YcG z parent prev/\YhLv s z parent rest bs tx msg fence first.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass Loc Msg Parked Return Normal Room Pl Bo Flow LogPlace.
pose proof Return as((Ev&Cur&_) &_&_&Fr&_).
destruct Bank as(e&r&tail&root&stack& ((A&C&_) &Ex&_) &_).
unfold YF in A;rewrite Ev in A;injection A as<-.
rewrite Cur in C;injection C as<-.
destruct Protection as(High&Keys&_).
assert(WordKeep:forall i,i<=232 ->Yl s child i=Yl before child i).
{ intros i Small;unfold Yl;apply High.
destruct Fr as(Lo&Hi&_);change(w2n Yy)with scratchStart.
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yq by lia;lia. }
assert(LocS:YcA bs tx msg fence first s child).
{ refine(Yghw bs tx msg fence first before s child _ _(WordKeep 112 ltac:(lia))Loc).
- intros owns R;exists owns;exact(conj(Pass owns R)(fun _ _ I=>I)).
- split;[exact(proj1 Calls)|intros a Bound;apply High].
change(w2n Yy)with scratchStart;pose proof(proj1 Fr);lia. }
refine(YhLx input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order LocS(eq_trans(WordKeep 112 ltac:(lia))Msg)_ Parked Return Normal Room Pl Bo Flow LogPlace).
destruct Ex as(b&cap&top&B&K&T&H).
exists b,cap,top;rewrite !WordKeep by lia;rewrite Keys by(cbn;tauto);auto.
Qed.
Theorem YhLz input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest kind:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@Yh2 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->Yaj bs tx ->Yb4 start before ->Yk4 before s ->Ygc before s tx msg ->Ycb before s bs tx msg fence first -> (kind=n2w 2 ->YcA bs tx msg fence first before child/\Yl before child 112=panSem.Word message) ->YEE bs pl rows n bo arr tx log buf msg fence first s ->Ytb before s child rec parent prev kind message rest ->mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->evaluate(finish_body,s)=(Some result,z) ->YmA s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence -> ((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->YCK bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start before ->Y4E s((parent,prev)::rest)bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) -> (exists rv,result=panSem.Return rv) /\Y0G s z parent/\YcG z parent prev/\YhLv s z parent rest bs tx msg fence first.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass Loc Parked Return M Gs Ls Fit Low Addr Run Room Pl Bo Flow Boundary Tail.
destruct(classic(kind=n2w 2))as[->|Other].
2:{ enough(H:(exists rv,result=panSem.Return rv) /\Y0G s z parent/\YcG z parent prev/\YhLI s z parent bs tx msg fence first).
{ destruct H as(Rv&Sl&Pk&W);split;[exact Rv|split;[exact Sl|split;[exact Pk|]]].
intros q Old _;exact(W q Old). }
refine(YhLk bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start head before s z child rec parent prev kind message rest result cell dir floor packet stop Boundary Return Protection Before After M Gs _ Other Pl Bo Run Flow).
destruct Parked as(J&e&r&p&pr&tag&m&Stack&Link&Fields).
pose proof Return as(_&_&_&_&_&_&_&_&_&A&R&EnLink).
pose proof Stack as(Ev&Cur&_);unfold YF in Ev,A;rewrite A in Ev;injection Ev as<-.
rewrite R in Cur;injection Cur as<-.
pose proof Link as(_&_&P16&_);rewrite(proj1(proj2(proj2 EnLink)))in P16;injection P16 as<-.
split;[exact J|exists child,rec,p,pr,kind,m;exact(conj Stack(conj Link(conj Other Fields)))]. }
assert(LogPlace:YGe s parent prev).
{ pose proof(proj1(proj1(proj1 Boundary)))as(_&All).
pose proof Return as(Chain&_&_&_&_&_&_&Fr&_).
destruct(All child rec _ Chain)as(_& (l&Place&Slot) &_).
refine(YhLQ before s parent prev _(ex_intro _ l(conj Slot Place))).
intros i J;unfold Yl;apply(proj1 Protection).
destruct Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
change(w2n Yy)with scratchStart.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(classic(YS8 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result))as[Normal|Fail].
- destruct(Loc eq_refl)as(Target&Msg).
exact(YhLy input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass Target Msg Parked Return Normal Room Pl Bo Flow LogPlace).
- pose proof Return as(Chain&_&_&_&Lo&_).
destruct(Yh7I start before s child rec _ Bank Chain Lo Protection)as(Cs&Geo).
refine(YhLw before s z head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address child rec parent prev message result rest M Room Parked Return Flow _ Fail Fit Before After Low Addr Tail LogPlace).
exact(Yh7k head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address before s z child rec parent prev message result rest M Gs Ls Fit Before After Low Addr Parked Return Flow Run Cs Geo).
Qed.
End Qc0V.
Module Qc0W.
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
Import Qoa QaD Qbw9 Qb55 Qno QbSK QmB QbRN QbSI QA1 QbgI Qbkg Qup QXj QcE Qas QfD Qmj Qlx QbJ QaG QaE QoL QQ Qhb Qab Qey QN Qa2 Qs7 Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section Entry.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Theorem YhM0(pre x ep en:S)child rec parent prev kind message rest:mapped x ->G x ->G en ->Yh2 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->Yj x=Yj pre ->clock x<=clock pre ->Ygn start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre ->Yb4 start pre ->YfD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock pre) ->Yfn bs tx msg fence first pre ->evaluate(epilogue_call,x)=(None,ep) ->eval ep Yl5=Some(ValWord(n2w 0)) ->Yj en=Yj ep ->Ytb pre en child rec parent prev kind message rest ->Y4E en((parent,prev)::rest)bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Proof.
intros M Gx Gen Lx Fit Before After Low Addr X Cut Sep Buffer Joint Ready Epi Test Same Target.
destruct(Yf23 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x ep M Gx Lx Fit Before After Low Addr Epi)as((Ge&Pres) &High&Replay&Words&Pass).
pose proof(YpL x ep en High(Ynq ep en Same))as Hentry.
destruct(Yox bs tx msg fence first pre x X Ready)as(_&_&Fields&_).
pose proof(YtZ start pre x X Cut Buffer)as Bank.
destruct(YB0 start start pre x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)X Bank Sep)as(Head&_&All).
destruct Target as((Act&Cur&Chain) &_&_&_&Floor&Gap&Above&Fp&_).
assert(Ch:YaC x child rec((parent,prev)::rest)).
{ unfold YaC;rewrite(f_equal globals X:globals x=globals pre).
exact(conj Act(conj Cur(Yhj pre x _ _ _(f_equal memory X)Chain))). }
destruct Head as(((c&r&frames&root&stack& ((Ec&Rc&_) &_) &N&Sp&_) &Per) &ReservedFrames).
pose proof Ch as(Ach&Rch&Sch).
unfold YF in Ec,Ach;rewrite Ach in Ec;injection Ec as<-;rewrite Rch in Rc;injection Rc as<-.
pose proof(YmQ _ _ _ _ Sp _(proj2(proj2 Ch)))as Eq;injection Eq as Eq;subst frames.
destruct(Per child rec _ Ch)as((l&_& (_&Tl&_) &_) &_).
intros p pr I.
destruct(YhEP p pr rec _ I)as(childrec&Id).
destruct(Fields childrec p(ex_intro _ child(ex_intro _ rec(ex_intro _((parent,prev)::rest) (conj Ch Id)))))as((_&_&Logx) &_).
pose proof(All child rec _ Ch p pr I)as Live.
pose proof(YesH x ep en log Same Pass)as PassEnd.
assert(Single:Ycx x bs tx msg fence first[(p,pr)]).
{ destruct(ReservedFrames child rec _ Ch)as(owns&Rt&R);exists owns;split;[exact Rt|].
intros q h[Eq0|[]];injection Eq0 as<- <-;exact(R p pr(or_intror I)). }
pose proof(Ygs7 x bs tx msg fence first p pr[]Single Logx)as Own.
destruct(Ymh _ _ _ _ _ N p pr I)as(AboveP&Fr).
assert(Hi:Yp3 x en child).
{ intros a H;apply(proj1 Hentry);change(w2n Yy)with scratchStart;lia. }
pose proof(Y54 x en child p pr Hi Fr AboveP(Tl p pr I))as Back.
assert(Reg:YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first log YP).
{ left;left;right;right;right;left;right;split;reflexivity. }
refine(Yg6N x ep en p bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)M ltac:(lia)Addr Low Reg Before After Epi Same PassEnd _ Live).
intros b len Alloc;pose proof(Back b len Alloc)as Old.
split;[exact Old|exists(YcF x p);auto].
Qed.
End Entry.
End Qc0W.
Module Qc0X.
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
Import Qb55 Qb9S Qno QbSK QmB QbRN QA1 QbgI Qup QXj QcE Qas Qdz QfD Qmj QfB QbJ QaG Qyg QaE QoL QQ Qhb Qab Qmi QN Qa2 Qae Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import alignment.
Local Opaque evaluate Yi.
Section Entry.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Theorem YhM1(pre x ep en:S)child rec parent prev kind message rest:mapped x ->G x ->G en ->Yh2 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->Yj x=Yj pre ->clock x<=clock pre ->Ygn start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre ->Yb4 start pre ->YfD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock pre) ->Yfn bs tx msg fence first pre ->evaluate(epilogue_call,x)=(None,ep) ->eval ep Yl5=Some(ValWord(n2w 0)) ->Yj en=Yj ep ->Ytb pre en child rec parent prev kind message rest ->YzI en((parent,prev)::rest).
Proof.
intros M Gx Gen Lx Fit Before After Low Addr X Cut Sep Buffer Joint Ready Epi Test Same Target.
destruct(Yf23 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x ep M Gx Lx Fit Before After Low Addr Epi)as((Ge&Pres) &High&Replay&Words&Pass).
pose proof(YpL x ep en High(Ynq ep en Same))as Hentry.
destruct(Yox bs tx msg fence first pre x X Ready)as(_&_&Fields&_).
pose proof(YtZ start pre x X Cut Buffer)as Bank.
destruct(YB0 start start pre x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)X Bank Sep)as(Head&_&All).
destruct Target as((Act&Cur&Chain) &_&_&_&Floor&Gap&Above&Fp&_).
assert(Ch:YaC x child rec((parent,prev)::rest)).
{ unfold YaC;rewrite(f_equal globals X:globals x=globals pre).
exact(conj Act(conj Cur(Yhj pre x _ _ _(f_equal memory X)Chain))). }
destruct Head as(((c&r&frames&root&stack& ((Ec&Rc&_) &_) &N&Sp&_) &Per) &ReservedFrames).
pose proof Ch as(Ach&Rch&Sch).
unfold YF in Ec,Ach;rewrite Ach in Ec;injection Ec as<-;rewrite Rch in Rc;injection Rc as<-.
pose proof(YmQ _ _ _ _ Sp _(proj2(proj2 Ch)))as Eq;injection Eq as Eq;subst frames.
destruct(Per child rec _ Ch)as((l&_& (_&Tl&_) &_) &_).
destruct(ReservedFrames child rec _ Ch)as(owns&Rt&R).
pose proof Rt as(h&os&fs&ws&Ph&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct Hentry as(H&_&D&Grow).
refine(Yf97 x en root stack child rec _ h N Tl Ph D Grow _ _).
- intros a A;apply H;change(w2n Yy)with scratchStart;lia.
- intros p pr b len I Rel.
destruct(R p pr(or_intror I)b len Rel)as(O&_).
pose proof(All child rec _ Ch p pr I)as Live.
pose proof Live as(prior&Rm&Fl&Clear).
assert(Old:YcF x p b len)by(now left).
destruct(Bounds b len O)as(Lo&Size&Fit0).
pose proof(packet_journal x p bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)b len Live Old)as Apart.
pose proof(Yf2b x bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first prior owns b len(YgF prior)Rm Rt O Apart(fun _ T=>T) (fun top q P Ready0 Q d m S0=>Clear top q P Ready0 Q b len d m Old S0))as Group.
assert(FitAll:forall u,Yn x u ->w2n b+len<=w2n u).
{ intros u Hu;unfold Yn in Ph,Hu;rewrite Ph in Hu;injection Hu as<-;exact Fit0. }
exact(proj2(YesH x ep en log Same Pass b len _ Lo Size FitAll Group)).
Qed.
End Entry.
End Qc0X.
Module Qc0Y.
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
Import Qoa Qbw9 QbSK QmB QbSI QA1 QbgI Qbkg Qup QXj Qas Qmj QaG Qab Qey QN Qa2 Qs7 Qad Qaa Qc0V Qc04 QbwB Qc0B QfB Qmi QZ Qap.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QkM QbZ.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhM2 {F}(s t:state 64 F)ev parent previous:Yp3 s t ev ->YH parent ->w2n ev+280<=w2n previous ->YcG s parent previous ->forall b len,YeY t parent b len ->YeY s parent b len.
Proof.
intros Hi(_&Roof&_)Gap(tab&k&n&o&cap&size&stride&Tab&_& (A&B&C&D&E) & (l&data&count&max&L&_&_&Room&_) &Lower&Above&_)b len Alloc.
specialize(Above l L).
change(w2n parent+280<=2965299200)in Roof.
assert(High:forall p i,w2n previous<=w2n p ->w2n p+i<=w2n parent+280 ->Yl t p i=Yl s p i).
{ intros p i H Bound;unfold Yl;apply Hi;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
apply(YDb s t parent tab b len Tab);[apply(High parent 136);lia| |exact Alloc].
intros i Ii;apply(High tab i);destruct Ii as[<-|[<-|[<-|[<-|[]]]]];lia.
Qed.
Lemma YhM3(start x en z:S)child rec parent prev kind message rest bs pl rows n bo arr tx log buf address msg fence first lo:Ygn start bs pl rows n bo arr tx log buf address msg fence first lo x ->Yfn bs tx msg fence first x ->Ytb x en child rec parent prev kind message rest ->Yk4 x en ->Ycb x en bs tx msg fence first ->Ys7 x ->YhLv en z parent rest bs tx msg fence first ->forall p pr,List.In(p,pr)rest ->YhL4 en z p.
Proof.
intros(Head&_)Ready Target Hentry Pass.
destruct(Yox bs tx msg fence first x x eq_refl Ready)as(_&_&Fields&_).
pose proof(proj1 Target)as Ch.
destruct Target as(_&_&_&_&Floor&Gap&Above&Fp&_).
destruct Head as(((c&r&frames&root&stack& ((Ec&Rc&_) &_) &N&Sp&_) &Per) &ReservedFrames).
pose proof Ch as(Ach&Rch&Sch).
unfold YF in Ec,Ach;rewrite Ach in Ec;injection Ec as<-;rewrite Rch in Rc;injection Rc as<-.
pose proof(YmQ _ _ _ _ Sp _(proj2(proj2 Ch)))as Eq;injection Eq as Eq;subst frames.
destruct(Per child rec _ Ch)as((l&_& (_&Tl&_) &_) &_).
intros Order Kept p pr InRest b len Rel q Cell.
assert(I:List.In(p,pr)((parent,prev)::rest))by now right.
destruct(YhEP p pr rec _ I)as(childrec&Id).
destruct(Fields childrec p(ex_intro _ child(ex_intro _ rec(ex_intro _((parent,prev)::rest) (conj Ch Id)))))as((_&_&Logx) &_).
assert(Single:Ycx x bs tx msg fence first[(p,pr)]).
{ destruct(ReservedFrames child rec _ Ch)as(owns&Rt&R);exists owns;split;[exact Rt|].
intros other h[Eq0|[]];injection Eq0 as<- <-;exact(R p pr(or_intror I)). }
pose proof(Ygs7 x bs tx msg fence first p pr[]Single Logx)as Own.
destruct(Ymh _ _ _ _ _ N p pr I)as(AboveP&Fr).
assert(Hi:Yp3 x en child).
{ intros a H;apply(proj1 Hentry);change(w2n Yy)with scratchStart;lia. }
pose proof(Y54 x en child p pr Hi Fr AboveP(Tl p pr I))as Back.
pose proof(Yen en bs tx msg fence first _ _ Back(Pass _ Own))as Re.
assert(Alloc:YcF en p b len)by now left.
apply Kept.
- exists(YcF en p),b,len;split;[exact Re|split;[exact Alloc|split]].
+destruct Single as(o&Rt&R).
exact(proj2(R p pr(or_introl eq_refl)b len(YhM2 x en child p pr Hi Fr AboveP(Tl p pr I)b len Rel))).
+split;[exact Cell|].
intros d k ParentAlloc.
exact(proj2(proj1(proj1(Order child rec _ Ch)))d k(Y54 x en child parent prev Hi Fp Above(Tl parent prev(or_introl eq_refl))d k ParentAlloc)p pr InRest b len(Back b len Alloc)).
- exists p,pr,b,len;exact(conj InRest(conj Re(conj Alloc Cell))).
Qed.
End Qc0Y.
Module Qc0Z.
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
Import HostMemory.
Import asm.
Import extra.
Import QI5 QbmR QbcD QbkG Qbt2 Qbt3 Qno QA1 QbgI Qup Qc00 Qc05 Qc0V QT Qan Qcm FrameIterationWork Qa3 QaE QaP QQ Qba Qac Qai QJ QY QN QG QdZ.
Import QbwB Qc0W QaI Qdl QZ Qc0X Qc0Y.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YhM4 input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address post j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@Yh2 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YR(dec_clock pre) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->Yaj bs tx ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->G pre ->Live pre ->YCK bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start pre ->Yfn bs tx msg fence first pre ->w2n msg+176<=scratchStart ->Ys7 pre ->evaluate(YR,dec_clock pre)=(None,post) ->Yam Yap post=true ->YbS(dec_clock pre)post j ->YhKz pre post.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Fit Low Addr Pl Bo Gp Lp Boundary Ready Small Ord Iter On Clean.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Path))as Mp.
pose proof(Yh83 input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Fit Low Addr Pl Bo Gp Lp Boundary Ready)as Credit.
pose proof Boundary as(Sep&Bank&Joint).
refine(YhL6 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address pre post j Mp Gp Lp Fit Small Before After Low Addr Bank(proj1 Sep)Ord Credit Iter On Clean _).
intros mid ep en z result child rec parent prev kind message rest Site X Epi Test At Same Visit M Gen Protection Return Run Flow.
destruct(Yh82 bs pl rows n bo arr tx log buf address msg fence first start head pre mid ep en cell dir floor packet stop child rec parent prev kind message rest Mp(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre(dec_clock pre)eq_refl Gp)Lp Fit Before After Low Addr Pl Bo Sep Bank Joint(fun r p E=>proj1(proj1(proj2(proj2 Ready))r p E))Site X Epi Same Test Return)as(Room&Entry&Pass&Le).
pose proof(Yas _ _ _ _ Site)as C;change(clock mid<=clock pre-1)in C.
pose proof(YhM0 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address pre mid ep en child rec parent prev kind message rest(path_mapped _ _ _ _ Mp Site) (Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre mid X Gp)Gen(YzM bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre mid X Lp)Fit Before After Low Addr X ltac:(lia)Sep Bank Joint Ready Epi Test Same Return)as Tail.
pose proof(YhM1 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address pre mid ep en child rec parent prev kind message rest(path_mapped _ _ _ _ Mp Site) (Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre mid X Gp)Gen(YzM bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre mid X Lp)Fit Before After Low Addr X ltac:(lia)Sep Bank Joint Ready Epi Test Same Return)as Packets.
pose proof(YgrO bs pl rows n bo arr tx log buf msg fence first address(w2n packet+96)mid ep(path_mapped _ _ _ _ Mp Site) (YzM bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre mid X Lp)Before After Low Addr Epi)as Restore.
pose proof(YhC pre mid en tx msg(YgX pre mid tx msg X) (YhC mid ep en tx msg Restore(YgX ep en tx msg Same)))as Calls.
refine(conj Room(conj Entry _)).
assert(Loc:kind=n2w 2 ->YcA bs tx msg fence first pre child/\Yl pre child 112=panSem.Word message).
{ intros Eq;subst kind;destruct Return as(Chain&Link&_).
split;[exact(proj1 Ready child(proj1 Chain))|].
apply NNPP;intro Bad;apply(YgXW pre(proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto. }
destruct(YhLz input ctxt s0 k lower sys head pre en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest kind D Map Base Sys(reached_trans _ _ _ _ _ _ Path(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit)))Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass Loc Entry Return M Gen Le Fit Low Addr Run Room Pl Bo Flow Boundary Tail)as(Rv&Sl&Pk&Keep).
refine(conj Rv(conj Sl(conj Pk(conj Packets _)))).
exact(YhM3 start pre en z child rec parent prev kind message rest bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Sep Ready Return Protection Pass Ord Keep).
Qed.
End Qc0Z.
Module Qc0a.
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
Import QuV QZV QbsY QbYQ Qno QA1 Qup Qc02 Qbgz QXj QcE QZ Qgl Qcs Qaa Qcm FrameIterationWork Qa3 QbJ QaE QaP QQ QCW QBh Qai Qb4 Qct Qab QN QG Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhM5(x y:S):Prop:=forall child rec p r tail,YaC x child rec((p,r)::tail) ->Ya9 y p r/\ Yv8 y p r/\YvQ y p r tail/\ exists l,YEY y p r l/\Yl y p 88=panSem.Word l.
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(Yh2 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Theorem YhM6(x y:S)lower j:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock x ->mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n msg+176<=scratchStart ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->Yb4 start x ->Yv2 start x ->YhM5 x y ->Yh75 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->YbS(dec_clock x)y j ->Yv2 start y.
Proof.
intros Mstart Base U0 P0 Time M Gx Lx Fit Small Before After Low Addr Bank Full Next Credit Run On Clean.
destruct(continuing_cleanup(dec_clock x)y j M Run On Clean)as(mid&fin&ep&en&z&Hit&Eq&Done&Body&Go&Out&Epi&Test&A&Arm&Same&At&Result).
change(Yj mid=Yj x)in Eq.
assert(Mid:mapped mid)by(change(mapped(Yj mid));now rewrite Eq).
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Eq Gx)as Gm.
pose proof(YzM bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x mid Eq Lx)as Lm.
destruct(Yf23 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address mid ep Mid Gm Lm Fit Before After Low Addr Epi)as((Ge&_) &Prot&_).
pose proof(YpL x mid en(Ynq x mid Eq) (YpL mid ep en Prot(Ynq ep en Same)))as Protection.
destruct(Y0N start x ep en Bank Test Same Protection)as(child&rec&p&r&kind&m&tail&Parent).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Same;exact(YI _ _ _ _ Epi Mid)).
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(End:Yj y=Yj fin)by(rewrite Out;reflexivity).
assert(Return:forall result,evaluate(Qcs.finish_body,en)=(Some result,z) -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) -> (Yj y=Yj z \/exists h u,Yj h=Yj z/\ evaluate(Yyh,h)=(None,u) /\Yj y=Yj u) ->Yv2 start y).
{ intros res Call Flow Suffix.
pose proof(Credit mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)as(Exit&_).
pose proof Parent as(Chain&_&_&_&Lo&ChildGap&Above&Fr&Gap&_).
destruct(Next child rec p r tail Chain)as(St&Ex&Pk&Slot).
assert(Placed:Ycs y)by(exists p,r;refine(conj Fr(conj _(conj Gap St)));lia).
destruct(YgkT en z y p r bs tx msg fence first Small(YI _ _ _ _ Call Me)Placed Suffix Exit)as((_&Obs&_) &_).
refine(YhL2 start x y lower child rec p r tail Mstart Base U0 P0 Time _ Full Chain _ St Ex Pk Slot).
- pose proof(evaluate_clock _ _ _ _ Run)as Ct;change(clock y<=clock x-1)in Ct;lia.
- intros a H;rewrite Obs by exact H;apply(proj1 Protection);change(w2n Yy)with scratchStart.
destruct H as([(off&Sm& ->)|Hi] &_);[rewrite Yq by(pose proof(w2n_lt p);lia)|];lia. }
destruct Result as[(rv&Call&Back)|(exn&Call&h&u&H&Catch&U)].
- exact(Return _ Call(or_introl(ex_intro _ rv eq_refl)) (or_introl(eq_trans End Back))).
- refine(Return _ Call(or_intror(ex_intro _ exn eq_refl))_).
right;exists h,u;exact(conj H(conj Catch(eq_trans End U))).
Qed.
End Cleanup.
End Qc0a.
Module Qc0b.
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
Import QbsN QbYQ Qno QA1 Qup Qbgz QXj QcE Qgl Qcs Qlx Qcm FrameIterationWork Qa3 QaE QaP QQ Qbu QJ Qab QN.
Import QfD QbmR Qbxn Qbxm QbsY QbwB QbgI Q6B Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qc00 Qc0a Qa2.
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(Yh2 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Theorem YhM7(x y:S)hp j:mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n msg+176<=scratchStart ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->Yb4 start x ->Yw9 start x bs tx msg fence first ->YhKz x y ->Yfn bs tx msg fence first x ->Ys7 x ->Yn x hp ->Yh75 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->YbS(dec_clock x)y j -> (forall mid ep en z result child rec p r kind m tail,reached YR(dec_clock x)Ybo mid ->Yj mid=Yj x ->evaluate(epilogue_call,mid)=(None,ep) ->eval ep Yl5=Some(ValWord(n2w 0)) ->reached Ybo mid Ygx ep ->Yj en=Yj ep ->reached Ygx ep Qcs.finish_body en ->mapped en ->G en ->Yk4 x en ->Ytb x en child rec p r kind m tail ->evaluate(Qcs.finish_body,en)=(Some result,z) -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->return_view z p r ->YhHT x z p hp) ->YhM5 x y.
Proof.
intros M Gx Lx Fit Small Before After Low Addr Bank Full Next Read Old Heap Credit Run On Clean Site.
destruct(continuing_cleanup(dec_clock x)y j M Run On Clean)as(mid&fin&ep&en&z&Hit&Eq&Done&Body&Go&Out&Epi&Test&A&Arm&Same&At&Result).
change(Yj mid=Yj x)in Eq.
assert(Mid:mapped mid)by(change(mapped(Yj mid));now rewrite Eq).
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Eq Gx)as Gm.
pose proof(YzM bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x mid Eq Lx)as Lm.
destruct(Yf23 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address mid ep Mid Gm Lm Fit Before After Low Addr Epi)as((Ge&_) &Prot&_).
pose proof(YpL x mid en(Ynq x mid Eq) (YpL mid ep en Prot(Ynq ep en Same)))as Protection.
destruct(Y0N start x ep en Bank Test Same Protection)as(child&rec&p&r&kind&m&tail&Parent).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Same;exact(YI _ _ _ _ Epi Mid)).
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(End:Yj y=Yj fin)by(rewrite Out;reflexivity).
assert(Return:forall result,evaluate(Qcs.finish_body,en)=(Some result,z) -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) -> (Yj y=Yj z \/exists h u,Yj h=Yj z/\ evaluate(Yyh,h)=(None,u) /\Yj y=Yj u) ->YhM5 x y).
{ intros res Call Flow Suffix.
pose proof(Credit mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)as(Exit&_).
intros c b e q others Current.
pose proof(proj1 Parent)as(C1&R1&Sp).
pose proof Current as(C2&R2&Sp2).
rewrite C1 in C2;injection C2 as<-;rewrite R1 in R2;injection R2 as<-.
pose proof(YmQ _ _ _ _ Sp _ Sp2)as EqSp;injection EqSp as<- <- <-.
destruct(Next child rec p r tail(proj1 Parent))as(St&Ex&_&_&Slot).
refine(conj St(conj Ex(conj _ Slot))).
exact(YhL0 start x en z y child rec p r tail bs tx msg fence first hp Full Next(proj1 Parent)Protection Read Old Heap Small(YI _ _ _ _ Call Me)Suffix Exit(Site mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)). }
destruct Result as[(rv&Call&Back)|(exn&Call&h&u&H&Catch&U)].
- exact(Return _ Call(or_introl(ex_intro _ rv eq_refl)) (or_introl(eq_trans End Back))).
- refine(Return _ Call(or_intror(ex_intro _ exn eq_refl))_).
right;exists h,u;exact(conj H(conj Catch(eq_trans End U))).
Qed.
End Cleanup.
End Qc0b.
Module Qc0c.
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
Import HostMemory.
Import asm.
Import extra.
Import QI5 QbmR QbsY QbcD QbkG Qbt2 Qno QA1 QbgI Qup QT Qan FrameIterationWork QaE QQ Qba Qac Qai QJ QY QN QG QdZ.
Import Qbt3 QbyI QbyJ QbyK QbwB Qcm Qa3 QaP Qae Qbxw Qc00 Qc0a Qc0b.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YhM8 input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address post j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@Yh2 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YR(dec_clock pre) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->Yaj bs tx ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->G pre ->Live pre ->YCK bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start pre ->Yfn bs tx msg fence first pre ->w2n msg+176<=scratchStart ->Ys7 pre ->YhKz pre post ->evaluate(YR,dec_clock pre)=(None,post) ->Yam Yap post=true ->YbS(dec_clock pre)post j ->YhM5 pre post.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Fit Low Addr Pl Bo Gp Lp Boundary Ready Small Old Next Iter On Clean.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Path))as Mp.
pose proof(Yh83 input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Fit Low Addr Pl Bo Gp Lp Boundary Ready)as Credit.
pose proof Boundary as(Sep&Bank&Joint).
destruct(proj1(proj1(proj1 Joint)))as(hp&o&f&w&Ptr&_&Cap&_).
refine(YhM7 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address pre post hp j Mp Gp Lp Fit Small Before After Low Addr Bank(proj1 Sep)Next Ready Old Ptr Credit Iter On Clean _).
intros mid ep en z result child rec parent prev kind message rest Site X Epi Test At Same Visit M Gen Protection Return Run Flow View.
refine(YhIN start pre en z child rec parent prev kind message rest bs tx msg fence first hp(proj1 Sep)Return Protection Ptr Cap _).
intros h H.
destruct(Yh82 bs pl rows n bo arr tx log buf address msg fence first start head pre mid ep en cell dir floor packet stop child rec parent prev kind message rest Mp(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre(dec_clock pre)eq_refl Gp)Lp Fit Before After Low Addr Pl Bo Sep Bank Joint(fun r p E=>proj1(proj1(proj2(proj2 Ready))r p E))Site X Epi Same Test Return)as(Room&Entry&Pass&Le).
pose proof(YgrO bs pl rows n bo arr tx log buf msg fence first address(w2n packet+96)mid ep(path_mapped _ _ _ _ Mp Site) (YzM bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre mid X Lp)Before After Low Addr Epi)as Restore.
pose proof(YhC pre mid en tx msg(YgX pre mid tx msg X) (YhC mid ep en tx msg Restore(YgX ep en tx msg Same)))as Calls.
apply(YhHo en z parent h bs tx msg fence first).
refine(YhIM input ctxt s0 k lower sys head pre en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest kind D Map Base Sys(reached_trans _ _ _ _ _ _ Path(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit)))Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass _ Entry Return M Gen Le Fit Low Addr Run Room Pl Bo Flow Boundary View h H _).
2:{ destruct(proj1(proj1(proj1(proj1 Entry))))as(h0&_&_&_&H0&_&Limit&_);unfold Yn in H,H0;rewrite H in H0;injection H0 as<-;exact Limit. }
intros Eq;subst kind;destruct Return as(Chain&Link&_).
split;[exact(proj1 Ready child(proj1 Chain))|].
apply NNPP;intro Bad;apply(YgXW pre(proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto.
Qed.
End Qc0c.
Module Qc0d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qoa QuE QbZ Qup Qbgx QXj QZ Qgp Qhh Qaa Qap QfB QaG Qbc QCW Q6B Qey Qmi QN Qa2 Qih Qs7 Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Lemma YhM9 {F}(s t:state 64 F)ev parent previous:Yp3 s t ev ->YH parent ->w2n ev+280<=w2n previous ->YcG s parent previous ->forall b len,YeY t parent b len ->YeY s parent b len.
Proof.
intros Hi(_&Roof&_)Gap(tab&k&n&o&cap&size&stride&Tab&_& (A&B&C&D&E) & (l&data&count&max&L&_&_&Room&_) &Lower&Above&_)b len Alloc.
specialize(Above l L).
change(w2n parent+280<=2965299200)in Roof.
assert(High:forall p i,w2n previous<=w2n p ->w2n p+i<=w2n parent+280 ->Yl t p i=Yl s p i).
{ intros p i H Bound;unfold Yl;apply Hi;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
apply(YDb s t parent tab b len Tab);[apply(High parent 136);lia| |exact Alloc].
intros i Ii;apply(High tab i);destruct Ii as[<-|[<-|[<-|[<-|[]]]]];lia.
Qed.
Lemma YhMA(start x en y:S)child rec parent prev rest kind message bs tx msg fence first:Yw9 start x bs tx msg fence first ->Yv2 start y ->Ytb x en child rec parent prev kind message rest ->Yk4 x en ->Ycb x en bs tx msg fence first ->YgkN en y parent prev bs tx msg fence first ->Ycx y bs tx msg fence first[(parent,prev)] ->Yw9 start y bs tx msg fence first.
Proof.
intros((B&Per) &All)Next Par(High&_)Pass((A&Cur&_) &Obs&Pres&_) (own&Rt&Single).
pose proof Par as(Cs&_&_&_&Lo&Gap&CAbove&Fr&Room&_).
destruct(Per child rec _ Cs)as((l&_& (_&Full&_) &_) &_).
destruct(All child rec _ Cs)as(X&Old&Reg).
split;[exact Next|].
intros p b others(Ep&Rp&Sp1).
destruct B as(c&r&tail&root&stack& ((Ec&Rc&_) &_) &N&Sp&_).
pose proof Cs as(E&R&Chain).
unfold YF in Ec,E,A,Ep;rewrite E in Ec;injection Ec as<-;rewrite R in Rc;injection Rc as<-.
rewrite A in Ep;injection Ep as<-;rewrite Cur in Rp;injection Rp as<-.
pose proof(YmQ _ _ _ _ Sp _ Chain)as Eq;injection Eq as ->.
inversion N as[|root' stack0 p' pr' tl ch rc NP Frc Below Gapc];subst.
inversion Chain as[|e h p0 q0 kind0 msg0 xs Kind Link SpP];subst.
destruct(spill_head _ _ _ _ SpP)as(t0&Ht);injection Ht as<- <- <-.
assert(O:Yeu x y parent prev).
{ intros a H;rewrite Obs by exact H;apply High;change(w2n Yy)with scratchStart.
destruct H as([(off&Sm& ->)|Hi] &_);[rewrite Yq by(pose proof(w2n_lt parent);lia)|];lia. }
destruct(Yra _ _ _ _ _ NP)as(Links&_).
pose proof(YqU x y parent prev _ _ SpP Links O)as Sy.
pose proof(YmQ _ _ _ _ Sp1 _ Sy)as Eq;injection Eq as ->.
exists(fun a n=>own a n \/X a n);split.
- exact(Yi6 y bs tx msg fence first own X Rt(Pres X(Pass X Old))).
- intros q v[Same|I]base len Rel.
+destruct(Single q v(or_introl Same)base len Rel);auto.
+destruct(Ymh _ _ _ _ _ NP q v I)as(Above&Fq).
assert(Hi:Yp3 x y parent).
{ intros a H;apply O;split;[now right|intro Bad;subst a].
rewrite Yq in H by(pose proof(w2n_lt parent);lia);lia. }
destruct(Reg q v(or_intror(or_intror I))base len(YhM9 x y parent q v Hi Fq Above(Full q v(or_intror I))base len Rel));auto.
Qed.
End Qc0d.
Module Qc0e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbZ Qup Qbgx Qgp Qap QfB Qbc Qey Qmi QN Qa2 QbJ Qbwc QbgI Qbc7 QaR Qmj Qbxw Qbgz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Lemma YhMB(s:S)ev b len d size:YeY s ev b len ->YeY s ev d size ->b=d/\len=size.
Proof.
intros(t&k&n&o&c&P&K&N0&O&C&Small&_& -> &End) (v&x&y&z&q&V&X&_&Z&Q&Bound&_& -> &Last).
rewrite P in V;injection V as<-.
rewrite K in X;injection X as<-.
rewrite O in Z;injection Z as<-.
rewrite C in Q;injection Q as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616;lia).
split;[reflexivity|lia].
Qed.
Lemma YhMC(s z t:S)child top ev rec tail bs tx msg fence first hp:YaC s child top((ev,rec)::tail) ->Yfn bs tx msg fence first s ->Ycx s bs tx msg fence first((child,top)::(ev,rec)::tail) ->YcG t ev rec ->Ycb s t bs tx msg fence first ->Ycb z t bs tx msg fence first -> (forall b len,YcF t ev b len ->YcF z ev b len) ->YhHl s z ev hp bs tx msg fence first ->Ycx t bs tx msg fence first[(ev,rec)].
Proof.
intros Chain(_&_&Saved&_) (X&Rt&Old) (tab&k&n&o&c&size&stride&Sl&Ready&_)Pass Last Back Origin.
destruct(classic(exists b len,YeY t ev b len))as[(b&len&Seg)|None].
2:{ exists X;split;[exact(Pass X Rt)|].
intros p r[E|[]]b len Rel;injection E as<- <-;exfalso;apply None;now exists b,len. }
assert(One:w2n msg+176<=w2n b/\exists owns,Y7 t bs tx msg fence first owns/\owns b len).
{ destruct(Origin b len(Back b len(or_introl Seg)))as[[Del|(l&cap&Slot&D&C&Sm&Low& ->)]|(_&New)].
- destruct(Old ev rec(or_intror(or_introl eq_refl))b len Del)as(O&H).
split;[exact H|exists X;exact(conj(Pass X Rt)O)].
- destruct(Saved top ev ltac:(exists child,top,((ev,rec)::tail);split;[exact Chain|now left]))as((_&_&Logs) &_).
destruct(Logs l b cap Slot D C Sm Low)as(H&Y&R&O).
split;[exact H|exists Y;exact(conj(Pass Y R)O)].
- destruct(Pass X Rt)as(h&_&_&_&Ptr&_).
destruct(New(proj1(YhFL t ev tab k n o c size stride Sl Ready h Ptr b len Seg)))as(H&Y&R&O).
split;[exact H|exists Y;exact(conj(Last Y R)O)]. }
destruct One as(H&Y&R&O);exists Y;split;[exact R|].
intros p r[E|[]]d width Rel;injection E as<- <-.
destruct(YhMB t ev b len d width Seg Rel)as[<- <-];auto.
Qed.
End Qc0e.
Module Qc0f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbwB QbgI Qgp QaG Qbu Qbc QBh Qct QN Qa2.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Import QbwD Qbgz Qbxk Qbxj Qup QQ Qap Qb4 Q6B Qbxl Qab QeY Qgl.
Import Qc0d Qc0e QXj Qbxw QbZ Qbgx QCW QbZ9.
Lemma YhMD(start s en z t:S)child top ev rec tail bs tx msg fence first hp kind message:Yw9 start s bs tx msg fence first ->Yv2 start t ->Ytb s en child top ev rec kind message tail ->Yk4 s en ->Yfn bs tx msg fence first s ->w2n msg+176<=scratchStart ->mapped z -> (Yj t=Yj z \/exists h u,Yj h=Yj z/\ evaluate(Yyh,h)=(None,u) /\Yj t=Yj u) ->YKO en z ev rec bs tx msg fence first ->Ycb s en bs tx msg fence first ->YhHl en z ev hp bs tx msg fence first ->Yw9 start t bs tx msg fence first.
Proof.
intros Old Next Parent Prot Read Low M End Exit Pass Origin.
pose proof Next as((e&q&rest&rt&st&Post&Nt&Sp&_) &Xt).
pose proof(proj1 Post)as(E&R&_).
destruct(YaK _ _ _ Nt)as((Fr&Gap&_) &_).
assert(St:Ycs t).
{ exists e,q;exact(conj Fr(conj(YcS t e q Post)(conj Gap(proj1 Post)))). }
destruct(Xt e q rest(conj E(conj R Sp)))as((lt&T) &_).
pose proof(proj1(YgkT en z t ev rec bs tx msg fence first Low M St End Exit))as Fields.
refine(YhMA start s en t child top ev rec tail kind message bs tx msg fence first Old Next Parent Prot Pass Fields _).
pose proof Fields as(New&Obs&Pres&_).
pose proof New as(A&B&_);unfold YF in A,E.
rewrite A in E;injection E as<-;rewrite B in R;injection R as<-.
pose proof(proj1 Parent)as Current.
destruct Old as((_&Per) &All).
refine(YhMC s z t child top ev rec tail bs tx msg fence first hp Current Read(All child top _ Current) (proj1(proj1(proj2 T))) (Yfr s en t _ _ _ _ _ Pass Pres)_ _ _).
- assert(Id:YKO z z ev rec bs tx msg fence first).
{ refine(conj(proj1 Exit)(conj(proj1(proj2 Exit))(conj _(conj _(conj _ _)))));[intros a W;reflexivity|intros owns Rt;exact Rt|intros;reflexivity|intros;reflexivity]. }
exact(proj1(proj2(proj2(proj1(YgkT z z t ev rec bs tx msg fence first Low M St End Id))))).
- intros b len Alloc.
refine(proj1(YhHO z t ev rec Fr(proj1(proj1(proj2 T)))_)b len Alloc).
intros a Watch.
destruct End as[F|(h&u&H&Run&U)].
+now rewrite(f_equal(@memory 64 _)F:memory t=memory z).
+assert(Mh:mapped h)by(change(mapped(Yj h));now rewrite H).
assert(L:Ya9 u ev rec)by(change(Ya9(Yj u)ev rec);now rewrite<-U).
rewrite(f_equal(@memory 64 _)U:memory t=memory u),<-(f_equal(@memory 64 _)H:memory h=memory z).
exact(proj2(proj2(YhHQ h u ev rec Mh Fr Gap L Run))a(or_introl Watch)).
- intros b len Alloc;destruct(Origin b len Alloc)as[Prev|Fresh];[left|now right].
destruct(Per child top _ Current)as((l&_& (_&Tail&_) &_) &_).
refine(YgRk s en ev rec Fr(Tail ev rec(or_introl eq_refl))_ b len Prev).
intros p _ W;exact(proj1 Prot p W).
Qed.
End Qc0f.
Module Qc0g.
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
Import QbsN QbYQ Qno QA1 Qup Qbgz QXj QcE Qgl Qcs Qlx Qcm FrameIterationWork Qa3 QaE QaP QQ Qbu QJ Qab QN.
Import QfD QbmR Qbxn Qbxm QbsY QbwB QbgI Q6B QCW Qbxw QbZ Qc0f Qbxk QaG Qct.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhME(start y z:S):Yv2 start y -> (Yj y=Yj z \/exists(h u:S),mapped h/\Yj h=Yj z/\evaluate(Yyh,h)=(None,u) /\Yj y=Yj u) ->forall ev rec,YF z ev ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->return_view z ev rec.
Proof.
intros((e&r&tail&root&stack&Live&Nest&Spill&_) &Inv)Exit ev rec A C.
pose proof(proj1 Live)as St;pose proof St as(Ev&Cur&_).
destruct(Inv e r tail(conj Ev(conj Cur Spill)))as((l&_& (Full&_) &Bank&Slot) &_).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Obs:YF z e/\FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord r) /\ forall a,YhHP e r a ->memory y a=memory z a).
{ destruct Exit as[F|(h&u&M&H&Run&Y)].
- unfold YF;rewrite<-(f_equal globals F:globals y=globals z),<-(f_equal memory F:memory y=memory z);auto.
- assert(Su:Ya9 u e r)by(change(Ya9(Yj u)e r);rewrite<-Y;exact St).
destruct(YhHQ h u e r M Fr Gap Su Run)as(Ah&Ch&Words).
unfold YF;rewrite<-(f_equal globals H:globals h=globals z),(f_equal memory Y:memory y=memory u),<-(f_equal memory H:memory h=memory z).
exact(conj Ah(conj Ch Words)). }
destruct Obs as(Ae&Cr&Words);unfold YF in Ae,A;rewrite A in Ae;injection Ae as<-;rewrite C in Cr;injection Cr as<-.
exists y,l;auto.
Qed.
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(Yh2 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Theorem YhMF(x y:S)j:mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n msg+176<=scratchStart ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->Yb4 start x ->Yw9 start x bs tx msg fence first ->Yv2 start y ->Yfn bs tx msg fence first x ->Yh75 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->YbS(dec_clock x)y j -> (forall mid ep en z result child rec p r kind m tail,reached YR(dec_clock x)Ybo mid ->Yj mid=Yj x ->evaluate(epilogue_call,mid)=(None,ep) ->eval ep Yl5=Some(ValWord(n2w 0)) ->reached Ybo mid Ygx ep ->Yj en=Yj ep ->reached Ygx ep Qcs.finish_body en ->mapped en ->G en ->Yk4 x en ->Ytb x en child rec p r kind m tail ->evaluate(Qcs.finish_body,en)=(Some result,z) -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->return_view z p r ->Ycb x en bs tx msg fence first/\exists hp,YhHl en z p hp bs tx msg fence first) ->Yw9 start y bs tx msg fence first.
Proof.
intros M Gx Lx Fit Small Before After Low Addr Bank Full Next Read Credit Run On Clean Site.
destruct(continuing_cleanup(dec_clock x)y j M Run On Clean)as(mid&fin&ep&en&z&Hit&Eq&Done&Body&Go&Out&Epi&Test&A&Arm&Same&At&Result).
change(Yj mid=Yj x)in Eq.
assert(Mid:mapped mid)by(change(mapped(Yj mid));now rewrite Eq).
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Eq Gx)as Gm.
pose proof(YzM bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x mid Eq Lx)as Lm.
destruct(Yf23 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address mid ep Mid Gm Lm Fit Before After Low Addr Epi)as((Ge&_) &Prot&_).
pose proof(YpL x mid en(Ynq x mid Eq) (YpL mid ep en Prot(Ynq ep en Same)))as Protection.
destruct(Y0N start x ep en Bank Test Same Protection)as(child&rec&p&r&kind&m&tail&Parent).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Same;exact(YI _ _ _ _ Epi Mid)).
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(End:Yj y=Yj fin)by(rewrite Out;reflexivity).
assert(Return:forall result,evaluate(Qcs.finish_body,en)=(Some result,z) -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) -> (Yj y=Yj z \/exists h u,Yj h=Yj z/\ evaluate(Yyh,h)=(None,u) /\Yj y=Yj u) ->Yw9 start y bs tx msg fence first).
{ intros res Call Flow Suffix.
pose proof(Credit mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)as(Exit&_).
assert(View:return_view z p r).
{ refine(YhME start y z Next _ p r(proj1 Exit) (proj1(proj2 Exit))).
destruct Suffix as[EndZ|(h&u&H&Catch&U)];[now left|right].
exists h,u;refine(conj _(conj H(conj Catch U))).
change(mapped(Yj h));rewrite H;exact(YI _ _ _ _ Call Me). }
destruct(Site mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow View)as(Pass&hp&Back).
exact(YhMD start x en z y child rec p r tail bs tx msg fence first hp kind m Full Next Parent Protection Read Small(YI _ _ _ _ Call Me)Suffix Exit Pass Back). }
destruct Result as[(rv&Call&Back)|(exn&Call&h&u&H&Catch&U)].
- exact(Return _ Call(or_introl(ex_intro _ rv eq_refl)) (or_introl(eq_trans End Back))).
- refine(Return _ Call(or_intror(ex_intro _ exn eq_refl))_).
right;exists h,u;exact(conj H(conj Catch(eq_trans End U))).
Qed.
End Cleanup.
End Qc0g.
Module Qc0h.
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
Import Qc07 Qb5 Qas Qgl Qag QgH Qh6 QbRL QbQ QaG QaE QQ Qb4 Qab QtD QN QaA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Catch.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Context(origin:state 64 F)(parked:word 64).
Local Abbreviation Frozen:=(fun x:state 64 F=>packet_live origin x parked bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo).
Lemma YhMG(s t:state 64 F):mapped s ->Ycs t ->evaluate(Yyh,s)=(None,t) ->Frozen s ->Frozen t.
Proof.
intros Ms Stack Run Storage.
destruct(YbP _ _ s t None Run Logic.I)as(vs&b&ls&sh&rv&u&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(YnY,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(Yayr _ _ Shape)as(err& ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
destruct Stack as(ev&rec&Fr&Lo&Gap&Ev&Cur& (ew&Empty) &_).
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty";Yag true] ->FLOOKUP(globals u)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yao k allow _(YnY,en)(proj1 Ms)_ _ _ Body);destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
assert(A:YF en ev)by(unfold YF;rewrite<-K by(now left);exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite<-K by(right;now left);exact Cur).
assert(E:empty_word en)by(exists ew;rewrite<-K by(do 2 right;now left);exact Empty).
destruct(Yvn en u ev rec err rv Ms E A Fr C Lo Gap eq_refl Body)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&Bt&_).
refine(YhLB bs pl rows n bo arr tx log buf address msg fence first lo Before After origin s(set_locals(locals s)u)parked D Bt _(fun a L=>Words a ltac:(lia))Storage).
intros key I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yao key allow _(YnY,en)(proj1 Ms)_ _ _ Body);destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity.
Qed.
Lemma YhMH(z t:state 64 F):mapped z ->Ycs t -> (Yj t=Yj z \/exists h u,Yj h=Yj z/\ evaluate(Yyh,h)=(None,u) /\Yj t=Yj u) ->Frozen z ->Frozen t.
Proof.
intros M Pl[E|(h&u&H&Run&U)]Live.
- exact(frozen_frame bs pl rows n bo arr tx log buf address msg fence first lo Before After origin z t parked E Live).
- refine(frozen_frame bs pl rows n bo arr tx log buf address msg fence first lo Before After origin u t parked U _).
refine(YhMG h u _ _ Run(frozen_frame bs pl rows n bo arr tx log buf address msg fence first lo Before After origin z h parked H Live)).
+change(mapped(Yj h));now rewrite H.
+change(Ycs(Yj u));now rewrite<-U.
Qed.
End Catch.
End Qc0h.
Module Qc0i.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qoa Qup Qbgx QZ Qgp Qaa Qap QfB QaG Qbc QCW Qey QN Qa2 Qs7 Qbu QbSI Qmj QbRL Qas QbJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Lemma YhMI {F}(s t:state 64 F)ev parent previous:Yp3 s t ev ->YH parent ->w2n ev+280<=w2n previous ->YcG s parent previous ->forall b len,YcF s parent b len ->YcF t parent b len.
Proof.
intros Hi(_&Roof&_)Gap(tab&k&n&o&cap&size&stride&Tab&_& (A&B&C&D&E) & (l&data&count&max&L&_&_&Room&_) &Lower&Above&_)b len Alloc.
specialize(Above l L).
change(w2n parent+280<=2965299200)in Roof.
assert(High:forall p i,w2n previous<=w2n p ->w2n p+i<=w2n parent+280 ->Yl t p i=Yl s p i).
{ intros p i H Bound;unfold Yl;apply Hi;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Alloc as[T|(l' &c&P&Data&Cap&Small&Heap& ->)].
- left;apply(YDb t s parent tab b len);[rewrite High by lia;exact Tab|symmetry;apply(High parent 136);lia| |exact T].
intros i Ii;symmetry;apply(High tab i);destruct Ii as[<-|[<-|[<-|[<-|[]]]]];lia.
- rewrite L in P;injection P as<-.
right;exists l,c;rewrite(High parent 88 ltac:(lia)ltac:(lia)), (High l 0 ltac:(lia)ltac:(lia)), (High l 16 ltac:(lia)ltac:(lia)).
auto 8.
Qed.
Lemma YhMJ(start en y:S)parent prev tail bs pl rows n bo arr tx log buf address msg fence first lo:Yv2 start y ->YaC y parent prev tail ->Yeu en y parent prev -> (forall p r,List.In(p,r)tail ->packet_live en y p bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo) ->Y4E y tail bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros((ev&rec&rest&root&stack& ((A&C&_) &_) &N&Sp&_) &All)Ch Obs Frozen.
destruct(All parent prev tail Ch)as((l&_& (_&Tl&_) &_) &_).
destruct Ch as(E&R&Chain).
unfold YF in E,A;rewrite E in A;injection A as<-;rewrite R in C;injection C as<-.
pose proof(YmQ _ _ _ _ Sp _ Chain)as Eq;injection Eq as Eq;subst rest.
assert(Hi:Yp3 y en parent).
{ intros a H;symmetry;apply Obs;split;[now right|intro Bad;subst a].
destruct(YaK _ _ _ N)as(((_&Roof&_) &Gap&_) &_).
change scratchEnd with 2965299200 in Roof.
rewrite Yq in H by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros p r I.
destruct(Frozen p r I)as(prior&St&Fl&Apart).
exists prior;split;[exact St|split;[exact Fl|]].
destruct(Ymh _ _ _ _ _ N p r I)as(Above&Fr).
intros h q P Q Reg b len d k Alloc.
exact(Apart h q P Q Reg b len d k(YhMI y en parent p r Hi Fr Above(Tl p r I)b len Alloc)).
Qed.
End Qc0i.
Module Qc0j.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QuE Qup Qbgx QXj Qgp Qhh Qaa Qap QaG Qbc QCW QN Qa2 Qih Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Import Qc0h Qc0i Qbgz Qbu QQ Qb4 QeY Qgl Qab QbRL Qas QbSI QbJ QaE.
Lemma YhMK(start x en z y:S)child rec parent prev rest kind message bs pl rows n bo arr tx log buf address msg fence first lo:Yv2 start x ->Yv2 start y ->Ytb x en child rec parent prev kind message rest ->Yk4 x en ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n msg+176<=scratchStart ->mapped z -> (Yj y=Yj z \/exists h u,Yj h=Yj z/\ evaluate(Yyh,h)=(None,u) /\Yj y=Yj u) ->YKO en z parent prev bs tx msg fence first -> (forall q v,List.In(q,v)rest ->packet_live en z q bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo) ->forall p b others,YaC y p b others ->Y4E y others bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros(B&Per)Next Par(High&_)Before After Low M End Exit Frozen.
pose proof Next as((e&q&older&rt&st&Post&Nt&_) &_).
destruct(YaK _ _ _ Nt)as((F&Space&_) &_).
assert(St:Ycs y).
{ exists e,q;exact(conj F(conj(YcS y e q Post)(conj Space(proj1 Post)))). }
pose proof(proj1(YgkT en z y parent prev bs tx msg fence first Low M St End Exit))as((A&Cur&_) &Obs&_).
clear e q older rt st Post Nt F Space.
pose proof Par as(Cs&_&_&_&Lo&Gap&CAbove&Fr&Room&_).
intros p b others(Ep&Rp&Sp1).
destruct B as(c&r&tail&root&stack& ((Ec&Rc&_) &_) &N&Sp&_).
pose proof Cs as(E&R&Chain).
unfold YF in Ec,E,A,Ep;rewrite E in Ec;injection Ec as<-;rewrite R in Rc;injection Rc as<-.
rewrite A in Ep;injection Ep as<-;rewrite Cur in Rp;injection Rp as<-.
pose proof(YmQ _ _ _ _ Sp _ Chain)as Eq;injection Eq as ->.
inversion N as[|root' stack0 p' pr' tl ch rc NP Frc Below Gapc];subst.
inversion Chain as[|e h p0 q0 kind0 msg0 xs Kind Link SpP];subst.
destruct(spill_head _ _ _ _ SpP)as(t0&Ht);injection Ht as<- <- <-.
assert(O:Yeu x y parent prev).
{ intros a H;rewrite Obs by exact H;apply High;change(w2n Yy)with scratchStart.
destruct H as([(off&Sm& ->)|Hi] &_);[rewrite Yq by(pose proof(w2n_lt parent);lia)|];lia. }
destruct(Yra _ _ _ _ _ NP)as(Links&_).
pose proof(YqU x y parent prev _ _ SpP Links O)as Sy.
pose proof(YmQ _ _ _ _ Sp1 _ Sy)as Eq;injection Eq as ->.
refine(YhMJ start en y parent prev _ bs pl rows n bo arr tx log buf address msg fence first lo Next(conj A(conj Cur Sy))Obs _).
intros f v I.
exact(YhMH bs pl rows n bo arr tx log buf address msg fence first lo Before After en f z y M St End(Frozen f v I)).
Qed.
End Qc0j.
Module Qc0k.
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
Import QbsN QbYQ Qno QA1 Qup Qbgz QXj QcE Qgl Qcs Qlx Qcm FrameIterationWork Qa3 QaE QaP QQ Qbu QJ Qab QN.
Import QfD QbmR Qbxn Qbxm QbsY QbwB QbgI Q6B QCW Qbxw Qc0f.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qc0j QbSI QbRL Qas QbJ Qa2.
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(Yh2 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Local Abbreviation Tails:=(fun y:S=>forall e c older,YaC y e c older ->Y4E y older bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Theorem YhML(x y:S)j:mapped x ->G x ->Live x ->w2n msg+176<=w2n packet ->w2n msg+176<=scratchStart ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->Yb4 start x ->Yw9 start x bs tx msg fence first ->Yv2 start y ->Yfn bs tx msg fence first x ->Yh75 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->YbS(dec_clock x)y j -> (forall mid ep en z result child rec p r kind m tail,reached YR(dec_clock x)Ybo mid ->Yj mid=Yj x ->evaluate(epilogue_call,mid)=(None,ep) ->eval ep Yl5=Some(ValWord(n2w 0)) ->reached Ybo mid Ygx ep ->Yj en=Yj ep ->reached Ygx ep Qcs.finish_body en ->mapped en ->G en ->Yk4 x en ->Ytb x en child rec p r kind m tail ->evaluate(Qcs.finish_body,en)=(Some result,z) -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) -> (forall q v,List.In(q,v)tail ->packet_live en z q bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)) \/Tails y) ->Tails y.
Proof.
intros M Gx Lx Fit Small Before After Low Addr Bank Full Next Read Credit Run On Clean Site.
destruct(continuing_cleanup(dec_clock x)y j M Run On Clean)as(mid&fin&ep&en&z&Hit&Eq&Done&Body&Go&Out&Epi&Test&A&Arm&Same&At&Result).
change(Yj mid=Yj x)in Eq.
assert(Mid:mapped mid)by(change(mapped(Yj mid));now rewrite Eq).
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Eq Gx)as Gm.
pose proof(YzM bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x mid Eq Lx)as Lm.
destruct(Yf23 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address mid ep Mid Gm Lm Fit Before After Low Addr Epi)as((Ge&_) &Prot&_).
pose proof(YpL x mid en(Ynq x mid Eq) (YpL mid ep en Prot(Ynq ep en Same)))as Protection.
destruct(Y0N start x ep en Bank Test Same Protection)as(child&rec&p&r&kind&m&tail&Parent).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Same;exact(YI _ _ _ _ Epi Mid)).
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ep en Same Ge)as Gen.
assert(End:Yj y=Yj fin)by(rewrite Out;reflexivity).
assert(Return:forall result,evaluate(Qcs.finish_body,en)=(Some result,z) -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) -> (Yj y=Yj z \/exists h u,Yj h=Yj z/\ evaluate(Yyh,h)=(None,u) /\Yj y=Yj u) ->Tails y).
{ intros res Call Flow Suffix.
pose proof(Credit mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)as(Exit&_).
destruct(Site mid ep en z res child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call Flow)as[Keep|Direct];[|exact Direct].
exact(YhMK start x en z y child rec p r tail kind m bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) (proj1 Full)Next Parent Protection Before After Small(YI _ _ _ _ Call Me)Suffix Exit Keep). }
destruct Result as[(rv&Call&Back)|(exn&Call&h&u&H&Catch&U)].
- exact(Return _ Call(or_introl(ex_intro _ rv eq_refl)) (or_introl(eq_trans End Back))).
- refine(Return _ Call(or_intror(ex_intro _ exn eq_refl))_).
right;exists h,u;exact(conj H(conj Catch(eq_trans End U))).
Qed.
End Cleanup.
End Qc0k.
Module Qc0l.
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
Import QbcW Qbxz Qc07 Q9a QbjE QbWt Qas QZ QCd Qa4 Q7x QDD QzB QbRL Qaa Qap QaG QrX QaE Qbo QQ QAJ QvD Qct QN QMy QbcV QSt.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhMM(origin s t:S)parked p ev rec r bs pl rows n bo arr tx log buf address msg fence first lo:let builder:=BuilderKeyBuffer buf in let Good:=fun x:S=>packet_live origin x parked bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (p=YAM \/p=YuE) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YmA s ev rec ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yl s ev 216=Word(n2w 0) ->evaluate(p,s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Good s ->Good t.
Proof.
intros builder Good Before After Q M Fr Low Gap Bank Ix Zero Run Flow Init.
assert(Shape:p=Seq Yqd(YBg p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(Yqn Yqd(YBg p)s t r ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (proj1 M)Run Flow)as(u&SetData&Push).
destruct(YhHs s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix Zero SetData)as(hp&top&Step&Saved).
pose proof(YI _ _ _ _ SetData M)as Mu.
destruct(Ydfa s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix(or_introl Zero)SetData)as(Iu&Vu).
assert(Flow':YaX r)by(destruct Flow as[->|(exn& ->)];[exact Logic.I|reflexivity]).
destruct(Yt0(YBg p)u t ev rec 1 r(YdfJ p Q)Mu Fr(proj1 Iu)Push Flow')as((Et&Ct&_) &Keys&Keep).
destruct(evaluate_invariants _ _ _ _ Push)as(D&_&B&_).
assert(K:forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals u)k).
{ intros k I;refine(YbU k _(YbM k 8)(YBg p)_ u t _(proj1 Mu)Push).
destruct Q as[->| ->];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity. }
refine(YhLB bs pl rows n bo arr tx log buf address msg fence first lo Before After origin u t parked D B K Keep _).
exact(YhL9 bs pl rows n bo arr tx log buf address msg fence first lo Before After origin s u parked hp top Step(fun k I=>Saved k(or_intror I))Init).
Qed.
Theorem YhMN(origin s t:S)parked ev rec r bs pl rows n bo arr tx log buf address msg fence first lo:let builder:=BuilderKeyBuffer buf in let Good:=fun x:S=>packet_live origin x parked bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YmA s ev rec ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(YJJ,s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Good s ->Good t.
Proof.
intros builder Good Before After M Fr Low Gap Bank Ix Run Flow Init.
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
refine(YhLB bs pl rows n bo arr tx log buf address msg fence first lo Before After origin s t parked(eq_trans(f_equal(@memaddrs _ _)End)(eq_trans D Dx)) (eq_trans(f_equal(@be _ _)End)(eq_trans B Bx))K _ Init).
intros a Fit;rewrite(f_equal(@memory _ _)End:memory t=memory z);exact(W a Fit).
Qed.
End Qc0l.
Module Qc0m.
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
Import Qc07 QbWt Qas Qa4 QDD QzB QbRL Qaa Qap Qcf QbI QaG QaE QQ Qka QJ QN QSh QcI.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section Suffix.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Context(origin:state 64 F)(parked:word 64).
Local Abbreviation Frozen:=(fun x:state 64 F=>packet_live origin x parked bs pl rows n bo arr tx first log(n2w 0)address(Qas.BuilderKeyBuffer buf)msg fence first lo).
Lemma YhMO(a c:state 64 F)parent:YH parent ->mapped a ->YF a parent ->evaluate(Yo9,a)=(None,c) ->Frozen a ->Frozen c.
Proof.
intros Fr M A Account Live.
pose proof(Y7A a c None)as Key.
assert(Keys:forall k,FLOOKUP(globals c)k=FLOOKUP(globals a)k)by(intro k;exact(Key k(proj1 M)Account)).
destruct(evaluate_invariants _ _ _ _ Account)as(D&_&B&_).
refine(YhLB bs pl rows n bo arr tx log buf address msg fence first lo Before After origin a c parked D B(fun k _=>Keys k)_ Live).
intros p Bound;apply(YNQ a c parent None(proj1 M)A Account).
intros i I;apply Yrv;[exact Fr|cbn in I;lia|lia].
Qed.
Local Example copy_registered:forallb(fun k=>call_global_check k(preserves_key k 8)YtP)storage_keys=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_registered:forallb(fun k=>call_global_check k(preserves_key k 8)Yj3)storage_keys=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_writes_checked:YqZ Yj3=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhMP(s t:state 64 F)ev r:mapped s ->YH ev ->YF s ev ->evaluate(Yj3,s)=(r,t) ->Frozen s ->Frozen t.
Proof.
intros M Fe Ev Run Gi.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n ev ->memory t a=memory s a).
{ intros a A.
assert(Safe:YfJ Yj3 s a).
{ destruct Yaxb as(Calls&Glob&Body).
apply(YDT _ _ _ _ _ _(proj1 M)Ev(YA1 _ _ Glob)(Yx9 _ _ Calls)Body).
intros i[<-|[]]E;apply A;rewrite E,Off by lia;lia. }
exact(Yh0 Yj3 s a(proj1 M)Safe(Yj3,s)(reached_root _ _)release_writes_checked r t Run). }
assert(Keys:forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(YbU _ _(YbM _ 8)_((proj1(forallb_forall _ _))release_registered _ Kk)s t _(proj1 M)Run). }
refine(YhLB bs pl rows n bo arr tx log buf address msg fence first lo Before After origin s t parked Dom Be Keys _ Gi).
intros;apply HK;lia.
Qed.
Lemma YhMQ(x s:state 64 F) (ev rec:word 64):mapped x ->w2n rec+104<=w2n ev ->Yyr x scratchStart(w2n rec) ->evaluate(YtP,x)=(None,s) ->Frozen x ->Frozen s.
Proof.
intros Mx Gap Range Copy Gi.
destruct(evaluate_invariants _ _ _ _ Copy)as(Dx&_&Bx&_).
assert(End:w2n rec+32<dimword 64)by(pose proof(w2n_lt ev);lia).
pose proof(YdeT x s scratchStart(w2n rec)(proj1 Mx)End Range Copy)as K.
refine(YhLB bs pl rows n bo arr tx log buf address msg fence first lo Before After origin x s parked Dx Bx _ _ Gi).
- intros k I;exact(YbU _ _(YbM _ 8)_((proj1(forallb_forall _ _))copy_registered _ I)x s _(proj1 Mx)Copy).
- intros;apply K;now left.
Qed.
End Suffix.
End Qc0m.
Module Qc0n.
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
Import QbmR Qby9 QA1 QbS0 Qup Qbmf Qc0l Qc06 Qc07 Qc0m QbOt Qb5 Qas QjU Qb2 QZ QU QDD QzB QbRL Qc8 Qap QfB QbJ QaG QbD QrX QaE QoL QQ QL9 QPW QAJ QvD Qay QY5 Qab QtD Qey QN Qdu Qao QdU QVK QcU.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Lemma YhMR(origin s u a c:S)parked child parent previous:let builder:=BuilderKeyBuffer buf in let Good:=fun v:S=>packet_live origin v parked bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YfD bs pl rows n bo arr tx log builder msg fence first s ->YF s child ->mapped u ->Ya u(strlit "child")child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybi s parent msg ->YeN u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yad u parent ->Yl u parent 216=Word(n2w 0) -> (memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->evaluate(YiJ,u)=(None,a) ->evaluate(Yo9,a)=(None,c) ->Good u ->Good c.
Proof.
intros builder Good BL LT Joint Ch M Name Fr Low Gap Parent Iu Buf Zero View Roll Account Gu.
destruct(Yaz YA YiJ u)as(k&W).
destruct(Yf6u s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first Joint Ch Fr Low Gap Parent M Name Iu Buf(or_introl Zero)View Roll W)as(_&_&Ia&_&High&_).
injection View as Mem Dom Be.
refine(YhMO bs pl rows n bo arr tx log buf address msg fence first lo BL LT origin parked a c parent Fr(YI _ _ _ _ Roll M) (proj1(proj1 Ia))Account _).
destruct Joint as(_& (ev&rec&x&y&Fc&_&_& (Ev&_) &_& (bound&Rows) &Links) &_).
unfold YF in Ev,Ch;rewrite Ch in Ev;injection Ev as<-.
assert(Ru:YfF u bound child x y).
{ destruct Rows as(A&B&Wa&Wb&Ra&Rb&Sep).
unfold YfF;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb(conj(Yh6 s u bound x Mem Dom Be Ra)(conj(Yh6 s u bound y Mem Dom Be Rb)Sep)))))). }
exact(YhLA bs pl rows n bo arr tx log buf address msg fence first lo BL LT origin u a child bound x y parked M Name Fc Ru(YoC s u child msg Mem Links)Roll Gu).
Qed.
Theorem YhMS(start head x s u v:S)parked child rec parent previous kind message rest p o cell dir floor packet stop:let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in YCK bs pl rows n bo arr tx log buf address msg fence first lo start x ->YaC x child rec((parent,previous)::rest) ->Yk4 x s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->G s ->Yg8o bs pl rows n bo arr tx log buf msg fence first s ->YF s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Yju s rec parent previous kind message ->w2n child+280<=w2n previous ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yj u=Yj(YfY s parent previous) ->Ya u(strlit "child")child -> (p=YjW \/p=YlG) ->evaluate(p,u)=(o,v) -> (o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->packet_live s s parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->packet_live s s parked bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->packet_live s v parked bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo.
Proof.
intros builder G Bx Chain Prot Before After M Gs(Joint&c&r&par&prev&kind0&m&Stack&Link&Kind&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&C&Pk&Logs&Floor&_)Act Cur(Pa&Pr&Ki&Ms)Ahead Pl Bo Frame Ch Which Arm Flow Current Prior.
pose proof Stack as(Ev&Rc&_);unfold YF in Ev,Act;rewrite Act in Ev;injection Ev as<-.
rewrite Cur in Rc;injection Rc as<-.
pose proof Link as(P0&P8&_);rewrite Pa in P0;injection P0 as<-;rewrite Pr in P8;injection P8 as<-.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs _ _)Frame).
assert(Code:code u=code s)by exact(f_equal(@code _ _)Frame).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(Mem:memory u=memory s)by exact(f_equal(@memory _ _)Frame).
assert(Byte:be u=be s)by exact(f_equal(@be _ _)Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k(Yag true::Yjt) ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfY s parent previous)).
unfold YfY;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yjt,Ynv in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply YwU;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:YeN u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(YTf s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia)Saved(proj1 Joint))). }
assert(Bu:Yad u parent).
{ apply(YjP s u parent);[rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfY s parent previous));unfold YfY;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yl;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:Ycx u bs tx msg fence first[(parent,previous)]).
{ eapply YfHL;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p0 r0[E|[]];injection E as<- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:YcG u parent previous).
{ apply(YoF s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h&H&B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:Ywe u parent fence)by(unfold Ywe,Yl;rewrite Mem;exact Floor).
pose proof(Ygw7 start x s u child rec parent previous rest bs pl rows n bo arr tx log buf address msg fence first lo Bx Chain Prot Mem Fr)as Bank.
assert(Zero:Yl u parent 216=Word(n2w 0))by(unfold Yl;rewrite Mem;exact(proj1 SO)).
assert(Move:forall p,packet_live s s p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->packet_live s u p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo).
{ intros q I;refine(YhLB bs pl rows n bo arr tx log buf address msg fence first lo Before After s s u q Dom Byte _ _ I).
- intros key InK;rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfY s parent previous)).
unfold YfY;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
destruct InK as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];reflexivity.
- intros;now rewrite Mem. }
destruct Which as[->| ->].
- destruct(Ygw8 s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow)as(a&c&Roll&Account&Tail&Mc&Bc&Ic&FC).
refine(YhMM s c v parked YAM parent previous o bs pl rows n bo arr tx log buf address msg fence first lo Before After(or_introl eq_refl)Mc Fr Low Gap Bc Ic FC Tail Flow _).
exact(YhMR s s u a c parked child parent previous Before After Joint Act Mu Ch Fr Low Gap Parent Iu Bu Zero View Roll Account(Move parked Prior)).
- destruct(Ygw9 head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu(YXy s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Arm Flow)as(c&Succ&Tail&Mc&Bc&Ic&FC).
refine(YhMM s c v parked YuE parent previous o bs pl rows n bo arr tx log buf address msg fence first lo Before After(or_intror eq_refl)Mc Fr Low Gap Bc Ic FC Tail Flow _).
refine(YhL8 s u c child parent previous bs pl rows n bo arr tx log buf address msg fence first lo parked Mu Fr Above Ch Iu Cu Pu(YXy s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu After _(Move parked Prior)Succ).
destruct(Move parent Current)as(prior&St&Fl&Apart).
exists prior;split;[exact St|split;[exact Fl|]].
intros h r P R Reg b len d k Alloc;exact(Apart h r P R Reg b len d k(YhI8 u s parent b len(eq_sym Mem)Alloc)).
Qed.
End Return.
End Qc0n.
Module Qc0o.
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
Import QbmR QbxW QA1 QbS0 Qup Qc0n Qc07 Qc0m QXj Qas QCd Qag QU Qcu Qcs QtL QzB Qmt QbRL Qap QaG QaE QL2 QQ QbS4 QAJ QvD QJ QN QCo QSh QcL.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Frozen:=(fun origin v:S=>fun parked=>packet_live origin v parked bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo).
Lemma YhMT(en s last origin:S)result parent prev kind parked:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->YF s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached Qcs.finish_body en YeJ s ->YH parent ->w2n prev+104<=w2n parent -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(YeJ,s)=(Some result,last) -> (forall p v,(p=YjW \/p=YlG) ->evaluate(p,s)=(None,v) ->Yyr v scratchStart(w2n prev)) -> (forall p v o,(p=YjW \/p=YlG) ->evaluate(p,s)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Frozen origin v parked) ->Frozen origin last parked.
Proof.
intros BL LT M A Cur K NC At Fr Gap Result Dispatch Range Account.
assert(Split:exists t r,evaluate(Yj4,s)=(r,t) /\ ((r=None/\evaluate(Yj3,t)=(Some result,last) /\exists rv,result=panSem.Return rv) \/ (r=Some result/\t=last/\exists exn,result=Exception(strlit "EvmErr")exn))).
{ change(evaluate(Seq Yj4 Yj3,s)=(Some result,last))in Dispatch.
rewrite evaluate_eqn in Dispatch;cbn[evaluate_body]in Dispatch;rewrite fix_clock_evaluate in Dispatch.
destruct(evaluate(Yj4,s))as[[q|]t]eqn:Pref in Dispatch.
- injection Dispatch as -> ->;destruct Result as[(rv& ->)|(exn& ->)].
+exfalso;exact(YiM Yj4 eq_refl _ _ _ Pref).
+exists last,(Some(Exception(strlit "EvmErr")exn));split;[exact Pref|].
right;split;[reflexivity|split;[reflexivity|now exists exn]].
- destruct Result as[(rv& ->)|(exn& ->)].
+exists t,None;split;[exact Pref|left;split;[reflexivity|split;[exact Dispatch|now exists rv]]].
+exfalso;exact(YnA Yj3 ltac:(unfold Ynh;cbn[List.In];tauto)t last exn(proj1(YI _ _ _ _ Pref M))Dispatch). }
destruct Split as(t&r&Run&Cases).
pose proof Run as Prefix.
assert(Flow:r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)).
{ destruct Cases as[(H&_)|(-> &_&exn& ->)];[now left|right;now exists exn]. }
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity. }
unfold Yj4 in Run;apply(YaxS _ _ _ _ _ _ G)in Run.
pose proof(YbOA _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in*end.
assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->exists p,(p=YjW \/p=YlG) /\evaluate(p,s)=(o,u)).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn& ->)];discriminate Pick];pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm.
- exists YjW;now split;[left|].
- exists YlG;now split;[right|]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
- injection Run as<- <-.
destruct Cases as[(E&_)|(_&Eq&_)];[discriminate E|subst last].
destruct(Transfer u(Some q)Pick Flow)as(p&Which&Arm).
exact(Account p u _ Which Arm Flow).
- destruct(Transfer u None Pick(or_introl eq_refl))as(p&Which&Arm).
destruct Flow as[->|(exn& ->)].
2:{ exfalso;exact(YnA YtP ltac:(unfold Ynh;cbn[List.In];tauto)u t exn(eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M))Run). }
destruct Cases as[(_&Release&rv& ->)|(E&_)];[|discriminate E].
assert(Ev:YF t parent).
{ unfold YF;rewrite(Yao _ _(proj1 active_writer_table)(Yj4,s)(proj1 M)dispatch_before_release_check None t Prefix);exact A. }
refine(YhMP bs pl rows n bo arr tx log buf address msg fence first lo BL LT origin parked t last parent _(YI _ _ _ _ Prefix M)Fr Ev Release _).
exact(YhMQ bs pl rows n bo arr tx log buf address msg fence first lo BL LT origin parked u t parent prev(YI _ _ _ _ Pick M)Gap(Range p u Which Arm)Run(Account p u None Which Arm(or_introl eq_refl))).
Qed.
Theorem YhMU(start head x en z:S)child rec parent prev kind message rest result cell dir floor packet stop parked:let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in YCK bs pl rows n bo arr tx log buf address msg fence first lo start x ->Ytb x en child rec parent prev kind message rest ->Yk4 x en ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped en ->G en ->Yg8o bs pl rows n bo arr tx log buf msg fence first en ->kind<>n2w 2 ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->evaluate(Qcs.finish_body,en)=(Some result,z) -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->Frozen en en parent ->Frozen en en parked ->Frozen en z parked.
Proof.
intros G Bx(Chain&Link&NZ&Child&Low&Gap&Ahead&Fr&Room&Act&Cur&LinkEn)H Before After M Ge Entry Other Pl Bo Run Flow Current Prior.
assert(Ok:result<>Error)by(destruct Flow as[(v& ->)|(v& ->)];discriminate).
destruct(Yg8z en z child rec parent prev kind message result Ok Cur Act LinkEn Other Run)as(u&last&Site&Ev&Rc&Ch&K&Ms&Frame&Dispatch&End&Code&Dom&Mark&MemMark&Off&Size&_).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
refine(frozen_frame bs pl rows n bo arr tx log buf address msg fence first lo Before After en last z parked(eq_sym End)_).
refine(YhMT en u last en result parent prev kind parked Before After Mu Ev Rc K Other Site Fr Room Flow Dispatch _ _).
- intros p v Which Arm.
exact(YhGw head en u v child rec parent prev kind message p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop M Ge Entry Act Cur LinkEn Ahead Pl Bo Frame Ch Off Size Which Arm).
- intros p v o Which Arm OkArm.
exact(YhMS bs pl rows n bo arr tx log buf address msg fence first lo start head x en u v parked child rec parent prev kind message rest p o cell dir floor packet stop Bx Chain H Before After M Ge Entry Act Cur LinkEn Ahead Pl Bo Frame Ch Which Arm OkArm Current Prior).
Qed.
End Return.
End Qc0o.
Module Qc0p.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qml QcD Qju Qhe QyT QbZ Qbmo Qbgh QbOf QZ QT Qp9 QaS QN Qau Qae.
Open Scope N_scope.
Import alignment.
Local Opaque evaluate Yi.
Lemma YhMV {F}(x y:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first:YbV x ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ycm x ws bs ->YlC pl bs msg item ->YsE x y ws bs ->YFR x y bs tx msg fence first ->Ycb x y bs tx msg fence first -> (forall low,YaJ low(globals x) ->YaJ low(globals y)) ->FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") ->memaddrs y=memaddrs x ->be y=be x ->Ycm y ws bs/\YbV y ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros C Placed Loc Band Words Pass Mono Key Dom Byte.
split.
{ refine(Yhg x y ws bs item kb pl rows n bo arr tx log builder msg fence first C Placed _).
intros;apply Band;lia. }
pose proof(YG4 x ws item kb bs pl rows n bo arr tx log builder msg fence first C)as Rt.
pose(owns:=YnU ws item bs pl rows n bo arr tx log builder fence first).
pose proof(Pass owns Rt)as Target.
refine(YRo y ws item kb bs pl rows n bo arr tx log builder msg fence first _(proj1(proj2 C))(proj1(proj2(proj2 C)))Target).
destruct Target as(stop&os&fs&wm&Ptr&Align&Bound&_).
destruct C as((hp&H&Al&Lim&Base&Cache) &_).
destruct(Mono(w2n hp)(ex_intro _ hp(conj H(conj(N.le_refl _)Lim))))as(p&P&Grow&_).
unfold Yn in Ptr;rewrite Ptr in P;injection P as<-.
exists stop;refine(conj Ptr(conj Align(conj Bound(conj Base _)))).
refine(Yjd x y hp stop ws item Cache Grow Key Dom Byte _).
pose proof Cache as(_& (_&Slot) &_&Earlier&Ready).
destruct Placed as(l&u&_&tab&_&_&_&_&Id&End&_).
unfold Yl in Slot;rewrite Id in Slot;injection Slot as Eq;subst tab.
intros b len a Region Within.
destruct Region as[(-> & ->)|S].
- unfold YD in Within;apply Band;lia.
- destruct(Loc b len S)as[(Low&Hi)|Late].
+pose proof(YuG x hp item Ready b len S).
unfold YD in Within;apply Band;lia.
+exact(Words owns Rt b len(or_intror(or_intror S))Late a Within).
Qed.
End Qc0p.
Module Qc0q.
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
Import QI5 Qbh4 QbjV Qno QA1 Q3q QbZ Qup QbjY QbjZ QFa Qas QZ QT QU Qcs Qvo Qaa Qap QaG QaE QQ QJ QaR QN Qae Qby Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Install.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@Yh2 F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.
Let Rows:=fun(s:state 64 F)L=>YbN s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L.
Theorem YhMW(s en mid:state 64 F)child message:mapped en ->YF en child ->YH child ->G en ->Live en ->returned_deposit s en mid child message ->exists x y rv hp len key,reached finish_body s(Yh guestFn_set_code)x/\ table_heap_frame en x hp(Yac hp(len+n2w 8)%w) /\mapped x/\G x/\Live x/\YF x child/\ Yn x(Yac hp(len+n2w 8)%w) /\ Ya x(strlit "code")hp/\Ya x(strlit "code_len")len/\Ya x(strlit "addr")key/\ Yl x message 32=panSem.Word key/\w2n len<=65536/\w2n hp+w2n len<=w2n Yy/\ Ycb en x bs tx msg fence first/\Ygc en x tx msg/\Yr0 en x bs tx msg/\ Ygkw en x child/\Yl x child 160=panSem.Word(n2w 0) /\ evaluate(Yh guestFn_set_code,x)=(Some(panSem.Return rv),y) /\ (forall L,Rows en L ->Rows x L) /\(forall L,Rows y L ->Rows mid L).
Proof.
intros M A Fr Ge Le Ret.
pose proof(proj1(proj1 Ge))as(hp&os&fs&ws&H&Al&Cap&_).
destruct(YgqN s en mid child message hp M A H Cap Ret)as(c&x&y&rv&len&key&At&Mc&Mx&Fee&Size&Small&Code&Len&Addr&Cell&Bound&Heap&Gl&High&Body&Back).
pose proof(YW6 en c x child _ _ Fr Fee Heap)as Step.
destruct(YgqO head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor en x _ _ M Ge Le Step(eq_trans Gl(f_equal(fun g=>g|+ (strlit "heap_ptr",ValWord(Yac hp(len+n2w 8)%w))) (proj1 Fee))))as(Gx&Lx).
destruct(YgqI en x bs pl rows n bo arr tx log builder msg fence first _ _ Step(YpV en bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Ge))))as(P&C&R).
destruct(YgqJ en c x child _ Fee Gl High)as(Safe&W).
assert(Ax:YF x child)by(unfold YF;rewrite(proj2 Safe)by(cbn;tauto);exact A).
assert(Zero:Yl x child 160=panSem.Word(n2w 0)).
{ unfold Yl;rewrite W;[exact(proj1 Ret)| |].
all:destruct Fr as(L&Roof&_);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
- rewrite Yq by lia;lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Yq in Eq by lia;lia. }
assert(Bridge:(forall L,Rows en L ->Rows x L) /\(forall L,Rows y L ->Rows mid L)).
{ split.
- intros L Start.
refine(YxN en x hp _ bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L Start Step _ Before After).
intros k I;rewrite Gl,(proj1 Fee);destruct I as[<-|[<-|[<-|[]]]];rewrite FLOOKUP_UPDATE;reflexivity.
- intros L End.
destruct Back as(MemG&Dom&Byte).
pose proof End as(prior& (rn&_&_&_&_& (p&old&fresh&warm&Ptr&Align&Lim&_) &_) &_).
assert(Globals:globals mid=globals y)by exact(f_equal snd MemG).
refine(YxN y mid p p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L End _ ltac:(intros;now rewrite Globals)Before After).
constructor;[exact Ptr|unfold Yn;now rewrite Globals|exact Align|exact(conj(N.le_refl _)Lim)|now rewrite Globals|now rewrite Globals|exact Dom|exact Byte|].
intros;now rewrite(f_equal fst MemG:memory mid=memory y). }
exists x,y,rv,hp,len,key.
split;[exact At|split;[exact Step|]].
exact((conj Mx(conj Gx(conj Lx(conj Ax(conj(table_heap_after _ _ _ _ Step) (conj Code(conj Len(conj Addr(conj Cell(conj Small(conj Bound(conj P(conj C(conj R(conj Safe(conj Zero(conj Body Bridge)))))))))))))))))).
Qed.
End Install.
End Qc0q.
Module Qc0r.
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
Import QfZ Qbh4 Qc0q Qno QA1 Qdl Q5D QbjR Qbk9 QFa Qas QZ QT QU Qcs Qan Qvo Qap QaE QcB QQ Qba Qai QJ Qab QY QN QG QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YhMX(head s:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec:Prop:=let Rows:=fun(x:state 64 HostMemory.HostMemory)L=>YbN x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L in exists x y rv hp len key L,reached finish_body s(Yh guestFn_set_code)x/\ mapped x/\YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x/\ YDC x child rec bs tx msg/\YH child/\scratchStart<=w2n rec/\w2n rec+104<=w2n child/\ Ycp bs tx msg fence first x key/\ Ya x(strlit "code")hp/\Ya x(strlit "code_len")len/\Ya x(strlit "addr")key/\ Yb5 x YcZ YcY YG/\ evaluate(Yh guestFn_set_code,x)=(Some(panSem.Return rv),y) /\Rows x L/\~Rows y L.
Theorem YhMY input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message sp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@Yh2 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->mapped en ->G en ->Live en ->YDC en child rec bs tx msg ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybe start pl ->Yaj bs tx ->YcA bs tx msg fence first en child ->Yl en child 112=panSem.Word message ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n rec ->returned_deposit s en mid child message ->Yj en=Yj s -> (exists L,YbN s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L/\ ~YbN mid bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L) ->YhMX head s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec.
Proof.
intros D start G Live main Map Base Sys Path U P Time M Ge Le Child PL Before After Output Array Floor Sponge Nibble Order Loc Msg Fr Rlo Gap Sp Low Ret Frame(L&Start&Lost).
destruct Child as((A&Cur& (ew&Empty) &Stack) &Buf&Links&Reads).
destruct(YhMW head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After ltac:(lia)Array ltac:(lia)s en mid child message M A Fr Ge Le Ret)as(x&y&rv&hp&len&key&At&Heap&Mx&Gx&Lx&Ax&H&Code&Len&Addr&Cell&_&_&Res&Calls&R&Safe&Zero&Body&Front&Back).
assert(Sep:Ycp bs tx msg fence first x key).
{ destruct Loc as(pm&addr&Ptr&Field&Held&Where).
rewrite Msg in Ptr;injection Ptr as<-.
assert(E:Yl x message 32=Yl en message 32).
{ destruct Where as[->|Above];[exact(proj1 Calls)|].
unfold Yl;apply(proj1 Safe);[pose proof(proj1 Fr);lia|exact(YOe _ _ Fr(or_intror Above))]. }
rewrite E,Field in Cell;injection Cell as<-.
destruct Held as[K|K];[now left|right;exact(Yca en x bs tx msg fence first addr Res K)]. }
pose proof(reached_trans _ _ _ _ _ _ Path At)as Hit.
pose proof(YgrI start x y rv Map Base(reached_trans _ _ _ _ _ _ Sys Hit)Body)as Scratch.
destruct(R Reads)as(Rx&Cells).
assert(Cx:YDC x child rec bs tx msg).
{ split;[split;[exact Ax|split;[rewrite(proj2 Safe)by(cbn;tauto);exact Cur|split]]|split].
- exists ew;rewrite(proj2 Safe)by(cbn;tauto);exact Empty.
- exact(Ygl5 en x child child Safe Fr(or_introl eq_refl)Stack).
- exact(recovery_buffer en x child child Safe Fr(or_introl eq_refl)Buf).
- split;[exact(Ygl6 en x child child Safe Fr(or_introl eq_refl)msg Cells Links)|exact Rx]. }
exists x,y,rv,hp,len,key,L;do 13(split;[assumption|]).
split;[apply Front;exact(Yc2 s en bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L Before After Frame Start)|].
intro End;exact(Lost(Back L End)).
Qed.
End Qc0r.
Module Qc0s.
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
Import Qbjb Qno QA1 Qbja QFa Qas QZ QT QJX QJs QU Qvo QaE QQ Qac QJ Qab Qaj QbMs QN Qat Qae.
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
Let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@Yh2 F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.
Let Step:=YTA head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address.
Variable L:list table_instance.
Let Rows:=fun s:state 64 F=>YbN s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L.
Lemma YhMZ(x y:state 64 F):Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Rows x ->Rows y.
Proof.
intros Data D B Rx.
pose proof Rx as(prior& (rn&_&_&_&_& (p&old&fresh&warm&Ptr&Align&Lim&_) &_) &_).
assert(Gl:globals y=globals x)by exact(f_equal snd Data).
refine(YxN x y p p bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L Rx _ ltac:(intros;now rewrite Gl)Before After).
constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Align|exact(conj(N.le_refl _)Lim)|now rewrite Gl|now rewrite Gl|exact D|exact B|].
intros;now rewrite(f_equal fst Data:memory y=memory x).
Qed.
Theorem YhMa(s t:state 64 F)key ret:mapped s ->G s ->Live s ->Rows s ->Ya s(strlit "addr")key ->evaluate(commit,s)=(Some(panSem.Return ret),t) -> (forall x y v tab value,reached commit s jset x ->mapped x ->Step s x ->Rows x ->Yl x tx 16=Word tab ->Ya x(strlit "t")tab ->Ya x(strlit "key")key ->Ya x(strlit "value")value ->evaluate(jset,x)=(Some(panSem.Return v),y) ->Step x y/\Rows y) -> (forall x y v,reached commit s clear_storage x ->mapped x ->Step s x ->Rows x ->evaluate(clear_storage,x)=(Some(panSem.Return v),y) ->Step x y/\Rows y) ->Step s t/\Rows t.
Proof.
intros M Gs Ls Rs Addr Run Journal Destroy.
set(P:=fun x:state 64 F=>forall y:state 64 F,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Step s y/\Rows y).
assert(Lift:forall x,mapped x ->Step s x ->Rows x ->P x).
{ intros x Mx Sx Wx y E D B;pose proof Sx as(Gx&Lx&_).
split;[|exact(YhMZ x y E D B Wx)].
exact(YgqQ head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s x y Sx(YgqV head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor x y Mx Gx Lx E D B)). }
assert(Pt:P t).
{ refine(Y0H s t ret P(proj1 M)_ _ Run _).
- intros x y E D B Px z E' D' B';exact(Px z(eq_trans E' E)(eq_trans D' D)(eq_trans B' B)).
- intros f vs p ls rt Check Lookup x y v Site Eval Inv.
pose proof(path_mapped _ _ _ _ M Site)as Mx.
pose proof(Inv x eq_refl eq_refl eq_refl)as(Sx&Wx).
assert(Next:Step x y/\Rows y ->P(Yj y)).
{ intros(Sy&Wy).
pose proof(YgqQ head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s x y Sx Sy)as St.
exact(Lift y(YI _ _ _ _ Eval Mx)St Wy). }
apply Next.
change((bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage"))=true)in Check.
apply orb_true_iff in Check as[W|W];apply bool_decide_spec in W;subst f;unfold lookup_code in Lookup.
+rewrite(proj1 lookups)in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
pose proof Sx as(Gx&_);destruct(proj1(proj1 Gx))as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(Yzr s x tx(proj1 M)Site Ts)as(tab&k&value&_&Slot&T&_&V).
exact(Journal x y v tab value Site Mx Sx Wx Slot T(Yzb s x key(proj1 M)Addr Site)V Eval).
+rewrite(proj2 lookups)in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
exact(Destroy x y v Site Mx Sx Wx Eval).
- intros y E D B;split;[|exact(YhMZ s y E D B Rs)];exact(YgqV head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor s y M Gs Ls E D B). }
exact(Pt t eq_refl eq_refl eq_refl).
Qed.
End Effects.
End Qc0s.
Module Qc0t.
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
Import Qbk1 Qbk7 Qbjy Qbk4 Qbjz Qc0s Qbjb QblI Qno QA1 Qbja QbO5 QbOM Qas QZ QT Qbk5 Qeu QzU Qvo QaE QQ Qba QJ Qaj QY QN QG Qaz QaT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation clear:= (Yh guestFn_destroy_storage).
Theorem YhMb L input ctxt s0 k head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@Yh2 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let Step:=YTA head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in let Rows:=fun x:state 64 HostMemory.HostMemory=>YbN x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L in let Write:=fun x y=>Step x y/\Yl y tx 32=Yl x tx 32/\Rows y in mapped start ->mapped s ->reached QG.entry_call start clear s ->G s ->Live s ->Rows s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Yaj bs tx ->evaluate(clear,s)=(Some(panSem.Return ret),t) ->Step s t/\Rows t.
Proof.
intros D start G Live Step Rows Write Ms M Site Gs Ls Rs PL Before After Output Array Floor Order Body.
pose proof(proj1(proj1 Gs))as(_&_&_&_&_&_&_&BT&_&_&_&_&Bs&Ts&_).
pose proof Ls as(_& (_&_&_&_& (_&_&_&_&_&_& (_&_&_&_&_&_&J&_) &_) &_) &_).
destruct(Ygqy input ctxt s0 k s clear s bs tx log D Site(reached_root _ _)Bs Ts J BT)as(Key&Gap).
set(P:=fun x:state 64 HostMemory=>forall y:state 64 HostMemory,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Write s y).
assert(Join:forall x y,Write s x ->Write x y ->Write s y).
{ intros x y(A&I&Wx)(B&K&Wy);exact(conj(YgqQ head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s x y A B)(conj(eq_trans K I)Wy)). }
assert(Lift:forall x,mapped x ->Write s x ->P x).
{ intros x Mx W y E Dom B;pose proof W as((Gx&Lx&_) &_).
apply(Join x y W);split.
- exact(YgqV head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After ltac:(lia)Array ltac:(lia)x y Mx Gx Lx E Dom B).
- split;[exact(f_equal(fun m=>m(tx+n2w 32)%w)(f_equal fst E))|].
exact(YhMZ bs pl rows n bo arr tx log buf msg fence first packet address Before After L x y E Dom B(proj2(proj2 W))). }
assert(Pt:P t).
{ refine(clear_rule s t bs tx ret P M Order Key Ts _ _ _ _ Body _).
- intros x y E Dom B Px z E' D' B';exact(Px z(eq_trans E' E)(eq_trans D' Dom)(eq_trans B' B)).
- intros x y v Hit Mx Px K Run;pose proof(Px x eq_refl eq_refl eq_refl)as W;pose proof W as((Gx&Lx&_) &_).
destruct(Ygr1 head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address v Mx Gx Lx PL After ltac:(lia)Array ltac:(lia)Order Gap K Run)as(S&Eq&_).
refine(Lift y(YI _ _ _ _ Run Mx)(Join x y W(conj S(conj Eq _)))).
pose proof Lx as(_& (_&_&_&_&_&_& (hp&old&fresh&warm&H&Al&Lim&_&TF&FM&Top&Fit&_) &_) &_).
pose proof(w2n_lt hp)as Dim.
destruct Order as(Lo&Hi).
destruct(YjU x y(YE bs)v(proj1 Mx)K ltac:(lia)Run)as(Gl&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
exact(YD2 x y bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L Lo Gap After Gl Dom B Keep(proj2(proj2 W))).
- intros x y Mx Px K Run;pose proof(Px x eq_refl eq_refl eq_refl)as W;pose proof W as((Gx&Lx&_) &_&Rx).
destruct(clear_mark head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address Mx Gx Lx After Order K Run)as(S&Eq&_).
refine(Lift y(YI _ _ _ _ Run Mx)(Join x y W(conj S(conj Eq _)))).
exact(proj2(YfxT head x y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address(w2n packet+96)L Mx After Order Gx Rx K Run)).
- intros x y v tab key Hit Mx Px Sl T K Run;pose proof(Px x eq_refl eq_refl eq_refl)as W;pose proof W as((Gx&Lx&_) &Eq&Rx).
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as At.
pose proof(eq_trans Eq Sl)as Slot.
destruct(YgrG start head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key v Ms Gx Lx PL Before After Output Array Floor Slot T K At Run)as(S&Keep&_).
refine(Lift y(YI _ _ _ _ Run Mx)(Join x y W(conj S(conj Keep _)))).
pose proof Rx as(_& (_&_&_& (h0&outer&rws&_&_&Id& (_&Slot0&_) &_) &_& (hp&old&fresh&warm&Lay) &_) &_).
pose proof(proj2 Slot0)as S0;rewrite Slot in S0;injection S0 as Eq0;subst tab.
pose proof(proj2(proj1(proj2 Gx)))as Fields.
pose proof(Fields(Build_record_table 32 20 24 8)_ ltac:(cbn;auto 10)Slot)as High.
rewrite Id in T,High.
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof(Bounds bs 80 ltac:(left;left;left;auto))as(Low&_).
set(builder:=BuilderKeyBuffer buf).
destruct(YgrE x key bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first Mx Before After High T K(Yes0 x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)Lx))as(_&_&_&Ext).
exact(YgtO QG.entry_call start x y key v bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L Ms ltac:(lia)ltac:(lia)Before After At Run T K Rx Ext).
- exact(Lift s M(conj(YgqP head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s s eq_refl Gs Ls)(conj eq_refl Rs))). }
destruct(Pt t eq_refl eq_refl eq_refl)as(S&_&W);exact(conj S W).
Qed.
End Qc0t.
Module Qc0u.
Import SourceSemantics SourceAllocation Parameters.
Import HostMemory.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qjr QaD QcH QfZ QbWG QbjU Qbjc Qno QEb QA1 Qb9E QbkP QZn Qas Qb2 QZ QT QU Qan Qvo Qap QbD QmG QaE Qf8 QQ Qba QbO1 Qai Qct QJ QaU QYv QY QayF QaR QN Qau Qat QG QaT Qae QcU QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YhMc {F} L(start head origin s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key value ret:let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@Yh2 F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in mapped start ->Live origin ->G s ->YbN s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L ->YgqG origin s bs tx msg fence first key -> (forall a,YcI key 32 a ->YD key 32 a) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yl s tx 48=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->reached QG.entry_call start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->YbN t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L.
Proof.
intros G Live Ms(_& (_&_&_&_&_&_&Orig&_) &_) (_& (_&Fields) &_) (prior& (rn&N&Cap&D&Tg&R&O&E&Cv) &Pf)Hash Q Before After Slot T K V At Run.
set(builder:=BuilderKeyBuffer buf).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(owns:=fun b len=>base b len \/(b=key/\len=32)).
assert(Rs:Y7 s bs tx msg fence first owns)by exact(Hash base Orig).
pose proof R as(top&old&fresh&warm&_&_&_&_&_&_&_&_&_&_&_&Tx&_&_&_&Bounds).
pose proof(Bounds bs 80 ltac:(left;left;left;auto))as(Low&_).
destruct(YFv _ _ _ 5%nat(Build_record_table 48 32 32 8)Tx eq_refl)as(q&_& (Dom&_) &_).
pose proof(Fields(Build_record_table 48 32 32 8)tab ltac:(cbn;auto 10)Slot)as Gap.
assert(Rows:YbN s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L).
{ exists prior;split;[exists rn;exact(conj N(conj Cap(conj D(conj Tg(conj R(conj O(conj E Cv)))))))|exact Pf]. }
pose proof(Yfwo start s t 48 tab key value ret bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L Ms ltac:(lia)ltac:(lia)Before After At Run T K V ltac:(cbn;tauto) (conj Dom Slot)Rows ltac:(lia))as Step.
assert(Query:forall hp r,Yn s hp ->Yo r=tab ->YaT s hp r ->YLv hp r key).
{ intros hp r H A Tr.
pose proof(YgqX s bs tx msg fence first owns tab hp r key Rs(or_intror(conj eq_refl eq_refl))Q Slot H A Tr)as K0.
pose proof(proj2(Yf1Q s tab key hp r(Yf1R s tab key K0)H A(proj1 Tr)))as Resident.
exact Resident. }
destruct(Step ltac:(intros hp r H A Tr;rewrite<-A;exact(Query hp r H A Tr)))as((next& (c&Post) &Bound) &_).
exists next;split;[exists c;exact Post|exact Bound].
Qed.
Theorem YhMd L input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec key ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@Yh2 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_account)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->G s ->YbN s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L ->YMT s bs tx msg ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybe start pl ->Yaj bs tx -> (Ycv bs key \/Yci s bs tx msg fence first key) ->Ya s(strlit "addr")key ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Ya9 s child rec ->Yad s child ->Ybi s child msg ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->YbN t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L.
Proof.
intros D start G Live main builder Map Sys Path U P Time Gs Rows Reads PL Before After Output Array Floor Sponge Nibble Order Ready Addr Fr Rlo Gap St Buf Links Body.
pose proof(YaP _ _ _ _ Path)as End;rewrite Body in End;cbn[snd]in End.
destruct Ready as[Sep|Held].
- destruct Reads as(Cache&Idx&_).
pose proof(YpV s bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gs)))as RM.
assert(Mode:Yet s bs tx key).
{ destruct Sep as[LowKey|H];[exact(Yp0 s bs pl rows n bo arr tx log builder msg fence first key(conj RM(conj Cache Idx))LowKey)|now left]. }
destruct(Ygo s bs tx key Idx Mode)as(Kp&Kb).
exact(YgKd input ctxt s0 k s t ret lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L D(reached_trans _ _ _ _ _ _ Sys Path)U P Body ltac:(lia)ltac:(lia)Before After key Kp Kb Addr Rows).
- destruct(YlJ s bs tx msg fence first key Held(proj1(proj2 Reads)))as(Tk&Bk).
exact(Ygrd input ctxt s0 k lower sys s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L key ret D Map Sys Path U P Rows Before After ltac:(lia)Tk Bk Addr Body ltac:(lia)).
Qed.
End Qc0u.
Module Qc0v.
Import Qaa Qan Qb8q.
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
Import QcH QI5 Qbjk Qbjl QbjU QbW0 Qno QA1 QbUq Qup Qbgh QFa Qas QT QU Qmv Qwr Qvo QaE QcB QQ Qac QJ Qab QaR QN Qau QJl Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma YhMe {F}(s t:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo hp top L:let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 F=>YbN x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yn s hp ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->globals t=globals s|+ (strlit "heap_ptr",ValWord top) ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Live s ->Live t.
Proof.
intros builder Live Before After H Al Span Gl D B W(prior& (rn&Facts) &Bound).
set(u:=set_globals(globals s)t).
assert(Lu:Live u).
{ assert(Keep:forall p a,Yn s p ->w2n bs<=w2n a ->w2n a+8<=w2n p ->memory u a=memory s a).
{ intros p a P Low High;rewrite(Ydo s hp p H P)in High;exact(W a Low High). }
destruct(YgKE s u bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Before After(fun _ _=>eq_refl)(fun _ _=>eq_refl)D B(fun p a P Low High _=>Keep p a P Low High) (ex_intro _ prior(conj(ex_intro _ rn Facts)Bound)))as(next& (count&Post) &Floor).
- exists next;split;[exists count;exact Post|exact Floor].
}
assert(E:globals u=globals s)by reflexivity.
refine(YxN u t hp top bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Lu _ _ Before After).
1:constructor;[exact H|unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact Al|exact Span|rewrite Gl,E,FLOOKUP_UPDATE;reflexivity|rewrite Gl,E,FLOOKUP_UPDATE;reflexivity|reflexivity|reflexivity|intros;reflexivity].
intros k I;destruct I as[<-|[<-|[<-|[]]]];rewrite Gl,E,FLOOKUP_UPDATE;reflexivity.
Qed.
Section Hash.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@Yh2 F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.
Theorem YhMf L(s t:state 64 F)ptr len key st pad frontier ret:mapped s ->G s ->Live s ->YbN s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->Yb5 s st pad frontier ->w2n frontier<=w2n pl/\w2n frontier<=w2n YG ->evaluate(Yh guestFn_set_code,s)=(Some(panSem.Return ret),t) ->exists en fin hp,reached(Yh guestFn_set_code)s YiK en/\ mapped en/\G en/\Live en/\YbN en bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L/\ Ya en(strlit "h")hp/\Ya en(strlit "code_len")len/\ Ya en(strlit "code")ptr/\Ya en(strlit "addr")key/\ (forall a,YcI hp 32 a ->YD hp 32 a) /\ YgqG s en bs tx msg fence first hp/\Ygc s en tx msg/\Yr0 s en bs tx msg/\ Yk4 s en/\YFR s en bs tx msg fence first/\ evaluate(YiK,en)=(Some(panSem.Return ret),fin) /\Yj t=Yj fin.
Proof.
intros M Gs Ls Rows Code Len Addr Scratch Low Run.
pose proof(proj1(proj1 Gs))as(hp&os&fs&ws&H&Al&Cap&BT&TF&FM&MF&FH&_).
destruct(Ygqi s t hp len st pad frontier ret M H Cap Len Scratch Run)as(en&fin&Visit&Hash&Narg&Loc&Top&Span&Gl&D&B&W&Updates&End).
set(next:=Yac hp(n2w 32))in*.
assert(Align:aligned 3 next)by exact(YmB _ _).
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a)by(intros a L0 U;apply W;[lia|now left]).
assert(Ge:G en).
{ refine(YgIW head s en bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp next M Gs PL Before ltac:(lia)Output Array Floor H Top Align ltac:(lia)_ _ _ _ D B _).
5:{ intros a[Lo|[E|(_&_&Sfront&_)]]EndA.
- exact(Band a Lo EndA).
- apply Band;[|exact EndA];pose proof(w2n_lt arr);destruct E as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by lia;lia.
- apply W;[lia|now left]. }
all:try intros[];rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(Above:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a)by(intros a L0;apply Band;lia).
pose proof(Ygqh s en bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)hp next Before After H Align ltac:(lia)Gl D B Above Ls)as Le.
destruct(YgqH s en bs pl rows n bo arr tx log builder msg fence first hp next(YpV s bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gs))) (YpV en bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Ge)))H Top Align Span Gl D B Above)as(P&C&R).
pose proof(YhMe s en bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)hp next L Before After H Align ltac:(lia)Gl D B Above Rows)as EnRows.
exists en,fin,hp;refine(conj Visit(conj(path_mapped _ _ _ _ M Visit)(conj Ge(conj Le(conj EnRows(conj Hash(conj Narg(conj _(conj _(conj _(conj P(conj C(conj R(conj _(conj(YgjT s en bs tx msg fence first hp H Above)(conj Updates End)))))))))))))))).
- unfold Ya;rewrite Loc by discriminate;exact Code.
- unfold Ya;rewrite Loc by discriminate;exact Addr.
- intros x(j&Jj& ->);unfold YD.
assert(Fit:w2n hp+32<=dimword 64)by(pose proof(w2n_lt Yy);lia).
rewrite(YoW hp 32 j Fit Jj).
apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia.
- split;[intros a High;apply W;[lia|right;lia]|split].
+intros k I;rewrite Gl;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite FLOOKUP_UPDATE;reflexivity.
+split;[exact D|intros low(p&Ptr&Bound)].
exists next;split;[exact Top|rewrite(Ydo s hp p H Ptr)in Bound;lia].
Qed.
End Hash.
End Qc0v.
Module Qc0w.
Import Qan Qb8q.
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
Import QcH Qc0v Qno QA1 Qbja Qbjn QFa Qas QZ QT QU Qvo QaE QcB QQ Qac QJ QaU Qab QY QN Qau Qat QJl.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Rule.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@Yh2 F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.
Let Step:=YTA head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address.
Let Progress:=YgqS head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address.
Local Abbreviation root:=(Yh guestFn_set_code).
Variable L:list table_instance.
Let Rows:=fun s:state 64 F=>YbN s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L.
Theorem YhMg(s t:state 64 F)ptr len key st pad frontier ret lower:mapped s ->G s ->Live s ->Rows s ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->Yb5 s st pad frontier ->w2n frontier<=w2n pl/\w2n frontier<=w2n YG ->evaluate(root,s)=(Some(panSem.Return ret),t) ->lower<=clock t -> (forall x y v tab desc hash,reached root s(Yh guestFn_jset)x ->mapped x ->Progress s x hash ->(forall a,YcI hash 32 a ->YD hash 32 a) ->Ya x(strlit "t")tab ->Ya x(strlit "key")hash ->Ya x(strlit "value")desc ->Yl x tx 48=panSem.Word tab ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Rows x ->Step x y/\Rows y) -> (forall b x y v hash,(b=Yh guestFn_get_account \/b=Yh guestFn_modify_state_commit) ->reached root s b x ->mapped x ->Progress s x hash ->Ya x(strlit "addr")key ->evaluate(b,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Rows x ->Step x y/\Rows y) ->Rows t.
Proof.
intros M Gs Ls InitialRows Code Len Addr Scratch Low Run Time Publish Account.
destruct(YhMf head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor L s t ptr len key st pad frontier ret M Gs Ls InitialRows Code Len Addr Scratch Low Run)as(en&fin&hp&Visit&Me&Ge&Le&EntryRows&Hash&Narg&Ptr&Key&Words&Own&C&R&High&Preserved&Updates&Back).
pose proof(YgqU head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s en hp Ge Le High Own C R)as Initial.
assert(Ts:FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx)).
{ destruct(proj1(proj1 Ge))as(_&_&_&_&_&_&_&_&_&_&_&_&_&T&_);exact T. }
assert(AfterCall:forall b x y v,reached YiK en b x ->evaluate(b,x)=(Some(panSem.Return v),y) ->reached root s b x/\mapped x/\lower<=clock y).
{ intros b x y v Hit Body;pose proof(reached_trans _ _ _ _ _ _ Visit Hit)as Site.
pose proof(YaP _ _ _ _ Site)as H;rewrite Run,Body in H;cbn[snd]in H.
exact(conj Site(conj(path_mapped _ _ _ _ M Site)(N.le_trans _ _ _ Time H))). }
pose(I:=fun x=>Progress s x hp/\Rows x).
assert(Next:forall x y,I x ->Step x y/\Rows y ->I y).
{ intros x y(Px&X) (E&Y).
exact(conj(YgqT head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s x y hp Px E)Y). }
assert(Move:forall x y,mapped y ->Yj y=Yj x ->I x ->I y).
{ intros x y My E Px;pose proof Px as(((Gx&Lx&_) &_) &_).
apply(Next x y Px);split.
- exact(YgqP head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y E Gx Lx).
- exact(Yc2 x y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L Before After E(proj2 Px)). }
assert(Pfin:I fin).
{ refine(Ygqk en I tx ptr len hp Me Move _ _ _ _ fin ret Ts Hash Ptr Narg Updates(conj Initial EntryRows)).
- intros x(((Gx&_) &_) &_);destruct(proj1(proj1 Gx))as(h&_&_&_&H&A&Cap&_);exists h;auto.
- intros x y p top Mx Frame Keys Keep Px;pose proof Px as(((Gx&Lx&_) &_) &_).
apply(Next x y Px);split.
+exact(YgqR head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor x y p top Mx Gx Lx Frame Keys Keep).
+refine(YxN x y p top bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L(proj2 Px)Frame _ Before After).
intros name InK;apply Keys;destruct InK as[<-|[<-|[<-|[]]]];discriminate.
- intros x y v tab desc Hit T K V Slot Px Body.
destruct(AfterCall _ x y v Hit Body)as(Site&Mx&Ty).
exact(Next x y Px(Publish x y v tab desc hp Site Mx(proj1 Px)Words T K V Slot Body Ty(proj2 Px))).
- intros b x y v Which Hit Inh Px Body.
destruct(AfterCall _ x y v Hit Body)as(Site&Mx&Ty).
exact(Next x y Px(Account b x y v hp Which Site Mx(proj1 Px) (Inh key Key)Body Ty(proj2 Px))). }
destruct(Move fin t(YI _ _ _ _ Run M)Back Pfin)as((Eff&_) &Last);auto.
Qed.
End Rule.
End Qc0w.
Module Qc0x.
Import Qc1 Qd4 Qan.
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
Import QfZ Qbjf Qno QbjQ QA1 Qbjq QbjR Qbja Qc0u Qc0w Qbgg Qas QT QU Qan Qvo Qap QmG QaE QcB QQ Qba Qac Qai QJ QaU QY QN QG QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation root:=(Yh guestFn_set_code).
Theorem YhMh L input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@Yh2 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in let Step:=YTA head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in let Progress:=YgqS head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in let Rows:=fun x:state 64 HostMemory.HostMemory=>YbN x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L in mapped start ->reached QG.entry_call start main sys ->reached main sys root s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->G s ->Live s ->Rows s ->YDC s child rec bs tx msg ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->Yaj bs tx -> (Ycv bs key \/Yci s bs tx msg fence first key) ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->Yb5 s st pad frontier ->w2n frontier<=w2n pl/\w2n frontier<=w2n YG ->evaluate(root,s)=(Some(panSem.Return ret),t) -> (forall x y v hash,reached main sys(Yh guestFn_modify_state_commit)x ->mapped x ->Progress s x hash ->YDC x child rec bs tx msg ->Ya x(strlit "addr")key ->evaluate(Yh guestFn_modify_state_commit,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Rows x ->Step x y/\Rows y) ->Rows t.
Proof.
intros D start G Live main Step Progress Rows Map Sys Path U P Time Gs Ls Initial Child PL Before After Output Array Floor Sponge Nibble OriginHead Order Sep Fr Rlo Gap Code Len Addr Scratch Low Body Commit.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Path))as M.
pose proof(YaP _ _ _ _ Path)as End;rewrite Body in End;cbn[snd]in End.
assert(Keep:forall x h,Progress s x h ->YDC x child rec bs tx msg).
{ intros x h((_&_&Safe&_&_&Replay) &_);exact(YgqD s x child rec bs tx msg Fr Safe Replay Child). }
refine(YhMg head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After ltac:(lia)Array ltac:(lia)L s t ptr len key st pad frontier ret lower M Gs Ls Initial Code Len Addr Scratch Low Body(N.le_trans _ _ _ Time End)_ _).
- intros x y v tab desc hash Hit Mx((Gx&Lx&_) &Hash)Q T K V Slot Run _ Rx.
pose proof(reached_trans _ _ _ _ _ _ Path Hit)as Site.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as At.
destruct(Ygqa start head s x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab hash desc v Map Ls Gx Lx Hash Q PL Before After Output Array Floor Slot T K V At Run)as(Gy&Regions&Records).
pose proof(YhMc L start head s x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab hash desc v Map Ls Gx Rx Hash Q Before After Slot T K V At Run)as Ry.
pose proof Ry as(next& (rn&State) &Bound).
assert(Ly:Live y)by(exists next;split;[exists rn,L;exact State|exact Bound]).
destruct(YgqC start x y bs pl rows n bo arr tx log buf msg fence first packet address 48 tab hash desc v Map Lx Before After ltac:(cbn;tauto)Slot T K V At Run)as(Safe&Replay&Preserved).
split;[|exact Ry].
exact(conj Gy(conj Ly(conj(YHs x y Safe)(conj Regions(conj Records Replay))))).
- intros b x y v h Which Hit Mx Px Key Run Ty Rx.
pose proof(reached_trans _ _ _ _ _ _ Path Hit)as Site.
pose proof(Keep x h Px)as Cx.
destruct Which as[->| ->];[|exact(Commit x y v h Site Mx Px Cx Key Run Ty Rx)].
destruct Cx as(St&Buf&Links&Reads);destruct Px as((Gx&Lx&_&Pass&_) &_).
assert(Ready:Ycv bs key \/Yci x bs tx msg fence first key).
{ destruct Sep as[K|K];[now left|right;exact(Yca s x bs tx msg fence first key Pass K)]. }
split.
+exact(proj1(Ygqn input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec key v D Map Sys Site U P Time Gx Lx Reads PL Before After ltac:(lia)Array ltac:(lia)Sponge Nibble OriginHead Order Ready Key Fr Rlo Gap St Buf Links Run)).
+exact(YhMd L input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec key v D Map Sys Site U P Time Gx Rx Reads PL Before After ltac:(lia)Array ltac:(lia)Sponge Nibble Order Ready Key Fr Rlo Gap St Buf Links Run).
Qed.
End Qc0x.
Module Qc0y.
Import Qc1 Qd4 Qan Qb8q.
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
Import QaD Qbjw Qc0s QfZ Qno QbjQ QA1 Qbju QbjR Qbja Qc0x Qbgg Qas QZ QT QU Qan Qvo Qap QmG QaE QcB QQ Qba Qai QJ QY QayF QN QG QaT QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YhMi {F} L(start head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key value ret:let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=fun u:state 64 F=>YbN u bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L in mapped start ->G s ->Live s -> (Ycv bs key \/Yci s bs tx msg fence first key) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Yl s tx 16=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->reached QG.entry_call start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->Live t.
Proof.
intros G Live Ms Gs(prior& (rn&N&C&D&Tg&R&O&E&Cv) &Pf)Sep PL Before After Bo Arr Floor Slot T K V At Run.
set(builder:=BuilderKeyBuffer buf).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Own:base log YP)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof(proj2(proj1(proj2 Gs)))as Fields.
assert(Rows:YbN s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L).
{ exists prior;split;[exists rn;exact(conj N(conj C(conj D(conj Tg(conj R(conj O(conj E Cv)))))))|exact Pf]. }
pose proof R as(h0&_&fresh0&_&_&_&_&_&_&_&_&_&_&_&_&Tx&_&_&_&Bounds).
pose proof(Bounds bs 80 ltac:(left;left;left;auto))as(Low&_).
destruct(YFv _ _ _ 1%nat(Build_record_table 16 20 24 32)Tx eq_refl)as(q&_& (Dom&_) &_).
pose proof(Fields(Build_record_table 16 20 24 32)tab ltac:(cbn;auto 10)Slot)as Gap.
destruct(Ygqu start s t 16 tab key value ret bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L Ms ltac:(lia)ltac:(lia)Before After At Run T K V ltac:(cbn;tauto) (conj Dom Slot)Rows ltac:(lia) (fun h a=>account_query s bs tx msg fence first base tab h a key R Fields Sep Slot))as((last& (c&PostLive) &Bound) &_).
exists last;split;[exists c;exact PostLive|exact Bound].
Qed.
Local Abbreviation root:=(Yh guestFn_set_code).
Theorem YhMj L input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@Yh2 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in let Step:=YTA head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in let Progress:=YgqS head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in let Rows:=fun x:state 64 HostMemory.HostMemory=>YbN x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L in mapped start ->reached QG.entry_call start main sys ->reached main sys root s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->G s ->Live s ->Rows s ->YDC s child rec bs tx msg ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->Yaj bs tx -> (Ycv bs key \/Yci s bs tx msg fence first key) ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->Yb5 s st pad frontier ->w2n frontier<=w2n pl/\w2n frontier<=w2n YG ->evaluate(root,s)=(Some(panSem.Return ret),t) -> (forall x y v,reached main sys(Yh guestFn_destroy_storage)x ->mapped x ->G x ->Live x ->Rows x ->YDC x child rec bs tx msg ->evaluate(Yh guestFn_destroy_storage,x)=(Some(panSem.Return v),y) ->Step x y/\Rows y) ->Rows t.
Proof.
intros D start G Live main Step Progress Rows Map Sys Path U P Time Gs Ls Initial Child PL Before After Output Array Floor Sponge Nibble OriginHead Order Sep Fr Rlo Gap Code Len Addr Scratch Low Body Destroy.
refine(YhMh L input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret D Map Sys Path U P Time Gs Ls Initial Child PL Before After Output Array Floor Sponge Nibble OriginHead Order Sep Fr Rlo Gap Code Len Addr Scratch Low Body _).
intros en fin rv hash Site Me((Ge&Le&_&ToEntry&_) &_)Ce Ke Run _ Entry.
assert(Keep:forall x,Step en x ->YDC x child rec bs tx msg).
{ intros x(_&_&Safe&_&_&Replay);exact(YgqD en x child rec bs tx msg Fr Safe Replay Ce). }
refine(YhMa head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After ltac:(lia)Array ltac:(lia)L en fin key rv Me Ge Le Entry Ke Run _ _).
- intros x y v tab value Hit Mx Sx Rx Slot T K V Eval.
pose proof Sx as(Gx&Lx&_&ToJournal&_).
assert(Ready:Ycv bs key \/Yci x bs tx msg fence first key).
{ destruct Sep as[K0|K0];[now left|right].
exact(Yca en x bs tx msg fence first key ToJournal(Yca s en bs tx msg fence first key ToEntry K0)). }
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Here.
pose proof(reached_trans _ _ _ _ _ _ Sys Here)as At.
pose proof(YhMi L start head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key value v Map Gx Rx Ready PL Before After Output Array Floor Slot T K V At Eval)as Ry.
destruct(Ygqw start head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key value v Map Gx Lx Ready PL Before After Output Array Floor Slot T K V At Eval)as(Gy&Ly&Regions&Records).
destruct(YgqC start x y bs pl rows n bo arr tx log buf msg fence first packet address 16 tab key value v Map Lx Before After ltac:(cbn;tauto)Slot T K V(reached_trans _ _ _ _ _ _ Sys Here)Eval)as(Safe&Replay&Preserved).
split;[|exact Ry].
exact(conj Gy(conj Ly(conj(YHs x y Safe)(conj Regions(conj Records Replay))))).
- intros x y v Hit Mx Sx Rx Eval;pose proof Sx as(Gx&Lx&_).
exact(Destroy x y v(reached_trans _ _ _ _ _ _ Site Hit)Mx Gx Lx Rx(Keep x Sx)Eval).
Qed.
End Qc0y.
Module Qc0z.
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
Import Qc0t Qno QA1 Qc0y Qc0r QT Qcs Qan QaE QQ Qba Qai QJ QY QN QG QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YhMk input ctxt s0 k lower sys head s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@Yh2 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->Yaj bs tx -> ~YhMX head s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec.
Proof.
intros D start G Live main Map Sys Path U P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order(x&y&rv&hp&len&key&L&At&Mx&Gx&Cx&Fr&Rlo&Gap&Ready&Code&Len&Addr&Scratch&Body&Rows&Lost).
pose proof Rows as(prior& (rn&State) &Bound).
assert(Lx:Live x)by(exists prior;split;[exists rn,L;exact State|exact Bound]).
apply Lost.
refine(YhMj L input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec hp len key YcZ YcY YG rv D Map Sys(reached_trans _ _ _ _ _ _ Path At)U P Time Gx Lx Rows Cx PL Before After Output Array Floor Sponge Nibble OriginHead Order Ready Fr Rlo Gap Code Len Addr Scratch(conj Sponge(N.le_refl _))Body _).
intros a b v Site M Ga La Ra _ Run.
exact(YhMb L input ctxt s0 k head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address v D Map M(reached_trans _ _ _ _ _ _ Sys Site)Ga La Ra PL Before After Output Array Floor Order Run).
Qed.
End Qc0z.
Module Qc10.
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
Import HostMemory.
Import asm.
Import extra.
Import QuV Qbh4 Qno QA1 Qbh0 QbRJ Qdl Qup QXj QbjR Qbgg Qas QZ QT Qcs Qan QaG QaE QQ Qba Qac Qai QJ Qab QY QN QG QdZ Qc0r Qvo Qc0z.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YhMl input ctxt s0 k lower sys head before s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@Yh2 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->Yaj bs tx ->YcA bs tx msg fence first s child ->Yl s child 112=panSem.Word message ->Yv8 s child rec ->YEE bs pl rows n bo arr tx log buf msg fence first s ->Ytb before s child rec parent prev(n2w 2)message rest ->Yj en=Yj s ->G s ->Live s ->returned_deposit s en mid child message ->forall L,YbN s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L ->YbN mid bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg(_&_&sp&_&_&Sp&Low&_) (J&ev&r&p&pr&kind&m&Stack&_) (_&_&_&Fc&Rlo&Rhi&Above&Fp&Top&A&Cur&Link)Frame Gs Ls Ret L Source.
pose proof(YzM bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)s en Frame Ls)as Le.
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Frame Gs)as Ge.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Path))as M.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Frame;exact M).
pose proof(f_equal(@memory _ _)Frame:memory en=memory s)as Mem.
pose proof(f_equal(@globals _ _)Frame:globals en=globals s)as Gl.
pose proof Stack as(Ev&Rc0&_);unfold YF in Ev,A;rewrite A in Ev;injection Ev as<-.
rewrite Cur in Rc0;injection Rc0 as<-.
pose proof(YRL s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first J)as Reads.
assert(Child:YDC s child rec bs tx msg).
{ split;[exact Stack|split;[|split;[|exact Reads]]].
- destruct J as(_&_& (e&rr&_&_& (E&_) &B)).
unfold YF in E;rewrite A in E;injection E as<-;exact B.
- destruct J as(_& (e&rr&a&b&_&_&_& (E&_) &_&_&Links) &_).
unfold YF in E;rewrite A in E;injection E as<-;exact Links. }
pose proof(YgqD s en child rec bs tx msg Fc(YHs s en(Ynq s en Frame)) (YAX s en bs tx msg Frame)Child)as Ce.
assert(Loce:YcA bs tx msg fence first en child)by exact(Yfh bs tx msg fence first s en child Frame Loc).
apply NNPP;intro Lost.
apply(YhMk input ctxt s0 k lower sys head s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec D Map Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order).
exact(YhMY input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message sp D Map Base Sys Path Unp P Time Me Ge Le Ce PL Before After Output Array Floor Sponge Nibble Order Loce ltac:(unfold Yl;rewrite Mem;exact Msg)Fc Rlo Rhi ltac:(rewrite Gl;exact Sp)Low Ret Frame(ex_intro _ L(conj Source Lost))).
Qed.
End Qc10.
Module Qc11.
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
Import QbxT Qbxm Qbxo Qbxn QZ QCd Qag QU QXI Qcu Qcs QtL QzB Qap QbI QaG QL2 QQ QvD QJ Qab QN QcL Qbxw Qbxx.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example release_writes_checked:YqZ Yj3=true.
Proof. vm_compute;reflexivity. Qed.
Import QbyA Qbxm Qby8 Qbxo Qby0 Qbxn Q9a QbjE QbOs QbOt Qas QZ QCd QU QDD QXI Qmt Qap QaG QrX QQ QN Q74 QbcV Qey QY5 QA1 QfB Qbxw Qbxv QbjM Qbc1 Qc0m Qc0l Qc07 Qc06 QbRL QaE.
Section Older.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Context(origin:S)(parked:word 64).
Local Abbreviation Good:=(fun t:S=>packet_live origin t parked bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo).
Lemma YhMm(en s last:S)result parent prev child empty:mapped s ->YF s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->reached Qcs.finish_body en YeJ s ->YH parent -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(YeJ,s)=(Some result,last) -> (forall p x v o,Yj x=Yj s ->Ya x(strlit "child")child -> ((Yl s child 160<>panSem.Word(n2w 0) /\p=YjW) \/ (Yl s child 160=panSem.Word(n2w 0) /\p=YxR)) ->reached Qcs.finish_body en p x ->evaluate(p,x)=(o,v) -> (o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good v) ->Good last.
Proof.
intros M A Cur K Child Empty At Fr Result Dispatch Account.
assert(Split:exists t r,evaluate(Yj4,s)=(r,t) /\ ((r=None/\evaluate(Yj3,t)=(Some result,last) /\exists rv,result=panSem.Return rv) \/ (r=Some result/\t=last/\exists exn,result=Exception(strlit "EvmErr")exn))).
{ change(evaluate(Seq Yj4 Yj3,s)=(Some result,last))in Dispatch.
rewrite evaluate_eqn in Dispatch;cbn[evaluate_body]in Dispatch;rewrite fix_clock_evaluate in Dispatch.
destruct(evaluate(Yj4,s))as[[q|]t]eqn:Pref in Dispatch.
- injection Dispatch as -> ->;destruct Result as[(rv& ->)|(exn& ->)].
+exfalso;exact(YiM Yj4 eq_refl _ _ _ Pref).
+exists last,(Some(Exception(strlit "EvmErr")exn));split;[exact Pref|].
right;split;[reflexivity|split;[reflexivity|now exists exn]].
- destruct Result as[(rv& ->)|(exn& ->)].
+exists t,None;split;[exact Pref|left;split;[reflexivity|split;[exact Dispatch|now exists rv]]].
+exfalso;exact(YnA Yj3 ltac:(unfold Ynh;cbn[List.In];tauto)t last exn(proj1(YI _ _ _ _ Pref M))Dispatch). }
destruct Split as(t&r&Run&Cases).
pose proof Run as Prefix.
assert(Flow:r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)).
{ destruct Cases as[(H&_)|(-> &_&exn& ->)];[now left|right;now exists exn]. }
destruct(YhGu Qcs.finish_body en s t child empty r At K Child Empty Run Flow)as(p&v&C&CasesP&Site&Arm&Frame).
pose proof(Account p(set_var(strlit "empty")(ValWord empty)s)v r eq_refl C CasesP Site Arm Flow)as Live.
pose proof(frozen_frame bs pl rows n bo arr tx log buf address msg fence first lo Before After origin v t parked Frame Live)as Lt.
destruct Cases as[(-> &Release&rv&Return)|(_& -> &_)];[|exact Lt].
assert(Ev:YF t parent).
{ unfold YF;rewrite(Yao _ _(proj1 active_writer_table)(Yj4,s)(proj1 M)dispatch_before_release_check None t Run);exact A. }
exact(YhMP bs pl rows n bo arr tx log buf address msg fence first lo Before After origin parked t last parent _(YI _ _ _ _ Run M)Fr Ev Release Lt).
Qed.
Theorem YhMn(head u v:S)child parent previous o cell dir floor packet stop:let builder:=BuilderKeyBuffer buf in mapped u ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->YeN u parent previous bs pl rows n bo arr tx log builder msg fence first ->YmA u parent previous ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u ->Ycx u bs tx msg fence first[(parent,previous)] ->YcG u parent previous ->YLj u parent bs pl rows n bo arr tx log builder msg fence first ->Ywe u parent fence ->evaluate(YxR,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->packet_live u u parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->Good u ->Good v.
Proof.
intros builder Mu Fr Low Gap Above Ch Iu Bank Pl Bo Gu Cu Pu Logs Fu Arm Ok Current Prior.
pose proof(YfzS u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu)as Sites.
rewrite create_success_structure in Arm.
destruct(Yqn Ydt YJJ _ _ _ ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (proj1 Mu)Arm Ok)as(c&Succ&Tail).
destruct(YfzP head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(_&Ic&Fields).
assert(Bc:YmA c parent previous).
{ apply(YBq u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold YB3;cbn in Hit|- *;tauto. }
pose proof(YI _ _ _ _ Succ Mu)as Mc.
refine(YhMN origin c v parked parent previous o bs pl rows n bo arr tx log buf address msg fence first lo Before After Mc Fr Low Gap Bc Ic Tail Ok _).
exact(YhL8 origin u c child parent previous bs pl rows n bo arr tx log buf address msg fence first lo parked Mu Fr Above Ch Iu Cu Pu Logs Fu After Current Prior Succ).
Qed.
End Older.
End Qc11.
Module Qc12.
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
Import QcD Qju Q2k Qhe Qe5 QbSh Qbh0 Q5D QXj QbOf QE5 Qas QZ Qvo QbRL Qmj Qaa Qap QfB QaG Qey QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Lemma YhMo {F}(s mid:state 64 F)parent prev:YH parent ->YcG s parent prev -> (forall a,w2n prev+104<=w2n a ->memory mid a=memory s a) ->forall b len,YcF mid parent b len ->YcF s parent b len.
Proof.
intros(Floor&Roof&_) (tab&k&n&o&cap&size&stride&Tab&_& (A&B&C&D&E) & (l&data&count&max&L&_&_&Room&_) &Lower&Above&_)Keep b len Alloc.
specialize(Above l L).
change(w2n parent+280<=2965299200)in Roof.
assert(High:forall p i,w2n prev+104<=w2n p ->w2n p+i<=w2n parent+280 ->Yl mid p i=Yl s p i).
{ intros p i H Bound;unfold Yl;apply Keep.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Alloc as[T|(l' &z&P&Data&Cap&Small&Heap& ->)].
- left;refine(YDb s mid parent tab b len Tab _ _ T).
+apply(High parent 136);lia.
+intros i Ii;apply(High tab i);destruct Ii as[<-|[<-|[<-|[<-|[]]]]];lia.
- rewrite High in P by lia;rewrite L in P;injection P as<-.
rewrite High in Data,Cap by lia;right;exists l,z;auto 8.
Qed.
Lemma YhMp {F}(start s mid:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb parent:let builder:=BuilderKeyBuffer buf in let Rows:=fun y L=>YbN y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in let Layout:=fun y=>storage_layout start y bs pl rows n bo arr tx log buf address msg fence first lo kb in let Packet:=fun y=>packet_live y y parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in Layout s ->Packet s -> (exists ws item,Yay s ws item/\Ycm mid ws bs/\YlC pl bs msg item/\ YbV mid ws item kb bs pl rows n bo arr tx log builder msg fence first) -> (forall b len,YcF mid parent b len ->YcF s parent b len) -> (forall L,Rows s L ->Rows mid L) ->Layout mid/\Packet mid.
Proof.
intros builder Rows Layout Packet(ws&item&L&Work&PW&Placed&Loc&C&Gap&Old)Live(w&q&Cache&P&_&New)Back Step.
destruct(live_cache_unique s ws item w q(proj1 C)Cache)as(-> & ->).
split.
- exists ws,item,L;exact(conj Work(conj PW(conj P(conj Loc(conj New(conj Gap(Step L Old))))))).
- destruct(YN6 s s parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo Live)as(R&RR&Away).
refine(Y8k mid parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo R(Step R RR)_).
intros r I b len c k A;exact(Away r I b len c k(Back b len A)).
Qed.
Lemma YhMq {F}(start before s mid:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb child rec parent prev message rest:let builder:=BuilderKeyBuffer buf in let Rows:=fun y L=>YbN y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in let Layout:=fun y=>storage_layout start y bs pl rows n bo arr tx log buf address msg fence first lo kb in let Packet:=fun y=>packet_live y y parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in YEE bs pl rows n bo arr tx log buf msg fence first s ->Ytb before s child rec parent prev(n2w 2)message rest -> (forall a,w2n rec<=w2n a ->Ygkk child a ->memory mid a=memory s a) ->Layout s ->Packet s -> (exists ws item,Yay s ws item/\Ycm mid ws bs/\YlC pl bs msg item/\ YbV mid ws item kb bs pl rows n bo arr tx log builder msg fence first) -> ~(Layout mid/\Packet mid) ->exists L,Rows s L/\~Rows mid L.
Proof.
intros builder Rows Layout Packet Parked Return High LayoutS Live Cache Lost.
destruct Parked as(Joint&ev&r&p&pr&tag&m&Stack&Link&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&Chain&Pk&Logs&FloorL&Rlog).
destruct Return as(_&_&_&Fc&Rlo&Rhi&Ahead&Fp&Top&A&R&EnLink).
pose proof Stack as(Ev0&Cur0& (ew&Empty) &Stack0);unfold YF in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&_).
pose proof EnLink as(L0&L8&_).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
apply NNPP;intro None;apply Lost.
refine(YhMp start s mid bs pl rows n bo arr tx log buf address msg fence first lo kb parent LayoutS Live Cache(YhMo s mid parent prev Fr Pk _)_).
- intros a H;apply High;[lia|apply YOe;[exact Fc|right;lia]].
- intros L At;apply NNPP;intro Bad;exact(None(ex_intro _ L(conj At Bad))).
Qed.
End Qc12.
Module Qc13.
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
Import HostMemory.
Import asm.
Import extra.
Import QuV QbjO Qbh5 Qno Qbsu Qbsy QA1 Qbh0 QbRJ Qdl Q5D QI8 Qbgz Q9a QbjE QXj Qb5 Qas QZ QT Qcs Qan Qaa QaG QrX QaE QQ QL9 QPW Qba Qai QJ Qab QaS QtD QaR QN Qdu QG Qa2 QdZ Qby9 Qap QtL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qc10 Qc06 Qc11 Qc07 Qc12 QbRL.
Theorem YhMr input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest parked:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@Yh2 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->Yaj bs tx ->YcA bs tx msg fence first s child ->Yl s child 112=panSem.Word message ->Yv8 s child rec ->YEE bs pl rows n bo arr tx log buf msg fence first s ->Ytb before s child rec parent prev(n2w 2)message rest ->YS8 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result ->YmA s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence -> ((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->G s ->Live s ->let Frozen:=fun p y=>packet_live s y p bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)in Frozen parent s ->Frozen parked s ->Frozen parked z.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg Exclusion Parked Return Normal Bank Pl Bo Flow Gs Ls Frozen Current Prior.
destruct(Yh7y input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg Exclusion Parked Return Normal)as(mid&u&last&ChildPay& (sn&_&Frame&_&_&_&_&Ret) &LowCells&Domain&Grow&Gm&Lm& (St&Bm&Links&Reads) &Zero&Mid&Records&Replay&High&Keys&At&Cu&Ku&Mu&U&Dispatch&End&Mark&Buffer&Initial).
pose proof(YhMl input ctxt s0 k lower sys head before s sn mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg Exclusion Parked Return Frame Gs Ls Ret)as Rows.
destruct Parked as(Joint&ev&r&p&pr&tag&m&Stack&Link&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&Chain&Pk&Logs&FloorL&Rlog).
destruct Return as(_&_&_&Fc&Rlo&Rhi&Ahead&Fp&Top&A&R&EnLink).
pose proof Stack as(Ev0&Cur0& (ew&Empty) &Stack0);unfold YF in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&_).
pose proof EnLink as(L0&L8&_).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)by(intros a H L;exact(High a ltac:(lia)(YOe child a Fc(or_intror L)))).
set(builder:=BuilderKeyBuffer buf)in*.
pose proof(YpV mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
pose proof(Yg6H mid child rec bs pl rows n bo arr tx log builder msg fence first Tables(proj1(proj1(proj2 Gm)))Reads Fc Rlo Rhi St Bm Links)as Jm.
assert(Um:mapped u)by(change(mapped(Yj u));rewrite U;exact Mid).
assert(Mem:memory u=memory mid)by exact(f_equal(@memory _ _)U).
assert(Slot:forall i,i<=232 ->Yl mid parent i=Yl s parent i).
{ intros i L;unfold Yl;apply Hi;destruct Fr as(H&EndP&_);rewrite Yq by(assert(DimBound:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:YX7 mid parent).
{ apply(YdfF s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(YTf mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first St ltac:(lia)Placed(proj1 Jm))as Idx.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h&o&f&w&_&_&Cap&_&_&_&MF&FH&_).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite(f_equal(@globals _ _)U:globals u=globals(YfY mid parent prev)).
unfold YfY;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE,Keys by(cbn;tauto);exact Empty. }
assert(Fu:Yl u child 160=panSem.Word(n2w 0)).
{ unfold Yl;rewrite Mem;exact Zero. }
refine(frozen_frame bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Before After s last z parked(eq_sym End)_).
refine(YhMm bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Before After s parked s u last result parent prev child ew Um(proj1 Initial) (proj1(proj2 Initial))Ku Cu Eu At Fr Flow Dispatch _).
intros p0 x y o Eq Name Which Seen Arm Ok.
destruct Which as[(Ne&_)|(_& ->)];[contradiction|].
pose proof(eq_trans Eq U)as X.
assert(Mx:mapped x)by(change(mapped(Yj x));rewrite Eq;exact Um).
assert(MemX:memory x=memory mid)by exact(f_equal(@memory _ _)X).
assert(Ix:YeN x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Rx:YmA x parent prev).
{ apply(YBq s x parent prev);[|exact Bank].
intros i I;unfold Yl;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Dom:memaddrs x=memaddrs mid)by exact(f_equal(@memaddrs _ _)X).
assert(Byte:be x=be mid)by exact(f_equal(@be _ _)X).
assert(Names:forall name,List.In name(Yag true::Yjt) ->FLOOKUP(globals x)name=FLOOKUP(globals mid)name).
{ intros name InK;rewrite(f_equal(@globals _ _)X:globals x=globals(YfY mid parent prev)).
unfold YfY;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yjt,Ynv in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gx:G x).
{ eapply YwU;[exact Mid|exact Dom|exact Byte|intros;apply Names;now right|apply Names;now left|intros;now rewrite MemX|exact Gm]. }
pose proof(YgkS s u x _ _ _ _ _ _ _ Eq Initial)as Ix0.
assert(GrowX:forall low,YaJ low(globals s) ->YaJ low(globals x)).
{ intros low Bound;destruct(Grow low Bound)as(h&H&B);exists h;rewrite Names by(right;now left);auto. }
destruct(YgqA s x bs tx msg fence first parent prev Fr(eq_trans Dom Domain)GrowX(proj1(proj2(proj2(proj2 Ix0))))Chain Pk Rlog ltac:(intros a H;rewrite MemX;apply Hi;lia)ltac:(intros b len Rel a C W;rewrite MemX;destruct Chain as(owns&Rt&Seg);destruct(Seg parent prev(or_introl eq_refl)b len Rel)as(O&Lb);exact(LowCells owns Rt b len O Lb a C)))as(Cx&Px&Lx).
pose proof Tables as(h&os&fs&ws&_&_&_&_&_&FM&_).
destruct(YfzT x bs pl rows n bo arr tx log builder msg fence first parent prev Fr Px FM ltac:(lia)Lx)as(Own&Fl).
assert(Move:forall p,Frozen p s ->Frozen p x).
{ intros q LiveQ.
destruct(YN6 s s q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ LiveQ)as(L&Rq&Sep).
refine(YhLB bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Before After s mid x q Dom Byte _ _(YhL7 s mid q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L(Rows L Rq)Sep)).
- intros key InK;rewrite(f_equal(@globals _ _)X:globals x=globals(YfY mid parent prev)).
unfold YfY;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
destruct InK as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];reflexivity.
- intros;now rewrite MemX. }
refine(YhMn bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Before After s parked head x y child parent prev o cell dir floor packet stop Mx Fr Low Gap Above Name Ix Rx Pl Bo Gx Cx Px Own Fl Arm Ok _(Move parked Prior)).
destruct(Move parent Current)as(prior&St0&Fl0&Apart).
exists prior;split;[exact St0|split;[exact Fl0|]].
intros h0 q P0 Rq Reg b len d j Alloc.
refine(Apart h0 q P0 Rq Reg b len d j(YhMo s x parent prev Fr Pk _ b len Alloc)).
intros a W;rewrite MemX;apply Hi;lia.
Qed.
End Qc13.
Module Qc14.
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
Import HostMemory.
Import asm.
Import extra.
Import Qbso QI5 Qbh5 Qno QA1 Qbh0 Qdl Qup Q9a QXj QcE QZ QT Qcs Qan Qaa QaG QaE QQ Qba Qai QJ QN QG QdZ Qad QbyH QbmR QbS0 QbZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qc13 QbRL Qas.
Theorem YhMs input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest parked:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@Yh2 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->Yaj bs tx ->Yb4 start before ->Yk4 before s ->Ygc before s tx msg ->Ycb before s bs tx msg fence first ->YcA bs tx msg fence first before child ->Yl before child 112=panSem.Word message ->YEE bs pl rows n bo arr tx log buf msg fence first s ->Ytb before s child rec parent prev(n2w 2)message rest ->YS8 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result ->YmA s parent prev ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence -> ((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->G s ->Live s ->let Frozen:=fun p y=>packet_live s y p bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)in Frozen parent s ->Frozen parked s ->Frozen parked z.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass Loc Msg Parked Return Normal Room Pl Bo Flow Gs Ls Frozen Current Prior.
pose proof Return as((Ev&Cur&_) &_&_&Fr&_).
destruct Bank as(e&r&tail&root&stack& ((A&C&_) &Ex&_) &_).
unfold YF in A;rewrite Ev in A;injection A as<-.
rewrite Cur in C;injection C as<-.
destruct Protection as(High&Keys&_).
assert(WordKeep:forall i,i<=232 ->Yl s child i=Yl before child i).
{ intros i Small;unfold Yl;apply High.
destruct Fr as(Lo&Hi&_);change(w2n Yy)with scratchStart.
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yq by lia;lia. }
assert(LocS:YcA bs tx msg fence first s child).
{ refine(Yghw bs tx msg fence first before s child _ _(WordKeep 112 ltac:(lia))Loc).
- intros owns R;exists owns;exact(conj(Pass owns R)(fun _ _ I=>I)).
- split;[exact(proj1 Calls)|intros a Bound;apply High].
change(w2n Yy)with scratchStart;pose proof(proj1 Fr);lia. }
refine(YhMr input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest parked D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order LocS(eq_trans(WordKeep 112 ltac:(lia))Msg)_ Parked Return Normal Room Pl Bo Flow Gs Ls Current Prior).
destruct Ex as(b&cap&top&B&K&T&H).
exists b,cap,top;rewrite !WordKeep by lia;rewrite Keys by(cbn;tauto);auto.
Qed.
End Qc14.
Module Qc15.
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
Import Qoa Qbw9 QbSK QmB QbSI QA1 QbgI Qbkg Qup QXj Qas Qmj QaG Qab Qey QN Qa2 Qs7 Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QkM QaR QbZ.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhMt(start x en:S)child rec parent prev kind message rest bs pl rows n bo arr tx log buf address msg fence first lo:Ygn start bs pl rows n bo arr tx log buf address msg fence first lo x ->Yfn bs tx msg fence first x ->Ytb x en child rec parent prev kind message rest ->Yk4 x en ->Ycb x en bs tx msg fence first ->forall p pr,List.In(p,pr)((parent,prev)::rest) ->Y7 en bs tx msg fence first(YcF en p).
Proof.
intros(Head&_)Ready Target Hentry Pass.
destruct(Yox bs tx msg fence first x x eq_refl Ready)as(_&_&Fields&_).
pose proof(proj1 Target)as Ch.
destruct Target as(_&_&_&_&Floor&Gap&Above&Fp&_).
destruct Head as(((c&r&frames&root&stack& ((Ec&Rc&_) &_) &N&Sp&_) &Per) &ReservedFrames).
pose proof Ch as(Ach&Rch&Sch).
unfold YF in Ec,Ach;rewrite Ach in Ec;injection Ec as<-;rewrite Rch in Rc;injection Rc as<-.
pose proof(YmQ _ _ _ _ Sp _(proj2(proj2 Ch)))as Eq;injection Eq as Eq;subst frames.
destruct(Per child rec _ Ch)as((l&_& (_&Tl&_) &_) &_).
intros p pr I.
destruct(YhEP p pr rec _ I)as(childrec&Id).
destruct(Fields childrec p(ex_intro _ child(ex_intro _ rec(ex_intro _((parent,prev)::rest) (conj Ch Id)))))as((_&_&Logx) &_).
assert(Single:Ycx x bs tx msg fence first[(p,pr)]).
{ destruct(ReservedFrames child rec _ Ch)as(owns&Rt&R);exists owns;split;[exact Rt|].
intros q h[Eq0|[]];injection Eq0 as<- <-;exact(R p pr(or_intror I)). }
pose proof(Ygs7 x bs tx msg fence first p pr[]Single Logx)as Own.
destruct(Ymh _ _ _ _ _ N p pr I)as(AboveP&Fr).
assert(Hi:Yp3 x en child).
{ intros a H;apply(proj1 Hentry);change(w2n Yy)with scratchStart;lia. }
pose proof(Y54 x en child p pr Hi Fr AboveP(Tl p pr I))as Back.
exact(Yen en bs tx msg fence first _ _ Back(Pass _ Own)).
Qed.
End Qc15.
Module Qc16.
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
Import QbjH Qbh5 Qbsh Qbso Qbh0 QbRJ Q5D Qup Qbgz Q9a QbjE QXj Qas QZ Qaa QaG QbD QrX QoL QQ QL9 QPW Qct Qab QaR QN Qa2 QdU Qbxm Qbxn Qbxy Qby9 Qap QtL Qbxw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qc0n Qc11 Qc0l Qc07 Qbmf QbRL QaE QU QjO QvD Qbh4 QJ Qcs.
Theorem YhMu(before s z head:S)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address child rec parent prev message result rest parked:mapped s ->YmA s parent prev ->YEE bs pl rows n bo arr tx log buf msg fence first s ->Ytb before s child rec parent prev(n2w 2)message rest -> ((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->Yh7j head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result -> ~YS8 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->let Good:=fun v:S=>packet_live s v parked bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)in(forall en mid,reached Qcs.finish_body s YcH en ->Yj en=Yj s ->Ya en(strlit "kind")(n2w 2) ->Ya en(strlit "child")child ->evaluate(YcH,en)=(None,mid) ->Ya en(strlit "msg")message -> ~returned_deposit s en mid child message ->Good mid) ->Good z.
Proof.
intros M Bank(Joint&ev&r&p&pr&k&m&Stack&Link&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&_&Pk&_) (_&_&_&Fc&Rlo&Rhi&Ahead&Fp&Top&A&R&EnLink)Flow(en&mid&Path&Frame&K&Ch&Ms&Pre&Le&Ge&Failed)Fail.
pose proof Stack as(Ev0&Cur0& (ew&Empty) &Pl);unfold YF in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&_).
pose proof EnLink as(L0&L8&_).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
destruct(Failed Fail)as(ChildPay&Gm&Protection&Records&Flag&Pres&Replay&u&last&At&Cu&Ku&Mu&U&Dispatch&End&Mark&Buffer&Initial).
assert(NoDep:~returned_deposit s en mid child message).
{ intro Dep;apply Fail;exists en,mid;refine(conj Path(conj Frame(conj K(conj Ch(conj Ms(conj Pre(conj Le(conj Ge(conj Dep _))))))))).
intro Unused;exists u,last;exact(conj At(conj(proj1 Initial)(conj(proj1(proj2 Initial))(conj Cu(conj Ku(conj Mu(conj U(conj Dispatch(conj End(conj Mark Buffer)))))))))). }
pose proof(Ygl3 s en mid child Frame Protection)as Safe.
pose proof Safe as(Keep&Keys).
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)by(intros a H L;exact(Keep a H(YOe child a Fc(or_intror L)))).
assert(St:Ya9 mid child rec).
{ split;[unfold YF;rewrite Keys by(cbn;tauto);exact A|split;[rewrite Keys by(cbn;tauto);exact R|split]].
- exists ew;rewrite Keys by(cbn;tauto);exact Empty.
- exact(Ygl5 s mid child child Safe Fc(or_introl eq_refl)Pl). }
set(builder:=BuilderKeyBuffer buf)in*.
destruct(YBX s en mid bs tx msg(YAX s en bs tx msg Frame)Replay(YRL s bs pl rows n bo arr tx log builder msg fence first Joint))as(Reads&Cells).
assert(Jm:YfD bs pl rows n bo arr tx log builder msg fence first mid).
{ pose proof(YpV mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
refine(Yg6H mid child rec bs pl rows n bo arr tx log builder msg fence first Tables(proj1(proj1(proj2 Gm)))Reads Fc Rlo Rhi St _ _).
- destruct Joint as(_&_& (e&rr&_&_& (E&_) &B)).
unfold YF in E;rewrite A in E;injection E as<-.
exact(recovery_buffer s mid child child Safe Fc(or_introl eq_refl)B).
- destruct Joint as(_& (e&rr&a&b&_&_&_& (E&_) &_&_&Links) &_).
unfold YF in E;rewrite A in E;injection E as<-.
exact(Ygl6 s mid child child Safe Fc(or_introl eq_refl)msg Cells Links). }
pose proof(Ygl6 s mid child parent Safe Fr(or_intror Above)msg Cells Parent)as Pm.
assert(Mid:mapped mid)by(exact(YI _ _ _ _ Pre ltac:(change(mapped(Yj en));rewrite Frame;exact M))).
assert(Um:mapped u)by(change(mapped(Yj u));rewrite U;exact Mid).
assert(Mem:memory u=memory mid)by exact(f_equal(@memory _ _)U).
assert(Slot:forall i,i<=232 ->Yl mid parent i=Yl s parent i).
{ intros i L;unfold Yl;apply Hi;destruct Fr as(H&EndP&_);rewrite Yq by(assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:YX7 mid parent).
{ apply(YdfF s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(YTf mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first St ltac:(lia)Placed(proj1 Jm))as Idx.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h&o&f&w&_&_&Cap&_&_&_&MF&FH&_).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite(f_equal(@globals _ _)U:globals u=globals(YfY mid parent prev)).
unfold YfY;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE,Keys by(cbn;tauto);exact Empty. }
assert(Fu:Yl u child 160<>panSem.Word(n2w 0)).
{ unfold Yl;rewrite Mem;exact Flag. }
intros Before After Good Prefix.
refine(frozen_frame bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Before After s last z parked(eq_sym End)_).
refine(YhMm bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Before After s parked s u last result parent prev child ew Um(proj1 Initial) (proj1(proj2 Initial))Ku Cu Eu At Fr Flow Dispatch _).
intros p0 x y o Eq Name Which Seen Arm Ok.
destruct Which as[(_& ->)|(Ze&_)];[|contradiction].
pose proof(eq_trans Eq U)as X.
assert(Mx:mapped x)by(change(mapped(Yj x));rewrite Eq;exact Um).
assert(MemX:memory x=memory mid)by exact(f_equal(@memory _ _)X).
assert(Ix:YeN x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkO _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Bx:Yad x parent).
{ apply(YjP mid x parent);[rewrite(f_equal(@globals _ _)X:globals x=globals(YfY mid parent prev));unfold YfY;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yl;rewrite MemX;reflexivity|].
exact(recovery_buffer s mid child parent Safe Fr(or_intror Above)Buf). }
assert(Rx:YmA x parent prev).
{ apply(YBq s x parent prev);[|exact Bank].
intros i I;unfold Yl;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Zero:Yl x parent 216=panSem.Word(n2w 0)).
{ unfold Yl;rewrite MemX;exact(eq_trans(Slot 216 ltac:(lia))(proj1 SO)). }
assert(View:(memory x,memaddrs x,be x)=(memory mid,memaddrs mid,be mid)).
{ rewrite MemX,(f_equal(@memaddrs _ _)X:memaddrs x=memaddrs mid),(f_equal(@be _ _)X:be x=be mid);reflexivity. }
destruct(Ygw8 mid x y child parent prev o bs pl rows n bo arr tx log buf msg fence first Jm(proj1 St)Fr Low Gap Pm Mx Name Ix Bx Rx Zero View Arm Ok)as(a&c&Roll&Account&Tail&Mc&Bc&Ic&FC).
refine(YhMM s c y parked YAM parent prev o bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Before After(or_introl eq_refl)Mc Fr Low Gap Bc Ic FC Tail Ok _).
refine(YhMR bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)s mid x a c parked child parent prev Before After Jm(proj1 St)Mx Name Fr Low Gap Pm Ix Bx Zero View Roll Account _).
refine(YhLB bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Before After s mid x parked(f_equal(@memaddrs _ _)X) (f_equal(@be _ _)X)_ _(Prefix en mid Path Frame K Ch Pre Ms NoDep)).
- intros key InK;rewrite(f_equal(@globals _ _)X:globals x=globals(YfY mid parent prev)).
unfold YfY;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
destruct InK as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];reflexivity.
- intros;now rewrite MemX.
Qed.
End Qc16.
Module Qc17.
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
Import Qbh3 QbXg Qc0S Q8L Qbh4 Q2k Qno QA1 QbWt Qas QZ QT QU QPO Q5Z QD7 QWF QjO Qcs Qap QaG Qtb QaE QQ QJ Qab QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section Handler.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@Yh2 F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Import Qc0T QbXh QaD QbRL Qmj QaR.
Context(origin:state 64 F)(parked:word 64).
Let Good:=fun v:state 64 F=>packet_live origin v parked bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96).
Let Own:=fun v:state 64 F=>Y7 v bs tx msg fence first(YcF origin parked).
Local Lemma journal_region:YS bs pl rows n bo arr tx log builder fence first log YP.
Proof. left;left;right;right;right;left;right;split;reflexivity. Qed.
Theorem YhMv(s en z h last t:state 64 F)child err empty:mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YH child ->YF s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->Yj en=Yj s ->evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->Yj h=Yj z ->Ya h(strlit "err")err ->evaluate(Yf27,h)=(None,last) ->Yj t=Yj last ->Good s ->Own s ->Good t.
Proof.
intros M Gs Ls Fit Before After Low Ord Fr Act Empty Pre Run Caught Err Handler End Prior O.
destruct(Ygkr s en z h child err M Act Pre Run Caught)as(NZ&Fee).
pose proof(Ygkt head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h child M Fr Fee Gs)as Gh.
pose proof(Ygku head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s h child Fr Fee Gs Ls Before After)as Lh.
assert(Mh:mapped h).
{ change(mapped(Yj h));rewrite Caught;apply(YI _ _ _ _ Run).
change(mapped(Yj en));rewrite Pre;exact M. }
rewrite deposit_exception_shape in Handler.
destruct(YNv _ _ _ _ Handler)as(u&Restore&Tail).
destruct(Ygks h u Mh Restore)as(e&w&E&W&T).
destruct(YgNW head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address h u e w Mh Gh Lh Fit Before After Low Ord E W T)as((Gu&Pres) &High&Replay&Records&Pass).
pose proof(YI _ _ _ _ Restore Mh)as Mu.
pose proof(proj1 Fee)as Keys;pose proof(proj1(proj2 High))as K.
assert(Au:YF u child)by(unfold YF;rewrite K by(cbn;tauto);now rewrite Keys).
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord empty))by(rewrite K by(cbn;tauto);now rewrite Keys).
assert(Erru:Ya u(strlit "err")err)by(unfold Ya;rewrite(Yl4 _ Y1u eq_refl _ _ _ Restore Logic.I);exact Err).
destruct(Ygkp u last child err empty Mu Fr Au Erru Eu Tail)as(G0&Flag&Keep).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&B&_).
assert(Change:YNo u t child).
{ refine(conj(eq_trans(f_equal(@globals _ _)End)G0)(conj(eq_trans(f_equal(@memaddrs _ _)End)D) (conj(eq_trans(f_equal(@be _ _)End)B)_))).
intros a A;rewrite(f_equal(@memory _ _)End:memory t=memory last);exact(Keep a A). }
refine(YhLr origin u t parked child bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96)Before After Fr Change _).
refine(proj1(YhLq origin h u e w parked bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96)Mh ltac:(lia)Ord Low journal_region Before After E W T Pass _(YhLr origin s h parked child bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96)Before After Fr Fee Prior))).
intros b len A;exists(YcF origin parked);split;[|exact A].
exact(proj1(Ygl1 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h child Fr Fee Gs)_ O).
Qed.
Theorem YhMw(s en mid:state 64 F)child message empty:code s=Yi ->mapped en ->G en ->Live en ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YH child ->YF en child ->FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->reached finish_body s YcH en ->Ya en(strlit "kind")(n2w 2) ->Ya en(strlit "child")child ->Ya en(strlit "msg")message ->evaluate(YcH,en)=(None,mid) ->Good en ->Own en ->returned_deposit s en mid child message \/Good mid.
Proof.
intros Code Me Ge Le Fit Before After Low Ord Fr A E Path K Ch Ms Pre La O.
destruct(classic(Yl en child 160=panSem.Word(n2w 0)))as[Zero|Fail].
2:{ right;destruct(YgNY en mid child Me K Ch Fail Pre)as(e&w&E0&W&T).
destruct(YgNW head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address en mid e w Me Ge Le Fit Before After Low Ord E0 W T)as(_&_&_&_&Pass).
refine(proj1(YhLq origin en mid e w parked bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96)Me ltac:(lia)Ord Low journal_region Before After E0 W T Pass _ La)).
intros b len I;exists(YcF origin parked);auto. }
destruct(Ygl0 _ _ _ _ _ _ Path Code K Ch Ms Zero Pre)as(d&done&Site&C&M&Same& [(rv&Run&End)|(err&h&last&Run&_&Err&H&Handler&End)]).
- left;split;[exact Zero|exists d,done,rv;exact(conj Site(conj C(conj M(conj Same(conj Run End))))) ].
- right;exact(YhMv en d done h last mid child err empty Me Ge Le Fit Before After Low Ord Fr A E Same Run H Err Handler End La O).
Qed.
End Handler.
End Qc17.
Module Qc18.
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
Import QbjH Qbh5 Qbsh Qbso Qbh0 Qup Qbgz Q9a QbjE QXj Qas QaG QQ QPW Qab QN Qa2 Qbxm Qbxn Qbxy Qby9 Qap QtL Qbxw QbZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qc0n Qc11 Qc0l Qc07 Qbmf QbRL QaE Qbh4 QJ Qcs Qc15 Qc16 Qc17 Qno QA1 Qbsc QbmR QbgI QbSI.
Lemma YhMx(start before s z head:S)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address child rec parent prev message result rest parked r0:YCK bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start before ->Yfn bs tx msg fence first before ->Yk4 before s ->Ycb before s bs tx msg fence first ->mapped s ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->Yh2 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)s ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->YmA s parent prev ->YEE bs pl rows n bo arr tx log buf msg fence first s ->Ytb before s child rec parent prev(n2w 2)message rest ->evaluate(Qcs.finish_body,s)=(Some result,z) -> ((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) -> ~YS8 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Y4E s((parent,prev)::rest)bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) ->List.In(parked,r0)rest ->packet_live s z parked bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96).
Proof.
intros(Sep&Bank&_)Ready Protection Pass M Gs Ls Fit Low Addr Room Parked Return Run Flow Fail Before After Tail I.
pose proof Return as(Chain&_&_&Fr&Lo&_&_&_&_&A&_).
destruct(Yh7I start before s child rec _ Bank Chain Lo Protection)as(Cs&Geo).
refine(YhMu before s z head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address child rec parent prev message result rest parked M Room Parked Return Flow _ Fail Before After _).
- exact(Yh7k head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address before s z child rec parent prev message result rest M Gs Ls Fit Before After Low Addr Parked Return Flow Run Cs Geo).
- intros en mid Path Frame K Ch Pre Ms No.
pose proof(YhMt start before s child rec parent prev(n2w 2)message rest bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Sep Ready Return Protection Pass parked r0(or_intror I))as Own.
destruct Parked as(_&e&r&p&pr&tag&m& (_&_& (ew&Empty) &_) &_).
assert(Me:mapped en)by(change(mapped(Yj en));now rewrite Frame).
assert(Ae:YF en child)by(change(YF(Yj en)child);now rewrite Frame).
assert(Ee:FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord ew))by(rewrite(f_equal globals Frame:globals en=globals s);exact Empty).
destruct(YhMw head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s parked s en mid child message ew(proj1 M)Me(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Frame Gs) (YzM bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)s en Frame Ls)Fit Before After Low Addr Fr Ae Ee Path K Ch Ms Pre(frozen_frame bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Before After s s en parked Frame(Tail parked r0(or_intror I))) (Ya0 s en bs tx msg fence first Frame _ Own))as[Bad|Ok];[contradiction|exact Ok].
Qed.
End Qc18.
Module Qc19.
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
Import HostMemory.
Import asm.
Import extra.
Import QI5 QbmR QbsY QbcD QbkG Qbt2 Qno QA1 QbgI Qup QT Qan FrameIterationWork QaE QQ Qba Qac Qai QJ QY QN QG QdZ.
Import Qbt3 QbyK Qcm Qa3 QaP QCW Qc0g.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qc0k Qc0W Qc0o Qa2 QbJ QbSI QaI QaG Qc14 Qc18 Qbh5.
Theorem finish_tail input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address post j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@Yh2 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YR(dec_clock pre) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->Yaj bs tx ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->G pre ->Live pre ->YCK bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start pre ->Yfn bs tx msg fence first pre ->w2n msg+176<=scratchStart ->Yv2 start post ->evaluate(YR,dec_clock pre)=(None,post) ->Yam Yap post=true ->YbS(dec_clock pre)post j ->forall e c older,YaC post e c older ->Y4E post older bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Fit Low Addr Pl Bo Gp Lp Boundary Ready Small Next Iter On Clean.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Path))as Mp.
pose proof(Yh83 input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Fit Low Addr Pl Bo Gp Lp Boundary Ready)as Credit.
pose proof Boundary as(Sep&Bank&Joint).
refine(YhML start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address pre post j Mp Gp Lp Fit Small Before After Low Addr Bank(proj1 Sep)Next Ready Credit Iter On Clean _).
intros mid ep en z result child rec parent prev kind message rest Site X Epi Test At Same Visit M Gen Protection Return Run Flow.
left.
destruct(Yh82 bs pl rows n bo arr tx log buf address msg fence first start head pre mid ep en cell dir floor packet stop child rec parent prev kind message rest Mp(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre(dec_clock pre)eq_refl Gp)Lp Fit Before After Low Addr Pl Bo Sep Bank Joint(fun r p E=>proj1(proj1(proj2(proj2 Ready))r p E))Site X Epi Same Test Return)as(Room&Entry&Pass&Le).
pose proof(Yas _ _ _ _ Site)as C;change(clock mid<=clock pre-1)in C.
pose proof(YhM0 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address pre mid ep en child rec parent prev kind message rest(path_mapped _ _ _ _ Mp Site) (Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre mid X Gp)Gen(YzM bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre mid X Lp)Fit Before After Low Addr X ltac:(lia)Sep Bank Joint Ready Epi Test Same Return)as Tail.
intros parked r I.
destruct(classic(kind=n2w 2))as[Is|Other].
{ subst kind.
destruct(classic(YS8 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address en z child rec parent prev message result))as[Normal|Fail].
2:{ exact(YhMx start pre en z head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address child rec parent prev message result rest parked r Boundary Ready Protection Pass M Gen Le Fit Low Addr Room Entry Return Run Flow Fail Before After Tail I). }
pose proof(YgrO bs pl rows n bo arr tx log buf msg fence first address(w2n packet+96)mid ep(path_mapped _ _ _ _ Mp Site) (YzM bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre mid X Lp)Before After Low Addr Epi)as Restore.
pose proof(YhC pre mid en tx msg(YgX pre mid tx msg X) (YhC mid ep en tx msg Restore(YgX ep en tx msg Same)))as Calls.
refine(YhMs input ctxt s0 k lower sys head pre en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest parked D Map Base Sys(reached_trans _ _ _ _ _ _ Path(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit)))Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass(proj1 Ready child(proj1(proj1 Return)))_ Entry Return Normal Room Pl Bo Flow Gen Le(Tail parent prev(or_introl eq_refl)) (Tail parked r(or_intror I))).
destruct Return as(Chain&Link&_).
apply NNPP;intro Bad;apply(YgXW pre(proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto. }
refine(YhMU bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start head pre en z child rec parent prev kind message rest result cell dir floor packet stop parked Boundary Return Protection Before After M Gen _ Other Pl Bo Run Flow(Tail parent prev(or_introl eq_refl)) (Tail parked r(or_intror I))).
destruct Entry as(J&e&r1&p&pr&tag&m&Stack&Link&Fields).
pose proof Return as(_&_&_&_&_&_&_&_&_&A&R&EnLink).
pose proof Stack as(Ev&Cur&_);unfold YF in Ev,A;rewrite A in Ev;injection Ev as<-.
rewrite R in Cur;injection Cur as<-.
pose proof Link as(_&_&P16&_);rewrite(proj1(proj2(proj2 EnLink)))in P16;injection P16 as<-.
split;[exact J|exists child,rec,p,pr,kind,m;exact(conj Stack(conj Link(conj Other Fields)))].
Qed.
End Qc19.
Module Qc1A.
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
Import HostMemory.
Import asm.
Import extra.
Import QI5 QbmR QbsY QbcD QbkG Qbt2 Qno QA1 QbgI Qup QT Qan FrameIterationWork QaE QQ Qba Qac Qai QJ QY QN QG QdZ.
Import Qbt3 QbyI QbyK Qcm Qa3 QaP QCW Q6B Qc0g.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YhMy input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address post j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@Yh2 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YR(dec_clock pre) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->Yaj bs tx ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->G pre ->Live pre ->YCK bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start pre ->Yfn bs tx msg fence first pre ->w2n msg+176<=scratchStart ->Yv2 start post ->evaluate(YR,dec_clock pre)=(None,post) ->Yam Yap post=true ->YbS(dec_clock pre)post j ->Yw9 start post bs tx msg fence first.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Fit Low Addr Pl Bo Gp Lp Boundary Ready Small Next Iter On Clean.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Path))as Mp.
pose proof(Yh83 input ctxt s0 k lower sys head pre bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Fit Low Addr Pl Bo Gp Lp Boundary Ready)as Credit.
pose proof Boundary as(Sep&Bank&Joint).
refine(YhMF start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address pre post j Mp Gp Lp Fit Small Before After Low Addr Bank(proj1 Sep)Next Ready Credit Iter On Clean _).
intros mid ep en z result child rec parent prev kind message rest Site X Epi Test At Same Visit M Gen Protection Return Run Flow View.
destruct(Yh82 bs pl rows n bo arr tx log buf address msg fence first start head pre mid ep en cell dir floor packet stop child rec parent prev kind message rest Mp(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre(dec_clock pre)eq_refl Gp)Lp Fit Before After Low Addr Pl Bo Sep Bank Joint(fun r p E=>proj1(proj1(proj2(proj2 Ready))r p E))Site X Epi Same Test Return)as(Room&Entry&Pass&Le).
pose proof(YgrO bs pl rows n bo arr tx log buf msg fence first address(w2n packet+96)mid ep(path_mapped _ _ _ _ Mp Site) (YzM bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre mid X Lp)Before After Low Addr Epi)as Restore.
pose proof(YhC pre mid en tx msg(YgX pre mid tx msg X) (YhC mid ep en tx msg Restore(YgX ep en tx msg Same)))as Calls.
split;[exact Pass|].
pose proof(proj1(proj1(proj1(proj1 Entry))))as(h&_&_&_&H&_&Limit&_).
exists h.
refine(YhIM input ctxt s0 k lower sys head pre en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest kind D Map Base Sys(reached_trans _ _ _ _ _ _ Path(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ At Visit)))Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass _ Entry Return M Gen Le Fit Low Addr Run Room Pl Bo Flow Boundary View h H Limit).
intros Eq;subst kind;destruct Return as(Chain&Link&_).
split;[exact(proj1 Ready child(proj1 Chain))|].
apply NNPP;intro Bad;apply(YgXW pre(proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto.
Qed.
End Qc1A.
Module Qc1B.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QkN QcE Qgp Qhh Qc8 QbJ QaG QbD Qbc Qbv QN Qa2 Qih.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
  Definition YhMz(s:S)parent(mark:word 64):Prop:=scratchStart<=w2n(load_table(memory s)parent 24) /\ w2n(load_table(memory s)parent 32)<=w2n(load_table(memory s)parent 40) /\ w2n(load_table(memory s)parent 24)+w2n(load_table(memory s)parent 40)<=w2n mark.
Lemma YhN0(start s y:S)parent prev tail ev rec:Yb4 start s ->YWL start y ->YaC s parent prev tail ->Yeu s y parent prev ->YF y ev ->FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) ->Yad y ev -> (forall old top,FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord old) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord top) -> (ev=parent/\rec=prev/\w2n old<=w2n top) \/ (exists kind msg,kind<>n2w 0/\Yju y rec parent prev kind msg/\ let mark:=load_table(memory y)rec 56 in w2n old<=w2n mark<=w2n top/\YhMz y parent mark)) ->Yb4 start y.
Proof.
intros(c&r&frames&root&stack& ((Ec&Rc&_) &_) &N&Sp&_&_&_&old&Old&Buff) (p&b&others&root1&stack1&S1&N1&Sp1&L1&PB1) (E&R&Chain)Obs A Cur Pl Route.
unfold YF in Ec,A;rewrite E in Ec;injection Ec as<-;rewrite R in Rc;injection Rc as<-.
pose proof(proj1 S1)as(Ep&Rp&_);unfold YF in Ep;rewrite A in Ep;injection Ep as<-;rewrite Cur in Rp;injection Rp as<-.
pose proof(YmQ _ _ _ _ Sp _ Chain)as Eq;injection Eq as ->.
destruct(Yra _ _ _ _ _ N)as(Links&_).
pose proof(YqU s y parent prev _ _ Chain Links Obs)as Sy.
exists ev,rec,others,root1,stack1.
refine(conj S1(conj N1(conj Sp1(conj L1(conj PB1(conj Pl _)))))).
destruct Pl as(top&Top&_);exists top;split;[exact Top|].
destruct(Route old top Old Top)as[(-> & -> &Mono)|(kind&msg&NZ&Link& (Lo&Hi) &Base&Len&Room)].
- pose proof(YmQ _ _ _ _ Sp1 _ Sy)as Same;rewrite Same.
exact(Yfzj s y root stack parent prev tail old top N Obs Mono Buff).
- pose proof(spill_child y ev rec parent prev kind msg _ NZ Link Sy)as Pushed.
pose proof(YmQ _ _ _ _ Sp1 _ Pushed)as Same;rewrite Same.
pose proof(Yfzj s y root stack parent prev tail old(load_table(memory y)rec 56)N Obs Lo Buff)as Prior.
cbn[parked_buffers];rewrite !Bool.andb_true_iff,!N.leb_le;repeat split;assumption.
Qed.
End Qc1B.
Module Qc1C.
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
Import Qbdt QcA Qji QZ Q6Z QpT QU QsU Qmv Qap Qt9 Qbds QaN QaM QJ Qab Qaj Qa5 QN Qlk Qpo.
Open Scope N_scope.
Definition YhN1:=match YgcO with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Lemma YhN2:YgcO=DecCall(strlit "child_mem_mark")One(strlit "frame_mem_mark")[]YhN1.
Proof. reflexivity. Qed.
Theorem YhN3 {F}(s t:state 64 F)ev empty keys:prefix_target child_msg_mark keys(snd YxW)=Some child_msg_site -> (forall key,List.In key keys ->framed key YE0=true/\ key<>strlit "msg" /\ key<>strlit "empty") ->code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists v last,reached Ybn s child_msg_site v/\ evaluate(child_msg_site,v)=(Some(panSem.Return(ValWord(n2w 1))),last) /\ Yj t=Yj last/\YCO keys s v/\globals v=globals s/\ Yl v ev 216=panSem.Word(n2w 0) /\ (forall sp fp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->Ya v(strlit "child_mem_mark")fp) /\ (forall a,(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory v a=memory s a).
Proof.
intros Cut Keys C E Empty Run.
destruct(YgcP s t ev empty keys Keys C E Empty Run)as(u&z&At&Tail&Slots&Outer&G&Zero&Foot).
destruct(Yhh _ _ _ _ Cut _ _ _ _ _ At Tail)as(v&last&Path&Here&Args&Bind).
destruct(YfS _ _ _ _ _ Path)as(w&Prefix&Data).
assert(Cu:code u=Yi)by(rewrite(YlT _ _ _ _ At);exact C).
pose proof(YgH _(@Yd3s F)_ child_prefix_is_read_only u w None Cu Prefix)as Keep.
pose proof(eq_trans(eq_sym Data)Keep)as Same.
destruct(Ykq _ _ _ _ _ Path _ _ Bind)as(z' &Back&Exit).
rewrite Tail in Back;injection Back as<-.
exists v,last;split;[exact Here|split;[exact Bind|split;[exact(eq_trans Outer Exit)|split]]].
- intros key In;rewrite(Args key In);apply Slots;exact In.
- split;[exact(eq_trans(f_equal snd Same)G)|].
split;[unfold Yl;rewrite(f_equal fst Same:memory v=memory u);exact Zero|].
split;[|intros a P;rewrite(f_equal fst Same:memory v=memory u);apply Foot;exact P].
intros sp fp Sp Fp.
rewrite capture_child_scratch in Path.
destruct(YYu _ _ _ _ _ _ _ _ Path eq_refl)as(arg&_&Next).
destruct(Yb5a child_msg_mark _ _ _(strlit "child_mark")One(strlit "scratch_mark") []YgcO eq_refl Next)as(pc&ls&rt&val&mid& (vs&A&L&_) &B&Rest).
injection A as<-.
set(st:=set_var(strlit "call_data")arg u)in*.
assert(Fn:FLOOKUP(code st)(strlit "scratch_mark")=Some([],(panLang.Return(Var Global(strlit "scratch_ptr")),One)))by(unfold st;cbn[set_var set_locals code];rewrite Cu;vm_compute;reflexivity).
assert(Hsp:FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord sp))by(unfold st;cbn[set_var set_locals globals];now rewrite G).
pose proof(YaMW _ _ _ _ _ _ _ _ _ Fn Hsp L B)as Go.
rewrite YhN2 in Rest.
destruct(Yb5a child_msg_mark _ _ _(strlit "child_mem_mark")One(strlit "frame_mem_mark") []YhN1 eq_refl Rest)as(pc2&ls2&rt2&val2&mid2& (vs2&A2&L2&_) &B2&Rest2).
injection A2 as<-.
set(st2:=set_var(strlit "child_mark")val(set_locals(locals st)mid))in*.
assert(Fn2:FLOOKUP(code st2)(strlit "frame_mem_mark")=Some([],(panLang.Return(Var Global(strlit "frame_mem_ptr")),One)))by(unfold st2;cbn[set_var set_locals code];rewrite(proj1(proj2 Go));unfold st;cbn[set_var set_locals code];rewrite Cu;vm_compute;reflexivity).
assert(Hs:FLOOKUP(globals st2)(strlit "frame_mem_ptr")=Some(ValWord fp))by(unfold st2;cbn[set_var set_locals globals];rewrite(proj1 Go);unfold st;cbn[set_var set_locals globals];now rewrite G).
destruct(YaMW _ _ _ _ _ _ _ _ _ Fn2 Hs L2 B2)as(_&_& ->).
assert(Test:spine_keeps(strlit "child_mem_mark")child_msg_mark YhN1=true)by(vm_compute;reflexivity).
unfold Ya;rewrite(Yek7 _ _ _ _ _ _ Rest2 Test);apply YfQc.
Qed.
End Qc1C.
Module Qc1D.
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
Import Qc1C QIw Qvh Qlt Qqz QZ QmC QJo QU Qaa Qt9 QHd QaM QcZ Qax Qtj Qbr Qq8 QiX QJ Qab Qa5 QN Qlk Qbb Qer Qos Qa7.
Open Scope N_scope.
Import alignment.
Import SourceSemantics Parameters.
Definition YhN4:=strlit "out_start"::strlit "caller"::strlit "to"::YdDi.
Theorem YhN5 {F}(s t:state 64 F)ev empty:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists v last,reached Ybn s Qt9.child_msg_site v/\ evaluate(Qt9.child_msg_site,v)=(Some(panSem.Return(ValWord(n2w 1))),last) /\ Yj t=Yj last/\YCO YhN4 s v/\globals v=globals s/\ Yl v ev 216=panSem.Word(n2w 0) /\ (forall sp fp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->Ya v(strlit "child_mem_mark")fp) /\ (forall a,(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory v a=memory s a).
Proof.
apply YhN3;[reflexivity|].
intros key[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];repeat split;discriminate||reflexivity.
Qed.
Theorem YhN6 {F}(s t:state 64 F)ev rec tail empty:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->child_arena s rec ->Ykn ev rec tail ->evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists site last m fp sp,reached Ybn s launch_tail site/\ evaluate(launch_tail,site)=(Some(panSem.Return(ValWord(n2w 1))),last) /\ Ya site(strlit "cm")m/\memaddrs s m/\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\ FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\ w2n fp<=w2n m/\w2n m+176<=w2n sp/\globals site=globals s|+ (strlit "scratch_ptr",ValWord m) /\ Yl site m 152=Yl s ev 168/\Yl site m 160=Yl s ev 176/\ Yl site ev 216=panSem.Word(n2w 0) /\Ya site(strlit "child_mem_mark")fp/\ YCO[strlit "out_start";strlit "out_size"]s site/\ Yl site ev 32=Yl s ev 32/\ Yj t=Yj last/\(forall a,(w2n a<w2n fp \/ (w2n sp<=w2n a/\ forall off,List.In off[144;152;216] ->a<>(ev+n2w off)%w)) ->memory site a=memory s a) /\(Ymc s ->YiP site m) /\transfer_arguments s site m.
Proof.
intros C Ev Empty Arena Geo Run.
destruct(YhN5 s t ev empty C Ev Empty Run)as(v&last&Here&Bind&Outer&Slots&G&Zero&Mark&Frame).
assert(Av:child_arena v rec)by(unfold child_arena;rewrite G;exact Arena).
unfold Qt9.child_msg_site,Ybn in Bind,Here;rewrite YapS in Bind,Here.
destruct(Ybd _ _ _ _ _ _ _ _ Bind)as(vs&p&ls&rt&rv&endc&final&Args&Look&Body&Rest&BindingExit).
pose proof(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ Bind Args Look Body)as Shape.
destruct(rv)as[[m]| |];try discriminate Shape.
pose proof(YUR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Here Bind Args Look Body)as Launch.
assert(Cv:code v=Yi)by(rewrite(YlT _ _ _ _ Here);exact C).
destruct(Av)as(fp&sp&Fp&Sp&Order&Below).
destruct Geo as((Floor&Fit&Al) &Gap&_);change(w2n ev+280<=2965299200)in Fit.
assert(O:w2n sp<=w2n ev)by lia.
pose proof Look as Fn;rewrite Cv in Fn.
destruct(YI3(dec_clock v)vs p ls rt Fn)as(-> &gas&bank&Typed).
assert(EvV:FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev))by(rewrite G;exact Ev).
destruct(Yd3x(set_locals ls(dec_clock v))endc ev fp sp gas bank(ValWord m)Cv EvV Sp Fp Order O ltac:(change(dimword 64)with 18446744073709551616;lia)Typed Body)as(m' & [= <-] &Valid&Low&High&A&B).
destruct(YPx(set_locals ls(dec_clock v))endc fp sp(ValWord m)Cv Sp Fp Order Body)as(m' & [= <-] &_&_&Globals).
assert(Old:forall off,off=168 \/off=176 ->Yl v ev off=Yl s ev off).
{ intros off I;unfold Yl;apply Frame;intros i In Eq;apply Qa7.YdI in Eq; [cbn in In;intuition lia|change(dimword 64)with 18446744073709551616;lia|cbn in In;change(dimword 64)with 18446744073709551616;intuition lia]. }
destruct(YTT(set_locals ls(dec_clock v))endc fp sp gas bank(ValWord m)Cv Sp Fp Order Typed Body)as(region&Above&End&Outside).
eexists;exists final,m,fp,sp;split;[exact Launch|split;[exact Rest|]].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[change(memaddrs v m)in Valid;rewrite(YbH _ _ _ _ Here)in Valid;exact Valid|].
split;[rewrite<-G;exact Sp|split;[rewrite<-G;exact Fp|]].
split;[exact Low|split;[exact High|split;[rewrite<-G;exact Globals|]]].
split;[exact(eq_trans A(Old 168(or_introl eq_refl)))|split;[exact(eq_trans B(Old 176(or_intror eq_refl)))|]].
assert(Far:forall i,i<=216 ->memory endc(ev+n2w i)%w=memory v(ev+n2w i)%w).
{ intros i I;change(memory endc(ev+n2w i)%w=memory(set_locals ls(dec_clock v))(ev+n2w i)%w).
apply Outside;right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[change(Yl endc ev 216=panSem.Word(n2w 0));unfold Yl;rewrite Far by lia;exact Zero|].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;apply(Mark sp);now rewrite<-G|].
split.
{ intros key[<-|[<-|[]]];cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;apply Slots;unfold YhN4,YdDi;cbn;auto 10. }
split.
{ change(Yl endc ev 32=Yl s ev 32);unfold Yl;rewrite Far by lia;apply Frame.
intros i I Eq;apply Qa7.YdI in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in I;lia. }
split;[rewrite Outer,BindingExit;reflexivity|].
split.
2:{ split.
2:{ intros sender recipient Caller To;apply(YgME v endc vs ls rt fp sp gas bank m Cv Args Fn Sp Fp Order Typed Body sender recipient);unfold Ya;rewrite Slots by(unfold YhN4;cbn;auto);assumption. }
intro Q;change(YiP endc m);eapply YdDr;[exact Cv|exact(YdDq s v Q(fun k I=>Slots k(or_intror(or_intror(or_intror I)))))|exact Args|exact Fn|exact Sp|exact Fp|exact Order|exact Typed|exact Body]. }
intros a[LowCell|[HighCell Away]].
- change(memory endc a=memory s a);rewrite Outside by(left;lia).
change(memory v a=memory s a);apply Frame;intros off Member Eq;subst a.
assert(Bound:off<=216)by(cbn in Member;intuition lia).
rewrite Yq in LowCell by(change(dimword 64)with 18446744073709551616;lia);lia.
- change(memory endc a=memory s a);rewrite Outside by(right;lia).
change(memory v a=memory s a);apply Frame;exact Away.
Qed.
End Qc1D.
Module Qc1E.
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
Import QdS Qma QCU Qhw QT QU QAH Qap Qam QaY QaM MessageFields Qtj QxP Qaf QzN QJ Qab Qaj QN Qa1 Qm9 QaA QcL.
Open Scope N_scope.
Lemma YhN7 {F} root(start s t:state 64 F)m ret:code s=Yi ->Ya s(strlit "cm")m ->reached root start launch_tail s ->evaluate(launch_tail,s)=(Some(panSem.Return ret),t) ->exists entry pushed value,reached root start(Yh guestFn_start_child)entry/\ evaluate(Yh guestFn_start_child,entry)=(Some(panSem.Return value),pushed) /\ Yj t=Yj pushed/\Yj entry=Yj s/\Ya entry(strlit "cm")m/\Ya entry(strlit "kind")(n2w 1) /\ Yiz entry YfL/\YCO[strlit "child_mark";strlit "child_mem_mark";strlit "out_start";strlit "out_size"]s entry.
Proof.
intros C Cm Site E.
change(evaluate(Seq(discard "start_child" launch_args)(panLang.Return(panLang.Const(n2w 1))),s)=(Some(panSem.Return ret),t))in E.
destruct(YrT _ _ _ _ _ _ E)as(vs&p&ls&rt&rv&z&A&L&Body&Exit).
rewrite evaluate_eqn in Exit;cbn[evaluate_body eval]in Exit;injection Exit as _<-.
assert(Tick:clock s<>0).
{ destruct(YdO _ _ _ _ _(YnG(discard "start_child" launch_args)eq_refl)E)as(mid&Call&_).
intro Z;rewrite evaluate_eqn in Call;cbn[discard evaluate_body]in Call;rewrite A,L,Z in Call;discriminate. }
assert(Enter:QJ.entry_call s(strlit "start_child")launch_args p ls rt)by(exists vs;auto).
assert(Here:reached root start p(set_locals ls(dec_clock s))).
{ eapply reached_child;[eapply reached_child;[exact Site|apply seq_left_run]|apply(called_run _ _ _ _ _ _ _ Enter)]. }
pose proof(Yb6m s vs p ls rt C L)as Keys.
cbn[launch_args launch_tail MessageFields.local_arg extra.OPT_MMAP eval]in A.
change(eval s(Var Local(strlit "cm")))with(FLOOKUP(locals s)(strlit "cm"))in A;rewrite Cm in A.
repeat lazymatch type of A with context[FLOOKUP(locals s)?k]=>destruct(FLOOKUP(locals s)k)eqn:? in A;[|discriminate A]end.
unfold lookup_code in L;rewrite C in L.
assert(Fn:FLOOKUP Yi(strlit "start_child")=Some(List.map(fun key=>(strlit key,One)) ["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"],(YdDu,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
injection A as<-.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in*end.
exists entry,z,rv;split;[exact Here|split;[exact Body|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact Keys|]]]]]]].
intros key[<-|[<-|[<-|[<-|[]]]]];symmetry;assumption.
Qed.
Local Opaque evaluate.
Theorem YhN8 {F} root(start s t:state 64 F)msg ret:reached root start(Yh guestFn_start_child)s ->Ya s(strlit "cm")msg ->Ya s(strlit "kind")(n2w 1) ->Yiz s YfL ->evaluate(Yh guestFn_start_child,s)=(Some(panSem.Return ret),t) ->exists u last,reached root start YeQ u/\evaluate(YeQ,u)=(Some(panSem.Return ret),last) /\ Yx u=Yx s/\Yx t=Yx last/\ Ya u(strlit "cm")msg/\Ya u(strlit "kind")(n2w 1) /\Yiz u(strlit "csnap"::YfL) /\YCO[strlit "child_mark";strlit "child_mem_mark";strlit "out_start";strlit "out_size"]s u.
Proof.
intros Site M K Scalars E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v&last& [= <-] &Body& ->).
set(u:=set_var(strlit "csnap")(ValWord(n2w 0))s)in*.
assert(Mu:Ya u(strlit "cm")msg/\Ya u(strlit "kind")(n2w 1))by(unfold u,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(P:evaluate(Yf5,u)=(None,u)).
{ rewrite evaluate_eqn;cbn[Yf5 Yh guestFn_start_child body evaluate_body eval];rewrite(proj2 Mu).
change(negb(bool_decide((if bool_decide(n2w 1=n2w 2:>word 64)then n2w 1 else n2w 0)=n2w 0:>word 64)))with false.
rewrite evaluate_eqn;reflexivity. }
destruct(YdO Yf5 _ u last ret(fun a b x Bad=>YiM Yf5 eq_refl a b _ Bad)Body)as(z&First&Guard);rewrite P in First;injection First as<-.
lazymatch type of Guard with evaluate(Seq ?g ?q,_)=_=>pose proof(YcRl g q _ _ _ eq_refl Guard)as Pass end.
destruct(YPm _ _ _ _ _ _ _ Guard)as(_&Tail).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Tail.
exists u,last;split.
- eapply reached_child;[|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity].
eapply reached_child;[|exact(seq_right_run _ _ _ _ Pass)].
eapply reached_child;[|exact(seq_right_run _ _ _ _ P)].
eapply reached_child;[exact Site|apply dec_run;reflexivity].
- split;[exact Tail|split;[reflexivity|split;[reflexivity|split;[exact(proj1 Mu)|split;[exact(proj2 Mu)|]]]]].
split.
2:{ intros key[<-|[<-|[<-|[<-|[]]]]];unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
intros key[<-|In].
+exists(n2w 0);unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+destruct(Scalars key In)as(w&Val);exists w;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[Eq|Diff];[subst key;cbn[YfL List.map List.In]in In;intuition discriminate|exact Val].
Qed.
Theorem YhN9 {F} root(start s t:state 64 F)m ret:code start=Yi ->Ya s(strlit "cm")m ->reached root start Qtj.launch_tail s ->evaluate(Qtj.launch_tail,s)=(Some(panSem.Return ret),t) ->exists en opened frame ready endcall rv,reached root start(Yh guestFn_frame_open)en/\Ya en(strlit "msg")m/\Ya en(strlit "kind")(n2w 1) /\Yx en=Yx s/\ evaluate(Yh guestFn_frame_open,en)=(Some(panSem.Return frame),opened) /\ reached root start YnP ready/\Yj ready=Yj opened/\Yiz ready(strlit "csnap"::YfL) /\ evaluate(YnP,ready)=(Some(panSem.Return rv),endcall) /\Yx t=Yx endcall/\YCO[strlit "child_mark";strlit "child_mem_mark";strlit "out_start";strlit "out_size"]s ready.
Proof.
intros C0 Cm0 Site Exec;pose proof(YN _ _ C0 _ _ Site)as C;destruct(YhN7 root start s t m ret C Cm0 Site Exec)as(st&pushed&rv&Reach&Child&End&EntryFrame&Mc&Kind&Keys&Slots).
destruct(YhN8 root start st pushed m rv Reach Mc Kind Keys Child)as(caller&endcall&At&Run&Data&Exit&Cm&K&Scalars&Kept).
assert(Cc:code caller=Yi)by(exact(YN _ _ C0 _ _ At)).
change(evaluate(Seq(discard "frame_open" Y1O)YnP,caller)=(Some(panSem.Return rv),endcall))in Run.
change(reached root start(Seq(discard "frame_open" Y1O)YnP)caller)in At.
destruct(YrT _ _ _ _ _ _ Run)as(vs&p&ls&sh&value&opened&Args&Look&Call&Rest).
pose proof(Yd9R _ _ _ _ _ _ _ _ _ _ _ _ Run Args Look Call)as Normal.
assert(Tick:clock caller<>0).
{ intro Z;rewrite evaluate_eqn in Normal;cbn[discard evaluate_body]in Normal;rewrite Args,Look,Z in Normal;discriminate. }
assert(Enter:QJ.entry_call caller(strlit "frame_open")Y1O p ls sh)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))(called_run _ _ _ _ _ _ _ Enter))as Reach0.
cbn[Y1O extra.OPT_MMAP eval]in Args;rewrite Cm,K in Args;injection Args as<-.
unfold lookup_code in Look;rewrite Cc,Yae7 in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?e)=_=>set(entry:=e)in*end.
lazymatch type of Rest with evaluate(_,?r)=_=>set(ready:=r)in*end.
exists entry,opened,value,ready,endcall,rv;split;[exact Reach0|split;[reflexivity|split;[reflexivity|split;[|split;[exact Call|]]]]].
- change(Yx caller=Yx s);exact(eq_trans Data(f_equal(@Yx _)EntryFrame)).
- split;[exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Normal))|split;[reflexivity|split;[exact Scalars|split;[exact Rest|split;[exact(eq_trans(f_equal(@Yx _)End)Exit)|]]]]].
intros key I;change(FLOOKUP(locals caller)key=FLOOKUP(locals s)key);rewrite Kept,Slots by exact I;reflexivity.
Qed.
Local Opaque evaluate Yi.
  End Qc1E.
Module Qc1F.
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
Import QT QU Qap QaY QaM MessageFields Qtj QJ Qab QN Qm9.
Open Scope N_scope.
Import QCu QIs QGD QG Qgp Qhh QZ.
Lemma YhNA {F}(start site ready entry final t:state 64 F)child rec:code start=Yi ->reached QG.entry_call start Qtj.launch_tail site ->clock t<=clock site ->YCO[strlit "child_mark";strlit "child_mem_mark";strlit "out_start";strlit "out_size"]site ready -> (forall m,Ya ready(strlit "child_mark")m ->Yl entry rec 48=panSem.Word m) -> (forall m,Ya ready(strlit "child_mem_mark")m ->Yl entry rec 56=panSem.Word m) ->w2n rec+104<=w2n child ->Yeu entry final child rec ->memory t=memory final ->YbMV start t rec.
Proof.
intros M R Time Slots Saved SavedFp Gap Watch End.
assert(Site:reached QG.entry_call start(discard "start_child" launch_args)site)by(eapply reached_child;[exact R|apply seq_left_run]).
destruct(Yb6u start _ _ M Site)as(mode&Checked&Seen).
change(admissible mode(strlit "start_child")launch_args=true)in Checked.
destruct(Yb6v _ _ Checked)as(-> &_).
destruct Seen as(old&sp&fp&_&_&_&_&W&V).
exists sp,fp;split.
- unfold Yl;rewrite End,Watch by(exact(Y9t child rec rec 48 Gap(or_introl eq_refl)ltac:(lia)ltac:(lia))).
apply Saved;unfold Ya;rewrite Slots by(now left);exact W.
- split.
+unfold Yl;rewrite End,Watch by(exact(Y9t child rec rec 56 Gap(or_introl eq_refl)ltac:(lia)ltac:(lia))).
apply SavedFp;unfold Ya;rewrite Slots by(now right;left);exact V.
+exists(discard "start_child" launch_args),site,launch_args.
exact(conj Site(conj(conj eq_refl eq_refl)(conj Time(conj W V)))).
Qed.
End Qc1F.
Module Qc1G.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZV Qbwe QZ QT QU Qc8 Qaa QbQ Qap QfB QaG Q4N QbP QQ QbER QwM QbCI QJ QaS Qnk Qlr QN QG Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import HostMemory.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhNB(s:S)child rec:=YcG s child rec/\YhFN s child rec/\ (forall a,YeP s child a ->a=(child+n2w 88)%w \/a=(child+n2w 136)%w \/(w2n rec+104<=w2n a/\w2n a<w2n child)).
Theorem YhNC input ctxt s0 k(op opened entry:S)parent kind msg child rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_frame_open)op ->mapped op ->YZ op ->empty_word op ->YF op parent ->Yrz op ->Ya op(strlit "kind")kind ->Ya op(strlit "msg")msg ->evaluate(Yh guestFn_frame_open,op)=(Some(panSem.Return(ValWord child)),opened) ->mapped entry ->globals entry=globals opened ->(forall a,~YIJ rec a ->memory entry a=memory opened a) ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord rec) ->YH child ->w2n rec+104<=w2n child ->YhNB entry child rec.
Proof.
intros D start Reach Mo Arena Empty Act Cur Kind Msg Open Men G Keep R Fr Gap.
pose proof(YIz op opened _ Mo Arena Open Logic.I)as After.
pose proof(YI _ _ _ _ Open Mo)as Mz.
pose proof(Yuv _ _ _ _(strlit "evm_empty")Empty Open)as Em.
rewrite G in R.
destruct(Yf94 input ctxt s0 k op opened kind msg(ValWord child)D Reach Kind Msg Open After Em)as(c&r& [= <-] &Cr&_&Full).
rewrite R in Cr;injection Cr as<-.
destruct(YfRp input ctxt s0 k op opened kind msg(ValWord child)D Reach Kind Msg Open After Em)as(c&r& [= <-] &Cr&Where).
rewrite R in Cr;injection Cr as<-.
destruct(Yf9Q op opened parent kind msg(ValWord child)Mo Empty Act Cur Kind Msg Open)as(c&r&l& [= <-] &Cr&Slot&Pl).
rewrite R in Cr;injection Cr as<-.
destruct Fr as(_&Top&_).
specialize(Full ltac:(lia)).
change scratchEnd with 2965299200 in Top.
assert(Above:forall a,w2n rec+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;apply Keep;intros(i&I& ->);rewrite Yq in A by(pose proof(w2n_lt child);lia);lia. }
assert(Fields:forall i,i<=232 ->Yl entry child i=Yl opened child i).
{ intros i I;apply Above;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Same:forall a,YeP opened child a ->memory entry a=memory opened a).
{ intros a A;destruct(Where a A)as[->|[->|(Lo&_)]];[apply Fields;lia|apply Fields;lia|now apply Above]. }
split.
- apply(YoF opened entry child rec Full(YCh opened entry Mz Men));[intros low L;unfold YaJ;rewrite G;exact L|exact Same].
- split.
+exists l;split;[|rewrite Fields by lia;exact Slot].
intros b cap B C;rewrite Fields in B,C by lia;exact(Pl b cap B C).
+intros a A;exact(Where a(YfHB opened entry child rec a Full Same A)).
Qed.
End Qc1G.
Module Qc1H.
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
Import alignment.
Import SourceSemantics Parameters.
Import Qc1G QbWz QbX1 QbgV QbgU QbX3 QbX0 QZ QT Qag QU Qcu Qc8 Qaa QbQ Qap QbET QiK QaG QbP QQ QwM Qac Qai QjF QdI QiX QJ Qab Qnk QN QG Qwz Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Theorem YhND input ctxt s0 k lower(op opened entry final:S)parent kind msg fp sp child cr out:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start(Yh guestFn_frame_open)op ->mapped op ->YZ op ->YF op parent ->Yrz op ->Ya op(strlit "kind")kind ->Ya op(strlit "msg")msg ->FLOOKUP(globals op)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals op)(strlit "scratch_ptr")=Some(ValWord sp) ->evaluate(Yh guestFn_frame_open,op)=(Some(panSem.Return(ValWord child)),opened) ->globals entry=globals opened ->(forall a,~YIJ cr a ->memory entry a=memory opened a) ->reached QG.entry_call start(Yh guestFn_frame_start)entry ->YF entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->w2n cr+104<=w2n child ->scratchStart<=w2n cr ->Yl entry child 112=panSem.Word msg ->(YiP entry msg \/Yz1 entry child cr msg) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock final ->evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->YhNB entry child cr ->~YJ3 final.
Proof.
intros D start Mtop Reach Mo Arena Act Cur K M Fp Sp Open Gentry Keep Re Ev' Cur' Fr Gap Bottom Ptr Mode U P Time Body(Pkc&_&Wc).
pose proof(path_mapped _ _ _ _ Mtop Re)as Men.
assert(Emp:empty_word entry)by exact(Ye8 input ctxt s0 k _ _ entry(strlit "evm_empty")D Re(or_introl eq_refl)).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Room:w2n child+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Off:forall j,j<=232 ->w2n(child+n2w j)%w=w2n child+j)by(intros j J;apply Yq;lia).
assert(ScrE:forall a,YeP entry child a ->scratchStart<=w2n a)by(intros a A;destruct(Wc a A)as[->|[->|(Lo&_)]];[rewrite Off by lia;lia|rewrite Off by lia;lia|lia]).
assert(OutE:forall a,YeP entry child a ->a=(child+n2w 88)%w \/a=(child+n2w 136)%w \/w2n a<w2n child \/w2n child+280<=w2n a)by(intros a A;destruct(Wc a A)as[E|[E|(_&Hi)]];[left;exact E|right;left;exact E|right;right;left;exact Hi]).
destruct Mode as[Quiet|Mode].
{ destruct Arena as(hp&f&sp0& (_&Fe&Se) &_&_&Low&Fit&Top&_).
rewrite Fp in Fe;injection Fe as<-;rewrite Sp in Se;injection Se as<-.
destruct(YfS1 op opened parent kind msg fp sp(ValWord child)Mo Act Cur K M Fp Sp Low Fit Top Open)as(c3&r3&R3&_&Cur3&_&_&Fo).
injection R3 as<-;rewrite<-Gentry,Cur' in Cur3;injection Cur3 as<-.
refine(YgM9 input ctxt s0 k entry final child cr out(cr+n2w 103)%w msg D Mtop Re Emp Ev' Cur' Fr Gap Bottom Pkc ScrE OutE Ptr Quiet Body _ _).
- apply(YuF opened entry child _ Fr Fo).
intros cell Later;apply Keep;intros(off&Offs& ->).
rewrite !Yq in Later by lia;lia.
- rewrite Yq by lia;lia. }
assert(MoveC:forall en,reached(Yh guestFn_frame_start)entry prologue en ->Yj en=Yj entry ->forall a,YeP entry child a \/a=(child+n2w 8)%w \/a=(child+n2w 232)%w ->YxS en a).
{ intros en R Eq a Own.
apply(Y0C input ctxt s0 k lower entry en cr child msg D U P Re ltac:(rewrite Body;exact Time)Ev' Fr Ptr Bottom Mode R Eq).
destruct Own as[A|[->| ->]];[destruct(Wc a A)as[->|[->|H]]| |];try rewrite Off by lia;lia. }
pose proof(proj2(proj2 Mode))as Frc.
assert(Starter:YgM4 final child).
{ refine(YgMB input ctxt s0 k entry final child cr out(cr+n2w 103)%w D Mtop Re Emp Ev' Cur' Fr Gap Bottom Pkc ScrE OutE MoveC Body Frc _).
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YfS2 input ctxt s0 k entry final child cr out D Mtop Re Emp Ev' Cur' Fr Gap Bottom Pkc ScrE OutE MoveC Body)as(_&Ocf&_).
assert(ActF:YF final child).
{ unfold YF;rewrite<-Ev';exact(Yao _ _(proj1 active_writer_table)(Yh guestFn_frame_start,entry)(proj1 Men)ltac:(vm_compute;reflexivity)_ _ Body). }
exact(YgM5 final child ActF Starter(fun a A=>ScrE a(Ocf a A))).
Qed.
End Qc1H.
Module Qc1I.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ Qag Qcu Qap Qam QVF QbCE QaV Qbo QlX Qf5 QQi Q8R QdI QZZ QiX Qaf QJ QbK Qaj Qdx QY QN QG Qak.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YhNE ev a:=YeRV ev a \/a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w.
Theorem YhNF input ctxt initial k mid ev a r last:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)Yly mid ->FLOOKUP(globals mid)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YhNE ev a ->evaluate(Yly,mid)=(r,last) ->YaX r ->memory last a=memory mid a.
Proof.
intros D Site Active Record Floor Outside Run Flow.
assert(C0:code(set_clock k initial)=Yi)by(change(code initial=Yi);exact(evaluate_decls_functions _ guestAst initial D)).
pose proof(YN _ _ C0 _ _ Site)as C.
set(P:=fun s:state 64 HostMemory.HostMemory=>FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\memory s a=memory mid a).
assert(Same:forall s t,Yx t=Yx s ->P s ->P t).
{ intros s t E;unfold P;rewrite(f_equal snd E:globals t=globals s),(f_equal fst E:memory t=memory s);auto. }
assert(Keep:Yez Yly mid P Yly).
{ refine(YAr _ _ P Same _ _ _ _ _ dispatch_cell_checked).
- intros p Q s rr t At H E _;apply(Same s t);[|exact H].
exact(YgH _ YbTF p Q s t rr(YN _ _ C _ _ At)E).
- intros p f args Yes Here s b ls rt rr t At H Enter Body Good.
assert(Cs:=YN _ _ C _ _ At).
apply orb_true_iff in Yes as[Read|Mut].
+destruct Enter as(vs&_&L&_);rewrite Cs in L;apply(Same s t);[|exact H].
exact(YbTF _ Read _ _ _ _ L(set_locals ls(dec_clock s))t rr Cs Body).
+apply bool_decide_spec in Mut;subst f.
assert(Fn:FLOOKUP Yi(strlit "run_precompile")=Some([(strlit "idx",One)],(Yia,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Lookup&Tick).
pose proof(Yal _ _ _ _ _ _ _ _ _ Cs Fn Lookup)as ->.
assert(Enter:QJ.entry_call s(strlit "run_precompile")args Yia ls rt)by(exists vs;auto).
split.
*pose proof(YCw _ _(proj1 active_writer_table)_ _ _ _ _ _ Cs Enter(eq_refl:YnL(strlit "run_precompile")=true))as B.
rewrite(Yao _ _(proj1 active_writer_table) (_,set_locals ls(dec_clock s))Cs B rr t Body);exact(proj1 H).
*transitivity(memory s a);[|exact(proj2 H)].
destruct Outside as[Out|[->| ->]].
-- exact(YfGc input ctxt initial k p s args ls rt ev a rr t D(reached_trans _ _ _ _ _ _ Site At)Here Enter(proj1 H)Record Floor Out(Y5R a Floor)Body Good).
-- exact(YfH0 input ctxt initial k p s args ls rt ev 88 rr t D(reached_trans _ _ _ _ _ _ Site At)Here Enter(proj1 H)Record(or_introl eq_refl)Body Good).
-- exact(YfH0 input ctxt initial k p s args ls rt ev 136 rr t D(reached_trans _ _ _ _ _ _ Site At)Here Enter(proj1 H)Record(or_intror eq_refl)Body Good). }
exact(proj2(Keep mid r last(reached_root _ _)(conj Active eq_refl)Run Flow)).
Qed.
Theorem YhNG input ctxt initial k en ev msg a r t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)prologue en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YhNE ev a ->Yl en ev 112=panSem.Word msg ->YiP en msg ->evaluate(prologue,en)=(r,t) ->Yah r ->memory t a=memory en a.
Proof.
intros D Site Active Record Floor Outside Ptr Quiet Run Flow.
assert(C0:code(set_clock k initial)=Yi)by(change(code initial=Yi);exact(evaluate_decls_functions _ guestAst initial D)).
pose proof(YN _ _ C0 _ _ Site)as C.
assert(Good:r<>Some Error)by(intros ->;exact Flow).
destruct(Yd8k en t ev msg r C Active Ptr Quiet Good Run)as[(_&Same)|(mid&last&Prefix&Msg&Same&Dispatch&End)].
{ rewrite(f_equal fst Same:memory t=memory en);reflexivity. }
destruct(YazM en t ev msg r Active Ptr Run Good)as(Domain&_).
pose proof(Y0w en ev msg Active Domain Ptr)as Read.
set(decl:=Dec(strlit "msg")One(Ybc(strlit "ev")112)(Seq Ywq Yly):prog 64).
assert(Body:reached prologue en decl en).
{ change(reached(Seq panLang.Skip decl)en decl en);eapply reached_child;[exact(reached_root _ _)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Both:reached prologue en(Seq Ywq Yly)(YFh en msg)).
{ eapply reached_child;[exact Body|apply dec_run;[exact Read|reflexivity]]. }
assert(Actual:reached QG.entry_call(set_clock k initial)Yly mid).
{ eapply reached_trans;[exact Site|];eapply reached_child;[exact Both|exact(seq_right_run _ _ _ _ Prefix)]. }
rewrite(f_equal fst End:memory t=memory last).
assert(Ev:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord ev))by(now rewrite(f_equal snd Same:globals mid=globals en)).
rewrite(YhNF input ctxt initial k mid ev a r last D Actual Ev Record Floor Outside Dispatch).
- now rewrite(f_equal fst Same:memory mid=memory en).
- destruct r;exact Flow||contradiction.
Qed.
End Qc1I.
Module Qc1J.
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
Import QPQ Qc1I QZ QT Qag Qa4 QgH QdX Qh6 Qcu Qaa QbQ Qap QfB QaG Q4N QbP QaV QQ QwM Qac QXv QbBq QdI QbCI QbB0 QiX Qaf QJ Qab Qaj QaS QY QN QG QbB4 Qk1 QA9 QfP Qae.
Open Scope N_scope.
Local Opaque evaluate.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Local Example heap_key_handler:forallb(fun k=>call_global_check k(preserves_key k 5)YnY)[strlit "heap_ptr"]=true.
Proof. vm_compute;reflexivity. Qed.
  Lemma YhNH input ctxt s0 k p z rr ev rec msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start prologue p ->YF p ev ->YH ev ->YcG p ev rec -> (forall a,YeP p ev a ->scratchStart<=w2n a) -> (forall a,YeP p ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a) ->Yl p ev 112=panSem.Word msg ->YiP p msg ->evaluate(prologue,p)=(rr,z) ->Yah rr ->YfHD p ev rec z.
Proof.
intros D start M Root Act Fr Pk Scr Out Ptr Quiet Run Flow.
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros j J;apply Yq;change(dimword 64)with 18446744073709551616;lia).
apply(q_step p p z ev rec(conj Pk(conj(fun a A=>A)(conj eq_refl(conj eq_refl eq_refl))))Mp(YI _ _ _ _ Run Mp)).
- intros low Init.
refine(YfEo p z(fun u=>YaJ low(globals u))0 rr(proj1 Mp)Run Flow(N.le_0_l _)_ Init _).
+intros u t E;rewrite(f_equal snd E:globals t=globals u);auto.
+intros site f args u body ls rt r t Wr Here At Enter Ex Fl _ L.
exact(Y1W u t f args body ls rt r low(YN _ _(proj1 Mp)_ _ At)(Y5T f Wr)Enter L Ex Fl).
- intros a A.
refine(YhNG input ctxt s0 k p ev msg a rr z D Root Act Fr _ _ Ptr Quiet Run Flow).
+destruct A as[O|[->| ->]];[exact(Scr a O)|rewrite Off by lia;lia|rewrite Off by lia;lia].
+destruct A as[O|[->| ->]].
*destruct(Out a O)as[H|[H|H]];[right;now left|right;now right|left;now left].
*left;right;exists 8;split;[right;left;reflexivity|reflexivity].
*left;right;exists 232;split;[right;right;right;reflexivity|reflexivity].
Qed.
Theorem YhNI input ctxt s0 k s t ev rec ret msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start(Yh guestFn_frame_start)s ->empty_word s ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->YcG s ev rec -> (forall a,YeP s ev a ->scratchStart<=w2n a) -> (forall a,YeP s ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a) ->Yl s ev 112=panSem.Word msg ->YiP s msg ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->YcG t ev rec/\(forall a,YeP t ev a ->YeP s ev a) /\ memory t(ev+n2w 8)%w=memory s(ev+n2w 8)%w/\memory t(ev+n2w 232)%w=memory s(ev+n2w 232)%w/\ memory t(ev+n2w 88)%w=memory s(ev+n2w 88)%w.
Proof.
intros D start M Rs Empty Act Cur Fr Gap Rlow Pk Scr Out Ptr Quiet Run.
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
destruct(YW9 _ _ _(proj1 Ms)Run)as(en&z&before&last&Entry&C&Site&Path&Tail&End).
assert(Men:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Ms).
pose proof(reached_trans _ _ _ _ _ _ Rs Site)as Ren.
assert(Mem:memory en=memory s)by exact(f_equal memory Entry).
assert(Glo:globals en=globals s)by exact(f_equal globals Entry).
assert(MG:Yx en=Yx s)by(unfold Yx;rewrite Mem,Glo;reflexivity).
destruct(YfHE s s en ev rec MG Ms Men(conj Pk(conj(fun a A=>A)(conj eq_refl(conj eq_refl eq_refl)))))as(Pen&Oen&_&_&_).
assert(Ev:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev))by exact Act.
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yao _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite Glo;exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yao _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite Glo;exact Cur. }
assert(Mid:exists rr,evaluate(prologue,en)=(rr,z) /\Yah rr/\ FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\ FLOOKUP(globals before)(strlit "heap_ptr")=FLOOKUP(globals z)(strlit "heap_ptr") /\ forall a,Yfq ev rec a ->memory before a=memory z a).
{ destruct Path as[(v&B&_&S)|(v&handler&B&Err&S&Ch&Catch)].
- exists(Some(panSem.Return v));rewrite(f_equal globals S:globals before=globals z),(f_equal memory S:memory before=memory z).
split;[exact B|split;[exact Logic.I|split;[exact(proj2(Bind _ B))|split;[reflexivity|intros a _;reflexivity]]]].
- destruct(Yiv handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yj st=Yj z)by exact S.
assert(Mst:mapped st)by(change(mapped(Yj st));rewrite Hst;exact(YI _ _ _ _ B Men)).
assert(Em:empty_word st).
{ change(empty_word(Yj st));rewrite Hst;change(YiN z(strlit "evm_empty")).
refine(Yuv _ en z _ _ _ B);change(empty_word(Yj en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez&Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(Ypr st u ev rec err rv[strlit "heap_ptr"]heap_key_handler Mst Em V R Fr Gap Loc Hand)as(Keys&Safe).
destruct(YNU st u ev rec rv(proj1 Mst)V R Hand)as(_&Cu&_).
exists(Some(panSem.Exception(strlit "EvmErr")v));rewrite(f_equal globals Res:globals before=globals u),(f_equal memory Res:memory before=memory u).
split;[exact B|split;[reflexivity|split;[exact Cu|split]]].
+rewrite(Keys _(or_introl eq_refl));exact(f_equal(fun g=>FLOOKUP g(strlit "heap_ptr"))Gs).
+intros a Away;rewrite(Safe a Away);exact(f_equal(fun m=>m a)(f_equal memory Hst:memory st=memory z)). }
destruct Mid as(rr&B&Flow&Rb&Hb&Kb).
destruct(YLE _ _ _ _ Rb Tail)as(G&W).
assert(Gt:globals t=globals before)by(rewrite(f_equal globals End:globals t=globals last);exact G).
assert(Kt:forall a,Yfq ev rec a ->memory t a=memory z a).
{ intros a Away;rewrite(f_equal memory End:memory t=memory last),<-(Kb a Away).
destruct W as[->|(_&Safe)];[reflexivity|exact(Safe a(proj2 Away))]. }
pose proof(YI _ _ _ _ B Men)as Mz.
pose proof(YI _ _ _ _ Run Ms)as Mt.
destruct(YhNH input ctxt s0 k en z rr ev rec msg D M Ren ltac:(unfold YF;rewrite Glo;exact Ev)Fr Pen(fun a A=>Scr a(Oen a A))(fun a A=>Out a(Oen a A))ltac:(change(Yl(Yj en)ev 112=panSem.Word msg);rewrite Entry;exact Ptr)ltac:(change(YiP(Yj en)msg);rewrite Entry;exact Quiet)B Flow)as(Pz&Oz&K8&K232&K88).
assert(Hpz:exists hp,Yn z hp)by(destruct Pz as(tab&keys&nodes&ord&cap&size&stride&_&R&_);destruct(ready_heap z _ _ _ _ _ _ _ R)as(hp&H&_);exists hp;exact H).
destruct Hpz as(hp&Hpz).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Bank:forall j,(j=8 \/j=232 \/j=88) ->Yfq ev rec(ev+n2w j)%w).
{ intros j J;split;[intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];destruct J as[-> |[-> | ->]];rewrite !Off in E by lia;lia|intro E;apply(f_equal(@w2n 64))in E;destruct J as[-> |[-> | ->]];rewrite Off,R32 in E by lia;lia]. }
assert(Keep:forall a,YeP z ev a ->memory t a=memory z a)by(intros a A;exact(Kt a(Yf9S z ev rec hp a(YfC z ev rec Pz)Fr Hpz Rlow A))).
split;[|split;[|split;[|split]]].
- apply(YoF z t ev rec Pz(YCh z t Mz Mt));[|exact Keep].
intros low(h&H&L);exists h;rewrite Gt,Hb;exact(conj H L).
- intros a A;apply Oen,Oz;exact(YfHB z t ev rec a Pz Keep A).
- rewrite(Kt _(Bank 8(or_introl eq_refl))),K8;exact(f_equal(fun m=>m(ev+n2w 8)%w)Mem).
- rewrite(Kt _(Bank 232(or_intror(or_introl eq_refl)))),K232;exact(f_equal(fun m=>m(ev+n2w 232)%w)Mem).
- rewrite(Kt _(Bank 88(or_intror(or_intror eq_refl)))),K88;exact(f_equal(fun m=>m(ev+n2w 88)%w)Mem).
Qed.
End Qc1J.
Module Qc1K.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QmR Qc1G Qc1J QbgV QbgU QZ QT Qav Qaa QbQ Qap QbET QfB QaG QnH QQ Qeh QwM Qai QiX QJ QN Qqa QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Example child_start_cap_k:excludes_site YFp neutral(Yh guestFn_frame_start)=true/\ check_live false(Yh guestFn_frame_start)=true/\YrL(Yh guestFn_frame_start).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YhNJ input ctxt s0 k lower s t ev rec ret msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start(Yh guestFn_frame_start)s ->empty_word s ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Yl s ev 112=panSem.Word msg ->(YiP s msg \/Yz1 s ev rec msg) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->YhNB s ev rec ->YhNB t ev rec.
Proof.
intros D start M Rs Empty E Cur Fr Gap Rlow Ptr Mode U Pairs Time Run(Pk& (l&Pl&Slot) &Where).
assert(Range:forall a,YeP s ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w ->w2n rec<=w2n a).
{ pose proof Fr as(_&Top&_);change scratchEnd with 2965299200 in Top.
intros a A;destruct A as[O|[->| ->]].
- destruct(Where a O)as[->|[->|(Lo&_)]];[| |lia];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Scr:forall a,YeP s ev a ->scratchStart<=w2n a)by(intros a A;exact(N.le_trans _ _ _ Rlow(Range a(or_introl A)))).
assert(Out:forall a,YeP s ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a).
{ intros a A;destruct(Where a A)as[L|[L|(_&L)]];auto. }
assert(Result:YcG t ev rec/\(forall a,YeP t ev a ->YeP s ev a) /\ memory t(ev+n2w 8)%w=memory s(ev+n2w 8)%w/\memory t(ev+n2w 232)%w=memory s(ev+n2w 232)%w/\ memory t(ev+n2w 88)%w=memory s(ev+n2w 88)%w).
{ destruct Mode as[Quiet|Paid].
- exact(YhNI input ctxt s0 k s t ev rec ret msg D M Rs Empty E Cur Fr Gap Rlow Pk Scr Out Ptr Quiet Run).
- refine(YfS2 input ctxt s0 k s t ev rec ret D M Rs Empty E Cur Fr Gap Rlow Pk Scr Out _ Run).
intros en R SF a A.
exact(Y0C input ctxt s0 k lower s en rec ev msg D U Pairs Rs ltac:(rewrite Run;exact Time)E Fr Ptr Rlow Paid R SF a(Range a A)). }
destruct Result as(Full&Sub&K8&K232&K88).
split;[exact Full|split;[|intros a A;exact(Where a(Sub a A))]].
exists l;split.
- intros base cap B C;apply Pl;unfold Yl in*;[rewrite<-K8;exact B|rewrite<-K232;exact C].
- unfold Yl in*;rewrite K88;exact Slot.
Qed.
End Qc1K.
Module Qc1L.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbfA Qbtu QbgU QZ QT Qil QbQ Qap QaG QnN QbP QQ QbF Qac Qai QmV QJ Qab QN QG Qa2 Qk1 QiX QbFQ QbeA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qbtv Qk1 QRZ Qk0 QcS Qqa QmR Qav QnH Qeh Qkj QSx QbP QuV Qct Qes.
Local Example child_start_cap_k:excludes_site YFp neutral(Yh guestFn_frame_start)=true/\ check_live false(Yh guestFn_frame_start)=true/\YrL(Yh guestFn_frame_start).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YhNK input ctxt s0 k lower s t ev rec ret msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start(Yh guestFn_frame_start)s ->empty_word s ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Yl s ev 112=panSem.Word msg ->(YiP s msg \/Yz1 s ev rec msg) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Yhs s ev ->Yv8 s ev rec ->Ya9 t ev rec/\Yv8 t ev rec.
Proof.
intros D start MappedStart Rs Empty E Cur Fr Gap Rlow Ptr Mode U Pairs Time Run Placed Bank.
pose proof(path_mapped _ _ _ _ MappedStart Rs)as M.
assert(Both:YF t ev/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ YfA5 s t ev).
{ destruct Mode as[Quiet|Paid].
- destruct(YgdD input ctxt s0 k s t ev rec msg ret D Rs E Cur Fr Rlow Gap Ptr Quiet Run)as(Act&Cont&_).
split;[exact Act|split;[exact Cont|]].
intros a O.
exact(proj2(Y4x s t ev rec a ret M Empty E Cur Fr Gap(proj1(YeuK ev rec a Fr Gap O)) (YfXr input ctxt s0 k D s ev rec msg Rs E Cur Fr Rlow Gap Ptr Quiet a(or_introl O))Run)).
- destruct(YhA1 input ctxt s0 k lower s t ev rec ret msg D MappedStart Rs Empty E Cur Fr Gap Rlow Ptr Paid U Pairs Time Run)as(Act&Cont&_&Keep).
split;[exact Act|split;[exact Cont|]].
intros a O.
destruct(YeuK ev rec a Fr Gap O)as(Away&Low).
refine(Keep a ltac:(lia) (or_intror Low)_ Away).
destruct O as(i&I& ->);left;right;exists i;split;[cbn[List.In]in I;intuition congruence|reflexivity]. }
destruct Both as(Et&Ct&Fields).
pose proof Placed as(base&height&cap&fp&top&_&_&_&_&_&_&_&Top&Fp&Floor&Order&_).
destruct Bank as(b&n&old&B&Cap&Old&Bound&Side);rewrite Top in Old;injection Old as<-.
destruct child_start_cap_k as(Ex&Live&CapSafe).
assert(Init:YeK(w2n rec)(globals s))by(exists fp,top;auto).
destruct(Y2Q _ s t _ _(proj1 M)Ex Live CapSafe Init Run Logic.I)as(f&sp&Fptr&Sp&Range).
pose proof Fptr as Fpost;change(FLOOKUP(globals t)Y1x=Some(ValWord f))in Fptr;rewrite(Yb6h(Yh guestFn_frame_start)s t _(proj1 M)eq_refl Run)in Fptr;unfold Y1x in Fptr;rewrite Fp in Fptr;injection Fptr as<-.
assert(Next:Ya9 t ev rec).
{ split;[exact Et|split;[exact Ct|]].
split;[exact(Yuv _ s t _ _ Empty Run)|].
apply(YfA2 s t ev Placed Fields);exists fp,sp;intuition lia. }
assert(NewBank:Yv8 t ev rec).
{ exists b,n,sp;assert(W:forall i,List.In i[8;16;232] ->Yl t ev i=Yl s ev i)by(intros i I;apply Fields;exists i;auto).
rewrite(W 8 ltac:(cbn;auto)),(W 232 ltac:(cbn;auto));intuition lia. }
exact(conj Next NewBank).
Qed.
End Qc1L.
Module Qc1M.
Import Qc1H QbWz QbX4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbfA Qbtu QbgV QbgU QZ QT Qil Qaa QbQ Qap QaG QnN QbP QQ QbF Qac Qai QmV QJ Qab QN QG Qa2 QiX QbFQ QbeA Qc1G Qc1K Qbwe QfB QbCI Q4N.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaj Qkj QbP QuV Qct.
Import HostMemory.
Import ListNotations.
Import Qc1L Qqk Qlr Qnk Qc8 QU Qar.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhNL(s:S)child rec:=Ya9 s child rec/\Yv8 s child rec/\ (forall t:S,mapped t ->Yx t=Yx s ->YhNB t child rec/\~YJ3 t).
Lemma YhNM(s:S)child rec:mapped s ->YhNL s child rec ->YcG s child rec/\YhFN s child rec.
Proof.
intros M(_&_&Next).
destruct(Next s M eq_refl)as((Pk&Place&_) &_);exact(conj Pk Place).
Qed.
Lemma YhNN(s t:S)child rec:Yx t=Yx s ->YhNL s child rec ->YhNL t child rec.
Proof.
intros G(St&B&More).
split;[exact(YiU s t child rec G St)|split;[exact(Ydfe s t child rec G B)|]].
intros y Y E;exact(More y Y(eq_trans E G)).
Qed.
Theorem YhNO input ctxt s0 k lower(op opened entry final:S)parent kind msg fp sp len child rec ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start(Yh guestFn_frame_open)op ->mapped op ->YZ op ->empty_word op ->YF op parent ->Yrz op ->Ya op(strlit "kind")kind ->Ya op(strlit "msg")msg ->FLOOKUP(globals op)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals op)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n sp ->(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->Yl op msg 120=panSem.Word len ->w2n len+63<dimword 64 ->evaluate(Yh guestFn_frame_open,op)=(Some(panSem.Return(ValWord child)),opened) ->globals entry=globals opened ->(forall a,~YIJ rec a ->memory entry a=memory opened a) ->reached QG.entry_call start(Yh guestFn_frame_start)entry ->YF entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord rec) ->YH child ->Yl entry child 112=panSem.Word msg ->(YiP entry msg \/Yz1 entry child rec msg) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock final ->evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return ret),final) ->YhNL final child rec.
Proof.
intros D start M Reach Mo Arena Empty Act Cur Kind Msg Fp Sp Fit Where Room Len Good Open G Keep Hit E R Fr Ptr Mode U P Time Run.
pose proof(YIz op opened _ Mo Arena Open Logic.I)as After.
destruct(YV4 op opened parent kind msg fp sp len _ Mo Empty Act Cur Kind Msg Fp Sp Fit Where Room Len Good Open After)as(c&r& [= <-] &_&C&Low&Gap&Placed&_).
rewrite<-G,R in C;injection C as<-.
destruct(Ydff op opened parent kind msg fp sp len _ Mo Empty Act Cur Kind Msg Fp Sp Fit Where Room Len Good Open)as(c&r& [= <-] &C&Bank).
rewrite<-G,R in C;injection C as<-.
assert(Fields:forall i,List.In i[8;16;232] ->Yl entry child i=Yl opened child i).
{ intros i I;apply Keep;intros(j&Small&Eq).
pose proof(proj2(YeuK child rec _ Fr Gap(ex_intro _ i(conj I eq_refl))))as H.
rewrite Eq,Yq in H by(pose proof(w2n_lt child);lia);lia. }
pose proof(path_mapped _ _ _ _ M Hit)as Men.
pose proof(YhNC input ctxt s0 k op opened entry parent kind msg child rec D Reach Mo Arena Empty Act Cur Kind Msg Open Men G Keep R Fr Gap)as Seed.
pose proof(YhNJ input ctxt s0 k lower entry final child rec ret msg D M Hit(Ye8 input ctxt s0 k _ _ entry(strlit "evm_empty")D Hit(or_introl eq_refl))E R Fr Gap Low Ptr Mode U P Time Run Seed)as(Pk& (l&Pl&Slot) &Loc).
enough(Both:Ya9 final child rec/\Yv8 final child rec).
{ split;[exact(proj1 Both)|split;[exact(proj2 Both)|]].
intros t Mt Eq.
split.
2:{ intro Loss.
exact(YhND input ctxt s0 k lower op opened entry final parent kind msg fp sp child rec ret D M Reach Mo Arena Act Cur Kind Msg Fp Sp Open G Keep Hit E R Fr Gap Low Ptr Mode U P Time Run Seed(YgMI t final Eq Loss)). }
pose proof(f_equal fst Eq:memory t=memory final)as Mem.
split.
- apply(YoF final t child rec Pk(YCh final t(YI _ _ _ _ Run Men)Mt)).
+intros low Al;rewrite(f_equal snd Eq:globals t=globals final);exact Al.
+intros a _;now rewrite Mem.
- split.
+exists l;split;[|unfold Yl;rewrite Mem;exact Slot].
intros b cap B C;unfold Yl in B,C;rewrite Mem in B,C;exact(Pl b cap B C).
+intros a A;exact(Loc a(YfHB final t child rec a Pk ltac:(intros;now rewrite Mem)A)). }
refine(YhNK input ctxt s0 k lower entry final child rec ret msg D M Hit(Ye8 input ctxt s0 k _ _ entry(strlit "evm_empty")D Hit(or_introl eq_refl))E R Fr Gap Low Ptr Mode U P Time Run _ _).
- destruct Placed as(b&h&n&f&top&W).
exists b,h,n,f,top;rewrite !Fields by(cbn;tauto);now rewrite G.
- destruct Bank as(b&n&top&W).
exists b,n,top;rewrite !Fields by(cbn;tauto);now rewrite G.
Qed.
End Qc1M.
Module Qc1N.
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
Import QbeA Qc1D Qc1E QHO QbgS QbgV QbgU QZ QT QmC Qa4 QU Qgp Qhh Qb1 Qaa QbQ Qap QiK Qbk QaG Q4N Quk QQ QbF Qj1 Qg5 Qxf Qqk Qac Qai Qbr Qq8 QiX QJ Qab Qaj Qbv QId Qlr QY QN QG Qwz Qlk Qae QUA Qar Qc1F QGD Qc1M Qah Qco QjY Qc8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhNP input ctxt s0 k lower(s t:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Ybn s ->mapped s ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->(Ymc s \/YBm s) ->YC QG.entry_call(set_clock k s0)lower ->YB QG.entry_call(set_clock k s0)lower ->lower<=clock t ->evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->forall r,FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord r) ->YbMV(set_clock k s0)t r/\ (forall c,YF t c ->YhNL t c r) /\ FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord(load_table(memory t)r 56)).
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
destruct(YV4 en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybx en msg 120)CodeRoom Open Post)as(cc&cr& [= <-] &Act&Cur&Bottom&Gap&_&_).
assert(Mr:mapped ready)by(change(mapped(Yj ready));rewrite AF;exact Mo).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Room2:w2n cr+104<dimword 64)by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
destruct(YdAP Ybn s ready endcall cr rv After Mr CurR Scalars Resumed)as(entry&final&out&LocalStart&Men&Ge&Saved&SavedFp&Marks&Keep&Body&Fin).
assert(Gentry:globals entry=globals opened)by(rewrite Ge;exact(f_equal globals AF)).
destruct(Y5o en opened ev rec(n2w 1)msg _(proj1 Me)Ee Prev K M Open)as(c&r& [= <-] &_&Cr& (Parent&OldRec&Tag&_)).
rewrite Cur in Cr;injection Cr as<-.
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
assert(Observed:(YiP entry msg \/Yz1 entry child cr msg) /\FLOOKUP(globals final)(strlit "cur_cont")=Some(ValWord cr) /\Yeu entry final child cr).
{ destruct Rows as[Quiet|Rows].
- assert(Q:YiP entry msg).
{ exact(YdDf site entry msg(w2n msg)Room(N.le_refl _)(YCh site entry Msite Men)HighCell(Qt Quiet)). }
destruct(YgdD input ctxt s0 k entry final child cr msg out D(reached_trans _ _ _ _ _ _ Root LocalStart)Ev' Cur' Fr Bottom Gap Ptr Q Body)as(_&CurF&Watch&_).
exact(conj(or_introl Q)(conj CurF Watch)).
- assert(Q:Yz1 entry child cr msg).
{
- split.
+apply NNPP;intro Miss.
refine(Ygip s entry site msg hp _ _(fun i I=>Fields i ltac:(lia))Args Miss Rows).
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
pose proof(Ya7 _ _ _ _ _ _ _ _ LocalStart Run Body)as Cl.
destruct(Ygit input ctxt s0 k lower entry final child cr msg out D U Pairs(N.le_trans _ _ _ Time Cl) (reached_trans _ _ _ _ _ _ Root LocalStart)Ev' Cur' Fr Bottom Gap Ptr Q Body)as(_&CurF&Watch&_).
exact(conj(or_intror Q)(conj CurF Watch)). }
destruct Observed as(Mode&CurF&Watch).
assert(SavedCell:Yl entry cr 56=panSem.Word fp).
{ apply SavedFp;unfold Ya;rewrite Slots by(cbn;auto);exact Mark. }
intros r Rr;rewrite(f_equal snd Final:globals t=globals final),CurF in Rr;injection Rr as<-.
split.
{ refine(YhNA(set_clock k s0)site ready entry final t child cr(evaluate_decls_functions _ guestAst s0 D) (reached_trans _ _ _ _ _ _ Root R)_ Slots Saved SavedFp Gap Watch(f_equal fst Final)).
pose proof(Ya7 _ _ _ _ _ _ _ _ R Run Launch).
pose proof(evaluate_clock _ _ _ _ Launch);lia. }
split.
{ assert(Init:mapped(set_clock k s0))by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(Ya7 _ _ _ _ _ _ _ _ LocalStart Run Body)as Cl.
assert(Same:forall a,~Qnk.YIJ cr a ->memory entry a=memory opened a).
{ intros a A;rewrite Keep by exact A;now rewrite(f_equal memory AF:memory ready=memory opened). }
pose proof(YhNO input ctxt s0 k lower en opened entry final ev(n2w 1)msg fp msg _ child cr out D Init(reached_trans _ _ _ _ _ _ Root LocalOpen)Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybx en msg 120)CodeRoom Open Gentry Same(reached_trans _ _ _ _ _ _ Root LocalStart)Ev' Cur' Fr Ptr Mode U Pairs ltac:(lia)Body)as St.
pose proof(YhNN final t child cr Final St)as Ready.
intros c A;pose proof(proj1(proj1 Ready))as ActiveEnd;unfold YF in A,ActiveEnd;rewrite ActiveEnd in A;now injection A as<-. }
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord(theWord(Yl t cr 56)))).
unfold Yl;rewrite(f_equal fst Final:memory t=memory final), (Watch _(Y9t child cr cr 56 Gap(or_introl eq_refl)ltac:(lia)ltac:(lia))).
unfold Yl in SavedCell;rewrite SavedCell;exact Fp.
Qed.
End Qc1N.
Module Qc1O.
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
Import Qc1B Qbx3 Qc1N Qbwk QbgS Qb1 Qaa Qap QbD QQ Qai Qq8 QJ Qbv QN QG Qlk Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhNQ input ctxt s0 k lower(s t:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Ybn s ->mapped s ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->(Ymc s \/YBm s) ->YC QG.entry_call(set_clock k s0)lower ->YB QG.entry_call(set_clock k s0)lower ->lower<=clock t ->evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->Yad s ev ->forall r,FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord r) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord(load_table(memory t)r 56)) /\ YhMz t ev(load_table(memory t)r 56).
Proof.
intros D Root Ms Ga Fr Gap Stack Mode U Pairs Time Run(fp&Ptr&Base&Len&Fit)r Cur.
pose proof(proj2(proj2(YhNP input ctxt s0 k lower s t ev rec D Root Ms Ga Fr Gap Stack Mode U Pairs Time Run r Cur)))as Mark.
split;[exact Mark|];rewrite Mark in Ptr;injection Ptr as<-.
assert(Keep:forall a,w2n rec<=w2n a ->(forall i,List.In i[144;152;216] ->a<>(ev+n2w i)%w) ->memory t a=memory s a).
{ destruct Mode as[Quiet|Rows].
- exact(YhFd input ctxt s0 k s t ev rec D Root Ms Ga Fr Gap Stack Quiet Run).
- exact(YhG8 input ctxt s0 k lower s t ev rec D Root Ms Ga Fr Gap Stack Rows U Pairs Time Run). }
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=216 ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros;apply Yq;change(dimword 64)with 18446744073709551616;lia. }
assert(Fields:forall i,i<=40 ->load_table(memory t)ev i=load_table(memory s)ev i).
{ intros i Bound;unfold load_table;f_equal;apply Keep;[rewrite Off by lia;lia|].
intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;rewrite !Off in Eq by lia;lia. }
unfold YhMz;rewrite !Fields by lia;auto.
Qed.
End Qc1O.
Module Qc1P.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import string.
Import QiZ QmR QyV Qav QaF Q4O Qwg QaI Qaf Qaq QJ QN Qlk Qar.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate.
Definition YhNR(p:prog 64):bool:=match p with|Dec k _ _ _=>bool_decide(k=strlit "empty") |DecCall k _ _ _ _=>bool_decide(k=strlit "child_mark") |_=>false end.
Example cursor_excluded:forallb(YaD YhNR Ynx)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Section Reach.
Context {F:Type}(start:state 64 F)(lower floor:N).
Let root:=Yz.
Hypothesis Code:code start=Yi.
Hypothesis Arenas:forall p s args,reached root start p s ->YJ p(strlit "frame_mem_alloc")args ->lower<=clock s ->YZ s.
Let AtFloor(s:state 64 F):=Yg59 floor(globals s).
Let Valid p(s:state 64 F):=YrL p/\(lower<=clock s ->AtFloor s).
Let Closed p:=excludes_site YhNR Ynx p=true.
Lemma YhNS p s q u:reached root start p s ->YrL p ->child_run p s q u ->Y1y(Yg59 floor)lower q u.
Proof.
intros Site Pure Edge;destruct(YbM0 p s q u Edge(YN _ _ Code _ _ Site)Pure)as[Safe|Writer].
- exact(Yg5E root start Code fp_dispatch_root floor lower Arenas(q,u) (reached_child _ _ _ _ _ _ Site Edge)Safe).
- exact(Yg5D root start Code fp_dispatch_root floor lower Arenas p s q u Site Writer).
Qed.
Lemma YhNT p s q u:reached root start p s ->Valid p s ->child_run p s q u -> (lower<=clock u ->AtFloor u).
Proof.
intros Site(Safe&Range)Edge Low;specialize(Range(N.le_trans _ _ _ Low(YBG _ _ _ _ Edge))).
destruct Edge;try exact Range.
- exact(YhNS _ _ _ _ Site Safe(seq_left_run _ _ _)_ _ H I Low Range).
- exact(YhNS _ _ _ _ Site Safe(while_body_run _ _ _ _ H H0 H1)_ _ H2 ltac:(destruct H3 as[->| ->];exact I)Low Range).
- exact(YhNS _ _ _ _ Site Safe(called_run _ _ _ _ _ _ _ H)_ _ H0 I Low Range).
- exact(YhNS _ _ _ _ Site Safe(bound_run _ _ _ _ _ _ _ _ _ H)_ _ H0 I Low Range).
Qed.
Theorem YhNU:AtFloor start ->YrL root ->forall p s,reached root start p s ->YhNR p=true ->lower<=clock s ->AtFloor s.
Proof.
intros Init Pure p s Path Mark Low.
assert(Track:Valid p s \/Closed p).
{ clear Mark Low;induction Path.
- left;split;auto.
- pose proof(YN _ _ Code _ _ Path)as C.
destruct IHPath as[[Safe Range]|Disjoint].
+destruct(YbM0 _ _ _ _ H C Safe)as[Child|Writer].
*left;split;[exact Child|exact(YhNT _ _ _ _ Path(conj Safe Range)H)].
*right;destruct Writer as(f&args&ls&sh&W&_&Enter&_).
exact(YeI YhNR Ynx cursor_excluded _ _ _ _ _ _ C Enter(YbM2 f W)).
+right;exact(Yy5 YhNR Ynx cursor_excluded _ _ _ _ C H Disjoint). }
destruct Track as[[_ V]|X];[exact(V Low)|].
pose proof(YaR YhNR Ynx cursor_excluded p s p s(YN _ _ Code _ _ Path)X(reached_root _ _));congruence.
Qed.
End Reach.
Theorem YhNV {F}(s t:state 64 F)lower p old fresh:code s=Yi -> (forall q u args,reached Yz s q u ->YJ q(strlit "frame_mem_alloc")args ->lower<=clock u ->YZ u) ->reached Yz s p t ->(p=Ybn \/p=nonce_tail false) ->lower<=clock t ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord old) ->FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fresh) ->w2n old<=w2n fresh.
Proof.
intros M A R Case Time H T.
destruct(YhNU s lower(w2n old)M A(ex_intro _ old(conj H(N.le_refl _)))dispatch_directly_safe p t R ltac:(destruct Case as[->| ->];reflexivity)Time)as(fp&Ptr&Bound).
rewrite T in Ptr;injection Ptr as<-;exact Bound.
Qed.
  End Qc1P.
Module Qc1Q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QmR Qc1B Qc1P QyV Qav QaF Q4O Qbc Qaf Qaq QzN QJ Qbv QY QN Qlk Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
  Definition YhNW(d y:S)parent rec lower:Prop:=exists p a q z t v, (p=Ybn \/p=nonce_tail false) /\reached Yz d p a/\lower<=clock a/\ (q=Ybn \/q=YeQ) /\reached Yz d q z/\ evaluate(q,z)=(Some(panSem.Return v),t) /\lower<=clock t/\globals y=globals t/\ let mark:=load_table(memory y)rec 56 in FLOOKUP(globals a)(strlit "frame_mem_ptr")=Some(ValWord mark) /\ FLOOKUP(globals z)(strlit "frame_mem_ptr")=Some(ValWord mark) /\YhMz y parent mark.
Lemma YhNX(d y:S)parent rec lower old top:code d=Yi -> (forall q u args,reached Yz d q u ->YJ q(strlit "frame_mem_alloc")args ->lower<=clock u ->YZ u) ->YhNW d y parent rec lower ->FLOOKUP(globals d)(strlit "frame_mem_ptr")=Some(ValWord old) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord top) ->let mark:=load_table(memory y)rec 56 in w2n old<=w2n mark<=w2n top/\YhMz y parent mark.
Proof.
intros M A(p&a&q&z&t&v&P&At&Time&Q&Site&Run&Late&Exit&Old&Mark&Saved)Ptr End.
split;[split|exact Saved].
- exact(YhNV d a lower p old _ M A At P Time Ptr Old).
- rewrite Exit in End.
assert(Ex:excludes_site Yg56 Yg57 q=true)by(destruct Q as[->| ->];vm_compute;reflexivity).
assert(Safe:YrL q)by(destruct Q as[->| ->];intros k In;vm_compute;reflexivity).
destruct(Yg5F q z(YN _ _ M _ _ Site)Ex Safe(w2n(load_table(memory y)rec 56))lower(fun node u args Sub=>A node u args(reached_trans _ _ _ _ _ _ Site Sub))_ t Run Logic.I Late(ex_intro _ _(conj Mark(N.le_refl _))))as(fp&Fp&Le).
rewrite End in Fp;injection Fp as<-;exact Le.
Qed.
End Qc1Q.
Module Qc1R.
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
Import QkN Qc1O Qc1B Qc1Q QbsD QbgS QcE Qb1 QaF Qap QbJ QaG QbD QQ Qbu Qai Qq8 Qaq QJ Qaj QN QG Qlk Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhNY input ctxt s0 k lower(d s t:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Ybn s ->reached Yz d Ybn s ->mapped s ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->(Ymc s \/YBm s) ->YC QG.entry_call(set_clock k s0)lower ->YB QG.entry_call(set_clock k s0)lower ->lower<=clock t ->evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->Yad s ev ->forall r,FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord r) ->YhNW d t ev r lower.
Proof.
intros D Root Site M Ga Fr Gap Stack Mode U Pairs Time Run Pl r Cur.
destruct(YhNQ input ctxt s0 k lower s t ev rec D Root M Ga Fr Gap Stack Mode U Pairs Time Run Pl r Cur)as(Mark&Saved).
pose proof(evaluate_clock _ _ _ _ Run)as Le.
exists Ybn,s,Ybn,s,t,(ValWord(n2w 1)).
refine(conj(or_introl eq_refl)(conj Site(conj(N.le_trans _ _ _ Time Le)(conj(or_introl eq_refl)(conj Site(conj Run(conj Time(conj eq_refl(conj Mark(conj Mark Saved)))))))))).
Qed.
Lemma YhNZ(d t u:S)parent rec lower:Yx u=Yx t ->YhNW d t parent rec lower ->YhNW d u parent rec lower.
Proof.
intros Eq(p&a&q&z&last&v&P&At&Time&Q&Site&Run&Late&Exit&Rest).
exists p,a,q,z,last,v;refine(conj P(conj At(conj Time(conj Q(conj Site(conj Run(conj Late _))))))).
split;[rewrite(f_equal snd Eq:globals u=globals t);exact Exit|].
unfold YhMz;rewrite(f_equal fst Eq:memory u=memory t);exact Rest.
Qed.
Lemma YhNa(start s d y:S)parent prev tail lower:code d=Yi ->globals d=globals s -> (forall q u args,reached Yz d q u ->YJ q(strlit "frame_mem_alloc")args ->lower<=clock u ->YZ u) ->Yb4 start s ->YWL start y ->YaC s parent prev tail ->YmV s y parent prev -> (forall ev,YF y ev ->Yad y ev) -> (forall old top,FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord old) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord top) ->w2n old<=w2n top) -> (~YF y parent ->forall rec,FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) ->YhNW d y parent rec lower) ->Yb4 start y.
Proof.
intros M Eq Ar Bank Live Chain(Obs&Len&Case)Pl Mono Capture.
destruct Case as[(E&C&_) | (child&rec&kind&msg&E&C&Fr&Gap&High&NZ&Link&_)].
- refine(YhN0 start s y parent prev tail parent prev Bank Live Chain Obs E C(Pl _ E)_).
intros old top A B;left;exact(conj eq_refl(conj eq_refl(Mono old top A B))).
- refine(YhN0 start s y parent prev tail child rec Bank Live Chain Obs E C(Pl _ E)_).
intros old top A B;right;exists kind,msg;split;[exact NZ|split;[exact Link|]].
assert(Diff:~YF y parent).
{ destruct Bank as(e&r&frames&root&stack& ((A0&R0&_) &_) &Nest&_).
destruct Chain as(A1&R1&_).
unfold YF in A0;rewrite A1 in A0;injection A0 as<-;rewrite R1 in R0;injection R0 as<-.
destruct(YaK _ _ _ Nest)as((_&Sep&_) &_).
intro Same;unfold YF in E,Same;rewrite E in Same;injection Same as ->;lia. }
exact(YhNX d y parent rec lower old top M Ar(Capture Diff rec C)ltac:(now rewrite Eq)B).
Qed.
End Qc1R.
Module Qc1S.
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
Import QkN Qc1R Qc1Q QbsE QbsD QcE QT QU QgH QaF Q4O Qap QbJ QaG Qft QbD QQ Qbc Qay Qaq QJ Qab Qa9C Qgz QN QJ8 Qao QfP Qar QGD QaU QZ QbF Qc1M.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhNb(start d y:S)rec:=forall t,memory t=memory y ->clock t<=clock(snd(evaluate(Yz,d))) ->YbMV start t rec.
Lemma YhNc(start d y mid:S)rec p h r:reached Yz d p h ->evaluate(p,h)=(r,mid) ->memory y=memory mid ->YbMV start mid rec ->YhNb start d y rec.
Proof.
intros Visit Run Mem Pair t E Time.
pose proof(YaP _ _ _ _ Visit)as H;rewrite Run in H;cbn[snd]in H.
apply(YbMW start mid t rec Pair ltac:(lia));unfold Yl;now rewrite E,Mem.
Qed.
Definition YhNd(start d y:S)ev lower:Prop:= ~YF y ev ->forall rec,FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) ->YhNW d y ev rec lower/\YhNb start d y rec/\ (forall c,YF y c ->YhNL y c rec).
Theorem YhNe op(start a out:S)ev rec lower:List.In op[240;241;242;244;245;250] ->eval a Yar=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev -> (forall h y r,reached Yz a(Yh(Yax op))h ->Yj h=Yj a ->evaluate(Yh(Yax op),h)=(Some(panSem.Return r),y) ->YmV a y ev rec/\YhNd start a y ev lower) -> (forall h y exn,reached Yz a(Yh(Yax op))h ->Yj h=Yj a ->evaluate(Yh(Yax op),h)=(Some(Exception(strlit "EvmErr")exn),y) ->Ysx a y ev rec) ->evaluate(Yz,a)=(None,out) ->YmV a out ev rec/\YhNd start a out ev lower.
Proof.
intros Kind Fetch M Fe Gap Success Failed Call.
pose proof(reached_root Yz a)as Site.
split.
- exact(Yh6Y op Yz a a out ev rec Kind Site Fetch M Fe Gap(fun h y r V E R=>proj1(Success h y r V E R))Failed Call).
- set(en:=Ya2 a(n2w op)).
pose proof(Yjn Yz a a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Valid:YbN7 op=true)by(destruct Kind as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];reflexivity).
pose proof(proj2(YbNy op Valid))as Fn.
destruct(Yaz YA Yz a)as(k&W).
destruct(YhL a out _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
+destruct(YBO Yz a en z op _ _ rv(Y9l op Kind)Fn(proj1 M)Hop Dispatch Run)as(x&y&val&Visit&Eq&Eval&Fin).
change(YhNd start a(Yj z)ev lower).
rewrite Fin;exact(proj2(Success x y val Visit Eq Eval)).
+destruct(YBN Yz a en z op _ _ exn(Y9l op Kind)Fn(proj1 M)Hop Dispatch Run)as(x&y&Visit&Eq&Eval&Fin).
assert(Bad:Ysx a z ev rec).
{ change(Ysx a(Yj z)ev rec);rewrite Fin;exact(Failed x y exn Visit Eq Eval). }
destruct Bad as(Ez&Cz&Bz&Obs&Len&Pay).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(Ypr entry u ev rec err v[strlit "ev";strlit "cur_cont"]ltac:(vm_compute;reflexivity)Mz Bz Ez Cz Fe Gap Arg Exec)as(Keys&Words).
intros No;exfalso;apply No;change(YF(Yj out)ev);rewrite End.
change(YF u ev);unfold YF;rewrite Keys by(now left);exact Ez.
Qed.
Definition YhNf(start s y:S):= (forall e,YF s e ->~YF y e ->forall r,FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord r) ->YbMV start y r/\ (forall c,YF y c ->YhNL y c r)) /\ (YWL start y ->(forall e,YF y e ->Yad y e) ->Yb4 start y).
Theorem YhNg op(start s a out y:S)ev rec tail lower:Yb4 start s ->clock y<=clock out ->YaC s ev rec tail ->Yj a=Yj s ->Yj y=Yj out -> (forall p u args,reached Yz a p u ->YJ p(strlit "frame_mem_alloc")args ->lower<=clock u ->YZ u) ->lower<=clock out ->List.In op[240;241;242;244;245;250] ->eval a Yar=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev -> (forall h y r,reached Yz a(Yh(Yax op))h ->Yj h=Yj a ->evaluate(Yh(Yax op),h)=(Some(panSem.Return r),y) ->YmV a y ev rec/\YhNd start a y ev lower) -> (forall h y exn,reached Yz a(Yh(Yax op))h ->Yj h=Yj a ->evaluate(Yh(Yax op),h)=(Some(Exception(strlit "EvmErr")exn),y) ->Ysx a y ev rec) ->evaluate(Yz,a)=(None,out) ->YhNf start s y.
Proof.
intros Bank Bound Chain E End Ar Time Kind Fetch M Fe Gap Success Failed Call.
destruct(YhNe op start a out ev rec lower Kind Fetch M Fe Gap Success Failed Call)as(Result&Switch).
assert(Sw:YhNd start a y ev lower).
{ change(YhNd start a(Yj y)ev lower);rewrite End;exact Switch. }
split.
{ intros e A;pose proof(proj1 Chain)as B;unfold YF in A,B;rewrite B in A;injection A as<-.
intros No r Cur;destruct(Sw No r Cur)as(_&Origin&Ready);split;[|exact Ready];apply(Origin y eq_refl);rewrite Call;exact Bound. }
intros Live Pl.
refine(YhNa start s a y ev rec tail lower(proj1 M) (f_equal globals E)Ar Bank Live Chain _ Pl _ _).
- change(YmV(Yj s)(Yj y)ev rec);rewrite<-E,End;exact Result.
- intros old top Ptr Top.
rewrite<-(f_equal globals E:globals a=globals s)in Ptr.
rewrite(f_equal globals End:globals y=globals out)in Top.
destruct(Yg5G a out(w2n old)lower None(proj1 M)Ar Call Logic.I Time(ex_intro _ old(conj Ptr(N.le_refl _))))as(fp&F&FloorEnd).
rewrite Top in F;injection F as<-;exact FloorEnd.
- intros No r Cur;exact(proj1(Sw No r Cur)).
Qed.
End Qc1S.
Module Qc1T.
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
Import QbvD Qno QbWw Qeb QmB QA1 QbgI Qbbl QE5 QcE Qas QT Qaw QdM Qan QaF FrameIterationWork Qa3 Q4O QbS QbJ QaG Qft QbD Qcj QaE QoL Qbp QaP QQ QaH Qba Qbu Qb7 Qac Qai Qaq QJ QaU Qab QY QN QG Qaz Qar.
Import Qc1S QbF.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(Yh2 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Theorem YhNh lower input ctxt s0 k sys x y kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n pl ->w2n(YE bs)+64<=w2n log ->Yaj bs tx ->Qbp.driver_prefix head x ->Yam Yap x=true ->Ygn start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x ->Yb4 start x ->YfD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->G x ->Yfn bs tx msg fence first x ->Yge x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb ->YZ x ->YlF x ->evaluate(YR,dec_clock x)=(None,y) ->YXH(dec_clock x)y -> (forall en(b:word 8)h z r ev rec tail, (exists pc,en=Ybp(YaZ(dec_clock x))pc) ->reached YR(dec_clock x)Yz en ->Yj en=Yj x ->List.In(w2n b)[240;241;242;244;245;250] ->YaC x ev rec tail ->Yad x ev ->reached Yz en(Yh(Yax(w2n b)))h ->Yj h=Yj en ->evaluate(Yh(Yax(w2n b)),h)=(r,z) -> (exists v,r=Some(panSem.Return v)) ->YhNd start en z ev lower) ->YhNf start x y.
Proof.
intros D Equal main M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint Gx Read Logs Layout Arena(base&credit& (_&e&q&A&_&Al&_) &_)Run(pc&b&u&Pc&Fetch&Price&Kind&Site&Call&End)Rule.
set(en:=Ybp(YaZ(dec_clock x))pc)in*.
pose proof Bank as(ev&rec&tail&root&stack&Live&Nest&Spill&_&_&Buffer&_).
pose proof(proj1 Live)as(E&R&_).
unfold YF in E,A;rewrite E in A;injection A as<-.
assert(C:YaC x ev rec tail)by exact(conj E(conj R Spill)).
destruct(proj2(proj1(proj1 Sep))ev rec tail C)as((l&X) &_).
pose proof(YfR x en root stack ev rec tail l Nest eq_refl eq_refl X)as Xe.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof Arena as(hp&fp&sp& (Hp&_) &_).
assert(Bytes:List.In(w2n b)[240;241;242;244;245;250])by(cbn[List.In];intuition congruence).
assert(Mx:mapped en)by exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Path(Yck head x Pr)))).
destruct(Yfo x On)as(w&Guard&Pos&Tick).
pose proof(reached_trans _ _ _ _ _ _ Path(Yck head x Pr))as Visit.
assert(Iter:reached main sys YR(dec_clock x))by exact(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard Pos Tick)).
pose proof(reached_trans _ _ _ _ _ _ Iter Site)as Disp.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Disp))as EndTime.
rewrite Call in EndTime;cbn[snd]in EndTime.
refine(YhNg(w2n b)start x en u y ev rec tail lower Bank(Ya7 _ _ _ _ _ _ _ _ Site Run Call)C eq_refl End _ EndTime Bytes Fetch Mx Fr Gap _ _ Call).
{ intros p st args Sub Here Low.
assert(Alc:alloc_site p=true)by(destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[->_];cbn[alloc_site];apply bool_decide_spec;reflexivity).
assert(Base:base_addr start=n2w sourceBase)by(rewrite Equal;exact(Yaa _ _ _ D)).
exact(Yg58 start st p lower M Base U P Alc(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Disp Sub))Low). }
all:intros h z v Hit H Body;pose proof(YhCw start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lower input ctxt s0 k sys x kb en ev rec b h z _ D Equal M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint Gx Read Logs Layout Arena Bytes Site Buffer eq_refl Live Al Hit H Body)as Out.
- exact(conj Out(Rule en b h z _ ev rec tail(ex_intro _ pc eq_refl)Site eq_refl Bytes C Buffer Hit H Body(ex_intro _ v eq_refl))).
- exact(Out eq_refl).
Qed.
End Cleanup.
End Qc1T.
Module Qc1U.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QXZ QfZ QbmE Qbfj Qbfn Qyi QIU QbmF QyV Qdl QbZ Qas QZ Qhw QT QU Qb1 QaF Qap Qbk QaE QQ Qba Qac QJ Qab QY Qnc QN Qc5 QaG QG Qaz Qbb Qoa QEF Qbdr Qaa.
Import lemmas.
Import QHY QbD QFc Qah Qbv QbF QSl Qbfn Qyi.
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
Theorem YhNi input ctxt s0 k d kb h t second r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d(creation_body second)h ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YE bs)+64<=w2n log ->Ygv2 s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->exists after stop o ev rec ca sender,Ygh1 t r stop o/\ reached(creation_body second)h(nonce_tail false)after/\ evaluate(nonce_tail false,after)=(o,stop) /\ ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\ YH ev/\w2n rec+104<=w2n ev/\YaE after ev rec/\ Ybu after bs pl rows n bo arr tx log builder msg fence first/\ Ya after(strlit "sender_address")sender/\Ycp bs tx msg fence first after sender/\ Ya after(strlit "contract_address")ca/\Yci after bs tx msg fence first ca/\ YaE s ev rec/\ Yad after ev/\record_words s after rec/\Yp3 s after ev/\ Ygv0 s bs pl rows n bo arr tx log buf address msg fence first lo after ev rec kb.
Proof.
intros D start Site Via SK Before After HighGap(pre&u&ls&rt&mid&o&ev&rec&x&ls' &z&val&last&_&_&_&_&At&Out&Setup&Generic&Flow&_&Fr&Gap&Pre&_&_&_&Post&_&Back&_& (LivePost&Rec&_&_&Log&Zero) &prior&ca&_&LiveP&Hp&Al&_&_&_&_&_&_&_&entry&after&stop&sender&Witness&LiveU&Record&Fields&R&Tables&Stack&High&Heap&CA&Sender&Key&Next&Run&Final).
pose proof LiveP as((_&_& (((RM&_) &_) &_) &_) &_).
pose proof(YgUd prior after bs tx msg fence first ca pl rows n bo arr log builder RM Hp Al R)as Owner.
exists after,stop,o,ev,rec,ca,sender.
split;[exact(Ygh3 _ _ _ _ _ _ _ Out Generic(eq_trans Back Final))|].
split;[exact(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Post Next))|].
split;[exact Run|];split;[exact Flow|];split;[exact Fr|];split;[exact Gap|];split;[exact Stack|].
split;[exact Tables|];split;[exact Sender|];split;[exact Key|];split;[exact CA|];split;[exact Owner|].
destruct Setup as(p&c&_&_&Original&Old&_&_&_&_&_&_& (tail&root&stack&_&_&hp&_&_&_&_&_&Up&_) &_).
pose proof(proj1 Pre)as(E0&C0&_);pose proof(proj1 Old)as(E1&C1&_).
unfold YF in E0,E1;rewrite E0 in E1;injection E1 as<-;rewrite C0 in C1;injection C1 as<-.
split;[exact Original|].
split.
{ destruct(proj1(proj2 LiveU))as(ptr&Name&Base&Len&Fit).
destruct Witness as(_&Mark&_&_&v&fin&RunC&BackC).
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Via(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Post Mark)))))as Me.
exists ptr;split.
- rewrite(f_equal globals BackC:globals after=globals fin).
rewrite(Yggo entry fin guestFn_modify_state_commit v(proj1 Me) (or_intror(or_intror eq_refl))RunC(strlit "frame_mem_ptr")ltac:(cbn[frame_keys List.map List.In];auto 8));exact Name.
- assert(Keep:forall i,i<=40 ->load_table(memory after)ev i=load_table(memory entry)ev i).
{ intros i Small;unfold load_table;rewrite High;[reflexivity|].
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite !Keep by lia;exact(conj Base(conj Len Fit)). }
split.
{ intros i I;unfold Yl.
assert(Slot:w2n(rec+n2w i)%w=w2n rec+i)by(apply Yq;pose proof(w2n_lt ev);lia).
rewrite High,Record,Rec by lia;exact(proj1(proj2 Up)i I). }
split.
{ intros q H;rewrite High by lia.
destruct LiveU as((_&_&_&_&Hi) &_);exact(Hi q H). }
exact(Ygv1 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec _ entry after sender D Site(reached_trans _ _ _ _ _ _ Via(reached_trans _ _ _ _ _ _ At Post))SK Before After HighGap Fr Gap Witness LiveU Stack High(proj1 Heap)).
Qed.
End Loss.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Theorem YhNj input ctxt s0 k d kb h t second r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d(creation_body second)h ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YE bs)+64<=w2n log ->mapped h ->Ygv2 s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->exists after ev rec ca sender sp fp m site last o,Ygh1 t r last o/\ reached(creation_body second)h(nonce_tail false)after/\ reached(nonce_tail false)after YYG site/\ YrA o/\evaluate(YYG,site)=(o,last) /\ Ya site(strlit "cm")m/\Ya site(strlit "contract_address")ca/\ Ya site(strlit "child_mark")sp/\Ya site(strlit "child_mem_mark")fp/\ scratchStart<=w2n fp/\w2n fp<=w2n m/\w2n m+176<=w2n sp/\w2n sp<=w2n ev/\ globals site=globals after|+ (strlit "scratch_ptr",ValWord m) /\ Yl site m 16=panSem.Word sender/\Yl site m 32=panSem.Word ca/\ Yl site m 152=Yl after ev 168/\Yl site m 160=Yl after ev 176/\ (forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory site a=memory after a) /\ YH ev/\w2n rec+104<=w2n ev/\YaE after ev rec/\ Ybu after bs pl rows n bo arr tx log builder msg fence first/\ Ycp bs tx msg fence first after sender/\Yci site bs tx msg fence first ca/\ FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp) /\ FLOOKUP(globals after)(strlit "frame_mem_ptr")=Some(ValWord fp) /\ YaE s ev rec/\ Yad after ev/\record_words s after rec/\Yp3 s after ev/\ Ygv0 s bs pl rows n bo arr tx log buf address msg fence first lo after ev rec kb.
Proof.
intros D start Site Via SK Before After HighGap M Loss.
destruct(YhNi s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb h t second r D Site Via SK Before After HighGap Loss)as(a&stop&o&ev&rec&ca&sender&Return&Path&Run&Flow&Fr&Gap&Stack&Tables&Sender&Key&Ca&New&Family).
pose proof(path_mapped _ _ _ _ M Path)as Ma.
pose proof Stack as((Ev&_&_&base&ht&cap&fp&sp&_&_&_&_&_&_&_&Sp&Fp&Low&Ord&Parent) &_).
destruct(Yggi a stop sp fp ca sender o Ma Sp Fp Ca Sender Flow Run)as(x&z&At&Eq&Cx&Sx&Mark&Mem&Body&End).
pose proof(path_mapped _ _ _ _ Ma At)as Mx.
pose proof(f_equal globals Eq:globals x=globals a)as G.
pose proof(f_equal memory Eq:memory x=memory a)as W.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(Ygh8 x z ev sp fp ca sender o Mx ltac:(rewrite G;exact Ev)ltac:(rewrite G;exact Sp)ltac:(rewrite G;exact Fp)Ord Parent ltac:(change(dimword 64)with 18446744073709551616;lia)Cx Sx Mark Mem Flow Body)as(m&site&last&Visit&Cm&Cs&Ms&Fs&_&Bound&Room&Gl&From&To&A&B&Outside&Tail&Exit).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Next.
rewrite G in Gl;unfold Yl in A,B;rewrite W in A,B,Outside.
exists a,ev,rec,ca,sender,sp,fp,m,site,last,o.
split;[intros f child Link;exact(Return f child(eq_trans End(eq_trans Exit Link)))|].
refine(conj Path(conj Next(conj Flow(conj Tail(conj Cm(conj Cs(conj Ms(conj Fs _)))))))).
refine(conj Low(conj Bound(conj Room(conj Parent(conj Gl(conj From(conj To(conj A(conj B _))))))))).
refine(conj Outside(conj Fr(conj Gap(conj Stack(conj Tables(conj Key(conj _(conj Sp(conj Fp Family))))))))).
refine(Yca a site bs tx msg fence first ca _ New).
intros owns R.
refine(Yji a site bs tx msg fence first owns R(YbH _ _ _ _ Next) (reached_byte_order _ _ _ _ Next)_ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia.
Qed.
Theorem YhNk input ctxt s0 k d kb h t second r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d(creation_body second)h ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YE bs)+64<=w2n log ->mapped h ->Ygv2 s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->exists after ev rec ca sender sp fp m en fin o,Yj t=Yj fin/\ ((exists v w,o=Some(panSem.Return v) /\r=Some(panSem.Return w)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex) /\r=o) /\ (evaluate(creation_body second,h)=(r,t) ->YbMR start t sp fp) /\ reached(creation_body second)h(nonce_tail false)after/\ reached(nonce_tail false)after(Yh guestFn_start_child)en/\ YrA o/\evaluate(Yh guestFn_start_child,en)=(o,fin) /\ Ya en(strlit "cm")m/\Ya en(strlit "kind")(n2w 2) /\ Ya en(strlit "contract_address")ca/\Ya en(strlit "child_mark")sp/\ Ya en(strlit "child_mem_mark")fp/\Ya en(strlit "out_start")(n2w 0) /\ Ya en(strlit "out_size")(n2w 0) /\Yiz en YfL/\ scratchStart<=w2n fp/\w2n fp<=w2n m/\w2n m+176<=w2n sp/\w2n sp<=w2n ev/\ globals en=globals after|+ (strlit "scratch_ptr",ValWord m) /\ Yl en m 16=panSem.Word sender/\Yl en m 32=panSem.Word ca/\ Yl en m 152=Yl after ev 168/\Yl en m 160=Yl after ev 176/\ (forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory en a=memory after a) /\ YH ev/\w2n rec+104<=w2n ev/\YaE after ev rec/\ Ybu after bs pl rows n bo arr tx log builder msg fence first/\ Ycp bs tx msg fence first after sender/\Yci en bs tx msg fence first ca/\ FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp) /\ FLOOKUP(globals after)(strlit "frame_mem_ptr")=Some(ValWord fp) /\ YaE s ev rec/\ Yad after ev/\record_words s after rec/\Yp3 s after ev/\ Ygv0 s bs pl rows n bo arr tx log buf address msg fence first lo after ev rec kb.
Proof.
intros D start Site Via SK Before After HighGap M Loss.
destruct(YhNj input ctxt s0 k d kb h t second r D Site Via SK Before After HighGap M Loss)as(a&ev&rec&ca&sender&sp&fp&m&site&last&v&Return&Path&Next&Flow&Tail&Cm&Ca&Ms&Fs&Low&Bound&Room&Parent&G&From&To&A&B&Outside&Fr&Gap&Stack&Tables&Key&New&Ptr).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Path)Next)as Msite.
destruct(YghA site last m sp fp ca v(proj1 Msite)Cm Ms Fs Ca Flow Tail)as(en&fin&o&At&Eq&Msg&Kind&Mark&Mem&Start&Size&Contract&Scalar&Run&End&Result).
exists a,ev,rec,ca,sender,sp,fp,m,en,fin,o.
destruct(Return fin o End Result)as(Back&Exit).
split;[exact Back|split;[exact Exit|]].
split.
{ intro Full.
pose proof(reached_trans _ _ _ _ _ _ Path Next)as Sub.
pose proof(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Via Sub))as Here.
exists(panLang.Call(Some(None,None))(strlit "start_child")create_args),site,create_args.
split;[eapply reached_child;[exact Here|apply seq_left_run]|].
split;[split;reflexivity|split;[|exact(conj Ms Fs)]].
pose proof(Ya7 _ _ _ _ _ _ _ _ Sub Full Tail).
pose proof(evaluate_clock _ _ _ _ Tail);lia. }
split;[exact Path|split;[exact(reached_trans _ _ _ _ _ _ Next At)|]].
split;[destruct Result as[(_&V)|(ex& -> & ->)];[now left|right;now exists ex]|].
refine(conj Run(conj Msg(conj Kind(conj Contract(conj Mark(conj Mem(conj Start(conj Size(conj Scalar _))))))))).
refine(conj Low(conj Bound(conj Room(conj Parent _)))).
pose proof(f_equal(@memory 64 _)Eq:memory en=memory site)as W.
unfold Yl;rewrite W,(f_equal globals Eq:globals en=globals site).
refine(conj G(conj From(conj To(conj A(conj B(conj Outside _)))))).
refine(conj Fr(conj Gap(conj Stack(conj Tables(conj Key(conj _ Ptr)))))).
exact(Yca site en bs tx msg fence first ca(Ya0 site en _ _ _ _ _ Eq)New).
Qed.
End Loss.
End Qc1U.
Module Qc1V.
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
Import Qoa QXZ QfZ QbmE Qbfb QbmI QbmF Qc1U QbD Qbl4 QGM Qbfu QbmJ Qzv QyV Qdl QEF QE5 QbWs Qas QZ Qhw QT QU Qb1 Qan QaF Qaa QbQ Qap Qbk QFc QaE QQ Qba Qac Qai QzN QJ Qab QY Qnc QN Qkc Qc5 QG Qaz Qbb QSl Qbfn Qyi.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhNl input ctxt initial k sys d(s h t:S)second r lower kb bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in reached QG.entry_call boot main sys ->reached main sys Yz d ->reached Yz d(creation_body second)h ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->lower<=clock(snd(evaluate(main,sys))) ->lower<=clock(snd(evaluate(Yz,d))) ->storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yj d=Yj s ->mapped h ->w2n YG<=w2n bs ->Yaj bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Ygv2 s bs pl rows n bo arr tx log buf address msg fence first lo h t second r -> (exists x,r=Some(panSem.Return x)) ->exists a z last ev rec ca sender sp fp m v, (evaluate(creation_body second,h)=(r,t) ->YbMR boot t sp fp) /\ reached(creation_body second)h(nonce_tail false)a/\ reached Yz d YeQ z/\evaluate(YeQ,z)=(Some(panSem.Return v),last) /\ Yj t=Yj last/\mapped z/\YH ev/\w2n rec+104<=w2n ev/\ w2n m+176<=w2n sp/\w2n sp<=w2n rec/\ empty_word z/\FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\ FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\ Ya z(strlit "cm")m/\Ya z(strlit "kind")(n2w 2) /\ Yiz z(strlit "csnap"::YfL) /\Ya z(strlit "child_mark")sp/\ Ya z(strlit "child_mem_mark")fp/\ FLOOKUP(globals a)(strlit "frame_mem_ptr")=Some(ValWord fp) /\ FLOOKUP(globals z)(strlit "frame_mem_ptr")=Some(ValWord fp) /\ Ya z(strlit "out_start")(n2w 0) /\Ya z(strlit "out_size")(n2w 0) /\ Ya z(strlit "contract_address")ca/\ Yl z m 16=panSem.Word sender/\Yl z m 32=panSem.Word ca/\ Ybu z bs pl rows n bo arr tx log builder msg fence first/\ Ycp bs tx msg fence first z sender/\Yci z bs tx msg fence first ca/\ (forall q,w2n sp<=w2n q ->memory z q=memory a q) /\ YaE s ev rec/\Yad a ev/\record_words s a rec/\Yp3 s a ev/\ Ygv0 s bs pl rows n bo arr tx log buf address msg fence first lo a ev rec kb/\ Ygso s z bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D boot main builder Sys Dispatch Via U P Clock Time Layout Frame M Floor Order High After Loss(x&Bad).
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
destruct(YhNk s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt initial k d kb h t second r D Site Via Order Before After High M Loss)as(a&ev&rec&ca&sender&sp&fp&m&en&fin&o&Back&Result&Pair&At&Next&Flow&Run&Cm&Kind&Ca&Mark&MemoryMark&Off&Size&Scalars&Low&Bound&Room&_&Gl&From&Cell&_&_&Outside&Fr&Gap&Stack&T&Sender&K&Sp&Fp&Orig&Placed&Saved&Above&Watch&Step).
destruct Result as[(rv&w&Value&Ret)|(ex&Err&Same)];[|congruence].
pose proof(YghC a en _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp Next T Gl Low Outside)as Te.
pose proof(reached_trans _ _ _ _ _ _ At Next)as Reach.
pose proof(reached_trans _ _ _ _ _ _ Via Reach)as Path.
pose proof(path_mapped _ _ _ _ M Reach)as Me.
destruct(YghW en fin m ca o(proj1 Me)Cm Kind Cell Flow Run)as(z&last&Loc&Trace&Guard&Rest&Exit).
destruct(Yggn en z last m o(proj1(path_mapped _ _ _ _ Me Guard))Loc Cm Flow Rest)as[(fault&Fail&_)|(v&depth&Done&_&_&Open&Eval)];[congruence|].
rewrite Done in Eval.
assert(Gm:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(YgvB input ctxt initial k d kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo D Site Path U P Time Floor(Yj6 boot s d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Layout)Order Before After Me Te K Gm Trace)as(Tz&Kz&Keys&Pass&Keep).
destruct(Yft a ev rec Stack)as(ptr&Ptr&_&Top).
rewrite Sp in Ptr;injection Ptr as<-.
pose proof(reached_trans _ _ _ _ _ _ Path(reached_trans _ _ _ _ _ _ Guard Open))as Start.
pose proof Stack as((Ev&Cur& (empty&Em) &_) &_).
assert(Names:forall key val,List.In key YfL ->Ya en key val ->Ya z key val).
{ intros key val I H;unfold Ya;rewrite(proj2 Loc)by auto;exact H. }
exists a,z,last,ev,rec,ca,sender,sp,fp,m,v.
split;[exact Pair|].
split;[exact At|].
refine(conj Start(conj Eval(conj(eq_trans Back Exit)(conj(path_mapped _ _ _ _ Me Guard)(conj Fr(conj Gap(conj Room(conj Top _)))))))).
split;[exists empty;rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Em|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Ev|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto);rewrite Gl,FLOOKUP_UPDATE;exact Cur|].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);exact Gm|].
split;[unfold Ya;rewrite(proj2 Loc)by auto;exact Cm|].
split;[unfold Ya;rewrite(proj2 Loc)by auto;exact Kind|].
split.
{ intros key[<-|In];[exact(proj1 Loc)|].
destruct(Scalars key In)as(w0&H);exists w0;now apply Names. }
split;[apply Names;[left;reflexivity|exact Mark]|].
split;[apply Names;[cbn[YfL List.map List.In];auto 8|exact MemoryMark]|split;[exact Fp|]].
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);rewrite Gl,FLOOKUP_UPDATE;exact Fp|].
split;[apply Names;[cbn[YfL List.map List.In];auto 8|exact Off]|].
split;[apply Names;[cbn[YfL List.map List.In];auto 8|exact Size]|].
split;[apply Names;[cbn[YfL List.map List.In];auto 8|exact Ca]|].
split;[unfold Yl;rewrite Keep by(rewrite Yq by(pose proof(w2n_lt sp);lia);lia);exact From|].
split;[unfold Yl;rewrite Keep by(rewrite Yq by(pose proof(w2n_lt sp);lia);lia);exact Cell|].
split;[exact Tz|].
split.
{ refine(YgB a z bs tx msg fence first sender _ Sender).
intros owns R;apply Pass.
refine(Yji a en bs tx msg fence first owns R(YbH _ _ _ _ Next) (reached_byte_order _ _ _ _ Next)_ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
split;[exact Kz|].
split;[intros q H;rewrite Keep by lia;apply Outside;right;exact H|].
refine(conj Orig(conj Placed(conj Saved(conj Above(conj(conj Watch Step)_))))).
exact(YgvA input ctxt initial k sys d s a en z z ca lower kb m fp _ _ bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Path U P Clock Layout Frame Te K Floor Order High After Next Gl Low(fun q H=>Outside q(or_introl H))Trace eq_refl Step).
Qed.
End Qc1V.
Module Qc1W.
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
Import Qbg0 QZ Qhw QT Qa4 QU QQ Qnq QzN QJ Qab Qaj QId Qnk QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YhNm {F} root(start z t:state 64 F)m ca ev rec sp ret:mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")(n2w 2) ->Yiz z(strlit "csnap"::YfL) ->Ya z(strlit "child_mem_mark")sp ->Ya z(strlit "out_start")(n2w 0) ->Ya z(strlit "out_size")(n2w 0) ->Ya z(strlit "contract_address")ca ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->reached root start YeQ z ->evaluate(YeQ,z)=(Some(panSem.Return ret),t) ->exists en opened child cr entry final out,reached root start(Yh guestFn_frame_open)en/\Yj en=Yj z/\ Ya en(strlit "msg")m/\Ya en(strlit "kind")(n2w 2) /\ evaluate(Yh guestFn_frame_open,en)=(Some(panSem.Return(ValWord child)),opened) /\ reached root start(Yh guestFn_frame_start)entry/\mapped entry/\globals entry=globals opened/\ FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) /\ FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) /\ w2n cr+104<=w2n child/\ Yl entry cr 56=panSem.Word sp/\ (forall mark,Ya z(strlit "child_mark")mark ->Yl entry cr 48=panSem.Word mark) /\ (forall a,~YIJ cr a ->memory entry a=memory opened a) /\ evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\ Yx t=Yx final.
Proof.
intros M Cm Kind Sc Mark Off Sz Ca Ev Cur Reach Run.
destruct(Yghd root start z t m ret(proj1 M)Cm Kind Reach Run)as(en&opened&frame&ready&Path&Msg&Tag&E&Open&After&B&L&Rest).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite E;exact M).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite(f_equal globals E:globals en=globals z);exact Ev).
assert(Ce:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal globals E:globals en=globals z);exact Cur).
destruct(Y5o en opened ev rec(n2w 2)m frame(proj1 Me)Ee Ce Tag Msg Open)as(child&cr& -> &Act&C& (Parent&Prev&K&Ptr)).
destruct(YbQI en opened ev(n2w 2)m _ Me Ee(ex_intro _ rec Ce)Tag Msg Open)as(c&r& [= <-] &_&Cr&Gap&_).
rewrite C in Cr;injection Cr as<-.
pose proof(f_equal globals B:globals ready=globals opened)as G.
pose proof(f_equal memory B:memory ready=memory opened)as W.
assert(Mr:mapped ready)by(change(mapped(Yj ready));rewrite B;exact(YI _ _ _ _ Open Me)).
assert(Sr:Yiz ready(strlit "csnap"::YfL))by(unfold Yiz,Ya;rewrite L;exact Sc).
destruct(YdAP root start ready t cr ret After Mr ltac:(rewrite G;exact C)Sr Rest)as(entry&final&out&Site&Mp&Ge&Ss&Sp&Links&Other&Call&End).
rewrite G in Ge.
exists en,opened,child,cr,entry,final,out.
refine(conj Path(conj E(conj Msg(conj Tag(conj Open(conj Site(conj Mp(conj Ge _)))))))).
rewrite Ge.
refine(conj Act(conj C(conj Gap _))).
refine(conj(Sp sp _)(conj _(conj _(conj Call End)))).
- unfold Ya;now rewrite L.
- intros mark Wm;apply Ss;unfold Ya;now rewrite L.
- intros a H;rewrite(Other a H);now rewrite W.
Qed.
End Qc1W.
Module Qc1X.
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
Import QCi QXZ Qc1V Qvv QGk Qc1W QbmF Qbg3 QGl Qzv Qc1B Qc1Q QyV Qbgn QbgV QbgU Qdl QbZ QE5 QeA Qas QZ QT Qhh QdM Qan QaF Qaa QbQ Qbk QaG QaE QQ Qba Qbu Qai QzN QJ QaU Qab Qaj Qbv QY QN QG Qaz Qae Qbb Qar QGD Qbfn Qyi Qc1M Qah Qco QjY.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhNn input ctxt s0 k sys d(s h t:S)second r lower kb bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let boot:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in reached QG.entry_call boot main sys ->reached main sys Yz d ->reached Yz d(creation_body second)h ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->lower<=clock(snd(evaluate(main,sys))) ->lower<=clock(snd(evaluate(Yz,d))) ->storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yj d=Yj s ->mapped h ->w2n YG<=w2n bs ->Yaj bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Ygv2 s bs pl rows n bo arr tx log buf address msg fence first lo h t second r -> (exists x,r=Some(panSem.Return x)) ->forall root stack parent cont tail l,nested_frames root stack((parent,cont)::tail) ->xinv parent cont tail l s ->exists a fp cr,reached(creation_body second)h(nonce_tail false)a/\ FLOOKUP(globals a)(strlit "frame_mem_ptr")=Some(ValWord fp) /\ FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\load_table(memory t)cr 56=fp/\ (evaluate(creation_body second,h)=(r,t) ->YbMV boot t cr) /\ (forall c,YF t c ->YhNL t c cr) /\ YhNW d t parent cr lower.
Proof.
intros D boot main builder Sys Dispatch Via U P Clock Time Layout Eq M Floor SK HighGap After Loss Ret root stack parent cont tail l Nest X.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
destruct(YhNl input ctxt s0 k sys d s h t second r lower kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Via U P Clock Time Layout Eq M Floor SK HighGap After Loss Ret)as(a&z&last&ev&rec&ca&sender&sp&fp&m&v&Pair&Nonce&Reach&Eval&Back&Mz&Fr&Sep&Room&Cap&Empty&Ez&Cz&Ptr&Cm&Kind&Sc&Sp&Mark&Fp&Zp&Off&Size&Ca&From&Target&Tbl&Sender&K&High&Orig&Placed&Saved&Above&Commit&LayoutZ).
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(YhNm Yz d z last m ca ev rec fp v Mz Cm Kind Sc Mark Off Size Ca Ez Cz Reach Eval)as(op&opened&child&cr&entry&final&out&Path&E&Msg&Tag&Open&At&_&G&Act&C&_&SavedFp&SavedSp&Other&Call&End).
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
pose proof(proj1 Orig)as(OldEv&OldCur&_).
pose proof(proj1(proj1 X))as(E0&R0&_).
unfold YF in OldEv,E0;rewrite OldEv in E0;injection E0 as<-.
rewrite OldCur in R0;injection R0 as<-.
exists a,fp,cr;split;[exact Nonce|split;[exact Fp|split]].
- rewrite(f_equal snd Exit:globals t=globals final);exact Continuation.
- assert(LoadMark:load_table(memory t)cr 56=fp).
{ change(theWord(Yl t cr 56)=fp);unfold Yl;rewrite Memory, (Watch _(Y9t child cr cr 56 Gap(or_introl eq_refl)ltac:(lia)ltac:(lia))).
unfold Yl in SavedFp;rewrite SavedFp;reflexivity. }
split;[exact LoadMark|].
split.
{ intro Run;exists sp,fp;split;[|split;[|exact(Pair Run)]].
- unfold Yl;rewrite Memory,(Watch _(Y9t child cr cr 48 Gap(or_introl eq_refl)ltac:(lia)ltac:(lia))).
exact(SavedSp sp Sp).
- unfold Yl;rewrite Memory,(Watch _(Y9t child cr cr 56 Gap(or_introl eq_refl)ltac:(lia)ltac:(lia))).
exact SavedFp. }
split.
{ assert(Init:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Aop:YZ op)by(change(YZ(Yj op));now rewrite E).
assert(Sm:FLOOKUP(globals op)(strlit "scratch_ptr")=Some(ValWord m))by(now rewrite Ge).
assert(Fm:FLOOKUP(globals op)(strlit "frame_mem_ptr")=Some(ValWord fp))by(now rewrite Ge).
assert(Evop:YF op ev)by(unfold YF;now rewrite Ge).
assert(Low:w2n fp<=w2n m).
{ destruct Aop as(h0&f0&s1& (_&F&S1) &_&_&_&L&_).
change(FLOOKUP(globals op)(strlit "scratch_ptr")=Some(ValWord s1))in S1.
change(FLOOKUP(globals op)(strlit "frame_mem_ptr")=Some(ValWord f0))in F.
rewrite Fm in F;rewrite Sm in S1;injection F as<-;injection S1 as<-;exact L. }
pose proof(YH7 op opened ev m fp m _ _ Mop Evop Msg Fm Sm Low(or_intror(N.le_refl _))Bound(Ybx op m 120)Open)as CodeRoom.
pose proof(YhNO input ctxt s0 k lower op opened entry final ev(n2w 2)m fp m _ child cr out D Init(reached_trans _ _ _ _ _ _ Site Path)Mop Aop ltac:(unfold empty_word;now rewrite Ge)Evop ltac:(exists rec;now rewrite Ge)Tag Msg Fm Sm Low(or_intror(N.le_refl _))Bound(Ybx op m 120)CodeRoom Open G Other(reached_trans _ _ _ _ _ _ Site At)Act C Fc Link(or_intror Start)U P TimeE Call)as St.
pose proof(YhNN final t child cr Exit St)as Ready.
intros c A;pose proof(proj1(proj1 Ready))as B;unfold YF in A,B;rewrite B in A;now injection A as<-. }
exists(nonce_tail false),a,YeQ,z,last,v.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Reach))as TL.
rewrite Eval in TL;cbn[snd]in TL.
assert(TA:lower<=clock a).
{ pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ Via Nonce))as BeforeRun.
pose proof(evaluate_clock(nonce_tail false)a)as BoundA.
destruct(evaluate(nonce_tail false,a))as[o0 t0]eqn:Ea.
specialize(BoundA _ _ eq_refl);cbn[snd]in BeforeRun;lia. }
refine(conj(or_intror eq_refl)(conj(reached_trans _ _ _ _ _ _ Via Nonce)(conj TA(conj(or_intror eq_refl)(conj Reach(conj Eval(conj TL(conj(f_equal globals Back:globals t=globals last)_)))))))).
rewrite LoadMark;split;[exact Fp|split;[exact Zp|]].
destruct Placed as(ptr&Ptr0&Base&Len&Fit);rewrite Fp in Ptr0;injection Ptr0 as<-.
assert(Fields:forall i,i<=40 ->load_table(memory t)ev i=load_table(memory a)ev i).
{ intros i BoundI;unfold load_table;rewrite AboveChild,High;try reflexivity;destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold YhMz;rewrite !Fields by lia;auto.
Qed.
End Qc1X.
Module Qc1Y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qc1S QCm QWa QbcU QBv QXZ Qbm2 Qbm1 Qblw QbmF Qc1X Qbwo QyV QbYz Qbgd QbgN QbgI QbZ1 QE5 QbZ7 QLV QZ QT QbFY Qkq QdX QdM Qan QaF Qaa FrameIterationWork QbQ QbS QaG Q7k QaE Qfp Q6b Qbo QaM QQ Qba Qbu QwM Qac Qai QJ QaU Qab QY QN QG Qaz Qae.
Import Qc1M.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Prefix.
Context(s pre t:S)(ev bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N) (root:word 64)(stack:list(word 64))(rec:word 64)(tail:list(word 64*word 64))(l hp:word 64).
Hypothesis N0:nested_frames root stack((ev,rec)::tail).
Hypothesis X:xinv ev rec tail l s.
Hypothesis Hp:Yn s hp.
Hypothesis Hi:w2n hp<=scratchStart.
Lemma YhNo: ~YF t ev ->YguM s bs pl rows n bo arr tx log buf address msg fence first lo t.
Proof.
intros Bad e c post St Watch Tail.
pose proof(proj1 St)as(E&R&_).
pose proof(proj1(proj1 X))as(E0&R0&_).
unfold YF in E,E0;rewrite E in E0;injection E0 as ->.
rewrite R in R0;injection R0 as ->.
apply Bad.
destruct(YaK _ _ _ N0)as((Fr&Gap&_) &_).
assert(Keep:forall x,YeP s ev x ->scratchStart<=w2n x ->memory t x=memory s x/\YF t ev).
{ intros x Own High.
destruct(YgRR s root stack ev rec tail l hp x N0 X Hp Hi Own High)as(Cls&Away&Cell).
destruct(YGF s root stack ev rec tail l hp N0 X Hp Hi x Own High)as(_&Hand&_).
destruct(Tail s bs tx msg fence first rec x Fr Gap Cls Away(proj1(proj1(Watch x Cls Away Hand Cell))))as((_& ((Et&_) &_) &_&Eq) &_).
exact(conj Eq Et). }
destruct(proj1(proj1(proj2 X)))as(tab&keys&nodes&ord&max&size&stride&Name&_).
refine(proj2(Keep(ev+n2w 88)%w _ _)).
- left;exists tab;split;[exact Name|now left].
- destruct Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Prefix.
Section Prefix.
Context(s t:S)(ev bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N) (root:word 64)(stack:list(word 64))(rec:word 64)(tail:list(word 64*word 64))(l hp:word 64).
Hypothesis N0:nested_frames root stack((ev,rec)::tail).
Hypothesis X:xinv ev rec tail l s.
Hypothesis Hp:Yn s hp.
Hypothesis Hi:w2n hp<=scratchStart.
Lemma YhNp(z:S): (forall q,Ye0 ev rec q ->(forall i,List.In i Ykg ->q<>(ev+n2w i)%w) ->Yfq ev rec q ->cellP s ev rec q(memory s q) ->Ylt s z bs tx msg fence first ev rec q) ->Ytp z t ev ->YF t ev.
Proof.
intros Watch Tail.
destruct(YaK _ _ _ N0)as((Fr&Gap&_) &_).
assert(Keep:forall x,YeP s ev x ->scratchStart<=w2n x ->memory t x=memory s x/\YF t ev).
{ intros x Own High.
destruct(YgRR s root stack ev rec tail l hp x N0 X Hp Hi Own High)as(Cls&Away&Cell).
destruct(YGF s root stack ev rec tail l hp N0 X Hp Hi x Own High)as(_&Hand&_).
destruct(Tail s bs tx msg fence first rec x Fr Gap Cls Away(Watch x Cls Away Hand Cell))as((_& ((Et&_) &_) &_&Eq) &_).
exact(conj Eq Et). }
destruct(proj1(proj1(proj2 X)))as(tab&keys&nodes&ord&max&size&stride&Name&_).
refine(proj2(Keep(ev+n2w 88)%w _ _)).
- left;exists tab;split;[exact Name|now left].
- destruct Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YhNq post last ca o:Yguf s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o true -> (forall after stop,reached after_sender post(nonce_tail true)after ->evaluate(nonce_tail true,after)=(o,stop) ->Yj last=Yj stop ->Ytp after t ev) ->YF t ev.
Proof.
intros(en&post' &stop&addr&Witness&Lu&_&_&_&_&St&Keep& (Pass&_) &_&_&_&Next&Run&Finish)Refund.
refine(YhNp post' _(Refund post' stop Next Run Finish)).
{ intros q Clear Away Hand Cell.
destruct(YaK _ _ _ N0)as((Fr&Gap&_) &_).
destruct(proj1 Witness q Clear Away Hand Cell)as(((Reg&_&Apart&Eq) &_) &_).
refine(conj _(conj St(conj _ _))).
- intros owns R;destruct(Reg owns R)as(more&T&Add).
exists more;exact(conj(Pass more T)Add).
- pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
intros b c L8 L232;apply(Apart b c);unfold Yl in*.
+rewrite<-Keep;[exact L8|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia].
+rewrite<-Keep;[exact L232|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia].
- rewrite Keep;[exact Eq|exact(proj1(proj2(proj2 Clear)))]. }
Qed.
End Prefix.
Section Loss.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Lemma YhNr(s d h t:S)second r hp root stack parent cont tail l:YgiT bs pl rows n bo arr tx log buf address msg fence first lo s ->reached YR s Yz d ->Yj d=Yj s ->reached Yz d(creation_body second)h ->Yj h=Yj s ->mapped h ->evaluate(creation_body second,h)=(r,t) -> ((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->nested_frames root stack((parent,cont)::tail) ->xinv parent cont tail l s ->Yn s hp ->w2n hp<=scratchStart ->~YF t parent ->YgjI bs pl rows n bo arr tx log buf address msg fence first lo s h t second r.
Proof.
intros Prepare Local Frame Via EntryH M Call Result Nest X Hp Hi Lost.
assert(Fail:forall pre ex,r=Some(Exception(strlit "EvmErr")ex) ->Yj t=Yj pre ->YgiS bs pl rows n bo arr tx log buf address msg fence first lo s h pre second ->False).
{ intros pre ex R Back(ev&rec&_&_&Stack&_&_&_&Ok&_).
pose proof(proj1(proj1 Stack))as Act.
pose proof(proj1(proj1(proj1 X)))as Parent.
unfold YF in Act,Parent;rewrite Parent in Act;injection Act as<-.
destruct(YhFh s pre pre parent bs pl rows n bo arr tx log buf address msg fence first lo root stack cont tail l hp Nest X Hp Hi Ok(Y2e pre parent))as(K&A).
apply Lost;change(YF(Yj t)parent);rewrite Back;exact A. }
destruct(YRt h t second r M Result Call)as[(ex&Early)|(pre&u&ls&rt&mid&Exec&Data&Path&Entry&Site&Out)].
{ destruct Result as[(v&V)|(e&E)].
- subst r.
assert(Cut:prefix_target YjM[] (creation_body second)=Some(YEp second))by(destruct second;[exact create2_cut|exact create_cut]).
destruct(Yhh _ _ _ _ Cut _ _ _ _ _(reached_root _ h)Call)as(u&last&Path&_).
destruct(YBE _ _ _ _ _ Path)as(z&Z&_).
change(evaluate(creation_prefix second,h)=(None,z))in Z;congruence.
- exfalso;exact(Fail t e E eq_refl(Prepare d second h t _ Local Frame Via EntryH Early eq_refl)). }
pose proof(Prepare d second h pre _ Local Frame Via EntryH Exec Logic.I)as Setup.
set(en:=set_locals ls(dec_clock u))in*.
destruct(YBE _ _ _ _ _ Path)as(z&E&Eq).
change(evaluate(creation_prefix second,h)=(None,z))in E;rewrite Exec in E;injection E as<-.
change(Yj pre=Yj en)in Eq.
pose proof Setup as(ev&rec&Fr&_&_& ((Ev&_&Emp&_) &_) &_&_&_&Good&_&_& (tail0&root0&stack0&_&_&hp1&_&_&Room&Cap&_) &_).
pose proof(path_mapped _ _ _ _ M Site)as Me.
pose proof(Yox bs tx msg fence first pre en(eq_sym Eq)Good)as Le.
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:empty_word en)by(unfold empty_word;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(Yby,en)=(o,mid) /\ ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\ (forall ex,o=Some(Exception(strlit "EvmErr")ex) ->Yj t=Yj mid))as(o&Body&Flow&Throw).
{ destruct(YgYZ en mid o Me Flow Body)as[(Back&ex&Failed)|Run].
- exfalso;refine(Fail pre ex _(eq_trans(Throw ex Failed)(eq_trans Back(eq_sym Eq)))Setup).
destruct Out as[(e&E0&Run0&_)|(v&w&Run0&_)];congruence.
- exists pre,u,ls,rt,mid,o.
refine(conj Exec(conj Eq(conj Path(conj Entry(conj Site(conj Out(conj Setup(conj Body(conj Flow _))))))))).
intros other Act;assert(other=ev)by(unfold YF in Act,Ev;rewrite Ev in Act;now injection Act).
subst other;exact(YgjH en mid ev msg bs tx fence first o Me Fr A B(proj1 Le ev A)ltac:(lia)Flow Run). }
destruct Out as[(ex& -> &Body&Back)|(v&w&Body&_)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.
End Loss.
Section Loss.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Theorem YhNs(s h t:S)pc second r input ctxt s0 k kb root stack parent cont tail l sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let d:=Ybp(YaZ s)pc in reached QG.entry_call start main sys ->reached main sys YR s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n(YE bs)+64<=w2n log ->mapped d ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->nested_frames root stack((parent,cont)::tail) ->xinv parent cont tail l s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yfn bs tx msg fence first s ->YgiT bs pl rows n bo arr tx log buf address msg fence first lo s ->reached YR s Yz d ->reached Yz d(creation_body second)h ->Yj h=Yj s ->evaluate(creation_body second,h)=(r,t) -> (exists v,r=Some(panSem.Return v)) ->YhNd start d t parent lower.
Proof.
intros D start main d Sys Iter U P Clock Floor Order KeyGap M Before After Nest X Layout Fresh Prepare Local Via Eq Run Ret Lost cr Cur.
assert(Flow:((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)))by now left.
pose proof(reached_trans _ _ _ _ _ _ Iter Local)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
pose proof(N.le_trans _ _ _ Clock(YaP _ _ _ _ Dispatch))as Time.
pose proof(path_mapped _ _ _ _ M Via)as Mh.
pose proof Layout as(ws&item&labels&_&_&_&_&Prefix&_).
destruct(proj1 Prefix)as(heap&Heap&_&Hi&_).
pose proof(YhNo s t parent bs pl rows n bo arr tx log buf address msg fence first lo root stack cont tail l heap Nest X Heap Hi Lost)as Safe.
pose proof(YhNr bs pl rows n bo arr tx log buf address msg fence first lo s d h t second r heap root stack parent cont tail l Prepare Local eq_refl Via Eq Mh Run Flow Nest X Heap Hi Lost)as Sender.
assert(Fl:YaX r)by(destruct Flow as[(v& ->)|(ex& ->)];[exact I|reflexivity]).
pose proof(Yguj s bs pl rows n bo arr tx log buf address msg fence first lo pc h t second r input ctxt s0 k sys lower kb D Sys Iter U P Clock Floor Order Before After Layout Local Via Eq(Yox bs tx msg fence first s h Eq Fresh)Fl Safe Sender)as Cases.
destruct(Ygv3 s bs pl rows n bo arr tx log buf address msg fence first lo h t second r Safe Cases)as[Hit|(Miss&Witness)].
- exfalso.
destruct Hit as(pre&u&ls&rt&mid&o&ev&rec&x&ls' &z&val&last&Exec&EqPre&Origin&Entry&At&Outcome&Setup&Body&InnerFlow&Act&Fr&Gap&St&Caller&Visit&Read&Post&Tail&Exit&OldWatch&Warm&prior&ca&Cut&PriorLive&Hp&Align&Room&Limit&LocalKey&Clear&Alloc&Key&Alive&Nonce&Reject).
destruct Setup as(e&c&_&_&Stack&Live0&_).
pose proof(proj1 St)as(E&R&_);pose proof(proj1 Live0)as(E0&R0&_).
unfold YF in E,E0;rewrite E in E0;injection E0 as<-.
rewrite R in R0;injection R0 as<-.
pose proof(proj1 Stack)as(A&B&_);pose proof(proj1(proj1 X))as(A0&B0&_).
unfold YF in A,A0;rewrite A in A0;injection A0 as<-.
rewrite B in B0;injection B0 as<-.
apply Lost.
exact(YhNq s t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l heap Nest X Heap Hi _ last ca o Nonce Reject).
- destruct(YhNn input ctxt s0 k sys d s h t second r lower kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Via U P Clock Time Layout eq_refl Mh Floor Order KeyGap After Witness Ret root stack parent cont tail l Nest X)as(a&fp&cr0&Reach&_&C&_&Pair&Ready&Keep).
rewrite Cur in C;injection C as<-;split;[exact Keep|].
split;[|exact Ready].
exact(YhNc start d t t cr _ _ _ Via Run eq_refl(Pair Run)).
Qed.
End Loss.
End Qc1Y.
Module Qc1Z.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qc1S Qc1R Qbwo Qbeq Qbes QNA QbYz Q3c QbgS QbZA QbZ1 QbZ7 QzG QT Qb1 QdM QaF Qaa Qbl QbD Qah Qbo QaM QQ QbF Qbu Qbc QwM Qac Qai QJ Qaj QY QN QG Qlk Qae Qar Qc1N QaG Qc1M.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhNt input ctxt s0 k lower(s d h t:S)f r ev rec root stack tail l hp bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Yh f)h ->reached Yz d(Yh f)h ->lower<=clock t -> (f=guestFn_op_call \/f=guestFn_op_callcode) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yn s hp ->w2n hp<=scratchStart -> (forall pre rr,evaluate(before_mark Yb8(Yh f),h)=(rr,pre) ->YaX rr ->YFi s pre ev bs pl rows n bo arr tx log buf address msg fence first lo) -> (forall target u en,caller_path Yb8 target u(Yh f)h ->reached(Yh f)h Ybn en ->Yx en=Yx u ->YFe u en ->YBm en) ->evaluate(Yh f,h)=(r,t) -> (exists v,r=Some(panSem.Return v)) \/ (exists err,r=Some(Exception(strlit "EvmErr")err)) -> (forall pre,evaluate(before_mark Yb8(Yh f),h)=(None,pre) ->Yad pre ev) ->YhNd start d t ev lower.
Proof.
intros D start U P Hit LocalHit Time Kind Nest X Hp Hi Ready Rows HRun Flow Pl.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Stack:forall pre(en:S)rr,evaluate(before_mark Yb8(Yh f),h)=(rr,pre) ->YaX rr ->Yx pre=Yx en ->YaE en ev rec).
{ intros pre en rr Pre L Data.
apply(YeG pre en ev rec(eq_sym Data)).
pose proof(proj1(proj1(proj2 X)))as(tab&keys&nodes&ord&max&size&stride&Name&_).
assert(High:scratchStart<=w2n(ev+n2w 88)%w).
{ destruct Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(or_introl(ex_intro _ tab(conj Name(or_introl eq_refl))):QwM.YeP s ev(ev+n2w 88)%w)as Own.
destruct(YGF s root stack ev rec tail l hp Nest X Hp Hi _ Own High)as(_&Hand&_).
destruct(YgRR s root stack ev rec tail l hp _ Nest X Hp Hi Own High)as(Cls&Away&Cell).
exact(proj1(proj2(proj1(Ready pre rr Pre L)rec _ Fr Gap Cls Hand Cell))). }
assert(Reject:forall pre rr,evaluate(before_mark Yb8(Yh f),h)=(rr,pre) ->YaX rr ->Ytp pre t ev ->YhNd start d t ev lower).
{ intros pre rr Pre L Tail.
destruct(YhFh s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp Nest X Hp Hi(Ready pre rr Pre L)Tail)as(K&E).
intro No;contradiction. }
assert(Ga:forall en mid rr,reached(Yh f)h Ybn en ->evaluate(Ybn,en)=(rr,mid) ->YZ en).
{ intros en mid rr R Eval.
pose proof(Ya7 _ _ _ _ _ _ _ _ R HRun Eval)as Le.
pose proof(evaluate_clock _ _ _ _ Eval)as Le'.
exact(YwF input ctxt s0 k lower en D U P(reached_trans _ _ _ _ _ _ Hit R)ltac:(lia)). }
destruct(Ygeq h t f r ev(fun _=>True)Kind Flow HRun(fun _ _=>Logic.I))as[(ex&Early&_)|(target&pre&u&last&Cut&Run&Data&Path&At&Bind&Exit&_)].
{ exact(Reject t _ Early eq_refl(Y2e t ev)). }
destruct(classic(Ytp pre t ev))as[Tail|No].
{ exact(Reject pre None Run Logic.I Tail). }
assert(Arenas:forall en,reached(Yh f)h Ybn en ->YZ en).
{ intros en Here;destruct(evaluate(Ybn,en))as[res z]eqn:E;exact(Ga en z res Here E). }
destruct(Ygf5 f h t r ev Kind Mh Flow Arenas(ex_intro _ target(ex_intro _ pre(ex_intro _ u(ex_intro _ last(conj Cut(conj Run(conj Data(conj Path(conj At(conj Bind(conj Exit(or_intror No)))))))))))))as(p0&u0&R0& (target0&Path0) &Data0& (en&mid&val&Eq&Reach&Act&E&Call&Back&Args) &_).
rewrite Run in R0;injection R0 as<-.
pose proof(Rows target0 u0 en Path0 Reach E Args)as Live.
pose proof(eq_trans Data0(eq_sym E))as Mem.
pose proof(Stack pre en None Run Logic.I Mem)as St.
pose proof(Arenas en Reach)as Arena.
pose proof(reached_trans _ _ _ _ _ _ Hit Reach)as Root.
pose proof(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ Reach HRun Call))as Le.
intros _ cr Ct.
split.
2:{ pose proof(YhNc start d t mid cr _ _ _(reached_trans _ _ _ _ _ _ LocalHit Reach)Call(f_equal memory Back) )as FromRun.
rewrite(f_equal globals Back:globals t=globals mid)in Ct.
destruct(YhNP input ctxt s0 k lower en mid ev rec D Root(path_mapped _ _ _ _ Mh Reach)Arena Fr Gap St(or_intror Live)U P Le Call cr Ct)as(Origin&ReadyChild&_).
split;[exact(FromRun Origin)|].
intros child ActiveChild;refine(YhNN mid t child cr(f_equal(@Yx _)Back) (ReadyChild child _)).
unfold YF in ActiveChild|-*;now rewrite(f_equal globals Back:globals t=globals mid)in ActiveChild. }
refine(YhNZ d mid t ev cr lower(f_equal(@Yx _)Back)_).
refine(YhNY input ctxt s0 k lower d en mid ev rec D Root(reached_trans _ _ _ _ _ _ LocalHit Reach) (path_mapped _ _ _ _ Mh Reach)Arena Fr Gap St(or_intror Live)U P Le Call _ cr _).
- unfold Yad;rewrite<-(f_equal fst Mem:memory pre=memory en),<-(f_equal snd Mem:globals pre=globals en).
exact(Pl pre Run).
- rewrite(f_equal globals Back:globals t=globals mid)in Ct;exact Ct.
Qed.
End Qc1Z.
Module Qc1a.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCm Qbwr QuM Qbwz QbcG Qbx0 QbX9 Q9A Qbca QSr QbdZ QO0 QYw QbdR QXi QbgX Qdl QEF QWb QbnH QHf QbZ2 QbZ3 QSf QL7 Qbwv QE5 QbWs Qas QzG QZ QT Qli Q0X QDc Qb1 Qan Qap Qcf Qbl QaG Qft QbD Qah QaE Qfp Qbo Qql QdJ QmL QQ Qba Qf2 Qac Qai Qaq QJ Qab Qaj QY QN QG Qaz QCO Qak QbST Qar Qa7.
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
Lemma YhNu input ctxt s0 k sys lower h pre op r ev rec kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let f0:=Yax op in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n(YE bs)+64<=w2n log -> (op=241 \/op=242) ->Yj h=Yj s ->evaluate(before_mark Yb8(Yh f0),h)=(r,pre) ->YaX r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad s ev ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ykw s bs pl rows n bo arr tx log builder msg fence first ev ->YgSP s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->Tables s ->YcA bs tx msg fence first s ev ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\ storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order KeyGap Op H Run Flow Before After Buffer Arena Fr Gap Stack Layout Init Safe Seed Target.
pose proof(reached_trans _ _ _ _ _ _ Sys Handler)as Hit.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
pose proof(YgbO s bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h op ev rec lower D Sys Handler U P Time Floor Order Op Mh H Arena Init(proj1 Seed)Fr Stack)as Price.
pose proof(fun site args x p ls rt v z=>YhG2 address lo kb buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first D Sys Handler U P Time Floor Order Before KeyGap After Fr Gap)as Lookup.
pose proof Layout as LayoutS.
set(LayoutAt:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
assert(M:mapped s)by(change(mapped(Yj s));rewrite<-H;exact Mh).
assert(Ev:YF h ev)by(change(YF(Yj h)ev);rewrite H;exact(proj1(proj1 Stack))).
pose proof(Ygix s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec(ev+n2w 112)%w lower kb D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap)as Accounts.
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YJs x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(YJr x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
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
set(Extra:=fun x=>LayoutAt x/\Links ev x/\Tables x/\YmS s x ev msg).
assert(Shift:forall x z,Ypn x z ev ->Extra x ->Extra z).
{ intros x z D0(Lx&T);exact(conj(Y2c start x z bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory x z(proj1 D0))Lx)(Move x z D0 T)). }
enough(Result:((Ylt s pre bs tx msg fence first ev rec a/\Extra pre) /\Yad pre ev/\YZ pre) /\record_words s pre rec).
{ destruct Result as(((W&Lp&Rest) &Bg) &R);exact(conj(conj(conj W Rest)Bg)(conj R Lp)). }
refine(YgYO s bs tx msg fence first ev rec a Fr Gap Cls Hand Extra Shift h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here Sender x p ls rt v z Visit(((WaX&Lx0&Other) &BgX) &Rx)Enter Body Good.
assert(I0:Live ev rec a x)by exact(conj(conj WaX Other)BgX).
assert(Join:Live ev rec a z ->record_words s z rec ->LayoutAt z -> ((Ylt s z bs tx msg fence first ev rec a/\Extra z) /\Yad z ev/\YZ z) /\record_words s z rec).
{ intros((W&T) &Bg)R LayoutZ;exact(conj(conj(conj W(conj LayoutZ T))Bg)R). }
assert(CellX:cellP x ev rec a(memory x a)).
{ rewrite(proj2(proj2(proj2 WaX)));exact(proj2 WaX). }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(Yg4 Yb8 _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ exact(YhFw start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2 Lx)CellX Lx0). }
2:{ exact(YrM s x z rec Rx(Y8z start x z site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(Y0O start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y8m _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(YrG s x z ev msg Saved(conj Low High))).
- exact(proj2(YHO start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/f=strlit "get_account" \/f=strlit "is_account_alive").
{ clear - Name Ne;destruct Name as[Name|Name];[apply Ync in Name;cbn in Name|];intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeU f=true)by(destruct Fns as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity).
exact(YjH(p,set_locals ls(dec_clock x))(proj1 Mx)(YsZ x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',YJ q(strlit "ext_code_of")args' ->reached(before_mark Yb8(Yh f0))h q y ->Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec/\(LayoutAt y ->LayoutAt z')).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(YHd bs tx(set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa&St&_) &_& (Ix&_) &_) &_).
exact(Lookup q args' y p' ls' rt' val' z' St Ix Here' Path Enter' Body' Key). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[YJ]in Here';try contradiction;destruct Here' as[->_];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _(fun _ _=>Miss))));discriminate. }
destruct(classic(f=strlit "get_account" \/f=strlit "is_account_alive"))as[Account|OtherName].
{ destruct(Accounts Cls Cell site f args x p ls rt val z Account Here Visit I0 Enter Body Sender)as(Lz&W&Len).
apply Join;[exact Lz|exact(YrM s x z rec Rx W)|].
exact(YhG3 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec a lower kb D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap Cls Cell site f args x p ls rt val z Account Here Visit I0 Enter Body Sender Lx0). }
assert(Small:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of")by tauto.
destruct Small as[->|[->| ->]].
+assert(Key:YGQ(set_locals ls(dec_clock x))ev).
{ apply NNPP;intro Cold.
assert(Site:site=delegated_warm/\args=[Var Local(strlit "code_address")]).
{ refine(YgSB op h x site args Op Mh Visit Here _).
destruct(wmark(YhS op)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(YgS1 x ev ls Fr(proj2(proj2 I0))).
exact(YgSA op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YMB bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init)site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj(fun _=>Cold)_)));discriminate. }
destruct I0 as((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga).
destruct(Y8Q s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz&Dz&Lz) &Bg).
pose proof Key as(addr&Arg&_).
destruct(YgS7 x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low&High&TableZ).
apply Join.
3:{ exact(YhFx start bs pl rows n bo arr tx log buf address msg fence first lo kb x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After Lx Bf Ga CellX Enter Body Good Key Lx0). }
2:{ exact(YrM s x z rec Rx(YUN x z ev rec(proj1(proj2 Wa))Gap High)). }
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(YrG s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as EvFloor;change(scratchStart<=w2n ev)in EvFloor;lia.
+pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YjG,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Path:reached(before_mark Yb8(Yh f0))h YjG en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
enough(Z:Live ev rec a z/\record_words s z rec/\LayoutAt z)by exact(Join(proj1 Z)(proj1(proj2 Z))(proj2(proj2 Z))).
refine(Y6b en z val(fun y=>Live ev rec a y/\record_words s y rec/\LayoutAt y)Mx Body _(fun u I=>proj2(proj2(proj1 I)))_ _).
*intros u y E Dom B(Lu&Ru&Su);split;[exact(Data0 u y Fr Gap Cls Before After E Dom B Lu)|].
split.
2:{ refine(Y2c start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After(refund_memory u y _)Su).
refine(conj(f_equal snd E)(conj Dom(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
intros i I;unfold Yl;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
*intros u y Fresh(Lu&Ru&Su);split.
-- exact(YgYt s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- split;[|exact(YhFn start u y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Fresh Su)].
destruct Fresh as(_&_&_&_&Hi).
exact(YrM s u y rec Ru(YUN u y ev rec(proj1(proj2(proj1(proj1 Lu))))Gap Hi)).
*intros b ls0 ty val0 y Ent Run0.
destruct(Ext YjG en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly&Kp&Pass).
exact(conj Ly(conj(YrM s x y rec Rx Kp)(Pass(Yj6 start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl Lx0)))).
+destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz&Kp&Pass).
exact(Join Lz(YrM s x z rec Rx Kp)(Pass Lx0)).
- split.
2:{ intros i _;unfold Yl;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H) (conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split;[exact(Yj6 start s h bs pl rows n bo arr tx log buf address msg fence first lo kb Before After H LayoutS)|].
split.
2:{ split.
2:{ split;[unfold Yl|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yze _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun key0 _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YEd s h H));split;auto|].
exact(YO5 s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End Qc1a.
Module Qc1b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qc1S QbeJ QmB Qc1Z QbeH Q9A Qbca QbeG QbgW QE5 QbWs Qbua QcE Qas QzG QT Qan QaF FrameIterationWork Qbl QaG Qft QbD Qah Qzs QaE QoL QmL QQ QbF Qbu Qac Qai QJ Qab QY QN QG Qaz Qar.
Import Qc1a QbyY QO0 QbgI QdB.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.
Section Setup.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhNv input ctxt s0 k sys lower x kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YR(dec_clock x) ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YZ x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo x ->Yb4 start x ->YfD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->Yb7 x tx ->Yfn bs tx msg fence first(dec_clock x) ->forall d op h t ret ev,reached YR(dec_clock x)Yz d ->Yj d=Yj x -> (op=241 \/op=242) ->reached Yz d(Yh(Yax op))h ->Yj h=Yj d ->YF x ev ->evaluate(Yh(Yax op),h)=(ret,t) -> (exists v,ret=Some(panSem.Return v)) \/ (exists err,ret=Some(Exception(strlit "EvmErr")err)) ->YhNd start d t ev lower.
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0(e0&bankrec&t0&b0&st0&Bank&_&_&_&_&Buf&_)Joint TxOrder Old d op h t ret active LocalSite Frame Op LocalHit HH Act Run Flow0.
assert(H:Yj h=Yj(dec_clock x))by exact(eq_trans HH Frame).
pose proof(reached_trans _ _ _ _ _ _ SysIter LocalSite)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys SysIter))as Mx.
pose proof(YZs start bs pl rows n bo arr tx log buf address msg fence first lo x Sep0)as Sep.
destruct Sep as((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &CR) &Owned&_).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
assert(LayoutTick:storage_layout start(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo kb)by exact(Yj6 start x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx).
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
pose proof(YfT input ctxt s0 k _ bs tx D Site Bsd Tsd BT ltac:(lia))as Order.
assert(Kind:Yax op=guestFn_op_call \/Yax op=guestFn_op_callcode)by(destruct Op as[->| ->];[left|right];reflexivity).
pose proof(reached_trans _ _ _ _ _ _ Dispatch LocalHit)as Hit.
pose proof(YQO(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutTick)as Safe.
pose proof(ex_intro _ aa(ex_intro _ ak Linked):QmL.Ykw(dec_clock x)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Mh.
assert(Eh:YF h ev)by(change(YF(Yj h)ev);rewrite H;exact Ev).
pose proof(conj Ix(conj TxOrder(proj1(proj2 Old))):Ylc bs pl rows n bo arr tx log buf msg fence first(dec_clock x))as Seed.
pose proof(proj1 Old ev Ev)as Target.
assert(active=ev)by(change(YF x ev)in Ev;unfold YF in Act,Ev;rewrite Act in Ev;now injection Ev).
subst active.
destruct(evaluate(main,sys))as[result last]eqn:Whole;cbn[snd]in Time.
pose proof(Ya7 _ _ _ _ _ _ _ _ Hit Whole Run)as Lower.
assert(Lt:lower<=clock t)by lia.
assert(Time0:lower<=clock(snd(evaluate(main,sys))))by(now rewrite Whole).
clear Time;rename Time0 into Time.
assert(Pl:(forall pre,evaluate(before_mark Yb8(Yh(Yax op)),h)=(None,pre) ->Yad pre ev)).
{ intros pre Exec.
pose proof(YhNu(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h pre op None ev rec kb D Sys Hit U P Time Sponge Order KeyGap Op H Exec I Before After Buf Arena Fr Gap(proj1 Xs)LayoutTick Init Safe Seed Target)as LivePre.
exact(proj1(proj2(proj1 LivePre))). }
refine(YhNt input ctxt s0 k lower(dec_clock x)d h t(Yax op)ret ev rec root stack tail l hp bs pl rows n bo arr tx log buf address msg fence first lo D U P(reached_trans _ _ _ _ _ _ Sys Hit)LocalHit Lt Kind Nest Xs Hp Hi _ _ Run Flow0 Pl).
intros pre r Exec Flow.
{ apply NNPP;intro Missing.
apply(YgdW(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Sys Hit U P Time Sponge Order Before After LayoutTick).
apply(Ygiw(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb h op ev D Sys Hit U P Time Sponge Order Before After LayoutTick Op Mh Eh H Arena Init Seed Target).
apply(YgdT(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Sys Hit U P Time Sponge Order Before After LayoutTick).
apply(YgdR(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev lower D Sys Hit U P Time Sponge Order Op Mh H Arena Init Ix).
apply(YgYv(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo h op ev Op H Arena Init Mh Before After Safe).
refine(YgSR(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo start h pre _ r ev root stack rec tail l kb Kind Origin H Exec Flow Before After M Buf Arena Mx Nest Xs LayoutTick Init Safe Seed _).
intros(_&_&GoodPre);exact(Missing GoodPre). }
intros target u en Path Reach Data Args.
exact(YhBY(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h op ev rec kb target u en D Sys Hit U P Time Sponge Order Op H Before After Buf Arena Fr Gap(proj1 Xs)LayoutTick Init Seed Target KeyGap Path Reach Data Args).
Qed.
End Setup.
End Qc1b.
Module Qc1c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qc1S Qc1R Qbwo QNA QbYz QbZA QbZ1 QbZ0 QT Qb1 QdM QaF Qaa QbD Qah QGj QbEJ Qbo QaM QQ QbF QjM Qbu Qbc QwM Qac Qai QJ Qaj QlI QY QN QG Qlk Qae Qar Qc1N QaG Qc1M.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhNw input ctxt s0 k lower(s d h t:S)f r ev rec root stack tail l hp bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Yh f)h ->reached Yz d(Yh f)h ->lower<=clock t -> (f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yn s hp ->w2n hp<=scratchStart -> (forall pre rr,evaluate(Ydu(Yh f),h)=(rr,pre) ->YaX rr ->YFi s pre ev bs pl rows n bo arr tx log buf address msg fence first lo) ->evaluate(Yh f,h)=(r,t) -> (exists v,r=Some(panSem.Return v)) -> (forall pre,evaluate(Ydu(Yh f),h)=(None,pre) ->Yad pre ev) ->YhNd start d t ev lower.
Proof.
intros D start U P Hit LocalHit Time Kind Nest X Hp Hi Ready HRun Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Stack:forall pre(en:S)rr,evaluate(Ydu(Yh f),h)=(rr,pre) ->YaX rr ->Yx pre=Yx en ->YaE en ev rec).
{ intros pre en rr Pre L Data.
apply(YeG pre en ev rec(eq_sym Data)).
pose proof(proj1(proj1(proj2 X)))as(tab&keys&nodes&ord&max&size&stride&Name&_).
assert(High:scratchStart<=w2n(ev+n2w 88)%w).
{ destruct Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(or_introl(ex_intro _ tab(conj Name(or_introl eq_refl))):QwM.YeP s ev(ev+n2w 88)%w)as Own.
destruct(YGF s root stack ev rec tail l hp Nest X Hp Hi _ Own High)as(_&Hand&_).
destruct(YgRR s root stack ev rec tail l hp _ Nest X Hp Hi Own High)as(Cls&Away&Cell).
exact(proj1(proj2(proj1(Ready pre rr Pre L)rec _ Fr Gap Cls Hand Cell))). }
assert(Ga:forall en mid rr,reached(Yh f)h Ybn en ->evaluate(Ybn,en)=(rr,mid) ->YZ en).
{ intros en mid rr R Eval.
pose proof(Ya7 _ _ _ _ _ _ _ _ R HRun Eval)as Le.
pose proof(evaluate_clock _ _ _ _ Eval)as Le'.
exact(YwF input ctxt s0 k lower en D U P(reached_trans _ _ _ _ _ _ Hit R)ltac:(lia)). }
assert(K:exists op,(op=244 \/op=250) /\fst(Yls(Yh f))=fst(Yls(YpE op)))by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct K as(op0&Op0&Args).
assert(Cut:prefix_target YgI[] (Yh f)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yls(Yh f)))QGj.after_started))by(destruct Kind as[->| ->];reflexivity).
destruct Flow as(value& ->);intros Pl No cr Ct.
- destruct(YfRT op0 _ h t value Op0 Args Cut Mh HRun)as(pre&en&mid&flag&post&fin&Prefix&Data&R&E&Q&One&Fp0&Mp&Tail&Exit).
pose proof(Stack pre en None Prefix Logic.I Data)as St.
pose proof(proj1 St)as(A&Cur& (empty&Empty) &_).
pose proof(Ga en mid _ R E)as Arena.
destruct(classic(flag=ValWord(n2w 1)))as[Success|Fail].
2:{ exfalso;apply No.
refine(proj2(YhFh s pre t ev bs pl rows n bo arr tx log buf address msg fence first lo root stack rec tail l hp Nest X Hp Hi(Ready pre None Prefix Logic.I)_)).
exact(YgRS h pre en mid post fin t f ev flag value Mh Prefix Data R(YgRL en mid ev empty flag(proj1(path_mapped _ _ _ _ Mh R))A Empty E Fail)Fp0 Mp Tail Exit). }
pose proof(One Success)as Eq;rewrite Success in E.
pose proof(reached_trans _ _ _ _ _ _ Hit R)as Reach.
split.
2:{ pose proof(YhNc start d t mid cr _ _ _(reached_trans _ _ _ _ _ _ LocalHit R)E(f_equal memory Eq) )as FromRun.
rewrite(f_equal globals Eq:globals t=globals mid)in Ct.
destruct(YhNP input ctxt s0 k lower en mid ev rec D Reach(path_mapped _ _ _ _ Mh R)Arena Fr Gap St(or_introl Q)U P(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ R HRun E))E cr Ct)as(Origin&ReadyChild&_).
split;[exact(FromRun Origin)|].
intros child ActiveChild;refine(YhNN mid t child cr(f_equal(@Yx _)Eq) (ReadyChild child _)).
unfold YF in ActiveChild|-*;now rewrite(f_equal globals Eq:globals t=globals mid)in ActiveChild. }
refine(YhNZ d mid t ev cr lower(f_equal(@Yx _)Eq)_).
refine(YhNY input ctxt s0 k lower d en mid ev rec D Reach(reached_trans _ _ _ _ _ _ LocalHit R) (path_mapped _ _ _ _ Mh R)Arena Fr Gap St(or_introl Q)U P _ E _ cr _).
+exact(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ R HRun E)).
+unfold Yad;rewrite<-(f_equal fst Data:memory pre=memory en),<-(f_equal snd Data:globals pre=globals en).
exact(Pl pre Prefix).
+rewrite(f_equal globals Eq:globals t=globals mid)in Ct;exact Ct.
Qed.
End Qc1c.
Module Qc1d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qc1S QbdW QmB QbZJ QbdY Qc1c QSf QE5 QbWs QcE Qas QT Qan QaF FrameIterationWork QaG Qft QbD Qah Qzs QaE QoL QQ QbF Qbu Qac Qai QJ Qab QlI QY QN QG Qaz Qar.
Import Qc1a QbyY QO0 QbgI QdB.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Setup.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Lemma YhNx input ctxt s0 k sys lower x kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YR(dec_clock x) ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YZ x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo x ->Yb4 start x ->YfD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->Yb7 x tx ->Yfn bs tx msg fence first(dec_clock x) ->forall d op h t ret ev,reached YR(dec_clock x)Yz d ->Yj d=Yj x -> (op=244 \/op=250) ->reached Yz d(Yh(Yax op))h ->Yj h=Yj d ->YF x ev ->evaluate(Yh(Yax op),h)=(ret,t) -> (exists v,ret=Some(panSem.Return v)) ->YhNd start d t ev lower.
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0(e0&bankrec&t0&b0&st0&Bank&_&_&_&_&Buf&_)Joint TxOrder Old d op h t ret active LocalSite Frame Op LocalHit HH Act Run Flow0.
assert(H:Yj h=Yj(dec_clock x))by exact(eq_trans HH Frame).
pose proof(reached_trans _ _ _ _ _ _ SysIter LocalSite)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys SysIter))as Mx.
pose proof(YZs start bs pl rows n bo arr tx log buf address msg fence first lo x Sep0)as Sep.
destruct Sep as((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &CR) &Owned&_).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
assert(LayoutTick:storage_layout start(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo kb)by exact(Yj6 start x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx).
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
pose proof(YfT input ctxt s0 k _ bs tx D Site Bsd Tsd BT ltac:(lia))as Order.
assert(active=ev)by(change(YF x ev)in Ev;unfold YF in Act,Ev;rewrite Act in Ev;now injection Ev).
subst active.
assert(Kind:Yax op=guestFn_op_staticcall \/Yax op=guestFn_op_delegatecall)by(destruct Op as[->| ->];[right|left];reflexivity).
pose proof(reached_trans _ _ _ _ _ _ Dispatch LocalHit)as Hit.
destruct(evaluate(main,sys))as[result last]eqn:Whole;cbn[snd]in Time.
pose proof(Ya7 _ _ _ _ _ _ _ _ Hit Whole Run)as Lower.
assert(Lt:lower<=clock t)by lia.
assert(Time0:lower<=clock(snd(evaluate(main,sys))))by(now rewrite Whole).
clear Time;rename Time0 into Time.
assert(Pl:(forall pre,evaluate(Ydu(Yh(Yax op)),h)=(None,pre) ->Yad pre ev)).
{ intros pre Exec.
pose proof(YhIi(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h pre(Yax op)None ev rec kb D Sys Hit U P Time Sponge KeyGap Order Kind H Exec I Before After Buf Arena Mx Fr Gap(proj1 Xs)LayoutTick(ex_intro _ aa(ex_intro _ ak Linked)) (conj Ix(conj TxOrder(proj1(proj2 Old)))))as LivePre.
exact(proj1(proj2(proj1 LivePre))). }
refine(YhNw input ctxt s0 k lower(dec_clock x)d h t(Yax op)ret ev rec root stack tail l hp bs pl rows n bo arr tx log buf address msg fence first lo D U P(reached_trans _ _ _ _ _ _ Sys Hit)LocalHit Lt Kind Nest Xs Hp Hi _ Run Flow0 Pl).
intros pre r Exec Flow.
{ apply NNPP;intro Missing.
apply(YgbM input ctxt s0 k sys(dec_clock x)d op lower bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch U P Time Sponge Order Arena Joint0).
apply(YgbJ(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys d op lower kb D Sys Dispatch U P Time Sponge KeyGap After Order LayoutTick).
apply(YgSJ(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo start d op Mx Before After).
refine(YgS3(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo start d op ev root stack rec tail l kb Before After M Buf Arena Mx Frame Nest Xs LayoutTick(ex_intro _ aa(ex_intro _ ak Linked))h(Yax op)pre r _ eq_refl(reached_trans _ _ _ _ _ _ Site LocalHit)LocalHit H Exec Flow Missing).
destruct Op as[->| ->];[right|left];reflexivity. }
Qed.
End Setup.
End Qc1d.
Module Qc1e.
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
Import Qc1T Qc1Y Qno QbWw Qeb QmB Qc1b QA1 Qc1d QbgN QbgI Qbbl QE5 QbWs QcE Qas QT QdM Qan FrameIterationWork Qa3 QaG Qft Qcj QaE QoL Qbp QaP QQ QaH Qba Qb7 Qac Qai QJ QY QN QG Qa2 Qaz Qar.
Import Qc1S QbF.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation Live:=(Yh2 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Theorem YhNy lower input ctxt s0 k sys x y kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n pl ->w2n(YE bs)+64<=w2n log ->Yaj bs tx ->Qbp.driver_prefix head x ->Yam Yap x=true ->Ygn start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x ->Yb4 start x ->YfD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->G x ->Yfn bs tx msg fence first x ->Yge x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb ->YZ x ->YlF x ->evaluate(YR,dec_clock x)=(None,y) ->YXH(dec_clock x)y ->YhNf start x y.
Proof.
intros D Equal main M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint Gx Read Logs Layout Arena Meter Run Launch.
refine(YhNh start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lower input ctxt s0 k sys x y kb D Equal M Sys Path U P Time PL Before After Sponge KeyGap Order Pr On Sep Bank Joint Gx Read Logs Layout Arena Meter Run Launch _).
intros en b h z r ev rec tail Pc Site Frame Kind C Buffer Hit H Body Flow.
pose proof(reached_trans _ _ _ _ _ _ Path(Yck head x Pr))as Visit.
destruct(Yfo x On)as(w&Guard&Pos&Tick).
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard Pos Tick))as Iter.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Visit))as Mx.
rewrite Equal in U,P,Sys,Layout,Sep,Bank|-*.
destruct(classic(w2n b=244 \/w2n b=250))as[Quiet|Qother].
{ exact(YhNx bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k sys lower x kb D U P Sys Iter Time ltac:(lia)KeyGap Before After Arena Layout Sep Bank Joint(proj2(proj1(proj2 Gx))) (Yox bs tx msg fence first x(dec_clock x)eq_refl Read)en(w2n b)h z r ev Site Frame Quiet Hit H(proj1 C)Body Flow). }
destruct(classic(w2n b=241 \/w2n b=242))as[Value|Pother].
{ exact(YhNv bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k sys lower x kb D U P Sys Iter Time ltac:(lia)KeyGap Before After Arena Layout Sep Bank Joint(proj2(proj1(proj2 Gx))) (Yox bs tx msg fence first x(dec_clock x)eq_refl Read)en(w2n b)h z r ev Site Frame Value Hit H(proj1 C)Body(or_introl Flow)). }
assert(Cases:List.In(w2n b)[240;245])by(cbn[List.In]in Kind|-*;intuition congruence).
destruct Pc as(pc& ->).
assert(Cre:exists second,Yax(w2n b)=if second:bool then guestFn_op_create2 else guestFn_op_create).
{ destruct Cases as[<-|[<-|[]]];[exists false|exists true];reflexivity. }
destruct Cre as(second&Op).
rewrite Op in Hit,Body.
pose proof(Yox bs tx msg fence first x(dec_clock x)eq_refl Read)as TickRead.
pose proof(Yj6 _ x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)as TickLayout.
pose proof(YgiU bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k sys lower x kb D U P Sys Iter Time ltac:(lia)KeyGap Before After Arena Layout Sep Bank Joint(proj2(proj1(proj2 Gx)))TickRead(proj1(proj1 Logs)))as Setup.
destruct(proj2(proj1(proj1 Sep))ev rec tail C)as((l&X) &_).
pose proof Bank as(e&q&rest&root&stack&Live&Nest&Spill&_).
destruct C as(E&R&Chain).
pose proof(proj1 Live)as(Act&Cur&_).
unfold YF in Act;rewrite E in Act;injection Act as<-.
rewrite R in Cur;injection Cur as<-.
pose proof(YmQ x ev rec _ Spill _ Chain)as Same;injection Same as<-.
pose proof(YfR x(dec_clock x)root stack ev rec rest l Nest eq_refl eq_refl X)as Xt.
exact(YhNs bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) (dec_clock x)h z pc second r input ctxt s0 k kb root stack ev rec rest l sys lower D Sys Iter U P Time ltac:(lia)Order KeyGap Mx Before After Nest Xt TickLayout TickRead Setup Site Hit H Body Flow).
Qed.
End Cleanup.
End Qc1e.
Module Qc1f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbIJ QJA QT QU QbFX QaF Qft QaV QbFU QQ Qbc Qay QJ Qab Qgz QN Qao.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhNz(s u:S)op:let Q:=@YIh HostMemory.HostMemory in mapped s -> ((op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250)) ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,u) -> (forall h t r,reached Yz s(Yh(Yax op))h ->Yj h=Yj s ->evaluate(Yh(Yax op),h)=(r,t) ->Yah r ->(forall v,r=Some(panSem.Return v) ->Yj u=Yj t) ->Q t) ->Q u.
Proof.
intros Q M K Fetch Call Step.
destruct(Yaz YA Yz s)as(j&W).
pose proof(Yjn _ s s u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(Ya2 s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:code(Ya2 s(n2w op))=Yi)by exact(proj1 M).
destruct(YhL s u _ j(proj1 M)Fetch Call W)as(z&jj&J& [(rv&Run& -> &_)|(exn&hh&Run&Handler&HH&_)]).
- assert(Body:exists h t value,reached Yz s(Yh(Yax op))h/\ Yj h=Yj s/\evaluate(Yh(Yax op),h)=(Some(panSem.Return value),t) /\Yj z=Yj t).
{ destruct K as[C|A];[exact(YfYf _ s _ z op rv C Cen Hop DL Run)|exact(YfYN _ s _ z op rv A Cen Hop DL Run)]. }
destruct Body as(h&t&v&At&En&Hr&Fin).
exact(Ydcw t(set_locals(locals s)z)Fin(Step h t _ At En Hr I(fun _ _=>Fin))).
- assert(Body:exists h t,reached Yz s(Yh(Yax op))h/\ Yj h=Yj s/\evaluate(Yh(Yax op),h)=(Some(Exception(strlit "EvmErr")exn),t) /\Yj z=Yj t).
{ destruct K as[C|A];[exact(YfYg _ s _ z op exn C Cen Hop DL Run)|exact(YfYO _ s _ z op exn A Cen Hop DL Run)]. }
destruct Body as(h&t&At&En&Hr&Fin).
pose proof(YI _(Ya2 s(n2w op))_ _ Run M)as Mz.
exact(Yfee s z u exn Mz(Ydcw t z Fin(Step h t _ At En Hr eq_refl ltac:(intros;discriminate)))Handler).
Qed.
End Qc1f.
Module Qc1g.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q9A QO0 QbyY QEF QE5 QJA QbEI Qs6 QbIF Qas QT QeY Qb1 Qan Qap QbD QGj QaE QaV QbEJ Qbo QmL QaM QQ QjM Qba Qac Qai Qq8 QJ QaU Qab Qaj QlI QN QG Qaz Qlk Qar.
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
Lemma YhO0 x ev rec:Live ev rec(ev+n2w 112)%w x ->YjK x ev rec.
Proof. intros(((_& (St&_) &_) &_) &Buf&_);exact(conj St Buf). Qed.
Lemma YhO1 input ctxt s0 k sys lower h t f0 r ev rec kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->Yaj bs tx -> (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->Yj h=Yj s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad s ev ->YZ s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Qb1.YaE s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ykw s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in let Qr:=@YIh HostMemory.HostMemory in(forall pre en mid,evaluate(Ydu(Yh f0),h)=(None,pre) ->Yx pre=Yx en ->reached(Yh f0)h Ybn en ->Ymc en ->evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Live ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->(exists v,r=Some(panSem.Return v)) ->Yj t=Yj mid ->Qr mid) ->Qr t.
Proof.
intros D start main Sys Hit U P Time Sponge KeyGap Order Kind H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Layout Qr Push.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact Mx).
pose proof(YcS s ev rec St)as Lo.
pose proof(YhIi s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h)as PrefixRule.
assert(Prefix:forall pre result,evaluate(Ydu(Yh f0),h)=(result,pre) ->YaX result ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\Layout pre).
{ intros pre result Run Fl;exact(PrefixRule pre f0 result ev rec kb D Sys Hit U P Time Sponge KeyGap Order Kind H Run Fl Before After Buf Arena Mx Fr Gap St LayoutS Init Seed). }
assert(Args:exists op,(op=244 \/op=250) /\fst(Yls(Yh f0))=fst(Yls(YpE op)))by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct Args as(op&Op&Args).
assert(Cut:prefix_target YgI[] (Yh f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yls(Yh f0)))QGj.after_started))by(destruct Kind as[->| ->];reflexivity).
pose proof(YaP _ _ _ _ Hit)as T;rewrite Exec in T;cbn[snd]in T.
destruct r as[[| | | |value|tag exn|evt]|];try contradiction.
- destruct(YfRT op _ h t value Op Args Cut Mh Exec)as(pre&en&mid&flag&post&fin&Run&Data&R&E&Q&One&Fp&Mp&Tail&Exit).
destruct(Prefix pre None Run I)as(LiveP&Record&L).
destruct(classic(flag=ValWord(n2w 1)))as[Yes|No].
{ change(YIh(Yj t));rewrite(One Yes).
subst flag;exact(Push pre en mid Run Data R Q E LiveP Record L(ex_intro _ _ eq_refl) (One eq_refl)). }
pose proof(Yt5 pre en ev rec(eq_sym Data)(YhO0 pre ev rec LiveP))as Ben.
destruct(YfRR en mid ev rec flag(path_mapped _ _ _ _ Mh R)Fr Ben E No)as(_&Bmid).
pose proof(Yt5 mid post ev rec(f_equal Yx Fp)Bmid)as Bpost.
pose proof(Ytd QGj.after_started post fin ev rec 1 _ started_tail_checked Mp Fr Bpost Tail I)as Bfin.
exists ev,rec;split;[exact Fr|split;[exact Gap|]];exact(Yt5 fin t ev rec(f_equal Yx Exit)Bfin).
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(YfRU op _ h t exn Op Args Cut Mh Exec)as[Early|(pre&en&mid&Run&Data&R&Q&E&F)].
{ exists ev,rec;split;[exact Fr|split;[exact Gap|]];exact(YhO0 t ev rec(proj1(Prefix t _ Early eq_refl))). }
pose proof(Yt5 pre en ev rec(eq_sym Data)(YhO0 pre ev rec(proj1(Prefix pre None Run I))))as Ben.
pose proof(YfeY en mid ev rec exn(path_mapped _ _ _ _ Mh R)Fr Ben E)as Bmid.
exists ev,rec;split;[exact Fr|split;[exact Gap|]];exact(Yt5 mid t ev rec(f_equal Yx F)Bmid).
Qed.
End Loss.
End Qc1g.
Module Qc1h.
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
Import QT QN.
Open Scope N_scope.
Import QQ QZ Qap Qa2 Qpy Qa7 QaZ QJ Qlk QaM Qaj QmC Qbr Qbb.
Import alignment.
Import QHM Qac QY Qar Qbv Qco Qjj Qah Qg5 QjY QbQ QG QbP QJ.
Import SourceSemantics Parameters.
Import Quk Qae.
Import Qa4 Qc8 Qqk Qlr Qct Qbk QI3 QdJ Qj1 QIZ ProtectedGlobal Qat Qa9.
Import QbEO Qain QbD QUA QiX Qq8 Qab Qaj Qads QF1 QeU Qb4n.
Theorem YhO2 input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ybn s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YZ s ->child_arena s rec ->Ykn ev rec tail ->Yff s bs pl rows n bo arr tx log builder rootmsg fence first ->Ydk s bs pl rows n bo arr tx log builder rootmsg fence first ev a b ->evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists en opened child,reached Ybn s(Yh guestFn_frame_open)en/\reached QG.entry_call start(Yh guestFn_frame_open)en/\evaluate(Yh guestFn_frame_open,en)=(Some(panSem.Return(ValWord child)),opened) /\ FLOOKUP(globals opened)(strlit "ev")=Some(ValWord child) /\YH child/\Yad opened child/\w2n child+280<=w2n ev/\ YTv opened child 168 264/\YTv opened child 176 272/\(exists childrec,scratchStart<=w2n childrec/\w2n childrec+104<=w2n child/\Ya9 opened child childrec) /\(Yff opened bs pl rows n bo arr tx log builder rootmsg fence first/\Ydk opened bs pl rows n bo arr tx log builder rootmsg fence first child a b) /\ exists ready endcall rv,reached Ybn s Qhw.YnP ready/\Yj ready=Yj opened/\Qhw.Yiz ready(strlit "csnap"::Qhw.YfL) /\evaluate(Qhw.YnP,ready)=(Some(panSem.Return rv),endcall) /\Yx t=Yx endcall/\(forall addr,w2n ev<=w2n addr ->(forall off,List.In off[144;152;216] ->addr<>(ev+n2w off)%w) ->memory ready addr=memory s addr) /\exists cm,Yl ready child 112=panSem.Word cm/\w2n child+280<=w2n cm/\w2n cm+176<=dimword 64/\(Ymc s ->YiP ready cm).
Proof.
intros D start Site Ev(hp&fp&sp& (Hp&Fp&Sp) &Order)Ar Geo Ix Group Run.
pose proof(linked_header_below_scratch s bs pl rows n bo arr tx log builder rootmsg fence first ev a b Group)as Tabs.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Map:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Map Site)as Ms.
destruct(Ye8 input ctxt s0 k _ _ _(strlit "evm_empty")D Site(or_introl eq_refl))as(empty&Empty).
destruct(YdDs s t ev rec tail empty(proj1 Ms)Ev Empty Ar Geo Run)as(site&last&msg&fp' &sp' &R&Launch&Cm&Valid&S&Fp' &Low&High&G&Addr&Stor&Outer&Keep&Qmsg).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in S;injection S as<-.
pose proof(reached_trans _ _ _ _ _ _ Site R)as At.
destruct(YdDx Ybn s site last msg _(proj1 Ms)Cm R Launch)as(en&opened&frame&ready&endcall&rv&LocalOpen&M&K&Data&Open&After&AF&Scalars&Resumed&Last).
pose proof(reached_trans _ _ _ _ _ _ Site LocalOpen)as Reach.
assert(Mem:memory en=memory site)by exact(f_equal fst Data).
assert(Gen:globals en=globals s|+ (strlit "scratch_ptr",ValWord msg))by(rewrite<-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:YaH en hp fp msg)by(unfold YaH;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:YbD hp fp msg).
{ destruct Order as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 msg=true)by(apply YJZ;rewrite(proj2 Ms)in Valid;exact Valid).
unfold YbD;repeat split;assumption||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
assert(A:load_table(memory en)msg 152=load_table(memory s)ev 168).
{ unfold load_table;rewrite Mem;unfold Yl in Addr;rewrite Addr;reflexivity. }
assert(B:load_table(memory en)msg 160=load_table(memory s)ev 176).
{ unfold load_table;rewrite Mem;unfold Yl in Stor;rewrite Stor;reflexivity. }
pose proof Order as(_&Limit&Floor&_).
assert(Dom:memaddrs en=memaddrs s)by(rewrite(YbH _ _ _ _ Reach),(YbH _ _ _ _ Site);reflexivity).
assert(Endian:be en=be s)by(rewrite(reached_byte_order _ _ _ _ Reach),(reached_byte_order _ _ _ _ Site);reflexivity).
pose proof P as(_&Fe&Se).
pose proof(path_mapped _ _ _ _ Map Reach)as Me.
pose proof(YH7 en opened ev msg fp msg _ frame Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybx en msg 120)Open)as CodeRoom.
assert(Em:empty_word en)by(exact(Ye8 input ctxt s0 k _ _ en(strlit "evm_empty")D Reach(or_introl eq_refl))).
assert(Cont:Yrz en)by(exact(Ye8 input ctxt s0 k _ _ en(strlit "cur_cont")D Reach ltac:(cbn;auto))).
destruct(YXu en opened ev(n2w 1)msg hp fp msg frame Me Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ee Cont K M Open)as(Hend&Old&_).
assert(Before:w2n msg<=w2n ev).
{ destruct Ar as(f&top&_&T&_&Cl);rewrite Sp in T;injection T as<-;destruct Geo as(_&Gap&_);lia. }
destruct(Y7E en opened ev fp msg frame(proj1 Me)Ee Fe Se Floor Low Before(proj1 Geo)Open)as(child& -> &Fr&End&SeparatedRanges).
destruct(Yd0A input ctxt s0 k en opened msg(n2w 1) (ValWord child)hp fp msg D Reach K M ltac:(unfold YaH;rewrite Gen,!FLOOKUP_UPDATE;auto)Ord(N.le_refl _)Room CodeRoom ltac:(intros i[->| ->];[rewrite A;apply Tabs;auto|rewrite B;apply Tabs;auto])Open)as(child2& [= <-] &Active& (H1&H2) &S1&S2).
destruct(YVJ en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybx en msg 120)CodeRoom(Ybx en msg 40) (Ybx en msg 48)Open)as(other&Far& [= <-] &_&_&Ptr&_).
destruct(YdZq en opened ev(n2w 1)msg _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Ee Cont K M Open)as(other& [= <-] &_&_&Buffer).
exists en,opened,child;split;[exact LocalOpen|];split;[exact Reach|split;[exact Open|split;[exact Active|split;[exact Fr|split;[exact Buffer|split]]]]].
- lia.
- split;[exact S1|split;[exact S2|split]].
{ pose proof(YIz en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YV4 en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybx en msg 120)CodeRoom Open Post)as(cc&cr& [= <-] &Act&Cur&Bottom&Gap&Stack&_).
exists cr;split;[exact Bottom|split;[exact Gap|split;[exact Act|split;[exact Cur|split;[exact(Yuv _ _ _ _(strlit "evm_empty")Em Open)|exact Stack]]]]]. }
split.
2:{ exists ready,endcall,rv;split;[exact After|split;[exact AF|split;[exact Scalars|split;[exact Resumed|split;[exact(eq_trans(f_equal(@Yx _)Outer)Last)|]]]]].
split.
2:{ exists msg;split;[change(Yl(Yj ready)child 112=panSem.Word msg);rewrite AF;exact Ptr|split;[exact End|split;[exact Room|]]].
intro Q;change(YiP(Yj ready)msg);rewrite AF;change(YiP opened msg).
apply(YdDf site opened msg(w2n msg)Room(N.le_refl _));[rewrite(proj1(evaluate_invariants _ _ _ _ Open)),(YbH _ _ _ _ LocalOpen),(YbH _ _ _ _ R);reflexivity|intros x Hi;rewrite(Far Em x Hi),Mem;reflexivity|exact(Qmsg Q)]. }
intros addr H Away;pose proof(f_equal(@Yx _)AF)as Frozen;change(Yx ready=Yx opened)in Frozen;rewrite(f_equal fst Frozen:memory ready=memory opened),(Far Em addr ltac:(lia)),Mem;apply Keep;auto. }
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts"] ->FLOOKUP(globals opened)key=FLOOKUP(globals s)key).
{ intros key In;assert(Full:List.In key(map strlit["bs";"ts";"heap_ptr"]))by(destruct In as[<-|[<-|[]]];cbn;auto);pose proof((proj1(forallb_forall _ _))opening_group_keys key Full)as Checked;apply andb_true_iff in Checked as(_&Bound);rewrite(YbU key _(YbM key 10)_ Bound en opened _(proj1 Me)Open),Gen;destruct In as[<-|[<-|[]]];rewrite FLOOKUP_UPDATE;reflexivity. }
pose proof(evaluate_invariants _ _ _ _ Open)as(Do&_&By&_).
split.
{ apply(YerC s opened bs pl rows n bo arr tx log builder rootmsg fence first hp Hp Hend Ix);try congruence.
- intros key[<-|[<-|[<-|[]]]];[exact(eq_trans Hend(eq_sym Hp))|apply Keys;now left|apply Keys;right;now left].
- intros addr Small;rewrite Old,Mem;[apply Keep;left;lia|change(w2n hp<=scratchStart)in Limit;lia]. }
apply(YdDc s opened bs pl rows n bo arr tx log builder rootmsg fence first ev child a b Group Fr);[intros h H;unfold Yn in H;rewrite Hp in H;injection H as<-;exact Hend|apply Keys;cbn;auto|apply Keys;cbn;auto|congruence|congruence| |congruence|congruence].
intros addr Small;rewrite Old,Mem;[apply Keep;left;lia|exact Small].
Qed.
End Qc1h.
Module Qc1i.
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
Import QT.
Open Scope N_scope.
Import QQ QZ Qap Qa2 Qpy Qa7 QaZ QJ QaM Qaj Qbb.
Import alignment.
Import Qbv Qaa QbQ QJ.
Import SourceSemantics Parameters.
Import Qae.
Import Qct Qbk QI3 QdJ ProtectedGlobal Qat Qa9.
Import QaG Qnk Qhw MessageFields.
Import Qj6 QeU QbD QdU.
Lemma YhO3 {F} root(start s t:state 64 F)child rec ret bs pl rows n bo arr tx log builder msg fence first a b:reached root start YnP s ->mapped s ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Yad s child ->Ya9 s child rec ->Yff s bs pl rows n bo arr tx log builder msg fence first ->Ydk s bs pl rows n bo arr tx log builder msg fence first child a b ->Yiz s(strlit "csnap"::YfL) ->evaluate(YnP,s)=(Some(panSem.Return ret),t) ->exists en last out,reached root start(Yh guestFn_frame_start)en/\mapped en/\ Yad en child/\Ya9 en child rec/\(Yff en bs pl rows n bo arr tx log builder msg fence first/\Ydk en bs pl rows n bo arr tx log builder msg fence first child a b) /\ evaluate(Yh guestFn_frame_start,en)=(Some(panSem.Return out),last) /\Yx t=Yx last/\(forall addr,w2n child<=w2n addr ->memory en addr=memory s addr).
Proof.
intros Site M Fr Low Gap Buffer(Ev&Cur&Empty&Stack)Ix G Keys Run.
destruct(YdAO root start s t rec ret Site M Cur Keys Run)as(en&last&out&R&Me&Gl&_&_&Keep&Body&End).
pose proof(proj1(proj2 Fr))as Roof;change(w2n child+280<=2965299200)in Roof.
assert(Outside:forall addr,w2n addr<w2n rec \/w2n child<=w2n addr ->memory en addr=memory s addr).
{ intros addr Where;apply Keep;intros(off&Size& ->);rewrite Yq in Where by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Header:forall off,off<=272 ->memory en(child+n2w off)%w=memory s(child+n2w off)%w).
{ intros;apply Outside;right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(StackEn:Ya9 en child rec).
{ split;[unfold YF in*;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in*;now rewrite Gl|]]].
destruct Stack as(base&sp&cap&fp&top&Base&Height&Cap&Rest);exists base,sp,cap,fp,top.
unfold Yl in*;rewrite !Header by lia;rewrite Gl;auto. }
assert(Buf:Yad en child).
{ apply(YjP s en child);[now rewrite Gl| |exact Buffer].
intros i I;apply Header;unfold Yn8 in I;lia. }
exists en,last,out;split;[exact R|split;[exact Me|split;[exact Buf|split;[exact StackEn|split;[|split;[exact Body|split;[exact End|intros addr Hi;apply Outside;right;lia]]]]]]].
split.
{ apply(YVZ s en bs pl rows n bo arr tx log builder msg fence first Ix).
- intros;now rewrite Gl.
- now rewrite(YbH _ _ _ _ R),(YbH _ _ _ _ Site).
- now rewrite(reached_byte_order _ _ _ _ R),(reached_byte_order _ _ _ _ Site).
- intros addr Bound;apply Outside;left;lia. }
apply(YdDc s en bs pl rows n bo arr tx log builder msg fence first child child a b G Fr).
- intros hp H;unfold Yn in*;now rewrite Gl.
- now rewrite Gl.
- now rewrite Gl.
- rewrite(YbH _ _ _ _ R),(YbH _ _ _ _ Site);reflexivity.
- rewrite(reached_byte_order _ _ _ _ R),(reached_byte_order _ _ _ _ Site);reflexivity.
- intros addr Hi;apply Outside;left;lia.
- unfold load_table;rewrite Header by lia;reflexivity.
- unfold load_table;rewrite Header by lia;reflexivity.
Qed.
End Qc1i.
Module Qc1j.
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
Import QT.
Open Scope N_scope.
Import QQ QZ Qap Qa2 Qpy Qa7 QaZ QJ Qlk QaM Qaj QmC Qbr Qbb.
Import alignment.
Import Qac QY Qar Qbv Qah Qaa QG QJ.
Import SourceSemantics Parameters.
Import QdJ ProtectedGlobal Qat Qa9.
Import QdE QUA Qq8 QiX QTa QeU Qc1h Qc1i QbD QdU.
Theorem YhO4 input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Ybn s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YZ s ->child_arena s rec ->Ykn ev rec tail ->Yff s bs pl rows n bo arr tx log builder rootmsg fence first ->Ydk s bs pl rows n bo arr tx log builder rootmsg fence first ev a b ->evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->exists head last out child cr,reached Ybn s(Yh guestFn_frame_start)head/\ YH child/\Yad head child/\w2n child+280<=w2n ev/\scratchStart<=w2n cr/\w2n cr+104<=w2n child/\ Yff head bs pl rows n bo arr tx log builder rootmsg fence first/\Ygl head child cr bs pl rows n bo arr tx log builder rootmsg fence first a b/\ evaluate(Yh guestFn_frame_start,head)=(Some(panSem.Return out),last) /\Yx t=Yx last/\(forall addr,w2n ev<=w2n addr ->(forall off,List.In off[144;152;216] ->addr<>(ev+n2w off)%w) ->memory head addr=memory s addr) /\(Ymc s ->YiP head(load_table(memory head)child 112)).
Proof.
intros D start Site Ev Arenas Ar Geo Ix G Run.
destruct(YhO2 input ctxt s0 k s t ev rec tail bs pl rows n bo arr tx log builder rootmsg fence first a b D Site Ev Arenas Ar Geo Ix G Run)as(en&opened&child&_&_&Open&Active&Fr&Bo&SeparatedRanges&_&_& (cr&Low&Gap&Stack) & (Io&Rows) &ready&endcall&rv&After&AF&Scalars&Resumed&Last&HighReady&cm&Ptr&Csep&Room&Qready).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YgQ opened ready child cr bs pl rows n bo arr tx log builder rootmsg fence first a b AF(conj Stack Rows))as(St&Gr).
destruct(YhO3 Ybn s ready endcall child cr rv bs pl rows n bo arr tx log builder rootmsg fence first a b After(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site After))Fr Low Gap(Yem opened ready child(f_equal(@Yx _)AF)Bo)St(YNW opened ready bs pl rows n bo arr tx log builder rootmsg fence first AF Io)Gr Scalars Resumed)as(head&last&out&R&Map&Bh&S& (Ihead&Gout) &Body&End&HighHead).
exists head,last,out,child,cr;refine(conj R(conj Fr(conj Bh(conj SeparatedRanges(conj Low(conj Gap(conj Ihead(conj(conj S Gout)(conj Body(conj(eq_trans Last End)_)))))))))).
split;[intros addr H Away;rewrite(HighHead addr ltac:(lia));exact(HighReady addr H Away)|].
intro Q;assert(Key:load_table(memory head)child 112=cm).
{ unfold load_table;rewrite HighHead.
- unfold Yl in Ptr;now rewrite Ptr.
- pose proof(proj1(proj2 Fr))as Roof;change(w2n child+280<=2965299200)in Roof;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite Key;apply(YdDf ready head cm(w2n child)Room ltac:(lia));[rewrite(YbH _ _ _ _ R),(YbH _ _ _ _ After);reflexivity|exact HighHead|exact(Qready Q)].
Qed.
End Qc1j.
Module Qc1k.
Import QbCG.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QzE Qf9 QBx Qk2 QMt Qta Qv3 ShaEffect RmdEffect QdF QFE QKJ QLB QLY QzX Qap QG QJ Qaq Qaf QN QT Qq3 SiteEm.
Open Scope N_scope.
Local Opaque evaluate.
Local Definition omitted3:=map strlit["divmnu";"keccak256"].
Local Example known_helpers_checked:forallb(fun f=>YAz f||memb f omitted3)g1W=true.
Proof. vm_compute;reflexivity. Qed.
Local Example batch3_omits:forallb(fun r=>forallb(fun f=>YeRZ isW3(Qf9.bodyof r)(rootS3 r)f(fun _=>false))omitted3)closed3=true.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[rootS3].
Local Opaque Yi.
Local Lemma batch3_helper_cases f:isW3 f=true ->YAz f=true \/f=strlit "sha256" \/f=strlit "ripemd160" \/In f omitted3.
Proof.
unfold isW3;rewrite orb_true_iff;intros[Ordinary|Hash].
- unfold isW1 in Ordinary;apply YsY in Ordinary.
pose proof(proj1(forallb_forall _ _)known_helpers_checked f Ordinary)as Check.
apply orb_true_iff in Check as[Known|Other];[left;exact Known|].
right;right;right;apply YsY;exact Other.
- apply YsY in Hash;cbn[hashW map In]in Hash.
destruct Hash as[<-|[<-|[]]];auto.
Qed.
Local Lemma batch3_portable r:In r closed3 ->Yqy r=true.
Proof. cbn[closed3 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example Yq3:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Theorem YhO5 input ctxt initial k site caller r args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->In r closed3 ->YJ site r args ->QJ.entry_call caller r args(Qf9.bodyof r)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YfH6 ev a ->YpO a caller(Qf9.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch3_portable r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YXf input ctxt initial k site caller r args(Qf9.bodyof r)ls rt Decls Visit Name Here Entry)as(Map&Room&Sha&Rmd&Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(YfH8 isW3 caller r args _ ls rt ev a Code Name Entry Active Record Above Outside _ _ _).
- intros b be de dv s dst v At Raw Address Value.
exact(Ydi1 isW3 wreq3 spT3 _ statT scratchStart(Qf9.bodyof r)en[] [] (proj1 Map)Yq3(N.le_refl _)Heap(c3_chk r Batch) (c3_HG r scratchStart en Batch(proj1 Map)Room)(okH3 _ _)(sok3 _) (YeQb r Batch)b be de dv s dst v At Raw Address Value).
- exact(YeQd r scratchStart en Batch(proj1 Map)Yq3(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(Yk1 isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(YN _ _(proj1 Map)_ _ AtSite)as Cs.
destruct(batch3_helper_cases f Summary)as[Standard|[Hash|[Ripe|Omitted]]].
+pose proof(YEF caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(YeQe r scratchStart en Batch(proj1 Map)Yq3(N.le_refl _)Heap Room b be p s f actual At Called Summary)as(rs&Need&Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(YfH9 s f actual bd als art ev a rs Cs Standard Enter Current Record Above Outside Need Fits).
+subst f;intros o t Run Flow.
destruct(YcD s t(strlit "sha256")actual bd als art o Cs ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret& ->).
exact(proj2(YeS6 r scratchStart en Batch(proj1 Map)Yq3(N.le_refl _)Heap Room Map Sha b be p s actual bd als art ret t At Called Enter Run)a Above).
+subst f;intros o t Run Flow.
destruct(YcD s t(strlit "ripemd160")actual bd als art o Cs ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret& ->).
exact(YeS7 r scratchStart en Batch(proj1 Map)Yq3(N.le_refl _)Heap Room Rmd b be p s actual bd als art ret t At Called Enter Run a Above).
+exfalso.
pose proof(proj1(forallb_forall _ _)batch3_omits r Batch)as Check.
exact(Bool.diff_false_true(YeRb isW3(Qf9.bodyof r)en(rootS3 r)f(fun _=>false)b be p s actual(proj1 Map) (proj1(forallb_forall _ _)Check f Omitted)At Called)).
Qed.
End Qc1k.
Module Qc1l.
Import QbCG.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qf9 QzE QZE QBx Qk2 QEO QMt Qta Qv3 QFE QLB QLY QzX Qap QG QJ Qaq Qaf QN QT.
Open Scope N_scope.
Local Opaque evaluate.
Local Example batch1_call_check:forallb(fun r=>YVp isW1(Qf9.bodyof r)(rootS r)YAz)closed=true.
Proof. vm_compute;reflexivity. Qed.
Local Example batch4_call_check:YVp isW3(Qf9.bodyof b2R)b2S YAz=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma batch1_portable r:In r closed ->Yqy r=true.
Proof.
cbn[closed map In];intro Seen.
repeat destruct Seen as[<-|Seen];try contradiction;vm_compute;reflexivity.
Qed.
Local Example Yq3:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[b2S rootS].
Theorem YhO6 input ctxt initial k site caller r args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->In r closed ->YJ site r args ->QJ.entry_call caller r args(Qf9.bodyof r)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YfH6 ev a ->YpO a caller(Qf9.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch1_portable r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YXf input ctxt initial k site caller r args(Qf9.bodyof r)ls rt Decls Visit Name Here Entry)as(Map&_&_&_&Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(YfH8 isW1 caller r args _ ls rt ev a Code Name Entry Active Record Above Outside _ _ _).
- exact(Ydi1 isW1 wreq1 spT _[]scratchStart(Qf9.bodyof r)en[] [] (proj1 Map)Yq3(N.le_refl _)Heap(Ydxc r Batch) (okG0 r scratchStart en)(okH0 _ _)(sok0 _)(Ydxb r Batch)).
- exact(Ydxd r scratchStart en Batch(proj1 Map)Yq3(N.le_refl _)Heap).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(Yk1 isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(YN _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YWD isW1(Qf9.bodyof r)en(rootS r)YAz b be p s f actual(proj1 Map) (proj1(forallb_forall _ _)batch1_call_check r Batch)At Called Summary)as Standard.
pose proof(YEF caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(Ydxe r scratchStart en Batch(proj1 Map)Yq3(N.le_refl _)Heap b be p s f actual At Called Summary)as(rs&Need&Fits).
exact(YfH9 s f actual bd als art ev a rs Cs Standard Enter Current Record Above Outside Need Fits).
Qed.
Theorem YhO7 input ctxt initial k site caller args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->YJ site b2R args ->QJ.entry_call caller b2R args(Qf9.bodyof b2R)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YfH6 ev a ->YpO a caller(Qf9.bodyof b2R)ls.
Proof.
intros Decls Visit Here Entry Active Record Above Outside.
assert(Name:Yqy b2R=true)by(vm_compute;reflexivity).
set(en:=set_locals ls(dec_clock caller)).
destruct(YXf input ctxt initial k site caller b2R args(Qf9.bodyof b2R)ls rt Decls Visit Name Here Entry)as(Map&Room&_&_&Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(YfH8 isW3 caller b2R args _ ls rt ev a Code Name Entry Active Record Above Outside _ _ _).
- exact(actI_store isW3 wreq3 b2sp inB statT b2isp scratchStart(Qf9.bodyof b2R)en[] [] (proj1 Map)Yq3(N.le_refl _)Heap(proj1 b2_ok) (b4_HG scratchStart en(proj1 Map)Room)(okH4 _ _)(sok4 _)YfEt).
- exact(YfEu scratchStart en(proj1 Map)Yq3(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(Yk1 isW3 _ _ _ _ _ _ At)as AtSite.
pose proof(YN _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YWD isW3(Qf9.bodyof b2R)en b2S YAz b be p s f actual(proj1 Map)batch4_call_check At Called Summary)as Standard.
pose proof(YEF caller b2R args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(YfEv scratchStart en(proj1 Map)Yq3(N.le_refl _)Heap Room b be p s f actual At Called Summary)as(rs&Need&Fits).
unfold wreq3 in Need.
assert(NotSHA:bool_decide(f=strlit "sha256")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;subst f;discriminate Standard. }
assert(NotRMD:bool_decide(f=strlit "ripemd160")=false).
{ apply Bool.not_true_iff_false;intro Same;apply bool_decide_spec in Same;subst f;discriminate Standard. }
rewrite NotSHA,NotRMD in Need.
exact(YfH9 s f actual bd als art ev a rs Cs Standard Enter Current Record Above Outside Need Fits).
Qed.
End Qc1l.
Module Qc1m.
Import QbCG.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QDd Qf9 QBx Qk2 QMt Qta Qv3 QFE QLB QLY QzX Qap QbBt QzW Qca Qav QY QdF QG QJ Qaq Qaf QN QT QaQ Qrv Qq3 SiteEm.
Open Scope N_scope.
Local Opaque evaluate.
Local Definition division_callers f:=memb f(strlit "divmnu"::dvC).
Local Definition byte_store(p:prog 64):bool:=match p with StoreByte _ _=>true|_=>false end.
Local Example division_without_bytes:forallb(YaD byte_store division_callers)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Definition signature_helper f:=YAz f||bool_decide(f=strlit "divmnu") ||bool_decide(f=strlit "keccak256").
Local Example signature_helpers_checked:forallb(fun r=>YVp isW1(Qf9.bodyof r)(rootS r)signature_helper)closed2=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma batch2_portable r:In r closed2 ->Yqy r=true.
Proof. cbn[closed2 map In];intros[<-|[<-|[]]];vm_compute;reflexivity. Qed.
Local Example Yq3:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[rootS].
Local Opaque Yi.
Theorem YhO8 input ctxt initial k site caller r args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->In r closed2 ->YJ site r args ->QJ.entry_call caller r args(Qf9.bodyof r)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YfH6 ev a ->YpO a caller(Qf9.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside.
pose proof(batch2_portable r Batch)as Name.
set(en:=set_locals ls(dec_clock caller)).
destruct(YXf input ctxt initial k site caller r args(Qf9.bodyof r)ls rt Decls Visit Name Here Entry)as(Map&Room&_&_&Heap).
assert(Code:code caller=Yi)by exact(proj1 Map).
refine(YfH8 isW1 caller r args _ ls rt ev a Code Name Entry Active Record Above Outside _ _ _).
- exact(Ydi1 isW1 wreq1 spT _ statT scratchStart(Qf9.bodyof r)en[] [] (proj1 Map)Yq3(N.le_refl _)Heap(c2_chk r Batch) (c2_HG r scratchStart en Batch(proj1 Map)Room)(okH2 _ _)(sok2 _)(Ydy0 r Batch)).
- exact(Ydy2 r scratchStart en Batch(proj1 Map)Yq3(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(Yk1 isW1 _ _ _ _ _ _ At)as AtSite.
pose proof(YN _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YWD isW1(Qf9.bodyof r)en(rootS r)signature_helper b be p s f actual(proj1 Map) (proj1(forallb_forall _ _)signature_helpers_checked r Batch)At Called Summary)as Checked.
unfold signature_helper in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Div]|Hash].
+pose proof(YEF caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(Ydy3 r scratchStart en Batch(proj1 Map)Yq3(N.le_refl _)Heap Room b be p s f actual At Called Summary)as(rs&Need&Fits).
exact(YfH9 s f actual bd als art ev a rs Cs Standard Enter Current Record Above Outside Need Fits).
+apply bool_decide_spec in Div;subst f.
apply(YHM s _ actual bd als art a Cs Enter).
split.
*intros de dv u dst v AtWrite Address Value.
destruct(Ykr de)as[offset|]eqn:Place.
-- assert(Descendant:reached(Qf9.bodyof r)en(Store de dv)u).
{ eapply reached_trans;[|exact AtWrite].
eapply reached_child;[exact AtSite|exact(call_child p s _ actual bd als art Called Enter)]. }
exact(YfH7 caller u r args _ ls rt de dv offset dst v ev a Code Name Entry Active Descendant Record Outside Place Address Value).
-- apply Y1M.
pose proof(YdyN r scratchStart en Batch(proj1 Map)Yq3(N.le_refl _)Heap Room Map b be p s actual bd als art de dv u dst v At Called Enter AtWrite Place Address Value)as Bound.
exact(N.le_trans _ _ _ Bound Above).
*intros de dv u dst AtWrite _.
assert(Safe:excludes_site byte_store division_callers bd=true).
{ exact(YeI _ _ division_without_bytes _ _ _ _ _ _ Cs Enter eq_refl). }
pose proof(YaR _ _ division_without_bytes bd(set_locals als(dec_clock s))_ _ Cs Safe AtWrite)as Impossible.
discriminate Impossible.
+apply bool_decide_spec in Hash;subst f;intros o t Run Flow.
destruct(YcD s t(strlit "keccak256")actual bd als art o Cs ltac:(vm_compute;reflexivity)Enter Run Flow)as(ret& ->).
assert(Own:holds(Yjx a(memory s a))(memory s))by reflexivity.
assert(Fits:forall addr,cells(Yjx a(memory s a))addr ->scratchStart<=w2n addr).
{ intros addr Eq;change(addr=a)in Eq;subst;exact Above. }
exact(YfF4 input ctxt initial k site caller r args ls rt Decls Visit Batch Here Entry b be p s actual bd als art ret t At Called Enter Run(Yjx a(memory s a))Fits Own).
Qed.
End Qc1m.
Module Qc1n.
Import QbCG.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Q8x Qf9 QzE Qk2 QIq QbBy Qta QFE QKJ QLB QLY Qr8 QzX Qap QG QJ Qaq Qaf QN QT QY Qq3 SiteEm.
Open Scope N_scope.
Local Opaque evaluate.
Local Definition pairing_helper f:=YAz f||bool_decide(f=strlit "bn254_init") ||bool_decide(f=strlit "fq12_inv").
Local Example pairing_helpers_checked:forallb(fun r=>YVp isWB(Qf9.bodyof r)nSB pairing_helper)closed5=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma batch5_portable r:In r closed5 ->Yqy r=true.
Proof. cbn[closed5 map In];intros[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Example Yq3:scratchStart<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Strategy opaque[nSB].
Local Opaque Yi.
Local Lemma entered_equivalent_operands {F}(s:state 64 F)f args body ls rt rewrite_arg:QJ.entry_call s f args body ls rt -> (forall e v,eval s e=Some v ->eval s(rewrite_arg e)=Some v) ->QJ.entry_call s f(map rewrite_arg args)body ls rt.
Proof.
intros(vs&Args&Lookup&Tick)Same.
exists vs;split;[|exact(conj Lookup Tick)].
clear Lookup Tick;revert vs Args;induction args as[|e args IH];intros vs Args;[exact Args|].
cbn[extra.OPT_MMAP map]in*.
destruct(eval s e)as[v|]eqn:Read;[|discriminate Args].
destruct(extra.OPT_MMAP(eval s)args)as[rest|]eqn:Reads;[|discriminate Args].
injection Args as<-;rewrite(Same _ _ Read),(IH _ eq_refl);reflexivity.
Qed.
Definition inverse_summary {F}(s:state 64 F)args body ls rt a:Prop:=code s=Yi ->QJ.entry_call s(strlit "fq12_inv")args body ls rt -> (exists dst src addr,args=[dst;src] /\eval s dst=Some(ValWord addr) /\ w2n addr+384<=scratchStart) ->YpO a s body ls.
Theorem YhO9 input ctxt initial k site caller r args ls rt ev a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->In r closed5 ->YJ site r args ->QJ.entry_call caller r args(Qf9.bodyof r)ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YfH6 ev a ->let en:=set_locals ls(dec_clock caller)in(forall p s actual body als art,reached(Qf9.bodyof r)en p s ->YJ p(strlit "fq12_inv")actual ->inverse_summary s actual body als art a) ->YpO a caller(Qf9.bodyof r)ls.
Proof.
intros Decls Visit Batch Here Entry Active Record Above Outside en Inverse.
pose proof(batch5_portable r Batch)as Name.
assert(Mark:YO3 site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];exact Name. }
destruct(YfFi input ctxt initial k site caller r args ls rt Decls Visit Batch Here Entry)as(Map&Heap&Statics).
assert(Code:code caller=Yi)by exact(proj1 Map).
assert(Room:forall p s,reached(Qf9.bodyof r)en p s ->okG scratchStart statB s)by(intros p s At;exact(proj2(Statics p s At))).
refine(YfH8 isWB caller r args _ ls rt ev a Code Name Entry Active Record Above Outside _ _ _).
- exact(actA_store isWB wreqB nalts(fun g=>memb g nSB)statB scratchStart(Qf9.bodyof r)en[] [] (proj1 Map)Yq3(N.le_refl _)Heap(YfEw r Batch)Room(okH5 _ _)(sok5 _)(YfEx)).
- exact(YfEy r scratchStart en Batch(proj1 Map)Yq3(N.le_refl _)Heap Room).
- intros b be p s f actual bd als art At Called Summary Enter.
pose proof(Yk1 isWB _ _ _ _ _ _ At)as AtSite.
pose proof(YN _ _(proj1 Map)_ _ AtSite)as Cs.
pose proof(YWD isWB(Qf9.bodyof r)en nSB pairing_helper b be p s f actual(proj1 Map) (proj1(forallb_forall _ _)pairing_helpers_checked r Batch)At Called Summary)as Checked.
unfold pairing_helper in Checked;repeat rewrite orb_true_iff in Checked.
destruct Checked as[[Standard|Init]|Invert].
+pose proof(YEF caller r args _ ls rt ev Code Name Entry Active _ _ AtSite)as Current.
destruct(YfEz r scratchStart en Batch(proj1 Map)Yq3(N.le_refl _)Heap Room b be p s f actual At Called Summary)as(ie&rs&_&Need&Fits&Same).
assert(Ordinary:forall name,In name(map strlit["bn254_init";"fq12_inv";"sha256";"ripemd160"]) ->bool_decide(f=name)=false).
{ intros name Member;apply Bool.not_true_iff_false;intro SameName.
apply bool_decide_spec in SameName;subst f;cbn[map In]in Member.
destruct Member as[<-|[<-|[<-|[<-|[]]]]];discriminate Standard. }
unfold wreqB,wreq3 in Need.
rewrite(Ordinary(strlit "bn254_init")ltac:(cbn[map In];auto)), (Ordinary(strlit "fq12_inv")ltac:(cbn[map In];auto)), (Ordinary(strlit "sha256")ltac:(cbn[map In];auto)), (Ordinary(strlit "ripemd160")ltac:(cbn[map In];auto))in Need.
exact(YfH9 s f _ bd als art ev a rs Cs Standard(entered_equivalent_operands s _ _ _ _ _ _ Enter Same)Current Record Above Outside Need Fits).
+apply bool_decide_spec in Init;subst f.
assert(ReachedInit:reached site caller p s).
{ eapply reached_trans;[|exact AtSite].
eapply reached_child;[apply reached_root|exact(call_child site caller r args _ ls rt Here Entry)]. }
intros flow out Run _.
exact(f_equal(fun m=>m a)(YfFj input ctxt initial k site caller p s actual bd als art flow out Decls Visit Mark ReachedInit Called Cs Enter Run)).
+apply bool_decide_spec in Invert;subst f.
destruct(YfEz r scratchStart en Batch(proj1 Map)Yq3(N.le_refl _)Heap Room b be p s(strlit "fq12_inv")actual At Called Summary)as(ie&rs&_&Need&Fits&Same).
destruct actual as[|dst[|src[|extra more]]];try discriminate Need.
change(Some[(csub ie dst,384)]=Some rs)in Need;injection Need as<-.
refine(Inverse p s[dst;src]bd als art AtSite Called Cs Enter _).
assert(Declaration:FLOOKUP Yi(strlit "fq12_inv")=Some([(strlit "d",One);(strlit "a",One)],(Yh guestFn_fq12_inv,One))).
{ vm_compute;reflexivity. }
destruct(YdG s(strlit "fq12_inv")[dst;src]bd als art _ _ _ 0%nat(strlit "d")dst Cs Enter Declaration eq_refl eq_refl)as(addr&_&Address&_).
exists dst,src,addr;split;[reflexivity|split;[exact Address|]].
exact(Fits(csub ie dst)384 addr(or_introl eq_refl)(Same _ _ Address)).
Qed.
End Qc1n.
Module Qc1o.
Import QbCG.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q8K Qf5 Qf9 QDd QzE QZE Q8x Qc1k Qc1l Qc1m Qc1n QbC5 QbCH Qta Qcu Qag Qap QG QJ Qaq Qaf QN QT QY Qk2 Qca QaQ QaV Qq3 SiteEm.
Open Scope N_scope.
Local Opaque evaluate.
Local Definition dispatch_cases:=closed++closed2++closed3++[b2R]++closed5++[strlit "pre_modexp"].
Local Example portable_cases_checked:forallb(fun f=>memb f dispatch_cases)YeP1=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma portable_cases f:Yqy f=true ->In f closed \/In f closed2 \/In f closed3 \/f=b2R \/In f closed5 \/f=strlit "pre_modexp".
Proof.
unfold Yqy;rewrite existsb_exists;intros(g&In&Eq).
apply bool_decide_spec in Eq;subst g.
pose proof(YsY _ _(proj1(forallb_forall _ _)portable_cases_checked f In))as Cases.
unfold dispatch_cases in Cases;repeat rewrite in_app_iff in Cases.
cbn[List.In]in Cases;intuition congruence.
Qed.
Local Example dispatch_keeps_ev:YnL(strlit "run_precompile")=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma declared_code input ctxt initial k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->code(set_clock k initial)=Yi.
Proof. intro D;change(code initial=Yi);exact(evaluate_decls_functions _ _ _ D). Qed.
Local Opaque Yi.
Theorem YhOA input ctxt initial k site caller args ls rt ev a r t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site caller ->YJ site(strlit "run_precompile")args ->QJ.entry_call caller(strlit "run_precompile")args Yia ls rt ->FLOOKUP(globals caller)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YfH6 ev a ->let en:=set_locals ls(dec_clock caller)in @modular_division_memory_frame HostMemory.HostMemory a ->evaluate(Yia,en)=(r,t) ->Yah r ->memory t a=memory caller a.
Proof.
intros Decls Visit Here Entry Active Record Above Outside en Modexp Run Flow.
pose proof(declared_code input ctxt initial k Decls)as C0.
pose proof(YN _ _ C0 _ _ Visit)as Code.
assert(Dispatch:reached QG.entry_call(set_clock k initial)Yia en).
{ exact(reached_child _ _ _ _ _ _ Visit(call_child site caller _ args _ ls rt Here Entry)). }
pose proof(YCw _ _(proj1 active_writer_table)_ _ _ _ _ _ Code Entry dispatch_keeps_ev)as Preserve.
pose proof(YfEs en t r(Yjx a(memory caller a))Code)as Frame.
refine(Frame _ Run Flow _);[|reflexivity].
intros p s f actual bd als art _ At Called Name Enter addr Eq.
change(addr=a)in Eq;subst addr.
assert(Actual:reached QG.entry_call(set_clock k initial)p s).
{ exact(reached_trans _ _ _ _ _ _ Dispatch At). }
assert(Current:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(Yaf _ _(proj1 active_writer_table)Yia en p s Code Preserve At));exact Active. }
pose proof(YN Yia en Code p s At)as Cs.
pose proof(Qca.entry_body s f actual bd als art Cs Enter)as ->.
destruct(portable_cases f Name)as[B1|[B2|[B3|[B4|[B5|Exp]]]]].
- exact(YhO6 input ctxt initial k p s f actual als art ev a Decls Actual B1 Called Enter Current Record Above Outside).
- exact(YhO8 input ctxt initial k p s f actual als art ev a Decls Actual B2 Called Enter Current Record Above Outside).
- exact(YhO5 input ctxt initial k p s f actual als art ev a Decls Actual B3 Called Enter Current Record Above Outside).
- subst f;exact(YhO7 input ctxt initial k p s actual als art ev a Decls Actual Called Enter Current Record Above Outside).
- refine(YhO9 input ctxt initial k p s f actual als art ev a Decls Actual B5 Called Enter Current Record Above Outside _).
intros q u inverse_args inv ils irt Route CallInverse Cu InverseEntry Target.
assert(InverseSite:reached QG.entry_call(set_clock k initial)q u).
{ eapply reached_trans;[|exact Route].
exact(reached_child _ _ _ _ _ _ Actual(call_child p s f actual _ als art Called Enter)). }
exact(YfGb input ctxt initial k q u inverse_args inv ils irt a Decls InverseSite CallInverse Above Cu InverseEntry Target).
- subst f;exact(YfHA input ctxt initial k p s actual als art ev a Decls Actual Called Enter Current Record Above Outside Modexp).
Qed.
End Qc1o.
Module Qc1p.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qak Qdx QbK Qaj QdI QZZ QG QJ Qaf QN QT QY Qbo Qf5 Qc1o QlX Qap Qag Qcu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition dispatch_cell_callee f:=YbTD f||bool_decide(f=strlit "run_precompile").
Example dispatch_cell_checked:Yfm(YmY YbTD)dispatch_cell_callee Yly=true.
Proof. vm_compute;reflexivity. Qed.
Import QbCG.
Theorem YhOB input ctxt initial k mid ev a r last:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)Yly mid ->FLOOKUP(globals mid)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YfH6 ev a ->evaluate(Yly,mid)=(r,last) ->YaX r ->memory last a=memory mid a.
Proof.
intros D Site Active Record Floor Outside Run Flow.
assert(C0:code(set_clock k initial)=Yi)by(change(code initial=Yi);exact(evaluate_decls_functions _ guestAst initial D)).
pose proof(YN _ _ C0 _ _ Site)as C.
set(P:=fun s:state 64 HostMemory.HostMemory=>FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\memory s a=memory mid a).
assert(Same:forall s t,Yx t=Yx s ->P s ->P t).
{ intros s t E;unfold P;rewrite(f_equal snd E:globals t=globals s),(f_equal fst E:memory t=memory s);auto. }
assert(Keep:Yez Yly mid P Yly).
{ refine(YAr _ _ P Same _ _ _ _ _ dispatch_cell_checked).
- intros p Q s rr t At H E _;apply(Same s t);[|exact H].
exact(YgH _ YbTF p Q s t rr(YN _ _ C _ _ At)E).
- intros p f args Yes Here s b ls rt rr t At H Enter Body Good.
assert(Cs:=YN _ _ C _ _ At).
apply orb_true_iff in Yes as[Read|Mut].
+destruct Enter as(vs&_&L&_);rewrite Cs in L;apply(Same s t);[|exact H].
exact(YbTF _ Read _ _ _ _ L(set_locals ls(dec_clock s))t rr Cs Body).
+apply bool_decide_spec in Mut;subst f.
assert(Fn:FLOOKUP Yi(strlit "run_precompile")=Some([(strlit "idx",One)],(Yia,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Lookup&Tick).
pose proof(Yal _ _ _ _ _ _ _ _ _ Cs Fn Lookup)as ->.
assert(Enter:QJ.entry_call s(strlit "run_precompile")args Yia ls rt)by(exists vs;auto).
split.
*pose proof(YCw _ _(proj1 active_writer_table)_ _ _ _ _ _ Cs Enter(eq_refl:YnL(strlit "run_precompile")=true))as B.
rewrite(Yao _ _(proj1 active_writer_table) (_,set_locals ls(dec_clock s))Cs B rr t Body);exact(proj1 H).
*rewrite(YhOA input ctxt initial k p s args ls rt ev a rr t D(reached_trans _ _ _ _ _ _ Site At)Here Enter(proj1 H)Record Floor Outside(Y5R a Floor)Body Good).
exact(proj2 H). }
exact(proj2(Keep mid r last(reached_root _ _)(conj Active eq_refl)Run Flow)).
Qed.
End Qc1p.
Module Qc1q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qdx QdI QG QJ Qaf QN QT QY QaV Qc1o Qap.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qam QiX QZ Qc1p.
Local Opaque guestAst.
Import QbCG.
Theorem YhOC input ctxt initial k en ev msg a r t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)prologue en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->YH ev ->scratchStart<=w2n a ->YfH6 ev a ->Yl en ev 112=panSem.Word msg ->YiP en msg ->evaluate(prologue,en)=(r,t) ->Yah r ->memory t a=memory en a.
Proof.
intros D Site Active Record Floor Outside Ptr Quiet Run Flow.
assert(C0:code(set_clock k initial)=Yi)by(change(code initial=Yi);exact(evaluate_decls_functions _ guestAst initial D)).
pose proof(YN _ _ C0 _ _ Site)as C.
assert(Good:r<>Some Error)by(intros ->;exact Flow).
destruct(Yd8k en t ev msg r C Active Ptr Quiet Good Run)as[(_&Same)|(mid&last&Prefix&Msg&Same&Dispatch&End)].
{ rewrite(f_equal fst Same:memory t=memory en);reflexivity. }
destruct(YazM en t ev msg r Active Ptr Run Good)as(Domain&_).
pose proof(Y0w en ev msg Active Domain Ptr)as Read.
set(decl:=Dec(strlit "msg")One(Ybc(strlit "ev")112)(Seq Ywq Yly):prog 64).
assert(Body:reached prologue en decl en).
{ change(reached(Seq panLang.Skip decl)en decl en);eapply reached_child;[exact(reached_root _ _)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Both:reached prologue en(Seq Ywq Yly)(YFh en msg)).
{ eapply reached_child;[exact Body|apply dec_run;[exact Read|reflexivity]]. }
assert(Actual:reached QG.entry_call(set_clock k initial)Yly mid).
{ eapply reached_trans;[exact Site|];eapply reached_child;[exact Both|exact(seq_right_run _ _ _ _ Prefix)]. }
rewrite(f_equal fst End:memory t=memory last).
assert(Ev:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord ev))by(now rewrite(f_equal snd Same:globals mid=globals en)).
rewrite(YhOB input ctxt initial k mid ev a r last D Actual Ev Record Floor Outside Dispatch).
- now rewrite(f_equal fst Same:memory mid=memory en).
- destruct r;exact Flow||contradiction.
Qed.
End Qc1q.
Module Qc1r.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QT QiZ Qlc QQ QJ QN QG.
Open Scope N_scope.
Import Qct QaG Qap Qaa Qab Qk0 QaH QY QZ Qk1 Qc1q QbCG QiX Qco Qbv.
Local Opaque evaluate Yi guestAst.
Import QdU QbD QdX.
Theorem YhOD input ctxt s0 k head last child rec ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0) (Yh guestFn_frame_start)head ->mapped head ->Ya9 head child rec ->YH child ->w2n rec+104<=w2n child ->YiP head(load_table(memory head)child 112) ->evaluate(Yh guestFn_frame_start,head)=(Some(panSem.Return ret),last) ->Yad head child ->Yad last child.
Proof.
intros D Root M(Ev&Cur&Em&Placed)Fr Gap Quiet Run Buf.
apply(YjP head last child);[exact(Yb6h(Yh guestFn_frame_start)head last _(proj1 M)eq_refl Run)| |exact Buf].
intros off Off;unfold Yn8 in Off.
pose proof(proj1(proj2 Fr))as Roof;change(w2n child+280<=2965299200)in Roof.
assert(High:w2n child<=w2n(child+n2w off)%w)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
assert(Away:Yfq child rec(child+n2w off)%w).
{ split.
- intros i I E;apply(f_equal w2n)in E;cbn[List.In]in I.
rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
- intro E;apply(f_equal w2n)in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(a:=(child+n2w off)%w)in*.
refine(proj2(Y4x head last child rec a ret M Em Ev Cur Fr Gap Away _ Run)).
intros en t r Site Frame Body Flow.
assert(Active:YF en child)by(change(YF(Yj en)child);now rewrite Frame).
set(msg:=Qbv.load_table(memory head)child 112)in*.
assert(Ptr:Yl en child 112=panSem.Word msg).
{ change(Yl(Yj en)child 112=panSem.Word msg);rewrite Frame;exact(Qco.Ybx head child 112). }
assert(Q:YiP en msg)by(change(YiP(Yj en)msg);now rewrite Frame).
refine(YhOC input ctxt s0 k en child msg a r t D(reached_trans _ _ _ _ _ _ Root Site)Active Fr _ _ Ptr Q Body Flow).
*exact(N.le_trans _ _ _(proj1 Fr)High).
*right;exists off;auto.
Qed.
End Qc1r.
Module Qc1s.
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
Import Parameters.
Import Qb8m Qc1f QNA QbnE QbU8 Qc1g QbgI QE5 QJA Qc1j Qs6 Qas QT QmC Qb1 Qan QaF Qbk QaG Qft Qzs QaE Qc1r QbGF QoL QdJ QyM QQ QaH Qbc Qac Qai Qbr QJ QaU QY QN QG Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem quiet_dispatch_buffer op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YvN start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->(op=244 \/op=250) ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->YfD bs pl rows n bo arr tx log builder msg fence first s ->Ysm msg tx s ->Yfn bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YIh t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_&Fields) (_&Marks&_)Layout.
destruct(YgxY start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf&Chain).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof Joint as Joint0;destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(YfT input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Site))as Ms.
refine(YhNz s t op Ms ltac:(tauto)Fetch Call _).
intros h y r Hit Eq Run Flow End.
assert(Kind:Yax op=guestFn_op_staticcall \/Yax op=guestFn_op_delegatecall)by(destruct Op as[->| ->];[right|left];reflexivity).
refine(YhO1 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h y(Yax op)r ev rec kb D Root(reached_trans _ _ _ _ _ _ Site Hit)U P Time Floor KeyGap Order Kind Eq Run Flow Before After Buf Arena Ms Fr Sep(proj1 X)Layout(ex_intro _ aa(ex_intro _ ak L)) (conj Ix(conj Fields Marks))_).
intros pre en mid Prefix Data Reach Args Launch Live Record LayoutPre(value&Result)ReturnFrame.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as LocalHit.
pose proof(reached_trans _ _ _ _ _ _ Root LocalHit)as GlobalHit.
destruct Live as(((Pres&Stack&_&Slot) & (_&a&b&New) & (IxPre&OrderPre&Mark) &Msg&High) &_).
pose proof(reached_trans _ _ _ _ _ _ GlobalHit Reach)as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.
pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ LocalHit Reach))as Le.
rewrite Launch in Le;cbn[snd]in Le.
pose proof(evaluate_clock _ _ _ _ Launch)as Le'.
pose proof(YwF input ctxt s0 k lower en D U P Here ltac:(lia))as Aen.
pose proof(YeG pre en ev rec(eq_sym Data)Stack)as St.
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0&_&B0&_).
assert(Dom:memaddrs en=memaddrs pre)by(rewrite D0,(proj2 Men);symmetry;exact(proj2(path_mapped _ _ _ _ M GlobalHit))).
assert(Byte:be en=be pre)by(rewrite B0;exact(reached_byte_order _ _ _ _ Reach)).
assert(Ar:child_arena en rec).
{ destruct Aen as(hp0&fp&sp& (_&Fp&Sp) &_&_&_&Fit&_).
pose proof(proj1(proj2 St))as(base&cap&top0&_&_&T&Bound&_).
rewrite Sp in T;injection T as<-.
exists fp,sp;exact(conj Fp(conj Sp(conj Fit Bound))). }
assert(Geo:Ykn ev rec[])by(split;[exact Fr|split;[exact Sep|intros word0 I0;inversion I0]]).
destruct(YhO4 input ctxt s0 k en mid ev rec[]bs pl rows n bo arr tx log builder msg fence first a b D Here(proj1(proj1 St))Aen Ar Geo(lookup_handles_data pre en _ _ _ _ _ _ _ _ _ _ _ _ IxPre(eq_sym Data)Dom Byte) (Ynt pre en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Data)Dom Byte New)Launch)as(entry&last&out&c&cr&Start&Fc&Placed&_&_&Gap&_& (Sc&_) &Body&Back&_&Quiet).
pose proof(path_mapped _ _ _ _ Men Start)as Me.
pose proof(reached_trans _ _ _ _ _ _ Here Start)as Src.
pose proof(YfaV input ctxt s0 k entry last c cr out D Src Me Sc Fc Gap(Quiet Args)Body)as NewStack.
pose proof(YhOD input ctxt s0 k entry last c cr out D Src Me Sc Fc Gap(Quiet Args)Body Placed)as NewBuf.
exists c,cr;exact(conj Fc(conj Gap(Yt5 last mid c cr Back(conj NewStack NewBuf)))).
Qed.
End Qc1s.
Module Qc1t.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qber QbEH Qs6 QT QpT QU Qap Q7k QCw QFJ QCM QbOP QQ QaC QaZ Qmx QN QaA.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Definition clear_empty:prog 64:=panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)].
Section Rejection.
Context {F:Type}(ev rec:word 64).
Local Abbreviation W:=(fun x:state 64 F=>YjK x ev rec).
Hypothesis Fr:YH ev.
Lemma YhOE(x z:state 64 F):mapped x ->W x ->evaluate(clear_empty,x)=(None,z) ->W z.
Proof.
intros Mx Q Run.
pose proof(Q)as Sx.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
unfold clear_empty in Run.
pose proof(proj1 Sx)as(Ev&Cur& (empty&Empty) &_).
assert(NR:QaA.normal_or_return(@None(result 64)))by(cbn;auto).
destruct(YbP _ _ x z None Run NR)as(vs&p&ls&sh&out&u&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(Y9C entry u ev empty out ltac:(unfold Ya;cbn[set_locals locals];vm_compute;reflexivity)Ev Empty Body)as(G&Keep)end.
refine(YfRN x(set_locals(locals x)u)ev rec Fr G D B _ Q).
intros addr Free;apply Keep;intros i In;apply Free;cbn[Ykg List.In]in*;tauto.
Qed.
Lemma YhOF(s t:state 64 F)p: (p=YAh \/p=YCZ) ->mapped s ->W s ->evaluate(p,s)=(None,t) ->W t.
Proof.
intros Kind M Q Run.
destruct cr_checks as(Ck&_&W1&W2).
destruct(proj2 cr_shape)as(S1&S2).
assert(Parts:exists q,p=Yges(Seq cr_s1 q) /\(q=cr_s2 \/q=Seq cr_s2 cr_if)).
{ destruct Kind as[->| ->];[exists cr_s2;split;[exact(proj1 funds_reject_shape)|now left]|exists(Seq cr_s2 cr_if);split;[exact(proj2 funds_reject_shape)|now right]]. }
destruct Parts as(q& -> &End).
unfold Yges in Run.
destruct(Ya5 _ _ _ _ Run)as(m1&Push&Rest).
pose proof(Ytd Yfxy s m1 ev rec 1 None Ck M Fr Q Push Logic.I)as Q1.
pose proof(YI _ _ _ _ Push M)as M1.
destruct(Yd3 _ _ _ _ _ _ Rest)as(v&u&V&Eu& ->).
set(d:=set_var(strlit "empty")v m1)in*.
destruct(Ya5 _ _ _ _ Eu)as(m2&Rc&Stores).
pose proof(YhOE d m2 M1(Yt5 m1 d ev rec eq_refl Q1)Rc)as Q2.
pose proof(YI _ _ _ _ Rc M1)as M2.
destruct(Ya5 _ _ _ _ Stores)as(m3&St1&Rest2).
rewrite S1 in St1.
pose proof(YfRO m2 m3 ev rec _ _ W1 Fr Q2 St1)as Q3.
refine(Yt5 u(YcX m1 u(strlit "empty"))ev rec eq_refl _).
destruct End as[->| ->].
- rewrite S2 in Rest2;exact(YfRO m3 u ev rec _ _ W2 Fr Q3 Rest2).
- destruct(Ya5 _ _ _ _ Rest2)as(m4&St2&IfR).
rewrite S2 in St2.
pose proof(YfRO m3 m4 ev rec _ _ W2 Fr Q3 St2)as Q4.
exact(YfRP m4 u ev rec(YI _ _ _ _ St2(YI _ _ _ _ St1 M2))Fr Q4 IfR).
Qed.
Lemma YhOG(s t:state 64 F)p ex: (p=YAh \/p=YCZ) ->mapped s ->W s ->evaluate(p,s)=(Some(Exception(strlit "EvmErr")ex),t) ->W t.
Proof.
intros Kind M Q Run.
assert(Parts:exists q,p=Seq Yfxy q/\evm_error_free(evm_safe_callee 16)q=true).
{ destruct Kind as[->| ->];[rewrite(proj1 funds_reject_shape)|rewrite(proj2 funds_reject_shape)];unfold Yges;eexists;split;[reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity]. }
destruct Parts as(q& -> &Safe).
destruct(seq_split _ _ _ _ _ Run)as[(m&Push&Rest)|(_&Push)].
- exfalso;exact(YBJ _(Yn9 16)_ Safe m t ex(proj1(YI _ _ _ _ Push M))Rest).
- exact(Ytd Yfxy s t ev rec 1 _(proj1 cr_checks)M Fr Q Push eq_refl).
Qed.
End Rejection.
End Qc1t.
Module Qc1u.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbes Qc1t Q3c QbEI Qs6 QbIF QzG QT QU Qap QGj QCw QFJ QCM QRF Qbo QQ Qbc Qac QJ Qab Qaj QN Qlk Qar QcL.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Funds.
Context(f:decl 64) (h u last t:S) (ev:word 64).
Local Abbreviation body:=(Yh f).
Context(rec:word 64).
Hypotheses(M:mapped h) (Exit:Yj t=Yj last) (Fr:YH ev) (Bu:YjK u ev rec) (Bad:~YjK t ev rec).
Lemma YhOH m r pay: (pay=cc_pay \/pay=Yvi) ->mapped u ->reached body h pay u ->evaluate(pay,u)=(None,m) ->evaluate(QGj.after_started,m)=(r,last) ->YaX r ->Ygf0 f h u t ev r.
Proof.
intros Pay Mu Site Run Tail Flow.
assert(C:exists en flag mid,reached body h Ybn en/\Yx en=Yx u/\ evaluate(Ybn,en)=(Some(panSem.Return flag),mid) /\Yj m=Yj mid/\ FLOOKUP(locals m)(strlit "started")=Some flag/\YFe u en).
{ exact(paid_run _ _ _ _ _ Pay(proj1 Mu)Site Run). }
destruct C as(en&flag&mid&Reach&En&Gen&Frame&Started&Addresses).
pose proof(Yt5 u en ev rec En Bu)as Ben.
pose proof(proj1(proj1 Ben))as A.
destruct(classic(flag=ValWord(n2w 1)))as[->|Fail].
- assert(Key:Ya m(strlit "started")(n2w 1))by exact Started.
destruct(Y2x _ _ _ Key Tail)as(value& ->).
pose proof(QGj.started_skip _ _ _ Key Tail)as ->.
exists en,mid,value;exact(conj eq_refl(conj Reach(conj A(conj En(conj Gen(conj(eq_trans Exit Frame)Addresses)))))).
- exfalso;apply Bad.
pose proof(path_mapped _ _ _ _ M Reach)as Me.
destruct(YfRR en mid ev rec flag Me Fr Ben Gen Fail)as(_&Bmid).
exact(Yt5 last t ev rec(f_equal Yx Exit) (Ytd QGj.after_started m last ev rec 1 r started_tail_checked(YI _ _ _ _ Run Mu)Fr(Yt5 mid m ev rec(f_equal Yx Frame)Bmid)Tail Flow)).
Qed.
Lemma YhOI pay ex: (pay=cc_pay \/pay=Yvi) ->mapped u ->reached body h pay u ->evaluate(pay,u)=(Some(Exception(strlit "EvmErr")ex),last) -> (forall en,reached body h Ybn en ->YZ en) ->False.
Proof.
intros Pay Mu Site Run Arena.
assert(C:exists en mid,reached body h Ybn en/\Yx en=Yx u/\ evaluate(Ybn,en)=(Some(Exception(strlit "EvmErr")ex),mid) /\Yj last=Yj mid).
{ destruct Pay as[->| ->];[exact(YfYH _ _ _ _ ex(proj1 Mu)Site Run)|exact(YfYU _ _ _ _ ex(proj1 Mu)Site Run)]. }
destruct C as(en&mid&R&En&Gen&Frame).
apply Bad;exact(Yt5 mid t ev rec(f_equal Yx(eq_trans Exit Frame)) (YfeY en mid ev rec ex(path_mapped _ _ _ _ M R)Fr(Yt5 u en ev rec En Bu)Gen)).
Qed.
Lemma buffer_suffix reject pay r: (reject=YAh \/reject=YCZ) ->(pay=cc_pay \/pay=Yvi) ->let test:=If Yy0 reject pay in falls_through test=true ->reached body h(Seq test QGj.after_started)u ->evaluate(Seq test QGj.after_started,u)=(r,last) -> ((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) -> (forall en,reached body h Ybn en ->YZ en) ->Ygf0 f h u t ev r.
Proof.
intros Reject Pay test FT Site Run Flow Arena.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as At.
assert(Fl:YaX r)by(destruct Flow as[(v& ->)|(ex& ->)];[exact Logic.I|reflexivity]).
destruct(seq_split _ _ _ _ _ Run)as[(m&Test&Tail)|(_&Test)].
- unfold test in Test,At;rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test.
destruct(eval u Yy0)as[[[w]| |]|]eqn:G;try discriminate Test.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ _ _ G))as Reach.
destruct(negb(bool_decide(w=n2w 0)))in Test,Reach.
+exfalso;apply Bad;exact(Yt5 last t ev rec(f_equal Yx Exit) (Ytd QGj.after_started m last ev rec 1 r started_tail_checked(YI _ _ _ _ Test Mu)Fr(YhOF ev rec Fr u m reject Reject Mu Bu Test)Tail Fl)).
+exact(YhOH m r pay Pay Mu Reach Test Tail Fl).
- pose proof(YiM test FT u last r Test)as Fall.
destruct Flow as[(v& ->)|(ex& ->)];[contradiction Fall|].
unfold test in Test,At;rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test.
destruct(eval u Yy0)as[[[w]| |]|]eqn:G;try discriminate Test.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ _ _ G))as Reach.
destruct(negb(bool_decide(w=n2w 0)))in Test,Reach.
+exfalso;apply Bad;exact(Yt5 last t ev rec(f_equal Yx Exit) (YhOG ev rec Fr u last reject ex Reject Mu Bu Test)).
+exfalso;exact(YhOI pay ex Pay Mu Reach Test Arena).
Qed.
End Funds.
End Qc1u.
Module Qc1v.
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
Import Qc1u Qbeq Qbes QNA QbWw Qbym Q3c Qbyt Q9A QO0 QA1 Qc1g Qdl QEF QE5 QJA Qs6 Qas QzG QT QeY Qb1 Qan Qap Qbl QaG Qft QbD QaE QaV QFJ QCM QRF Qbo QmL QaM QQ Qba Qai QJ QaU Qab Qaj QY QN QG Qaz Qlk QdZ Qar.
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
Lemma YhOJ head cell dir floor packet stop input ctxt s0 k sys lower h t op r ev rec kb:let f0:=Yax op in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->Yaj bs tx -> (op=241 \/op=242) ->Yj h=Yj s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad s ev ->YZ s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Qb1.YaE s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ykw s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YcA bs tx msg fence first s ev ->let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->w2n pl+64<=w2n bs ->w2n log<=floor ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n bo+72<=w2n fence ->G s ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo -> (forall pre u en mid val,evaluate(before_mark Yb8(Yh f0),h)=(None,pre) -> (exists target,caller_path Yb8 target u(Yh f0)h) ->Yx pre=Yx u ->r=Some(panSem.Return val) ->reached(Yh f0)h Ybn en ->YF en ev ->Yx en=Yx u ->evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Yj t=Yj mid ->YFe u en ->Live ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->G pre ->YIh mid) ->YIh t.
Proof.
intros f0 D start main Sys Hit U P Time Sponge KeyGap Order Op H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Target Layout G SP Nib OriginHead PL FL O BA FB Gs Packet Push.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact Mx).
pose proof(YcS s ev rec St)as Lo.
pose proof(YQO s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutS)as Safe.
assert(Prefix:forall pre result,evaluate(before_mark Yb8(Yh f0),h)=(result,pre) ->YaX result ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\Layout pre/\YhJ3 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre).
{ intros pre result Run Fl;exact(YhJF s bs pl rows n bo arr tx log buf address msg fence first lo head cell dir floor packet stop input ctxt s0 k sys lower h pre op result ev rec kb D Sys Hit U P Time Sponge Order KeyGap Op H Run Fl Before After Buf Arena Fr Gap St LayoutS Init Safe Seed Target SP Nib OriginHead PL FL O BA FB Gs Packet). }
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Flow]. }
destruct(Ygeq h t f0 r ev(fun _=>True)Kind Shape Exec(fun _ _=>Logic.I))as[(ex&Early&_)|(target&pre&u&last&Cut&Run&Data&Path&At&Bind&Exit&_)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP&_&L&Q).
exists ev,rec;exact(conj Fr(conj Gap(YhO0 s bs pl rows n bo arr tx log buf address msg fence first lo t ev rec LiveP))). }
destruct(Prefix pre None Run I)as(LiveP&Record&L&Q).
pose proof(YhJ6 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre Q)as Gpre.
destruct(classic(YjK t ev rec))as[Tail|No].
{ exists ev,rec;auto. }
assert(Arenas:forall en,reached(Yh f0)h Ybn en ->YZ en).
{ intros en Here.
pose proof(reached_trans _ _ _ _ _ _ Hit Here)as A.
refine(YwF input ctxt s0 k lower en D U P(reached_trans _ _ _ _ _ _ Sys A)_).
pose proof(YaP _ _ _ _ A)as T.
destruct(evaluate(Ybn,en))as[res z]eqn:E;cbn[snd]in T;pose proof(evaluate_clock _ _ _ _ E);lia. }
assert(Launch:Ygf0 f0 h u t ev r).
{ pose proof(Yt5 pre u ev rec(eq_sym Data)(YhO0 s bs pl rows n bo arr tx log buf address msg fence first lo pre ev rec LiveP))as Bu.
destruct Kind as[E|E];rewrite E in Arenas.
- rewrite E in Cut,At;destruct Y41 as(C&Sh&Ft);rewrite C in Cut;injection Cut as<-.
rewrite Sh,call_tail_shape in At,Bind.
rewrite E;exact(buffer_suffix _ h u last t ev rec Mh Exit Fr Bu No YCZ Yvi r(or_intror eq_refl)(or_intror eq_refl)Ft At Bind Shape Arenas).
- rewrite E in Cut,At;destruct cc_cut as(C&Sh&Ft);rewrite C in Cut;injection Cut as<-.
rewrite Sh,cc_tail_shape in At,Bind.
rewrite E;exact(buffer_suffix _ h u last t ev rec Mh Exit Fr Bu No YAh cc_pay r(or_introl eq_refl)(or_introl eq_refl)Ft At Bind Shape Arenas). }
destruct Launch as(en&mid&val&Eq&Reach&Act&E&Call&Back&Args).
exact(Ydcw mid t Back(Push pre u en mid val Run(ex_intro _ target Path)Data Eq Reach Act E Call Back Args LiveP Record L Gpre)).
Qed.
End Loss.
End Qc1v.
Module Qc1w.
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
Import Qbdv Q18 QHO QbgS QbgU Qbe8 QZ QT Qa4 Qb1 Qco Qc8 Qaa Qain QbQ Qap QiK Qbk QbJ QaG QbD Quk QQ Qbu Qj1 Qg5 Qxf Qqk Qac Qhb QJ Qab Qaj QjY Qlr QN QdU Qwz Qlk Qae Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhOK(s t:S) (rec:word 64):Prop:=exists entry final child cr msg out,reached Ybn s(Yh guestFn_frame_start)entry/\ evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\ Yx t=Yx final/\ YF entry child/\FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) /\ YH child/\scratchStart<=w2n cr/\w2n cr+104<=w2n child/\ Yad entry child/\ Yl entry child 112=panSem.Word msg/\Yz1 entry child cr msg.
Theorem YhOL(s t:S)ev rec tail root stack:YaC s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->mapped s ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Yqc s ev rec ->YgcU false s t ev rec ->YBm s ->YhOK s t rec.
Proof.
intros Chain Nest Ms Ga Fr0 Gap0((Ev&Old&Emp0&_) &_)Between(site&last&msg&fp' &sp' &R&Launch&Cm&Valid&S0&Fp' &Low&High&SpRec&G&Addr&Stor&Outer&Up&Older&Qt&Args&Zero&Mark&Keys&Len)Rows.
destruct Ga as(hp&fp&sp& (Hp&Fp&Sp) &Order).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in S0;injection S0 as<-.
destruct(Ygd4 Ybn s site last msg _(proj1 Ms)Cm R Launch)as(en&opened&frame&ready&endcall&rv&LocalOpen&M&K&Data&Open&After&AF&Scalars&Resumed&Last&Slots).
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
destruct(YV4 en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybx en msg 120)CodeRoom Open Post)as(cc&cr& [= <-] &Act&Cur&Bottom&Gap&_&_).
assert(Mr:mapped ready)by(change(mapped(Yj ready));rewrite AF;exact Mo).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Room2:w2n cr+104<dimword 64)by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
destruct(Ygd5 Ybn s ready endcall cr rv After Mr CurR Scalars Resumed)as(entry&final&out&LocalStart&Men&Ge&Saved&OffArg&Sz&Marks&Keep&Body&Fin).
assert(Gentry:globals entry=globals opened)by(rewrite Ge;exact(f_equal globals AF)).
destruct(Y5o en opened ev rec(n2w 1)msg _(proj1 Me)Ee Prev K M Open)as(c&r& [= <-] &_&Cr& (Parent&OldRec&Tag&_)).
rewrite Cur in Cr;injection Cr as<-.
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
{ intros a H;rewrite(Keep a),(f_equal memory AF:memory ready=memory opened),(Heap a H),(f_equal fst Data:memory en=memory site);[exact(Older a H)|].
intros(i&I& ->);rewrite Yq in H by lia;lia. }
pose proof(Ygd6 en opened entry s msg(proj1 Me)Gen Gentry _ Open)as Registered.
assert(Q:Yz1 entry child cr msg).
{
- split.
+apply NNPP;intro Miss.
refine(Ygip s entry site msg hp _ _(fun i I=>Fields i ltac:(lia))Args Miss Rows).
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
destruct(YbVf en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybx en msg 120)CodeRoom Open)as(ch&cr0&base& [= <-] &_&C0& (fp0&sp0&F0&S0&Ord0&Limit0) &_).
rewrite Cur in C0;injection C0 as<-.
rewrite Gentry;exists fp0,sp0;auto. }
destruct(YdZq en opened ev(n2w 1)msg _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Ee Cont K M Open)as(c&_&Ec&_&B).
rewrite Act in Ec;injection Ec as<-.
exists entry,final,child,cr,msg,out.
refine(conj LocalStart(conj Body(conj Final(conj Ev'(conj Cur'(conj Fr(conj Bottom(conj Gap(conj _(conj Ptr Q)))))))))).
refine(YjP opened entry child _ _ B).
- now rewrite Gentry.
- intros i I;unfold Yl;apply Above.
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
unfold Yn8 in I;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YhOM(pre en mid:S)ev rec tail root stack:mapped en ->YZ en ->Yx en=Yx pre ->YH ev ->w2n rec+104<=w2n ev ->YaE pre ev rec ->YaC pre ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Yqc pre ev rec ->YBm en ->evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->YhOK en mid rec.
Proof.
intros M Arena Data Fr Sep Stack Chain Nest Log Rows Gen.
pose proof(YeG pre en ev rec Data Stack)as St.
assert(L:Yqc en ev rec).
{ unfold Yqc,Yl;rewrite(f_equal fst Data:memory en=memory pre);exact Log. }
assert(C:YaC en ev rec tail).
{ exact(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St))) (Yhj pre en ev rec _(f_equal fst Data) (proj2(proj2 Chain))))). }
exact(YhOL en mid ev rec tail root stack C Nest M Arena Fr Sep St L(YgcV false en mid ev rec(proj1 M)Arena Fr Sep St L Logic.I Gen)Rows).
Qed.
End Qc1w.
Module Qc1x.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbtv QbgU QZ QT QdX Qaa QbQ Qk0 Qap QaG QbD QQ Qac Qai QJ QN QG QdU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YhON input ctxt s0 k lower s t ev rec ret msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start(Yh guestFn_frame_start)s ->empty_word s ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Yl s ev 112=panSem.Word msg ->Yz1 s ev rec msg ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Yad s ev ->YF t ev/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\Yad t ev.
Proof.
intros D start M Rs Empty Act Cur Fr Gap Rlow Ptr Mode U Pairs Time Run B.
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
destruct(YhA1 input ctxt s0 k lower s t ev rec ret msg D M Rs Empty Act Cur Fr Gap Rlow Ptr Mode U Pairs Time Run)as(A&C&_&Keep).
refine(conj A(conj C(YjP s t ev(Yb6h(Yh guestFn_frame_start)s t _(proj1 Ms)eq_refl Run)_ B))).
intros off Off;unfold Yn8 in Off.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(High:w2n ev<=w2n(ev+n2w off)%w)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
assert(Away:Yfq ev rec(ev+n2w off)%w).
{ split.
- intros i I E;apply(f_equal w2n)in E;cbn[List.In]in I.
rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
- intro E;apply(f_equal w2n)in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(Keep(ev+n2w off)%w ltac:(lia) (or_intror High) (or_intror(ex_intro _ off(conj Off eq_refl)))Away).
Qed.
End Qc1x.
