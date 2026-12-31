From Candidate Require Import ProofBatch0040 ProofBatch0006 ProofBatch0002 ProofBatch0057 ProofBatch0054 ProofBatch0000 ProofBatch0047 ProofBatch0011 ProofBatch0062 ProofBatch0044 ProofBatch0056 ProofBatch0055 ProofBatch0068 ProofBatch0076 ProofBatch0128 ProofBatch0126 ProofBatch0070 ProofBatch0036 ProofBatch0021 ProofBatch0007 ProofBatch0039 ProofBatch0012 ProofBatch0020 ProofBatch0034 ProofBatch0001 ProofBatch0024 ProofBatch0023 ProofBatch0134 ProofBatch0013 ProofBatch0026 ProofBatch0045 ProofBatch0041 ProofBatch0014 ProofBatch0132 ProofBatch0072 ProofBatch0124 ProofBatch0053 ProofBatch0069 ProofBatch0042 ProofBatch0104 ProofBatch0061 ProofBatch0090 ProofBatch0029 ProofBatch0058 ProofBatch0025 ProofBatch0043 ProofBatch0051 ProofBatch0046 ProofBatch0003 ProofBatch0063 ProofBatch0118 ProofBatch0119 ProofBatch0067 ProofBatch0114 ProofBatch0125 ProofBatch0079 ProofBatch0074 ProofBatch0078 ProofBatch0022 ProofBatch0035 ProofBatch0133 ProofBatch0087 ProofBatch0129 ProofBatch0113 ProofBatch0077 ProofBatch0095 ProofBatch0085 ProofBatch0073 ProofBatch0105 ProofBatch0115 ProofBatch0103 ProofBatch0038 ProofBatch0032 ProofBatch0120 ProofBatch0019 ProofBatch0080 ProofBatch0071 ProofBatch0127 ProofBatch0004 ProofBatch0131 ProofBatch0083 ProofBatch0094 ProofBatch0092 ProofBatch0082 ProofBatch0084 ProofBatch0052 ProofBatch0093 ProofBatch0123 ProofBatch0091 ProofBatch0122 ProofBatch0121 ProofBatch0066 ProofBatch0081 ProofBatch0100 ProofBatch0086 ProofBatch0096 ProofBatch0075 ProofBatch0065 ProofBatch0059 ProofBatch0028 ProofBatch0097 ProofBatch0010 ProofBatch0088 ProofBatch0060 ProofBatch0112 ProofBatch0111 ProofBatch0037 ProofBatch0018 ProofBatch0089 ProofBatch0130 ProofBatch0064 ProofBatch0116 ProofBatch0005 ProofBatch0117 ProofBatch0101.
From Galette.cakeml.pancake Require panLang.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From InitE Require Parameters.
Module QciH.
Import panLang.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qbl QZ Qaa Qcy Qdl QN Qau QaT Qae Qa8 QdJ QbC Qa0 Qfk QcN QcA Qco.
Open Scope N_scope.
Import lemmas.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Import SourceSemantics Parameters.
Local Opaque evaluate Yi.
Lemma YirX {F}(s t:state 64 F)bs tx msg fence first owns:YaW s bs tx msg fence first owns ->YaW t bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a<scratchStart ->w2n a+8<=w2n msg \/w2n msg+176<=w2n a ->memory t a=memory s a) ->Yaw s ->Yaw t.
Proof.
intros(hp&old&fresh&warm&H&Al&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds) (_&_&_&_&_&_&_&_&_&_&_&_&BG&TG&_)Area Same Dom Byte Keep Links b u B U.
change(w2n hp<=scratchStart)in Max.
assert(Stop:Yn t hp)by(unfold Yn;now rewrite Same).
pose proof H as Ptr;unfold Yn in Ptr.
rewrite BG in B;injection B as<-;rewrite TG in U;injection U as<-.
destruct(Links bs tx Bs Ts)as(Order&Fields&hb&q&Pb&Sb&Rb&Wb).
assert(Row:forall base spec r, (base=tx/\List.In spec tx_rows \/base=bs/\spec=YaJ) ->Yl s base(record_offset spec)=Word(Yq r) ->YaR s hp r ->YaR t hp r).
{ intros base spec r Kind Slot Tr.
assert(Member:exists item,List.In item(old++fresh) /\ Yl s base(record_offset spec)=Word(Yq item)).
{ destruct Kind as[[->I]|[-> ->]].
- destruct(Ybq s tx _ _ spec Tx I)as(pre&item&post&Eq& (_&Sl) &_).
exists item;split;[apply in_or_app;right;rewrite Eq;apply in_elt|exact Sl].
- assert(I:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybq s bs _ _ _ Block I)as(pre&item&post&Eq& (_&Sl) &_).
exists item;split;[apply in_or_app;left;rewrite Eq;apply in_elt|exact Sl]. }
destruct Member as(item&I&Cell).
destruct(proj1 Gr item(in_or_app _ _ _(or_introl I)))as(Ready&Apart).
assert(Eq:item=r)by(apply(Ya9 s hp hp item r(YaQ s hp item Ready)(proj1 Tr));congruence).
subst item;apply(YeU s t hp r Tr Dom Byte).
intros x len a Seg(Lo&Hi).
destruct Ready as(Base&Width&Stride&Contents).
pose proof(YhM _ _ _ _ _ _ Contents Base Stride x len Seg)as(_&_&Cap).
destruct(Apart fence(w2n first-w2n fence)x len Area Seg);apply Keep;lia. }
assert(Cells:forall spec,List.In spec tx_rows ->Yl t tx(record_offset spec)=Yl s tx(record_offset spec)).
{ intros spec I;pose proof(transaction_field_fits spec I).
unfold Yl;apply Keep;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
split;[exact(Yih s t tx Order Cells)|split].
- intros spec I;destruct(Fields spec I)as(hr&r&Pr&Sr&Tr).
unfold Yn in Pr;rewrite Ptr in Pr;injection Pr as<-.
exists hp,r;split;[exact Stop|split;[now rewrite Cells|exact(Row tx spec r(or_introl(conj eq_refl I))Sr Tr)]].
- unfold Yn in Pb;rewrite Ptr in Pb;injection Pb as<-.
exists hp,q;split;[exact Stop|split].
+destruct Sb as(D&Val);split;[now rewrite Dom|unfold Yl;rewrite Keep;[exact Val| |]].
all:rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
+exact(conj(Row bs YaJ q(or_intror(conj eq_refl eq_refl))(proj2 Sb)Rb)Wb).
Qed.
End QciH.
Module QciI.
Import Q58 Qc0 QcTT Qaa Qbi QcA Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaC Qas Qavo QZ Qca Qa2 QacK Q2s Qace Qaa Qao QQ Qai QhA Qaf QacC QJ QciH Qdl QN QG Qco Qvz.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section DispatchCatalog.
Context {F} (en:state 64 F) (child msg bs pl rows n bo arr tx log buf cell directory:word 64) (floor:N) (fence first:word 64).
Context(owns:word 64->N->Prop).
Hypothesis Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis M:mapped en.
Hypothesis Ev:FLOOKUP(globals en)(strlit "ev")=Some(ValWord child).
Hypothesis Cells:Yd9 child.
Hypothesis Fr:YH child.
Hypothesis Link:Yl en child 112=Word msg.
Local Lemma YirY(s t:state 64 F)p res depth:call_global_check(strlit "heap_ptr")(preserves_key(strlit "heap_ptr")depth)p=true ->reached YaM en p s ->YaW s bs tx msg fence first owns ->YaW t bs tx msg fence first owns ->evaluate(p,s)=(res,t) -> (forall a,w2n a<scratchStart ->(forall i,i<=168 ->a<>(msg+n2w i)%w) -> (forall i,i<=192 ->a<>(child+n2w i)%w) ->memory t a=memory s a) ->Yaw s ->Yaw t/\account_snapshot s t bs tx/\YLa s t tx.
Proof.
intros Check At G New Run Keep.
pose proof G as(hp&old&fresh&warm&Ptr&A&Hi&_&_&_&MsgEnd&End&_).
pose proof(YbN(strlit "heap_ptr")_(YbK(strlit "heap_ptr")depth)p Check s t _(YJ _ _(proj1 M)_ _ At)Run)as EqHeap.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
intro Links.
assert(OutsideWords:forall a,w2n a<scratchStart ->w2n a+8<=w2n msg \/w2n msg+176<=w2n a ->memory t a=memory s a).
{ intros a Old Outside.
apply Keep;[exact Old| |].
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by(pose proof(w2n_lt hp);lia);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia.
}
split.
- exact(YirX s t bs tx msg fence first owns G New(Cover _ _(or_intror(conj eq_refl eq_refl)))EqHeap Domain Byte OutsideWords Links).
- split.
2:{ intros b len x L Size Fit Cell.
pose proof G as(h&os&fs&ws&_&_&Max&BT&TF&FM&MF&FH&_).
change(w2n h<=scratchStart)in Max;unfold YC in Cell;apply OutsideWords;lia. }
pose proof G as(h&os&fs&ws&_&_&Max&BT&TF&FM&MF&FH&_&_&Bl&_&_&Gr&_).
change(w2n h<=scratchStart)in Max.
refine(Y5R s t bs tx h os Domain Byte Bl _ _).
+intros i J;unfold Yl;apply OutsideWords;rewrite Yo by(pose proof(w2n_lt tx);lia);lia.
+intros r I;assert(A0:List.In r((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;auto).
destruct(proj1 Gr r A0)as(R&Away).
pose proof(YaQ s h r R)as Ready.
split;[exact Ready|].
intros b len x Seg Cell.
destruct Ready as(Base&_&Str&Rep).
destruct(YcI s h _ _ _ _ Rep Base Str b len Seg)as(_&_&End0).
destruct(Away fence(w2n first-w2n fence)b len(Cover _ _(or_intror(conj eq_refl eq_refl)))Seg);unfold YC in Cell;apply OutsideWords;lia.
Qed.
Theorem YirZ(s t:state 64 F):reached YaM en Ypd s ->YaW s bs tx msg fence first owns ->YgD s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(Ypd,s)=(None,t) ->Yaw s ->YaW t bs tx msg fence first owns/\ YgD t bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\Yaw t/\account_snapshot s t bs tx/\YLa s t tx.
Proof.
intros At G Bound Run Links.
destruct(YeEg en child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns Cover M Ev Cells Fr Link s t At G Bound Run)as(New&C).
split;[exact New|split;[exact C|]].
refine(YirY s t Ypd _ 0 ltac:(vm_compute;reflexivity)At G New Run _ Links).
intros a Below Outside Above;refine(delegated_result_away en child msg a(memory s a)M Ev Cells Link _ Above s _ t At eq_refl Run Logic.I).
intros i[<-|[<-|[<-|[<-|[]]]]];apply Outside;lia.
Qed.
Theorem Yira(start s t:state 64 F)lower rv:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YaM en ->reached YaM en Yf1 s ->YaW s bs tx msg fence first owns ->YgD s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(Yf1,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yaw s ->YaW t bs tx msg fence first owns/\ YgD t bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\Yaw t/\account_snapshot s t bs tx/\YLa s t tx.
Proof.
intros Mapped Base Un Saved AtDispatch At G Bound Run Time Links.
destruct(YeEh en child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns Cover M Ev Cells Fr Link start s t lower rv Mapped Base Un Saved AtDispatch At G Bound Run Time)as(New&C).
split;[exact New|split;[exact C|]].
refine(YirY s t Yf1 _ 6 ltac:(vm_compute;reflexivity)At G New Run _ Links).
intros a Low Outside _.
exact(YT7 start en s t lower child msg rv a Mapped Base Un Saved AtDispatch Ev Cells Fr Link At Low(Outside 112 ltac:(lia)) (Outside 120 ltac:(lia))Run Time).
Qed.
End DispatchCatalog.
End QciI.
Module QciJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qcq QaC QfJ Qcb Qas QZ QT Qca Qmm QU Q2s Qaw QbU Qan Qao Qah QaL QQ Qa9 Qac Qai Qbm Qlh QhA Q7e QJ QaV Qab QciG QciD QciI Qdl QY QN QG Qay Qavh Qco Qvz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem history_suffix_links input ctxt s0 k out sys dispatch ended post resumed lower rv child msg bs pl rows n bo arr tx log buf cell directory floor fence first base:w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n bs<=floor ->w2n YG<=w2n bs ->Yal bs tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body sys ->reached body sys YaM dispatch ->reached YaM dispatch Yxo post ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(body,sys))) ->lower<=clock ended ->YH child ->FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) ->Yl dispatch child 112=Word msg ->evaluate(YaM,dispatch)=(Some(panSem.Return rv),ended) ->Yj ended=Yj resumed -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->Ya post(strlit "msg")msg ->Ydu post child msg ->Ya3 post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YgD post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Yao post msg 152 first ->YaW post bs tx msg fence first base ->Yaw post ->evaluate(Yxo,post)=(YdN false rv,resumed) ->Yaw ended/\target_step sys post ended bs tx arr.
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active Post U P SysTime Time Fr Ev Link Run Return CoverBase Name Handle Group BoundPost First TablesPost Live TailPost.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Sys Active))as Dispatch.
pose proof(path_mapped _ _ _ _ M Dispatch)as Md.
assert(Cells:Yd9 child).
{ apply Ylv;rewrite<-(proj2 Md);apply(Ycn dispatch child _ Md Fr);[lia|reflexivity|lia|reflexivity]. }
destruct(YirW post resumed rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor base CoverBase(path_mapped _ _ _ _ Md Post)Name Fr Handle Group BoundPost First TablesPost Live TailPost)as(gate&last&Gate&Exit&Guard&Cases).
pose proof(reached_trans _ _ _ _ _ _ Post Gate)as AtGate.
assert(LastTime:lower<=clock last).
{ pose proof(YaP _ _ _ _ AtGate)as Cl;rewrite Run,Guard in Cl;cbn[snd]in Cl;lia. }
assert(BsLow:88<=w2n bs)by(change(2701132496<=w2n bs)in Front;lia).
assert(Observe:forall s,reached YaM dispatch Yf1 s ->YaW s bs tx msg fence first base ->YgD s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(Yf1,s)=(Some(panSem.Return rv),last) ->Yaw s ->target_step sys post s bs tx arr ->Yaw ended/\target_step sys post ended bs tx arr).
{ intros s At Tables Catalog Final Links Snap.
destruct(Yira dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first base CoverBase Md Ev Cells Fr Link start s last lower rv M Base U P Dispatch At Tables Catalog Final LastTime Links)as(_&_&Kept&Step&Saved).
split;[|exact(target_step_frame sys post last ended bs tx arr(eq_trans Return Exit)(target_step_trans sys post s last bs tx arr Snap(target_step_earlier sys s last bs tx arr BsLow Step Saved)))].
exact(Ycc last ended(eq_trans Return Exit)Kept). }
destruct Cases as[((At&Eval) &WarmGate&Catalog&L&SkipSnap&SkipKeep)| (end_arm&key&stop&warmed&fin&Warmed&WarmRun&ArmFrame&Address&Al&Low&Room&WarmTables&Before&Good&WarmSnap&WarmKeep&AfterArm&Eval)].
- exact(Observe gate(reached_trans _ _ _ _ _ _ AtGate At)WarmGate Catalog Eval L(target_step_earlier sys post gate bs tx arr BsLow SkipSnap SkipKeep)).
- pose proof(reached_trans _ _ _ _ _ _ AtGate Warmed)as AtWarm.
assert(FinTime:lower<=clock fin).
{ pose proof(YaP _ _ _ _ AtWarm)as Cl;rewrite Run,WarmRun in Cl;cbn[snd]in Cl;lia. }
destruct(history_delegated_links input ctxt s0 k out sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log buf cell directory floor msg fence first base Cell Buf KeyEarly ArrEnd Bound Front Order D Out Sys Active AtWarm U P SysTime FinTime CoverBase(conj WarmTables Before)Address Al Room Low Good WarmRun)as(done_&tail&At&Tail&TailFrame&_& (Tables&Code) &Links&ExtSnap).
pose proof(reached_trans _ _ _ _ _ _ AtWarm At)as AtTail.
set(owns:=Yaj base key stop)in*.
assert(Cover:forall b len,base b len ->owns b len)by(intros;now left).
destruct(YirZ dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns(fun b len Own=>or_introl(CoverBase b len Own))Md Ev Cells Fr Link done_ tail AtTail Tables Code Tail Links)as(AfterTables&AfterCatalog&Held&ResultSnap&ResultKeep).
pose proof(eq_trans ArmFrame TailFrame)as Frame.
assert(EndSnap:target_step sys post end_arm bs tx arr).
{ exact(target_step_frame sys post tail end_arm bs tx arr Frame(target_step_trans sys post warmed tail bs tx arr(target_step_earlier sys post warmed bs tx arr BsLow WarmSnap WarmKeep) (target_step_trans sys warmed done_ tail bs tx arr ExtSnap(target_step_earlier sys done_ tail bs tx arr BsLow ResultSnap ResultKeep)))). }
apply(Observe end_arm(reached_trans _ _ _ _ _ _ AtGate AfterArm));[| |exact Eval|exact(Ycc tail end_arm Frame Held)|exact EndSnap].
+change(YaW(Yj end_arm)bs tx msg fence first base);rewrite Frame.
exact(YB7 tail bs tx msg fence first owns base Cover AfterTables).
+exact(YBr tail end_arm bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame AfterCatalog).
Qed.
End QciJ.
Module QciK.
Import QciD Qci4 QciA Qc0 QciB.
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
Import QaC QfJ Qcw Qcb QDm Qas QZ QT Qag Qmm QU QZU Qod QEB Qck Q7l Qan Qaa Qao Qow Qah QaL QQ Qacc Qa9 QcY QxO Qac Qai Qbm Qlh QhA QJ QaV Qab QciA QciJ Qdl QY QN Qat QkG QG Qay Qavh Qavg QbC Qba Qco Qvz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation ext:= (Yh guestFn_ext_code_of).
Theorem history_dispatch_links input ctxt s0 k out sys s t rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out YaM s ->reached Yas out(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaM s ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yl s child 112=Word msg ->Ygt s msg bs ->Ydu s child msg ->YgG s(child+n2w 168)%w ->Yal bs tx ->w2n bs<=floor ->w2n YG<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaW s bs tx msg fence first owns ->YgD s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Yao s msg 152 first ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(YaM,s)=(YdN false rv,t) ->lower<=clock t -> (forall ptr,Yl s msg 24=Word ptr ->aligned 3 ptr/\w2n YG<=w2n ptr/\ forall nib,FLOOKUP(globals s)YaG=Some(ValWord nib) ->w2n nib+64<=w2n ptr) ->Yaw s ->Yaw t/\target_step sys s t bs tx arr.
Proof.
intros D start Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Time Geometry Live.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Ms.
assert(Slot:Yao s child 112 msg)by(split;[apply(Ycn s child 112 Ms Fr);[lia|reflexivity]|exact Link]).
destruct(YFp false _ _ s t child msg rv(reached_root _ _) (proj1 Ms)Ev Slot(YFW s msg bs Inputs)Run)as(call&end_&target&Here&Same&Key&Match&Msg&Exit&R).
pose proof Inputs as(ptr&Lo&Hi&Word&_);rewrite Word in Match;injection Match as<-.
pose proof(path_mapped _ _ _ _ Ms Here)as Mc.
assert(Fn:FLOOKUP(code call)(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))by(rewrite(proj1 Mc);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")]Yxo,call)=(YdN false rv,end_))in R.
destruct(YFX false YaM s call end_ _ _ _ _ _ _ _ ptr rv(proj1 Mc) (Yis(strlit "ext_code_of")eq_refl)Here Fn Key R)as(ent&ef&val&post&last&Visit&Addr&En&Call&Next&Tail&Frame&End&Code&Names).
assert(Cut:lower<=clock ef).
{ pose proof(YaP _ _ _ _ Visit)as H;rewrite Run,Call in H;cbn[snd]in H;lia. }
assert(Message:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Msg|discriminate]).
assert(Operand:YaW ent bs tx msg fence first owns).
{ change(YaW(Yj ent)bs tx msg fence first owns);rewrite En,Same;exact Warm. }
pose proof Warm as(hp&old&fresh&warm&_&_&_&BsFit&_).
assert(Before:YgD ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
{ exact(YBr s ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence) (eq_trans En Same)C). }
destruct(Geometry ptr Word)as(Al&Sp&Low).
destruct(YFA input ctxt s0 k out YaM s D Out Site)as(owner&nib&B&Nib&Above).
assert(NibE:FLOOKUP(globals ent)YaG=Some(ValWord nib)).
{ change(FLOOKUP(globals(Yj ent))YaG=Some(ValWord nib));rewrite En,Same;exact Nib. }
pose proof(YirR input ctxt s0 k out ent ef ptr lower val bs pl rows n bo arr tx log buf cell directory floor nib D Out(reached_trans _ _ _ _ _ _ Site Visit) (Ypg ent bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Operand) (YTz _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before)Base NibE(Low nib Nib)Sp CellFit BufFit KeyEarly ArrEnd Al Lo Hi Addr U P(Ycc s ent(eq_trans En Same)Live)Call Cut)as Held.
pose proof(YirT input ctxt s0 k out ent ef ptr lower val bs pl rows n bo arr tx log buf cell directory floor nib D Out(reached_trans _ _ _ _ _ _ Site Visit) (Ypg ent bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Operand) (YTz _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before)Base NibE(Low nib Nib)Sp CellFit BufFit KeyEarly ArrEnd Al Lo Hi Addr U P(Ycc s ent(eq_trans En Same)Live)Call Cut)as ReadSnap.
assert(Query:forall a,YcM ptr 20 a ->exists b len,owns b len/\YC b len a).
{ intros a A;destruct(Yyv bs pl rows n log bo arr(BuilderKeyBuffer buf)tx ptr 20 ltac:(unfold sourceBase in Lo;lia)ltac:(lia)ltac:(pose proof(w2n_lt tx);lia)a A)as(b&len&Region&W).
exists b,len;exact(conj(Cover b len(or_introl Region))W). }
assert(CopyFit:w2n ptr+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(YeEW input ctxt s0 k out sys s ent ef ptr lower val bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime(conj Operand Before)Base Front(conj CopyFit Query)Addr U P Call Cut)as((WarmEnd&Catalog) &Keep).
assert(FinalTables:YaW post bs tx msg fence first owns).
{ change(YaW(Yj post)bs tx msg fence first owns);now rewrite Frame. }
enough(Suffix:Yaw t/\target_step sys post t bs tx arr).
{ split;[exact(proj1 Suffix)|].
refine(target_step_trans sys s post t bs tx arr _(proj2 Suffix)).
refine(target_step_frame sys s ef post bs tx arr Frame _).
split.
- exact(Ycg s ent ef bs tx(Yd5 s s ent bs tx(eq_trans En Same)(Yjh s bs tx))ReadSnap).
- intros Seed q Clear b len x Seg Cell.
pose proof Operand as(_&_&_&_&_&_&_&_&_&_&_&_&BsE&TsE&_).
pose proof(target_ext_code sys q input ctxt s0 k out ent ef ptr lower val bs pl rows n bo arr tx log buf cell directory floor nib D Out(reached_trans _ _ _ _ _ _ Site Visit) (YirP ent bs pl rows n bo arr tx log buf ptr(Ypg ent bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Operand)Lo Hi) (YTz _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before)Base NibE ltac:(pose proof(Low nib Nib);lia)Front(Low nib Nib)Sp CellFit BufFit KeyEarly ArrEnd Al ltac:(pose proof(w2n_lt bs);lia)Addr U P Clear(Yd5 sys s ent bs tx(eq_trans En Same)Seed) (proj1(Ycc s ent(eq_trans En Same)Live bs tx BsE TsE))Call Cut b len x Seg Cell)as Hold.
rewrite Hold;change(memory(Yj ent)x=memory s x);now rewrite En,Same. }
refine(history_suffix_links input ctxt s0 k out sys s t post last lower rv child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns CellFit BufFit KeyEarly ArrEnd Base Front Order D Out Sys Dispatch Next U P SystemTime Time Fr Ev Link Run ltac:(now rewrite Exit)Cover Message _(Ypg post bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover FinalTables) (YBr ef post bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame Catalog)_ FinalTables(Ycc ef post Frame Held)Tail).
all:assert(Observed:forall a,Yll s msg a ->memory post a=memory s a)by(intros a A;change(memory(Yj post)a=memory s a);rewrite Frame;change(memory ef a=memory s a);rewrite(Keep a A);change(memory(Yj ent)a=memory s a);now rewrite En,Same).
2:{ destruct First as[Domain Value];split.
- now rewrite(YbJ _ _ _ _ Next).
- unfold Yl in*;rewrite Observed;[exact Value|left;unfold YC].
pose proof Warm as(h&os&fs&ws&_&_&_&_&_&_&Room&_).
rewrite Yo by(pose proof(w2n_lt first);lia);lia. }
destruct Handle as(tab&_&WarmChild&WarmMessage).
exists tab;split.
+rewrite(proj2(Yai _ _(proj1 active_writer_table)_ s _ _(proj1 Ms)dispatch_keeps_ev Next));exact Ev.
+split;unfold Yl in*;rewrite Observed;try assumption.
*right;split;[|exact SlotOrder].
destruct(YtQ child Fr)as(High&FrameLow);change scratchEnd with 2965299200 in High.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
*left;unfold YC.
pose proof Warm as(h&os&fs&ws&_&_&_&_&_&_&Room&_).
rewrite Yo by(pose proof(w2n_lt first);lia);lia.
Qed.
End QciK.
Module QciL.
Import QciD Qc0 QoL Qau.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qas QZ QT Qow QciF QaH QJ QawR Qab Qci0 Qfv QN Qaw4 Qchz.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Lemma unchanged_account_snapshot {F}(x y:state 64 F)bs tx:memory y=memory x ->memaddrs y=memaddrs x ->be y=be x ->account_snapshot x y bs tx.
Proof.
intros Mem D B;split.
- intros spec I z h br R Name Keep;split;[unfold Yl in*;now rewrite Mem|].
intros b len a Seg Cell;rewrite Mem;exact(Keep b len a Seg Cell).
- intros X Prev hp r(Base&Width&Wide&Live)Slot b len Seg Early.
refine(Prev hp r(conj Base(conj Width(conj Wide _)))_ b len Seg Early).
+refine(Yma y x hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)Width eq_refl(eq_sym D)(eq_sym B)_).
intros;now rewrite Mem.
+unfold Yl in*;now rewrite Mem in Slot.
Qed.
End QciL.
Module QciM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb0 QZ QU QaM QcU QaH Q6c Qai QfA QbL Qaf QdR QJ Qbu QCQ Qfn Qfv QY QN QG QPp Qak Qj2.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import Parameters SourceSemantics.
Lemma Yirb input ctxt s0 k lower s t frame msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->reached QG.entry_call start Yco s ->Ya s(strlit "msg")msg ->w2n msg+176<=scratchStart ->evaluate(Yco,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->exists after last,reached Yco s YaA after/\evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) /\ ((forall i,i=152 \/i=160 ->exists tab,Yl s msg i=Word tab/\w2n tab+88<=scratchStart) ->Ybh after frame msg).
Proof.
intros D start Prior Saved Site Msg Sized Run Time;rename frame into child.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Yhc _ _ _ _ process_open_site _ _ _ _ _(reached_root Yco s)Run)as(b&z&Path&At&_&E).
destruct(Ysl _ _ _ _ _ Path _ _ E)as(post&Same&Data);rewrite Run in Same;injection Same as<-.
destruct(Yff _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&sh&v&mid&last&A&L&Reach&Body&TailSite&Exec&ReturnFrame&ReturnClock).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Root;pose proof(YJ _ _ C _ _ Root)as Cb;pose proof(Yak _ _ _ _ _ _ _ _ _ Cb YbqP L)as ->.
destruct(YfD v(YpG _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body))as(rv& ->).
lazymatch type of Exec with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Ptr:Ya after(strlit "child")rv)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YbQl 12(strlit "child")_(proj2 child_return_checks)after last _ rv Ptr Exec)as Value;injection Value as<-.
assert(Tick:clock b<>0)by(pose proof(Y0v _ _ _ _ _ _ _ _ E);lia).
assert(Enter:QJ.entry_call b(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]YfN ls sh)by(exists vs;auto).
pose proof(evaluate_clock _ _ _ _ Exec)as Tm.
pose proof(YCu _ _ _ _ TailSite)as Clock;rewrite Run,Exec in Clock;cbn[snd]in Clock;assert(Tl:lower<=clock last)by lia.
destruct(Yd24 s b msg Path Msg)as(Bm&Mem).
exists after,last;split;[exact TailSite|split;[exact Exec|]].
intros Handles.
destruct(Handles 152(or_introl eq_refl))as(tab&Addr&FitTab).
assert(Tabs:forall i,i=152 \/i=160 ->w2n(Y8(memory b)msg i)+32<=scratchStart).
{ intros i I;destruct(Handles i I)as(q&Slot&Fit);unfold Y8;rewrite Mem;unfold Yl in Slot;rewrite Slot;change(w2n q+32<=scratchStart);lia. }
assert(Slot:Yl b msg 152=Word tab)by(unfold Yl;rewrite Mem;exact Addr).
destruct(YdDP input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm))msg tab Sized Bm Slot Tabs)as((tb&_&H168&H152) &L176&_).
split;[|exact L176].
unfold Y8;unfold Yl in H168,H152;change(memory after)with(memory mid);rewrite H168,H152;reflexivity.
Qed.
End QciM.
Module QciN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC Qcw QcX QDm QZ QT Qag Qca Qmm QU QacN Qack QacK QZU Q6h Q2s Qod Qaic QEB Qaw QbU Qace Qck QacH Q7l Qacj Qan Qaa Qao Qah QaL QQ QUK QQl Qa9 Qac Qai Qbm Qlh QhA Qaf QJ QaV Qab QMu QY QN Qat QkG QG QND Qae QbC Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import alignment.
Theorem Yirc input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaM en ->reached YaM en YfL gate ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yd9 child ->YH child ->Yl en child 112=Word msg ->Yc8 gate bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs -> (j=168 \/j=176) ->YgG en(child+n2w j)%w ->Ydu gate child msg ->evaluate(YfL,gate)=(Some(panSem.Return rv),ended) -> (Yl ended msg(j-16)=Yl gate msg(j-16) /\Yl ended child j=Yl gate child j).
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor J Ord Handle Run.
assert(Range:168<=j<=176)by lia.
assert(Safe:YY9 j/\ j<>64/\ j<>184)by(destruct J as[->| ->];unfold YY9;cbn;intuition lia).
destruct Safe as(Safe&D64&D184);pose proof(proj1 Safe)as Max.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ Entry At))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached YaM en Yf1 u ->evaluate(Yf1,u)=(Some(panSem.Return rv),ended) ->forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory u a).
{ intros u Visit End a Low X Y;exact(YT7 start en u ended lower child msg rv a M(Yac _ _ _ D)U P Root Ev Cells Fr Link Visit Low X Y End Tm). }
pose proof G as(hp&old&fresh&warm&Hptr&Alb&Hi&_&_&F0&F1&F2&_).
assert(Size:w2n msg+176<=scratchStart)by(change(w2n Yy)with scratchStart in Hi;lia).
set(x:=(msg+n2w(j-16))%w);set(y:=(child+n2w j)%w).
assert(X:w2n x=w2n msg+(j-16))by(unfold x;rewrite Yo by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Y:w2n y=w2n child+j)by(unfold y;rewrite Yo by(pose proof(proj1 Cells);lia);reflexivity).
assert(Old:Yll en msg x/\Yll en msg y).
{ split;[left;unfold YC;lia|right;split;[pose proof(proj1 Fr);lia|exact Ord]]. }
assert(Away:forall a,a=x \/a=y ->a<>(child+n2w 64)%w/\a<>(child+n2w 184)%w).
{ intros a[->| ->];split;intro Bad;apply(f_equal w2n)in Bad;rewrite Yo in Bad by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
assert(Fin:forall u,reached YaM en Yf1 u ->evaluate(Yf1,u)=(Some(panSem.Return rv),ended) ->memory ended x=memory u x/\memory ended y=memory u y).
{ intros u AtF End;split.
- apply(Finish u AtF End x);[lia|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;destruct J as[->| ->];discriminate Bad|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;destruct J as[->| ->];discriminate Bad].
- exact(YdZg en u ended child msg rv j Me Ev Cells Fr Link Size Safe Ord AtF End). }
destruct(YIv gate ended false rv bs tx msg fence first base Mg G Run)as[(_&Visit&End)|(end_arm&key&stop&copied&last&Where&Rest&Frame&K& (Al&Gap&Obs) &Gc&Exit)].
- exact(Fin gate(reached_trans _ _ _ _ _ _ At Visit)End).
- change(reached YfL gate Yf1 end_arm/\evaluate(Yf1,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next&End).
destruct(Fin end_arm(reached_trans _ _ _ _ _ _ At Next)End)as(Fx&Fy).
set(owns:=Yaj base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YMs gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab&Ec&Wc&Field).
assert(Slot:Yao copied child 168 tab)by(split;[exact(Ycn copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
destruct(Yd8K copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (YsX key stop base Al Gap)Rest)as(warmed&fin&Warm&Tail&Eq&Kw&Gw&Wwarm).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
destruct(Yd8M input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Gw Order Floor Kw Al Gap Tail)as(post&z&Stores&Done&Back&Gz&Wcode).
pose proof(reached_trans _ _ _ _ _ _ Site Stores)as AtStores.
assert(Miss:forall i,List.In i[104;112;120;168] ->x<>(msg+n2w i)%w).
{ intros i I EqX;unfold x in EqX;apply WORD_EQ_ADD_LCANCEL in EqX;destruct I as[<-|[<-|[<-|[<-|[]]]]];destruct J as[->| ->];discriminate EqX. }
assert(Upper:forall i,i<=192 ->x<>(child+n2w i)%w).
{ intros i I EqX;apply(f_equal w2n)in EqX;rewrite Yo in EqX by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
pose proof(delegated_result_away en child msg x(memory post x)Me Ev Cells Link Miss Upper post None z AtStores eq_refl Done Logic.I)as Dx.
pose proof(YdZh en post z child msg j Me Ev Cells Fr Link Size Safe AtStores Done)as Dy.
destruct Obs as(Ptr&_&Wcopy);unfold Yn in Hptr,Ptr;rewrite Ptr in Hptr;injection Hptr as ->.
assert(Copy:forall a,a=x \/a=y ->memory copied a=memory gate a).
{ intros a[->| ->];apply Wcopy;[left;lia|right;change(w2n Yy)with scratchStart in Hi;pose proof(proj1 Fr);pose proof Gc as(hh&_o&_f&_w&_&_&Limit&_&_&_&_&_&_&_&_&_&_&_&Bounds);destruct(proj2 Bounds hp(w2n stop-w2n hp)(or_intror(conj eq_refl eq_refl)))as(_&_&EndKey);change(w2n Yy)with scratchStart in Limit;lia]. }
assert(Kept:forall a,a=x \/a=y ->memory end_arm a=memory gate a).
{ intros a Sel;assert(O:Yll en msg a)by(destruct Sel as[->| ->];apply Old).
assert(Observed:YIy owns a)by(exact(proj1(message_external_region copied bs tx msg fence first owns a Gc(or_introl Reg)(YT8 en msg a O)))).
change(memory(Yj end_arm)a=memory gate a);rewrite Frame,Eq,Back;change(memory z a=memory gate a).
assert(Dz:memory z a=memory post a)by(destruct Sel as[->| ->];assumption).
rewrite Dz,(Wcode a O),(Wwarm a Observed(proj1(Away a Sel))(proj2(Away a Sel)));exact(Copy a Sel). }
change(memory ended x=memory gate x/\memory ended y=memory gate y);rewrite Fx,Fy;split;apply Kept;auto.
Qed.
Theorem Yird input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaM en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->Yd9 child ->YH child ->Yao en child 112 msg ->Ydu en child msg ->Ygt en msg bs ->Yc8 en bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->YgG en(child+n2w 168)%w -> (j=168 \/j=176) ->YgG en(child+n2w j)%w ->evaluate(YaM,en)=(YdN false rv,ended) ->Yl ended msg(j-16)=Yl en msg(j-16) /\Yl ended child j=Yl en child j.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs G Order Floor Ord J OrdLink Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Entry))as Me.
destruct(YFp false _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YFW en msg bs Inputs)Run)as(site&last&target&Visit&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_);rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YHy),site)=(YdN false rv,last))in Eval.
destruct(YFX false YaM en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yis(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:Yc8 ex bs pl rows n bo arr tx log builder msg fence first)by(change(Yc8(Yj ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,YcM ptr 20 a ->exists b len,base b len/\YC b len a).
{ intros a Owned;destruct(Yyv bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b&len&Cover&Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(Yd81 input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Word).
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
destruct(Yirc input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first j D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor J OrdLink Handle R)as(MsgKeep&Held).
split.
{ change(Yl(Yj ended)msg(j-16)=Yl en msg(j-16));rewrite Final,Exit,Z.
change(Yl z msg(j-16)=Yl en msg(j-16));rewrite MsgKeep;unfold Yl;apply Obs.
left;unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
change(Yl(Yj ended)child j=Yl en child j);rewrite Final,Exit,Z;change(Yl z child j=Yl en child j).
rewrite Held;unfold Yl;apply Obs;right;split;[assert(j<=232)by(destruct J as[->| ->];lia);rewrite Yo by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact OrdLink].
Qed.
End QciN.
Module QciO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QciN Qbu Qb0 QakW QaC QDm QZ QT Qca Qmm QxQ Qaw Qan Qaa Qah QET QaL QQ QaH Qa9 QfG QA0 Qnh Qac Qai Qbm QcH8 Qaf Qbo5 QJ QaV QawR Qab Qfv QY QN QkG QG Qaie Qae Qbs QXB.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Theorem Yire input ctxt s0 k sys s t post lower child msg te bs pl rows n bo arr tx log builder fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaA s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->opened_child_layout s child ->Yl s child 112=Word msg ->Yhv s msg te ->Ygt s msg bs ->Yc8 s bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->Ydu s child msg ->evaluate(YaA,s)=(Some(panSem.Return(ValWord child)),t) ->reached(Yh guestFn_process_unchecked_system_transaction)sys prepared post ->Ybh s child msg ->Yl post child 16=Word(n2w 0) /\ (exists ptr,sourceBase<=w2n ptr/\w2n ptr+24<=w2n bs/\Yl post msg 32=Word ptr) /\Ybh post child msg.
Proof.
intros D start Sys Child U P Time Layout Link Empty Inputs Group Order Floor Handle Run AtPost Links.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Child)as Root;pose proof(path_mapped _ _ _ _ M0 Root)as M.
assert(Success:evaluate(preparation,s)=(None,post)).
{ apply(YeFf sys s post(YJ _ _(proj1 M0)_ _ Sys));[eapply reached_child;[eapply reached_child;[exact Child|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]|exact AtPost]. }
pose proof(Yhor input ctxt s0 k s child D(reached_trans _ _ _ _ _ _ Root(Yrl s))(proj1(proj2 Layout)))as Height.
assert(Keep:forall finish,YC0 false s finish t(ValWord child) ->Yl finish child 16=Yl s child 16 ->Yl finish msg 32=Yl s msg 32 ->Ybh finish child msg ->Yl post child 16=Word(n2w 0) /\ (exists ptr,sourceBase<=w2n ptr/\w2n ptr+24<=w2n bs/\Yl post msg 32=Word ptr) /\Ybh post child msg).
{ intros finish(z&Site&Eq&Tail)S R Lk.
assert(z=post)by(exact(YdZd sys z post(YJ _ _(proj1 M0)_ _ Sys)(reached_trans _ _ _ _ _ _ Child Site)AtPost));subst z.
split.
2:{ split;[|exact(Yox finish post child msg(f_equal fst Eq)Lk)].
destruct Inputs as(ptr&Low&High&_&Field&_).
exists ptr;split;[exact Low|split;[exact High|]].
rewrite<-Field,<-R;unfold Yl;now rewrite(f_equal fst Eq:memory post=memory finish). }
rewrite<-Height,<-S;unfold Yl;now rewrite(f_equal fst Eq:memory post=memory finish). }
destruct(Yd83 s t(ValWord child)(proj1 M)Run)as[Skip|(raised&depth&finish&rv&Prep&Visit&Eq&PrepRun&Exit&Cause)].
{ exact(Keep s Skip eq_refl eq_refl Links). }
assert(Normal:raised=false)by(destruct raised;[pose proof(Cause eq_refl);congruence|reflexivity]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Prep Visit))as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem;pose proof(f_equal snd Eq:globals depth=globals s)as Gl.
assert(L:opened_child_layout depth child)by(destruct Layout as(Fr&B&rec&G&E);split;[exact Fr|rewrite Gl;split;[exact B|exists rec;auto]]).
assert(K:Yl depth child 112=Word msg)by(unfold Yl;rewrite Mem;exact Link).
assert(Env:Yhv depth msg te)by(unfold Yhv,Yl in*;now rewrite Mem).
assert(Args:Ygt depth msg bs)by(unfold Ygt,Yl in*;now rewrite Mem).
pose proof Group as(hp&old&fresh&warm&H&Al&Hi&_).
assert(Fr:table_heap_frame s depth hp hp).
{ constructor;try assumption;try lia;try now rewrite Gl.
- unfold Yn;rewrite Gl;exact H.
- now rewrite(proj2 Md),(proj2 M).
- pose proof(reached_trans _ _ _ _ _ _ Prep Visit)as Route;clear -Route;induction Route;[reflexivity|];rewrite<-IHRoute;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
- intros;now rewrite Mem. }
pose proof(YDr s depth bs pl rows n bo arr tx log builder msg fence first hp hp Group Fr)as GD.
pose proof L as(Rec&Ev&_);pose proof Env as(Sized&_&Te&Zero).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(Ycn depth child 112 Md Rec);[lia|reflexivity]).
destruct(YRz raised depth finish child msg te rv(proj1 Md)Ev Dom K Te Zero PrepRun)as(dispatch&ended&val&At&Frame&Eval&End).
pose proof(path_mapped _ _ _ _ Md At)as Me.
assert(LinkE:Yao dispatch child 112 msg)by(change(Yao(Yj dispatch)child 112 msg);rewrite Frame;exact(conj Dom K)).
assert(InputsE:Ygt dispatch msg bs)by(change(Ygt(Yj dispatch)msg bs);now rewrite Frame).
assert(Ge:Yc8 dispatch bs pl rows n bo arr tx log builder msg fence first)by(change(Yc8(Yj dispatch)bs pl rows n bo arr tx log builder msg fence first);now rewrite Frame).
assert(HandleE:Ydu dispatch child msg).
{ change(Ydu(Yj dispatch)child msg);rewrite Frame;change(Ydu depth child msg);unfold Ydu,Yl in*;now rewrite Mem,Gl. }
assert(Cells:Yd9 child)by(apply Ylv;rewrite<-(proj2 Me);apply(Ycn dispatch child _ Me Rec);[lia|reflexivity|lia|reflexivity]).
assert(U':YB QG.entry_call start(lower+1))by(intros p a f args b ls sh Pair R Here Enter Cut Aren;exact(U p a f args b ls sh Pair R Here Enter ltac:(lia)Aren)).
assert(P':YA QG.entry_call start(lower+1))by(intros tag a sp fp R Cut;exact(P tag a sp fp R ltac:(lia))).
pose proof(YaP _ _ _ _ Child)as EndTime;rewrite Run in EndTime;cbn[snd]in EndTime;pose proof(evaluate_clock _ _ _ _ Run)as T.
assert(Ord:YgG dispatch(child+n2w 168)%w)by(apply(Yu0 start s depth dispatch lower child _ M0(Yac _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At);rewrite Yo by(pose proof(proj1 Cells);lia);lia).
subst raised;apply(Keep finish Exit).
assert(Words:forall j,List.In j[8;16;232] ->Yl finish child j=Yl s child j).
{ intros j Member;assert(O:YgG dispatch(child+n2w j)%w).
{ apply(Yu0 start s depth dispatch lower child _ M0(Yac _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At).
assert(j<=232)by(destruct Member as[<-|[<-|[<-|[]]]];lia);rewrite Yo by(pose proof(proj1 Cells);lia);lia. }
pose proof(YdZj input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first j D Sys(reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At)))U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor Ord Member O Eval)as Held.
change(Yl(Yj finish)child j=Yl s child j);rewrite End;change(Yl ended child j=Yl s child j);rewrite Held.
change(Yl(Yj dispatch)child j=Yl s child j);rewrite Frame;change(Yl depth child j=Yl s child j);unfold Yl;now rewrite Mem. }
- apply Words;cbn;auto.
- assert(O:YgG dispatch(child+n2w 112)%w).
{ apply(Yu0 start s depth dispatch lower child _ M0(Yac _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At).
rewrite Yo by(pose proof(proj1 Cells);lia);lia. }
pose proof(Yddt input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At)))U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor Ord O Eval)as R32.
change(Yl(Yj finish)msg 32=Yl s msg 32);rewrite End;change(Yl ended msg 32=Yl s msg 32);rewrite R32.
change(Yl(Yj dispatch)msg 32=Yl s msg 32);rewrite Frame;unfold Yl;exact(f_equal(fun m=>m(msg+n2w 32)%w)Mem).
- assert(Pair:forall j,j=168 \/j=176 ->Yl finish msg(j-16)=Yl s msg(j-16) /\Yl finish child j=Yl s child j).
{ intros j J.
assert(O:YgG dispatch(child+n2w j)%w).
{ apply(Yu0 start s depth dispatch lower child _ M0(Yac _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At).
rewrite Yo by(pose proof(proj1 Cells);lia);lia. }
destruct(Yird input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first j D Sys(reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At)))U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor Ord J O Eval)as(Wm&Wc).
unfold Yl in Wm,Wc|-*.
rewrite(f_equal(@memory _ _)End:memory finish=memory ended),Wm,Wc,(f_equal(@memory _ _)Frame:memory dispatch=memory depth),Mem;auto. }
destruct(Pair 168(or_introl eq_refl))as(MA&CA).
destruct(Pair 176(or_intror eq_refl))as(MK&CK).
change(168-16)with 152 in MA;change(176-16)with 160 in MK.
unfold Ybh,Y8;unfold Yl in MA,CA,MK,CK.
rewrite MA,CA,MK,CK;exact Links.
Qed.
End QciO.
Module QciP.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qcq QaC Qcb QDm Qas QZ Qacn QT QU Qcc QbU Qan QaG QaL QaH Qa9 Qnh Qbv Qai QawP QavX Qaf Qbo5 QJ QawR Qab Qdl Qfv QY QN QG Qt8 QbV Qchz QXB Qvz QciM QacA Qb0 QciO Q7e.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation builder:=Qas.BuilderKeyBuffer.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem Yirf input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv ready child t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbT sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys prepared ready ->evaluate(prepared,ready)=(Some(panSem.Return(ValWord child)),t) ->exists after before last packet tx log buf dir floor msg fence first stop,let owns:=Yaj(YS bs pl rows n bo arr tx log(builder buf)fence first)packet stop in FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ reached body sys YaA after/\Ya after(strlit "msg")msg/\ reached YaA after prepared ready/\ reached body sys YeJ before/\Ya before(strlit "out")packet/\ evaluate(YeJ,before)=(Some(panSem.Return rv),last) /\ system_builder_geometry sys bs tx arr buf floor/\ w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop/\ YaW ready bs tx msg fence first owns/\ YgD ready bs pl rows n bo arr tx log buf cell dir floor(w2n fence) /\Yl ready child 16=Word(n2w 0) /\ Yl ready child 112=Word msg/\ (exists ptr,sourceBase<=w2n ptr/\w2n ptr+24<=w2n bs/\Yl ready msg 32=Word ptr) /\Ybh ready child msg.
Proof.
intros D start Out Sys U P Time Run Prior Cell Scope Call.
set(Pub:=fun(tx log buf directory msg fence first:word 64)(floor:N)(packet stop:word 64)(mid returned:state 64 HostMemory.HostMemory)=>w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop/\ forall y f z,reached body sys YaA y ->evaluate(YaA,y)=(Some(panSem.Return(ValWord f)),z) ->Ya y(strlit "msg")msg/\Yl ready f 16=Word(n2w 0) /\ (exists ptr,sourceBase<=w2n ptr/\w2n ptr+24<=w2n bs/\Yl ready msg 32=Word ptr) /\Ybh ready f msg).
assert(Data: (exists process mid frame msg te wrapper returned before last packet tx log buf directory floor fence first,FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ reached body sys Ybe wrapper/\ evaluate(Ybe,wrapper)=(Some(panSem.Return(ValWord packet)),returned) /\ reached Ybe wrapper Yco process/\ evaluate(Yco,process)=(Some(panSem.Return(ValWord frame)),mid) /\ reached body sys YeJ before/\ evaluate(YeJ,before)=(Some(panSem.Return rv),last) /\ Yj before=Yj returned/\Yj fin=Yj last/\clock fin=clock last/\ lower<=clock mid/\ Ya before(strlit "out")packet/\Ya process(strlit "msg")msg/\Yhv process msg te/\ Yal bs tx/\w2n YG<=w2n bs/\ w2n arr+128<=floor/\w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\ Ya3 process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ Yc8 process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ Ygt process msg bs/\ YgD process bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ Yao process msg 152 first/\ system_builder_geometry sys bs tx arr buf floor/\ (exists target,Ya sys(strlit "target")target/\Yl process msg 24=Word target/\memory process target=memory sys target) /\ exists stop,let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in YaW process bs tx msg fence first owns/\ Pub tx log buf directory msg fence first floor packet stop mid returned)).
{ pose proof(YirD input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Sys U P Time Run Prior Cell)as ProcessData.
destruct ProcessData as(process&mid&opened0&msg&te&wrapper&returned&before&last&packet&tx&log&buf&directory&floor&fence&first&JournalName&WSite&Wrap&PSite&Process&Before&Remain&WrapperFrame&Exit&Cl&Tmid&Result&Name&Empty&Order&Front&Floor&ArrBuf&Align&BufFit&G&Warm&Inputs&C&First&Builder& (target&Target&TargetWord&TargetRead) &stop&Reservation&Results).
set(owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len H;now left).
exists process,mid,opened0,msg,te,wrapper,returned,before,last,packet,tx,log,buf,directory,floor,fence,first.
do 26(split;[assumption|]).
split;[exists target;auto|].
exists stop;split;[exact Reservation|].
destruct Results as(Room&Ext&_).
split;[exact Room|split;[exact Ext|]].
intros y f z Hit Eval.
pose proof(reached_trans _ _ _ _ _ _ WSite PSite)as Body.
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as Root.
assert(Un:YB QG.entry_call start(lower+1))by(intros p x callee args b ls sh C0 S0 A E B Arenas;exact(U p x callee args b ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YA QG.entry_call start(lower+1))by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(YeEM input ctxt s0 k lower process mid opened0 msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence)owns D Un Pn Cover(reached_trans _ _ _ _ _ _ Root Body)Name Empty Reservation Inputs C Process Tmid)as(other&last0&TailAt&Tail0&_&_&_&Msg&Layout&_&Link&Env&Handle&Recipient&_&Wa&_).
assert(other=y).
{ apply(YPa sys other y(YJ _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ Root)).
- exact(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Body TailAt)(Yrl other)).
- exact(reached_trans _ _ _ _ _ _ Hit(Yrl y)). }
subst other;rewrite Eval in Tail0;injection Tail0 as Eq _;subst opened0.
split;[exact Msg|].
destruct(Yirb input ctxt s0 k lower process mid f msg D Un Pn(reached_trans _ _ _ _ _ _ Root Body)Name(proj1 Empty)Process Tmid)as(a&z0&Open&_&Links).
assert(a=y).
{ apply(YPa sys a y(YJ _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ Root)).
- exact(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Body Open)(Yrl a)).
- exact(reached_trans _ _ _ _ _ _ Hit(Yrl y)). }
subst a.
exact(Yire input ctxt s0 k sys y z ready lower f msg te bs pl rows n bo arr tx log(builder buf)fence first D Root Hit U P ltac:(rewrite Run;exact Time)Layout Link Env Recipient(YB7 y bs tx msg fence first _ _ Cover Wa)Order Front Handle Eval Scope(Links(Yd72 process bs tx msg fence first _ Warm))). }
destruct(YeFd input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv Pub D Out Sys U P Time Run Prior Cell Data)as(after&tailfin&opened&msg&before&last&packet&tx&log&buf&dir&floor&fence&first&target&stop&Journal&At&Tail&Mark&Name&End&Final&Clock&Target&Lo&Hi&Operand&Stable&Geometry&Publish&Cases).
pose proof(YJ _ start(evaluate_decls_functions _ guestAst s0 D)_ _(reached_trans _ _ _ _ _ _ Out Sys))as C.
assert(Prep:reached body sys preparation after).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
pose proof(YeFf sys after ready C Prep Scope)as Success.
assert(Ready:exists launch,reached YaA after prepared launch/\ evaluate(prepared,launch)=(Some(panSem.Return(ValWord opened)),tailfin) /\YF launch opened/\ YaW launch bs tx msg fence first(QbU.Yaj(YS bs pl rows n bo arr tx log(Qas.BuilderKeyBuffer buf)fence first)packet stop) /\YgD launch bs pl rows n bo arr tx log buf cell dir floor(w2n fence) /\ dispatch_startup_fields after launch opened msg/\(Yl launch msg 168=Word(n2w 1) \/memory launch target=memory after target)).
{ destruct Cases as[(_&_&_&Normal)|(raised&dis&en&val&finish&post&end_&YJQ&Outcome&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Normal&Exn)].
- destruct Normal as(l&R&E&A&G&Bnd&F&O);exists l;auto 8.
- destruct raised;[pose proof(Outcome eq_refl)as Bad;rewrite Success in Bad;discriminate|].
destruct(Normal eq_refl)as(_&_&l&R&E&A&G&Bnd&F&O);exists l;auto 8. }
destruct Ready as(launch&R&E&A&G&Bnd& (Link&Flag&Code) &O).
assert(ready=launch)by(exact(YdZd sys ready launch C Scope(reached_trans _ _ _ _ _ _ At R)));subst launch.
destruct Publish as(_&_&_&_&Room&Ext&Msg).
exists after,before,last,packet,tx,log,buf,dir,floor,msg,fence,first,stop.
destruct(Msg after opened tailfin At Tail)as(LocalMsg&Height&Recipient).
rewrite Call in E;injection E as Eq _;subst opened.
do 12(split;[assumption|]);exact(conj Height(conj Link Recipient)).
Qed.
End QciP.
Module QciQ.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qd7 Qas Qao QaG Qai Qcd QaM QY Qab QaV QaH QaD QN QT Qaf QJ QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QawL QawN QawO Qg1 QcHh QU Qow Qao QaG QZ.
Theorem Yirg input ctxt s0 k sys s t child lower msg target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YCK sys ->Ya sys(strlit "target")target ->reached(Yh guestFn_process_unchecked_system_transaction)sys prepared s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock t ->YF s child ->evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->Yl s child 112=Word msg ->Yl s msg 136=Word(n2w 0) -> (Yl s msg 168=Word(n2w 1) \/Yl s msg 104=Word target) -> (Yl s msg 168=Word(n2w 1) \/memory s target=memory sys target) ->w2n msg+176<=scratchStart ->w2n target<scratchStart ->exists head last rv,reached prepared s driver head/\evaluate(driver,head)=(Some(panSem.Return rv),last) /\ Yj t=Yj last/\(exists u,caller_path(YkY "frame_start")Yce u prepared s/\Ykr u child) /\forall a,w2n a<scratchStart ->memory head a=memory s a.
Proof.
intros D start Sys Miss Target Scope U P Time Ev Run Link Flag Code Operand Room TargetLow.
pose proof(reached_trans _ _ _ _ _ _ Sys Scope)as Root.
assert(Un:YB QG.entry_call start(lower+1))by(intros p x f args prog0 ls sh C0 S0 A E B Arenas;exact(U p x f args prog0 ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YA QG.entry_call start(lower+1))by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(YeFb input ctxt s0 k lower s t child D Un Pn Root Time Ev Run)as(launch&head&last&rv&Path&Visit&At&Drive&End&Keep).
pose proof(evaluate_clock _ _ _ _ Run)as Le.
destruct(YeFZ input ctxt s0 k lower s launch D Un Pn Root ltac:(lia)Path)as(Names&_).
assert(A:YF launch child)by(unfold YF;now rewrite Names).
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Lroot.
pose proof(YaP _ _ _ _ Visit)as LL;rewrite Run in LL;cbn[snd]in LL.
destruct(evaluate(Yce,launch))as[x y]eqn:R in LL;cbn[snd]in LL.
pose proof(evaluate_clock _ _ _ _ R)as CL.
destruct(YYr input ctxt s0 k lower launch child D Un Pn Lroot ltac:(lia)A)as(rec&Fr&Cur&Floor&Gap).
rewrite Names in Cur.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Q:Ykr launch child).
{ refine(YeFc s launch child rec msg target(YJ _ _ C _ _ Root)Cur Floor Gap _ Room TargetLow Path Link Flag _).
2:{ destruct Code as[Disable|To];[now left|];destruct Operand as[Disable|Saved];[now left|].
right;split;[exact To|intro Held].
exact(Miss target Target launch(reached_trans _ _ _ _ _ _ Scope Visit) (eq_trans Held Saved)). }
destruct(YtQ child Fr)as(H&_);change scratchEnd with 2965299200 in H;change(dimword 64)with 18446744073709551616;lia. }
exists head,last,rv;exact(conj(reached_trans _ _ _ _ _ _ Visit At)(conj Drive(conj End(conj(ex_intro _ launch(conj Path Q))(Keep Q))))).
Qed.
End QciQ.
Module QciR.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qd7 Qvz QaC Qdl Qas Qao QaG Qai Qcd QaM QY Qab QaH QaD QN QT Qaf QJ QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qow Qao QaG QZ QawQ QawR QciQ QcHh QXB Qcc Qcb Qfv Qacn QaC QawT QawU Q1U Qvz.
Local Abbreviation builder:=Qas.BuilderKeyBuffer.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem Yirh input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv ready t child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YCK sys ->reached QG.entry_call start Yas out ->reached Yas out body sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbT sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys prepared ready ->YF ready child ->evaluate(prepared,ready)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->exists head last ret,reached prepared ready driver head/\evaluate(driver,head)=(Some(panSem.Return ret),last) /\ Yj t=Yj last/\ (exists tx log buf dir floor msg fence first packet stop,let owns:=QbU.Yaj(YS bs pl rows n bo arr tx log(builder buf)fence first)packet stop in YaW head bs tx msg fence first owns/\YgD head bs pl rows n bo arr tx log buf cell dir floor(w2n fence)) /\(forall a,w2n a<scratchStart ->memory head a=memory ready a) /\exists u,caller_path(YkY "frame_start")Yce u prepared ready/\Ykr u child.
Proof.
intros D start Miss Out Sys U P Time Run Prior Cell Scope Ev Call Cut.
destruct(YeFe input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Sys U P Time Run Prior Cell)as(after&tailfin&opened&msg&before&last&packet&tx&log&buf&dir&floor&fence&first&target&stop&Journal&At&Tail&Mark&Name&End&Final&Clock&Target&Lo&Hi&Operand&Stable&Geometry&Publish&Cases).
pose proof(YJ _ start(evaluate_decls_functions _ guestAst s0 D)_ _(reached_trans _ _ _ _ _ _ Out Sys))as C.
assert(Prep:reached body sys preparation after).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
pose proof(YeFf sys after ready C Prep Scope)as Success.
assert(Ready:exists launch,reached YaA after prepared launch/\ evaluate(prepared,launch)=(Some(panSem.Return(ValWord opened)),tailfin) /\YF launch opened/\ YaW launch bs tx msg fence first(QbU.Yaj(YS bs pl rows n bo arr tx log(Qas.BuilderKeyBuffer buf)fence first)packet stop) /\YgD launch bs pl rows n bo arr tx log buf cell dir floor(w2n fence) /\ dispatch_startup_fields after launch opened msg/\(Yl launch msg 168=Word(n2w 1) \/memory launch target=memory after target)).
{ destruct Cases as[(_&_&_&Normal)|(raised&dis&en&val&finish&post&end_&YJQ&Outcome&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Normal&Exn)].
- destruct Normal as(l&R&E&A&G&Bnd&F&O);exists l;auto 8.
- destruct raised;[pose proof(Outcome eq_refl)as Bad;rewrite Success in Bad;discriminate|].
destruct(Normal eq_refl)as(_&_&l&R&E&A&G&Bnd&F&O);exists l;auto 8. }
destruct Ready as(launch&R&E&A&G&Bnd& (Link&Flag&Code) &O).
assert(ready=launch)by(exact(YdZd sys ready launch C Scope(reached_trans _ _ _ _ _ _ At R)));subst launch.
rewrite Call in E;injection E as<- <-.
pose proof G as(h&os&fs&ws&_&_&Max&BsEnd&TxEnd&Gap&MsgEnd&FEnd&_).
change(w2n h<=scratchStart)in Max.
assert(Choices:Yl ready msg 168=Word(n2w 1) \/Yl ready msg 104=Word target)by(destruct Code as[Disable|To];[now left|right;now rewrite To]).
assert(Saved:Yl ready msg 168=Word(n2w 1) \/memory ready target=memory sys target)by(destruct O as[Disable|Held];[now left|right;exact(eq_trans Held Stable)]).
destruct(Yirg input ctxt s0 k sys ready t child lower msg target D(reached_trans _ _ _ _ _ _ Out Sys)Miss Target Scope U P Cut Ev Call Link Flag Choices Saved ltac:(lia)ltac:(lia))as(head&z&ret&Head&Drive&Back& (launch&Path&Quiet) &Words).
exists head,z,ret;split;[exact Head|split;[exact Drive|split;[exact Back|split;[|exact(conj Words(ex_intro _ launch(conj Path Quiet)))]]]].
assert(Un:YB QG.entry_call start(lower+1))by(intros p x f args prog0 ls sh C0 S0 A0 E0 B0 Arenas;exact(U p x f args prog0 ls sh C0 S0 A0 E0 ltac:(lia)Arenas)).
assert(Pn:YA QG.entry_call start(lower+1))by(intros tag x sp fp S0 B0;exact(P tag x sp fp S0 ltac:(lia))).
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Sys Scope))as Global.
set(owns:=QbU.Yaj(YS bs pl rows n bo arr tx log(builder buf)fence first)packet stop)in*.
destruct(YeFh input ctxt s0 k lower ready t child bs pl rows n bo arr tx log buf cell dir floor msg fence first owns D Un Pn Global Cut Ev(fun b len Own=>or_introl Own)G Bnd Call)as(u&uend&actual&done_&v&Visit&Pu&Names&Tc&Eval&EndFrame&Site&DR&Ac&Gu&W).
assert(launch=u)by(exact(Y07 _ _ launch u _ _ Path Pu));subst u.
assert(actual=head)by(exact(YXI sys actual head C(reached_trans _ _ _ _ _ _ Scope(reached_trans _ _ _ _ _ _ Visit Site))(reached_trans _ _ _ _ _ _ Scope Head)));subst actual.
exists tx,log,buf,dir,floor,msg,fence,first,packet,stop;exact(W Quiet).
Qed.
End QciR.
Module QciS.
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
Import QdB QBR QOo QcSR QG4 QsH Qb82 QN Qat QWV QcB QBT QaQ QnO Qdl Qvz Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yiri(s:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor(fence:word 64)packet bytes:YgD s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->w2n fence<=w2n packet ->YSQ s dir fence(dimword 64) ->bounded_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes.
Proof.
intros Catalog Room Gap.
destruct(YeDU s bs pl rows n bo arr tx log buf cell dir floor(w2n fence)Catalog)as(hp&parts&records&zones&old&fresh&index&H&D&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Reads).
assert(IX:forall b len,YV index b len ->YU b len packet bytes).
{ intros b len Seg;left;pose proof(proj2 Reads index Name Ready b len Seg);lia. }
destruct(YibD s hp dir parts records zones fence D Reads Gap)as(New&Limit&Small&Ret).
exists hp,parts,(Yt6 s hp dir),(Yhb1 zones fence(dimword 64)),old,fresh,index.
do 18(split;[shelve|]). Unshelve. all:try assumption.
- intros r I c l S;exact(Ret c l(Sep r I c l S)).
- intros c l S;exact(Ret c l(Safe c l S)).
- destruct Floor as(L&A&Z);split;[exact L|split].
+intros ad I;exact(A ad(I _ _ _ D)).
+intros ad j c l I((q&n0&Q&Lo&Hi) &_).
exact(N.le_trans _ _ _(Z ad j q n0(I _ _ _ D)Q)Lo).
- destruct Regions as(C&A&E&F&I).
exact(conj(Ret _ _ C)(conj(Ret _ _ A)(conj(Ret _ _ E)(conj(Ret _ _ F)(Ret _ _ I))))).
- exact(conj Limit Small).
Qed.
Theorem Yirj(s:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes:YaW s bs tx msg fence first owns ->YgD s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->owns packet bytes ->w2n msg+176<=w2n packet ->YSQ s dir tx(dimword 64) ->YbG s msg ->YbE s bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes.
Proof.
intros M Catalog Own Room(h&ps&rs&zs&D&Gap) (A&K).
pose proof M as(_&_&_&_&_&_&_&_&Tf&Fm&_).
assert(Fit:w2n fence<=w2n packet)by lia.
assert(L:YSQ s dir fence(dimword 64)).
{ exists h,ps,rs,zs;split;[exact D|].
intros ad j b len R Z;specialize(Gap ad j b len R Z);unfold YU in*;left;pose proof(w2n_lt b);lia. }
pose proof(Yiri s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes Catalog Fit L)as Bounded.
destruct(Yeyw s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YAr s bs tx msg fence first owns M)Own Fit Bounded A K)as(Tables&hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Packet&_) &IX).
split;[exact Tables|].
exists hp,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX.
Qed.
End QciS.
Module QciT.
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
Import Parameters.
Import QaD Qcx QZ QT Qca QU Qf6 Qhy QE8 Qaa QbK Qao QqX QaG QaM QQ QaH Qbm Qcn Qd7 Qab Qaj Qcd QhC QN QCj QAb QfN Qa6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section StartupFields.
Variable offset:N.
Hypothesis Slot:offset=112 \/offset=168 \/offset=176.
Lemma Yirk {F}(s t:state 64 F)ev rec err rv:mapped s ->empty_word s ->YF s ev ->YH ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->w2n rec+104<=w2n ev ->Ya s(strlit "err")err ->evaluate(Yns,s)=(Some(panSem.Return rv),t) ->Yl t ev offset=Yl s ev offset.
Proof.
intros M Empty Ev Fr Cur Gap Err Run.
assert(Cells:Yd9 ev)by(apply Ylv;rewrite<-(proj2 M);apply(Ycn s ev _ M Fr);[lia|reflexivity|lia|reflexivity]).
assert(Keep:forall i,List.In i[112;168;176] ->Ycz9 t ev rec(ev+n2w i)%w(Yl s ev i)).
{ intros i In;apply(YczB s t ev rec err rv _ _ M Empty(conj Ev(conj Cur eq_refl))Gap Cells);[|exact Err|exact Run].
split.
- intros j Mask Eq;apply YdC in Eq;destruct In as[<-|[<-|[<-|[]]]],Mask as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];try discriminate Eq;try reflexivity.
- assert(I:i<=232)by(destruct In as[<-|[<-|[<-|[]]]];lia).
intro Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by(pose proof(proj1 Cells);lia);lia. }
exact(proj2(proj2(Keep offset ltac:(cbn;intuition)))).
Qed.
Lemma Yirl {F}(s t:state 64 F)ev:Yx t=Yx s ->Yl t ev offset=Yl s ev offset.
Proof. intro E;unfold Yl;now rewrite(f_equal fst E:memory t=memory s). Qed.
Theorem Yirm {F}(s t:state 64 F)ev rec ret:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Ya7 s ev rec ->Ykr s ev ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Yl t ev offset=Yl s ev offset.
Proof.
intros M Fr Gap Live Q Run;pose proof Live as(Ev&Cur&Empty&St).
destruct(YazN _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Path&Tail&End).
assert(Pre:Yl before ev offset=Yl s ev offset/\ FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec)).
{ destruct Path as[(v&Body&Eq)|(v&handler&Body&Err&Eq&Hcode&Catch)].
- pose proof(eq_trans Eq(Yd8k s en z ev(Some(panSem.Return v))M Ev Q Entry ltac:(discriminate)Body))as Same.
split;[exact(Yirl s before ev Same)|rewrite(f_equal snd Same:globals before=globals s);exact Cur].
- destruct(Yie handler before v Hcode Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yj st=Yj z)by exact Eq.
assert(Men:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Mst:mapped st)by(change(mapped(Yj st));rewrite Hst;exact(YI _ _ _ _ Body Men)).
pose proof(eq_trans(f_equal(@Yx F)Hst)(Yd8k s en z ev(Some(panSem.Exception(strlit "EvmErr")v))M Ev Q Entry ltac:(discriminate)Body))as Same.
destruct(YiI s st ev rec Same Live)as(V&R&B&P).
pose proof(Yirk st u ev rec err rv Mst B V Fr R Gap Loc Hand)as Height.
pose proof(YYh st u ev rec err rv Mst B V Fr R Gap P Loc Hand)as(_&Cu&_).
split;[rewrite(Yirl u before ev(f_equal(@Yx F)Res)),Height;exact(Yirl s st ev Same)|change(FLOOKUP(globals(Yj before))(strlit "cur_cont")=Some(ValWord rec));now rewrite Res]. }
destruct Pre as(H&CurB);rewrite(Yirl last t ev End),<-H.
destruct(YLn _ _ _ _ CurB Tail)as(_& [Same|(_&Safe)]);unfold Yl;[now rewrite Same|apply Safe].
assert(Max:offset<=176)by lia.
intro E;apply(f_equal w2n)in E;destruct Fr as(_&Fit&_);change(w2n ev+280<=2965299200)in Fit;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma Yirn {F}(s u:state 64 F)ev rec:code s=Yi ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->caller_path(YkY "frame_start")Yce u prepared s ->Yl u ev offset=Yl s ev offset.
Proof.
intros C Fr Gap R Path;destruct(YfM _ _ _ _ _ Path)as(last&Snap&Same).
assert(Max:offset<=176)by lia.
destruct(YWh s last rec C R Snap)as(_&Keep);rewrite(Yirl last u ev(eq_sym Same));unfold Yl;apply Keep;intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_&Fit&_);change(w2n ev+280<=2965299200)in Fit;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End StartupFields.
End QciT.
Module QciU.
Import QnO Q58 Qat QaQ QLj Qc0.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC Qcb Qas QZ QT QU Qcc QbU Qan QaG QaH Qai QawP QJ QawR Qab Qdl Qfv QY QN QG Qt8 QbV Qchz Qvz QciP Qcg0 QeJ Qay QcHh QaV QciR QawU QawT Qd7 QaD Qau QbS Qcd QaM QaCr QciS QcfT QcY0 QBv QcB Qc5y Qb5 Qae Qaf QfN QcQC Qacc Qba QTX Qco.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation builder:=Qas.BuilderKeyBuffer.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qb0 Qbu Qaa QciT QawL Q7e QawM Qc5u Qcn QbX2 QazE QbX6 QbJ Q1U Qah Qac QQ Qa3.
Theorem Yiro input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbT sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->YdS start sys bs arr ->w2n bs+80<=w2n(YD bs) ->w2n YG<=w2n bs ->YCK sys ->exists after launch launched child head before mark packet tx log buf dir floor msg fence first stop,let owns:=Yaj(YS bs pl rows n bo arr tx log(builder buf)fence first)packet stop in FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ reached body sys YaA after/\Ya after(strlit "msg")msg/\ reached YaA after Yce launch/\ evaluate(Yce,launch)=(Some(panSem.Return(ValWord child)),launched) /\YF launch child/\Ykr launch child/\ Yc8 launch bs pl rows n bo arr tx log(builder buf)msg fence first/\ reached Yce launch driver head/\ reached body sys YeJ before/\Ya before(strlit "out")packet/\ evaluate(Yba,before)=(None,mark) /\ system_builder_geometry sys bs tx arr buf floor/\ w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop/\ YaW head bs tx msg fence first owns/\ YgD head bs pl rows n bo arr tx log buf cell dir floor(w2n fence) /\ (YbG head msg/\YbE head bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet)) /\ Ycr head/\(forall ev,YF head ev ->Ybn head ev 16=0) /\ (forall ev,YF head ev ->Yl head ev 112=Word msg) /\ (exists ptr,sourceBase<=w2n ptr/\w2n ptr+24<=w2n bs/\Yl head msg 32=Word ptr) /\ (forall ev,YF head ev ->Ybh head ev msg) /\ (exists ready,reached YaA after prepared ready/\account_snapshot ready head bs tx/\YLa ready head tx/\(Yaw ready ->Yaw head)).
Proof.
intros D start Out Sys U P Time Run Prior Cell Cache Lo Sponge Miss.
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as Root.
destruct(YioB input ctxt s0 k sys fin lower bs pl rows n bo arr cell rv D Root U P Time Run Prior Cache Lo Sponge)as(ready&child&rec&fee&Scope& (t&Call) &Fr&Gap& (Ev&Cur&_) &_).
pose proof(YaP _ _ _ _ Scope)as Bound;rewrite Run,Call in Bound;cbn[snd]in Bound.
assert(Cut:lower<=clock t)by lia.
destruct(Yirf input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv ready child t D Out Sys U P Time Run Prior Cell Scope Call)as(after&before&last&packet&tx&log&buf&dir&floor&msg&fence&first&stop&J&At&Msg&To&Seen&Output&Both&Geo&Room&Ext&G&Bnd&Zero&Link&Recipient&Links).
rewrite system_incorporate_shape in Both.
destruct(YaE Yba YoK _ _ _ eq_refl Both)as(mark&Inc&Mark).
destruct(Yirh input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv ready t child D Miss Out Sys U P Time Run Prior Cell Scope Ev Call Cut)as(_&_&_&_&_&_&_&_&actual&Pa&Q).
destruct(Ycm _ _ _ U P)as(Un&Pn).
set(owns:=Yaj(YS bs pl rows n bo arr tx log(builder buf)fence first)packet stop)in*.
destruct(YeFh input ctxt s0 k lower ready t child bs pl rows n bo arr tx log buf cell dir floor msg fence first owns D Un Pn(reached_trans _ _ _ _ _ _ Root Scope)Cut Ev(fun b len Own=>or_introl Own)G Bnd Call)as(u&uend&head&done_&v&Visit&Pu&Names&Tc&Eval&EndFrame&Site&DR&Ac&Gu&W).
assert(actual=u)by exact(Y07 _ _ actual u _ _ Pa Pu);subst actual.
exists after,u,uend,child,head,before,mark,packet,tx,log,buf,dir,floor,msg,fence,first,stop.
do 3(split;[assumption|]).
split;[exact(reached_trans _ _ _ _ _ _ To Visit)|].
do 3(split;[assumption|]).
split;[exact(YB7 u bs tx msg fence first owns _(fun b len Own=>or_introl Own)Gu)|].
do 7(split;[assumption|]).
destruct(W Q)as(Tables&Catalog).
split;[exact Tables|split;[exact Catalog|]].
assert(V:reached body sys Yce u)by exact(reached_trans _ _ _ _ _ _ Scope Visit).
split.
- pose proof Catalog as(_&_&_&_& (_&Account&_) &_).
pose proof Gu as(h&os&fs&ws&Ptr&_&Hi&_&_&_&_&_&_&Ts&_).
assert(Cap:forall hp,Yn u hp ->w2n hp<=scratchStart).
{ intros hp H;unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-;exact Hi. }
destruct(Yio0 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after u uend head child tx log dir _(Yic1 sys bo arr pl rows n bs cell Prior)D Out Sys U P Time Run Prior Cell At J(reached_trans _ _ _ _ _ _ To Visit)Eval Ac Q Ts Site Cap Account)as(Reads&Warm).
split;[exact(Warm msg Msg)|].
exact(Yirj head bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet)Tables Catalog(or_intror(conj eq_refl eq_refl))Room(YibA head dir _ tx Reads)(Warm msg Msg)).
- pose proof(evaluate_clock _ _ _ _ Call)as Earlier.
destruct(YhVB input ctxt s0 k lower out sys fin rv bs pl rows n bo arr cell ready u u uend child head D U P Out Sys Root Time Run Prior Cell Scope ltac:(lia)Pu eq_refl V Tc Ac Q Eval Site)as(_&Stack&_).
split;[exact Stack|].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root V)as Launch.
pose proof(reached_trans _ _ _ _ _ _ Root Scope)as Ready.
pose proof(YJ _ _(proj1 M)_ _ Ready)as Cr.
pose proof(YhV4 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv ready child D Out Sys U P Time Run Prior Cell Scope Ev)as Placed.
pose proof(YeV input ctxt s0 k _ _ ready(strlit "evm_empty")D Ready ltac:(cbn;auto))as Empty.
assert(St:Ya7 ready child rec)by exact(conj Ev(conj Cur(conj Empty Placed))).
pose proof(YeYX ready u child rec Cr Fr Gap St Pu)as Su.
pose proof(YgMe ready u child rec Cr Fr Gap Cur Pu)as Z.
destruct(YeFa input ctxt s0 k lower u uend child D Un Pn Launch Tc Ac Eval)as(en&mid&r&h&final&ret&En&EnFrame&Body&H&HFrame&_&_&Older).
assert(h=head)by exact(YXI sys h head(YJ _ _(proj1 M)_ _ Root) (reached_trans _ _ _ _ _ _ V H)(reached_trans _ _ _ _ _ _ V Site));subst h.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Launch)En)as Me.
assert(Se:Ya7 en child rec)by(change(Ya7(Yj en)child rec);now rewrite EnFrame).
assert(Qe:Ykr en child)by(change(Ykr(Yj en)child);now rewrite EnFrame).
assert(A:YF head child).
{ change(YF(Yj head)child);rewrite HFrame;exact(proj1(YdAr en mid child rec r Me Fr Gap Se Qe Body)). }
assert(Unique:forall ev,YF head ev ->ev=child).
{ intros ev Act;unfold YF in Act,A;rewrite A in Act;now injection Act. }
assert(HighWord:forall i,i=112 \/i=168 \/i=176 ->Yl head child i=Yl ready child i).
{ intros i Slot.
change(Yl(Yj head)child i=Yl ready child i);rewrite HFrame.
change(Yl mid child i=Yl ready child i);rewrite(Yirm i Slot en mid child rec r Me Fr Gap Se Qe Body).
change(Yl(Yj en)child i=Yl ready child i);rewrite EnFrame.
exact(Yirn i Slot ready u child rec Cr Fr Gap Cur Pu). }
assert(LowWord:forall i,i<=168 ->Yl head msg i=Yl ready msg i).
{ intros i I.
destruct(YeFZ input ctxt s0 k lower ready u D Un Pn Ready ltac:(lia)Pu)as(_&Old).
pose proof Gu as(hp&os&fs&ws&_&_&Cap&_&_&_&Size&Top&_).
change(w2n hp<=scratchStart)in Cap.
assert(B:w2n(msg+n2w i)%w<scratchStart).
{ rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
unfold Yl;rewrite(Older Q _ B);exact(Old _ B). }
split;[|split;[|split;[|split]]].
2:{ intros ev Act;rewrite(Unique ev Act),(HighWord 112(or_introl eq_refl));exact Link. }
2:{ destruct Recipient as(ptr&Low&High&Field).
exists ptr;split;[exact Low|split;[exact High|]].
rewrite LowWord by lia;exact Field. }
2:{ intros ev Act;rewrite(Unique ev Act).
unfold Yl in HighWord,LowWord;unfold Ybh,Y8.
rewrite !HighWord by lia;rewrite !LowWord by lia;exact Links. }
2:{ exists ready;split;[exact To|].
pose proof G as(hp&os&fs&ws&Ptr&_&Cap&_).
change(w2n hp<=scratchStart)in Cap.
destruct Se as(Act&Cont&Em&Place).
destruct(Yd8l en mid child rec r(cons(strlit "heap_ptr")nil)ltac:(vm_compute;reflexivity)Me Em Act Cont Fr Gap Qe Body)as(Keys&_).
assert(Ph:Yn head hp).
{ change(Yn(Yj head)hp);rewrite HFrame.
change(Yn mid hp);unfold Yn;rewrite Keys by(cbn;auto).
change(Yn(Yj en)hp);rewrite EnFrame.
change(Yn u hp);unfold Yn;now rewrite Names. }
pose proof(reached_trans _ _ _ _ _ _ Visit Site)as R.
pose proof(Ypg ready bs pl rows n bo arr tx log(builder buf)msg fence first owns(fun b len Own=>or_introl Own)G)as Gr.
pose proof(Ypg head bs pl rows n bo arr tx log(builder buf)msg fence first owns(fun b len Own=>or_introl Own)Tables)as Gh.
split.
{ refine(Y3L ready head bs pl rows n bo arr tx log(builder buf)msg fence first owns(YAr ready bs tx msg fence first owns G) (fun b len Own=>or_introl Own) (YbJ _ _ _ _ R)(QTX.reached_byte_order _ _ _ _ R)_).
intros a L EndAddr _ _.
destruct(YeFZ input ctxt s0 k lower ready u D Un Pn Ready ltac:(lia)Pu)as(_&Old).
rewrite(Older Q a ltac:(lia));apply Old;lia. }
split.
{ intros b0 len x Low Size Fit Inside.
pose proof G as(h0&_&_&_&_&_&Limit&_&TxRoom&FenceRoom&MsgRoom&HEnd&_).
change(w2n h0<=scratchStart)in Limit.
destruct(YeFZ input ctxt s0 k lower ready u D Un Pn Ready ltac:(lia)Pu)as(_&Old).
unfold YC in Inside;rewrite(Older Q x ltac:(lia));apply Old;lia. }
refine(Y8v ready head bs pl rows n bo arr tx log(builder buf)Gr Gh hp hp Ptr Ph(N.le_refl _) (YbJ _ _ _ _ R)(QTX.reached_byte_order _ _ _ _ R)_).
intros h a H0 L K;unfold Yn in Ptr,H0;rewrite Ptr in H0;injection H0 as<-.
destruct(YeFZ input ctxt s0 k lower ready u D Un Pn Ready ltac:(lia)Pu)as(_&Old).
rewrite(Older Q a ltac:(lia));apply Old;lia. }
intros ev Act;rewrite(Unique ev Act).
unfold Ybn;change(Yl head child 16)with(Yl(Yj head)child 16);rewrite HFrame.
change(Yl(Yj mid)child 16)with(Yl mid child 16);rewrite(YgMW en mid child rec r Me Fr Gap Se Qe Body).
change(Yl en child 16)with(Yl(Yj en)child 16);rewrite EnFrame.
change(Yl(Yj u)child 16)with(Yl u child 16);rewrite Z,Zero;reflexivity.
Qed.
End QciU.
Module QF0.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QdB QcD Qcb QEG QeD QT Qag Qcc Qln QQ0 Qan QQ Qai Qaf Qc4 QJ QeJ QlL QcXz Qcd Qfv QY QN QG Qt8 Qae.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Local Example tail_ts:keeps_key(strlit "ts")YeX4 YaA=true.
Proof. vm_compute;reflexivity. Qed.
Local Example system_accounts:keeps_key(strlit "bal_accounts")YhP body=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
  Lemma Yirp {F}(s:state 64 F)bo arr pl rows n bs cell:YbT s bo arr pl rows n bs cell ->YiB s(fun owner _ _=>Yn s owner).
Proof.
intros Prior hp dir H Name.
destruct(YhZt s bo arr pl rows n bs cell Prior hp dir H Name)as(h&ps&rs&zs&D&_&_&Lists).
exists h,ps,rs,zs;split;[exact D|].
split;[intros;exact H|split;[intros;exact H|]].
intros ad I k;exact(YE7 s(YRI hp) (fun _ _=>Yn s hp)ad _ _(fun _ _ _=>H) (Lists ad I k)).
Qed.
Theorem Yirq input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after launch tx:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbT sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys YaA after ->reached YaA after Yce launch ->FLOOKUP(globals launch)(strlit "ts")=Some(ValWord tx) ->Yn sys tx.
Proof.
intros D start Out To U P Cut Run Prior Cell Tail At Ts.
pose proof(YJ _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(reached_trans _ _ _ _ _ _ Out To))as C.
pose proof(proj1(forallb_forall _ _)miss_layout_keys(strlit "ts")ltac:(cbn;tauto))as Keys.
apply andb_true_iff in Keys as[Closed _].
rewrite(proj2(Yai _ _ Closed _ _ _ _(YJ _ _ C _ _ Tail)tail_ts At))in Ts.
pose proof Prior as(_&_&_&h&dir&_&_&_&_&_& (_&Account&_) &_).
assert(Name:FLOOKUP(globals after)(strlit "bal_accounts")=Some(ValWord dir)).
{ rewrite(proj2(Yai _ _(proj1 accounts_key_preserved)_ _ _ _ C system_accounts Tail));exact Account. }
destruct(Yic0 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after tx dir(fun owner _ _=>Yn sys owner)(Yirp sys bo arr pl rows n bs cell Prior)D Out To U P Cut Run Prior Cell Tail Ts Name)as(hp&ps&rs&zs& (_&_&_&_&Index&_) &Read&_).
destruct(YeDQ after hp dir ps rs Index)as(ks&ns&ord&pos&cap&Layout&End&Min&Cap&Sep).
apply(Read dir 88);left;exists ks,ns,ord,pos,cap.
exact(conj Layout(conj End(conj Min(conj Cap(conj Sep(or_introl(conj eq_refl eq_refl))))))).
Qed.
Lemma YF9(start sys:state 64 HostMemory.HostMemory)bs arr:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start body sys ->YdS start sys bs arr ->exists ws item,Yaz sys ws item.
Proof.
intros M B Root(hp&ws&item&H& (Low&_) &Cache&_).
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call sys)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(Qc4.fresh_tx_site_heap start sys Qc4.fresh_tx_call M B eq_refl Fresh)as(base&P&_&Hi&Al).
unfold Yn in H;rewrite H in P;injection P as<-.
exists ws,item,hp;refine(conj H(conj Al(conj Hi(conj _ Cache)))).
exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Low).
Qed.
  End QF0.
Module QT2.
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
Import QdB Qb2 Qel Qln Qab QlT QN Qat Qau Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qnq QlL Qms QxT Qfh.
Import QJE QsH QBR.
Import QnI QQ.
  Import QbO.
Lemma Yirr {F}(s t:state 64 F)dir bound hp top parts records zones ix:YdG s dir bound ->YcW s hp dir parts records zones ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq ix)) ->YaD s hp ix ->mapped s ->Yn t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) -> (forall c l,YeK s hp dir parts records zones c l \/YV ix c l ->forall a,YC c l a ->memory t a=memory s a) ->YdG t dir bound.
Proof.
intros(h&ps&rs&zs&Old&Read&Idx&Lists)D Name Ready M Ptr Grow Dom Byte A I Keep.
assert(h=hp)by(pose proof(proj1 D)as P;pose proof(proj1 Old)as H;unfold Yn in H,P;rewrite H in P;now injection P).
subst h.
set(req:=Yt6 s hp dir).
pose proof(YML _ _ _ _ _ _ Old)as Mini.
assert(Seen:YrD s dir(w2n hp)ps req zs ix).
{ exists hp;refine(conj Mini(conj _(conj Name Ready)));split.
- intros c l J;exact(proj2(proj2(Yn1 _ _ _ _ _ _ Mini c l J))).
- intros r N R c l J;exact(proj2(Ydo s hp r c l R J)). }
assert(W:forall c l,YeK s hp dir ps req zs c l ->forall a,YC c l a ->memory t a=memory s a).
{ intros c l J;exact(Keep c l(or_introl(YH0 _ _ _ _ _ _ _ _ _ _ D J))). }
destruct(YOw s t dir _ ps req zs ix hp top Seen M(proj1 D)Ptr Grow Dom Byte A I ltac:(intros c l[J|J];[exact(W c l J)|exact(Keep c l(or_intror J))]))as(stop&New&_&_&After).
exists stop,ps,req,zs;split;[exact New|].
refine(YhZR s t hp stop dir ps ps req zs bound ix Mini _ W Name I Ready After).
split;[|split;[exact Idx|]].
- intros c l J;exact(Read c l(YH0 _ _ _ _ _ _ _ _ _ _ Old J)).
- intros ad J;exact(Lists ad(J _ _ _ Old)).
Qed.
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
Import QbmM FrameIterationWork Qa4 Qc7 Qcm Qbq QaR QaH QJ QcWw Qfv QN.
Import Qac QeD Qag Qb2 Qb6 Qfh Qha Qel Qae Qat QQ Qab QoM QlT Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Example directory_checks:forallb(entry_ok(strlit "bal_accounts")YhP)(functions guestAst)=true/\ keeps_key(strlit "bal_accounts")YhP YR=true/\ forallb(entry_ok(Yag false)YhP)(functions guestAst)=true/\ keeps_key(Yag false)YhP YR=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qu4 QkO Q77 QlL Qms QxT QdB.
Lemma YXX {F}(s t:state 64 F)dir bound:Yj t=Yj s ->YdG s dir bound ->YdG t dir bound.
Proof.
intros Frame(hp&ps&rs&zs&D&Keep).
exists hp,ps,rs,zs;split;[exact(YuU s t hp dir ps rs zs Frame D)|].
change(YhZQ(Yj t)hp dir ps rs zs bound).
rewrite Frame;exact Keep.
Qed.
Lemma Yirs {F}(s:state 64 F)dir bound tx:YdG s dir(Yc2 bound tx) ->YdG s dir bound.
Proof.
intros(h&ps&rs&zs&D&Read&Idx&Lists).
exists h,ps,rs,zs;refine(conj D(conj _(conj _ _))).
- intros p k J;exact(proj2(Read p k J)).
- intros ix N R p k J;exact(proj2(Idx ix N R p k J)).
- intros ad J k;exact(YE7 s _ _ ad _ _(fun p l(Q:Yc2 bound tx p l)=>proj2 Q) (Lists ad J k)).
Qed.
  Theorem Yirt {F}(Live:state 64 F->Prop)(s:state 64 F)dir bound ceiling lower lo owns:mapped s ->Yfw dir lo ceiling owns s ->YiZ7 Live s dir ceiling lower lo owns ->YdG s dir bound ->forall x,live_history Live s x ->Yan Yar x=true ->lower<clock x ->YdG x dir bound.
Proof.
intros M Seed Writes Start x Past;induction Past as[|a b P IH Prefix On Run La Lb];intros Again Time.
- exact(YXX s(Yc9 s)dir bound eq_refl Start).
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock b<=clock a-1)in Le.
assert(Early:lower<clock a)by lia.
pose proof(YCt Live s dir ceiling lower lo owns M Seed Writes a P On Early)as Cover.
destruct(Writes a b Prefix P On Run Again Time La(Lb Again)Cover)as(hp&parts&records&zones&index&H&Cap& (h&Dir&_&Name&Ready) &Keep).
assert(h=hp)by(pose proof(proj1 Dir)as T;unfold Yn in T,H;rewrite H in T;now injection T).
subst h.
pose proof(path_mapped _ _ _ _ M(Ycl s a Prefix))as Ma.
destruct(YiZ6 a b hp(proj1 Ma)H Cap On Run)as(top&Pt&Grow&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
destruct directory_checks as(C&K&I&J).
exact(Yirr a b dir bound hp top parts records zones index(IH On Early)Dir Name Ready Ma Pt Grow D B(Yap _ _ C(YR,dec_clock a)(proj1 Ma)K _ _ Run) (Yap _ _ I(YR,dec_clock a)(proj1 Ma)J _ _ Run)Keep).
Qed.
End QT2.
Module QciV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qau Qat Qae QT.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import Qcy.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qb4k QzJ.
Import QaC Qb97 QnO Qf1 Qas.
  Lemma Yiru {F}(x:state 64 F)bs pl rows n bo arr tx log address builder msg fence first prior:Ysg x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->Yerc x log fence(w2n first-w2n fence).
Proof.
intros Live.
pose proof Live as(count&inners&N&_& (_&outer&_&_&_&Id& (_& (_&Slot) &_) &_) &Hist& (hp&old&fresh&warm&Lay) &_&Ext&Cv).
pose proof Lay as(H&Al&Lim&_).
destruct(Ext hp old fresh warm Lay)as(Group&_).
refine(Yf25 x bs pl rows n bo arr tx log address builder msg fence first prior(YS bs pl rows n bo arr tx log builder fence first)fence(w2n first-w2n fence) (fun _=>False)Live(ex_intro _ hp(ex_intro _ old(ex_intro _ fresh(ex_intro _ warm Lay)))) (or_intror(conj eq_refl eq_refl))_ ltac:(intros;contradiction)ltac:(intros;contradiction)).
intros rn i h r Name Lt T Ptr Ready No c k Seg.
rewrite N in Name;injection Name as<-.
destruct(Hist i Lt)as(t&key&val&Sl&_&_&Known);rewrite T in Sl;injection Sl as<-.
destruct Known as[(off&Io&_&S)|[Eq|Reg]].
- exfalso;apply No;exists off;split;[cbn in Io|-*;tauto|exact S].
- exfalso;apply No;exists 32;split;[cbn;auto|congruence].
- destruct(Cv _ Reg)as(q&I&E).
destruct(proj1 Group q(in_or_app _ _ _(or_introl I)))as(R&Apart).
assert(q=r)by exact(Ya9 x hp h q r R Ready E).
subst q;exact(Apart fence(w2n first-w2n fence)c k(or_intror(conj eq_refl eq_refl))Seg).
Qed.
Lemma Yirv {F}(x y:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames:YfZ bs pl rows n bo arr tx log buf msg fence first x frames ->YJW x y log ->YbG x msg ->YbG y msg.
Proof.
intros(_&_&_&addr&lo&prior&Low&State&Floor&Gap)Pass Warm.
pose proof(Yiru x bs pl rows n bo arr tx log addr(BuilderKeyBuffer buf)msg fence first prior State)as Group.
destruct State as(_&_&_&_&_&_& (hp&_&_&_&H&_&_&_&Tx&Fence&Msg&Fit&_&_&_&_&_&_&_&Bounds) &_).
pose proof(proj1(Bounds fence(w2n first-w2n fence) (or_intror(conj eq_refl eq_refl))))as Base.
assert(Below:forall q,Yn x q ->w2n fence+(w2n first-w2n fence)<=w2n q).
{ intros q Q;unfold Yn in H,Q;rewrite H in Q;injection Q as<-;lia. }
refine(Yr1 x y msg ltac:(pose proof(w2n_lt first);lia)_ Warm).
intros p I;apply(proj2(Pass fence(w2n first-w2n fence) (fun _=>False)Base ltac:(lia)Below Group)).
unfold YC in*;lia.
Qed.
End QciV.
Module QciW.
Import Q77 Qnp QBv QqU.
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
Import QfJ Qui Qbpu Qas Qdv Qa4 Qcm Qbq QaR QQ QaH Qac QJ Qab Qha QfY Qf1 Qnp QN Qco Q73.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QciV QcY2 Qlr Q0Q QBA QnO Qaa Qat FrameIterationWork.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yirw(head:S)msg high:=forall x y,Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->high+1<clock y ->YbG x msg ->YbG y msg.
Lemma Yirx(head:S)msg high:Yirw head msg high ->YbG head msg ->forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->high+1<clock x ->YbG x msg.
Proof.
intros Step Warm x Prefix;induction Prefix as[|a b P IH On E];intros Next Cut.
- exact Warm.
- pose proof(evaluate_clock _ _ _ _ E)as Bound;change(clock b<=clock a-1)in Bound.
exact(Step a b P On E Next Cut(IH On ltac:(lia))).
Qed.
Lemma Yiry(head last:S)ret high bs pl rows n bo arr tx log buf msg fence first floor(Live:S->Prop):mapped head ->YbX bs tx log bo arr floor ->evaluate(driver,head)=(Some(panSem.Return ret),last) ->high+1<=clock last ->Yirw head msg high ->YbG head msg -> (forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->high<=clock x ->live_history Live head x/\Yaw x) -> (forall a,YdU Live head a high ->exists frames,YfZ bs pl rows n bo arr tx log buf msg fence first a frames) ->YbG last msg.
Proof.
intros M Geo Run Cut Steps Warm Ready Storage.
destruct(Yh2s head last ret(proj1 M)Run)as(x&mid&ep&fin&Pr&On&Lt&Frame&Epi&Root&End).
destruct(Ready x Pr On ltac:(lia))as(Hist&Links).
assert(Age:high+1<=clock x)by lia.
destruct(Storage x(ex_intro _ x(conj Pr(conj On(conj Age(conj eq_refl Hist))))))as(frames&Store).
pose proof(path_mapped _ _ _ _ M(Ycl head x Pr))as Mx.
assert(Mid:mapped mid)by(change(mapped(Yj mid));now rewrite Frame).
pose proof(Ygs bs pl rows n bo arr tx log buf msg fence first x mid frames Frame Store)as St.
destruct(Yic5 mid ep bs pl rows n bo arr tx log buf msg fence first frames floor Mid Geo(Ycc x mid Frame Links)St Epi)as(_&_&_&_&Groups&_).
assert(W:YbG mid msg).
{ change(YbG(Yj mid)msg);rewrite Frame;exact(Yirx head msg high Steps Warm x Pr On ltac:(lia)). }
pose proof(Yirv mid ep bs pl rows n bo arr tx log buf msg fence first frames St Groups W)as Order.
unfold YbG;rewrite(f_equal(@memory _ _)End:memory last=memory fin),(YNY ep fin Root);exact Order.
Qed.
Lemma Yirz(last tailfin before:S)bs pl rows n bo arr tx log buf msg fence first packet stop:YlJ tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->Yj tailfin=Yj last ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->YbG last msg ->YbG before msg.
Proof.
intros(_&_&_&Write&_)End Room Size Warm.
refine(Yr1 tailfin before msg ltac:(pose proof(w2n_lt stop);lia)_ _).
- intros a H;apply Write;intros i Small E;subst a;unfold YC in H.
rewrite Yo in H by(pose proof(w2n_lt stop);lia);lia.
- change(YbG(Yj tailfin)msg);now rewrite End.
Qed.
End QciW.
Module QciX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QfJ QU QaF FrameIterationWork QQ QaH Qac Qb5 QJ QcB Qkq QN Qbs Qco.
Import Qbq Qb6 QaR Qa4 QbT Qkr QaB Qcn Qaf Qab Qao Qha Qlr Qcm Qa8 QdB Qau Qtr QcTK.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import HostMemory.
Import QciW QciV Q0Q QcY2 Qf1 Qdv QnO Qnp QdE Qas Qgj QfK Qtc.
Section Driver.
Local Abbreviation F:=HostMemory.HostMemory.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycr s.
Definition Y22(s:state 64 F)lower:=forall a b,reached driver s Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower<clock b ->YdU L s a(lower+1) ->L a ->L b ->forall frames,YfZ bs pl rows n bo arr tx log buf msg fence first a frames ->forall ep,evaluate(QdE.epilogue_call,a)=(None,ep) ->eval ep YlK=Some(ValWord(n2w 0)) ->reached Ybo a Ygg ep ->evaluate(Ygg,ep)=(None,b) ->YbG ep msg ->YbG b msg.
Definition Yis0(s:state 64 F)lower:=forall a b(op:word 8),YxS L s a b lower ->reached driver s Yz a ->eval a Yaq=Some(ValWord(w2w op)) -> ~Yfd a op ->evaluate(Yz,a)=(None,b) ->lower<clock b ->YdU L s a(lower+1) ->L a ->L b ->YbG a msg ->YbG b msg.
Theorem Yis1(s:state 64 F)high:let lower:=high+1 in mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->L s ->Y2d bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s high ->YbX bs tx log bo arr floor -> (forall a,YdU L s a high ->exists frames,YfZ bs pl rows n bo arr tx log buf msg fence first a frames) ->Y22 s lower ->Yis0 s lower ->Yirw s msg high.
Proof.
intros lower M Own Room Init Sites Geo Storage Child Other pre y Prefix On0 Iter On Cut Warm.
pose proof(evaluate_clock _ _ _ _ Iter)as ClockBound;change(clock y<=clock pre-1)in ClockBound.
pose proof(Yil7 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s high M Own Room Init Sites)as Heads.
destruct(Heads pre Prefix On0 ltac:(lia))as(History&Old).
destruct(Heads y(prefix_next s pre y Prefix On0 Iter)On ltac:(lia))as(_&Next).
assert(Gf:forall x y0,Yj y0=Yj x ->G x ->G y0).
{ intros x y0 E(R&W);split;[exact(Ygz x y0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Ycc x y0 E W). }
assert(Lf:forall x y0,Yj y0=Yj x ->L x ->L y0).
{ intros x y0 E(R&ev&rec&Fr&Low&Gap&Stack);split;[exact(Gf x y0 E R)|exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(Ya7(Yj y0)ev rec);now rewrite E]]]]. }
destruct(Yfe _ On0)as(w0&Guard0&NZ&Pos0).
assert(Above:lower+1+1<=clock pre)by(unfold lower;lia).
pose proof(Lf pre(dec_clock pre)eq_refl Old)as Before.
pose proof(reached_child _ _ _ _ _ _(Ycl s pre Prefix)(while_body_run _ _ _ w0 Guard0 NZ Pos0))as At.
destruct(YiQf driver s(dec_clock pre)y(YJ _ _(proj1 M)_ _ At)At Iter)as[(mid&fin&Site&_&Done&Frame&End& ->)|(pc&out&Site&Body& -> &Pc&NC)].
+assert(Origin:YdU L s mid(lower+1))by(exists pre;exact(conj Prefix(conj On0(conj Above(conj Frame History))))).
assert(Orig:YdU L s mid high)by(exists pre;refine(conj Prefix(conj On0(conj _(conj Frame History))));lia).
destruct(Storage mid Orig)as(frames&Head).
pose proof(Lf pre mid Frame Old)as LM.
assert(Wmid:YbG mid msg)by(change(YbG(Yj mid)msg);now rewrite Frame).
pose proof(path_mapped _ _ _ _ M Site)as Mm.
destruct(Yetv mid fin Done End)as(ep&_&Epi&Exit).
destruct(Yic5 mid ep bs pl rows n bo arr tx log buf msg fence first frames floor Mm Geo(proj2(proj1 LM))Head Epi)as(_&_&_&_&Groups&_).
pose proof(Yirv mid ep bs pl rows n bo arr tx log buf msg fence first frames Head Groups Wmid)as Wep.
change(YbG fin msg).
destruct Exit as[(_&Root)|(Kind&Path&Arm)].
*unfold YbG;rewrite(YNY _ _ Root);exact Wep.
*exact(Child mid fin Site Done End Cut Origin LM(Lf(YcU(dec_clock pre)fin(strlit "done"))fin eq_refl Next)frames Head ep Epi Kind Path Arm Wep).
+set(a:=Ybj(YaX(dec_clock pre))pc)in*.
pose proof(Lf(dec_clock pre)a eq_refl Before)as La;destruct(YT9 a out Body)as(op&Fetch).
assert(Origin:YdU L s a(lower+1))by(exists pre;exact(conj Prefix(conj On0(conj Above(conj eq_refl History))))).
change(YbG out msg).
destruct(classic(Yfd a op))as[Test|No].
*pose proof La as(Ga&ev&rec&Fr&Low&Gap&St).
pose proof(proj1(proj1 Ga))as(hp&os&fs&ws0&Ptr&_&Max&_&_&_&Msg&Bound&_).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YGU a out ev rec hp op Test Fetch Ma Fr Low Gap St Ptr Max Body)as(S&K&W).
apply(Yr1 a out msg ltac:(pose proof(w2n_lt hp);lia));[|exact Warm].
intros p[_ Hi];apply W;lia.
*assert(Edge0:YxS L s a out lower).
{ exists pre,pc;exact(conj Prefix(conj History(conj On0(conj Iter(conj On(conj Cut(conj eq_refl(conj Pc NC)))))))). }
exact(Other a out op Edge0 Site Fetch No Body Cut Origin La(Lf(Yks(dec_clock pre)out pc)out eq_refl Next)Warm).
Qed.
End Driver.
End QciX.
Module QciY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaF FrameIterationWork QQ QaH Qac Qb5 QJ QcB QN Qbs Qco.
Import Qbq QaR Qa4 QY Qab Qao Qha Qlr Qcm Qa8 QdB Qau.
Import SourceSemantics.
Import HostMemory.
Import Qcck Qdv Q0J QbVc QbVh Qgw QG Qgu Qag Qa7 Qayy Qzm Qay Qby QbEC Qgr Qtr.
Open Scope N_scope.
Local Example tload_keeps_bs:keeps_key(strlit "bs")Ydx Yz=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi.
Import HostMemory.
Import Qcck Qdv Q0J QbVc QbVh Qgw QG Qgu.
Import Qccl QcSE Qgx QeO QmB BBCopy QhP Qai Qan Qgk.
Import Qd0 QcL2 QbOZ QbB4 QbN QbW Qaw Qbz QbE Qar Qci Qtr.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QciX QnO QcKW.
Section Regions.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycr s.
Definition Yis2(s:state 64 HostMemory.HostMemory)lower:=forall a b(op:word 8),YxS L s a b lower ->reached driver s Yz a ->eval a Yaq=Some(ValWord(w2w op)) -> ~Yfd a op ->~Yk3 op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)YfS -> ~List.In(w2n op)Yn5 ->evaluate(Yz,a)=(None,b) ->lower<clock b ->YdU L s a(lower+1) ->L a ->L b ->YbG a msg ->YbG b msg.
Definition Yis3(s:state 64 HostMemory.HostMemory)lower:=forall a b(op:word 8),YxS L s a b lower ->reached driver s Yz a ->eval a Yaq=Some(ValWord(w2w op)) -> ~Yfd a op ->~Yk3 op ->w2n op<>64 ->w2n op<>92 ->YH7(w2n op) ->evaluate(Yz,a)=(None,b) ->lower<clock b ->YdU L s a(lower+1) ->L a ->L b ->YbG a msg ->YbG b msg.
Theorem Yis4 input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n YG<=w2n arr+128 ->w2n arr+128<=w2n tx ->YkO head lower L -> (forall x,live_history L head x ->Yan Yar x=true ->lower+1<=clock x ->YhT start head bs pl rows n bo arr tx log buf msg fence first L x) ->Yis2 head lower ->Yis3 head lower.
Proof.
intros D start M U P Root Low Floor Fuel Heads Write.
intros a b op Edge0 At Fetch No Ar Hash Temp Cases E Time Origin Live Next Bound.
destruct(classic(List.In(w2n op)YfS))as[Writer|Reader].
{ destruct(classic(List.In(w2n op)Yn5))as[InLog|Other].
2:{ exact(Write a b op Edge0 At Fetch No Ar Hash Temp Writer Other E Time Origin Live Next Bound). }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &_) & ((_&Full) &Floors&_) &_).
assert(Chain:YaH pre ev rec tail)by exact(conj(proj1(proj1 X))(conj(proj1(proj2(proj1 X)))Spill)).
destruct(Full ev rec tail Chain)as((l&Inv) &_).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Logs:YN7(Yj a)ev rec l)by(rewrite Eq;exact(YfzX pre ev rec tail l Fr Inv)).
pose proof(Yi1g pre a ev msg _(f_equal(@memory 64 _)Eq) (Floors ev rec tail Chain ev rec(or_introl eq_refl)) (proj2(proj1 Logs)))as After.
pose proof(proj1(YHu start a pre(proj1 M)Site Eq(Fuel pre Prefix On Cut History a op Eq At Fetch(or_intror(or_intror InLog)))))as Copy.
pose proof(Ymi start pre Yb8 lower M(Yac guestAst _ s0 D)U P eq_refl(reached_trans _ _ _ _ _ _ Root(Ycl head pre Prefix))ltac:(lia))as A.
assert(Arena:YZ a)by(change(YZ(Yj a));now rewrite Eq).
assert(Entry:YaB a ev rec)by(change(YaB(Yj a)ev rec);now rewrite Eq).
assert(Bf:Yae a ev)by(change(Yae(Yj a)ev);now rewrite Eq).
assert(Range:160<=w2n op<=164)by(destruct InLog as[H|[H|[H|[H|[H|[]]]]]];lia).
pose proof(proj1(proj1(proj1 Live)))as(hp&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Fst&LimitHp&_).
change(w2n hp<=scratchStart)in Max.
assert(Storage:YHm a ev l hp(fun x=>w2n x+8<=w2n msg+176)).
{ change(YN7 a ev rec l)in Logs.
destruct Logs as((_&l' &data&n0&cap&Slot&Vec&Min&High&Pos&Fit&End&_) &_&Addr).
rewrite Addr in Slot;injection Slot as<-.
exists data,n0,cap;refine(conj Ptr(conj Max(conj Vec(conj Pos(conj Fit(conj Min(conj High(conj End _)))))))).
intros c Small;split;[lia|left].
destruct(N.lt_ge_cases(w2n data)scratchStart)as[Heap|Scratch];[|lia].
specialize(After l data Addr(proj1 Vec)Heap);lia. }
destruct(Yi36 start a b ev rec l(w2n op)hp _ Storage M Site Range Fetch(path_mapped _ _ _ _ M Site)Fr Gap Entry Logs Bf Arena Copy E)as(_&_&_&W&_).
refine(Yr1 a b msg ltac:(pose proof(w2n_lt first);lia)_ Bound).
intros x[_ Hi];exact(W x Hi). }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
pose proof(proj1(proj1(Heads pre History On Cut)))as Bank.
assert(Kind:Ynd a(w2n op)).
{ unfold Ynd.
destruct Cases as[Bad|[Ranges|[LoadOp|[HashOp|[Ret|Rev]]]]].
- contradiction.
- destruct(YHu start a pre(proj1 M) (reached_trans _ _ _ _ _ _ Root At)Eq(Fuel pre Prefix On Cut History a op Eq At Fetch(or_introl Ranges)))as(Copy&Store).
assert(Split:(w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) \/ (w2n op=82 \/w2n op=83)).
{ cbn in Ranges;intuition congruence. }
destruct Split as[C|S];[right;left;exact(conj C Copy)|right;right;right;right;exact(conj S Store)].
- right;right;now left.
- now left.
- right;right;right;left;exists false;exact Ret.
- right;right;right;left;exists true;exact Rev. }
pose proof Live as((((hp&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Fst&LimitHp&_) &_) &_) &Stack).
destruct(YiMv input ctxt s0 k head pre a b lower(w2n op)hp D M U P Root At Prefix Cut Eq Bank Ptr Max Stack Kind Fetch E)as(_&_&W).
refine(Yr1 a b msg ltac:(pose proof(w2n_lt first);lia)_ Bound).
intros x[Lo Hi];apply W;lia.
Qed.
Theorem Yis5 input ctxt s0 k s lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start driver s ->Yif start pl ->w2n pl<=w2n arr+128 ->w2n(YD bs)+64<=w2n arr+128 ->YbX bs tx log bo arr floor ->Yis3 s lower ->Yis0 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower.
Proof.
intros D start M Head Digit Pl KeyEnd(Bl&End&Gap&Arr&Floor)Writers.
intros a b op Edge0 At Fetch No Call Cut Origin Live Next Bound.
pose proof(reached_trans _ _ _ _ _ _ Head At)as Site.
pose proof Live as(((Reg&_) &_) &Stack).
destruct Reg as(hp&os&fs&warm&H&Al&Max&BL&TL&MF&Fst&LimitHp&Bs&_).
change(w2n hp<=scratchStart)in Max.
destruct(classic(Yk3 op))as[Ar|Ar].
{ destruct(YgJw input ctxt s0 k a b op pl D M Site Ar Fetch Call Digit Stack)as(_&_&_&_&W).
refine(Yr1 a b msg ltac:(pose proof(w2n_lt first);lia)_ Bound).
intros x[Lo Hi];apply W;lia. }
destruct(N.eq_dec(w2n op)64)as[Hash|Hash].
{ change(eval a Yaq=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Hash in Fetch.
destruct Stack as(ev&rec&Fr&Small&Space&St).
destruct(YgJm start a b ev rec _ bs M Site ancestor_byte_checked Fetch Fr Small Space St Bs ltac:(lia)Call)as(_&_&W).
refine(Yr1 a b msg ltac:(pose proof(w2n_lt first);lia)_ Bound).
intros x[Lo Hi];apply W;[right|];lia. }
destruct(N.eq_dec(w2n op)92)as[Temp|Temp].
2:{ exact(Writers a b op Edge0 At Fetch No Ar Hash Temp(YgBF a op Ar Hash Temp No)Call Cut Origin Live Next Bound). }
unfold w2w in Fetch;rewrite Temp in Fetch.
destruct Stack as(ev&rec&Fr&Small&Space&St).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YLM input ctxt s0 k a D Site)as(bs0&kb&A&B&Key&Before).
rewrite Bs in B;injection B as<-.
assert(Sk:forall q u,reached Yz a q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros q u R;destruct(Yk1 input ctxt s0 k a q u D Site R)as(b' &B' &K').
rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ma)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as<-;exact K'. }
destruct(Y9d input ctxt s0 k a b ev rec kb(YD bs)D Site Fetch Fr Small Space St Key Sk ltac:(lia)ltac:(lia)Call)as(_&_&W).
refine(Yr1 a b msg ltac:(pose proof(w2n_lt first);lia)_ Bound).
intros x[Lo Hi];apply W;[unfold YUZ;lia|lia].
Qed.
End Regions.
End QciY.
Module QciZ.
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
Import Qccm QcJw QcRx.
Import QZ Qan Qccn Qcco.
Import Qd0 QfJ QeO Qgw Qas Qdv QbW QdU QaF FrameIterationWork Qa4 QbN QaG QmH QaR QaH Qbz Qiv Qai Qb5 Qo9 Qcn QJ Qab Qaj Qccj Qccp Qlr QhP Qha Qlq QcB Qkq QY QN Qat Qau QG Qa3 Qco Qad.
Import Qzy Qay.
Import QmB BBCopy QbE.
Import QdA Qki Qja QjB QaC QT1 Qao Qtr QciY QnO.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section Regions.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycr s.
Definition Yis6(s:state 64 HostMemory.HostMemory)lower:=forall a b(op:word 8),YxS L s a b lower ->reached driver s Yz a ->eval a Yaq=Some(ValWord(w2w op)) -> ~Yfd a op ->~Yk3 op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)YfS -> ~List.In(w2n op)Yn5 ->evaluate(Yz,a)=(None,b) ->lower<clock b ->YdU L s a(lower+1) ->L a ->L b ->YbG a msg ->w2n op<>93 ->YbG b msg.
Theorem history_tstore_sites input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in(forall p len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->reached QG.entry_call start driver head ->w2n(YD bs)+64<=w2n arr+128 ->YbX bs tx log bo arr floor -> (forall x,live_history L head x ->Yan Yar x=true ->lower+1<=clock x ->YhT start head bs pl rows n bo arr tx log buf msg fence first L x) ->Yis6 head lower ->Yis2 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start Sub Root Key(Bl&End&Gap&Arr&Floor)Heads Sites.
intros a b op Edge0 At Fetch No Ar Hash Temp Writer Other E Time Origin Live Next Bound.
destruct(N.eq_dec(w2n op)93)as[Store|Miss].
2:{ exact(Sites a b op Edge0 At Fetch No Ar Hash Temp Writer Other E Time Origin Live Next Bound Miss). }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&_) &_) &_&_&Journal).
destruct(YaL _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:YaB a ev rec)by(change(YaB(Yj a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Ygz a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycc a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya7(Yj pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(Tables&_&_&_&_&_&_&J&Cap).
unfold w2w in Fetch;rewrite Store in Fetch.
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h&os&fs&ws0&Ptr&_&Max&_&Tf&Fm&Mf&Fh&_).
refine(Yr1 a b msg ltac:(pose proof(w2n_lt first);lia)_ Bound).
intros x[Lo Hi].
assert(Mode:journal_word a bs tx log msg fence first x).
{ exists owns,fence,(w2n first-w2n fence).
split;[exact R|split;[exact(Sub _ _(or_intror(conj eq_refl eq_refl)))|split;[right;split;[lia|left;lia]|]]].
unfold YC;lia. }
exact(transient_packet_observe input ctxt s0 k a b ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first x D(reached_trans _ _ _ _ _ _ Root At)Fetch E Entry Fr Space Tables Bl ltac:(lia)J Cap Mode).
Qed.
Definition Yis7(s:state 64 HostMemory.HostMemory)lower:=forall a b(op:word 8),YxS L s a b lower ->reached driver s Yz a ->eval a Yaq=Some(ValWord(w2w op)) -> ~Yfd a op ->~Yk3 op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)YfS -> ~List.In(w2n op)Yn5 ->evaluate(Yz,a)=(None,b) ->lower<clock b ->YdU L s a(lower+1) ->L a ->L b ->YbG a msg ->w2n op<>93 ->w2n op<>71 -> (forall ev,YF a ev ->YuL(w2w op)<=Ybn a ev 16/\0<Ybn a ev 16) ->Yx a<>Yx s ->YbG b msg.
Theorem history_self_sites input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower -> (forall p len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->reached QG.entry_call start driver head ->w2n(YD bs)+64<=w2n arr+128 ->YbX bs tx log bo arr floor ->w2n YG<=w2n bs ->YjB head msg owns -> (forall ev,YF head ev ->Ybn head ev 16=0) -> (forall x,live_history L head x ->Yan Yar x=true ->lower+1<=clock x ->YhT start head bs pl rows n bo arr tx log buf msg fence first L x) ->Yis7 head lower ->Yis6 head lower.
Proof.
intros D start U P Sub Root Key(Bl&End&Gap&Arr&Floor)Sponge Query EmptyHead Heads Sites.
intros a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss.
destruct(N.eq_dec(w2n op)71)as[Byte|Missing].
2:{ assert(Ne:w2n op<>74)by(intro Yes;apply NotAr;right;rewrite Yes;cbn;auto).
assert(Operands:forall ev,YF a ev ->YuL(w2w op)<=Ybn a ev 16/\0<Ybn a ev 16).
{ intros ev Active;destruct(Yeqx a op ev No Active)as(Enough&Empty).
split;[exact Enough|].
destruct(N.eq_dec(Ybn a ev 16)0)as[Zero|Pos];[|lia].
destruct(Empty Zero)as[Same|[Bad|[]]];congruence. }
refine(Sites a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Missing Operands _).
intro Same;pose proof(f_equal snd Same:globals a=globals head)as Gl;pose proof(f_equal fst Same:memory a=memory head)as Mem.
destruct Live as(_&ev&rec&Fr&Small&Space&St).
pose proof(proj1 St)as Ev;pose proof(proj2(Operands ev Ev))as Positive.
assert(EvH:YF head ev)by(unfold YF;now rewrite<-Gl).
specialize(EmptyHead ev EvH);unfold Ybn,Yl in Positive,EmptyHead;rewrite Mem,EmptyHead in Positive;lia. }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_) &Keys) &_&Targets&Journal).
destruct(YaL _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:YaB a ev rec)by(change(YaB(Yj a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Ygz a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycc a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya7(Yj pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(Tables&_).
pose proof(YvB a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Tables(proj2(proj1 Live))ltac:(lia))as Ix.
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaH pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
assert(Target:YjA bs tx msg fence first pre ev).
{ destruct(classic(YtU pre ev rec tail))as[Saved|Missing].
- exact(YuP pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(Yu2 head pre bs tx msg fence first ev owns Query(proj1(proj1(proj1 Pre))) (Yu3 head bs msg pre ev rec tail(proj1 Targets)Chain Missing)). }
unfold w2w in Fetch;rewrite Byte in Fetch.
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h&os&fs&ws0&Ptr&_&Max&_&Tf&Fm&Mf&Fh&_).
refine(Yr1 a b msg ltac:(pose proof(w2n_lt first);lia)_ Bound).
intros addr[Low High];change(w2n Yy)with scratchStart in Max.
assert(Watch:exists c len,owns c len/\YC c len addr).
{ exists fence,(w2n first-w2n fence);split;[exact(Sub _ _(or_intror(conj eq_refl eq_refl)))|unfold YC;lia]. }
refine(history_selfbalance_cell input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D U P(reached_trans _ _ _ _ _ _ Root At)Fetch E ltac:(lia)Entry Fr Space Ix(YfA bs tx msg fence first pre a ev Eq Target)Sponge owns R addr ltac:(lia)ltac:(lia)_).
exact Watch.
Qed.
Definition Yis8(s:state 64 HostMemory.HostMemory)lower:=forall a b(op:word 8),YxS L s a b lower ->reached driver s Yz a ->eval a Yaq=Some(ValWord(w2w op)) -> ~Yfd a op ->~Yk3 op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)YfS -> ~List.In(w2n op)Yn5 ->evaluate(Yz,a)=(None,b) ->lower<clock b ->YdU L s a(lower+1) ->L a ->L b ->YbG a msg ->w2n op<>93 ->w2n op<>71 -> (forall ev,YF a ev ->YuL(w2w op)<=Ybn a ev 16/\0<Ybn a ev 16) ->Yx a<>Yx s ->~((w2n op=49 \/w2n op=63 \/w2n op=59) \/w2n op=60) ->YbG b msg.
Theorem history_account_sites input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n(YD bs)+64<=w2n arr+128 ->YbX bs tx log bo arr floor -> (forall p len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->panSem.code start=Yi ->YkO head lower L -> (forall x,live_history L head x ->Yan Yar x=true ->lower+1<=clock x ->YhT start head bs pl rows n bo arr tx log buf msg fence first L x) ->Yis8 head lower ->Yis7 head lower.
Proof.
intros D start U P Root Key(_&JL&BO&Arr&_)Sub CodeStart Fuel Heads Sites.
intros a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self Operands Diff.
destruct(classic(((w2n op=49 \/w2n op=63 \/w2n op=59) \/w2n op=60)))as[Kind|Else].
2:{ exact(Sites a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self Operands Diff Else). }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &Keys) & (Full&Pack&Owned&_) &Targets&Journal).
destruct(YaL _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:YaB a ev rec)by(change(YaB(Yj a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Ygz a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycc a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya7(Yj pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_&Sponge&Bl&End& (e&r&aa&ak&_&_&_&Links) &Core&_&Jname&_).
pose proof Links as((EvA&_) &T&_).
pose proof(proj1(proj1 Entry))as Active.
unfold YF in EvA,Active;rewrite Active in EvA;injection EvA as<-.
pose proof T as(ptr&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(YfP input ctxt s0 k a bs tx D(reached_trans _ _ _ _ _ _ Root At)Bs Ts Fit ltac:(lia))as Order.
pose proof(YgQ a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaH pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&Xi) &_).
pose proof(Ygk pre a root stack ev rec tail l Nest(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(Yg6 start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(YiH pre a bs tx msg fence first _(f_equal(@memory 64 _)Eq) (f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.
assert(Copy:w2n op=60 ->Yer a).
{ intro Code;exact(proj1(YHu start a pre CodeStart(reached_trans _ _ _ _ _ _ Root At)Eq(Fuel pre Prefix On Cut History a op Eq At Fetch(or_intror(or_introl Code))))). }
assert(BufA:Yae a ev)by(change(Yae(Yj a)ev);now rewrite Eq).
unfold w2w in Fetch.
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h&os&fs&ws0&Ptr&_&Max&_&Tf&Fence0&Mf&Fh&_).
refine(Yr1 a b msg ltac:(pose proof(w2n_lt first);lia)_ Bound).
intros addr[Low High];change(w2n Yy)with scratchStart in Max.
assert(Watch:exists c len,owns c len/\YC c len addr).
{ exists fence,(w2n first-w2n fence);split;[exact(Sub _ _(or_intror(conj eq_refl eq_refl)))|unfold YC;lia]. }
refine(history_account_cell input ctxt s0 k a b(w2n op)lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak D Kind Copy BufA(reached_trans _ _ _ _ _ _ Root At)U P Sponge Nest Xa Res Handles(proj2 Links)Fetch E ltac:(lia)Order addr ltac:(lia)ltac:(lia)_).
split;[reflexivity|exists owns;split;[exact R|split;[lia|exact Watch]]].
Qed.
End Regions.
End QciZ.
Module Qcia.
Import Qfg QaQ.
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
Import Qccm.
Import Qccn.
Import Qd0 QfJ QeO Qgw Qas Qdv QbW QdU QaF FrameIterationWork Qa4 QbN QaG QmH QaR QaH Qbz Qiv Qai Qb5 Qcn QJ Qab Qaj Qccp Qlr QhP Qha QcB Qkq QY QN Qat Qau QG Qa3 Qco.
Import Qzy Qay.
Import BBCopy QbE.
Import QlH Qf1 Qccs QdA Qki Qja QjB QaC QaQ Qud Qah QeP Qao Qtr QdX QciY QnO.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QciZ Qat.
Definition Yis9(msg p:word 64)(n:N):=p=msg/\n=176.
Lemma YisA {F}(s:state 64 F)bs tx msg fence first owns:Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->Y7 s bs tx msg fence first(Yis9 msg).
Proof.
intros(h&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm& (Gr&Pairs) &ND&Bounds)Own.
pose proof(Bounds _ _ Own)as(Min&_).
exists h,os,fs,ws;do 13(split;[assumption|]).
split;[split;[|exact Pairs]|split;[exact ND|intros b k[-> ->];lia]].
intros r I;destruct(Gr r I)as(R&Ap);split;[exact R|intros b k c l[-> ->]P].
pose proof(Ap _ _ c l Own P);unfold YU in*;lia.
Qed.
Section Regions.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycr s.
Definition YisB(s:state 64 HostMemory.HostMemory)lower:=forall a b(op:word 8),YxS L s a b lower ->reached driver s Yz a ->eval a Yaq=Some(ValWord(w2w op)) -> ~Yfd a op ->~Yk3 op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)YfS -> ~List.In(w2n op)Yn5 ->evaluate(Yz,a)=(None,b) ->lower<clock b ->YdU L s a(lower+1) ->L a ->L b ->YbG a msg ->w2n op<>93 ->w2n op<>71 -> (forall ev,YF a ev ->YuL(w2w op)<=Ybn a ev 16/\0<Ybn a ev 16) ->Yx a<>Yx s ->~((w2n op=49 \/w2n op=63 \/w2n op=59) \/w2n op=60) ->w2n op<>85 ->YbG b msg.
Theorem YisC input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n(YD bs)+64<=w2n arr+128 ->YbX bs tx log bo arr floor ->YjB head msg owns -> (forall p len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->panSem.code start=Yi ->Yrp start(lower+1) -> (forall x,live_history L head x ->Yan Yar x=true ->lower+1<=clock x ->YhT start head bs pl rows n bo arr tx log buf msg fence first L x) -> (forall a,YdU L head a lower ->exists frames,YfZ bs pl rows n bo arr tx log buf msg fence first a frames) ->YisB head lower ->Yis8 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start U P Root Key(_&JL&BO&Arr&_)Query Sub CodeStart Lights Heads Stored Sites.
intros a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self Operands Diff Else.
destruct(N.eq_dec(w2n op)85)as[Yes|No85].
2:{ exact(Sites a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self Operands Diff Else No85). }
destruct Lights as(_&_&_&_&_&Ready&_).
pose proof(Yijk start head a b L lower op 85 _ Root(fun x Past On Cut=>proj1(proj1(Heads x Past On Cut)))Ready Edge0 At Fetch No Writer E Yes)as Memory.
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &Keys) & (Full&Pack&Owned&_) &Targets&Journal).
destruct(YaL _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:YaB a ev rec)by(change(YaB(Yj a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Ygz a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycc a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya7(Yj pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_&Sponge&Bl&End& (e&r&aa&ak&_&_&_&Links) &Core&_&Jname&_).
pose proof Links as((EvA&_) &T&_).
pose proof(proj1(proj1 Entry))as Active.
unfold YF in EvA,Active;rewrite Active in EvA;injection EvA as<-.
pose proof T as(ptr&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(YfP input ctxt s0 k a bs tx D(reached_trans _ _ _ _ _ _ Root At)Bs Ts Fit ltac:(lia))as Order.
pose proof(YgQ a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaH pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&Xi) &_).
pose proof(Ygk pre a root stack ev rec tail l Nest(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
assert(BufA:Yae a ev)by(change(Yae(Yj a)ev);now rewrite Eq).
unfold w2w in Fetch.
pose proof(proj1(proj1(proj1 Live)))as R.
rewrite Yes in Fetch.
assert(Here:YdU L head a lower)by(exists pre;exact(conj Prefix(conj On(conj Cut(conj Eq History))))).
destruct(Stored a Here)as(frames&Storage).
assert(Target:YjA bs tx msg fence first pre ev).
{ destruct(classic(YtU pre ev rec tail))as[Saved|Missing].
- exact(YuP pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(Yu2 head pre bs tx msg fence first ev owns Query(proj1(proj1(proj1 Pre))) (Yu3 head bs msg pre ev rec tail(proj1 Targets)Chain Missing)). }
pose proof(YisA a bs tx msg fence first owns R(Sub _ _(or_intror(conj eq_refl eq_refl))))as Reg.
assert(Away:Yf5(Yis9 msg)a).
{ intros ws0 it H p len[-> ->]c size Seg.
destruct(proj1 Storage)as(ws1&other&Gaps&_&H1&_).
destruct(live_cache_unique a ws0 it ws1 other H H1)as(-> & ->).
exact(proj2(proj2(Gaps c size Seg))). }
refine(Yr1 a b msg ltac:(pose proof(w2n_lt first);lia)_ Bound).
intros addr WordIn.
refine(history_store_dispatch_region input ctxt s0 k(lower+1)a b ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak frames(Yis9 msg)D(reached_trans _ _ _ _ _ _ Root At)Fetch E Xa Fr Space(proj2 Links)_ _(proj2(proj1 Live)) (YfA bs tx msg fence first pre a ev Eq Target)ltac:(lia) (Memory ev rec Entry Fr Space)BufA Bl _ End Storage Reg Away ltac:(intros p len0[-> ->];right;lia)Sponge(Yex b bs tx msg fence first _ owns(proj1(proj1(proj1 Next)))Sub)msg 176 addr(conj eq_refl eq_refl)ltac:(lia)WordIn).
{ intros p0 s1 f args body ls sh Ok Get Call Ent Cut1;exact(U p0 s1 f args body ls sh Ok Get Call Ent ltac:(lia)). }
{ intros tag st scratch frame Reach Cut1;exact(P tag st scratch frame Reach ltac:(lia)). }
exact(Ywt input ctxt s0 k a bs tx log D(conj CodeStart(Qah.YQ _ _ _ D)) (reached_trans _ _ _ _ _ _ Root At)Bs Ts Jname Fit).
Qed.
End Regions.
End Qcia.
Module Qcib.
Import Qfg.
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
Import Qccm.
Import Qccn.
Import Qd0 QfJ QeO Qgw Qas Qdv QbW QdU QaF FrameIterationWork Qa4 QbN QaG QmH QaR QaH Qbz Qiv Qai Qb5 Qcn QJ Qab Qaj Qccp Qlr QhP Qha QcB Qkq QY QN Qau QG Qa3 Qco.
Import Qzy Qay.
Import BBCopy QbE.
Import Qccr QlH Qf1 QdA QaC Qao Qtr QciY QnO.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QciZ.
Import Qcia.
Section Regions.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycr s.
Definition YisD(s:state 64 HostMemory.HostMemory)lower:=forall a b(op:word 8),YxS L s a b lower ->reached driver s Yz a ->eval a Yaq=Some(ValWord(w2w op)) -> ~Yfd a op ->~Yk3 op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)YfS -> ~List.In(w2n op)Yn5 ->evaluate(Yz,a)=(None,b) ->lower<clock b ->YdU L s a(lower+1) ->L a ->L b ->YbG a msg ->w2n op<>93 ->w2n op<>71 -> (forall ev,YF a ev ->YuL(w2w op)<=Ybn a ev 16/\0<Ybn a ev 16) ->Yx a<>Yx s ->~((w2n op=49 \/w2n op=63 \/w2n op=59) \/w2n op=60) ->w2n op<>85 ->w2n op<>84 ->YbG b msg.
Theorem YisE input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n(YD bs)+64<=w2n arr+128 ->YbX bs tx log bo arr floor -> (forall p len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) -> (forall x,live_history L head x ->Yan Yar x=true ->lower+1<=clock x ->YhT start head bs pl rows n bo arr tx log buf msg fence first L x) -> (forall a,YdU L head a lower ->exists frames,YfZ bs pl rows n bo arr tx log buf msg fence first a frames) ->YisD head lower ->YisB bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start U P Root Key(_&JL&BO&Arr&_)Sub Heads Stored Sites.
intros a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self Operands Diff Else No85.
destruct(N.eq_dec(w2n op)84)as[Yes|No84].
2:{ exact(Sites a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Self Operands Diff Else No85 No84). }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &Keys) & (Full&Pack&Owned&_) &Targets&Journal).
destruct(YaL _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:YaB a ev rec)by(change(YaB(Yj a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Ygz a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycc a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya7(Yj pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_&Sponge&Bl&End& (e&r&aa&ak&_&_&_&Links) &Core&_&Jname&_).
pose proof Links as((EvA&_) &T&_).
pose proof(proj1(proj1 Entry))as Active.
unfold YF in EvA,Active;rewrite Active in EvA;injection EvA as<-.
pose proof T as(ptr&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(YfP input ctxt s0 k a bs tx D(reached_trans _ _ _ _ _ _ Root At)Bs Ts Fit ltac:(lia))as Order.
pose proof(YgQ a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaH pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&Xi) &_).
pose proof(Ygk pre a root stack ev rec tail l Nest(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
assert(BufA:Yae a ev)by(change(Yae(Yj a)ev);now rewrite Eq).
unfold w2w in Fetch.
pose proof(proj1(proj1(proj1 Live)))as R.
rewrite Yes in Fetch.
assert(Here:YdU L head a lower)by(exists pre;exact(conj Prefix(conj On(conj Cut(conj Eq History))))).
destruct(Stored a Here)as(frames&Storage).
pose proof(YisA a bs tx msg fence first owns R(Sub _ _(or_intror(conj eq_refl eq_refl))))as Reg.
assert(Away:Yf5(Yis9 msg)a).
{ intros ws0 it H p len[-> ->]c size Seg.
destruct(proj1 Storage)as(ws1&other&Gaps&_&H1&_).
destruct(live_cache_unique a ws0 it ws1 other H H1)as(-> & ->).
exact(proj2(proj2(Gaps c size Seg))). }
refine(Yr1 a b msg ltac:(pose proof(w2n_lt first);lia)_ Bound).
intros addr WordIn.
exact(history_sload_region input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first tail l aa ak D(reached_trans _ _ _ _ _ _ Root At)Fetch E Xa Fr Space(proj2 Links)U P ltac:(lia)BufA(proj1 Storage) (Yis9 msg)Away ltac:(intros p len0[-> ->];lia) (Yis9 msg)Reg msg 176 addr(conj eq_refl eq_refl) (conj eq_refl eq_refl)ltac:(lia)WordIn).
Qed.
End Regions.
End Qcib.
Module Qcic.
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
Import Qccm.
Import Qan Qccn.
Import Qd0 QeO Qas Qdv QbW QaF FrameIterationWork Qa4 QaG QmH QaR QaH Qbz Qai Qb5 QJ Qab Qaj Qccp Qlr QhP Qha QcB QN Qau QG Qa3 Qco.
Import Qay.
Import QmB BBCopy.
Import Qf1 QdA Qja QaC Qao Qtr QdX QciY QnO.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QciZ.
Import Qcia Qd0 QeO QcI QbW QaF Qa4 Qao QaG QmH QgZ QaR QaH Qb5 QJ Qaj Qcib Qtr Qlr Qha QdX QcB QN Qau QG Qa3 Qco.
Section Regions.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycr s.
Definition YisF(s:state 64 HostMemory.HostMemory)lower:=forall a b(op:word 8),YxS L s a b lower ->reached driver s Yz a ->eval a Yaq=Some(ValWord(w2w op)) -> ~Yfd a op ->List.In(w2n op)Yo9 ->evaluate(Yz,a)=(None,b) ->lower<clock b ->YdU L s a(lower+1) ->L a ->L b ->YbG a msg -> (forall ev,YF a ev ->YuL(w2w op)<=Ybn a ev 16/\0<Ybn a ev 16) ->Yx a<>Yx s ->YbG b msg.
Definition YisG(s:state 64 HostMemory.HostMemory)lower:=forall a b,reached driver s Yz a ->eval a Yaq=Some(ValWord(n2w 255)) ->evaluate(Yz,a)=(None,b) ->lower<clock b ->YdU L s a(lower+1) ->L a ->L b ->YbG a msg -> (forall ev,YF a ev ->0<Ybn a ev 16) -> (forall ev rec,YaB a ev rec ->YH ev ->w2n rec+104<=w2n ev ->YuX a ev rec) ->YbG b msg.
Theorem YisH input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n(YD bs)+64<=w2n arr+128 ->YbX bs tx log bo arr floor -> (forall p len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) -> (forall x,live_history L head x ->Yan Yar x=true ->lower+1<=clock x ->YhT start head bs pl rows n bo arr tx log buf msg fence first L x) -> (forall a,YdU L head a lower ->exists frames,YfZ bs pl rows n bo arr tx log buf msg fence first a frames) ->w2n YG<=w2n bs ->YjB head msg owns -> (forall ev,YF head ev ->Ybn head ev 16=0) ->panSem.code start=Yi ->YkO head lower L ->Yrp start(lower+1) ->YisF head lower ->YisG head lower ->Yis2 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start U P Site Key Bounds Sub Active Stored Sponge Query Empty Code Fuel Light Launch Destroy.
refine(QciZ.history_tstore_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k head lower D Sub Site Key Bounds Active _).
refine(QciZ.history_self_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k head lower D U P Sub Site Key Bounds Sponge Query Empty Active _).
refine(QciZ.history_account_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k head lower D U P Site Key Bounds Sub Code Fuel Active _).
refine(YisC bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k head lower D U P Site Key Bounds Query Sub Code Light Active Stored _).
refine(YisE bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k head lower D U P Site Key Bounds Sub Active Stored _).
destruct Light as(_&_&Ready&_).
assert(Heads:forall x,live_history L head x ->Yan Yar x=true ->lower+1<=clock x ->YbZ start x)by(intros x Past On Cut;exact(proj1(proj1(Active x Past On Cut)))).
intros a b op Edge0 At Fetch No _ _ _ Writer NotLog Run Time Origin Live Next Bound N93 N71 Operands Diff Excl N85 N84.
assert(N49:w2n op<>49)by tauto.
assert(N63:w2n op<>63)by tauto.
assert(N59:w2n op<>59)by tauto.
assert(N60:w2n op<>60)by tauto.
destruct(N.eq_dec(w2n op)255)as[Yes|No255].
- pose proof(Yijk start head a b L lower op 255 _ Site Heads Ready Edge0 At Fetch No Writer Run Yes)as Fields.
unfold w2w in Fetch;rewrite Yes in Fetch.
exact(Destroy a b At Fetch Run Time Origin Live Next Bound(fun ev A=>proj2(Operands ev A))Fields).
- refine(Launch a b op Edge0 At Fetch No _ Run Time Origin Live Next Bound Operands Diff).
clear -Writer NotLog N93 N71 N49 N63 N59 N60 N84 N85 No255.
unfold YfS in Writer;unfold Yn5 in NotLog;unfold Yo9.
cbn[List.In]in Writer,NotLog|-*.
repeat(destruct Writer as[W|Writer];[first[congruence|exfalso;apply NotLog;tauto|tauto]|]);contradiction.
Qed.
End Regions.
End Qcic.
Module Qcid.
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
Import QaC QfJ QdA Qas QbW Qa4 QaG QbE QaR QaH Qbz Qiv Qai Qb5 Qcn QJ Qab Qaj Qcfb Qlr QhP Qha QfY QcB Qkq QY QN Qat Qau QG Qay Qla Qco Qd0 QmH QaF QQ Qtr Qrt QqA Qaw Qah Qcfj Qa3.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qcic QnO.
Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycr s.
Definition YisI(s:state 64 HostMemory.HostMemory)lower:=forall a b(op:word 8),YxS L s a b lower ->reached driver s Yz a ->eval a Yaq=Some(ValWord(w2w op)) -> ~Yfd a op ->((w2n op=241 \/w2n op=242) \/w2n op=240 \/w2n op=245) ->evaluate(Yz,a)=(None,b) ->lower<clock b ->YdU L s a(lower+1) ->L a ->L b ->YbG a msg -> (forall ev,YF a ev ->YuL(w2w op)<=Ybn a ev 16/\0<Ybn a ev 16) ->Yx a<>Yx s ->YbG b msg.
Theorem YisJ input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n(YD bs)+64<=w2n arr+128 -> (forall x,live_history L head x ->Yan Yar x=true ->lower+1<=clock x ->YhT start head bs pl rows n bo arr tx log buf msg fence first L x) ->w2n arr+128<=w2n tx -> (forall p len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->YisI head lower ->YisF bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start U P Root Key Heads Arr Sub Rest.
intros a b op Edge0 At Fetch No Byte E Time Origin Live Next Bound Pop Diff.
destruct(classic(w2n op=244 \/w2n op=250))as[Kind|Other].
2:{ refine(Rest a b op Edge0 At Fetch No _ E Time Origin Live Next Bound Pop Diff).
unfold Yo9 in Byte;cbn[List.In]in Byte;intuition congruence. }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &Keys) & (Full&Pack&Owned&_) &Targets&Journal).
destruct(YaL _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:YaB a ev rec)by(change(YaB(Yj a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Ygz a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycc a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya7(Yj pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_&Sponge&Bl&End& (e&r&aa&ak&_&_&_&Links) &Core&_&Jname&_).
pose proof Links as((EvA&_) &T&_).
pose proof(proj1(proj1 Entry))as Active.
unfold YF in EvA,Active;rewrite Active in EvA;injection EvA as<-.
pose proof(YgQ a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(BufA:Yae a ev)by(change(Yae(Yj a)ev);now rewrite Eq).
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h&os&fs&ws0&Ptr&_&Max&_&Tf&Fence0&Mf&Fh&_).
refine(Yr1 a b msg ltac:(pose proof(w2n_lt first);lia)_ Bound).
intros addr WordIn.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof(Yjz input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site Handles)as Layout.
destruct(proj2(proj2 Links))as((fl&Rows) &Child).
destruct(Yyy a fl ev aa ak msg Rows Child)as(W1&W2).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(evaluate_clock _ _ _ _ E)as Clock.
pose proof(YvP start a lower M(Qaw.Yac _ _ _ D)U P Site ltac:(lia))as Arena.
pose proof WordIn as(Low&High).
refine(history_quiet_dispatch addr input ctxt s0 k lower a b(w2n op)ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D U P Site E ltac:(lia)Kind Fetch Fr Space Entry BufA Arena T Layout Child W1 W2 ltac:(lia)_).
pose proof(proj1(proj1(proj2 Layout)))as BlockFloor.
split;[reflexivity|exists owns;split;[exact R|split;[lia|]]].
exists fence,(w2n first-w2n fence);split;[exact(Sub _ _(or_intror(conj eq_refl eq_refl)))|unfold YC;lia].
Qed.
End History.
End Qcid.
Module Qcie.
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
Import Qrt QT QqA Qaw FrameIterationWork Qao Qah QQ Qcfr Qcfk QcO Qa3.
Import QaC QfJ QdA Qas Qdv QbW QdU Qa4 QbN QaG QbE QaR QaH Qbz Qiv Qai Qb5 Qo9 Qcn QJ Qab Qaj Qcfb Qlr QhP Qha Qlq Qki QfY Qja QjB QcB Qkq QY QN Qau QG Qay Qla Qco Qcfs Qcfy QkQ Qcl.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qcfz Qcid Qcia QnO Qcfr.
Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycr s.
Theorem YisK input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->reached QG.entry_call start driver head ->YbR start lower ->YbX bs tx log bo arr floor ->YjB head msg owns ->w2n(YD bs)+64<=w2n arr+128 -> (forall x,live_history L head x ->Yan Yar x=true ->lower+1<=clock x ->YhT start head bs pl rows n bo arr tx log buf msg fence first L x) -> (forall p len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) ->YisI bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start U P Root Seeds Bounds Query Key Heads Sub.
intros a b op Edge0 At Fetch No Byte E Time Origin Live Next Bound Pop Diff.
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &Keys) & (Full&Pack&Owned&_) &Targets&Journal).
destruct(YaL _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:YaB a ev rec)by(change(YaB(Yj a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Ygz a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycc a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya7(Yj pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_&Sponge&Bl&End& (e&r&aa&ak&_&_&_&Links) &Core&_&Jname&_).
pose proof Links as((EvA&_) &T&_).
pose proof(proj1(proj1 Entry))as Active.
unfold YF in EvA,Active;rewrite Active in EvA;injection EvA as<-.
pose proof(YgQ a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(BufA:Yae a ev)by(change(Yae(Yj a)ev);now rewrite Eq).
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h&os&fs&ws0&Ptr&_&Max&_&Tf&Fence0&Mf&Fh&_).
pose proof(YisA a bs tx msg fence first owns R(Sub _ _(or_intror(conj eq_refl eq_refl))))as Reg.
refine(Yr1 a b msg ltac:(pose proof(w2n_lt first);lia)_ Bound).
intros addr WordIn.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof(Yjz input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site Handles)as Layout.
destruct(proj2(proj2 Links))as((fl&Rows) &Child).
destruct(Yyy a fl ev aa ak msg Rows Child)as(W1&W2).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(evaluate_clock _ _ _ _ E)as Clock.
pose proof(YvP start a(lower+1)M(Qaw.Yac _ _ _ D)U P Site ltac:(lia))as Arena.
pose proof WordIn as(Low&High).
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaH pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
assert(Target:YjA bs tx msg fence first pre ev).
{ destruct(classic(YtU pre ev rec tail))as[Saved|Missing].
- exact(YuP pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(Yu2 head pre bs tx msg fence first ev owns Query(proj1(proj1(proj1 Pre))) (Yu3 head bs msg pre ev rec tail(proj1 Targets)Chain Missing)). }
destruct(Seeds lower(N.le_refl _))as(_&_&_&_&_&Launch&_).
destruct(Launch head bs pl rows n bo arr tx log buf msg fence first L Root ltac:(intros x Fx;exists owns;exact(conj(proj1(proj1(proj1 Fx)))Query)))as(Paid&Cr&Warm&_).
destruct Byte as[Kind|Kind].
{ pose proof(Yio9 start head a b L lower op Root(fun x Past On Cut=>proj1(proj1(Heads x Past On Cut)))Paid Edge0 At Fetch No Kind E ev rec Entry Fr Space BufA Arena)as Fields.
destruct Bounds as(_&JL&BO&Arr&_).
exact(history_paid_dispatch_word(Yis9 msg)msg 176 addr input ctxt s0 k(lower+1)a b(w2n op)ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D U P Site E ltac:(lia)Kind Fetch Fr Space Entry Arena Layout Child W1 W2 BufA T(YfA bs tx msg fence first pre a ev Eq Target)Jname Fields Reg(conj eq_refl eq_refl)WordIn ltac:(lia)ltac:(lia)ltac:(lia)).
}
pose proof(YioA input ctxt s0 k head a b L lower op D U P Root(fun x Past On Cut=>proj1(proj1(Heads x Past On Cut)))Warm Cr Edge0 At Fetch No Kind E ev rec Entry Fr Space BufA Arena)as Ready.
destruct Bounds as(_&JL&BO&Arr&_).
destruct(proj2 Full ev rec tail Chain)as((l&Xi) &_).
pose proof(Ygk pre a root stack ev rec tail l Nest(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(Yg6 start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(YiH pre a bs tx msg fence first _(f_equal(@memory 64 _)Eq) (f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.
pose proof T as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct(proj2(proj1 Live)bs tx Bs Ts)as(Fields&TxRows&_).
refine(history_creation_dispatch_word(Yis9 msg)msg 176 addr root stack tail l input ctxt s0 k(lower+1)a b ev rec bs pl rows n bo arr tx log msg fence first buf(w2n op)D Reg(conj eq_refl eq_refl)WordIn ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Fetch U P Site Kind E ltac:(lia)Nest Xa Arena BufA Layout(YfA bs tx msg fence first pre a ev Eq Target)Res Ready _ _ Jname Fields TxRows).
- rewrite !Ybt;exact(f_equal panSem.Word(proj1 Child)).
- intros h0 P0.
destruct(YyQ a bs tx h0 msg fence first owns ev fl aa ak R P0 Rows(proj1 Child)(proj2 Child))as(A&_&_&_&Ra&_).
exists aa;split;[rewrite A,(proj1 Child);apply Ybt|exact Ra].
Qed.
End History.
End Qcie.
Module Qcif.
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
Import QaC QfJ Qqq QdA Qas Qdv QbW QdU Qa4 QbN QaG QbE Qzy QaR QaH Qbz QhM Qiv Qai Qb5 Qo9 Qcn QJ Qab Qaj QlH Qcfa Qcfb Qlr QhP Qha Q6J Qlq Qki QfY Qf1 Qja QjB QcB Qkq QY QN Qau QG Qay Qla Qco.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qcic Qcia QnO Qfg.
Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycr s.
Theorem YisL input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n(YD bs)+64<=w2n arr+128 ->YbX bs tx log bo arr floor ->YjB head msg owns -> (forall p len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) -> (forall x,live_history L head x ->Yan Yar x=true ->lower+1<=clock x ->YhT start head bs pl rows n bo arr tx log buf msg fence first L x) -> (forall x,live_history L head x ->Yan Yar x=true ->lower+1<=clock x ->Yiu bs pl rows n bo arr tx log buf msg fence first x) ->YisG bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start U P Root Key Bounds Query Sub Heads Every.
destruct Bounds as(_&JL&BO&_).
intros a b At Fetch E Time Origin Live Next Bound Positive Fields.
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &Keys) & (Full&Pack&Owned&_) &Targets&Journal).
destruct(YaL _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:YaB a ev rec)by(change(YaB(Yj a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(Ygz a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycc a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya7(Yj pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(_&Sponge&Bl&End& (e&r&aa&ak&_&_&_&Links) &Core&_&Jname&_).
pose proof Links as((EvA&_) &T&_).
pose proof(proj1(proj1 Entry))as Active.
unfold YF in EvA,Active;rewrite Active in EvA;injection EvA as<-.
pose proof T as(ptr&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(YfP input ctxt s0 k a bs tx D(reached_trans _ _ _ _ _ _ Root At)Bs Ts Fit ltac:(lia))as Order.
pose proof(YgQ a _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaH pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&Xi) &_).
pose proof(Ygk pre a root stack ev rec tail l Nest(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)Xi)as Xa.
pose proof(proj1(Yg6 start pre bs tx msg fence first Full Pack Owned))as AllRes.
pose proof(YiH pre a bs tx msg fence first _(f_equal(@memory 64 _)Eq) (f_equal(@globals 64 _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)(proj2 AllRes ev rec tail Chain))as Res.
assert(BufA:Yae a ev)by(change(Yae(Yj a)ev);now rewrite Eq).
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h&os&fs&ws0&Ptr&_&Max&_&Tf&Fence0&Mf&Fh&_).
assert(Target:YjA bs tx msg fence first pre ev).
{ destruct(classic(YtU pre ev rec tail))as[Saved|Missing].
- exact(YuP pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(Yu2 head pre bs tx msg fence first ev owns Query(proj1(proj1(proj1 Pre))) (Yu3 head bs msg pre ev rec tail(proj1 Targets)Chain Missing)). }
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
pose proof(Yjz input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site Handles)as Layout.
pose proof(Ygs bs pl rows n bo arr tx log buf msg fence first pre a _ Eq(Every pre History On Cut ev rec tail Chain))as Storage.
pose proof(proj2(Yg6 start pre bs tx msg fence first Full Pack Owned)ev rec tail Chain ev rec(or_introl eq_refl))as Log.
assert(Ca:YaH a ev rec tail).
{ pose proof(proj1 Entry)as(Ev0&Cur0&_).
exact(conj Ev0(conj Cur0(YhF pre a ev rec _(f_equal(@memory 64 _)Eq)Spill))). }
pose proof(YisA a bs tx msg fence first owns R(Sub _ _(or_intror(conj eq_refl eq_refl))))as Reg.
assert(Away:Yf5(Yis9 msg)a).
{ intros wc it H p len[-> ->]c size Seg.
destruct(proj1 Storage)as(ws1&other&Gaps&_&H1&_).
destruct(live_cache_unique a wc it ws1 other H H1)as(-> & ->).
exact(proj2(proj2(Gaps c size Seg))). }
refine(Yr1 a b msg ltac:(pose proof(w2n_lt first);lia)_ Bound).
intros addr WordIn.
refine(history_destruct_head(Yis9 msg)msg 176 addr input ctxt s0 k a b ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l h D U P Site Fetch E ltac:(lia)Layout(proj2(proj2(proj2 Links))) (YfA bs tx msg fence first pre a ev Eq Target)Jname(Fields ev rec Entry Fr Space)Bl End Ca Nest Xa Ptr BufA Res(Ys3 pre a bs tx msg fence first ev Eq Log) (YzE pre a msg Eq Pack)(YB9 pre a bs tx msg fence first Eq Owned)Storage Reg Away(fun p len0 Q=>or_intror Q) (conj eq_refl eq_refl)WordIn ltac:(lia)).
Qed.
End History.
End Qcif.
Module Qcig.
Import Qgu QfY.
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
Import Qccm.
Import Qan Qccn.
Import Qas Qdv FrameIterationWork Qa4 QaG QaR QaH Qbz Qai Qb5 QJ Qab Qccp Qlr QhP Qha QcB QN Qau QG Qa3 Qco.
Import Qay.
Import QmB BBCopy.
Import Qf1 QdA Qja QaC QQ Qao QciY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QciZ.
Import Qcia Qa4 Qao QaG QaR QaH Qb5 QJ Qcib Qlr Qha QcB QN Qau QG Qa3 Qco Qcic Qcid Qcie Qcif QciX QbS QcO Qf1 Qcfc Qccl.
Section Regions.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycr s.
Theorem YisM input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n(YD bs)+64<=w2n arr+128 ->YbX bs tx log bo arr floor -> (forall p len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first p len ->owns p len) -> (forall x,live_history L head x ->Yan Yar x=true ->lower+1<=clock x ->YhT start head bs pl rows n bo arr tx log buf msg fence first L x) -> (forall a,YdU L head a lower ->exists frames,YfZ bs pl rows n bo arr tx log buf msg fence first a frames) ->w2n YG<=w2n bs ->YjB head msg owns -> (forall ev,YF head ev ->Ybn head ev 16=0) ->panSem.code start=Yi ->YkO head lower L -> (forall x,live_history L head x ->Yan Yar x=true ->lower+1<=clock x ->Yiu bs pl rows n bo arr tx log buf msg fence first x) ->YbR start lower ->mapped start ->Yif start pl ->w2n YG<=w2n pl ->w2n pl<=w2n arr+128 ->Yis0 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns head lower.
Proof.
intros D start U P Site Key Bounds Sub Active Stored Sponge Query Empty Code Fuel Every Seeds M Digit Low PL.
destruct(Ycm _ _ _ U P)as(Uplus&Pplus).
destruct(Seeds lower(N.le_refl _))as(_&_&_&_&Light&_).
pose proof Bounds as(_&_&_&Arr&_).
refine(Yis5 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k head lower D M Site Digit PL Key Bounds _).
refine(Yis4 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k head lower D M U P Site(N.le_trans _ _ _ Low PL)Arr Fuel Active _).
refine(YisH bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k head lower D U P Site Key Bounds Sub Active Stored Sponge Query Empty Code Fuel Light _ _).
- refine(YisJ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k head lower D U P Site Key Active Arr Sub _).
exact(YisK bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k head lower D Uplus Pplus Site Seeds Bounds Query Key Active Sub).
- exact(YisL bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k head lower D U P Site Key Bounds Query Sub Active Every).
Qed.
End Regions.
End Qcig.
Module Qcih.
Import QeY QcWc Qaz3.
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
Import Qbw QbOU QT QU QQn QcF Qmo Qao QaG QbRQ QaU QQ QdK Qaq QJ Qnt QcB QN SiteTracker Qco.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import extra.
Import SourceSemantics.
Import QaC QfJ Qb3 Qas QbK Qiv QT1 Qkf Qay QaT.
Import Q91 QcB QaK Qau Qat QQ QG QN QJ Qac Qaq SiteTracker QU QcF QZ Qao QaP QT.
Open Scope N_scope.
Import QaG Qmo QRn Q92.
Local Abbreviation success:=(Yh guestFn_incorporate_child_on_success).
Import QcX6 QXd QcWc QcWd Qh8 QbJ QeY Qaz3 Qkf.
Section Body.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Lemma YisN(pre en x z:state 64 HostMemory.HostMemory)child rec parent prev kind message rest site args body ls rt r:mapped en ->empty_word en ->YsA pre en child rec parent prev kind message rest -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n(YD bs)+59<=w2n tx ->lreach(Yh guestFn_finish_child)en site x ->YN site(strlit "incorporate_child_on_success")args ->QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->YbE call bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw call -> (forall ev,YF x ev ->YH ev ->~Yeth call ev ->YiXx bs tx msg fence first x ev) ->forall watch,YC msg 176 watch ->memory z watch=memory call watch.
Proof.
intros M EmptyEn(_&_&_&_&_&_&Low&Placed&High&Ev&Cur&Slot&_)Cover KeyGap Lex Here Enter call Body End R Packet watch Cell.
assert(Slot0:Yl en rec 0=panSem.Word parent)by(unfold Yl;rewrite(proj1 WORD_ADD_0);exact Slot).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Lex))as Mx.
assert(Empty:empty_word x)by exact(YrR _ _ _ _ _(Yaa _ _ _ _ Lex)EmptyEn).
assert(Args:Ya x(strlit "child")child/\YF x parent/\site=Ydm).
{ destruct(Yg7S en x site args Lex Here)as[Arm|(ds&P&_&Switch&_& -> &Eq)].
- destruct(Yg7T en x site args Lex Here Arm)as(sn&mid&ds&v&_&_&_&_&P&_&Switch&_& -> &Eq).
split;[|exact(conj(Switch rec parent Cur Slot0)Eq)].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[X|_];[vm_compute in X;discriminate X|].
rewrite(YVm en ds P);exact Ev.
- split;[unfold Ya;rewrite(YVm en ds P);exact Ev|exact(conj(Switch rec parent Cur Slot0)Eq)]. }
destruct Args as(Ch&Actual& ->).
destruct Here as(_& <-).
destruct(YcN x z(strlit "incorporate_child_on_success")_ body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Body End)as(rv& ->).
assert(B:body=success)by(rewrite(YEV _ _ _ _ _ _(proj1 Mx)Enter);vm_compute;reflexivity).
subst body.
assert(Name:Ya call(strlit "child")child).
{ pose proof Enter as(vs&A&Lk&_);rewrite(proj1 Mx)in Lk.
assert(Fn:FLOOKUP Yi(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(success,One)))by(vm_compute;reflexivity).
destruct(Yeb _ _ _ _ _ _ _ _ Fn Lk)as(m& -> &Lm&_).
cbn[extra.OPT_MMAP eval]in A;unfold Ya in Ch;rewrite Ch in A;injection A as ->;exact Lm. }
assert(Handles:YeZ x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ set(builder:=BuilderKeyBuffer buf).
assert(Rx:Yam x bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ya4 call x bs tx msg fence first eq_refl _(Yd3 call bs tx msg fence first owns _ Cover(proj1(proj1 R)))). }
split.
- exact(YvB x _ _ _ _ _ _ _ _ _ _ _ _ Rx(Ycc call x eq_refl(proj2 R))KeyGap).
- split.
+exact(Yi23 x bs pl rows n bo arr tx log builder msg fence first Rx(Build_record_table 152 20 24 4)(or_introl eq_refl)).
+exact(Yi23 x bs pl rows n bo arr tx log builder msg fence first Rx(Build_record_table 160 52 56 4)(or_intror(or_introl eq_refl))). }
pose proof(proj1(proj1 R))as(hp&old&fresh&warm&L).
change(YHs call bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H&Al&Lim&_).
assert(Gap:w2n child+280<=w2n parent)by lia.
assert(Visit:reached Ydm x success call)by exact(reached_child _ _ _ _ _ _(reached_root _ _)(called_run _ _ _ _ _ _ _ Enter)).
destruct(classic(Yeth call parent))as[Zero|Nonempty].
- change(w2n hp<=scratchStart)in Lim.
pose proof L as(_&_&_&_&_&_&MF&FH&_).
exact(proj2(proj1(Yeti call z parent rv Mx Actual Placed Zero Body))watch ltac:(unfold YC in Cell;lia)).
- refine(YiZK bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x z child parent ls rv hp old fresh warm Mx Placed Gap Ch Name Actual Empty Handles(Packet parent Actual Placed Nonempty)L Cover Visit Body watch _).
left;left;left;right;right;left;exact Cell.
Qed.
End Body.
End Qcih.
Module Qcii.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qas QT Qdv QU0 QIv QzJ QaU QQ Qac QdK Qaq QJ QcWW Qb98 QcB QN Qat Qae Qak Qada Qco.
Open Scope N_scope.
Import alignment.
Import QciV.
Section Writers.
Context {F:Type}(entry:state 64 F)(lower:N) (bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64) (owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation reg s extra:=(YbE s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).
Local Abbreviation undo:=(Yh guestFn_state_restore).
Theorem YisO root:mapped entry ->YbX bs tx log bo arr floor ->YiXZ entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns root ->forall q args s body ls rt r z,reached root entry q s ->YN q(strlit "state_restore")args ->QJ.entry_call s(strlit "state_restore")args body ls rt ->let call:=set_locals ls(dec_clock s)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->reg call owns/\Yaw call ->forall p,YC msg 176 p ->memory z p=memory call p.
Proof.
intros M Bounds Replay q args s body ls rt r z At Here Enter call Ev Flow Time(R&Links)p Cell.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(undo,One)))by(vm_compute;reflexivity).
destruct(YcN s z _ _ _ _ _ _(proj1 Ms)restore_quiet Enter Ev Flow)as(rv& ->).
pose proof Enter as(vs&Args&Lookup&Tick).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lookup)as ->.
destruct(classical_dec(FLOOKUP(locals call)(strlit "snap")=FLOOKUP(globals call)(strlit "journal_n")))as[Eq|Ne].
- pose proof(YdCj call z rv Eq Ev)as ->.
reflexivity.
- destruct(Replay q args s ls rt rv z At Here Enter Ev Time R Links Ne)as(_&address&prior&Live&Floor).
destruct(Y4D call z _ Ev)as(last&W&_& ->).
destruct(YMS call last bs pl rows count bo arr tx log buf address msg fence first floor Ms Links Bounds(YV7 call bs pl rows count bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior Live)W)as(_&_&_&_&Pass).
pose proof Live as(_&_&_&_&_&_& (hp&_&_&_&H&_&_&_&Tx&Fence&Msg&Fit&_) &_).
pose proof(Yiru call bs pl rows count bo arr tx log address(BuilderKeyBuffer buf)msg fence first prior Live)as Group.
assert(Below:forall top,Yn call top ->w2n fence+(w2n first-w2n fence)<=w2n top).
{ intros top Q;change(Yn call hp)in H;unfold Yn in H,Q;rewrite H in Q;injection Q as<-;lia. }
assert(L:88<=w2n fence)by(pose proof(proj1 R)as(_&_&_&_&_&_&_&Bs&Tx0&_);lia).
exact(proj2(Pass fence(w2n first-w2n fence) (fun _=>False)L ltac:(lia)Below Group)p ltac:(unfold YC in*;lia)).
Qed.
End Writers.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QcF QbK QaU QQ QdK QJ Qnt Q7R QcB Qarg QN Qat Qco.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import extra.
Import SourceSemantics.
Section Body.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Lemma YisP(x z:state 64 F)args body ls rt r watch:mapped x ->owns packet bytes ->w2n msg+176<=w2n packet ->w2n watch+8<=w2n msg+176 ->empty_word x ->QJ.entry_call x(strlit "set_retdata")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->YiMn bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns r x call z(strlit "set_retdata")args ->G call ->memory z watch=memory call watch.
Proof.
intros Mx Owned Room Low Empty Enter call Body End Site R.
unfold YiMn in Site.
assert(Rd:bool_decide(strlit "set_retdata"=strlit "set_retdata")=true)by(apply bool_decide_spec;reflexivity). rewrite Rd in Site.
destruct(Site R)as(ev&Active&Placed&Reuse).
assert(Before:forall a,a=watch ->w2n a+8<=w2n packet).
{ intros a ->;destruct(proj1(proj1 R))as(hp&os&fs&warm&Ptr&Al&Max&_&TF&FM&_);lia. }
refine(proj2(Yg6R bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns(fun a=>a=watch)x z args body ls rt r ev Mx Owned Room Before Active Placed Empty Enter _ Body End(proj1 R))watch eq_refl).
intros len cap Arg Cap NZ Fits.
destruct(decide(args=[Var Local(strlit "empty");panLang.Const(n2w 0)]))as[->|Nonliteral].
+destruct(Qarg.Ye2b x _ body ls rt(proj1 Mx)Enter)as(src&size&Args&_&N).
cbn[extra.OPT_MMAP]in Args;destruct(eval x(Var Local(strlit "empty")))in Args;[|discriminate].
injection Args as _ E;subst size;change(FLOOKUP ls(strlit "n")=Some(ValWord len))in Arg.
exfalso;apply NZ;unfold ValWord in N,Arg;congruence.
+exact(Yg6Q bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns(set_locals ls(dec_clock x))ev len cap Mx Active Placed(Reuse Nonliteral)Cap NZ Fits).
Qed.
End Body.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC Qas Qgj Qdv QcF QbU Q2I Qcu QbK QbJ QaU QQ Qac Qaq QJ QcWW QcWX QcWV QMD QcKE Qnt QcKF QcB QY QN Qat SiteTracker QG Qco.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import extra.
Import QcWY.
Section Calls.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Theorem YisQ initial(ep en:state 64 F)lower watch:mapped initial ->reached QG.entry_call initial Ygg ep ->mapped ep ->reached Ygg ep Qcu.finish_body en ->empty_word en ->owns packet bytes ->w2n msg+176<=w2n packet -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->YbX bs tx log bo arr floor ->YiXZ ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Ygg ->YGf ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns Ygg ->Yi0d en bs tx msg fence first ->YC msg 176 watch ->YiXc bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower watch ->YiXX bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en lower watch.
Proof.
intros M0 Root M Path Empty Owned Room Cover Bounds Restore All(kid&rec&parent&Active&Cur&Par&Fk&Fp&Creation)Cell Four site f args x body ls rt o y Pick Lex Here Enter call Body End Time Kind Site R Same.
pose proof(Yaa _ _ _ _ Lex)as At.
pose proof(reached_trans _ _ _ _ _ _ Path At)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Mx.
destruct(decide(f=strlit "state_restore"))as[->|Diff].
- split.
+exact(YiXa ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Ygg M Cover Room Bounds Restore site args x body ls rt o y Hit Here Enter Body End Time R).
+exact(YisO ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Ygg M Bounds Restore site args x body ls rt o y Hit Here Enter Body End Time R watch Cell).
- assert(Other:YiMn bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns o x call y f args).
{ destruct(decide(f=strlit "create_finish"))as[->|No];[|exact(Site Diff No)].
destruct(Yi0c en x site args rec kid bs tx msg fence first body ls rt(proj1 Mx)Cur Active Creation Lex Here Enter)as(Ac&Key).
intros _;exists kid;exact(conj Ac(conj Fk(fun _ _=>Key))). }
split.
+pose proof(YbD _ _ _ _ _ _ _ _ _ Hit Here Enter)as Inside.
exact(YiMo bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns initial site x body ls rt f args o y lower M0(reached_trans _ _ _ _ _ _ Root Hit)Here Time Mx Owned Room(YrR _ _ _ _ _ At Empty)Enter Body End(Yi0Z ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns Ygg body _ Inside All)Other R).
+exact(Four site f args x body ls rt o y(YiXd f Pick Kind Diff)Lex Here Enter Body End Time Other R Same).
Qed.
End Calls.
End Qcii.
Module Qcij.
Import QaR Qbq Qa4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaC QfJ Qas Qgj Qdv QbU Qcu QzJ FrameIterationWork QQ QaH Qac Qb5 QJ Qab QcSJ QcSO QcST QcSQ QcSR QkO Qlr Qnt Qf1 QcO QcB Qkq QN Qat Qco.
Import Qok QcWV QcKF QbJ QbK QY QcWY QcWW QcWZ QMD QcWa QNq QG QaG.
Import QcWb SiteTracker.
Import Qay QcWc Qao.
Open Scope N_scope.
Local Opaque evaluate Yi.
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
Import QaC QfJ Qui QXd Qas Qgj Qdv Qcu FrameIterationWork Qa4 QaR QQ QaH Qac Qb5 QJ Qab QcSO QcWd QkO Qlr Qnt QcKF QhP Qha QfY Qf1 QcB QY QN Qat Qco.
Import QcWs QcWt QG Qan QbU QcWu Qao QMD Qbs QaG QT QcWr.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.
Import QcWd Qcih Qcii QciX QnO.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>YbE s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yaw s.
Let L:=fun s=>G s/\Ycr s.
Theorem YisR start s lower sel:mapped start ->reached QG.entry_call start driver s -> (forall a,reached driver s Ybo a ->YbF a log ->YGf a lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns Ybo) ->base_addr start=n2w sourceBase ->w2n YG<=w2n bs ->w2n YG<=floor ->w2n YG<=w2n arr+128 -> (forall en,reached driver s Qcu.finish_body en ->YbF en log ->forall p,YC msg 176 p ->YZR Qcu.finish_body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns p) ->mapped s ->w2n msg+176<=w2n packet ->w2n(YD bs)+64<=w2n arr+128 -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->YbX bs tx log bo arr floor -> (forall a,YdU L s a lower ->exists frames,YfZ bs pl rows n bo arr tx log buf msg fence first a frames) ->covered_finish_inputs bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start s lower sel ->finish_body_words bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s lower sel -> (forall x,live_history L s x ->Yan Yar x=true ->lower+1<=clock x ->Yfw dir(w2n arr+128) (w2n tx)sel x) ->Y22 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower.
Proof.
intros M0 Root Publish Addr Sponge Floor0 Arr Words M Room KeyBound Cover Bounds Storage Input Body Reads a b At Done E Cut Origin(Ga&Sa)Live frames Head ep Epi Kind Path Arm Warm.
pose proof(proj1(proj1 Ga))as(h0&os&fs&ws0&Ptr&_&Max&BL&TF&FM&MF&FH&_).
pose proof Bounds as(_&_&_&ArrTx&_).
assert(Read:Yfw dir(w2n arr+128) (w2n tx)sel a).
{ destruct Origin as(pre&Past&On&Tick&Same&Hist).
exact(YoC _ _ _ _ pre a Same(Reads pre Hist On ltac:(lia))). }
refine(Yr1 ep b msg ltac:(pose proof(w2n_lt first);lia)_ Warm).
intros p Cell.
assert(Own:owns fence(w2n first-w2n fence))by exact(Cover _ _(or_introl(or_intror(conj eq_refl eq_refl)))).
assert(WordIn:YC fence(w2n first-w2n fence)p)by(unfold YC in*;lia).
pose proof(path_mapped _ _ _ _ M At)as Ma.
assert(Here:YdU L s a lower).
{ destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
exists pre;split;[exact Prefix|split;[exact On|split;[lia|exact(conj Eq History)]]]. }
pose proof(Y7B _ _ _ _ _ Read)as Keep.
destruct(YiNZ a ep bs pl rows n bo arr tx log buf msg fence first frames floor Ma Bounds(proj2 Ga)Head Epi)as(Links&Protected&Move).
assert(Ge:G ep).
{ split;[|exact Links].
pose proof Head as(_&_&_&address&lo&prior&Low&State&Floor&Gap).
assert(Active:Yke a bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx)).
{ exists prior;split;[exact State|intros tab R;exact(N.le_trans _ _ _ Low(Floor tab R))]. }
exact(YiNg bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns a ep frames Cover Room Ma(proj2 Ga)Bounds Head Epi(YiNm bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns a ep(fun b len K=>Cover b len(or_introl K)) (YiNo bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns a ep address Ma(proj2 Ga)Bounds Active(proj2(proj1 Ga))Keep)) (proj1 Ga)). }
destruct(Input a b At Done E ltac:(lia)Here(conj Ga Sa)ep Epi Kind Arm Ge Read)as((pre&_&_&_&Same&Bank&Seed) &Sites).
assert(Below:w2n p+8<=scratchStart).
{ destruct(proj1(proj1 Ga))as(hp&_&_&_&_&_&Max1&_&Tx&Fence&Msg&Fit&_).
change(w2n hp<=scratchStart)in Max1;unfold YC in Cell;lia. }
refine(YiNE ep b p lower(YI _ _ _ _ Epi Ma)ltac:(lia)Arm ltac:(lia)_).
intros en r z HereEn Edge Entry Run Flow Time.
assert(Gn:G en).
{ split;[exact(Ygz ep en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry(proj1 Ge))|exact(Ycc ep en Entry(proj2 Ge))]. }
destruct(Sites en r z HereEn Edge Entry Run Flow Time Gn)as(Writers&Stack).
split;[|exact Stack].
pose proof(Yi0f start pre a ep en bs tx msg fence first(proj1 Ma)Same Bank Seed Epi Kind Entry Protected)as Frames.
pose proof(reached_trans _ _ _ _ _ _ Path HereEn)as ToEn.
assert(Empty:empty_word a)by(destruct Sa as(_&_&_&_&_&_&_&Empty&_);exact Empty).
refine(YiXY bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns en z r lower p(path_mapped _ _ _ _ Ma ToEn) (YrR _ _ _ _ _ ToEn Empty) (Cover _ _(or_intror(conj eq_refl eq_refl)))Room Below Frames Writers _ Run Flow Time Gn).
assert(Restore:YiXZ ep lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Ygg).
{ intros q args site ls rt rv z0 Hit Here0 Enter call Ev TimeZ Reg Lnk Different.
pose proof(YiXi bs pl rows n bo arr tx log buf dir msg fence first a ep frames floor ws packet bytes Ma(proj2 Ga)Bounds Head(proj2(proj1 Ga))Keep Epi)as Seed0.
pose proof Sa as(ev&rec&Fr&_&_&Act&_).
assert(Ae:YF ep ev).
{ unfold YF;rewrite(proj1(proj2 Protected)(strlit "ev")ltac:(cbn;auto));exact Act. }
exact(YiXj bs pl rows n bo arr tx log buf dir msg fence first ep call floor(YI _ _ _ _ Epi Ma)Bounds Seed0(YfeV ep site call eq_refl(@YiXu HostMemory.HostMemory ep ev q site args(YI _ _ _ _ Epi Ma)Ae Fr Hit Here0))). }
assert(Names:YbF a log).
{ destruct Head as(_&_&_&_&_&_&_& (_&_&_&_& (_&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_) &_) &_).
exact(conj J Cap). }
pose proof(Yi0Z a lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns Ybo Ygg ep Path(Publish a At Names))as All.
refine(YisQ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns start ep en lower p M0(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At Path)) (YI _ _ _ _ Epi Ma)HereEn(YrR _ _ _ _ _ ToEn Empty) (Cover _ _(or_intror(conj eq_refl eq_refl)))Room Cover Bounds Restore All Frames Cell _).
intros site f args x body ls rt o y PickF Lex AtX Enter call Eval End Ty Other Reg Same0.
pose proof(Yaa _ _ _ _ Lex)as Reach.
pose proof(path_mapped _ _ _ _ Ma(reached_trans _ _ _ _ _ _ ToEn Reach))as Mx.
destruct(decide(f=strlit "set_retdata"))as[->|NoRet].
- exact(YisP bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x y args body ls rt o p Mx(Cover _ _(or_intror(conj eq_refl eq_refl)))Room ltac:(unfold YC in Cell;lia) (YrR _ _ _ _ _(reached_trans _ _ _ _ _ _ ToEn Reach)Empty)Enter Eval End Other Reg).
- destruct(decide(f=strlit "rollback_child_access"))as[->|NoUndo].
+exact(YiXw bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x y args body ls rt o fence(w2n first-w2n fence)p Mx Own WordIn Below Enter Eval End Other Reg).
+destruct(Body a b At Done E Cut Here(conj Ga Sa)ep Epi Kind Path Arm Ge en r z HereEn Edge Entry Run Flow Time Gn Frames)as(Success&Creation).
assert(Cases:f=strlit "create_finish" \/f=strlit "incorporate_child_on_success")by(clear - PickF NoRet NoUndo;tauto).
destruct Cases as[->| ->].
*assert(Create:YiY0 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower p).
{ refine(YiYi en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns p(path_mapped _ _ _ _ Ma ToEn) (Cover _ _(or_intror(conj eq_refl eq_refl)))Room ltac:(unfold YC in Cell;lia)_).
refine(history_set_code_word start en lower Qcu.finish_body bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns p M0 Addr(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At ToEn))Sponge Floor0 Arr ltac:(unfold YC in Cell;lia) (ex_intro _ fence(ex_intro _ _(conj Own WordIn)))Cover _).
intros wide Sub.
pose proof(YmB Ybo a _ en log(proj1 Ma)ltac:(split;reflexivity)ToEn Names)as Je.
refine(history_code_updates Qcu.finish_body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide p(path_mapped _ _ _ _ Ma ToEn) (fun u l I=>Sub u l(Cover u l I))Bounds Je ltac:(split;reflexivity)Room fence _(Sub _ _ Own)ltac:(lia)WordIn _).
intros more Next.
exact(Words en(reached_trans _ _ _ _ _ _ At ToEn)Je p Cell more(fun u l I=>Next u l(Sub u l I))). }
exact(Create site args x body ls rt o y Lex AtX Enter Eval End Ty Other Reg Same0).
*pose proof(Ypz pre a en(Ynr pre a Same) (Ypz a ep en Protected(Ynr ep en Entry)))as High.
destruct(Y0F start pre ep en Bank Kind Entry High)as(child&rec&parent&prev&tag&pm&rest&Chain).
refine(YisN bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns pre en x y child rec parent prev tag pm rest site args body ls rt o(path_mapped _ _ _ _ Ma ToEn) (YrR _ _ _ _ _ ToEn Empty)Chain(fun u l I=>Cover u l(or_introl I))ltac:(lia)Lex AtX Enter Eval End Reg _ p Cell).
exact(Success site args x body ls rt o y Lex AtX Enter Eval End Ty Reg).
Qed.
End Driver.
End Qcij.
Module Qcik.
Import QceT QceX QceY Q7m Qnt Qrr QoV Qq8 QoQ QtQ QcfM QcfL QcfK QcfC QcfP QcfO QcfJ Qsm QcfH Qsl QcfG Qsk QcfF Qr2 QcTL QBA.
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
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qas QT QjT Qa4 Qbq QaR QQ QaH QJ Qou Q0Q Qlr Qha QiW QcO QcB Qfv QN Qa3 Q0B Qok.
Import FrameIterationWork.
Import Qccn Qcck Qccl Qccm Qau Qccp QcfU QcWd Q7m QfY QcWu Qat Qcu Qcfc Qcfb Qcfk Qcfs Qcfz Qae.
Open Scope N_scope.
Import Qms.
Local Opaque evaluate Yi guestAst.
Import QhP Qig QcZC.
  Definition YwT(sys start finish:state 64 HostMemory.HostMemory)bs tx arr:=forall q,target_clear sys bs tx arr q ->forall c len,YV q c len ->w2n arr+128<=w2n c ->forall a,YC c len a ->memory finish a=memory start a.
Import Q7F Qkq Qkx Qlr Qaa Qab Qae QQ.
Lemma YisS(last tailfin before:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf ws dir floor msg fence first reservation(stop:word 64)owns:mapped last ->Yj tailfin=Yj last ->w2n msg+176<=w2n reservation ->w2n reservation+96<=w2n stop ->owns reservation(w2n stop-w2n reservation) ->YbE last bs pl rows n bo arr tx log buf ws dir floor msg fence first owns reservation(w2n stop-w2n reservation) ->YlJ tailfin before bs pl rows n bo arr tx log buf msg fence first reservation stop ->Ym6 before bs pl rows n bo arr tx log buf ws dir floor reservation(w2n stop-w2n reservation).
Proof.
intros M End Room Size Owned R(_&Dom&Byte&Write&Keys).
destruct(Ygz last tailfin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End R)as(Tables&Packet).
pose proof Tables as(hp&_&_&_&H&_).
assert(Mt:mapped tailfin)by(change(mapped(Yj tailfin));now rewrite End).
refine(YemZ tailfin before bs pl rows n bo arr tx log buf ws dir floor hp hp msg fence first owns reservation(w2n stop-w2n reservation)Mt Packet H _(N.le_refl _)Tables Owned Room _ _ Dom Byte _).
- unfold Yn;rewrite Keys by(cbn;tauto);exact H.
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a _ Outside;apply Write;intros i Small E;subst a.
rewrite Yo in Outside by(pose proof(w2n_lt stop);lia);lia.
Qed.
Import QciX Qcig Qcij.
End Qcik.
Module Qcil.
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
Import Parameters.
Import alignment.
Import QN QT Qad Qae QJ QaP Qat QJr QZ0 QZH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Q1v Qwy.
  Definition YAW(R:word 64->N->Prop) (packet:word 64)b len:= (R b len/\ len<>96) \/ (b=packet/\ len=96).
Lemma YisT {F}(s t:state 64 F)hp top R old packet:Y87 s hp R old ->w2n hp<=w2n packet ->w2n packet+96<=w2n top ->Yn t top ->aligned 3 top ->w2n top<=w2n Yy -> (forall l,R l 24 ->forall a,YC l 24 a ->memory t a=memory s a) ->Y87 t top(YAW R packet)packet.
Proof.
intros(Below&Data&Apart&Formed&Old&_)New Fit Ptr Al Lim Keep.
assert(Low:88<=w2n packet)by(destruct(Below old 96 Old)as(L&_&H);lia).
assert(Word:w2n top<dimword 64)by apply w2n_lt.
assert(Lists:forall l,R l 24 ->exists d u c,YR9 t packet l d u c 40/\R d(c*40)).
{ intros l Hl.
destruct(Formed l Hl)as(d&u&c&List).
pose proof(Data l d u c Hl List)as Hd.
destruct(Below l 24 Hl)as(_&_&L).
destruct(Below d _ Hd)as(_&_&B).
destruct(YeHT s t old l d u c ltac:(lia) (fun i I=>Keep l Hl _(YeHU l i I ltac:(lia)))List)as(V&U&C&W&Gap&_).
exists d,u,c;split;[|exact Hd].
refine(conj V(conj U(conj C(conj W(conj Gap _))))).
unfold YdUT;lia. }
unfold Y87.
refine(conj _(conj _(conj _(conj _ _)))).
- intros b len[(H&_)|(-> & ->)];[destruct(Below b len H)as(A&B&C)|];lia.
- intros l d u c[(H&_)|(_&Bad)]List;[|discriminate].
destruct(Lists l H)as(base&used&slots& (V&_) &D).
destruct List as(V0&_&_&_&_&_&_&Width).
destruct(Below base _ D)as(_&_&End).
pose proof(w2n_lt Yy)as Max.
destruct(YeHN t l base used slots d u c V V0 ltac:(lia)ltac:(lia))as(-> & ->).
left;split;[exact D|lia].
- intros b k c j[(B&_)|(-> & ->)] [(C&_)|(-> & ->)].
+exact(Apart b k c j B C).
+right;left;destruct(Below b k B)as(_&_&L);lia.
+right;right;destruct(Below c j C)as(_&_&L);lia.
+left;auto.
- intros l[(H&_)|(_&Bad)];[|discriminate].
destruct(Lists l H)as(d&u&c&List&_);exists d,u,c;exact List.
- exact(conj(or_intror(conj eq_refl eq_refl))(conj Ptr(conj Al Lim))).
Qed.
End Qcil.
Module Qcim.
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
Import Parameters.
Import alignment.
Import QN QT Qad Qae QJ QaP Qat QZ0.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QT4 Qru.
Import Qcil Qj1 Qfk Qau.
  Definition YisU(rows:word 64->table_instance->Prop) (R:word 64->N->Prop) (a:word 64):= (exists l,R l 24/\YC l 24 a) \/ (exists ad r,rows ad r/\(a=ad \/exists c k,YV r c k/\YC c k a)).
Theorem YisV {F}(s t:state 64 F)hp top rows R old packet(X:word 64->N->Prop):YeI3 s hp rows R old ->w2n hp<=w2n packet ->w2n packet+96<=w2n top ->Yn t top ->aligned 3 top ->w2n top<=w2n Yy ->memaddrs t=memaddrs s ->be t=be s -> (forall a,YisU rows R a ->memory t a=memory s a) ->YeL6 X top rows(YAW R packet) ->Yfk X t t top rows(YAW R packet)packet.
Proof.
intros((Rows&Pairs) &Regions)New Fit Ptr Al Lim Dom Byte Keep Sep.
refine(conj(conj _(conj Sep _))_).
- assert(Old:YeI2 t hp rows R).
{ split;[|exact Pairs].
intros ad r H.
destruct(Rows ad r H)as(Name&In& (Width&Row&Apart&Owned) &Rest).
assert(Same:forall c k a,YV r c k ->YC c k a ->memory t a=memory s a).
{ intros c k a Part Cell;apply Keep;right;exists ad,r;split;[exact H|right;exists c,k;auto]. }
split;[rewrite Keep;[exact Name|right;exists ad,r;auto]|].
split;[now rewrite Dom|split;[|exact Rest]].
exact(conj Width(conj(YeU s t hp r Row Dom Byte Same) (conj Apart(YYI s t hp r _ _ Row Dom Same Owned)))). }
refine(YeI4 t t hp top rows R _ Old ltac:(lia)eq_refl eq_refl(fun a _ _=>eq_refl)_ _).
+intros b len[(H&_)|(-> &_)];auto.
+intros l H;left;split;[exact H|discriminate].
- intros b len a H W;reflexivity.
- refine(YisT s t hp top R old packet Regions New Fit Ptr Al Lim _).
intros l H a Cell;apply Keep;left;exists l;auto.
Qed.
End Qcim.
Module QLa.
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
Import Parameters.
Import alignment.
Import QN QT Qae QJ QaP Qat QZ0.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QT4 Qru.
Import Qau.
Import Qcim QNh QaQ Qa8 Qat.
Import lemmas.
Import ListNotations.
Definition YisW(rows:word 64->table_instance->Prop) (R:word 64->N->Prop)p len:= (R p len/\len<>96) \/exists ad r,rows ad r/\((p=ad/\len=24) \/YV r p len).
Lemma YisX rows R a:YisU rows R a ->exists p len,YisW rows R p len/\YC p len a.
Proof.
intros[(l&H&C)|(ad&r&H& [->|(p&len&Part&C)])].
- exists l,24;split;[left;split;[exact H|discriminate]|exact C].
- exists ad,24;split;[right;exists ad,r;auto|unfold YC;lia].
- exists p,len;split;[right;exists ad,r;auto|exact C].
Qed.
Lemma YisY {F} X(origin s:state 64 F)hp rows R out:Yfk X origin s hp rows R out ->forall p len,YisW rows R p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n hp/\forall c k,X c k ->YU c k p len.
Proof.
intros(((Rows&_) &Sep&_) &Below&_)p len[(H&Ne)|(ad&r&H&Case)].
- destruct(Below p len H)as(A&B&C);refine(conj A(conj B(conj C _))).
intros c k O;destruct(Sep c k O)as(_&_&_&Clear&_);exact(Clear p len H).
- destruct(Rows ad r H)as(_&_& (_&Tr&_) &_&A&End).
destruct Case as[(-> & ->)|Part].
+refine(conj A(conj(N.le_refl _) (conj End _))).
intros c k O;destruct(Sep c k O)as(_&_&_&_&Clear);exact(proj2(Clear ad r H)).
+destruct(YC9 s hp r p len Tr Part)as(L&W&B).
refine(conj L(conj W(conj B _))).
intros c k O;destruct(Sep c k O)as(_&_&_&_&Clear);exact(proj1(Clear ad r H)p len Part).
Qed.
  Lemma YisZ(p c:word 64)len k:8<=len ->0<k -> (forall a,YC p len a ->YU a 8 c k) ->YU p len c k.
Proof.
unfold YC,YU;intros W K Clear.
destruct(N.le_gt_cases(w2n c)(w2n p)).
- specialize(Clear p ltac:(lia));lia.
- set(i:=N.min(w2n c)(w2n p+len-8)).
assert(E:w2n(n2w i:word 64)=i).
{ rewrite w2n_n2w,N.mod_small;[reflexivity|unfold i;pose proof(w2n_lt c);lia]. }
specialize(Clear(n2w i)ltac:(rewrite E;unfold i;lia)).
rewrite E in Clear;unfold i in Clear;lia.
Qed.
Import Qx9 QFc QD2 Quj.
Definition Yor {F}(s:state 64 F)hp tab rows R X p len:=YisW rows R p len \/YVl s hp tab 20 24(Yvn rows R X)p len.
Lemma Y8W {F} X(origin s:state 64 F)hp rows R out tab:Yfk X origin s hp rows R out ->YjL s hp tab rows R X ->forall p len,Yor s hp tab rows R X p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n hp/\forall c k,X c k ->YU c k p len.
Proof.
intros Group(_&Floor&Accounts)p len[J|J];assert(88<=sourceBase)by(vm_compute;discriminate).
- exact(YisY X origin s hp rows R out Group p len J).
- assert(Away:forall c k,X c k ->YU c k p len).
{ intros c k O;destruct(YKB s hp tab(Yvn rows R X) (YF1 rows) (Yvn rows R X)p len c k Accounts J(or_intror(or_introl O)));[now right|now left]. }
destruct J as(ks&ns&ord&pos&cap&Layout&End&Min&_&Sep&Piece).
pose proof(QD2.table_segments_fit s _ _ _ _ _ _ _ _ hp Layout End p len Piece)as Fit.
destruct Layout as((Tn&No&_) &Tk&Kn&_).
destruct Piece as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];repeat split;try assumption;lia.
Qed.
Lemma Yisa {F} X(origin s:state 64 F)hp rows R out tab bs tx msg fence first owns:Yfk X origin s hp rows R out ->YjL s hp tab rows R X ->Y7 s bs tx msg fence first owns ->Yj5 s bs tx msg owns X ->Y7 s bs tx msg fence first(Yor s hp tab rows R X).
Proof.
intros Group Accounts(h&old&fresh&warm&Ptr&A&Lim&BL&TL&MF&Ff&Fh&B&T&O&F0&W&G&ND&_)Cover.
pose proof Group as(_&_&_&_&_&_&H&_).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite Ptr in H;now injection H);subst h.
exists hp,old,fresh,warm;do 13(split;[assumption|]).
split;[|split;[exact ND|intros p len J;destruct(Y8W X origin s hp rows R out tab Group Accounts p len J)as(L&K&U&_);auto]].
split;[|exact(proj2 G)].
intros r I;pose proof(proj1(proj1 G r I))as Ready;split;[exact Ready|].
intros c k p len J Part.
destruct(Y8W X origin s hp rows R out tab Group Accounts c k J)as(_&Width&_&Away).
assert(Wide:8<=len).
{ destruct Ready as(_&_&Stride&_).
destruct Part as[(_& ->)|[(_& ->)|[(_& ->)|(_& ->)]]];nia. }
assert(Disjoint:YU p len c k).
{ apply YisZ;[exact Wide|lia|].
intros a Cell.
destruct(Cover hp old fresh warm Ptr O F0 W G a(or_intror(or_intror(or_intror(ex_intro _ r(ex_intro _ p(ex_intro _ len(conj I(conj Part Cell)))))))))as(b&n&D&Fit).
specialize(Away b n D);unfold YC in Fit;unfold YU in*;lia. }
unfold YU in*;tauto.
Qed.
Definition YBx(P:word 64->N->Prop) (c:word 64)k:=forall p n,P p n ->YU c k p n.
End QLa.
Module Qcin.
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
Import Parameters.
Import alignment.
Import QN QT QJ QaP Qat QZ0.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qru.
Import Qcil Qj1 Qau.
Import QAN QtZ QdB.
  Definition YYU(old X:word 64->N->Prop) (hp top packet:word 64):=forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n top/\YU b n packet 96/\ (w2n hp<=w2n b \/exists c k,old c k/\w2n c<=w2n b/\w2n b+n<=w2n c+k).
Import QLa.
Lemma Yisb {F}(origin s:state 64 F)old hp top rows R out packet X(dir:word 64):Yfk old origin s hp rows R out ->YYU(YBx(Yor s hp dir rows R old))X hp top packet ->YeL6 X top rows(YAW R packet).
Proof.
intros(((Rows&_) &Sep&_) &Below&_)Reserve b n Own.
destruct(Reserve b n Own)as(L&Size&Hi&Packet&Class).
refine(conj L(conj Size(conj Hi _))).
destruct Class as[New|(c&k&Prior&Lo&End)].
- split.
+intros p len[(H&_)|(-> & ->)];[|exact Packet].
right;destruct(Below p len H)as(_&_&Bound);lia.
+intros ad r H.
destruct(Rows ad r H)as(_&_& (_&Row&_) &_&_&Bound).
split;[|right;lia].
intros p len Part;right;pose proof(Yjm s hp r p len Row Part);lia.
- split.
+intros p len[(H&Ne)|(-> & ->)];[|exact Packet].
specialize(Prior p len(or_introl(or_introl(conj H Ne))));unfold YU in*;lia.
+intros ad r H;split.
*intros p len Part;specialize(Prior p len(or_introl(or_intror(ex_intro _ ad(ex_intro _ r(conj H(or_intror Part))))))).
unfold YU in*;lia.
*specialize(Prior ad 24(or_introl(or_intror(ex_intro _ ad(ex_intro _ r(conj H(or_introl(conj eq_refl eq_refl)))))))).
unfold YU in*;lia.
Qed.
Lemma Yisc {F}(origin s:state 64 F)old hp rows R out packet records zones records0 zones0:Yfk old origin s hp rows R out ->Ylw rows R records0 zones0 -> (forall ad,records ad ->records0 ad \/w2n hp<=w2n ad) -> (forall b len,YMr records zones b len ->YMr records0 zones0 b len \/w2n hp<=w2n b) ->Ye9p records zones packet 96 ->Ylw rows(YAW R packet)records zones.
Proof.
intros(((Rows&_) &_) &Below&_)Private Ads Zones(Packet&Apart)c k Piece.
assert(Old:R c k \/(exists ad r,rows ad r/\YV r c k) \/ (c=packet/\k=96)).
{ destruct Piece as[[(H&_)|Same]|Seg];auto. }
destruct Old as[H|[H|(-> & ->)]].
- destruct(Private c k(or_introl H))as(A&Z).
destruct(Below c k H)as(_&_&End).
split.
+intros ad R0;destruct(Ads ad R0)as[K|K];[exact(A ad K)|right;lia].
+intros b len R0;destruct(Zones b len R0)as[K|K];[exact(Z b len K)|right;lia].
- destruct(Private c k(or_intror H))as(A&Z).
destruct H as(ad&r&Member&Seg).
destruct(Rows ad r Member)as(_&_& (_&Row&_) &_).
pose proof(Yjm s hp r c k Row Seg)as End.
split.
+intros a R0;destruct(Ads a R0)as[K|K];[exact(A a K)|right;lia].
+intros b len R0;destruct(Zones b len R0)as[K|K];[exact(Z b len K)|right;lia].
- split;[exact Packet|].
intros b len(ad&i&Key&Zone);exact(Apart ad i b len Key Zone).
Qed.
End Qcin.
Module Qcio.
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
Import alignment.
Import Parameters.
Import Qnq QBv Qx9 Qln Qsx QQL QFc Quj Qau QJ Qab.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcil Qcin QD2 QLa.
Lemma Yisd(s t:S)hp top dir registry R old packet X:YjL s hp dir registry R old ->YYU(YBx(Yor s hp dir registry R old))X hp top packet ->w2n hp<=w2n packet ->w2n packet+96<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=Some(ValWord dir) -> (forall c k,YVl s hp dir 20 24(Yvn registry R old)c k ->forall a,YC c k a ->memory t a=memory s a) ->YjL t top dir registry(YAW R packet)X.
Proof.
intros(_&Low&A)Reserve New Fit Dom Byte Name Keep.
destruct(YKC _ _ _ _ _ A)as(ks&ns&ord&half&AT).
refine(conj Name(conj Low(Y44 _ _ _ _ _ ks ns ord half _))).
refine(Y9s s t hp top dir _ _ _ _ ks ns ord half AT ltac:(lia)Dom Byte _ _(fun _ V=>V)).
- intros c k a Part Word.
exact(Keep c k(YXR s hp dir _ _ ks ns ord half c k AT Part)a Word).
- apply YeLo;intros p len Own c k Seg.
pose proof(YXR s hp dir _ _ ks ns ord half c k AT Seg)as Piece.
assert(End:w2n c+k<=w2n hp).
{ destruct Piece as(keys&nodes&order&pos&cap&Layout&Bound&_&_&_&Part).
exact(table_segments_fit s _ _ _ _ _ _ _ _ hp Layout Bound c k Part). }
destruct Own as[[(Private&_)|(-> & ->)]|[Held|Member]].
+exact(YKB _ _ _ _ _ _ _ _ _ _ A Piece(or_introl Private)).
+left;lia.
+destruct(Reserve p len Held)as(_&_&_&_& [Fresh|(b&n&Prev&Start&Stop)]).
*left;lia.
*pose proof(Prev c k(or_intror Piece))as Apart.
unfold YU in*;lia.
+exact(YKB _ _ _ _ _ _ _ _ _ _ A Piece(or_intror(or_intror Member))).
Qed.
End Qcio.
Module Qcip.
Import Q6Q Q3y Qchs QOc Q9y QtQ QZQ Qa8 Qfy.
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
Import Qas Qfy QT QKb QJ Qab QqU Qsg QQX QBv QHB QRR QBA QN Qau QAN QfQ Q64 QaT QDz.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcht Qcio Qcin QdB QAN.
  End Qcip.
Module Q99.
Import Q6Q Q3y Qchs QOc Q9y QtQ QZQ Qa8 Qfy.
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
Import QeD Qas Qfy QT QKb QJ Qab QqU Qsg QQX QBv QHB QRR QBA QN Qau QAN QfQ Q64 Qag QaT QDz.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcht Qcio Qcin QdB QAN.
Import Qcip.
Import Qt8 Qag QeD Qab.
Local Example history_keeps_directory:keeps_key(strlit "bal_accounts")YhP body=true.
Proof. vm_compute;reflexivity. Qed.
End Q99.
Module Qciq.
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
Import Parameters.
Import alignment.
Import QN QT QJ QaP QZ0.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qau.
Import Qa8.
Import ListNotations.
Import SourceSemantics.
Import QbY Qab Qiz Qxa QaX Qeg QaT.
Import extra.
Import Qh5 QmM Qhl Qgv Qj7 Qh7.
Import Qas.
End Qciq.
Module Qcir.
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
Import Parameters.
Import alignment.
Import QN QT Qaa QJ QaP Qat QZ0.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qru.
Import Qau.
Import Qa8 Qat.
Import lemmas.
Import ListNotations.
Import QLa Qvd Qab QlP QFc Quj.
Lemma Yise {F} X(origin last en z finish sys:state 64 F)hp rows R packet tab(h:word 64):Yfk X origin last hp rows R packet ->YjL last hp tab rows R X ->Yj en=Yj last ->Ycd(Yor last hp tab rows R X)en z ->Yj sys=Yj finish ->w2n hp<=w2n h -> (forall a,w2n a+8<=w2n h ->a<>(packet+n2w 40)%w ->memory finish a=memory z a) ->Ycd(Yor last hp tab rows R X)last sys.
Proof.
intros Group Accounts E Keep S Le Mark p len a Part W.
destruct(Y8W X origin last hp rows R packet tab Group Accounts p len Part)as(_&_&End&_).
transitivity(memory finish a);[exact(f_equal(fun x=>memory x a)S)|].
rewrite Mark;[|unfold YC in W;lia|].
2: { intros Eq;subst a.
destruct Group as(((Rows&_) &_) &Below&_&Sep&_&Out&_).
destruct(Below packet 96 Out)as(_&_&Bound).
pose proof(Yo packet 40 ltac:(pose proof(w2n_lt hp);lia))as Off.
unfold YC in W.
destruct Part as[[(L&Ne)|(ad&r&H&Case)]|Table].
- destruct(Sep packet 96 p len Out L)as[(_&Eq)|Apart];[congruence|unfold YU in Apart;lia].
- destruct(Rows ad r H)as(_&_& (_&_&Clear&_) &Free&_).
destruct Case as[(-> & ->)|Part].
+specialize(Free packet 96 Out);unfold outside_bytes in Free;lia.
+specialize(Clear packet 96 p len Out Part);unfold YU in Clear;lia.
- pose proof(YKB last hp tab(Yvn rows R X) (YF1 rows) (Yvn rows R X)p len packet 96(proj2(proj2 Accounts))Table(or_introl Out))as Apart.
unfold YU in Apart;lia. }
rewrite(Keep p len a Part W);exact(f_equal(fun x=>memory x a)E).
Qed.
End Qcir.
Module QTt.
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
Import QcD Qbl Qbh Qu8 Qc0 QN Qau Qa8.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Import QtQ Qhj Qat QlP Qay.
  Definition scan_window(base pos:word 64):table_instance:= {|Yq:=base;Yau:=8;table_lanes:=1;table_arrays_at:={|array_keys:=base;array_nodes:=base;array_order:=pos;array_half:=1|}|}.
Lemma Yisf(P:word 64->N->Prop) (tx:word 64): (forall p n,P p n ->24<=n/\w2n p+n<=w2n tx) -> (exists base n,P base n/\96<=n) ->forall p n a,P p n ->YC p n a ->exists q, (forall c k,YV q c k ->24<=k/\ exists b len,P b len/\w2n b<=w2n c/\w2n c+k<=w2n b+len) /\ exists c k,YV q c k/\YC c k a.
Proof.
intros Bounds(base&size&Buf&Big)p n a Piece W.
destruct(Bounds p n Piece)as(Min&Upper).
set(i:=N.min(w2n a)(w2n p+n-24)).
set(pos:=n2w i:word 64).
assert(H:w2n pos=i).
{ unfold pos;rewrite w2n_n2w,N.mod_small;[reflexivity|unfold i;pose proof(w2n_lt a);lia]. }
unfold YC in W.
exists(scan_window base pos);split.
- intros c k Case.
change((c=base/\k=88) \/ (c=base/\k=24) \/ (c=base/\k=96) \/ (c=pos/\k=24))in Case.
destruct Case as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];split;try lia.
+exists base,size;repeat split;try assumption;lia.
+exists base,size;repeat split;try assumption;lia.
+exists base,size;repeat split;try assumption;lia.
+exists p,n;unfold i in*;repeat split;try assumption;lia.
- exists pos,24;split;[right;right;right;split;reflexivity|].
unfold YC;unfold i in*;lia.
Qed.
Definition Y1c(sys:S)bs(tx arr:word 64) (P:word 64->N->Prop) := (forall c len,P c len ->w2n arr+128<=w2n c/\24<=len/\w2n c+len<=w2n tx) /\ (exists base n,P base n/\96<=n) /\ (exists w prev,Yaz sys w prev/\forall b k c len,YV prev b k ->P c len ->YU b k c len) /\ (forall u,account_snapshot sys u bs tx ->forall hp old,List.Forall2(YaV u bs)(block_rows++[YaJ])old -> (forall r,List.In r old ->YaD u hp r) ->forall r,List.In r old ->forall b k c len,YV r b k ->P c len ->YU b k c len).
Theorem Yisg(sys s t:S)bs tx arr P:w2n bs+80<=w2n arr+128 ->w2n(YD bs)<=w2n arr+128 ->Y1c sys bs tx arr P -> (forall q,target_clear sys bs tx arr q ->forall c k,YV q c k ->w2n arr+128<=w2n c ->forall a,YC c k a ->memory t a=memory s a) ->Ycd P s t.
Proof.
intros Floor Key(Bounds&Buffer& (w&prev&Cache&Gap) &Rows)Keep p n a Piece W.
destruct(Yisf P tx(fun b len J=>proj2(Bounds b len J))Buffer p n a Piece W)as(q&Cover&c&k&Seg&Cell).
assert(Limits:forall b len,YV q b len ->w2n arr+128<=w2n b/\24<=len/\w2n b+len<=w2n tx).
{ intros b len Part;destruct(Cover b len Part)as(Size&d&m&D&L&R).
specialize(Bounds d m D);lia. }
refine(Keep q _ c k Seg(proj1(Limits c k Seg))a Cell).
split;[intros b len Part;specialize(Limits b len Part);lia|].
split.
- intros b len d m(-> & ->)Part;left;unfold Ydl;specialize(Limits d m Part);lia.
- split.
+exists w,prev;split;[exact Cache|].
intros b len d m B Part;destruct(Cover d m Part)as(_&e&l&E&L&R).
specialize(Gap b len e l B E);unfold YU in*;lia.
+intros u Step hp old O Ready r I b len d m B Part.
destruct(Cover d m Part)as(_&e&l&E&L&R).
specialize(Rows u Step hp old O Ready r I b len e l B E);unfold YU in*;lia.
Qed.
End QTt.
Module Qcis.
Import HostMemory.
Import Base Classical.
Import words.
Import panSem.
Import QZQ Qau.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QTt Qu8 Qa8 QaP.
End Qcis.
Module Qcit.
Import HostMemory.
Import Base Classical.
Import words.
Import panSem.
Import QZQ QQQ Qc0 Qw1 Qay Qhj QbO Qat Qau QZ Qaa QlP.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QTt Qu8 QcD Qa8 QaP.
Import QtQ Q4g.
Import finite_map.
  Theorem Yish(last z sys:S)bs arr tx packet hp h0 previous prior oldOwn oldTx world item ws ix:YaD last hp ix ->w2n arr+128<=w2n(Yq ix) ->w2n bs+80<=w2n arr+128 ->w2n(YD bs)<=w2n arr+128 ->w2n bs+80<=w2n packet ->w2n hp<=w2n h0 ->w2n h0<=w2n tx ->YhU z h0 oldOwn bs oldTx arr previous prior ->oldOwn packet 96 -> (forall b k,YV ix b k ->oldOwn b k) ->Yaz last ws item ->Yaz sys world item -> (forall v q,Yaz last v q ->forall b len c k,YV ix b len ->YV q c k ->w2n bs<w2n c+k ->YU b len c k) -> (forall a,w2n a+8<=w2n h0 ->a<>(packet+n2w 40)%w ->memory sys a=memory z a) ->target_clear sys bs tx arr ix.
Proof.
intros R Floor Order KeyBound Before Age Upper Top Packet Inc Start Live Cache Write.
assert(Span:forall c len,YV ix c len ->w2n arr+128<=w2n c/\24<=len/\w2n c+len<=w2n tx).
{ intros c len Part.
destruct(Ydo last hp ix c len R Part)as(A&C).
destruct R as(Base&_&Stride&Contents).
pose proof(YhM last hp _ _ _ _ Contents Base Stride c len Part)as(_&B&_);lia. }
split;[intros c len Part;specialize(Span c len Part);lia|].
split.
- intros b len d m(-> & ->)Part;left;unfold Ydl;specialize(Span d m Part);lia.
- split.
+exists world,item;split;[exact Live|].
intros b k c len Seg Part.
destruct(N.lt_ge_cases(w2n bs)(w2n b+k))as[High|Low].
*specialize(Cache ws item Start c len b k Part Seg High);unfold YU in*;lia.
*left;specialize(Span c len Part);lia.
+intros build FromSys ht old Table Fresh r I b k c len Seg Part.
pose proof Top as(_&_&_&_&_&Rows&_&Ready& (Group&_) &_&Gap&Bounds&_&Key&_).
pose proof(proj2(proj2(Bounds packet 96 Packet)))as Limit.
pose proof(w2n_lt h0)as Cap.
assert(Slots:forall i,i<=72 ->Yl sys bs i=Yl z bs i).
{ intros i Bound;unfold Yl;apply Write.
- rewrite Yo by lia;lia.
- intros Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by lia;lia. }
assert(Kept:forall q,List.In q(previous++prior) ->YaD z h0 q ->Ycd(YV q)z sys).
{ intros q In ReadyQ p width a Piece0 Cell.
pose proof(proj2(Ydo z h0 q p width ReadyQ Piece0))as Fit.
pose proof(proj2(Group q In)packet 96 p width Packet Piece0)as Away.
unfold YC in Cell;unfold YU in Away.
apply Write;[lia|]. intros ->;rewrite Yo in Cell by lia;lia. }
pose proof(YilV z sys bs tx h0 previous Rows Ready Slots(fun r I=>Kept r(in_or_app _ _ _(or_introl I))(Ready r I)))as Seed.
destruct(N.lt_ge_cases(w2n b) (w2n tx))as[Early|Late].
*destruct(Y65 z build bs tx h0 previous Rows Ready(Ycg z sys build bs tx Seed FromSys)ht old Table Fresh r I b k Seg Early)as(q&Q&Piece).
destruct(proj2(Group q(in_or_app _ _ _(or_introl Q)))c len b k(Inc c len Part)Piece);[now right|now left].
*right;specialize(Span c len Part);lia.
Qed.
End Qcit.
Module Qciu.
Import HostMemory.
Import Base Classical.
Import words.
Import panSem.
Import QZQ Qw1 Qay Qat Qau Qaa QlP.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QTt Qru Qu8 QcD Qa8 QaP.
Import QtQ Q4g.
Import finite_map.
Import Qcit Q3P Qcy QcA Qb2.
Import panProps.
  Theorem Yisi(last origin z sys:S)bs arr tx packet hp h0 previous prior oldOwn oldTx world item ix registry regions X:Yfk X origin last hp registry regions packet ->YaD last hp ix -> (forall b k,YV ix b k ->X b k) ->w2n arr+128<=w2n(Yq ix) ->w2n bs+80<=w2n arr+128 ->w2n(YD bs)<=w2n arr+128 ->w2n bs+80<=w2n packet ->w2n hp<=w2n h0 ->w2n h0<=w2n tx ->YhU z h0 oldOwn bs oldTx arr previous prior ->oldOwn packet 96 -> (forall b k,YV ix b k ->oldOwn b k) ->Ycd(YV ix)last z ->memaddrs sys=memaddrs last ->be sys=be last ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yq ix)) ->YFS sys bs ->Yaz sys world item -> (forall a,w2n a+8<=w2n h0 ->a<>(packet+n2w 40)%w ->memory sys a=memory z a) ->YaD sys tx ix/\ target_clear sys bs tx arr ix.
Proof.
intros((_&Sep&_) &_&_&_&_&Region&_)Ready Covered Floor Order Key Before Age Upper Top Packet Inc Kept Dom Byte Name(q&Named&Read&Cache)Live Write.
assert(At:forall bound:word 64,w2n hp<=w2n bound ->YaD sys bound ix).
{ intros bound Grow;destruct Ready as(Base&Width&Wide&Contents).
refine(conj Base(conj Width(conj Wide(Yf8 last sys hp bound _ _ _(table_lanes ix)_ Contents Grow Width eq_refl Dom Byte _)))).
intros b len a Part Cell.
destruct(Sep b len(Covered b len Part))as(_&_&End&Apart&_).
specialize(Apart packet 96 Region).
refine(eq_trans(Write a _ _) (Kept b len a Part Cell));unfold YC in Cell;[lia|].
intros ->;unfold YU in Apart.
pose proof Top as(_&_&_&_&_&_&_&_&_&_&_&Bounds&_).
pose proof(proj2(proj2(Bounds packet 96 Packet)))as Limit.
rewrite Yo in Cell by(pose proof(w2n_lt h0);lia);lia. }
rewrite Named in Name;injection Name as Same.
rewrite Same,(Yrq sys h0 ix(YaQ sys h0 ix(At h0 Age)))in Read.
subst q;split;[apply At;lia|].
exact(Yish sys z sys bs arr tx packet h0 h0 previous prior oldOwn oldTx world item world ix(At h0 Age)Floor Order Key Before(N.le_refl _)Upper Top Packet Inc Live Live Cache Write).
Qed.
End Qciu.
Module Qciv.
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
Import QaC QcD QHd Qb2 Qas QCK QZ QT Qdj QbU Qbos QQ Qc9L QJ Q3P QCV Qlt QN Qau QG Qc5T Qay Qxk QAd QvH QtF QuB QdJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qciu QtQ Qc9b QlP QcD QDA Qae.
Theorem Yisj(initial s z sys:state 64 HostMemory.HostMemory)ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X h bound world item:let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let bytes:=w2n stop-w2n packet in w2n msg+176<=w2n packet ->mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)s ->YdZ s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Ymz X s dir packet) ->Ydg s bs tx buf arr msg owns X ->YXC s bs tx sources ->YlX s bs bo buf(Yde sources) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->owns bs 80 ->owns tx 72 ->88<=w2n(YD bs) ->w2n(YD bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->Ye7 s bs arr ->Yb7 s tx ->Yh5 s tx hp0 outer sources ->YhG s hp0 sources X -> (forall r,List.In r sources ->w2n tx+72<=w2n(Yq r)) -> (forall r q,List.In r sources ->List.In q sources ->Yq r<>Yq q ->Yav(YV r)q) -> (forall bw,Yl s bs 32=panSem.Word bw ->Yep s bw) ->evaluate(Yh guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->YjK s bs tx buf arr ->Ymp s msg ->named_storage_index_covered s X ->96<=bytes ->(forall r,List.In r sources ->Yau r=32 ->w2n packet+96<=w2n(Yq r)) ->w2n bs+80<=w2n arr+128 ->w2n bs+80<=w2n packet ->Yn z h ->w2n h<=w2n bound ->memaddrs sys=memaddrs s ->be sys=be s ->FLOOKUP(globals sys)(Yag true)=FLOOKUP(globals s)(Yag true) ->YFS sys bs ->Yaz sys world item -> (forall a,w2n a+8<=w2n h ->a<>(packet+n2w 40)%w ->memory sys a=memory z a) ->exists ix,FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yq ix)) /\ Yau ix=60/\YaD sys bound ix/\target_clear sys bs bound arr ix/\ w2n arr+128<=w2n(Yq ix) /\(forall b k,YV ix b k ->X b k).
Proof.
intros owns bytes Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Protected Headers Cover Big Late OrderB RoomB Hp Bound Dom Byte Key Cache LiveSys Write.
destruct(YW7 s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X Reg Work Order Front Small Before Fit)as(origin&registry&reg&ks&ns&ord&half&parts1&records1&zones1&hpt&row&st&Name&Size& (Live&_) &Ht&_&_&_&_&_&SlotRow&ReadyRow&_&_&_&_&_&RetRow&_).
destruct(Peers hpt row st Ht RetRow Name Size Live)as(End&_&ReadApart&Apart).
pose proof(YhaZ s bs tx msg fence first owns buf arr hpt st(proj1 Reg)Protected Headers Ht Name Live)as Reserve.
assert(Sep:forall r,List.In r sources ->Yau r=32 ->Yav(YV st)r).
{ intros r I Width;apply YCN;intros b k c l Seg.
apply(Apart b k c l);exists r;auto. }
destruct(YhaQ initial s z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X(YV st)Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Reserve Sep)as(_& (region&Inc&Keep&_) &_).
destruct(Yhbd initial s z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X(YV st)Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Reserve Sep Big Late)as(top&previous&prior&oldOwn&Top&_&Packet&More& (limit&_&Limit&Grow) &_).
assert(top=h)by(pose proof(proj1 Top)as H;unfold Yn in H,Hp;rewrite Hp in H;now injection H);subst top.
specialize(Grow hpt Ht).
assert(Low:w2n arr+128<=w2n(Yq st)).
{ destruct(proj1 Reg)as(hp&old&fresh&warm&H&Al&Cap&B&Gl&F&Msg&End0&Bs&Ts&Bl&Tr&W&Group&_).
unfold Yn in Ht,H;rewrite Ht in H;injection H as<-.
exact(proj1(Protected hpt old fresh st Ht Bl Tr(fun r I=>proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))Name Live)). }
pose proof(Cover hpt st Ht Name Live)as Covered.
pose proof Reg as(_&hp&parts&records&zones&old&fresh&index&A&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& (start&registry' &regions&Group0&_) &_) &_).
unfold Yn in Ht,A;rewrite Ht in A;injection A as<-.
assert(Kept:Ycd(YV st)s z).
{ intros b k a Part Word;exact(Keep b k a(Inc b k(or_intror(or_intror Part)))Word). }
pose proof(Yisi s start z sys bs arr bound packet hpt h previous prior oldOwn tx world item st registry' regions X Group0 Live Covered Low OrderB ltac:(lia)RoomB ltac:(lia)Bound Top Packet More Kept Dom Byte(eq_trans Key Name)Cache LiveSys Write)as(Ready&Clear).
exists st;exact(conj(eq_trans Key Name)(conj Size(conj Ready(conj Clear(conj Low Covered))))).
Qed.
End Qciv.
Module Q4o.
Import Q4g QHd Q0x Qab.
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
Import QaC QHd Qb2 Qas QT QbU QJ Q3P Q4g QN Qau Qxk QAd.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q6Q QqT Qru Quj QzW Qae.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q3y Qc9M Qa8 Q4g.
Import Q3z QLa QaC QAN QlP.
  Definition Yisk(sys:S)bs(arr:word 64)item(last:S)hp dir origin packet registry regions records zones X:=exists ws pl msg,Yfk X origin last hp registry regions packet/\ YjL last hp dir registry regions X/\ Ylw registry regions records zones/\ YhB last ws bs pl msg X item/\ X(n2w 88)(w2n arr+128-88) /\ FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord dir) /\ Yhad sys bs hp/\ (forall top,Yn sys top ->w2n hp<=w2n top) /\ memaddrs sys=memaddrs last/\be sys=be last/\ Ycd(Yor last hp dir registry regions X)last sys.
Import QTt Qcis QdB Q98.
Import QFU QtQ.
Definition Yisl(sys:S)bs tx arr(oldX:word 64->N->Prop) :=exists ix,FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yq ix)) /\ Yau ix=60/\YaD sys tx ix/\target_clear sys bs tx arr ix/\ w2n arr+128<=w2n(Yq ix) /\(forall b k,YV ix b k ->oldX b k).
Definition Yism(last sys:S)hp dir packet bs arr buf records zones X:=exists pl rows n bo tx log cell floor stop msg fence first parts,let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in YkM last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\ Ydg last bs tx buf arr msg owns X/\ YcW last hp dir parts records zones/\ YjK last bs tx buf arr/\Y5j last sys dir/\YNq last sys/\ YhaT last bs/\Ymp last msg/\Yhah last sys/\ (exists st,FLOOKUP(globals last)(Yag true)=Some(ValWord(Yq st)) /\ Yau st=60/\Yrz last hp parts records zones st) /\ (forall bound,Yn sys bound ->YFS sys bs ->Yisl sys bs bound arr X).
End Q4o.
Module Qciw.
Import Q6Q Q3y Qchs QOc Q9y QtQ QZQ Qa8 Qfy.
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
Import QaC Qb2 Qas Qfy QT QbU QKb QDA QnO QJ Qab QqU Qsg QQX QBv QHB QRR QBA Qlt QN Qat Qau Qxk QAN QBX QAd QfQ QFx QFU Q64 QaT QDz.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcht Qcio Qcin QdB Qlt QAN QBX Qxk.
Import Qcip.
Import Qt8 Qab.
Import Q99 Q4o QTt Q3z QtQ.
  Definition Yisn(registry:word 64->table_instance->Prop) (regions:word 64->N->Prop) (b:word 64)n:=forall c k,regions c k \/ (exists ad r,registry ad r/\YV r c k) ->YU b n c k.
Definition Yiso registry regions:=fun ad=>Yisn registry regions ad 40.
Definition Yisp registry regions:YzV:=fun _ _=>Yisn registry regions.
  Definition Yisq(sys b:S)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first hp0 oldX records0 zones0:=let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in exists X,YjK b bs tx buf arr/\YbG b msg/\YzW b/\ YrH sys b/\named_storage_index_covered b X/\ Ydg b bs tx buf arr msg owns X/\ YdZ b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun hp parts records zones=>YYU oldX X hp0 hp packet/\ (forall ad,records ad ->records0 ad \/w2n hp0<=w2n ad) /\ (forall c k,YMr records zones c k ->YMr records0 zones0 c k \/w2n hp0<=w2n c) /\ exists ix,FLOOKUP(globals b)(Yag true)=Some(ValWord(Yq ix)) /\ Yau ix=60/\Yrz b hp parts records zones ix) .
End Qciw.
Module Qcix.
Import Base Classical.
Import words.
Import finite_map.
Import panSem.
Import Qln QdB Qau Qat Qa8.
Import QqE QBR Qgi Qad QxT.
Open Scope N_scope.
  Definition Yisr(zs:YzV)(area:word 64->N->Prop):YzV:=fun ad k b len=>YxO(zs ad k)b len/\ YxO area b len.
Lemma Yiss {F}(s:state 64 F)hp dir ps rs zs area:YcW s hp dir ps rs zs ->YhZO s rs area ->YcW s hp dir ps rs(Yisr zs area).
Proof.
intros(H&Name&Low&Bounds&Index& [At Rc Cov Sep Pair Fit])Reads.
refine(conj H(conj Name(conj Low(conj Bounds(conj Index _)))));constructor.
- intros ad A k;destruct(At ad A k)as(l&d&n&cap&Slot&W&Used&Cap&Width&Order&Next&Span&Head&Buf).
destruct(Reads ad A k)as(r&q&m&c&S& (D&_&C) &_&_&_&_&_&Room&Hd&Data).
rewrite Slot in S;injection S as<-.
destruct W as(D0&Count&C0);rewrite D0 in D;injection D as<-.
rewrite C0 in C;injection C as Eq.
pose proof(w2n_lt Yy)as Limit.
rewrite !N.mod_small in Eq by nia;subst c.
exists l,d,n,cap;split;[exact Slot|split;[unfold Yfa;auto|]].
do 6(split;[assumption|]);split.
+exists l,24;split;[split;assumption|lia].
+exists d,(cap*Yuu k);split;[split;assumption|lia].
- exact Rc.
- intros ad k b n A[(p&m&Z&L&U)_].
destruct(Cov ad k p m A Z)as(q&r&Q&B&E);exists q,r;split;[exact Q|lia].
- intros ad peer k b n A B[(p&m&Z&L&U)_].
specialize(Sep ad peer k p m A B Z);unfold YU in*;lia.
- intros ad peer i j A B Diff b n p k[(q&m&Z&L&U)_] [(r&t&T&E&G)_].
specialize(Pair ad peer i j A B Diff q m r t Z T);unfold YU in*;lia.
- intros ad k b n A[(p&m&Z&L&U)_];specialize(Fit ad k p m A Z);lia.
Qed.
End Qcix.
Module Qciy.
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
Import QdB QCh Qln Qau Qa8.
Open Scope N_scope.
Import Qsx Qx9 QFc Quj QLa Qfh QlP.
  Lemma Yist {F}(s:state 64 F)hp dir registry R X parts b n:YjL s hp dir registry R X ->YVl s hp dir 20 24 parts b n ->Yor s hp dir registry R X b n.
Proof.
intros(_&_&Accounts)(ks&ns&ord&pos&cap&Layout&Limit&Min&Count&Sep&Piece).
right;exists ks,ns,ord,pos,cap;do 4(split;[assumption|]);split;[|exact Piece].
apply YeLo;intros p len Own c k Seg.
refine(YKB s hp dir _ _ parts c k p len Accounts _ Own).
exists ks,ns,ord,pos,cap;repeat first[assumption|split].
Qed.
Theorem Yisu {F}(s t:state 64 F)hp top dir registry R X parts records zones:YjL s hp dir registry R X ->YcW s hp dir parts records zones ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->Ycd(Yor s hp dir registry R X)s t ->Yov t top dir 20 24 parts(fun _ ad=>records ad).
Proof.
intros Accounts(_&_&_&_&Index&_)Grow D B Keep.
refine(Ye9c s t hp top dir 20 24 3 parts parts records Index Grow D B eq_refl(or_introl(or_introl eq_refl)) (or_introl eq_refl)_).
intros b n P a W;exact(Keep b n a(Yist s hp dir registry R X parts b n Accounts P)W).
Qed.
Lemma Yisv {F}(s:state 64 F)hp tab parts records zones more others:YcW s hp tab parts records zones ->Yov s hp tab 20 24 more(fun _ ad=>others ad) ->YcW s hp tab parts(fun v=>records v/\others v)zones.
Proof.
intros(H&N&L&B&Index&Lists)Alt.
refine(conj H(conj N(conj L(conj B(conj(YhZo s hp tab parts records more others Index Alt)_))))).
destruct Lists as[A C D E G I];constructor.
- intros v[R _];exact(A v R).
- intros v[R _];exact(C v R).
- intros v k b len[R _];exact(D v k b len R).
- intros v q k b len[R _][Q _];exact(E v q k b len R Q).
- intros v q k j[R _][Q _];exact(G v q k j R Q).
- intros v k b len[R _];exact(I v k b len R).
Qed.
End Qciy.
Module Qciz.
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
Import QdB QCh Qel Qln Qat Qau Qa8.
Open Scope N_scope.
  Lemma Yisw {F}(s x:state 64 F)top hp tab parts records more others:Yov s hp tab 20 24 parts(fun _ v=>records v) ->Yov(set_memory(memory s)x)top tab 20 24 more(fun _ v=>others v) ->Yov s hp tab 20 24 parts(fun _ v=>records v/\ others v).
Proof.
intros[E|(Live&ns&nx&Nodes&Next&Values)]Alt;[now left|right;split;[exact Live|]].
exists ns,nx;split;[exact Nodes|split;[exact Next|]].
intros i v Range Tag Val t Agree;split;[exact(Values i v Range Tag Val t Agree)|].
destruct Alt as[(ks&ms&ord&half&_&Header&_)|(_&ms&mx&M&X&Entries)].
- pose proof(proj2(Header 64(n2w 1) (or_intror(or_introl eq_refl))))as One.
change(QZ.Yl s tab 64=Word(n2w 1))in One;rewrite(proj2 Next)in One;injection One as ->.
change(0<w2n i<1)in Range;lia.
- pose proof(proj2 M)as N;change(QZ.Yl s tab 40=Word ms)in N;rewrite(proj2 Nodes)in N;injection N as<-.
pose proof(proj2 X)as P;change(QZ.Yl s tab 64=Word mx)in P;rewrite(proj2 Next)in P;injection P as<-.
exact(Entries i v Range Tag Val s(fun _ _ _ _ _=>eq_refl)).
Qed.
Import QlL Qms QxT Q58 QBA Qx9 Qaa Qab.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Theorem Yisx(x tailfin before b:S)dir area tx packet stop bs pl rows count bo arr log buf msg fence first hp parts records:YdG x dir(Yc2 area tx) ->YLa x tailfin tx ->YlJ tailfin before bs pl rows count bo arr tx log buf msg fence first packet stop ->Yj b=Yj before ->w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->Yov b hp dir 20 24 parts(fun _ ad=>records ad) ->exists others,Yov b hp dir 20 24 parts(fun _ ad=>records ad/\others ad) /\ (forall ad,records ad/\others ad ->area ad 40) /\ YhZO b(fun ad=>records ad/\others ad)area.
Proof.
intros(top&ps&rs&zs&D&Read&_&Lists)Past(_&_&_&Write&_)Frame Low Fit Index.
assert(Keep:forall p n,YeK x top dir ps rs zs p n ->forall a,YC p n a ->memory b a=memory x a).
{ intros p n P a W;destruct(Yn1 x top dir ps rs zs D p n P)as(L&N&_).
pose proof(proj1(Read p n P))as U.
rewrite(f_equal(fun z=>memory z a)Frame:memory b a=memory before a).
rewrite Write;[exact(Past p n a L N U W)|].
intros i I ->;unfold YC in W;rewrite Yo in W by(pose proof(w2n_lt stop);lia);lia. }
exists rs;split.
- refine(Yisw b x top hp dir parts records ps rs Index _).
destruct D as(_&_&_&_&Alt&_).
refine(Ye9c x(set_memory(memory b)x)top top dir 20 24 3 ps ps rs Alt(N.le_refl _)eq_refl eq_refl eq_refl(or_introl(or_introl eq_refl)) (or_introl eq_refl)_).
intros p n P;exact(Keep p n(or_introl P)).
- split;[intros ad[_ A];exact(proj2(Read ad 40(or_intror(or_introl(conj A eq_refl)))))|].
pose proof(YhZP x b top dir ps rs zs _ Lists Keep)as After.
intros ad[_ A]k;refine(YE7 b(Yc2 area tx)area _ _ _ _(After ad A k)).
intros p n P;exact(proj2 P).
Qed.
End Qciz.
Module Qcj0.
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
Import Qau QeN Qat Qfw Qae QaT Qa8 QT QJ QaP Qit QdB Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT Qit Qab QJ Qat Qae.
Open Scope N_scope.
Import Qa8 Ql5 Qln QBR.
Import Qlt Qcix QxT QCh Qciy QeN QdB.
  Lemma Yisy {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(extra next:word 64 -> (word 64->N->Prop) -> (word 64->Prop) ->YzV ->Prop)more(others:word 64->Prop)area top:YdZ s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns extra ->Yn s top ->Yov s top dir 20 24 more(fun _ ad=>others ad) ->YhZO s others area -> (forall ps rs zs,YcW s top dir ps rs zs ->extra top ps rs zs ->next top ps(fun ad=>rs ad/\others ad) (Yisr zs area)) ->YdZ s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns next.
Proof.
intros(T&hp&parts&records&zones&old&fresh&index&H&Dir&Rows&Tx&Group&Ready&Sep&Name&Bytes&Low&Live&Apart&Away&Safe&Floor&Bound&Scan& ((Prot&Warm) &E) &IX)Hp Alt Reads Step.
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
set(rs:=fun ad=>records ad/\others ad);set(zs:=Yisr zones area).
assert(P:forall b k,YcL parts records zones b k ->YcL parts rs zs b k).
{ intros b k(Cov&Rec&Z);split;[exact Cov|split].
- intros ad[A _];exact(Rec ad A).
- intros ad j p len[A _] [(q&m&Q&L&U)_].
specialize(Z ad j q m A Q);unfold YU in*;lia. }
assert(Table:forall r,YuV parts records zones r ->YuV parts rs zs r).
{ intros r R b k K;exact(P b k(R b k K)). }
split;[exact T|exists top,parts,rs,zs,old,fresh,index].
split;[exact Hp|split].
- apply Yiss.
+exact(Yisv s top dir parts records zones more others Dir Alt).
+intros ad[_ A];exact(Reads ad A).
- do 4(split;[assumption|]);split;[intros r R;exact(Table r(Sep r R))|].
do 6(split;[assumption|]);split;[exact(Table index Safe)|split].
+destruct Floor as(L&A&Z);split;[exact L|split].
*intros ad[R _];exact(A ad R).
*intros ad j b k[R _] [(q&m&Q&B&U)_];specialize(Z ad j q m R Q);lia.
+split;[exact Bound|split].
*destruct Scan as(B&X&C&Y&K);exact(conj(P _ _ B)(conj(P _ _ X)(conj(P _ _ C)(conj(P _ _ Y)(P _ _ K))))).
*split;[|exact IX];split;[|exact(Step parts records zones Dir E)].
split;[exact(P _ _ Prot)|].
destruct Warm as(W&warm&Rep&All);split;[exact(P _ _ W)|exists warm;split;[exact Rep|]].
intros r R;destruct(All r R)as(A&B);exact(conj A(Table r B)).
Qed.
End Qcj0.
Module Qcj1.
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
Import Qau Qat Qfw QaT Qa8 QT QJ QaP Qb2 Qit QdB Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT Qit Qab QJ Qat.
Open Scope N_scope.
Import Qa8 Qln QBR.
Import Qlt QFU QqE QdB Qb2.
Import Qciz Qcj0 QlL Qms Q58 QBA Qcin.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yisz(x tailfin before b:S)dir area tx packet stop bs pl rows n bo arr log buf msg fence first cell floor owns oldX X hp0:YdG x dir(Yc2 area tx) -> (forall p len,YxO area p len ->area p len) ->YLa x tailfin tx ->YlJ tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->Yj b=Yj before ->w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->let bytes:=w2n stop-w2n packet in YdZ b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun hp parts records zones=>YYU oldX X hp0 hp packet/\ exists ix,FLOOKUP(globals b)(Yag true)=Some(ValWord(Yq ix)) /\ Yau ix=60/\Yrz b hp parts records zones ix) ->YdZ b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun hp parts records zones=>YYU oldX X hp0 hp packet/\ (forall ad,records ad ->area ad 40 \/w2n hp0<=w2n ad) /\ (forall c k,YMr records zones c k ->YMr(fun ad=>area ad 40) (fun _ _=>area)c k \/w2n hp0<=w2n c) /\ exists ix,FLOOKUP(globals b)(Yag true)=Some(ValWord(Yq ix)) /\ Yau ix=60/\Yrz b hp parts records zones ix).
Proof.
intros Read Down Past Pub Frame Low Fit bytes Scan.
pose proof Scan as(_&hp&parts&records&zones&old&fresh&index&H& (_&_&_&_&I&_) &_).
destruct(Yisx x tailfin before b dir area tx packet stop bs pl rows n bo arr log buf msg fence first hp parts records Read Past Pub Frame Low Fit I)as(others&Alt&Ad&Lists).
refine(Yisy b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns _ _ parts _ area hp Scan H Alt Lists _).
intros ps rs zs D(Res&ix&Name&Width&Ready&Protected).
split;[exact Res|split;[intros ad[_ A];left;exact(Ad ad A)|split]].
- intros c k(ad&i& [_ A] &_&Cover);left;exists ad,i;split;[exact(Ad ad A)|exact(Down c k Cover)].
- exists ix;split;[exact Name|split;[exact Width|split;[exact Ready|]]].
intros p len P;destruct(Protected p len P)as(Cov&Rec&Z);split;[exact Cov|split].
+intros ad[A _];exact(Rec ad A).
+intros ad j q m[A _] [(r&t&R&L&U)_].
specialize(Z ad j r t A R);unfold YU in*;lia.
Qed.
End Qcj1.
Module Qcj2.
Import Q6Q Q3y Qchs QOc Q9y QtQ QZQ Qa8 Qfy.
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
Import QaC Qb2 Qas Qfy QT QbU QKb QDA QnO QJ Qab QqU Qsg QQX QBv QHB QRR QBA Qlt QN Qat Qau Qxk QAN QBX QAd QfQ QFx QFU Q64 QaT QDz.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcht Qcio Qcin QdB Qlt QAN QBX Qxk.
Import Qcip.
Import Qt8 Qab.
Import Q99 Q4o QTt Q3z QtQ.
Import Qciw Qcj1 QlL Qms Q58 QBA.
Definition Yit0(sys b:S)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first hp0 oldX:=let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in exists X,YjK b bs tx buf arr/\YbG b msg/\YzW b/\ YrH sys b/\named_storage_index_covered b X/\ Ydg b bs tx buf arr msg owns X/\ YdZ b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun hp parts records zones=>YYU oldX X hp0 hp packet/\ exists ix,FLOOKUP(globals b)(Yag true)=Some(ValWord(Yq ix)) /\ Yau ix=60/\Yrz b hp parts records zones ix) .
Theorem Yit1(sys x tailfin before b:S)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first hp oldX registry regions:YiB sys(Yc2(Yc2(Yisn registry regions)tx)) -> (forall area,YiB sys(Yc2 area) ->YdG x dir area) ->YLa x tailfin tx ->YlJ tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->Yj b=Yj before ->w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->Yit0 sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp oldX ->Yisq sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp oldX(Yiso registry regions) (Yisp registry regions).
Proof.
intros Seed At Past Pub Frame Low Size(X&P&W&A&O&C&Work&Scan).
exists X;do 6(split;[assumption|]).
refine(Yisz x tailfin before b dir(Yisn registry regions)tx packet stop bs pl rows n bo arr log buf msg fence first cell floor _ oldX X hp(At _ Seed)_ Past Pub Frame Low Size Scan).
intros p len(q&m&Q&L&U)c k K;specialize(Q c k K);unfold YU in*;lia.
Qed.
End Qcj2.
Module Qcj3.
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
Import QdB Qel Qln Qat Qau Qa8.
Open Scope N_scope.
Import QFc Quj.
Import QxT Qms Qru QW0 QAN QBR.
  Lemma Yit2 {F}(origin s:state 64 F)hp tab parts records zones bs X registry R packet(area:word 64->N->Prop):Yfk X origin s hp registry R packet ->YjL s hp tab registry R X ->YcW s hp tab parts records zones ->Ylw registry R records zones ->YCk s bs X -> (forall b len,(forall c k,R c k \/ (exists ad r,registry ad r/\YV r c k) ->YU b len c k) ->area b len) ->YhZQ s hp tab parts records zones(Yc2 area hp).
Proof.
intros((_&Sep&_) &_) (_&_&Accounts)Dir Private Ind Clear.
pose proof Dir as(H&_&_&_&_&Lists).
pose proof Lists as[At _ _ _ _ Limit].
assert(Zone:forall b len,YMr records zones b len ->Yc2 area hp b len).
{ intros b len Z;split.
- destruct Z as(ad&j&A&J);exact(Limit ad j b len A J).
- apply Clear;intros c k K;exact(proj2(Private c k K)b len Z). }
split.
- intros b len Piece;split;[exact(proj2(proj2(Yn1 s hp tab parts records zones Dir b len Piece)))|].
apply Clear;intros c k K;destruct Piece as[T|[(A& ->)|(ad&j&A&Slot& ->)]].
+refine(YKB s hp tab _ _ parts b len c k Accounts T _).
destruct K as[P|(ad&r&V&W)];[now left|right;right;exists ad,r;auto].
+exact(proj1(Private c k K)b A).
+destruct(Ye9d s hp parts records zones ad j b Lists A Slot)as(p&n&Q&L&U).
pose proof(proj2(Private c k K)p n(ex_intro _ ad(ex_intro _ j(conj A Q))))as Away.
unfold YU in*;lia.
- split.
+intros r Name Ready b len B.
destruct(Sep b len(Ind hp r H Ready(or_intror Name)b len B))as(_&_&End&Regions&Rows).
split;[exact End|apply Clear];intros c k[P|(ad&v&V&W)].
*exact(Regions c k P).
*exact(proj1(Rows ad v V)c k W).
+intros ad A k;refine(YE7 s(zones ad k)_ ad _ _ _(At ad A k)).
intros b len Z;apply Zone;exists ad,k;auto.
Qed.
End Qcj3.
Module Qcj4.
Import Base Classical.
Import words.
Import lemmas.
Import panSem.
Import Qx9 Qel QdB Qat Qaa QZ QBR.
Open Scope N_scope.
Import Qln Qciy Q4o Qciw QLa Qms QlP Quj QAN Qa8 Qau Qab.
Import finite_map.
Import string.
Import mlstring.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma Yit3(s t:S)hp top tab segments more records zones registry R X b len:YjL s hp tab registry R X ->YcW s hp tab segments records zones ->Ycd(Yor s hp tab registry R X)s t ->YVl t top tab 20 24 more b len ->YVl s hp tab 20 24 segments b len.
Proof.
intros Ac Dir Same Table.
pose proof Dir as(_&_&_&_&Index&_).
destruct(YeDQ s hp tab segments records Index)as(ks&ns&ord&pos&cap&Layout&End&Min&Cap&Sep).
assert(Head:YVl s hp tab 20 24 segments tab 88).
{ exists ks,ns,ord,pos,cap;exact(conj Layout(conj End(conj Min(conj Cap(conj Sep(or_introl(conj eq_refl eq_refl))))))). }
assert(Header:forall off,off<=80 ->Yl t tab off=Yl s tab off).
{ intros off Off;unfold Yl;apply(Same tab 88);[exact(Yist s hp tab registry R X segments tab 88 Ac Head)|];unfold YC.
pose proof(Yn1 s hp tab segments records zones Dir tab 88(or_introl Head))as(_&_&Fit).
rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct Table as(ks' &ns' &ord' &pos' &cap' &Layout' &End' &_&Cap' &_&Piece).
pose proof Layout as(_&_&_&_&_&_&_& (_&Keys) & (_&Nodes) &_& (_&Order)).
destruct Layout' as(_&_&_&_&_&_&_& (_&Keys') & (_&Nodes') &_& (_&Order')).
rewrite(Header 32)in Keys' by lia.
rewrite(Header 40)in Nodes' by lia.
rewrite(Header 48)in Order' by lia.
rewrite(Header 80)in Cap' by lia.
rewrite Keys in Keys';injection Keys' as<-.
rewrite Nodes in Nodes';injection Nodes' as<-.
rewrite Order in Order';injection Order' as<-.
rewrite Cap in Cap';injection Cap' as CapEq.
assert(CapFit:cap<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(CapFit':cap'<dimword 64)by(pose proof(w2n_lt top);lia).
rewrite !N.mod_small in CapEq by lia;subst cap'.
exists ks,ns,ord,pos,cap;exact(conj Layout(conj End(conj Min(conj Cap(conj Sep Piece))))).
Qed.
End Qcj4.
Module Qcj5.
Import Q6Q Q3y Qchs QOc Q9y QtQ QbO QZQ Qa8 Qfy QaQ.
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
Import Qb2 Qas Qfy QT QKb QDA QJ Qab QqU Qsg QQX QBv QHB QRR QBA QN Qau QAN QBX QfQ Qae Q64 QaT QDz.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcht Qcio Qcin QdB QAN QBX.
Import Qcip.
Import Qt8 Q6O Qba Qab.
Import Q99 Q4o QTt Q3z QtQ.
Import Qciw Qcj1 Qms QBA.
Import Qcj2 QGE Qcy QcA Qcik.
Lemma Yit4(sys before b:S)p bs tx arr oldX msg fence first owns:Yn sys tx ->code sys=Yi ->reached body sys p before ->Yj b=Yj before ->YwT sys sys before bs tx arr ->Yisl sys bs tx arr oldX ->Y7 b bs tx msg fence first owns ->YrH sys b/\ named_storage_index_covered b oldX.
Proof.
intros HP Code Site Frame Through(ix&Name&Size&Ready&Clear&Floor&Covered) (top&old&fresh&warm&Ptr&_&_&_&F&G&H&I&_).
assert(Dom:memaddrs b=memaddrs sys)by exact(eq_trans(f_equal(fun x=>memaddrs x)Frame)(YbJ _ _ _ _ Site)).
assert(Byte:be b=be sys)by exact(eq_trans(f_equal(fun x=>be x)Frame)(YHw _ _ _ _ Site)).
assert(Key:FLOOKUP(globals b)(Yag true)=Some(ValWord(Yq ix))).
{ change(FLOOKUP(globals(Yj b))(Yag true)=Some(ValWord(Yq ix))).
rewrite Frame;exact(eq_trans(proj1(YeNJ sys before p Code Site))Name). }
assert(Live:YaD b top ix).
{ pose proof Ready as(Base&Width&Wide&Contents).
refine(conj Base(conj Width(conj Wide(Yf8 sys b tx top _ _ _(table_lanes ix)_ Contents ltac:(lia)Width eq_refl Dom Byte _)))).
intros c len a Part Cell.
pose proof(proj1(Ydo sys tx ix c len Ready Part)).
exact(eq_trans(f_equal(fun x=>memory x a)Frame)(Through ix Clear c len Part ltac:(lia)a Cell)). }
split;[exact(Yez3 sys b tx top ix HP Name Ready Key Live)|].
intros hp q _ Named R;rewrite Key in Named;injection Named as Same.
rewrite<-(Ya9 b top hp ix q(YaQ b top ix Live) (YaQ b hp q R)Same);exact Covered.
Qed.
End Qcj5.
Module Qcj6.
Import Q6Q Q3y Qchs QOc Q9y QtQ QbO QZQ Qa8 Qfy.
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
Import QaC Qb2 Qas Qfy QT QbU QKb QnO QJ Qab QqU Qsg QQX QBv QHB QRR QBA Qlt QN Qau Qxk QAN QAd QfQ QFx Qae QFU Q64 QaT QDz.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcht Qcio Qcin QdB Qlt QAN Qxk.
Import Qcip.
Import Qt8 Qab.
Import Q99 Q4o QTt Q3z QtQ.
Import Qciw Qcj1 Qms QBA.
Import Qcj2 Qcj5 Qcik.
Definition Yit5(b:S)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first hp0 oldX:=let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in exists X,YjK b bs tx buf arr/\YbG b msg/\YzW b/\ Ydg b bs tx buf arr msg owns X/\ YdZ b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun hp parts records zones=>YYU oldX X hp0 hp packet/\ exists ix,FLOOKUP(globals b)(Yag true)=Some(ValWord(Yq ix)) /\ Yau ix=60/\Yrz b hp parts records zones ix) .
  Theorem Yit6(sys before b:S)p bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first hp0 oldX:Yn sys tx ->code sys=Yi ->reached body sys p before ->Yj b=Yj before ->YwT sys sys before bs tx arr ->Yisl sys bs tx arr oldX ->w2n tx<=w2n packet ->Yit5 b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX ->Yit0 sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX.
Proof.
intros HP Code Site Frame Through Saved Low(X&P&W&A&Work&Scan).
set(owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
destruct(Yit4 sys before b p bs tx arr oldX msg fence first owns HP Code Site Frame Through Saved(proj1 Scan))as(Origin&Covered).
set(Y:=fun c k=>X c k \/exists h ix,Yn b h/\ FLOOKUP(globals b)(Yag true)=Some(ValWord(Yq ix)) /\ YaD b h ix/\YV ix c k).
exists Y;refine(conj P(conj W(conj A(conj Origin(conj _(conj _ _)))))).
- intros h ix H N R c k Part;right;exists h,ix;auto.
- destruct Work as((Block&Mark) &Buf&Prefix&Index&Look).
refine(conj(conj(or_introl Block)_)(conj(or_introl Buf)(conj(or_introl Prefix)(conj _ _)))).
+intros h r H R Name c k Part;left;exact(Mark h r H R Name c k Part).
+intros h r H R Name c k Part;left;exact(Index h r H R Name c k Part).
+intros h old fresh warm H Bl Tr Msg Group a Cell.
destruct(Look h old fresh warm H Bl Tr Msg Group a Cell)as(c&k&J&Word).
exists c,k;exact(conj(or_introl J)Word).
- destruct Scan as(Runtime&top&parts&records&zones&old&fresh&index&H&B&C&D&E&F1&G&I&J&K&L&M&N1&O&Q&T&U& (Heat&Reserve&Named) &IX).
split;[exact Runtime|exists top,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);split;[refine(conj Heat(conj _ Named))|exact IX].
intros c k[Part|(h&ix&Ptr&Name&Ready&Part)];[exact(Reserve c k Part)|].
pose proof(Covered h ix Ptr Name Ready c k Part)as Old.
destruct(Origin h ix Ptr Name Ready)as(h0&Start&_&Base&_&Wide&Live).
unfold Yn in HP,Start,H,Ptr;rewrite HP in Start;injection Start as<-.
rewrite H in Ptr;injection Ptr as<-.
pose proof(YhM sys tx _ _ _ _ Live Base Wide c k Part)as(Beg&Size&End).
split;[exact Beg|split;[exact Size|split;[exact(proj2(Ydo b top ix c k Ready Part))|]]].
split;[left;lia|right;exists c,k;auto using N.le_refl].
Qed.
End Qcj6.
Module Qcj7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import QT QQw QtQ Qc0 QN QUH Qau Qae QdJ QcA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qqv QAd Qlt Qb2 Qc9M Qcj5 Q4o.
  Lemma Yit7(sys b:S)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns extra ix:YdZ b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns extra ->88<=w2n bs ->account_snapshot sys b bs tx ->Yb7 b tx ->target_clear sys bs tx arr ix ->w2n arr+128<=w2n(Yq ix) ->Yav(fun p len=>p=buf/\len=64)ix -> (forall h q,Yn b h ->FLOOKUP(globals b)(Yag true)=Some(ValWord(Yq q)) ->YaD b h q ->q=ix) ->YjK b bs tx buf arr.
Proof.
intros(_&top&os&rs&zs&old0&fresh0&index&Ptr&_&Rows&_&_&Strong&_)Small Snap Fields(Span&_&_&Block)Low Buf Unique hp old fresh q H Bl Tr Ready Name R.
specialize(Unique hp q H Name R);subst q.
refine(conj Low(conj _ Buf)).
intros p len c k[(-> & ->)|[(-> & ->)|(r&I&Part)]]Seg.
- left;specialize(Span c k Seg);change(w2n(n2w 88:word 64))with 88;lia.
- right;specialize(Span c k Seg);lia.
- apply in_app_or in I as[J|J].
+assert(Old:forall r,List.In r old0 ->YaD b top r)by(intros a A;exact(Strong a(in_or_app _ _ _(or_introl A))(or_introl A))).
pose proof(YhX b hp top bs _ _ _ Bl Rows(fun a A=>Ready a(in_or_app _ _ _(or_introl A))) (fun a A=>YaQ b top a(Old a A)))as Eq;subst old.
exact(Block b Snap top old0 Rows Old r J p len c k Part Seg).
+destruct(YhRk _ _ _ _ Tr J)as(spec&Member& (_&Slot) &_).
pose proof(Fields spec(Yq r)Member Slot).
pose proof(Yuo b hp r p len(Ready r(in_or_app _ _ _(or_intror J)))Part).
specialize(Span c k Seg);right;lia.
Qed.
End Qcj7.
Module Qcj8.
Import Base Classical.
Import words.
Import lemmas.
Import panSem.
Import QdB Qat QBR.
Open Scope N_scope.
Import Qln Q4o Qciw Qms QAN Qa8 Qau Qab.
Import finite_map.
Import string.
Import mlstring.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcj4.
Definition Yit8 ix(b:word 64)len:=forall c k,YV ix c k ->YU b len c k.
  End Qcj8.
Module Qcj9.
Import Q6Q Q3y Qchs QOc Q9y QtQ Qaa QZQ Qa8 Qfy.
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
Import Qb2 Qas Qfy QT QKb QJ Qab QqU Qsg QQX QBv QHB QRR QBA QN Qat Qau QAN QfQ QFx Qae Q64 Qag QZ QaT QDz.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcht Qcio Qcin QdB QAN.
Import Qcip.
Import Qt8 Qab.
Import Q99 Q4o QTt Q3z QtQ.
Import Qciw Qcj1 QlL Qms Q58 QBA.
Import Qcy QcA QcB Qcj8 Qag QFx.
  Theorem Yit9(sys x tailfin before b:S)p site bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first owns area:code sys=Yi ->reached body sys p before ->reached body sys site x ->YbE x bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) ->YdG x dir(Yc2 area tx) ->YLa x tailfin tx ->YlJ tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->Yj b=Yj before ->w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->forall hp ac,Yn b hp ->FLOOKUP(globals b)(Yag false)=Some(ValWord(Yq ac)) ->YaD b hp ac ->forall c k,YV ac c k ->area c k.
Proof.
intros C At Visit(_&h&parts&records&zones&old&fresh&index&H&_&_&_&_&_&_&N&_&_&R&_) (top&ps&rs&zs& (Ptr&_) &_&Read&_)Past(_&_&_&Write&_)Frame Low Fit hp ac HP Name Ready.
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct system_account_index_name as(Closed&Check).
assert(Key:FLOOKUP(globals b)(Yag false)=FLOOKUP(globals x)(Yag false)).
{ rewrite(f_equal(@globals 64 HostMemory.HostMemory)Frame:globals b=globals before).
exact(eq_trans(proj2(Yai _ _ Closed _ _ _ _ C Check At)) (eq_sym(proj2(Yai _ _ Closed _ _ _ _ C Check Visit)))). }
rewrite Key,N in Name;injection Name as Same.
specialize(Read index N R).
assert(Word:forall i,i<=80 ->Yl b(Yq index)i=Yl x(Yq index)i).
{ intros i Bound;unfold Yl.
assert(Seg:YV index(Yq index)88)by(left;auto).
pose proof(proj1(Read _ _ Seg))as End.
pose proof(proj1 R)as Base;change(2701131776<=w2n(Yq index))in Base.
rewrite(f_equal(fun z=>memory z((Yq index+n2w i)%w))Frame:memory b((Yq index+n2w i)%w)=memory before((Yq index+n2w i)%w)).
rewrite Write.
- apply(Past(Yq index)88 _ ltac:(lia)ltac:(lia)End).
unfold YC;rewrite Yo by(pose proof(w2n_lt tx);lia);lia.
- intros j J Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by(pose proof(w2n_lt stop);lia);lia. }
assert(Eq:YC5 b(Yq index)=index).
{ rewrite<-(Yrq x h index(YaQ x h index R))at 2.
unfold YC5,YPX;now rewrite !Word by lia. }
rewrite Same,(Yrq b hp ac(YaQ b hp ac Ready))in Eq;subst ac.
intros c k Sg;exact(proj2(Read c k Sg)).
Qed.
End Qcj9.
Module QcjA.
Import Q6Q Q3y Qchs QOc Q9y QtQ Qc0 QZQ Qa8 Qfy.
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
Import QaC Qb2 Qas Qfy QT QbU QKb QnO QJ Qab QqU Qsg QQX QBv QHB QRR QBA Qlt QN Qau Qxk QAN QfQ Qae QdJ QFU Q64 QaT QDz.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcht Qcio Qcin QdB Qlt QAN Qxk.
Import Qcip.
Import Qt8 Qab.
Import Q99 Q4o QTt Q3z QtQ.
Import Qciw Qcj1 QlL Qms Q58 QBA.
Import Qcj2 Qcj5 Qcik.
Import Qcj6 Qcj7 Qcj8 Qcj9 QcB Qcy QcA.
Definition YitA(b:S)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first hp0 oldX:=let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in exists X,YbG b msg/\ Ydg b bs tx buf arr msg owns X/\ YdZ b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun hp parts records zones=>YYU oldX X hp0 hp packet/\ exists ix,FLOOKUP(globals b)(Yag true)=Some(ValWord(Yq ix)) /\ Yau ix=60/\Yrz b hp parts records zones ix) .
Theorem YitB(sys x tailfin before b:S)p site bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first hp0 oldX ext:Yn sys tx ->code sys=Yi ->reached body sys p before ->reached body sys site x ->Yj b=Yj before ->YwT sys sys before bs tx arr ->Yisl sys bs tx arr oldX ->88<=w2n bs ->w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->YbE x bs pl rows n bo arr tx log buf cell dir floor msg fence first ext packet(w2n stop-w2n packet) ->YLa x tailfin tx ->YlJ tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->account_snapshot sys b bs tx ->Yb7 b tx -> (forall area,YiB sys(Yc2 area) ->YdG x dir area) -> (forall ix,FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yq ix)) ->YaD sys tx ix ->Yav(fun c len=>c=buf/\len=64)ix/\ YiB sys(Yc2(Yc2(Yit8 ix)tx))) ->YitA b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX ->Yit0 sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX.
Proof.
intros HP C At Visit Frame Through Saved Small Low Fit Reg Past Publish Snap Fields Reads Index(X&Warm&Work&Scan).
set(owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
refine(Yit6 sys before b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX HP C At Frame Through Saved Low _).
pose proof(proj1(Yit4 sys before b p bs tx arr oldX msg fence first owns HP C At Frame Through Saved(proj1 Scan)))as Origin.
destruct Saved as(ix&Name&Size&R&Clear&Floor&_).
destruct(Index ix Name R)as(Buf&Seed).
assert(Unique:forall h q,Yn b h ->FLOOKUP(globals b)(Yag true)=Some(ValWord(Yq q)) ->YaD b h q ->q=ix).
{ intros h q Ptr Key Live;destruct(Origin h q Ptr Key Live)as(top&_&N&I).
rewrite Name in N;injection N as Same.
exact(Ya9 sys top tx q ix(YaQ sys top q I) (YaQ sys tx ix R)(eq_sym Same)). }
exists X;refine(conj _(conj Warm(conj _(conj Work Scan)))).
- exact(Yit7 sys b bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns _ ix Scan Small Snap Fields Clear Floor Buf Unique).
- intros h ac st Ptr Ac St Live Ready.
specialize(Unique h st Ptr St Ready);subst st.
intros c k d len Part Seg.
exact(Yit9 sys x tailfin before b p site bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ext(Yit8 ix)C At Visit Reg(Reads _ Seed)Past Publish Frame Low Fit h ac Ptr Ac Live c k Part d len Seg).
Qed.
End QcjA.
Module QcjB.
Import Q6Q Q3y Qchs QOc Q9y QtQ QZQ Qa8 Qfy.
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
Import Qas Qfy QT QKb QJ Qab QqU Qsg QQX QBv QHB QRR QBA QN Qau QAN QfQ Q64 QaT QDz.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcht Qcio Qcin QdB QAN.
Import Qcip.
Import Qt8 Qab.
Import Q99 Q4o QTt Q3z QtQ.
Import Qciw Qcj1 Qms QBA.
Import Qcj8 Qcj9 Qcj5 Qc9M Q4g.
  End QcjB.
Module QcjC.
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
Import Qau Qat Qfw QaT Qa8 QT QJ QZ QaP Qit QdB Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT Qit Qab QJ Qat.
Open Scope N_scope.
Import Qln QBR Qatg Qx9 Qgl QdN QCh Qhl Qau Qcj8 Qa8 QjC.
Lemma YitC {F}(s:state 64 F)hp tab size stride parts(records:word 64->Prop)ix: (forall p n,YVl s hp tab size stride parts p n ->Yit8 ix p n) ->Yov s hp tab size stride parts(fun _ p=>records p) ->Yov s hp tab size stride(fun c k=>parts c k \/YV ix c k)(fun _ p=>records p).
Proof.
intros Ceiling Index.
assert(Widen:forall ks ns ord pos cap,YdQ s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n hp ->2<=cap ->Yl s tab 80=Word(n2w cap) ->Ywl parts tab stride ks ns ord cap ->Ywl(fun c k=>parts c k \/YV ix c k)tab stride ks ns ord cap).
{ intros ks ns ord pos cap Layout End Min Installed Apart q n[Q|Part];[exact(Apart q n Q)|].
assert(Flip:forall p m,Ytf tab ks ns ord cap stride p m ->YU q n p m).
{ intros p m Piece;destruct(Ceiling p m(ex_intro _ ks(ex_intro _ ns(ex_intro _ ord(ex_intro _ pos(ex_intro _ cap(conj Layout(conj End(conj Min(conj Installed(conj Apart Piece))))))))))q n Part);[now right|now left]. }
unfold YoM;repeat split;apply Flip;unfold Ytf;auto 8. }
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
Lemma YitD {F}(s:state 64 F)hp tab parts records zones ix:YcW s hp tab parts records zones ->YaD s hp ix -> (forall p n,YVl s hp tab 20 24 parts p n ->Yit8 ix p n) ->YcW s hp tab(fun c k=>parts c k \/YV ix c k)records zones.
Proof.
intros(H&Name&Base&Bounds&Index&Lists) (Lo&_&Wide&Live)Reads.
split;[exact H|split;[exact Name|split;[exact Base|split]]].
- intros q n[Q|Part];[exact(Bounds q n Q)|].
exact(YhM s hp _ _ _ _ Live Lo Wide q n Part).
- split;[exact(YitC s hp tab 20 24 parts records ix Reads Index)|].
refine(Ye8j s s hp hp parts _ records zones Lists(N.le_refl _)_(fun q n Q=>or_introl Q)_).
+intros q n Q;exact(proj2(proj2(Bounds q n Q))).
+intros q n x Q Cell;reflexivity.
Qed.
End QcjC.
Module QcjD.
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
Import Qau QeN Qat Qfw Qae QaT Qa8 QT QJ QaP Qit QdB Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT Qit Qab QJ Qat Qae.
Open Scope N_scope.
Import Qa8 Ql5 Qln QBR.
Import Qlt Qcix QxT QCh Qciy QeN QFU QdB.
Import Qcj8 QcjC Qx9.
Lemma YitE {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(extra:word 64 ->Prop)more(others:word 64->Prop)top ix:YdZ s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun hp _ _ _=>extra hp) ->Yn s top ->Yov s top dir 20 24 more(fun _ ad=>others ad) ->YhZO s others(Yit8 ix) -> (forall ad,others ad ->Yit8 ix ad 40) -> (forall ps c k,YVl s top dir 20 24 ps c k ->Yit8 ix c k) ->YaD s top ix ->YdZ s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun hp parts records zones=>extra hp/\Yrz s hp parts records zones ix).
Proof.
intros(T&hp&parts&records&zones&old&fresh&index&H&Dir&Rows&Tx&Group&Ready&Sep&Name&Bytes&Low&Live&Apart&Away&Safe&Floor&Bound&Scan& ((Prot&Warm) &E) &IX)Hp Alt Reads Ad Pieces At.
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
set(area:=Yit8 ix);set(extended:=fun p k=>parts p k \/YV ix p k).
set(rs:=fun ad=>records ad/\others ad);set(zs:=Yisr zones area).
assert(P:forall b k,YcL parts records zones b k ->YcL extended rs zs b k).
{ intros b k(Cov&Rec&Z);split;[|split].
- destruct Cov as(p&n0&Q&Low0&High);exists p,n0;exact(conj(or_introl Q)(conj Low0 High)).
- intros ad[A _];exact(Rec ad A).
- intros ad j p len[A _] [(q&m&Q&L&U)_].
specialize(Z ad j q m A Q);unfold YU in*;lia. }
assert(Table:forall r,YuV parts records zones r ->YuV extended rs zs r).
{ intros r R b k K;exact(P b k(R b k K)). }
split;[exact T|exists top,extended,rs,zs,old,fresh,index].
split;[exact Hp|split].
- refine(YitD s top dir parts rs zs ix _ At(Pieces parts));apply Yiss.
+exact(Yisv s top dir parts records zones more others Dir Alt).
+intros ad[_ A];exact(Reads ad A).
- do 4(split;[assumption|]);split;[intros r R;exact(Table r(Sep r R))|].
do 6(split;[assumption|]);split;[exact(Table index Safe)|split].
+destruct Floor as(L&A&Z);split;[exact L|split].
*intros ad[R _];exact(A ad R).
*intros ad j b k[R _] [(q&m&Q&B&U)_];specialize(Z ad j q m R Q);lia.
+split;[exact Bound|split].
*destruct Scan as(B&X&C&Y&K);exact(conj(P _ _ B)(conj(P _ _ X)(conj(P _ _ C)(conj(P _ _ Y)(P _ _ K))))).
*split;[|exact IX];split.
2:{ refine(conj E(conj At _)).
intros c len Seg;split;[exists c,len;split;[now right|lia]|split].
- intros ad[_ A];exact(Ad ad A c len Seg).
- intros ad j p k _[_(q&m&Q&L&U)].
specialize(Q c len Seg);unfold YU in*;lia. }
split;[exact(P _ _ Prot)|].
destruct Warm as(W&warm&Rep&All);split;[exact(P _ _ W)|exists warm;split;[exact Rep|]].
intros r R;destruct(All r R)as(A&B);exact(conj A(Table r B)).
Qed.
End QcjD.
Module QcjE.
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
Import Qau Qat Qfw Qae QaT Qa8 QT QJ QaP Qel Qit QdB Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT Qaa Qit Qab QJ Qat Qae.
Open Scope N_scope.
Import Qa8 Qln QBR.
Import Qlt QFU QdB.
Import Qciz QlL Qms Q58 QBA Qcin.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcj8 QcjD Qln Qel.
Theorem YitF(x tailfin before b:S)dir ix tx packet stop bs pl rows n bo arr log buf msg fence first cell floor owns(extra:word 64->Prop):YdG x dir(Yc2(Yit8 ix)tx) ->YLa x tailfin tx ->YlJ tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->Yj b=Yj before ->w2n tx<=w2n packet ->w2n packet+96<=w2n stop -> (forall h,Yn b h ->YaD b h ix) ->let bytes:=w2n stop-w2n packet in YdZ b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun hp _ _ _=>extra hp) ->YdZ b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun hp parts records zones=>extra hp/\Yrz b hp parts records zones ix).
Proof.
intros Area Past Pub Frame Low Fit Ready bytes Scan.
pose proof Scan as(_&hp&parts&records&zones&old&fresh&index&H& (_&_&_&_&I&_) &_).
destruct(Yisx x tailfin before b dir(Yit8 ix)tx packet stop bs pl rows n bo arr log buf msg fence first hp parts records Area Past Pub Frame Low Fit I)as(others&Alt&Ad&Lists).
refine(YitE b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns extra parts _ hp ix Scan H Alt Lists Ad _(Ready hp H)).
intros more c k Piece.
destruct Area as(top&ps&rs&zs&D&Read&_).
destruct Pub as(_&_&_&Write&_).
assert(Keep:forall p n,YeK x top dir ps rs zs p n ->forall a,YC p n a ->memory b a=memory x a).
{ intros p width P a W;destruct(Yn1 x top dir ps rs zs D p width P)as(L&N&_).
pose proof(proj1(Read p width P))as U.
rewrite(f_equal(fun z=>memory z a)Frame:memory b a=memory before a).
rewrite Write;[exact(Past p width a L N U W)|].
intros i Off ->;unfold YC in W;rewrite Yo in W by(pose proof(w2n_lt stop);lia);lia. }
exact(proj2(Read c k(YwP x b top hp dir ps more rs zs D Keep c k(or_introl Piece)))).
Qed.
End QcjE.
Module QcjF.
Import Q6Q Q3y Qchs QOc Qfh Q9y QtQ QbO QZQ Qa8 Qfy.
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
Import QaC Qb2 Qas Qfy QT QbU QKb QnO QJ Qab QqU Qsg QQX QBv QHB QRR QBA Qlt QN Qat Qau Qxk QAN QfQ Qae Q64 QaT QDz.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcht Qcio Qcin QdB Qlt QAN Qxk.
Import Qcip.
Import Qt8 Q6O Qba Qab.
Import Q99 Q4o QTt Q3z QtQ.
Import Qciw Qcj1 QlL Qms Q58 QBA.
Import Qcj2 Qcj5 Qcik.
Import Qcj6 Qcj7 Qcj8 Qcj9 QcB.
Import QcjA QcjE QcXo QBv QG4 QWV Qfh Qb82 QGE.
Definition YitG(b:S)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first hp0 oldX:=let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in YbG b msg/\ YbE b bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\ exists X,Ydg b bs tx buf arr msg owns X/\ forall top,Yn b top ->YYU oldX X hp0 top packet.
Theorem YitH(sys x tailfin before b:S)p bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first hp0 oldX:code sys=Yi ->reached body sys p before ->Yj b=Yj before ->YwT sys sys before bs tx arr ->Yisl sys bs tx arr oldX ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->YLa x tailfin tx ->YlJ tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->Yok before dir tx -> (forall area,YiB sys(Yc2 area) ->YdG x dir area) -> (forall ix,FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yq ix)) ->YaD sys tx ix ->Yav(fun c len=>c=buf/\len=64)ix/\ YiB sys(Yc2(Yc2(Yit8 ix)tx))) ->YitG b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX ->YitA b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX.
Proof.
intros Code Site Frame Through(ix&Name&Size&Ready&Clear&Floor&Covered)Room Fit Past Pub Limits Steps Seed(Warm& (Tables&Packet) &X&Work&Reserve).
set(owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
set(bytes:=w2n stop-w2n packet).
pose proof Tables as(top&_&_&_&Ptr&_&_&_&Tx&Fm&After&Bound&_).
destruct(YibF before b dir tx Frame Limits)as(Reads&h&ps&rs&zs&D&End).
pose proof(YhZr b bs pl rows n bo arr tx log buf cell dir floor packet bytes(w2n tx) (w2n fence)Packet Reads ltac:(lia))as Together.
assert(Gap:YSQ b dir fence(dimword 64)).
{ exists h,ps,rs,zs;split;[exact D|].
intros ad j q len R Z;specialize(End ad j q len R Z);pose proof(w2n_lt q);unfold YU in*;lia. }
destruct(Yeyw b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns Tables(or_intror(conj eq_refl eq_refl))ltac:(lia) (YibE b bs pl rows n bo arr tx log buf cell dir floor fence packet bytes Together Gap) (proj1 Warm)(proj2 Warm))as(Rt&hp&parts&records&zones&old&fresh&index&H&B&C&T&E&F1&G&I&J&K&L&M&N1&O&Q&U&V&Heat&IX).
assert(Key:FLOOKUP(globals b)(Yag true)=Some(ValWord(Yq ix))).
{ change(FLOOKUP(globals(Yj b))(Yag true)=Some(ValWord(Yq ix))).
rewrite Frame;exact(eq_trans(proj1(YeNJ sys before p Code Site))Name). }
assert(Live:forall u,Yn b u ->YaD b u ix).
{ intros u Eq;unfold Yn in Eq;rewrite Ptr in Eq;injection Eq as<-.
pose proof Ready as(Base&Width&Wide&Contents).
refine(conj Base(conj Width(conj Wide(Yf8 sys b tx top _ _ _(table_lanes ix)_ Contents ltac:(lia)Width eq_refl(eq_trans(f_equal(fun z=>memaddrs z)Frame)(YbJ _ _ _ _ Site)) (eq_trans(f_equal(fun z=>be z)Frame)(YHw _ _ _ _ Site))_)))).
intros c len a Part Cell;pose proof(proj1(Ydo sys tx ix c len Ready Part)).
exact(eq_trans(f_equal(fun z=>memory z a)Frame)(Through ix Clear c len Part ltac:(lia)a Cell)). }
assert(Scan:YdZ b bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fun u _ _ _=>YYU oldX X hp0 u packet)).
{ split;[exact Rt|exists hp,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);exact(conj(conj Heat(Reserve hp H))IX). }
destruct(YitF x tailfin before b dir ix tx packet stop bs pl rows n bo arr log buf msg fence first cell floor owns(fun u=>YYU oldX X hp0 u packet) (Steps _(proj2(Seed ix Name Ready)))Past Pub Frame ltac:(lia)Fit Live Scan)as(_&u&parts' &records' &zones' &old' &fresh' &index' &H' &B' &C' &T' &E' &F1' &G' &I' &J' &K' &L' &M' &N1' &O' &Q' &U' &V' & (Heat' &Res&Cat) &IX').
exists X;refine(conj Warm(conj Work(conj Rt _))).
exists u,parts',records',zones',old',fresh',index'.
do 17(split;[assumption|]);split;[refine(conj Heat'(conj Res _))|exact IX'].
exists ix;auto.
Qed.
End QcjF.
Module QcjG.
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
Import Qu8 QN Qau Qa8.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Import QtQ Qhj Qat Qay.
Import QTt QLa Q5f QaQ.
Lemma YitI(sys:S)bs tx arr P:w2n bs+80<=w2n arr+128 ->w2n(YD bs)<=w2n arr+128 ->Y1c sys bs tx arr P ->forall p n a,P p n ->YC p n a ->exists q c k,target_clear sys bs tx arr q/\YV q c k/\YC c k a.
Proof.
intros Floor Key(Bounds&Buffer& (w&prev&Cache&Gap) &Rows)p n a Piece W.
destruct(Yisf P tx(fun b len J=>proj2(Bounds b len J))Buffer p n a Piece W)as(q&Cover&c&k&Seg&Cell).
assert(Limits:forall b len,YV q b len ->w2n arr+128<=w2n b/\24<=len/\w2n b+len<=w2n tx).
{ intros b len Part;destruct(Cover b len Part)as(Size&d&m&D&L&R).
specialize(Bounds d m D);lia. }
exists q,c,k;refine(conj _(conj Seg Cell)).
split;[intros b len Part;specialize(Limits b len Part);lia|].
split.
- intros b len d m(-> & ->)Part;left;unfold Ydl;specialize(Limits d m Part);lia.
- split.
+exists w,prev;split;[exact Cache|].
intros b len d m B Part;destruct(Cover d m Part)as(_&e&l&E&L&R).
specialize(Gap b len e l B E);unfold YU in*;lia.
+intros u Step hp old O Ready r I b len d m B Part.
destruct(Cover d m Part)as(_&e&l&E&L&R).
specialize(Rows u Step hp old O Ready r I b len e l B E);unfold YU in*;lia.
Qed.
Theorem YitJ(sys s:S)bs tx arr P msg fence first owns:w2n bs+80<=w2n arr+128 ->w2n(YD bs)<=w2n arr+128 ->Y1c sys bs tx arr P ->Y7 s bs tx msg fence first(Yze sys bs tx arr owns) ->Y7 s bs tx msg fence first P.
Proof.
intros Low Key Clear(hp&old&fresh&warm&Ptr&A&Cap&Bl&Tx&Fm&After&Bound&B&T&O&F&W&Group&Nd&_).
exists hp,old,fresh,warm;do 13(split;[assumption|]).
split;[|split;[exact Nd|intros p n Part;pose proof(proj1 Clear p n Part)as Span;lia]].
split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Ready&Sep);split;[exact Ready|].
intros p n c k Part Seg.
pose proof(proj1 Clear p n Part)as Span.
assert(Positive:0<k).
{ destruct Ready as(_&_&Stride&_).
destruct Seg as[(_& ->)|[(_& ->)|[(_& ->)|(_& ->)]]];nia. }
apply YisZ;[lia|exact Positive|].
intros a Cell.
destruct(YitI sys bs tx arr P Low Key Clear p n a Part Cell)as(q&d&m&Good&Piece&Inside).
specialize(Sep d m c k(or_intror(ex_intro _ q(conj Good Piece)))Seg).
unfold YC in Inside;unfold YU in*;lia.
Qed.
End QcjG.
Module QcjH.
Import Q6Q Q3y Qchs QOc Q9y QtQ QMQ QZQ Qa8 Qfy QaQ.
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
Import Qas Qfy QT QKb QJ Qab QqU Qsg QQX QBv QHB QRR QBA QpH QN Qat Qau QAN QfQ Qae Q64 QZ QaT Qbl QDz.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcht Qcio Qcin QdB QAN.
Import QLa Qcip.
Import Qt8 Qab.
Import QcjG QaK Qb3 Qqv QNh Qcy QW0.
  Definition available(P:word 64->N->Prop) (packet hp:word 64) (b:word 64)n:=88<=w2n b/\24<=n/\w2n b+n<=w2n hp/\YU b n packet 96/\YBx P b n.
Theorem YitK(s:S)bs tx msg fence first owns P(packet hp:word 64)bytes:Y7 s bs tx msg fence first owns ->Y7 s bs tx msg fence first P ->owns packet bytes ->96<=bytes ->Yn s hp -> (forall r,List.In r[bs;tx;msg] ->forall n,(r=bs/\n=80) \/ (r=tx/\n=72) \/ (r=msg/\n=176) ->available P packet hp r n) ->Yj5 s bs tx msg owns(available P packet hp) /\ (forall top r,Yn s top ->Ybi s top r ->Yl s tx 40=Word(Yq r) \/Yl s bs 72=Word(Yq r) ->forall c k,YV r c k ->available P packet hp c k).
Proof.
intros R Q Packet Size Ptr Cells.
destruct(YiT s bs tx msg fence first owns P R Q)as(h&os&fs&ws&H&Al&Max&BsTx&TxF&FM&MF&FH&Bs&Ts&Bl&Tr&Wa&G&ND&Bounds).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as ->.
assert(Cover:forall r,List.In r((os++fs)++ws) ->forall c k,YV r c k ->available P packet hp c k).
{ intros r I c k Part;destruct(proj1 G r I)as(Live&Apart).
destruct(YJh s hp r c k Live Part)as(A&W&E).
pose proof(proj1 Live)as Lo;change(2701131776<=w2n(Yq r))in Lo.
unfold available;split;[lia|split;[exact W|split;[exact E|split]]].
- specialize(Apart packet bytes c k(or_introl Packet)Part);unfold YU in*;lia.
- intros p n Z;destruct(Apart p n c k(or_intror Z)Part);[now right|now left]. }
split.
- intros top old fresh warm P0 L1 L2 L3 Gr a Cell.
assert(E1:old=os).
{ apply(YhX s top hp bs _ _ _ L1 Bl);intros q J; [refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;left;apply in_or_app;left;exact J. }
assert(E2:fresh=fs).
{ apply(YhX s top hp tx _ _ _ L2 Tr);intros q J; [refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;left;apply in_or_app;right;exact J. }
assert(E3:warm=ws).
{ apply(YhX s top hp msg _ _ _ L3 Wa);intros q J; [refine(proj1(proj1 Gr q _))|refine(proj1(proj1 G q _))];apply in_or_app;right;exact J. }
subst old fresh warm.
destruct Cell as[C|[C|[C|(r&c&k&J&Seg&C)]]].
+exists bs,80;exact(conj(Cells bs ltac:(cbn;auto)80 ltac:(auto))C).
+exists tx,72;exact(conj(Cells tx ltac:(cbn;auto)72 ltac:(auto))C).
+exists msg,176;exact(conj(Cells msg ltac:(cbn;auto)176 ltac:(auto))C).
+exists c,k;exact(conj(Cover r J c k Seg)C).
- intros top r Ht Ready[Tx|Block].
+destruct(YAu _ _ _ Tr(Build_record_table 40 52 56 8)ltac:(cbn;auto 8))as(q&I& (_&Slot) &_).
change(Yl s tx 40=Word(Yq q))in Slot;rewrite Tx in Slot;injection Slot as Eq.
assert(J:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;exact I).
rewrite(Ya9 s top hp r q Ready(proj1(proj1 G q J))Eq);exact(Cover q J).
+destruct(YAu _ _ _ Bl YaJ ltac:(apply in_or_app;right;now left))as(q&I& (_&Slot) &_).
change(Yl s bs 72=Word(Yq q))in Slot;rewrite Block in Slot;injection Slot as Eq.
assert(J:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;exact I).
rewrite(Ya9 s top hp r q Ready(proj1(proj1 G q J))Eq);exact(Cover q J).
Qed.
End QcjH.
Module QcjI.
Import Q6Q Q3y Qchs QOc Q9y QtQ Qay QZQ Qa8 Qfy QaQ.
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
Import Qb2 Qas Qfy QT QKb QJ Qab QqU Qsg QQX QBv QHB QRR QBA QN Qat Qau Qay Qxk QAN QfQ Qae Q64 QaT QDz.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcht Qcio Qcin QdB QAN Qxk.
Import QLa Qcip.
Import Qt8 Qab.
Import QcjG QcA QW0.
Import QcjH.
Theorem YitL(s:S)bs tx msg fence first owns P(packet hp buf arr old:word 64)bytes:Y7 s bs tx msg fence first owns ->Y7 s bs tx msg fence first P ->owns packet bytes ->96<=bytes ->Yn s hp ->88<=w2n bs ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+52<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n msg+176<=w2n packet ->88<=w2n buf ->w2n buf+64<=w2n tx ->YBx P buf 64 -> (forall c len,P c len ->w2n arr+128<=w2n c/\24<=len/\w2n c+len<=w2n tx) -> (forall top r,Yn s top ->YaD s top r ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yq r)) ->forall b len,YV r b len ->available P packet hp b len) ->Ydg s bs tx buf arr msg owns(available P packet hp) /\ forall top,Yn s top ->YYU(YBx P) (available P packet hp)old top packet.
Proof.
intros R Q Own Size Ptr Lo BsKey Key Arr Room Buf End Keep Band Named.
pose proof R as(h&_&_&_&H&_&_&Bt&Tf&Fm&_).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
assert(Cap:w2n packet+bytes<=w2n hp).
{ destruct R as(y&os&fs&ws&Y&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yn in Y;rewrite Ptr in Y;injection Y as<-;exact(proj2(proj2(Bounds packet bytes Own))). }
assert(Prefix:forall(b:word 64)n,88<=w2n b ->24<=n ->w2n b+n<=w2n arr+128 ->available P packet hp b n).
{ intros b n L W E;unfold available,YU;repeat split;try lia;try(left;lia).
intros p k K;destruct(Band p k K)as(A&_);left;lia. }
assert(Suffix:forall(b:word 64)n,w2n tx<=w2n b ->24<=n ->w2n b+n<=w2n packet ->available P packet hp b n).
{ intros b n L W E;unfold available,YU;repeat split;try lia;try(left;lia).
intros p k K;destruct(Band p k K)as(_&_&A);right;lia. }
destruct(YitK s bs tx msg fence first owns P packet hp bytes R Q Own Size Ptr ltac:(intros b _ n[(-> & ->)|[(-> & ->)|(-> & ->)]];[apply Prefix|apply Suffix|apply Suffix];lia))as(Look&Tables).
split.
- unfold Ydg;split.
+split;[apply Prefix;lia|intros top r Ht Ready Hit;exact(Tables top r Ht Ready(or_introl Hit))].
+split;[unfold available,YU;repeat split;try lia;try(left;lia);exact Keep|].
split;[apply Prefix;change(w2n(n2w 88:word 64))with 88;lia|].
split;[|exact Look].
intros top r Ht Ready[Hit|Name].
*exact(Tables top r Ht(YaQ s top r Ready) (or_intror Hit)).
*exact(Named top r Ht Ready Name).
- intros top T;unfold Yn in T;rewrite Ptr in T;injection T as<-.
intros b n(L&W&E&Sep&Safe);refine(conj L(conj W(conj E(conj Sep _)))).
right;exists b,n;repeat split;try lia;exact Safe.
Qed.
End QcjI.
Module QcjJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaC Qas QbU Qbpn Qab QBv QcXo QaQ Qau QKR.
Open Scope N_scope.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcjG Q5f QTt QBA Qb3 QcB Qay.
Lemma YitM(sys x tailfin before b:S)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop P:let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in YbE x bs pl rows n bo arr tx log buf cell dir floor msg fence first(Yze sys bs tx arr owns)packet(w2n stop-w2n packet) ->Ycb x tailfin bs tx msg fence first ->YlJ tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->Yj b=Yj before ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->w2n bs+80<=w2n arr+128 ->w2n(YD bs)<=w2n arr+128 ->Y1c sys bs tx arr P ->Y7 b bs tx msg fence first owns/\ Y7 b bs tx msg fence first P.
Proof.
intros owns(R&_)Pass(Tables&Db&Bb&Keep&Keys)Frame Msg Len Low Key Clear.
pose proof Tables as(_&_&_&_&_&_&_&BL&TL&MF&_).
assert(Fit:w2n packet+96<=dimword 64)by(pose proof(w2n_lt stop);lia).
set(ext:=Yze sys bs tx arr owns).
pose proof(Yh2Z tailfin before bs tx msg fence first ext packet(w2n stop-w2n packet) (Pass ext R) (or_introl(or_intror(conj eq_refl eq_refl)))ltac:(lia)ltac:(lia)ltac:(lia)Msg Fit(Keys(strlit "heap_ptr")ltac:(cbn;tauto)) (Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))Db Bb Keep)as Eb.
pose proof(YvF before b bs tx msg fence first ext Frame Eb)as Final.
split;[|exact(YitJ sys b bs tx arr P msg fence first owns Low Key Clear Final)].
destruct Final as(h&old&fresh&warm&Ptr&A&Cap&B&T&F&M&End&Bs&Ts&Bl&Tr&W& (Group&Apart) &Nd&Bounds).
exists h,old,fresh,warm;do 13(split;[assumption|]).
split;[split;[|exact Apart]|split;[exact Nd|intros c k J;exact(Bounds c k(or_introl J))]].
intros r I;destruct(Group r I)as(Live&Sep);split;[exact Live|].
intros c k p len J;exact(Sep c k p len(or_introl J)).
Qed.
End QcjJ.
Module QcjK.
Import Q6Q Q3y Qchs QOc Q9y QtQ QZQ Qa8 Qfy.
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
Import Qas Qfy QT QKb QJ Qab QqU Qsg QQX QBv QHB QRR QBA QN Qau QAN QfQ Q64 QaT QDz.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcht Qcio Qcin QdB QAN.
Import Qcip.
Import Qt8 Qab.
Import Q99 Q4o Q3z.
Import Qciw Qcj1 Qms QBA.
Import Qcj2 Qcj5.
Import Qcj6 Qcj7 Qcj8 QcB.
Import QcjA QcjE QcXo QBv.
Import QcjH QcjI QcjG QcjF QcjJ Qcj4 QtQ QTt Q77 Qcj9 Qa8 Q5f.
End QcjK.
Module QcjL.
Import Q6Q Q3y Qchs QOc Q9y QtQ QZQ Qa8 Qfy.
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
Import Qas Qfy QT QKb QJ Qab QqU Qsg QQX QBv QHB QRR QBA QN Qau QAN QfQ Q64 QaT QDz.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcht Qcio Qcin QdB QAN.
Import Qcip.
Import Qt8 Qab.
Import Q99 Q4o Q3z.
Import Qciw Qcj1 Qms QBA.
Import Qcj2 Qcj5.
Import Qcj6 Qcj7 Qcj8 QcB.
Import QcjA QcjE QcXo QBv.
Import QcjH QcjI QcjG QcjF QcjJ Qcj4 QtQ QTt Q77 Qcj9 Qa8 Q5f.
Import QnI QqU QZQ.
  End QcjL.
Module QcjM.
Import QqR QqI QqG QqF Qig Q3z Q3y Qcht Qchv Q77 QlL Qms QdJ QaT Qchw Q58 QaR Q5f Qha Qbq QtQ Qau QcfM QcfL QcfC Qc0 QBA Qfy Qu8 Qc9M Q3P.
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
Import SourceSemantics Parameters.
Import panLang.
Import Qb2 Qas QT Qa4 QbM QaH QJ Qab QOc Qcik QcO QjB QcB Qfv QN Qau Qa3 Qt8 Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Import Qciw QTt Q4o QqU.
Import Qcj4 QcjA QcjB Qc9M.
Import QcjF Qcj5 Qcj8 Qcj2 QtQ Qcik QlL Qms QBv Qae.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YitN(sys x tailfin before b:S)p site bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first hp0 oldX ext:Yn sys tx ->code sys=Yi ->reached(Yh guestFn_process_unchecked_system_transaction)sys p before ->reached(Yh guestFn_process_unchecked_system_transaction)sys site x ->Yj b=Yj before ->YwT sys sys before bs tx arr ->Yisl sys bs tx arr oldX ->88<=w2n bs ->w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->YbE x bs pl rows n bo arr tx log buf cell dir floor msg fence first ext packet(w2n stop-w2n packet) ->YLa x tailfin tx ->YlJ tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->account_snapshot sys b bs tx ->Yb7 b tx -> (forall area,YiB sys(Yc2 area) ->YdG x dir area) -> (forall ix,FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yq ix)) ->YaD sys tx ix ->Yav(fun c len=>c=buf/\len=64)ix/\ YiB sys(Yc2(Yc2(Yit8 ix)tx))) ->Yok before dir tx ->w2n msg+176<=w2n packet ->YitG b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX ->Yit0 sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX.
Proof.
intros HP C At Visit Frame Through Saved Small Low Fit Reg Past Publish Snap Fields Reads Index Limits Room Rest.
exact(YitB sys x tailfin before b p site bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX ext HP C At Visit Frame Through Saved Small Low Fit Reg Past Publish Snap Fields Reads Index(YitH sys x tailfin before b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 oldX C At Frame Through Saved Room Fit Past Publish Limits Reads Index Rest)).
Qed.
Import QcjK QcjL QcjJ.
End QcjM.
Module QcjN.
Import QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qas QZ QU Qdv QbU QlD QQ Qd8 Qbv Qxa Qac QJ Qj5 QN QG Qiz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaQ.
Import alignment.
Import HostMemory.
Import QX9 QeJ QzM Qra.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QG QY Qab QU Qbv Qxa Qb3W QaQ QbU Qd8 Qas Qt8 Qkx QaP Qbs QJ QZ Qiz QaH QaV QQ Qac Qkq Qb2.
Open Scope N_scope.
Import QchW Qyc Qcaj QavI Qcb2 QCZ Qxj QQN.
Section Children.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws:word 64).
Definition process_cache_child(entry:S)msg tx log buf dir floor fence first(regions:word 64->N->Prop):=forall en mid frame packet stop,let owns:=Yaj regions packet stop in let registered:=fun s=>Y7 s bs tx msg fence first owns/\ Ym6 s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in(FLOOKUP(globals en)(strlit "journal_n")=FLOOKUP(globals entry)(strlit "journal_n")) -> (forall p z,reached Yco en p z ->YbF z log) ->wrapper_packet_origin start lower Yco en msg packet ->reached QG.entry_call start Yco en ->evaluate(Yco,en)=(Some(panSem.Return(ValWord frame)),mid) ->lower<=clock mid ->Ya en(strlit "msg")msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->table_heap_frame entry en packet stop ->(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)key=FLOOKUP(globals entry)key) ->registered en ->Yn0 en bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start en bs arr tx msg fence first packet ->process_cache_exit start mid bs arr tx msg fence first packet.
Definition creation_cache_child(entry:S)msg tx log buf dir floor fence first(regions:word 64->N->Prop):=forall route last packet stop,let owns:=Yaj regions packet stop in let registered:=fun s=>Y7 s bs tx msg fence first owns/\ Ym6 s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in wrapper_packet_origin start lower YdR route msg packet ->reached QG.entry_call start YdR route ->evaluate(YdR,route)=(Some(panSem.Return(ValWord packet)),last) ->lower<=clock last ->Ya route(strlit "msg")msg ->Yl route msg 24=Word(n2w 0) ->Ya route(strlit "out")packet ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->table_heap_frame entry route packet stop ->(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals route)key=FLOOKUP(globals entry)key) -> (forall key,List.In key Yrt ->FLOOKUP(globals route)key=FLOOKUP(globals entry)key) ->reached Ybe entry YdR route ->registered route ->Yn0 route bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start route bs arr tx msg fence first packet ->YdS start last bs arr.
Definition wrapper_cache_children site ls ret val:=Yiqf start lower bo arr pl rows n bs ws site ls ret val(fun entry ptr msg tx log buf dir floor fence first owns watch=>Yn0 site bs pl rows n bo arr tx log buf msg fence first ->YdS start entry bs arr -> (sourceBase<=w2n ptr ->process_cache_child entry msg tx log buf dir floor fence first owns) /\ (ptr=n2w 0 ->creation_cache_child entry msg tx log buf dir floor fence first owns)).
Theorem wrapper_children_cache site ls ret val:mapped start ->wrapper_cache_children site ls ret val ->Yiqg start lower bo arr pl rows n bs ws site ls ret val.
Proof.
intros M Steps key msg ptr tx log buf dir floor fence first s owns Sender SendCell Al At Enter Run Cut Layout Journal Tables Cold Storage Pos Seed Warm SenderRegion Empty Dest Safe Owned Cache.
destruct(Steps key msg ptr tx log buf dir floor fence first Sender SendCell Al At Enter Run Cut Layout Journal Tables Cold Storage Pos Seed Warm SenderRegion Empty Dest Safe Owned Cache)as(Process&Create).
destruct Layout as(Named&Region&Cell&Low&_&_&_&_&Cat).
assert(Visit:reached QG.entry_call start Ybe s)by(eapply reached_child;[exact At|eapply bound_run;exact Enter]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
destruct(Yza s ret val(proj1 Ms)Run)as(packet& -> &Hp&_).
assert(Origin:forall p en,reached Ybe s p en ->wrapper_packet_origin start lower p en msg packet).
{ intros p en To;exists site,ls,ret;exact(conj At(conj Enter(conj Run(conj Cut(conj Named(conj Hp To)))))). }
destruct(Yihe s ret msg ptr packet bs pl rows n bo arr tx log buf ws dir floor fence first owns Ms Named Region Cell Tables Cat Run)as(route&last&stop&To&End&Frame&Msg&Target&Out&Room&Span&Heap&Keys&Globals&Init).
pose proof(YaP _ _ _ _ To)as T;rewrite Run,End in T;cbn[snd]in T.
pose proof(reached_trans _ _ _ _ _ _ Visit To)as AtRoute.
destruct(packet_cache_seed start s route bs pl rows n bo arr tx log buf msg fence first packet stop owns(creation_cache_frame site s bs pl rows n bo arr tx log buf msg fence first eq_refl Owned)Cache Tables(fun b len Own=>or_introl(or_introl Own))Heap Span(Globals(strlit "ws")ltac:(unfold Yrt;cbn;tauto)))as(Placed&ColdCache).
destruct Low as[->|Low].
- apply(YihE start last ret bs arr Frame).
exact(Create eq_refl route last packet stop(Origin _ _ To)AtRoute End ltac:(lia)Msg Target Out Room Span Heap Keys Globals To Init ColdCache Placed).
- pose proof(path_mapped _ _ _ _ M AtRoute)as Mr.
destruct(YeDd route last packet msg(proj1 Mr)Out Msg(Ycz1 route last msg ptr _ Msg Target Low End)End)as(en&mid&frame&post&Inside&Body&EnFrame&Message&ResultAt&Post&Bind&Result).
pose proof(YaP _ _ _ _ Inside)as Time;rewrite End,Body in Time;cbn[snd]in Time.
refine(process_exit_to_wrapper start mid post last ret bs arr tx msg fence first packet(path_mapped _ _ _ _ Mr ResultAt)Post Bind Result Frame Room _).
assert(Names:forall p z,reached Yco en p z ->YbF z log).
{ intros p z R.
exact(YmB Ybe s _ z log(proj1 Ms)ltac:(split;vm_compute;reflexivity) (reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Inside R)) (proj1 Journal)). }
assert(Count:FLOOKUP(globals en)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n")).
{ change(FLOOKUP(globals(Yj en))(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n")).
rewrite EnFrame;exact(Globals _(or_introl eq_refl)). }
refine(Process Low en mid frame packet stop Count Names(Origin _ _(reached_trans _ _ _ _ _ _ To Inside)) (reached_trans _ _ _ _ _ _ AtRoute Inside)Body ltac:(lia)Message Room Span(allocation_heap_frame s route en packet stop Heap EnFrame)_(Ygz route en bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first _ EnFrame Init) (creation_cache_frame route en bs pl rows n bo arr tx log buf msg fence first EnFrame ColdCache) (process_exit_frame start route en bs arr tx msg fence first packet EnFrame Placed)).
intros field I;change(FLOOKUP(globals(Yj en))field=FLOOKUP(globals s)field);rewrite EnFrame;exact(Keys field I).
Qed.
End Children.
End QcjN.
Module QcjO.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import ListNotations.
Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import QZ Qdv Qvx QaE QAQ Qw8 QaL Qb4f QaK Qau QaT QbC Qa0 Qww.
Open Scope N_scope.
Import QMX Qxr Qor QcN.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0s QmC QeP Qas QZ Qdv QaE QMX QJ5 Qat Qau Qay Qww.
Open Scope N_scope.
Import Qra.
Theorem YitO(s:S)bs pl rows count bo arr tx log builder msg fence first:Yam s bs pl rows count bo arr tx log builder msg fence first ->sourceBase<=w2n bs ->w2n log+YP<=w2n tx ->YbF s log ->(storage_before s tx fence/\forall tab,Yl s tx 32=Word tab ->Yl s tab 64=Word(n2w 1)) ->YzY s tx log ->exists address,YbL s bs pl rows count bo arr tx first log(n2w 0)address builder msg fence first(w2n tx) [].
Proof.
intros Active Base LogBound(Journal&Cap) ((address&_& (_&Addr) &EmptyRoot&Low&_) &Next) (History&rn&Count&Limit&Targets).
destruct Active as(hp&old&fresh&warm&Ptr&Al&Lim&Bs&Tx&Fence&Msg&Bound&BsName&Ts&Bl&Tr&Wa&Group&ND&Bounds).
destruct(Ybq s tx _ _(Build_record_table 32 20 24 8)Tr ltac:(cbn[tx_rows List.In];tauto))as(xs&outer&ys&Eq&Slot&Width&Stride).
assert(I:List.In outer((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
change(Yao s tx 32(Yq outer))in Slot.
assert(address=Yq outer)by(rewrite(proj2 Slot)in Addr;now injection Addr);subst address.
pose proof(proj1(proj1 Group outer I))as Ready.
assert(Row:YaR s hp outer)by exact(conj Ready(or_introl EmptyRoot)).
assert(Address:w2n log+YP<=w2n(Yq outer))by lia.
assert(Terminal:YhN s(Yq outer)(n2w(Yau outer)*n2w 8)%w(Ygu[])).
{ pose proof Ready as(_&_&_&_&_&_&_&_&pos&next&live&slots&Lay&Head&_).
pose proof(Head 64 next(or_intror(or_introl eq_refl)))as NextSlot.
pose proof(Next _(proj2 Slot))as E;rewrite(proj2 NextSlot)in E;injection E as ->.
eexists;exists(n2w 1).
destruct Lay as(_&_&_&_&_&_&_&_&Nodes&_);refine(conj Nodes(conj NextSlot _)).
intros i v Bound0;change(0<w2n i<1)in Bound0;lia. }
assert(Dir:YnB s tx hp log(n2w 0)outer[]).
{ refine(conj Ts(conj Slot(conj _(conj Al(conj Ptr(conj Lim(conj Journal(conj Cap(conj _ Terminal)))))))));[lia|].
refine(conj Row(conj Address(conj _ _)));[intros r[]|intros r q[]]. }
assert(NotOuter:forall i,w2n i<w2n rn ->Yl s(YhD log i)0=Word(Yq outer) ->False).
{ intros i Lt EqI;destruct(Targets i Lt)as(tab&key&val&Cell&_&_&off&Member& (_&At)).
rewrite EqI in Cell;injection Cell as<-.
rewrite map_app in ND;apply NoDup_app_remove_r in ND;rewrite map_app in ND;apply NoDup_app_remove_l in ND.
exact(Yiab s tx fresh _ _ off Tr ND(proj2 Slot)Member At eq_refl). }
exists(Yq outer),[];split;[|apply YerN].
exists rn;refine(conj Count(conj Limit(conj _(conj _(conj _(conj History(conj _ _))))))).
- exists hp,outer,[];refine(conj(fun _=>iff_refl _)(conj _(conj eq_refl(conj Dir(conj _(conj _ _)))))); [lia|intros i Lt E;exfalso;exact(NotOuter i Lt E)|intros i Lt E;exfalso;exact(NotOuter i Lt E)|intros r[]].
- intros i Lt;destruct(Targets i Lt)as(tab&key&val&Cell&Key&Old&Allowed).
exists tab,key,val;exact(conj Cell(conj Key(conj Old(or_introl Allowed)))).
- exists hp,old,fresh,warm;exact(conj Ptr(conj Al(conj Lim(conj Bs(conj Tx(conj Fence(conj Msg(conj Bound(conj BsName(conj Ts(conj Bl(conj Tr(conj Wa(conj Group(conj ND Bounds))))))))))))))).
- intros h os fs ws L;split;[|intros r m Bad;contradiction].
destruct L as(_&_&_&_&_&_&_&_&_&_&_&_&_&Gr&_);exact Gr.
- intros p(q&Bad&_);contradiction.
Qed.
  Lemma YitP(s:S)bs pl rows n bo arr tx log buf msg fence first:sourceBase<=w2n bs ->w2n bs+80<=w2n(YD bs) ->w2n log+YP<=w2n tx ->YbF s log -> (storage_before s tx fence/\forall tab,Yl s tx 32=Word tab ->Yl s tab 64=Word(n2w 1)) ->YzY s tx log ->Yn0 s bs pl rows n bo arr tx log buf msg fence first ->Yqx s bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Base Key Bound Names Cold Journal(ws&item&Loc&Placed&Cache&Gap&Group).
assert(Runtime:Yam s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ refine(Yex s bs tx msg fence first _ _ Group _).
intros b len R;left;exact R. }
destruct(YitO s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Runtime Base Bound Names Cold Journal)as(address&Rows).
pose proof Cache as(top&_&_&_&_&_& (_&Tab) &_&Room&_).
assert(Apart:YfYw ws item bs).
{ pose proof Placed as(lo&hi&_&tab&bound&kinds&live&child&Slot&End&_).
unfold Yl in Tab;rewrite Slot in Tab;injection Tab as Eq;subst tab.
intros b len[(-> & ->)|Seg];unfold YU;[lia|].
destruct(Loc b len Seg)as([Low|High] &_);lia. }
  exists ws,(YD bs),(fun _ _=>False);split.
- exact(Yex s bs tx msg fence first _ _ Group(fun b len Bad=>False_rect _ Bad)).
- exists item,address,[];refine(conj(conj Placed _)(conj Loc(conj Gap(conj _(conj Rows _))))).
+refine(YQl s ws item _ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Cache Apart _ Group).
intros b len R;specialize(Apart b len R);unfold YU in*;lia.
+intros b len Bad;contradiction.
+intros q Bad;contradiction.
Qed.
End QcjO.
Module QcjP.
Import Qbc QcZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QxB QnJ QJ SiteTracker QeL Qav QFg Q8c QQ QT Qac.
Open Scope N_scope.
Local Opaque evaluate.
Import QbIh QbLV QbIl QfZ Qa2 Qng Qaj.
Definition YitQ(p:prog 64):=match p with|Dec k _ _ _=>bool_decide(k=strlit "auths") |_=>false end.
Local Example outside_auth_start:forallb(YaF YitQ Yfhe)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example checked_auth_prefix:before_setter YitQ Yme(preserves_key journal_key 10)YcA=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YitR {F}(en gate:state 64 F):mapped en ->reached YcA en Ykc gate ->FLOOKUP(globals gate)journal_key=FLOOKUP(globals en)journal_key.
Proof.
intros M R.
assert(Hit:YitQ Ykc=true)by reflexivity.
pose proof(Yfhf YitQ en gate _ outside_auth_start(proj1 M)R Hit)as Visit.
set(P:=fun x:state 64 F=>FLOOKUP(globals x)journal_key=FLOOKUP(globals en)journal_key).
assert(Same:forall x y:state 64 F,Yx y=Yx x ->P x ->P y).
{ intros x y Eq E;unfold P in*;now rewrite(f_equal snd Eq:globals y=globals x). }
refine(YfqE YitQ Yme(preserves_key journal_key 10)YcA en P Same _ _ _ checked_auth_prefix en Ykc gate(lr0 _ _)eq_refl Visit Hit).
- intros q Pure x o z Path Live E Good;pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Path))as Mx.
exact(Same x z(YdD no_reads YhH q Pure x z o(proj1 Mx)E)Live).
- intros q f xs Off Write Here x body ls rt o z Path Live(vs&Args&Look&Tick)E Good.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Path))as Mx.
rewrite(proj1 Mx)in Look.
exact(eq_trans(YbK journal_key 10 f Write vs body ls rt Look(set_locals ls(dec_clock x))z o(proj1 Mx)E)Live).
Qed.
End QcjP.
Module QcjQ.
Import Qas.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDs Qau Qa8 Qae Qa0 Qdi QaT Qbl QZ QQ QJ Qab Qac QU QT QN QpS.
Open Scope N_scope.
Import QjQ QdB QFO.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAq Qawd Qawf QVW QVa Qce Qab.
Import Parameters SourceSemantics.
Import QaP Qawi Qfr Qr7 Qg8.
Import QbIK Qlh QbIL QxB QbL QlA.
Import asm.
Import panLang.
Import Q2v QbIJ Qao.
Import extra.
Import QOE QbIg QlD QbIi QDi QbIk QbIl Qbn QaV.
Local Opaque evaluate Yi.
Import QUN QcjP Qng.
Local Opaque YgP.
Theorem YitS {F}(s t:state 64 F)raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\YbI u msg in mapped s ->scan s ->owns fence(w2n first-w2n fence) ->eval s Y9w=Some(ValWord msg) ->YsN s msg bs ->evaluate(YcA,s)=(YdN raised ret,t) ->exists written second stop head last te ben auths count r,Yn s written/\sourceBase<=w2n written/\w2n written+88<=w2n second/\ YBQ head Ync written 20 24 second/\YyF head second stop 20 24/\scan head/\YTC s head written/\ FLOOKUP(globals head)journal_key=FLOOKUP(globals s)journal_key/\ reached YcA s YgP head/\evaluate(YgP,head)=(r,last) /\YaZ r/\clock t<=clock last/\Yj t=Yj last/\ Yl s msg 8=Word te/\Yl s msg 0=Word ben/\Yl head te 144=Word auths/\Yl head te 152=Word count/\ Ya head(strlit "written")written/\Ya head(strlit "set_for")second/\ Ya head(strlit "msg")msg/\Ya head(strlit "te")te/\Ya head(strlit "benv")ben/\ Ya head(strlit "auths")auths/\Ya head(strlit "n")count/\Ya head(strlit "i")(n2w 0).
Proof.
intros scan M Gr Own Rd Rec Run.
destruct(Yfhq YcA s s t raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns M Gr Own Rd Rec(reached_root _ _)Run)as(tab&second&stop&gate&outer&te&ben&H&Base&Order&St&New&Sg&Fg&Site&Tail&Frame&Tv&Bv&W&Sf&Lm&Lt&Lb).
pose proof(YitR s gate M Site)as Key.
rewrite authorization_loop_shape in Site,Tail.
destruct(YfhY _ _ _ _ _ _ _ _ _ Site Tail)as(auths&u&ReadA&At1&R1&F1).
destruct(YfhY _ _ _ _ _ _ _ _ _ At1 R1)as(count&v&ReadN&At2&R2&F2).
destruct(YfhY _ _ _ _ _ _ _ _ _ At2 R2)as(i&last&I&At3&R3&F3).
injection I as<-.
match type of R3 with evaluate(_,?x)=_=>set(head:=x)in*end.
assert(At:reached YcA s YgP head)by(eapply reached_child;[exact At3|apply seq_left_run]).
rewrite evaluate_eqn in R3;cbn[evaluate_body]in R3;rewrite fix_clock_evaluate in R3.
destruct(evaluate(YgP,head))as[r z]eqn:E.
assert(Exit:YaZ r/\Yj t=Yj z).
{ destruct r as[r|];[injection R3 as -> <-;destruct raised;split;first[reflexivity|exact Logic.I|congruence]|].
rewrite evaluate_eqn in R3;cbn[evaluate_body eval]in R3;destruct(_<=? _)in R3;[|destruct raised;discriminate R3].
injection R3 as _<-;split;[exact Logic.I|rewrite Frame,F1,F2,F3;reflexivity]. }
destruct Exit as(Flow&Finish).
assert(Time:clock t<=clock z)by(pose proof(YaP _ _ _ _ At)as T;rewrite Run,E in T;exact T).
destruct(YJV _ _ _ _ ReadA)as(a&La&A);change(Ya gate(strlit "te")a)in La;unfold Ya in La,Lt;rewrite Lt in La;injection La as<-.
destruct(YJV _ _ _ _ ReadN)as(a&La&Nn);unfold Ya in La;cbn[set_var set_locals locals]in La;rewrite FLOOKUP_UPDATE,Lt in La;injection La as<-.
assert(Sh:scan head)by(exact(Yzg gate head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns(path_mapped _ _ _ _ M Site)eq_refl eq_refl eq_refl eq_refl Own Sg)).
exists tab,second,stop,head,z,te,ben,auths,count,r.
split;[exact H|split;[exact Base|split;[exact Order|split;[exact St|split;[exact New|split;[exact Sh|split;[exact Fg|]]]]]]].
split;[exact Key|].
split;[exact At|split;[exact E|split;[exact Flow|split;[exact Time|split;[exact Finish|split;[exact Tv|split;[exact Bv|split;[exact A|split;[exact Nn|]]]]]]]]].
unfold Ya in*;unfold head;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption||reflexivity.
Qed.
End QcjQ.
Module QRs.
Import QcjO.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import ListNotations.
Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import QZ Qdv QaE QaK Qau QaT Qww.
Open Scope N_scope.
Import QMX Qcd0 QzJ.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YitT(s:S)bs arr tx log:YzY s tx log ->cache_journal_clear s bs arr tx log.
Proof.
intros(_&rn&Name&_&Targets)world item Ready Placed b len Seg Up Late count i hp r N Lt Slot H R No.
pose proof(eq_trans(eq_sym Name)N)as Same;injection Same as<-.
destruct(Targets i Lt)as(tab&key&val&Cell&_&_&off&Member& (_&At)).
rewrite Slot in Cell;injection Cell as<-.
exfalso;apply No;exists off;split;[cbn in Member|-*;tauto|exact At].
Qed.
Definition Yp5(s:S)tx fence:=storage_before s tx fence/\forall tab,Yl s tx 32=Word tab ->Yl s tab 64=Word(n2w 1).
Theorem YitU(s:S)bs pl rows count bo arr tx log builder msg fence first:Yam s bs pl rows count bo arr tx log builder msg fence first ->sourceBase<=w2n bs ->w2n log+YP<=w2n tx ->YbF s log ->Yp5 s tx fence ->YzY s tx log ->exists address,Yke s bs pl rows count bo arr tx first log(n2w 0)address builder msg fence first(w2n tx).
Proof.
intros Active Base LogBound Names Cold Journal.
destruct(YitO s bs pl rows count bo arr tx log builder msg fence first Active Base LogBound Names Cold Journal)as(address&prior& (rn&State) &Floor).
exists address,prior;split;[exists rn,[];exact State|exact Floor].
Qed.
End QRs.
Module Q37.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import ListNotations.
Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import QZ Qdj Qau QaT QbC Qa0 Qww.
Open Scope N_scope.
Import QMX Qcd0.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QRs QHq Qbs Qa8 Qaa.
Import lemmas.
Lemma YitV(s:S)bs tx fence:Yeia s bs tx fence ->storage_before s tx fence ->Yp5 s tx fence.
Proof.
intros(old&fresh&_&Tr&Ready)Storage;split;[exact Storage|].
intros tab Slot.
destruct Storage as(addr&_& (_&Field) &Empty&_).
rewrite Slot in Field;injection Field as<-.
destruct(Ybq s tx _ _(Build_record_table 32 20 24 8)Tr ltac:(cbn[tx_rows List.In];tauto))as(xs&outer&ys&Eq& (_&Cell) &_).
change(Yl s tx 32=Word(Yq outer))in Cell.
rewrite Slot in Cell;injection Cell as ->.
assert(I:List.In outer(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(Ready outer I)as R.
pose proof(Yiaa s fence outer R Empty)as Zero.
destruct R as(_&_&_&_&_&_&_&_& [(Lay&Head&_)|(pos&next& ((Lay&_) &_) &Range&Twice)]).
- exact(proj2(Head 64 _(or_intror(or_introl eq_refl)))).
- destruct Lay as(_&_&_&_&_&_&_&_&_& (_&Count) &_).
rewrite(proj2 Zero)in Count;injection Count as<-;change(w2n next=2*0)in Twice;lia.
Qed.
Lemma YitW(s en after:S)bs tx fence packet stop h:Yeia s bs tx fence ->storage_before s tx fence ->w2n fence<=w2n packet ->table_heap_frame s en packet stop ->table_heap_frame en after h h ->Yp5 after tx fence.
Proof.
intros Cold Storage Below[P Q _[Grow _]_ T D _ K] [Q' _ _ _ _ T' D' _ K'].
pose proof(eq_trans(eq_sym Q)Q')as E;injection E as<-.
assert(Keep:forall a,w2n a+8<=w2n fence ->memory after a=memory s a)by(intros a Fit;rewrite K' by lia;apply K;lia).
split.
- exact(YEq s after tx fence Storage(eq_trans D' D)(eq_trans T' T)(fun a _=>Keep a)).
- pose proof(proj2(YitV s bs tx fence Cold Storage))as Next.
destruct Storage as(addr&_& (_&Field) &_&Floor&Bound).
intros tab Slot;unfold Yl in*.
rewrite Keep in Slot by(rewrite Yo by(pose proof(w2n_lt fence);lia);lia).
rewrite Field in Slot;injection Slot as<-.
rewrite Keep by(rewrite Yo by(pose proof(w2n_lt fence);lia);lia).
exact(Next _ Field).
Qed.
  Definition YitX(s t:S)tx:=forall tab,Yl s tx 32=Word tab ->Yl t tx 32=Word tab/\Yl t tab 56=Yl s tab 56/\ Yl t tab 64=Yl s tab 64.
Lemma YitY(s t:S)tx fence:Yp5 s tx fence ->YitX s t tx ->memaddrs t=memaddrs s ->FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx) ->Yp5 t tx fence.
Proof.
intros((tab&_& (Dom&Field) &Root&Bounds) &Next)Frame D T.
destruct(Frame tab Field)as(Link&Rt&Cursor).
split.
- exists tab;split;[exact T|split;[split;[now rewrite D|exact Link]|]].
split;[unfold Yep;now rewrite Rt|exact Bounds].
- intros q Slot;rewrite Link in Slot;injection Slot as<-.
rewrite Cursor;exact(Next _ Field).
Qed.
End Q37.
Module QWk.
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
Import QZ QQ1 Qaa QaE Qw8 Qng QT4 QN Qat Qau QaT Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QL9 Qbs QaQ QyO QWO.
Import Qb0c Qb8f QaL QbC QRs Q37.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma fee_links_outside_message(e site:S)bs tx log msg fence first hp top owns:Y7 e bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->Yn e hp ->Yn site top ->w2n hp<=w2n top ->FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->memaddrs site=memaddrs e ->be site=be e -> (forall a,w2n a+8<=w2n hp ->w2n a+8<=w2n fence \/w2n first<=w2n a ->memory site a=memory e a) ->w2n log+YP<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->YeG tx log e ->Yp5 e tx fence ->YeG tx log site/\Yp5 site tx fence.
Proof.
intros Group Owned H Last Grow Bs Ts D B Keep Below Key(Links&OldJournal)St.
pose proof Group as(h&_&fresh&_&Ptr&_&_&BT&TF&FM&MF&FH&_&_&_&Tr&_).
pose proof(YmI e h hp Ptr H)as Eq;subst h.
assert(Low:forall a,w2n a+8<=w2n fence ->memory site a=memory e a)by(intros a Fit;apply Keep;[lia|now left]).
split.
2:{ refine(YitY e site tx fence St _ D(eq_trans Ts _)).
- destruct St as((addr&_& (_&Field) &_&Floor&Bound) &_).
intros tab Slot;rewrite Field in Slot;injection Slot as<-.
split;[rewrite<-Field|split];unfold Yl;apply Low;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- destruct St as((_&Name&_) &_);exact Name. }
split.
- refine(Yf1i e site bs tx msg fence first hp top owns fence(w2n first-w2n fence)Group H Last Grow(N.le_refl _) (or_introl Owned)Bs Ts D B _ Links).
intros a End Away;apply Keep;[exact End|lia].
- destruct OldJournal as(Old&n&Count&Room&Targets).
assert(Next:FLOOKUP(globals site)journal_key=Some(ValWord n))by now rewrite Key.
assert(Cells:forall off,off+8<=72 ->Yl site tx off=Yl e tx off).
{ intros off Fit;unfold Yl;apply Low;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->Yl site(YhD log i)off=Yl e(YhD log i)off).
{ intros i off Lt Fit.
destruct(Yy7 log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(A&Z).
unfold Yl;apply Low;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
split.
+refine(YeXg e site tx log hp n top n H Count(N.le_refl _)Old Last Grow Next D B _ Cells _).
*intros off r I S T b len x Seg In.
destruct(YC9 e hp r b len T Seg)as(L&_&Upper).
destruct(YYw off ltac:(cbn in I|-*;tauto))as(spec&Tin&_&Off).
destruct(Ybq e tx _ _ spec Tr Tin)as(xs&q&ys&_& (Dom&_) &_).
assert(Slot:Yao e tx(record_offset spec)(Yq r))by(split;[exact Dom|now rewrite Off]).
pose proof(YebL e bs tx msg fence first owns hp spec r Group H Tin Slot(proj1 T)fence(w2n first-w2n fence)b len Owned Seg)as Away.
unfold YC in In;unfold YU in Away;apply Keep;lia.
*intros i off Lt Fit;apply Record;lia.
+exists n;refine(conj Next(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tab&key&val&Cell&K&V&off&I&Dom&Slot).
exists tab,key,val;rewrite !Record by lia.
refine(conj Cell(conj K(conj V _)));exists off;split;[exact I|split;[now rewrite D|]].
rewrite Cells;[exact Slot|destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End QWk.
Module QcjR.
Import lemmas.
Import QEO QWk QL9 QRs QaE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qca Qrj QcF Qaa Qao QaG QaU QQ QaH Qdg QfG QyC Qac Qaq QJ QaV QbD Qj5 Qfv QN QG Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcCt Qcam Qcas QGy Qyc QwE.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Depth.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis Bound:w2n log+YP<=w2n tx.
Definition depth_journal(s:S):=depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s/\ YeG tx log s/\Yp5 s tx fence.
Lemma depth_journal_frame(s t:S):YH ev ->owns fence(w2n first-w2n fence) ->mapped s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,a<>(msg+n2w 48)%w ->w2n a<w2n ev+192 ->memory t a=memory s a) ->depth_journal s ->depth_journal t.
Proof.
intros Rec Region Ms Gl Dom Byte Keep(D0&Old).
split;[exact(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t Rec Region Ms Gl Dom Byte Keep D0)|].
pose proof(proj1(proj1(proj1 D0)))as Gr.
pose proof Gr as(hp&old&fresh&warm&Ptr&Al&Max&_&_&Fm&Msg&End&_).
assert(Top:Yn t hp)by(unfold Yn;now rewrite Gl).
assert(Low:w2n hp<=w2n ev)by(change(w2n hp<=scratchStart)in Max;destruct Rec;lia).
refine(fee_links_outside_message s t bs tx log msg fence first hp hp owns Gr Region Ptr Top(N.le_refl _)ltac:(now rewrite Gl)ltac:(now rewrite Gl)Dom Byte _ Bound ltac:(now rewrite Gl) (proj1 Old)(proj2 Old)).
intros a Fit Away;apply Keep;[intros ->;rewrite Yo in*by(pose proof(w2n_lt hp);lia);lia|lia].
Qed.
Theorem depth_journal_calls(en z:S)r:mapped en ->YF en ev ->YH ev ->Yd9 ev ->depth_journal en ->owns fence(w2n first-w2n fence) ->evaluate(Ya1,en)=(r,z) ->Yah r ->lower<=clock z -> (forall site f args x body ls rt o y,YEu f=true ->YN site f args ->reached Ya1 en site x ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yah o ->lower<=clock y ->depth_journal call ->depth_journal y) ->depth_journal z.
Proof.
intros M A R C Seed Own Exec Flow Time Calls.
assert(Plan:Yej Ya1 en depth_journal Ya1).
{ refine(YhhJ en ev msg depth_journal M A R C(proj1(proj2(proj2(proj2(proj1 Seed))))) (fun s t=>depth_journal_frame s t R Own)_).
intros site f args K Here x body ls rt o y At Dx Enter E Out.
pose proof(YbD Ya1 en site x f args body ls rt At Here Enter)as Inside.
pose proof(YaP _ _ _ _ Inside)as Cut;rewrite Exec,E in Cut;cbn[snd]in Cut.
refine(Calls site f args x body ls rt o y K Here At Enter E Out ltac:(lia)_).
exact(depth_journal_frame x(set_locals ls(dec_clock x))R Own(path_mapped _ _ _ _ M At)eq_refl eq_refl eq_refl(fun _ _ _=>eq_refl)Dx). }
apply(Plan en r z(reached_root _ _)Seed Exec);destruct r;exact Flow||contradiction.
Qed.
End Depth.
End QcjR.
Module QcjS.
Import QaE QVh QcjR QWk Qng QQm QbKe Qb3e QbAb QbU Qkf Qbb.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaa QaG Qab QY Qad QV9 QaU Qbc Qaj QcZ Qdu QbD QWM Qca Qao QaI QaN Qam QZ QU Qck Qag QJ Qaq Qac QQ QbA QG QN QT Qdz Qak.
Open Scope N_scope.
Local Opaque evaluate.
Import Qr7 QaQ Qj5 QfQ QhA QEB Q2l Qb3c QcF QdK Qb0j QlD Qae QxD Qb3d Qbc QbRC QT QF5 Qv5 QbA QaG QQ Qac QJ Qaj Qdu QN Qlp Qak.
Import extra.
Local Opaque evaluate Yi.
Local Lemma fee_globals {F} f:@Yp2 f=true ->@global_call F f.
Proof.
intros Fee vs b ls rt Lookup x y r C E.
assert(Env:@Qlp.global_env F(arithmetic_reader 12)).
{ intros g H args q loc ret L u v o Code Run;exact(f_equal snd(Yb3 12 g H args q loc ret L u v o Code Run)). }
assert(Check:globals_check(arithmetic_reader 12)b=true).
{ unfold Yp2 in Fee;apply orb_true_iff in Fee as[A|A];apply bool_decide_spec in A;subst f.
- assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
rewrite<-C in Lookup.
pose proof(Yak x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity.
- assert(Fn:FLOOKUP Yi(strlit "charge_state_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_state_gas,One)))by(vm_compute;reflexivity).
rewrite<-C in Lookup.
pose proof(Yak x _ _ _ _ _ _ _ _ C Fn Lookup)as ->;vm_compute;reflexivity. }
exact(globals_check_sound _ Env b Check x y r C E).
Qed.
Import QEO Qcas Qcam QPL Qyc QaV.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis LogBefore:w2n log+YP<=w2n tx.
Local Abbreviation Live R:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R ev addresses).
Local Abbreviation P:=(Live owns).
Theorem phased_dispatch_journal(en z:S)r:mapped en ->YF en ev ->YH ev ->Yd9 ev ->P en ->owns fence(w2n first-w2n fence) ->evaluate(YaM,en)=(r,z) ->Yah r ->lower<=clock z -> (forall gate,reached YaM en YAf gate ->P gate ->Yfo9 gate ev msg) -> (forall R site f args x body ls rt o y,dispatch_phase msg owns ev en R site f x ->YyI f=true ->f<>strlit "memcpy" ->YN site f args ->reached YaM en site x ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yah o ->lower<=clock y ->YF call ev ->Live R call ->Live R y) ->P z.
Proof.
intros M Active Rec Cells Initial Region Exec Flow Time Header Calls.
pose proof(proj1(proj2(proj2(proj2(proj1 Initial)))))as Link.
assert(SameAll:forall R:word 64->N->Prop,R fence(w2n first-w2n fence) ->forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Live R s ->Live R t).
{ intros R Reg s t Ms E Dom Byte;refine(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R ev addresses LogBefore s t Rec Reg Ms(f_equal snd E)Dom Byte _);intros;now rewrite(f_equal fst E:memory t=memory s). }
assert(MoveAll:forall R:word 64->N->Prop,R fence(w2n first-w2n fence) ->forall s t,mapped s ->Live R s ->forall hp top off,off<=168 ->off<>152 ->off<>160 ->off<>16 ->off<>32 ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key -> (forall k,List.In k(strlit "ws"::dispatch_names) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->a<>(msg+n2w off)%w ->memory t a=memory s a) ->Yl t ev 112=Yl s ev 112 ->Live R t).
{ intros R Reg s t Ms(((Gr&Ix) & (Cold&Cache) &Fields) &Fee&St)hp top i Hi AA AK A B Ptr Top Al Span Count Keys Dom Byte Keep L.
split.
2:{ refine(fee_links_outside_message s t bs tx log msg fence first hp top R(proj1 Gr)Reg Ptr Top(proj1 Span)_ _ Dom Byte _ LogBefore Count Fee St);try(apply Keys;cbn;tauto).
pose proof(proj1 Gr)as(h&_&_&_&Ptr0&_&_&_&_&Lo&Fit&End&_).
intros a Size Away;apply Keep;[exact Size|intros ->].
rewrite Yo in Away by(pose proof(w2n_lt h);lia);lia. }
split.
- exact(Yen6 s t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first R hp top i Hi AA AK Ms Gr Ix Reg Ptr Top Al Span(fun k I=>Keys k(or_intror I))Dom Byte Keep).
- split.
+refine(packet_cache_message_write start s t hp top bs pl rows n bo arr tx log buf msg fence first packet i Ptr Top Al Span Hi AA AK(Keys _(or_introl eq_refl))_ Dom Byte Keep Cold Cache).
intros k[-> | ->];apply Keys;cbn;tauto.
+refine(YvX s t bs tx msg fence first addresses hp top i ev R(proj1 Gr)Reg Ptr Top(proj1 Span)Hi A B Dom Byte _ Keep L Fields);apply Keys;cbn;tauto. }
pose proof(SameAll owns Region)as Same.
pose proof(MoveAll owns Region)as Move.
assert(Check:forall(R:word 64->N->Prop)initial root extra mark,R fence(w2n first-w2n fence) ->reached YaM en root initial -> (forall site f x,reached root initial site x ->mark site f=true ->dispatch_phase msg owns ev en R site f x) -> (forall q,extra q=true ->Yej root initial(Live R)q) ->site_invariant_check(fun q=>extra q||Yeo2 q)(fun q f=>outside_copy f&&mark q f)root=true ->Yej root initial(Live R)root).
{ clear Same Move. intros R initial root extra mark Reg Origin Phase Extra Checked.
pose proof(SameAll R Reg)as Same.
pose proof(MoveAll R Reg)as Move.
refine(Yeni root initial(Live R)_ _ root(path_mapped _ _ _ _ M Origin)Same _ _ Checked).
- intros q Test;apply orb_true_iff in Test as[Ex|Test];[exact(Extra q Ex)|].
intros s o t Visit0 Prior Run Good.
pose proof(reached_trans _ _ _ _ _ _ Origin Visit0)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms;destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply orb_true_iff in Test as[Pure|Store].
+exact(Same s t Ms(YdD no_reads YhH q Pure s t o(proj1 Ms)Run)Dom Byte Prior).
+pose proof(proj1(proj1(proj1(proj1 Prior))))as(hp&os&fs&warm&Ptr&Al&Max&_).
assert(SiteEv:YF s ev)by(unfold YF;rewrite(proj2(Yai _ _(proj1 active_writer_table)_ _ _ _(proj1 M)dispatch_keeps_ev At));exact Active).
apply orb_true_iff in Store as[Msg|Frame].
*destruct q;try discriminate Msg;pose proof(YLW _ _ _ _ _ Run Good)as ->.
destruct(YbRg _ _ Msg)as(i&Inside& ->).
assert(Slot:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 M);apply(proj2 Cells);[lia|reflexivity]).
pose proof(YbRf en s ev msg _(proj1 M)Active Slot Link At Msg)as Named.
destruct(Qb3c.Y2U _ _ _ _ Run)as[v V].
destruct(YMc YYb Ype dispatch_writer_exclusion YaM FEMPTY dispatch_message_shapes en s _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Msg v V)as[w ->].
pose proof(proj2(Ybm _ _ _ _ Run))as Gl.
refine(Move s t Ms Prior hp hp i _ _ _ _ _ Ptr _ Al(conj(N.le_refl _)Max) (f_equal(fun g=>FLOOKUP g journal_key)Gl) (fun k _=>f_equal(fun g=>FLOOKUP g k)Gl)Dom Byte _ _).
all:try(destruct Inside as[<-|[<-|[<-|[<-|[]]]]];lia).
-- unfold Yn;now rewrite Gl.
-- intros a _;exact(proj2(proj2(YbQ s t _ _ _ _(Ybg s _ msg(n2w i)Named)V Run))a).
-- unfold Yl;apply(proj2(proj2(YbQ s t _ _ _ _(Ybg s _ msg(n2w i)Named)V Run))).
intros E;apply(f_equal w2n)in E;destruct Cells as(Hi&_).
pose proof(proj1 Rec);change(w2n hp<=scratchStart)in Max.
pose proof(proj1(proj1(proj1(proj1 Prior))))as(h&_&_&_&Ph&_&_&_&_&_&Room&Top&_).
pose proof(eq_trans(eq_sym Ph)Ptr)as Fh;injection Fh as<-.
assert(i<=168)by(destruct Inside as[<-|[<-|[<-|[<-|[]]]]];lia).
repeat rewrite Yo in E by lia;lia.
*destruct q;try discriminate Frame;pose proof(YLW _ _ _ _ _ Run Good)as ->.
destruct(YbRm _ _ Frame)as(i&Inside& ->).
pose proof(proj2(Ybm _ _ _ _ Run))as Gl.
refine(Move s t Ms Prior hp hp 48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ptr _ Al(conj(N.le_refl _)Max) (f_equal(fun g=>FLOOKUP g journal_key)Gl) (fun k _=>f_equal(fun g=>FLOOKUP g k)Gl)Dom Byte _ _).
-- unfold Yn;now rewrite Gl.
-- intros a Fit _;change(w2n hp<=scratchStart)in Max.
assert(B:i<=80)by(destruct Inside as[<-|[<-|[<-|[]]]];lia).
exact(Ys6 s t _ _(ev+n2w i)%w scratchStart Ms(YdJ s _ ev i SiteEv)ltac:(rewrite Yo by(destruct Cells;lia);pose proof(proj1 Rec);lia)Run a ltac:(lia)).
-- destruct(Qb3c.Y2U _ _ _ _ Run)as[v V].
destruct(YMc Y5t Ype dispatch_frame_nested YaM FEMPTY dispatch_frame_shapes en s _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Frame v V)as(w& ->).
unfold Yl;apply(proj2(proj2(YbQ s t _ _ _ _(YdJ s _ ev i SiteEv)V Run))).
intros E;apply(f_equal w2n)in E;destruct Cells as(Hi&_).
destruct Inside as[<-|[<-|[<-|[]]]];repeat rewrite Yo in E by lia;lia.
- intros site f args Test Here x body ls rt o y Visit0 Prior Enter Run Good.
apply andb_true_iff in Test as[Test Mark].
pose proof(reached_trans _ _ _ _ _ _ Origin Visit0)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1(proj1 Prior))))as(hp&os&fs&warm&Ptr&Al&Max&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Cur:YF x ev)by(unfold YF;rewrite(proj2(Yai _ _(proj1 active_writer_table)_ _ _ _(proj1 M)dispatch_keeps_ev At));exact Active).
apply andb_true_iff in Test as[Test Apart];apply negb_true_iff in Apart;assert(NoCopy:f<>strlit "memcpy")by(intros ->;discriminate Apart).
apply orb_true_iff in Test as[Class|Reader].
2:{ destruct Enter as(vs&Args&Lookup&Tick);rewrite(proj1 Mx)in Lookup.
exact(Same x y Mx(Yb3 8 f Reader vs body ls rt Lookup(set_locals ls(dec_clock x))y o(proj1 Mx)Run)Dom Byte Prior). }
apply orb_true_iff in Class as[Mut|Alloc].
2:{ apply bool_decide_spec in Alloc;subst f.
destruct(YcN x y _ args body ls rt o(proj1 Mx)(proj1 create_facts)Enter Run Good)as[ret ->].
destruct(Yeiz x y args body ls rt ret(proj1 Mx)Enter Run)as(h&nb&Hp&_&_&Mem&D&B&_&G&Top&Fit&End).
pose proof(eq_trans(eq_sym Hp)Ptr)as E;injection E as<-.
refine(Move x y Mx Prior h(Yab h nb)48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Hp Top(Ymf h nb)ltac:(pose proof(Fit Max);lia) (G journal_key ltac:(discriminate))_ D B(fun a _ _=>f_equal(fun m=>m a)Mem) (f_equal(fun m=>m(ev+n2w 112)%w)Mem)).
intros k[<-|[<-|[<-|[<-|[<-|[]]]]]];apply G;discriminate. }
destruct(YbRv f Mut)as[Fee|Data].
+pose proof Enter as(vs&_&Look&_);rewrite(proj1 Mx)in Look.
pose proof(fee_globals f Fee vs body ls rt Look(set_locals ls(dec_clock x))y o(proj1 Mx)Run)as Eq.
change(globals y=globals x)in Eq.
assert(Top:Yn y hp)by(unfold Yn;now rewrite Eq).
refine(Move x y Mx Prior hp hp 48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ptr Top Al(conj(N.le_refl _)Max) (f_equal(fun g=>FLOOKUP g journal_key)Eq) (fun k _=>f_equal(fun g=>FLOOKUP g k)Eq)Dom Byte _ _).
*intros a Fit _;change(w2n hp<=scratchStart)in Max.
exact(YhE body(set_locals ls(dec_clock x))a(proj1 Mx) (YbRu x _ _ _ _ _ ev a(proj1 Mx)Cur Cells ltac:(pose proof(proj1 Rec);lia)Fee Enter) (_,_) (reached_root _ _)(checked_callee _ _ _ _ _ _(proj1 Mx)Enter)o y Run).
*exact(YhE body(set_locals ls(dec_clock x))(ev+n2w 112)%w(proj1 Mx) (YTt x _ _ _ _ _ ev _(proj1 Mx)Cur(YZ2 ev Rec)Fee Enter) (_,_) (reached_root _ _)(checked_callee _ _ _ _ _ _(proj1 Mx)Enter)o y Run).
+pose proof(YbD YaM en site x f args body ls rt At Here Enter)as Visit.
pose proof(YaP _ _ _ _ Visit)as Cut;rewrite Exec,Run in Cut;cbn[snd]in Cut.
exact(Calls R site f args x body ls rt o y(Phase site f x Visit0 Mark)Data NoCopy Here At Enter Run Good ltac:(lia)Cur(Same x(set_locals ls(dec_clock x))Mx eq_refl eq_refl eq_refl Prior)). }
assert(Pair:Yej YaM en P YAf).
{ intros s o t At Prior Run Good;pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(proj1(proj1(proj1(proj1 Prior))))as(h&old&fresh&warm&Ptr&Al&Max&_&_&_&_&FloorH&_).
destruct(Yeng s t h o Ms Ptr Max Run Good)as(mid&last&Visit&Named&Tail&End&Top&Fit&G&Dom&Byte&Words).
assert(Before:P mid).
{ refine(Move s mid Ms Prior h(Yab h(n2w 24))48 ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Ptr Top(Ymf _ _)ltac:(lia) (G journal_key ltac:(discriminate))_ Dom Byte(fun a Bound _=>Words a(or_introl Bound))_).
2:{ unfold Yl;apply Words;right;rewrite Yo by(destruct Cells;lia).
change(w2n h<=scratchStart)in Max;pose proof(proj1 Rec);lia. }
intros k[<-|[<-|[<-|[<-|[<-|[]]]]]];apply G;discriminate. }
pose proof(reached_trans _ _ _ _ _ _ At Visit)as To.
pose proof(YI _ _ _ _ Tail(path_mapped _ _ _ _ M To))as Ml.
apply(Same last t Ml(f_equal(@Yx _)End) (f_equal(@memaddrs _ _)End) (f_equal(@be _ _)End)).
set(top:=Yab h(n2w 24))in*.
set(R:=Yaj owns h top).
assert(Expanded:Y7 mid bs tx msg fence first R).
{ refine(Y8P s mid bs tx msg fence first h top owns _ _(proj1(proj1(proj1(proj1 Prior))))Ptr Top(Ymf _ _)ltac:(lia) (G(strlit "bs")ltac:(discriminate)) (G(strlit "ts")ltac:(discriminate))Dom Byte(fun a Bound=>Words a(or_introl Bound))).
intros b len[Old|[-> ->]];[now left|right;lia]. }
assert(Stage:Live R mid).
{ destruct Before as((((_&Cat) &Sep) &Rest) &Extra);exact(conj(conj(conj(conj Expanded Cat)Sep)Rest)Extra). }
assert(Copied:Yfo7 mid ev msg).
{ exact(YfoA s mid ev msg bs tx fence first h owns(proj1(proj1(proj1(proj1 Prior))))Ptr Rec Words ltac:(change(w2n h+24<=w2n top<=scratchStart)in Fit;lia) (Header s At Prior)). }
assert(Phase:forall site f x,reached Yld mid site x ->YOo site f=true ->dispatch_phase msg owns ev en R site f x).
{ intros site f x V Mark;right;exists h,top,mid;exact(conj eq_refl(conj Mark(conj To(conj V(conj Named(conj Al(conj(proj1 Fit)Copied))))))). }
destruct(Check R mid Yld(fun _=>false)YOo(or_introl Region)To Phase ltac:(intros q Bad;discriminate) (proj2 dispatch_phase_plans)mid o last(reached_root _ _)Stage Tail Good)as((((Rt&Cat) &Sep) &Rest) &Extra).
exact(conj(conj(conj(conj(Yd3 last bs tx msg fence first R owns(fun _ _ O=>or_introl O)Rt)Cat)Sep)Rest)Extra). }
assert(Plan:Yej YaM en P YaM).
{ refine(Check owns en YaM copy_leaf Y3r Region(reached_root _ _)_ _(proj1 dispatch_phase_plans)).
{ intros site f x V Mark;left;auto. }
intros q Ex;apply andb_true_iff in Ex as[_ E];apply bool_decide_spec in E;now subst q. }
apply(Plan en r z(reached_root _ _)Initial Exec);destruct r;exact Flow||contradiction.
Qed.
End Dispatch.
End QcjS.
Module QcjT.
Import QcjR QWk QaE.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaU Qa5s QaAL QaEp QlW QJ QQ Qdu Qj5 QfQ Qr7 Qae Qac QN QT QWM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QEO Qcas Qcam QkG QhA Qaq Qao QZ Qbs.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis LogBefore:w2n log+YP<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Lemma dispatch_bitmap_journal(en x z:S)site args body ls rt r:mapped en ->YgG en(ev+n2w 112)%w ->owns fence(w2n first-w2n fence) ->reached YaM en site x ->YN site(strlit "compute_jumpdests")args ->QJ.entry_call x(strlit "compute_jumpdests")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->P call ->P z.
Proof.
intros M Order Region At Here Enter call Eval Flow(((Gr&Ix) & (Cold&Cache) &Fields) &Fee&St).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(Order _ _ At(Ybqr _ _ _ Here(or_introl eq_refl)))as((fp&sp&Fp&Sp&Range&Upper) & (h&fp0&sp0& (_&Fp0&Sp0) &_&_&Floor&_)).
rewrite Fp in Fp0;injection Fp0 as<-.
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_).
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
destruct Enter as(vs&Args&Look&Tick);rewrite(proj1 Mx)in Look.
exfalso;exact(Yn2 6 _ bitmap_no_error _ _ _ _ Look call z ex(proj1 Mx)Eval). }
destruct(YbVR x z args body ls rt v Mx Enter Eval)as(len& -> &N&Fit).
destruct(Y3i call z len fp sp v(proj1 Mx)N Fit Fp Sp Range Eval)as(bm&_&Base&End&G&Keep).
pose proof(proj1 Gr)as(hp&os&fs&warm&Ptr&Al&Max&_).
assert(Top:Yn z hp)by(unfold Yn;rewrite G,FLOOKUP_UPDATE;exact Ptr).
assert(W:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory z a=memory call a)by(intros;apply Keep;left;change(w2n hp<=scratchStart)in Max;lia).
split.
2:{ refine(fee_links_outside_message call z bs tx log msg fence first hp hp owns(proj1 Gr)Region Ptr Top(N.le_refl _)_ _ D B _ LogBefore _ Fee St);try(rewrite G,FLOOKUP_UPDATE;reflexivity).
intros;apply Keep;left;change(w2n hp<=scratchStart)in Max;lia. }
split.
- refine(YHA call z bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns hp hp Mx Gr Ix Region Ptr Top Al(conj(N.le_refl _)Max)_ D B W).
intros k[<-|[<-|[<-|[<-|[]]]]];rewrite G,FLOOKUP_UPDATE;reflexivity.
- split.
+refine(packet_cache_message_write start call z hp hp bs pl rows n bo arr tx log buf msg fence first packet 48 Ptr Top Al(conj(N.le_refl _)Max)ltac:(lia)ltac:(lia)ltac:(lia)_ _ D B W Cold Cache).
*rewrite G,FLOOKUP_UPDATE;reflexivity.
*intros k[-> | ->];rewrite G,FLOOKUP_UPDATE;reflexivity.
+refine(YvX call z bs tx msg fence first addresses hp hp 48 ev owns(proj1 Gr)Region Ptr Top(N.le_refl _)ltac:(lia)ltac:(lia)ltac:(lia)D B _ W _ Fields).
*rewrite G,FLOOKUP_UPDATE;reflexivity.
*unfold Yl;apply Keep;right;lia.
Qed.
End Dispatch.
End QcjT.
Module QcjU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaQ QQ Qab QT QJ QqP Qeg.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qas Qhx Qat Qau Qa0 QZ Qa8 Qaa QaT QU QbC QaP.
Import lemmas.
Import pan_commonProps.
Import Qb3T Qb4E Qb4D.
Import HostMemory.
Import Qcat QRs.
Theorem YitZ(s t:state 64 HostMemory.HostMemory)bs tx msg fence first owns(in_block:option bool)row dst key value ret:Y7 s bs tx msg fence first owns ->List.In row(YBg in_block) -> (match in_block with Some false=>record_offset row<>32|_=>True end) ->Yl s(YLR in_block bs tx msg)(record_offset row)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yp5 s tx fence ->Yl t tx 32=Yl s tx 32 ->Yp5 t tx fence.
Proof.
intros R Member Different Slot M T K V Run((tab&TxName& (Dom&Field) &Root&Below&End) &Next)Preserve.
split.
- refine(YihQ s t bs tx msg fence first owns in_block row dst key value ret R Member Different Slot M T K V Run _ Preserve).
exists tab;exact(conj TxName(conj(conj Dom Field)(conj Root(conj Below End)))).
- intros a Name;rewrite Preserve,Field in Name;injection Name as<-.
pose proof R as(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds).
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(Ybq s tx _ fresh peer Tx InPeer)as(xs&q&ys&Eq& (_&Sl) &_).
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
assert(Ne:match in_block with Some false=>row<>peer|_=>True end)by(destruct in_block as[[]|];try exact I;intros ->;apply Different;reflexivity).
pose proof(YihP s t bs tx msg fence first owns in_block row dst key value ret peer 3%nat q hp R Member eq_refl Ne Slot Sl(proj1(proj1 Gr q Iq))M T K V Run)as Keep.
change(Yl s tx 32=Word(Yq q))in Sl;rewrite Field in Sl;injection Sl as ->.
unfold Yl.
rewrite(Keep _ 88 _(or_introl(conj eq_refl eq_refl)));[exact(Next _ Field)|].
unfold YC;rewrite Yo by(pose proof(w2n_lt fence);lia);lia.
Qed.
End QcjU.
Module QcjV.
Import QT.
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
Import QZ QQ1 Qaa QaE Qw8 Qng QMX QN Qat Qau QaT Qa0.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Qbs QaQ.
Import Qb8f QRs Q37.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcat QcjU QrE QbNp QQ QU QaP.
Theorem Yita(s t:state 64 HostMemory.HostMemory)bs tx msg fence first owns log(in_block:option bool)row dst key value ret:Y7 s bs tx msg fence first owns ->List.In row(YBg in_block) -> (match in_block with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->Yl s(YLR in_block bs tx msg)(record_offset row)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->owns tx 72 ->owns log YP ->YzY s tx log ->Yp5 s tx fence ->YzY t tx log/\Yp5 t tx fence.
Proof.
intros Group Member Side Slot M T K V Run Tx Log OldJournal St.
pose proof Group as(hp&_&fresh&_&H&Al&Max&BT&TF&FM&MF&FH&_&_&_&Tr&_&_&_&Bounds).
destruct(YpX s t hp ret M H Al Max Run)as(_& (top&Last&At&Grow)).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
pose proof(proj1(YihS s t bs tx msg fence first owns in_block row dst key value ret Group Member Slot M T K V Run))as Keep.
assert(Cells:forall off,off+8<=72 ->Yl t tx off=Yl s tx off).
{ intros off Fit;unfold Yl;apply(Keep tx 72 _ Tx).
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
split.
2:{ refine(YitZ s t bs tx msg fence first owns in_block row dst key value ret Group Member _ Slot M T K V Run St(Cells 32 ltac:(lia))).
destruct in_block as[[]|];try exact I;cbn[List.In]in Side;lia. }
destruct OldJournal as(Old&n&Count&Room&Targets).
assert(Next:FLOOKUP(globals t)journal_key=Some(ValWord n))by(rewrite(Yfwi s t _(proj1 M)Run _(or_introl eq_refl));exact Count).
destruct(Bounds _ _ Log)as(_&_&Below).
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->Yl t(YhD log i)off=Yl s(YhD log i)off).
{ intros i off Lt Fit.
destruct(Yy7 log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(A&Z).
unfold Yl;apply(Keep log YP _ Log).
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
split.
+refine(YeXg s t tx log hp n top n H Count(N.le_refl _)Old Last(proj1 Grow)Next D B _ Cells _).
*intros off r I Field Ready b len x Seg In.
destruct(YYw off ltac:(cbn in I|-*;tauto))as(spec&Tin&_&Off).
destruct(List.In_nth_error tx_rows spec Tin)as(j&Nj).
assert(Ne:match in_block with Some false=>row<>spec|_=>True end).
{ destruct in_block as[[]|];try exact Logic.I. intros ->;cbn[List.In]in Side,I;lia. }
exact(YihP s t bs tx msg fence first owns in_block row dst key value ret spec j r hp Group Member Nj Ne Slot ltac:(now rewrite Off) (proj1 Ready)M T K V Run b len x Seg In).
*intros i off Lt Fit;apply Record;lia.
+exists n;refine(conj Next(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tab&prevKey&val&Cell&K0&V0&off&I&Dom&Link).
exists tab,prevKey,val;rewrite !Record by lia.
refine(conj Cell(conj K0(conj V0 _)));exists off;split;[exact I|split;[now rewrite D|]].
rewrite Cells;[exact Link|destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End QcjV.
Module QcjW.
Import Qbi QT.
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
Import QZ QaE QN Qat Qau QaT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QL9 Qbs QaQ.
Import QbC QRs Q37.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcat QrE QQ QU QaP.
Import Qb94 QcjV Qb92 Qcw QsM Qb8c QeG QcS9 Qaz3 Qa8 Qbl.
Definition Yitb(s:S)(side:option bool)row dst key(owns:word 64->N->Prop):=match side with|None=>True|Some block=> (block=true ->row=YaJ) /\ (Yf1t s dst key \/ (w2n key+record_key_size row<=dimword 64/\ (forall a,YcM key(record_key_size row)a ->exists b len,owns b len/\YC b len a)))end.
Theorem mark_fee_links(s t:state 64 HostMemory.HostMemory)bs tx msg fence first owns log(in_block:option bool)row dst key value ret:Y7 s bs tx msg fence first owns ->List.In row(YBg in_block) -> (match in_block with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->Yl s(YLR in_block bs tx msg)(record_offset row)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->owns bs 80 ->owns fence(w2n first-w2n fence) ->Yitb s in_block row dst key owns ->owns tx 72 ->owns log YP ->YeG tx log s ->Yp5 s tx fence ->YeG tx log t/\Yp5 t tx fence.
Proof.
intros Group Member Side Slot M ArgD Key Val Run BsOwn FenceOwn Query TxOwn Log(Links&J)St.
destruct(Yita s t bs tx msg fence first owns log in_block row dst key value ret Group Member Side Slot M ArgD Key Val Run TxOwn Log J St)as(Jt&Stt).
refine(conj(conj _ Jt)Stt).
destruct in_block as[block|].
{ destruct Query as(Only&Q).
destruct block;[exact(Yf20 s t bs tx msg fence first owns true row dst key value ret Group BsOwn TxOwn Links Only Member Slot M ArgD Key Val Q Run)|exact(Yf20 s t bs tx msg fence first owns false row dst key value ret Group BsOwn TxOwn Links Only Member Slot M ArgD Key Val Q Run)]. }
pose proof(proj1(YihS s t bs tx msg fence first owns None row dst key value ret Group Member Slot M ArgD Key Val Run))as W.
destruct Group as(hp&old&fresh&warm&L).
change(YHs s bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds).
destruct(Ybq s msg _ _ row Warm Member)as(pre&r&post&WarmEq& ((_&Dptr) &_)).
cbn[YLR]in Slot;rewrite Slot in Dptr;injection Dptr as ->.
assert(Iw:List.In r warm)by(rewrite WarmEq;apply in_elt).
assert(It:List.In r((old++fresh)++warm))by(apply in_or_app;now right).
assert(Cold:forall a,YiJ bs tx msg(old++fresh)a ->memory t a=memory s a).
{ intros a[B|[T|[Msg|(q&b&len&Iq&Seg&Cell)]]].
- exact(W bs 80 a BsOwn B).
- exact(W tx 72 a TxOwn T).
- apply(W fence _ a FenceOwn);unfold YC in*;clear -MF Fst Msg;lia.
- assert(Im:List.In q((old++fresh)++warm))by(apply in_or_app;now left).
assert(Ne:Yq r<>Yq q)by(intro Bad;exact(Yf0a(old++fresh)warm q r ND Iq Iw(eq_sym Bad))).
pose proof(proj2 Gr r q It Im Ne)as Peer.
destruct(proj1(proj1 Gr q Im))as(Base&_&Str&Rep).
destruct(YcI s hp _ _ _ _ Rep Base Str b len Seg)as(Low&Size&End).
exact(Yla s t hp r key value ret(proj1(proj1 Gr r It))H Max M ArgD Key Val Run b len a Low Size End(proj1(YfK _ _)Peer b len Seg)Cell). }
destruct(YpX s t hp ret M H A Max Run)as(Names& (top&Pt&At&Grow)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YiMf s t bs tx msg fence first hp top old fresh warm owns L Cold Pt(proj1 Grow)_ _ Dom Byte Links);rewrite Names by(cbn;tauto);assumption.
Qed.
End QcjW.
Module QcjX.
Import alignment.
Import QWR QcjW QcjR QRs QbKZ Qcw QhV QVh QVH.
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
Import Qay QZ.
Open Scope N_scope.
Import alignment.
Import Qas Qau Qa0 Qat Qfw QaC QaT Qa8 QU QQ QN QT QJ QZ QaP Qit QdB Qbl QcB QFk Qac Qab Qb4E QIq QHR Qd6 QbU.
Import panLang.
Import Q5S QE7 Qbs.
Import QNX Qkf QwE Qyc QbLe.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcal QcGr Qj5 Q7L QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QU QQ QJ QqP Qcg QhV QaH Qfv Qj5 QcF Qkf Qak QdK QaC Qat QfQ QbU Qas QZ Qac Qay QcB QaU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qat Qau QaT QU.
Import QEO QGy Qcas Qa8 Qao QSX QCx Qcat Qb4D Qa0 Qbl.
Import extra.
Import Qdp QaT Qau QbKZ Qhx QCx Qcw Qa0 Qbl QbKa Qcau.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Local Abbreviation J:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Lemma mark_journal(s t:S)side row dst key value ret: (forall b len,base b len ->owns b len) ->List.In row(YBg side) -> (match side with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->Yl s(YLR side bs tx msg)(record_offset row)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yitb s side row dst key owns ->J s ->P t ->J t.
Proof.
intros Sub Member Side Slot M T K V Run Q(Seed&Fee&St)Post.
split;[exact Post|].
refine(mark_fee_links s t bs tx msg fence first owns log side row dst key value ret(proj1(proj1(proj1 Seed)))Member Side Slot M T K V Run _ _ Q _ _ Fee St);apply Sub;left.
- left;left;left;split;reflexivity.
- right;split;reflexivity.
- left;right;split;reflexivity.
- left;left;right;right;right;left;right;split;reflexivity.
Qed.
Theorem code_mark_journal x z body ls rt r: (forall b len,base b len ->owns b len) ->YH ev ->mapped start ->reached QG.entry_call start(Ylm transaction_code)x ->installed_key_address x ->QJ.entry_call x(strlit "htab_set")(table_arguments transaction_code)body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->J call ->J z.
Proof.
intros Sub Rec M At KeyAt En call Eval Flow Seed.
pose proof(code_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses x z body ls rt r Sub Rec M At KeyAt En Eval Flow(proj1 Seed))as Post.
destruct Seed as(Seed&Saved);destruct KeyAt as(bs0&Bs0&Sk).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcN x z(strlit "htab_set") (table_arguments transaction_code)body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1 Seed)))as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&FenceStart&Fit&End&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds).
set(key:=YD bs).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Bs0;injection Bs0 as<-.
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(Yfnv start x key(proj1 M)At Sk ltac:(lia))as K.
destruct(YBs x transaction_code body ls rt(proj1 Mx)En)as(-> &holder&dst&actual& (Hg&Dom&Slot&Dst&Key&Val) &Actual).
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
change(Ya x(strlit "k")actual)in Actual;unfold Ya in Actual,K;rewrite K in Actual;injection Actual as<-.
refine(mark_journal call z(Some false) (Build_record_table 40 52 56 8)dst key(n2w 1)v Sub ltac:(unfold YBg,tx_rows;cbn[List.In];tauto)ltac:(cbn;tauto)Slot Mx Dst Key Val Eval _(conj Seed Saved)Post).
split;[discriminate|right;split;[change(w2n key+52<=dimword 64);lia|]].
intros a(j&J& ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold YC;rewrite(YoB key 52 j ltac:(lia)J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
Qed.
Theorem address_mark_journal x z field body ls rt r: (forall b len,base b len ->owns b len) ->YH ev ->mapped x -> (field=Qhx.Ytp \/field=block_reads) -> (exists key,Ya x(strlit "addr")key/\Yca 20 owns key) ->QJ.entry_call x(strlit "htab_set")(table_arguments field)body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->J call ->J z.
Proof.
intros Sub Rec M Cases Keys En call Eval Flow(Seed&Saved).
pose proof(address_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses x z field body ls rt r Sub Rec M Cases Keys En Eval Flow Seed)as Post.
destruct Keys as(key&Named&Query).
destruct(YcN x z(strlit "htab_set") (table_arguments field)body ls rt r(proj1 M)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1 Seed)))as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&FenceStart&First&End&Bs&Ts&_).
destruct(YBs x field body ls rt(proj1 M)En)as(-> &holder&dst&actual&Fields&Actual).
destruct Cases as[->| ->];destruct Fields as(Hg&Dom&Slot&D&K&V);change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Named;rewrite Named in Actual;injection Actual as<-.
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
refine(mark_journal call z(Some false) (Build_record_table 8 20 24 32)dst key(n2w 1)v Sub ltac:(now left)ltac:(now left)Slot M D K V Eval _(conj Seed Saved)Post).
split;[discriminate|now right].
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as<-.
refine(mark_journal call z(Some true)YaJ dst key(n2w 1)v Sub ltac:(apply in_or_app;right;now left)I Slot M D K V Eval _(conj Seed Saved)Post).
split;[reflexivity|now right].
Qed.
End Storage.
End QcjX.
Module QcjY.
Import QcjR QWk QcjX QbKe QEB Qck QaG Qv5 QP7 QPL QVh QhA QI5 QacN QbKd QVH Qaq.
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
Import Qas Qau Qfw QaC QaT Qa8 QQ QN QT QJ QaP QaE Qit QdB QcB Qac Qab QIq QHR QbU.
Import panLang.
Import Q5S QE7 Qbs.
Import QNX QwE Qyc Qag QbLe.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcal QcGr Qj5 Q7L QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QPL QG QT QN QQ QJ QqP Qaq QaH Qfv Qj5 QcF QaC QbU Qas Qac QcB QaU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qau QaT.
Import QEO QGy Qcas Qa8 Qao QSX Qaq.
Import extra.
Import QaT Qau Qhx Qag Qcau.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis LogBefore:w2n log+YP<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Theorem warm_phase_journal(en u z:S)q args p ls rt o lower:mapped en ->YH ev ->dispatch_phase msg addresses ev en owns q(strlit "warm_address")u -> (forall b len,base b len ->owns b len) ->YyI(strlit "warm_address")=true ->YN q(strlit "warm_address")args ->reached YaM en q u ->QJ.entry_call u(strlit "warm_address")args p ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(p,call)=(o,z) ->Yah o ->lower<=clock z ->YF call ev ->P call ->YF en ev ->P z.
Proof.
intros M Rec Phase Sub W Here V Enter call Run Flow Time Ac Seed Active.
destruct Phase as[(_&Outer)|(key&top&mid&Eq&Mark&Path&At&Name&Al&Size&Copied)].
{ exfalso;exact(YfoU q _ args W Outer Here eq_refl). }
unfold YOo in Mark;rewrite W in Mark;cbn in Mark.
apply orb_true_iff in Mark as[Bad|Warm].
{ destruct(YfoS q _ args Bad Here)as[BadF _];discriminate BadF. }
destruct(YfoR q _ args Warm Here)as[_ ->].
assert(Region:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
refine(proj1(Yfo5 mid u z q key ev p ls rt o lower P(fun _=>False) (proj1(path_mapped _ _ _ _ M Path))Name At Warm Enter Ac Run Flow Time Seed _(path_mapped _ _ _ _ M V)_)).
- intros s t Ms Same.
exact(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses LogBefore s t Rec Region Ms(f_equal(@globals _ _)Same) (f_equal(@memaddrs _ _)Same) (f_equal(@be _ _)Same) (fun a _ _=>f_equal(fun m=>m a)(f_equal(@memory _ _)Same:memory t=memory s))).
- intros s t dst ret Hit Same Slot T K Val Exec Cut Old;split;[|intros a Bad;contradiction].
assert(Target:YzD s msg dst).
{ assert(EvMid:YF mid ev).
{ unfold YF;rewrite(proj2(Yai _ _(proj1 active_writer_table)_ _ _ _(proj1 M)dispatch_keeps_ev Path));exact Active. }
exact(Yfo8 mid u s q ev msg dst(proj1(path_mapped _ _ _ _ M Path))EvMid Rec At Warm Same Copied Slot). }
pose proof(path_mapped p call _ _(path_mapped _ _ _ _ M V)Hit)as Ms.
refine(mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t None(Build_record_table 152 20 24 4)dst key(n2w 1)ret Sub ltac:(now left)I(proj1 Target)Ms T K Val Exec I Old _).
refine(warm_body_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t dst key ret Sub Rec Ms T K Val Exec(proj1 Old)Target _).
rewrite Eq;split;[pose proof(w2n_lt top);lia|exact(YsX key top addresses Al Size)].
Qed.
End Storage.
End QcjY.
Module QcjZ.
Import QcjR QWk Qng QaE.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QPL QaU QJ QQ Qdu Qj5 QfQ Qr7 Qaa Qac QN QT QWM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qv5 Qaj Qab Qaq Qa2 ProtectedGlobal Qb46 QBg QdK Qb0j Qak.
Import QcX Qbn Qhx QCx.
Import Q0j Qb47 QEO QcD4 Qcas Qcam QG Qao Qaa QcF QY.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example empty_ws:call_global_check(strlit "ws")(preserves_key(strlit "ws")5)(Yh guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example empty_count:call_global_check journal_key(preserves_key journal_key 5)(Yh guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis LogBefore:w2n log+YP<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Definition account_journal_sites(body:prog 64)(call:S):= (forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->YaZ o ->lower<=clock t ->P u ->P t) /\ (forall q g xs u p loc sh o t,Yeoz q g ->g<>strlit "acct_empty" ->reached body call q u ->YN q g xs ->QJ.entry_call u g xs p loc sh ->let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yah o ->lower<=clock t ->P sub ->P t).
Theorem account_journal_calls input ctxt s0 k(x z:S)site f args body ls rt r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->mapped x ->YyI f=true ->f<>strlit "memcpy" ->f<>strlit "compute_jumpdests" ->YN site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->reached QG.entry_call start body call ->YH ev ->owns fence(w2n first-w2n fence) ->P call ->account_journal_sites body call ->P z.
Proof.
intros D Init M W NC NB Here Enter call Eval Flow Cut Root Rec Region Initial(Witness&Calls).
assert(Same:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E Dom Byte;refine(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses LogBefore s t Rec Region Ms(f_equal snd E)Dom Byte _);intros;now rewrite(f_equal fst E:memory t=memory s). }
assert(Non:account_leaf f=false).
{ unfold YyI in W;apply existsb_exists in W as(g&In&Eq);apply bool_decide_spec in Eq;subst g.
cbn[map List.In]in In;repeat destruct In as[<-|In];try contradiction;reflexivity. }
refine(Yeoy x z f args body ls rt r P lower Yuc account_leaf 5 M _ _ _ Non(Yep0 f W NC NB)Enter Eval Flow Cut Initial).
- exact Same.
- intros a u o t A At Run Out Time Prior;apply orb_true_iff in A as[A|A].
+apply Y25 in A;subst a;exact(Witness u o t At Run Out Time Prior).
+destruct(Yenl a A)as[tab ->].
destruct(YSD tab u t o(proj1(path_mapped _ _ _ _(M:mapped call)At))Run Out)as(b&ll&rs&v&fin&En&SetRun& ->).
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
refine(Same fin(set_locals(locals u)fin) (YI _ _ _ _ SetRun Mu)eq_refl eq_refl eq_refl _).
exact(Calls(Ylm tab)(strlit "htab_set")(table_arguments tab)u b ll rs _ fin(or_intror(conj eq_refl(ex_intro _ tab eq_refl)))ltac:(discriminate)At(conj eq_refl eq_refl)En SetRun I Time(Same u(set_locals ll(dec_clock u))Mu eq_refl eq_refl eq_refl Prior)).
- intros q g xs u p loc sh o t Good At H En sub Run Out Time Prior.
destruct(decide(g=strlit "acct_empty"))as[->|Other];[|exact(Calls q g xs u p loc sh o t(or_introl Good)Other At H En Run Out Time Prior)].
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
pose proof(reached_trans _ _ _ _ _ _ Root(YbD body call q u _ xs p loc sh At H En))as Reach.
destruct Prior as(((Gr&Ix) & (Cold&Cache) &Fields) &Fee&St).
destruct(YcN u t(strlit "acct_empty")xs p loc sh o(proj1 Mu)ltac:(vm_compute;reflexivity)En Run Out)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "acct_empty")=Some([],(Yh guestFn_acct_empty,One)))by(vm_compute;reflexivity).
destruct En as(vs&Args&Look&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look)as ->.
pose proof(proj1 Gr)as(h&old&fresh&warm&Ptr&Al&Max&_).
destruct(Y3t(w2n h)sub t _ Mu(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run I)as(top&Top&Grow).
destruct(Y3s sub t _ Mu(ex_intro _ h(conj Ptr Al))Run I)as(h1&Hp&Align).
rewrite Top in Hp;injection Hp as<-.
pose proof(YYf sub t h v Mu Ptr Max Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
assert(Keys:forall name,List.In name dispatch_names ->FLOOKUP(globals t)name=FLOOKUP(globals sub)name).
{ intros name K;pose proof empty_account_keys as Check;rewrite List.forallb_forall in Check.
exact(YbN name _(YbK name 5) (Yh guestFn_acct_empty) (Check name K)sub t _(proj1 Mu)Run). }
split.
2:{ refine(fee_links_outside_message sub t bs tx log msg fence first h top owns(proj1 Gr)Region Ptr Top(proj1 Grow)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))LogBefore _ Fee St).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- exact(YbN _ _(YbK _ 5)_ empty_count sub t _(proj1 Mu)Run). }
split.
+exact(YHA sub t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top Mu Gr Ix Region Ptr Top Align Grow Keys Dom B(fun a Bound _=>Keep a ltac:(lia))).
+split.
*refine(packet_cache_message_write start sub t h top bs pl rows n bo arr tx log buf msg fence first packet 48 Ptr Top Align Grow ltac:(lia)ltac:(lia)ltac:(lia)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Cold Cache).
-- exact(YbN _ _(YbK _ 5)_ empty_ws sub t _(proj1 Mu)Run).
-- intros name[-> | ->];apply Keys;cbn;tauto.
*refine(YvX sub t bs tx msg fence first addresses h top 48 ev owns(proj1 Gr)Region Ptr Top(proj1 Grow)ltac:(lia)ltac:(lia)ltac:(lia)Dom B _(fun a Bound _=>Keep a ltac:(lia))_ Fields).
-- apply Keys;cbn;tauto.
-- rewrite Init in Reach.
refine(YT3 input ctxt s0 k sub t(ev+n2w 112)%w v D Reach _ Run).
destruct Rec as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Dispatch.
End QcjZ.
Module Q3B.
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
Import QZ QQ1 Qaa QaE Qw8 Qng QT4 QN Qat Qau QaT Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QL9 Qbs QaQ QyO QWO.
Import Qb0c Qb8f QaL QbC QRs Q37.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma fee_links_scratch(e site:S)bs tx log msg fence first hp top owns key low:low<=w2n bs ->w2n bs+80<=w2n key ->w2n key+64<=w2n log ->owns key 64 ->owns(n2w 88)(w2n bs+80-88) ->Y7 e bs tx msg fence first owns ->Yn e hp ->Yn site top ->w2n hp<=w2n top ->FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->memaddrs site=memaddrs e ->be site=be e -> (forall a,low<=w2n a ->w2n a+8<=w2n hp ->w2n a+8<=w2n key \/w2n key+64<=w2n a ->memory site a=memory e a) ->w2n log+YP<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->YeG tx log e ->Yp5 e tx fence ->YeG tx log site/\Yp5 site tx fence.
Proof.
intros Start BS Size Owned Prefix Group H Last Grow Bs Ts D B Keep Below Key(Links&OldJournal)St.
pose proof Group as(h&_&fresh&_&Ptr&_&_&BT&TF&FM&MF&FH&_&_&_&Tr&_).
pose proof(YmI e h hp Ptr H)as Eq;subst h.
assert(Low:forall a,w2n log<=w2n a ->w2n a+8<=w2n fence ->memory site a=memory e a)by(intros a L Fit;apply Keep;lia).
split.
2:{ refine(YitY e site tx fence St _ D(eq_trans Ts _)).
- destruct St as((addr&_& (_&Field) &_&Floor&Bound) &_).
intros tab Slot;rewrite Field in Slot;injection Slot as<-.
split;[rewrite<-Field|split];unfold Yl;apply Low;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- destruct St as((_&Name&_) &_);exact Name. }
split.
- refine(YON e site bs tx msg fence first hp top owns key 64 low Group H Last Grow ltac:(right;split;lia) (or_introl Owned)Bs Ts D B Start(or_intror Prefix)Keep Links).
- destruct OldJournal as(Old&n&Count&Room&Targets).
assert(Next:FLOOKUP(globals site)journal_key=Some(ValWord n))by now rewrite Key.
assert(Cells:forall off,off+8<=72 ->Yl site tx off=Yl e tx off).
{ intros off Fit;unfold Yl;apply Low;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->Yl site(YhD log i)off=Yl e(YhD log i)off).
{ intros i off Lt Fit.
destruct(Yy7 log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(A&Z).
unfold Yl;apply Low;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
split.
+refine(YeXg e site tx log hp n top n H Count(N.le_refl _)Old Last Grow Next D B _ Cells _).
*intros off r I S T b len x Seg In.
destruct(YC9 e hp r b len T Seg)as(L&Width&Upper).
destruct(YYw off ltac:(cbn in I|-*;tauto))as(spec&Tin&_&Off).
destruct(Ybq e tx _ _ spec Tr Tin)as(xs&q&ys&_& (Dom&_) &_).
assert(Slot:Yao e tx(record_offset spec)(Yq r))by(split;[exact Dom|now rewrite Off]).
pose proof(YebL e bs tx msg fence first owns hp spec r Group H Tin Slot(proj1 T)key 64 b len Owned Seg)as Away.
pose proof(YebL e bs tx msg fence first owns hp spec r Group H Tin Slot(proj1 T) (n2w 88) (w2n bs+80-88)b len Prefix Seg)as LowGap.
unfold YU in LowGap;change(w2n(n2w 88:word 64))with 88 in LowGap.
unfold YC in In;unfold YU in Away;apply Keep;lia.
*intros i off Lt Fit;apply Record;lia.
+exists n;refine(conj Next(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tab&k&val&Cell&K&V&off&I&Dom&Slot).
exists tab,k,val;rewrite !Record by lia.
refine(conj Cell(conj K(conj V _)));exists off;split;[exact I|split;[now rewrite D|]].
rewrite Cells;[exact Slot|destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End Q3B.
Module Qcja.
Import QcjR Q3B QcjZ Qcay QvW QhV Qaq.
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
Import Qay.
Open Scope N_scope.
Import alignment.
Import Qas Qau Qfw Qae QaC QaT Qa8 QY QQ QN QT QJ QaP QaE Qit QdB QcB QFk Qac Qab Qb4E QIq QHR QbU.
Import panLang.
Import Q5S QE7 Qbs.
Import QNX Qkf QwE Qyc QbLe QvW.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcal QcGr Qj5 Q7L QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QQ QJ QY QqP Qaq QhV QaH Qfv Qj5 QcF Qkf Qec Qak QdK QaC Qae QfQ QbU Qas Qac Qay QcB QaU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qau QaT Qae.
Import QEO QGy Qcas Qa8 Qao QHS QSX Q0j QCx Qaq Qbn QcX.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis BSKey:w2n bs+80<=w2n(YD bs).
Hypothesis KeyLog:w2n(YD bs)+64<=w2n log.
Hypothesis LogBefore:w2n log+YP<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Definition journal_read_sites lower(body:prog 64)(call:S):= (forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->YaZ o ->lower<=clock t ->P u ->P t) /\ (forall tab xs u p loc sh o t,reached body call(Ylm tab)u ->YN(Ylm tab) (strlit "htab_set")xs ->QJ.entry_call u(strlit "htab_set")xs p loc sh ->let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yah o ->lower<=clock t ->P sub ->P t).
Theorem storage_journal_sites input ctxt s0 k lower root after body call:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->wrapper_packet_origin start lower root after msg packet ->reached root after body call ->mapped call ->YH ev ->(forall b len,base b len ->owns b len) ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->journal_read_sites lower body call ->account_journal_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses body call.
Proof.
intros D Init Origin At Map Rec Sub Early Tx(Read&SetRow).
split;[exact Read|].
intros q g args x p ls rt r z Leaf NE Visit Here Enter en Eval Flow Time Seed.
destruct Leaf as[Leaf|(-> &tab& ->)].
2:{ exact(SetRow tab args x p ls rt r z Visit Here Enter Eval Flow Time Seed). }
assert(g=strlit "sk_make").
{ unfold account_leaf in Leaf;apply existsb_exists in Leaf as(name&In&Eq);apply bool_decide_spec in Eq;subst name.
cbn[map List.In]in In;intuition congruence. }
subst g.
pose proof(path_mapped _ _ _ _ Map Visit)as M.
rewrite Init in Origin.
destruct(wrapper_path_key input ctxt s0 k lower root after msg packet q x D Origin(reached_trans _ _ _ _ _ _ At Visit))as(bs0&Name&Key).
destruct Seed as(Seed&Fee&St).
pose proof(proj1(proj1(proj1 Seed)))as(h&old&fresh&warm&Ptr&A&Max&BsEnd&TxEnd&Fence&After&Fit&Bs&_).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Name;injection Name as<-.
destruct(YcN x z(strlit "sk_make")args p ls rt r(proj1 M)ltac:(vm_compute;reflexivity)Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(YjT en z(YD bs)v(proj1 M)Key ltac:(pose proof(w2n_lt tx);lia)Eval)as(G&W).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom&_&B&_).
split;[exact(storage_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses en z M Rec Sub Early Tx G Dom B W Seed)|].
assert(Top:Yn z h)by(unfold Yn;now rewrite G).
refine(fee_links_scratch en z bs tx log msg fence first h h owns(YD bs)0(N.le_0_l _)BSKey KeyLog _ _(proj1(proj1(proj1 Seed)))Ptr Top(N.le_refl _)ltac:(now rewrite G)ltac:(now rewrite G)Dom B _ LogBefore ltac:(now rewrite G)Fee St).
- apply Sub;left;left;apply active_key_region.
- apply Sub;left;apply YkW.
- intros;apply W;lia.
Qed.
End Storage.
End Qcja.
Module Qcjb.
Import QcjR Q3B Qng QcjZ Qcay QvW Qhp QhV Qfv Qaj.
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
Import Qay QZ.
Open Scope N_scope.
Import alignment.
Import Qas Qau Qfw Qae QaC QaT Qa8 QY QN QT Qaf QJ QZ QaP QaE Qit QdB QcB Qab QIq QHR QbU Qaa.
Import panLang.
Import Q5S QE7 Qaj Qbs Qaa.
Import QNX Qkf QhU QwE Qyc Qcv Qag QbLe QvW.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcal QcGr Qj5 Q7L Qd3 Qai QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import QN.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import QBa Q7L QTc Qj5 QcB QT QG QJ Qaf Qae Qas QaC QbU.
Open Scope N_scope.
Import SourceSemantics.
Import Qb3p Qb3o QcX Qai Qd3 Qhp QhG QY Qbn.
Import panProps.
Import Qkf.
Import finite_map.
Import string.
Import mlstring.
Import Qbs.
Import panLang.
Import Qdu Qb4D Q5S Qau Qa8.
Local Opaque evaluate Yi guestAst.
Import QcGr Q5S QbLe QcGs.
Import QEO QGy Qcak Qb9l Qb3m QhA QbIc QaEv QfG Qdg Qao QcHH Qb4D Qaa Qd3.
Section Witness.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis BSKey:w2n bs+80<=w2n(YD bs).
Hypothesis KeyLog:w2n(YD bs)+64<=w2n log.
Hypothesis LogBefore:w2n log+YP<=w2n tx.
Local Abbreviation P:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Theorem witness_journal input ctxt s0 k lower after depth en(s t:S)r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->opened_child_layout after ev ->reached YaA after Ya1 depth ->Yx depth=Yx after ->reached Ya1 depth YaM en ->reached YaM en after_block_read s -> (forall b len,base b len ->owns b len) ->w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->evaluate(after_block_read,s)=(r,t) ->YaZ r ->lower<=clock t ->P s ->P t.
Proof.
intros D Init U Pa Origin Root(Rec&_&rec0&Cur&Ahead)At Same Entry Visit Sub BA AF AB BT Run Flow Cut(((Gr&Ix) & (Cold&Cache) & (Q&Link&Src&Dst)) &Fee&St).
subst start.
pose proof(evaluate_decls_functions _ guestAst s0 D:code(set_clock k s0)=Yi)as C.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
pose proof(reached_trans _ _ _ _ _ _ To Entry)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Dispatch Visit)as Hit.
pose proof(YJ _ _ C _ _ Hit)as Code.
destruct(Y4Y s t r Code Run Flow)as[v ->].
pose proof(proj1 Gr)as(h&os&fs&wm&Ptr&A&Max&Bt&Tf&Fm&Mf&First&Bs&Ts&_).
pose proof Cache as(w&item&owner&bytes&_&_&_&_&Work&Place&Live0&_).
destruct Work as(Front&_&_&nib0&Nib&Early).
assert(Order:Ybd(set_clock k s0)w)by(intros z Name;rewrite Nib in Name;injection Name as<-;exact Early).
pose proof(reached_trans _ _ _ _ _ _ Entry Visit)as Rel.
destruct(wrapper_path_nibble input ctxt s0 k lower YaA after msg packet after_block_read s w D Origin(reached_trans _ _ _ _ _ _ At Rel)Order)as(nib&Bound&Gap).
pose proof Live0 as(h0&H&_&_&_&Name& (_&Slot) &_&Room&_).
assert(Le:w2n w<=w2n bs).
{ destruct Place as(_&_&_&tab&_&_&_&_&Value&Span&_).
unfold Yl in Slot;rewrite Value in Slot;injection Slot as ->;lia. }
assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;apply YkW).
pose proof(Y66 input ctxt s0 k s t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v owns Prefix D Hit Bound ltac:(lia)ltac:(lia)ltac:(lia)U Pa Gr Run Cut)as Grt.
pose proof(proj1 Grt)as(top&_&_&_&Top&Al&Lim&_&_&_&_&_&BsT&TsT&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keep:forall a,w2n w<=w2n a ->w2n a+8<=w2n h ->memory t a=memory s a).
{ intros a Low Size;apply(YkF s t a v Code);[|exact Run].
apply(initialized_witness_word input ctxt s0 k s t h nib a lower v D Hit Ptr Max Size Bound);try assumption;lia. }
split.
2:{ destruct(Yh2 after_block_read s t(w2n h)v Code eq_refl eq_refl eq_refl(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run)as(next&Hn&Grow).
unfold Yn in Top;rewrite Top in Hn;injection Hn as<-.
assert(Check:List.forallb(Qag.entry_ok journal_key Yrx)(functions guestAst)=true/\ keeps_key journal_key Yrx after_block_read=true)by(vm_compute;split;reflexivity).
refine(fee_links_scratch s t bs tx log msg fence first h top owns(YD bs) (w2n w)Le BSKey KeyLog _ Prefix(proj1 Gr)Ptr Top(proj1 Grow) (eq_trans BsT(eq_sym Bs))(eq_trans TsT(eq_sym Ts))Dom Byte(fun a Lw Hi _=>Keep a Lw Hi)LogBefore(Yap _ _(proj1 Check)(after_block_read,s)Code(proj2 Check)_ _ Run)Fee St).
apply Sub;left;left;apply active_key_region. }
split.
- split;[exact Grt|].
refine(YeoD input ctxt s0 k s t lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v D Hit Bound ltac:(lia)ltac:(lia)ltac:(lia)U Pa _ ltac:(lia)BT Ix Run Cut).
exact(conj(Yd3 s bs tx msg fence first owns _ Sub(proj1 Gr))(proj2 Gr)).
- split.
+destruct(Yh2 after_block_read s t(w2n h)v Code eq_refl eq_refl eq_refl(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run)as(next&Hn&Grow).
unfold Yn in Top;rewrite Top in Hn;injection Hn as<-.
exact(proj2(packet_interval(set_clock k s0)s t h top bs pl rows n bo arr tx log buf msg fence first packet owns w Ptr Top Al Grow Dom Byte(eq_trans BsT(eq_sym Bs))(eq_trans TsT(eq_sym Ts)) (Yap _ _(proj1 ws_pointer_after_init) (after_block_read,s)Code eq_refl _ _ Run)Name Keep(proj1 Gr)Cold Cache)).
+split.
*destruct(YV4 s t bs tx msg fence first owns h(proj1 Gr)Prefix Ptr Q Dom Byte(eq_trans TsT(eq_sym Ts)) (fun a Low High=>Keep a ltac:(lia)High))as(Storage&Rows).
exact(conj Storage(ex_intro _ top(conj Top(YQe t bs tx msg fence first owns h top(proj1 Grt)Top Rows)))).
*destruct(YGi _ depth C To)as(_&rec&Record&Order0).
rewrite(f_equal snd Same:globals depth=globals after),Cur in Record;injection Record as<-.
destruct(Y5r depth s _(YJ _ _ C _ _ To)Order0 Rel)as(fp&sp&Fp&Sp&Range).
destruct Rec as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(w2n h<=scratchStart)in Max.
assert(Bound0:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Slot0:w2n(ev+n2w 112)%w=w2n ev+112)by(rewrite Yo by lia;reflexivity).
split.
-- exact(eq_trans(Yf46 input ctxt s0 k en s t v nib(ev+n2w 112)%w h sp lower D Dispatch Visit ltac:(lia)Ptr Max Sp ltac:(lia)U Pa Cut Bound ltac:(lia)Run)Link).
-- assert(Eq:forall i,i<=168 ->Yl t msg i=Yl s msg i).
{ intros;unfold Yl;apply Keep;rewrite Yo by lia;lia. }
rewrite(Eq 16 ltac:(lia)),(Eq 32 ltac:(lia));auto.
Qed.
End Witness.
End Qcjb.
Module Qcjc.
Import Qcb3 QcjR QcjS QcjT QcjY QcjZ QcjX Qcja Qcjb QaE QP7 QVH QHS QWR Qhx Qcax Qcay QaC Qas Qay QSX QXN QfG QkG QcF QVh Qu2 Qck Qak Qag Qaq QEO Qfr Qg8 Qrj QJ Qca QhA QT6 QGy QwE Qcar.
Import QcO QWq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qca QbU QaG Qah Qg8 QQ QaH Qdg QfG QyC Qac Qai Qbm QJ Qab Qaj QO1 QcB Qfr Qj5 Qfv QY QN QG Qbs.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QRa QQN Qyc.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QYr Q0A QaU QX6 Qao.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Done s:= (process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation live_child_cache:= (QwE.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Local Abbreviation Scan s:=(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbI s msg).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Local Abbreviation Covered:=(forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len).
Local Abbreviation J frame:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Definition delegation_journal(after:S)frame:=forall depth,reached YaA after Ya1 depth ->Yx depth=Yx after -> ~(exists te,Yl after msg 8=Word te/\Yl after te 152=Word(n2w 0)) ->forall site args x body ls rt o y,YN site(strlit "set_delegation")args ->reached Ya1 depth site x ->QJ.entry_call x(strlit "set_delegation")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yah o ->lower<=clock y ->YF call frame ->J frame call ->J frame y.
Theorem journal_helpers input ctxt s0 k(after depth:S)frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->reached QG.entry_call start YaA after ->wrapper_packet_origin start lower YaA after msg packet ->Covered ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->opened_child_layout after frame ->YF after frame ->mapped depth ->reached YaA after Ya1 depth ->Yx depth=Yx after ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->owns fence(w2n first-w2n fence) -> (forall en,reached Ya1 depth YaM en ->YgG en(frame+n2w 112)%w) ->depth_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame ->delegation_journal after frame -> ~(exists te,Yl after msg 8=Word te/\Yl after te 152=Word(n2w 0)) ->forall site f args x body ls rt o y,YEu f=true ->YN site f args ->reached Ya1 depth site x ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yah o ->lower<=clock y ->J frame call ->J frame y.
Proof.
intros Decls Begin Root Origin Cover Early TxEnd U Pa BA AF AB BT Layout Active M At Eq BSKey KeyLog LogBefore Region Order(_&Plain)Auth NZ.
pose proof(proj1 Layout)as Rec.
assert(Ev:YF depth frame)by(unfold YF;rewrite(f_equal snd Eq:globals depth=globals after);exact Active).
assert(Dom:memaddrs depth(frame+n2w 112)%w)by(apply(Ycn depth frame _ M Rec);[lia|reflexivity]).
assert(Cells:Yd9 frame)by(apply Ylv;rewrite<-(proj2 M);apply(Ycn depth frame _ M Rec);[lia|reflexivity|lia|reflexivity]).
intros site f args x body ls rt o y K Here Visit Enter call Eval Good Cut Data0.
assert(Cur:YF call frame).
{ unfold YF;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord frame)).
rewrite(proj2(Yai _ _(proj1 active_writer_table)Ya1 depth site x(proj1 M)depth_keeps_active Visit));exact Ev. }
unfold YEu in K;apply orb_true_iff in K as[K|K];apply bool_decide_spec in K;subst f.
- exact(Auth depth At Eq NZ site args x body ls rt o y Here Visit Enter Eval Good Cut Cur Data0).
- pose proof(path_mapped _ _ _ _ M Visit)as Mx.
assert(Fn:FLOOKUP Yi(strlit "prepare_dispatch")=Some([],(YaM,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&Args&Look&Tick).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
pose proof(YbD Ya1 depth site x _ args YaM ls rt Visit Here Enter)as Entry.
destruct(Plain depth call At Eq Entry Cur(proj1 Data0))as(Recipient&Warm).
refine(phased_dispatch_journal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns LogBefore call y o(path_mapped _ _ _ _ M Entry)Cur Rec Cells Data0 Region Eval Good Cut(fun gate Re I=>Warm gate Re(proj1 I))_).
intros R leaf name xs u p loc sh r z Phase Writer NotCopy H V E sub Run Valid Bound Ac Init.
assert(Inc:forall b len,owns b len ->R b len).
{ intros b len O;destruct Phase as[(-> &_)|(k0&t0&m0& -> &_)];[exact O|now left]. }
pose proof(Inc _ _ Region)as RegionR.
assert(CoverR:forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->R b len)by(intros b len O;exact(Inc b len(Cover b len O))).
pose proof(path_mapped _ _ _ _ M Entry)as Mc.
destruct(decide(name=strlit "warm_address"))as[->|NotWarm].
{ exact(warm_phase_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore call u z leaf xs p loc sh r lower Mc Rec Phase CoverR Writer H V E Run Valid Bound Ac Init Cur). }
destruct(decide(name=strlit "compute_jumpdests"))as[->|Other].
+exact(dispatch_bitmap_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore call u z leaf xs p loc sh r(path_mapped _ _ _ _ M Entry) (Order call Entry)RegionR V H E Run Valid Init).
+pose proof(reached_trans _ _ _ _ _ _ Entry V)as Leaf.
pose proof(YbD Ya1 depth leaf u name xs p loc sh Leaf H E)as Sub.
refine(account_journal_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns LogBefore input ctxt s0 k u z leaf name xs p loc sh r Decls Begin(path_mapped _ _ _ _ M Leaf)Writer NotCopy Other H E Run Valid Bound(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At Sub))Rec RegionR Init(storage_journal_sites start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns BSKey KeyLog LogBefore input ctxt s0 k lower YaA after p sub Decls Begin Origin(reached_trans _ _ _ _ _ _ At Sub) (path_mapped _ _ _ _ M Sub)Rec CoverR Early TxEnd(conj _ _))).
*intros d res last Inside Exec Flow0 Budget Start.
pose proof(YbD YaM call leaf u name xs p loc sh V H E)as FromCall.
exact(witness_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns BSKey KeyLog LogBefore input ctxt s0 k lower after depth call d last res Decls Begin U Pa Origin Root Layout At Eq Entry(reached_trans _ _ _ _ _ _ FromCall Inside)CoverR BA AF AB BT Exec Flow0 Budget Start).
*intros tab argv a fn setloc out result last Inside Here0 Enter0 entry0 Eval0 Flow0 Budget Seed0.
destruct Here0 as[_<-].
pose proof(reached_trans _ _ _ _ _ _ Sub Inside)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as MapA.
destruct tab.
-- exact(address_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns a last block_reads fn setloc out result CoverR Rec MapA(or_intror eq_refl) (read_phase_query bo arr pl rows n bs msg tx log buf floor fence first packet stop R frame owns call u a leaf name xs p loc sh block_reads Mc Cur Rec(proj1(proj2(proj2(proj2(proj1 Data0)))))Recipient Phase CoverR Writer Other H V E Inside(or_intror eq_refl))Enter0 Eval0 Flow0 Seed0).
-- exact(address_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns a last Qhx.Ytp fn setloc out result CoverR Rec MapA(or_introl eq_refl) (read_phase_query bo arr pl rows n bs msg tx log buf floor fence first packet stop R frame owns call u a leaf name xs p loc sh Qhx.Ytp Mc Cur Rec(proj1(proj2(proj2(proj2(proj1 Data0)))))Recipient Phase CoverR Writer Other H V E Inside(or_introl eq_refl))Enter0 Eval0 Flow0 Seed0).
-- assert(Map0:mapped start)by(rewrite Begin;exact(conj(evaluate_decls_functions _ guestAst s0 Decls)(YQ guestAst _ s0 Decls))).
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Visit0.
rewrite Begin in Origin.
exact(code_mark_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns a last fn setloc out result CoverR Rec Map0(reached_trans _ _ _ _ _ _ Root Visit0) (wrapper_path_key input ctxt s0 k lower YaA after msg packet _ a Decls Origin Visit0)Enter0 Eval0 Flow0 Seed0).
-- exfalso;apply NotWarm;exact(YfoQ u a name xs p loc sh(proj1(path_mapped _ _ _ _ M Leaf))Writer E Inside).
Qed.
End Tail.
End Qcjc.
Module Qcjd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qag QcF Qaa Qao Qg8 QQ QaH QfG QyC QJ Qfr Qj5 Qfv QN Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcam Qcas QGy Qyc QwE.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QEO QbIi QUN QxB Qoq Qav.
Local Example delegation_ws:keeps_key(strlit "ws")Ynv YcA=true.
Proof. vm_compute;reflexivity. Qed.
Section Depth.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation Data:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Theorem authorization_cache_at_loop(call head:S)written:mapped call ->YH ev ->owns fence(w2n first-w2n fence) ->reached YcA call YgP head ->Yn call written ->YTC call head written ->Data call -> (registered_scan_tables head bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\ YbI head msg) ->Data head.
Proof.
intros M Rec Region Path H(Names&Dom&Byte& (hp&h&P&Q&Le) &Keep) ((Gr&Ix) & (Cold&Cache) &Fields)Scan.
pose proof(proj1(proj1 Scan))as(top&os&fs&wm&Ptr&A&Max&_).
unfold Yn in H,P,Q;rewrite H in P;injection P as<-.
unfold Yn in Ptr;rewrite Ptr in Q;injection Q as<-.
pose proof(proj2(Yai _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 M)delegation_ws Path))as World.
split;[exact Scan|];split.
- refine(packet_cache_message_write start call head written top bs pl rows n bo arr tx log buf msg fence first packet 48 H Ptr A(conj Le Max)ltac:(lia)ltac:(lia)ltac:(lia)World _ Dom Byte _ Cold Cache).
+intros k[-> | ->];apply Names;cbn;tauto.
+intros a Low _;apply Keep;now left.
- refine(YvX call head bs tx msg fence first addresses written top 48 ev owns(proj1 Gr)Region H Ptr Le ltac:(lia)ltac:(lia)ltac:(lia)Dom Byte _ _ _ Fields).
+apply Names;cbn;tauto.
+intros a Low _;apply Keep;now left.
+unfold Yl;apply Keep;right.
destruct Rec as(Low&High&_);change(w2n ev+280<=2965299200)in High.
assert(Range:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
rewrite Yo by lia;change(scratchStart<=w2n ev+112);lia.
Qed.
End Depth.
End Qcjd.
Module Qcje.
Import Qat Qaj Qao QEB QaC Qas Qhj QfG QaQ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qhx QQm QbKl Qf7 QcX QZ Qag Qca QbIc QbKh QxD Qv5 Qb3g Qb3f QP7 QEB Qaw QcF QbU Qck Qan QaG Qah Qg8 QacL QaU QQ Qdg Q0j QbKb QbKg QbKX QbKa QPL QSN QbKY QDi Qb3p QHS Qac Qai Qbm QhA QbKs Qaq QJ QaV QbKj Qr7 Qfr Qj5 Qfv QY QN QG Qay Qak Qd3 QI5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem receipt_primary_gate input ctxt s0 k lower bo arr pl rows n bs ws after depth call frame msg tx log buf dir floor fence first packet stop w:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let owns:=Yaj(fun b len=>YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/ (b=bo/\len=Ydl bo arr))packet stop in let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbI s msg in YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ybd start pl ->w2n YG<=w2n pl ->w2n bo<=w2n arr ->w2n pl+64<=w2n bs ->w2n(YD bs)+52<=w2n bo ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->opened_child_layout after frame ->reached YaA after Ya1 depth ->Yx depth=Yx after ->reached Ya1 depth YaM call ->YF call frame ->Yl call frame 112=Word msg ->YsN call msg bs ->Yl call frame 168=Word w ->YzD call msg w ->w2n msg+176<=w2n w ->w2n w+88<=scratchStart ->lower<=clock(snd(evaluate(YaM,call))) ->scan call -> (forall q name xs u p loc sh r z,YyI name=true ->name<>strlit "memcpy" ->Y3r q name=true ->YN q name xs ->reached YaM call q u ->QJ.entry_call u name xs p loc sh ->let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(r,z) ->Yah r ->YF sub frame ->scan sub ->scan z/\forall a,Yi6 pl bo a ->memory z a=memory sub a) /\ forall gate,reached YaM call YAf gate ->Yfo9 gate frame msg.
Proof.
intros D start owns scan U P NibOrder Sponge BoArr PlBs KeyBo KeyArr BufStart BufEnd FloorBound Pl Bo Origin Root Layout To Eq Entry Active L AtCall HandleCall(FieldCall&HeadCall)MsgBeforeTab TabBound Time Live.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ To Entry))as Global.
pose proof(path_mapped _ _ _ _ M Global)as Mc.
assert(Cells:Yd9 frame)by(apply Ylv;rewrite<-(proj2 Mc);apply(Ycn call frame _ Mc(proj1 Layout));[lia|reflexivity|lia|reflexivity]).
assert(Ext:w2n msg+176<=scratchStart)by lia.
assert(PreCalls:forall q name xs u p loc sh r z,YyI name=true ->name<>strlit "memcpy" ->Y3r q name=true ->YN q name xs ->reached YaM call q u ->QJ.entry_call u name xs p loc sh ->let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(r,z) ->Yah r ->YF sub frame ->scan sub ->scan z/\forall a,Yi6 pl bo a ->memory z a=memory sub a).
{ intros q name xs u p loc sh r z W NoCopy Outer H V En sub Ex Out Ac Reg.
pose proof(YbD YaM call q u name xs p loc sh V H En)as Reach.
fold sub in Reach;pose proof(YaP _ _ _ _ Reach)as Clock;rewrite Ex in Clock;cbn[snd]in Clock.
destruct(decide(name=strlit "compute_jumpdests"))as[->|OtherName].
{ pose proof(reached_trans _ _ _ _ _ _ Global V)as Seen.
assert(TimeU:lower<=clock u).
{ pose proof(evaluate_clock _ _ _ _ Ex);unfold sub in*;cbn[set_locals dec_clock set_clock clock]in*;lia. }
pose proof(Yd7P start u q xs lower M(Yac _ _ _ D)U P H Seen TimeU)as Arena.
exact(Yfo1 u z xs p loc sh r _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns(path_mapped _ _ _ _ M Seen)Arena En Ex Out Reg(or_introl(or_introl(or_intror(conj eq_refl eq_refl))))Pl Bo). }
pose proof(reached_trans _ _ _ _ _ _ Global V)as Seen.
pose proof(YbD q u q u name xs p loc sh(reached_root _ _)H En)as Called.
refine(Yep2 u z lower q name xs p loc sh r _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns(path_mapped _ _ _ _ M Seen)W NoCopy OtherName H En Ex Out ltac:(lia)Reg(or_introl(or_introl(or_intror(conj eq_refl eq_refl))))Pl Bo _ _).
{ intros witness_state o1 t AtW Rw Fw Tw Gw.
pose proof(reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Entry(reached_trans _ _ _ _ _ _ V(reached_trans _ _ _ _ _ _ Called AtW))))as Rel.
destruct(wrapper_path_nibble input ctxt s0 k lower YaA after msg packet after_block_read witness_state pl D Origin Rel NibOrder)as(nib&Nw&Bound).
destruct(proj1(proj1 Gw))as(hp&os&fs&ws0&Ptr&Al&Max&BsRoom&TxRoom&FenceRoom&MsgRoom&FirstRoom&_).
pose proof(YlH bs ltac:(lia))as KeyStart.
exact(YeoX input ctxt s0 k witness_state t lower bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first nib o1 D(reached_trans _ _ _ _ _ _ Root Rel)Nw Bound Sponge PlBs ltac:(lia)BoArr FloorBound ltac:(lia)BufEnd Pl Bo U P Rw Fw Tw Gw). }
intros inner g argv a b0 locals0 sh0 o0 t0 Leaf NonEmpty It Hc Ec callee R Good Budget Gr.
pose proof(reached_trans _ _ _ _ _ _ Called It)as FromCall.
pose proof(reached_trans _ _ _ _ _ _ V FromCall)as Nested.
pose proof(YbD YaM call inner a g argv b0 locals0 sh0 Nested Hc Ec)as Re.
destruct(decide(g=strlit "sk_make"))as[->|NonKey].
{ pose proof(reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Entry Nested))as After.
exact(Yfnz a t0 argv b0 locals0 sh0 o0 bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root After)) (wrapper_path_key input ctxt s0 k lower YaA after msg packet inner a D Origin After)PlBs KeyBo KeyArr ltac:(lia)Ec R Good Gr). }
destruct Leaf as[Leaf|(FnSet&SetSite)].
{ unfold account_leaf in Leaf;apply existsb_exists in Leaf as(g0&Member&Eq0);apply bool_decide_spec in Eq0;subst g0.
cbn[map List.In]in Member;intuition congruence. }
destruct SetSite as[tab Shape].
destruct(decide(tab=transaction_code))as[->|OtherTable].
{ subst inner g;destruct Hc as[_<-].
pose proof(reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Entry Nested))as After.
exact(Yfnx start a t0 b0 locals0 sh0 o0 bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first M(reached_trans _ _ _ _ _ _ Root After) (wrapper_path_key input ctxt s0 k lower YaA after msg packet _ a D Origin After)Ec R Good Gr). }
assert(ColdOrWarm:((tab=Qhx.Ytp \/tab=block_reads) /\Yfno a bs) \/tab=warm_addresses \/~Yfno a bs).
{ destruct(classic(Yfno a bs))as[Low|Away];[destruct tab;intuition congruence|auto]. }
destruct ColdOrWarm as[(ReadTable&Low)|Rest].
{ subst inner g;destruct Hc as[_<-].
exact(Yfnr a t0 tab b0 locals0 sh0 o0 bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Global Nested))ReadTable Low Ec R Good Gr). }
exfalso;assert(NoWarm:tab<>warm_addresses).
{ intros ->;subst inner;apply(YfoU q name xs W Outer H).
exact(YfoQ u a name xs p loc sh(proj1(path_mapped _ _ _ _ Mc V))W En It). }
destruct Rest as[Warm|Away];[contradiction|].
assert(ReadTable:tab=Qhx.Ytp \/tab=block_reads)by(destruct tab;intuition congruence).
assert(Primary:Y0p q=true).
{ pose proof(YfoE call u frame msg bs q name xs(proj1 Mc)Active(Ycn call frame 112 Mc(proj1 Layout)ltac:(lia)eq_refl)L AtCall V H)as Cold.
change(Yeo6 q=false)in Cold;unfold Y3r in Outer;rewrite W,Cold in Outer.
destruct(bool_decide(name=strlit "compute_jumpdests"))eqn:J;[apply bool_decide_spec in J;contradiction|].
destruct(Y0p q);auto;discriminate. }
apply Away;subst inner;exact(Yfnt call u a frame msg bs q name xs p loc sh _(proj1 Mc)Active(Ycn call frame 112 Mc(proj1 Layout)ltac:(lia)eq_refl)L AtCall V H Primary En It ReadTable).
}
split;[exact PreCalls|].
intros gate AtGate.
assert(Dom:memaddrs call(frame+n2w 112)%w)by exact(Ycn call frame 112 Mc(proj1 Layout)ltac:(lia)eq_refl).
assert(Keep:forall a,YfoH frame msg w a ->memory gate a=memory call a).
{ refine(proj2(YfoO call gate frame msg w bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)fence first owns Mc Active(proj1 Layout)Cells Ext ltac:(lia)_ Live _ AtGate)).
- left;left;right;auto.
- intros qs fn argv Query HereQ us b1 l1 sh1 o1 t1 Seen(Gr&Words)Equery RunQ FlowQ.
unfold YfoF in Query;apply orb_true_iff in Query as[Creation|Primary].
{ pose proof(YfoE call us frame msg bs qs fn argv(proj1 Mc)Active Dom L AtCall Seen HereQ)as Bad;congruence. }
destruct(Yeno call us frame msg bs qs fn argv(proj1 Mc)Active Dom L AtCall Seen HereQ Primary)as(ptr&NamedQ&LoQ&HiQ).
pose proof(path_mapped _ _ _ _ Mc Seen)as Mu.
pose proof(YbD YaM call qs us fn argv b1 l1 sh1 Seen HereQ Equery)as Inside.
pose proof(YaP _ _ _ _ Inside)as ClockQ;rewrite RunQ in ClockQ;cbn[snd]in ClockQ.
assert(AcQ:YF(set_locals l1(dec_clock us))frame).
{ unfold YF;change(FLOOKUP(globals us)(strlit "ev")=Some(ValWord frame));rewrite(proj2(Yai _ _(proj1 active_writer_table)_ _ _ _(proj1 Mc)dispatch_keeps_ev Seen));exact Active. }
assert(SQ:scan(set_locals l1(dec_clock us))).
{ exact(Yzg us(set_locals l1(dec_clock us))bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns Mu eq_refl eq_refl eq_refl eq_refl ltac:(left;left;right;auto)Gr). }
destruct(YfoL qs fn argv Primary HereQ)as(WQ&NoCopyQ&OuterQ).
split;[exact(proj1(PreCalls qs fn argv us b1 l1 sh1 o1 t1 WQ NoCopyQ OuterQ HereQ Seen Equery RunQ FlowQ AcQ SQ))|].
destruct(Yfns qs fn argv Primary HereQ)as(NameQ& ->).
destruct(Yenv us fn b1 l1 sh1 ptr(strlit "recipient")(proj1 Mu)NamedQ NameQ Equery)as(_&KeyQ).
assert(SlotQ:Yl(set_locals l1(dec_clock us))msg 152=Word w).
{ unfold Yl;change(memory us(msg+n2w 152)%w=Word w);rewrite Words by(right;now left).
exact FieldCall. }
destruct(proj1(proj1 SQ))as(hq&osq&fsq&wsq&_&_&MaxQ&BsEnd&TxEnd&FenceEnd&MsgEnd&QEnd&_).
pose proof(YlH bs ltac:(lia))as KeyStart.
assert(Frames:forall a,YfoH frame msg w a ->memory t1 a=memory us a).
{ refine(Yfoi input ctxt s0 k us t1 lower qs fn _ b1 l1 sh1 o1 frame w bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first ptr D M(reached_trans _ _ _ _ _ _ Global Inside)Mu Primary HereQ Equery KeyQ LoQ HiQ(proj1 Layout)SlotQ ltac:(lia)Ext Sponge PlBs ltac:(lia)BoArr FloorBound ltac:(lia)BufEnd Pl Bo KeyBo KeyArr ltac:(lia)U P _ _ _ RunQ FlowQ ltac:(lia)SQ).
- intros inner0 u1 Rel;exact(wrapper_path_key input ctxt s0 k lower YaA after msg packet inner0 u1 D Origin(reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Entry(reached_trans _ _ _ _ _ _ Inside Rel)))).
- intros u1 Rel;exact(wrapper_path_nibble input ctxt s0 k lower YaA after msg packet after_block_read u1 pl D Origin(reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Entry(reached_trans _ _ _ _ _ _ Inside Rel)))NibOrder).
- intros u1 o2 t2 Rel _ _ _;exact(Yfh9 start after depth u1 frame(proj1 M) (reached_trans _ _ _ _ _ _ Root To)Eq Layout(reached_trans _ _ _ _ _ _ Entry(reached_trans _ _ _ _ _ _ Inside Rel))). }
intros a Member;exact(eq_trans(Frames a Member)(Words a Member)). }
exists w;unfold YzD,Yl in*;split;[|split];rewrite Keep by(unfold YfoH;auto);assumption.
Qed.
Lemma gate_ownership {F}(s:state 64 F)bs tx msg fence first owns(base:word 64->N->Prop) (bo arr packet stop:word 64):Y7 s bs tx msg fence first owns -> (forall b len,base b len ->owns b len) ->owns(YD bs)(Ydl(YD bs)arr) ->owns packet(w2n stop-w2n packet) ->w2n(YD bs)<=w2n bo ->w2n bo<=w2n arr ->Y7 s bs tx msg fence first(Yaj(fun b len=>base b len \/ (b=bo/\len=Ydl bo arr))packet stop).
Proof.
intros(hp&os&fs&wm&Ptr&A&Max&Bt&Tf&Fm&Mf&First&Bs&Ts&Bl&Tr&Wa& (Gr&Distinct) &ND&Bounds)Sub Big Pack Low High.
exists hp,os,fs,wm;do 13(split;[assumption|]);split;[split;[|exact Distinct]|split;[exact ND|]].
- intros r Ir;destruct(Gr r Ir)as(Ready&Avoid);split;[exact Ready|].
intros b len c l[[Base| (-> & ->)]|(-> & ->)]Seg.
+exact(Avoid _ _ _ _(Sub _ _ Base)Seg).
+destruct(Avoid _ _ _ _ Big Seg);unfold Ydl,YU in*;[left|right];lia.
+exact(Avoid _ _ _ _ Pack Seg).
- intros b len[[Base| (-> & ->)]|(-> & ->)].
+exact(Bounds _ _(Sub _ _ Base)).
+pose proof(Bounds _ _ Big);unfold Ydl in*;lia.
+exact(Bounds _ _ Pack).
Qed.
End Qcje.
Module Qcjf.
Import Qd3 Qan Qcje Qhj Qai Qj5 QSN Q5A Qmm QbKc Qcb3 Qbj QDi QVH QI5 QWR Qhx Qcax Qcay QaC Qas Qay QSX QXN QfG QcF QVh QB9 Qaq QEO QJ Qca QT6 QGy QwE Qcar.
Import QcO QWq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qca Qmm Qbj QaG QQ QaH Qdg QfG QyC Qac Qai Qbm QJ QaV Qab Qaj QO1 QcB Qj5 Qfv QY QN QG Qbs Qba.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QRa QQN Qyc.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QYr Q0A QaU QX6 Qao.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Definition initial_dispatch_sites(after:S) (frame:word 64):= (forall depth,reached YaA after Ya1 depth ->Yx depth=Yx after -> ~(exists te,Yl depth msg 8=Word te/\Yl depth te 152=Word(n2w 0)) ->forall site args x body ls rt o y,YN site(strlit "set_delegation")args ->reached Ya1 depth site x ->QJ.entry_call x(strlit "set_delegation")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yah o ->lower<=clock y ->YF call frame ->Data frame call ->Data frame y/\forall w,Yl after frame 168=Word w ->YzD after msg w ->w2n msg+176<=w2n w ->w2n w+88<=scratchStart ->forall a,YiR frame msg w a ->memory y a=memory x a).
Theorem initialized_dispatch_sites input ctxt s0 k(after last:S)frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ybd start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n(YD bs)+52<=w2n bo ->w2n bo<=w2n arr ->w2n(YD bs)+64<=w2n arr+128 ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->opened_child_layout after frame -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->owns(YD bs)(Ydl(YD bs)arr) ->owns packet(w2n stop-w2n packet) ->mapped after ->YH frame ->Yl after frame 112=Word msg ->Ydu after frame msg ->YsN after msg bs ->YPp after msg stop ->w2n stop<=scratchStart ->evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->owns fence(w2n first-w2n fence) ->Data frame after ->initial_dispatch_sites after frame ->depth_cache_sites start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros D E U P NibOrder Sponge PlBs KeyBo BoArr KeyArr BufStart BufEnd FloorBound Origin Root Layout Sub Big Pack.
intros M Rec Link(w&Ev&Slot&Handle)Recipient(w' &Target&Floor&Msg&Bound)Limit Run Time Region Seed Auth.
pose proof(proj1 Target)as Field;rewrite Handle in Field;injection Field as<-.
split.
- intros depth To Same Non site args x body ls rt o y Here Visit Enter call Eval Flow Cut Ac Init.
exact(proj1(Auth depth To Same Non site args x body ls rt o y Here Visit Enter Eval Flow Cut Ac Init)).
- intros depth en To Same Entry Active Init.
pose proof(path_mapped _ _ _ _ M To)as Md.
pose proof(f_equal fst Same:memory depth=memory after)as Mem.
assert(Cur:YF depth frame)by(unfold YF;rewrite(f_equal snd Same:globals depth=globals after);exact Ev).
assert(Cells:Yd9 frame)by(apply Ylv;rewrite<-(proj2 Md);apply(Ycn depth frame _ Md Rec);[lia|reflexivity|lia|reflexivity]).
assert(DepthLink:Yl depth frame 112=Word msg)by(unfold Yl;rewrite Mem;exact Link).
assert(Facts:YsN en msg bs/\Yl en frame 168=Word w/\YzD en msg w).
{ refine(YfoK depth en frame msg bs w Md Cur Cells Rec DepthLink _ ltac:(unfold Yl;rewrite Mem;exact Slot)_ Floor ltac:(lia)_ Entry).
- destruct Recipient as(ptr&Low&High&Src&Dest);exists ptr;unfold Yl in*;rewrite Mem;auto.
- unfold YzD,Yl in*;rewrite Mem;exact Target.
- intros q x args b ls rt o y Visit Here Enter Eval Flow.
pose proof(eq_trans(Yfo2 depth x q args(proj1 Md)Visit Here)Same)as Copy.
pose proof(YbD Ya1 depth q x _ args b ls rt Visit Here Enter)as Inside.
pose proof(reached_trans _ _ _ _ _ _ To Inside)as Hit.
pose proof(YaP _ _ _ _ Hit)as Clock;rewrite Run,Eval in Clock;cbn[snd]in Clock.
assert(Non:~exists te,Yl depth msg 8=Word te/\Yl depth te 152=Word(n2w 0)).
{ intros(te&Env&Zero).
pose proof(Yd2C depth x frame msg te q(proj1 Md)Cur(Ycn depth frame 112 Md Rec ltac:(lia)eq_refl)DepthLink Env Zero Visit)as Bad.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Bad. }
set(c:=set_locals ls(dec_clock x))in*.
assert(Ac:YF c frame)by(unfold YF;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord frame));rewrite(f_equal snd Copy:globals x=globals after);exact Ev).
assert(Prior:Data frame c).
{ refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns after c Rec Region M(f_equal snd Copy) (YbJ _ _ _ _ Hit) (reached_byte_order _ _ _ _ Hit)_ Seed).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal fst Copy:memory x=memory after)). }
exact(proj2(Auth depth To Same Non q args x b ls rt o y Here Visit Enter Eval Flow ltac:(lia)Ac Prior)w Slot Target Floor ltac:(lia)). }
destruct Facts as(Recipient0&Slot0&Target0).
split;[exact Recipient0|].
intros gate AtGate _.
pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ To Entry))as Clock.
rewrite Run in Clock;cbn[snd]in Clock.
pose proof(proj1 Init)as((Tables&Cat) &Sep).
pose proof Tables as(hp&os&fs&wm&Ptr&A&Max&Bt&Tf&Fm&_).
pose proof(gate_ownership en bs tx msg fence first owns _ bo arr packet stop Tables Sub Big Pack ltac:(lia)BoArr)as Small.
pose proof(receipt_primary_gate input ctxt s0 k lower bo arr pl rows n bs ws after depth en frame msg tx log buf dir floor fence first packet stop w D)as Gate.
rewrite<-E in Gate.
exact(proj2(Gate U P NibOrder Sponge BoArr PlBs KeyBo KeyArr BufStart BufEnd FloorBound ltac:(lia)ltac:(lia)Origin Root Layout To Same Entry Active(proj1(proj2(proj2(proj2 Init))))Recipient0 Slot0 Target0 Floor ltac:(lia) (N.le_trans _ _ _ Time Clock) (conj(conj Small Cat)Sep))gate AtGate).
Qed.
End Tail.
End Qcjf.
Module Qcjg.
Import QcjQ QWk QcjR Qcjc QaE Qcjd Qcjf QUN QOE QbIi Q2v QxB Qce QlD Qbn Qc2 Qab Qj5 QSN Qmm QbKc Qcb3 QDi QVH QI5 QWR Qhx Qcax Qcay Qas QSX QXN QfG QcF QVh Qak QEO QJ Qlh QT6 QGy QwE Qcar.
Import QcO QWq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qmm QU QaG QQ QaH Qdg QfG QyC Qac Qbm Qlh QJ Qab Qaj QO1 QcB Qj5 Qfv QY QN QG Qae Qbs.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QRa QQN Qyc.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QYr Q0A QaU QX6 Qao.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Data frame:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Definition journal_authorization_loop(after:S) (frame:word 64):=forall call tab written second upper head last te ben auths count r,reached QG.entry_call start YcA call ->Yx call=Yx after -> (exists depth,reached YaA after Ya1 depth/\Yx depth=Yx after/\reached Ya1 depth YcA call) ->YF call frame ->YzD after msg tab ->Yl after frame 168=Word tab -> ~(exists env,Yl after msg 8=Word env/\Yl after env 152=Word(n2w 0)) ->Yn call written ->sourceBase<=w2n written ->w2n written+88<=w2n second ->YBQ head Ync written 20 24 second ->YyF head second upper 20 24 ->Data frame head ->YTC call head written ->reached YcA call YgP head ->evaluate(YgP,head)=(r,last) ->YaZ r ->lower<=clock last ->Yl call msg 8=Word te ->Yl call msg 0=Word ben ->Yl head te 144=Word auths ->Yl head te 152=Word count ->Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->Ya head(strlit "msg")msg ->Ya head(strlit "te")te ->Ya head(strlit "benv")ben ->Ya head(strlit "auths")auths ->Ya head(strlit "n")count ->Ya head(strlit "i")(n2w 0) ->Data frame last.
Theorem delegation_from_journal_loop(after:S)frame:mapped start ->reached QG.entry_call start YaA after ->YH frame ->YsN after msg bs ->YPp after msg stop ->Ydu after frame msg ->owns fence(w2n first-w2n fence) ->owns packet(w2n stop-w2n packet) ->w2n log+YP<=w2n tx ->journal_authorization_loop after frame ->delegation_journal start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns after frame.
Proof.
intros M Root Rec Recipient(tab&Target&Floor&MsgB&TabB) (w&Ev&Slot&Handle)Region Pack LogBefore Loop depth To Eq Non site args x body ls rt o y Here Visit Enter call Eval Flow Time Active(Live&Fee&Untouched).
pose proof(proj1 Target)as T0;rewrite Handle in T0;injection T0 as ->.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)To)as Md.
pose proof(eq_trans(Yfo2 depth x site args(proj1 Md)Visit Here)Eq)as Copy.
assert(Same:Yx call=Yx after)by exact Copy.
assert(Fn:FLOOKUP Yi(strlit "set_delegation")=Some([],(YcA,One)))by(vm_compute;reflexivity).
pose proof(YbD Ya1 depth site x _ args body ls rt Visit Here Enter)as Inside.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ To Inside))as Global.
pose proof(path_mapped _ _ _ _ M Global)as Mc.
destruct Enter as(vs&Args&Look&Tick).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1(path_mapped _ _ _ _ Md Visit))Fn Look)as Shape;subst body.
assert(Rd:eval call Y9w=Some(ValWord msg)).
{ apply(Ye4 call frame 112 msg Active(Ycn call frame 112 Mc Rec ltac:(lia)eq_refl)).
exact(proj1(proj2(proj2(proj2 Live)))). }
assert(Rc:YsN call msg bs).
{ destruct Recipient as(ptr&L&H&A&B);exists ptr;unfold Yl in*;rewrite(f_equal fst Same:memory call=memory after);auto. }
assert(Kind:exists raised ret,o=YdN raised ret).
{ destruct o as[[| | | |v|tag v|event]|];try contradiction;[exists false,v;reflexivity|cbn[Yah]in Flow;subst tag;exists true,v;reflexivity]. }
destruct Kind as(raised&ret& ->).
destruct(YitS call y raised ret bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns Mc(proj1 Live)Region Rd Rc Eval)as(written&second&upper&head&last&te&ben&auths&count&r&H&Base&Order&St&New&Sg&Fg&CountKeep&Site&Run&Good&Clock&End&Tv&Bv&A&Nn&Wr&Sf&Msg&Tenv&Benv&Auths&Count&I).
pose proof(authorization_cache_at_loop start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns call head written Mc Rec Region Site H Fg Live Sg)as DataHead.
assert(Full:Data frame head).
{ split;[exact DataHead|].
destruct Fg as(Names&Dom&Byte& (hp&h&P&Q&Le) &Keep).
pose proof(eq_trans(eq_sym H)P)as E;injection E as<-.
refine(fee_links_outside_message call head bs tx log msg fence first written h owns(proj1(proj1(proj1 Live)))Region H Q Le _ _ Dom Byte _ LogBefore CountKeep Fee Untouched).
- apply Names;cbn;tauto.
- apply Names;cbn;tauto.
- intros;apply Keep;now left. }
pose proof(Loop call tab written second upper head last te ben auths count r Global Same(ex_intro _ depth(conj To(conj Eq Inside)))Active Target Slot Non H Base Order St New Full Fg Site Run Good ltac:(lia)Tv Bv A Nn Wr Sf Msg Tenv Benv Auths Count I)as Final.
refine(depth_journal_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns LogBefore last y Rec Region(YI _ head _ _ Run(path_mapped _ _ _ _ Mc Site)) (f_equal(@globals _ _)End) (f_equal(@memaddrs _ _)End)(f_equal(@be _ _)End)_ Final).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal(@memory _ _)End:memory y=memory last)).
Qed.
End Tail.
End Qcjg.
Module Qcjh.
Import QcjR Qab.
Import lemmas.
Import QEO QWk QL9 QRs QaE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qca Qrj QcF Qao Qbj QaG QaU QQ QaH Qdg QfG QyC Qlh Qaq QJ Qaj Qj5 Qfv QaQ QN QG Qae Qba.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcam Qcas QGy Qyc QwE.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Depth.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Hypothesis Bound:w2n log+YP<=w2n tx.
Local Abbreviation J:=(depth_journal start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation D:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Lemma same_journal(s t:S):Y7 s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->YeG tx log s ->Yp5 s tx fence ->YeG tx log t/\Yp5 t tx fence.
Proof.
intros Gr Region Eq Dom Byte Fee St.
pose proof Gr as(hp&old&fresh&warm&Ptr&_).
pose proof(f_equal snd Eq:globals t=globals s)as Gl.
assert(Top:Yn t hp)by(unfold Yn;now rewrite Gl).
refine(fee_links_outside_message s t bs tx log msg fence first hp hp owns Gr Region Ptr Top(N.le_refl _)ltac:(now rewrite Gl)ltac:(now rewrite Gl)Dom Byte _ Bound ltac:(now rewrite Gl)Fee St).
intros;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Theorem depth_replay(after depth finish handler:S)v:Y7 after bs tx msg fence first owns ->YeG tx log after ->Yp5 after tx fence ->reached YaA after Ya1 depth ->Yx depth=Yx after ->mapped depth ->YF depth ev ->YH ev ->Yd9 ev ->D depth ->owns fence(w2n first-w2n fence) ->evaluate(Ya1,depth)=(YdN true v,finish) ->lower<=clock finish ->Yj handler=Yj finish -> (forall site f args x body ls rt o y,YEu f=true ->YN site f args ->reached Ya1 depth site x ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yah o ->lower<=clock y ->J call ->J y) ->YeG tx log handler/\Yp5 handler tx fence.
Proof.
intros Gr Fee St Hit Eq M Active Rec Cells Data Own Run Cut Same Calls.
pose proof(same_journal after depth Gr Own Eq(YbJ _ _ _ _ Hit) (Qbj.reached_byte_order _ _ _ _ Hit)Fee St)as Seed.
destruct(depth_journal_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses Bound depth finish _ M Active Rec Cells(conj Data Seed)Own Run ltac:(simpl;auto)Cut Calls)as(F&Links&Stored).
refine(same_journal finish handler(proj1(proj1(proj1 F)))Own _ _ _ Links Stored).
- exact(f_equal Yx Same).
- exact(f_equal memaddrs Same).
- exact(f_equal be Same).
Qed.
End Depth.
End Qcjh.
Module Qcji.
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
Import QZ QQ1 Qaa QaE Qw8 Qng QT4 QN Qat Qau QaT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QL9 Qbs QaQ QyO QWO.
Lemma Yitc {F}(e site:state 64 F)bs tx log msg fence first hp top owns:Y7 e bs tx msg fence first owns ->table_heap_frame e site hp top ->w2n log+YP<=w2n tx ->FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->YeG tx log e ->YeG tx log site.
Proof.
intros Group[H Last Al[Grow _]Bs Ts D B Keep]Below Key(Links&OldJournal).
pose proof Group as(h&_&_&_&Ptr&_&_&BT&TF&FM&MF&FH&_).
pose proof(YmI e h hp Ptr H)as Eq;subst h.
split.
- refine(Yf1j e site bs tx msg fence first hp top owns hp 0 Group H Last Grow ltac:(lia) (or_intror eq_refl)Bs Ts D B _ Links).
intros x Bound _;exact(Keep x Bound).
- destruct OldJournal as(Old&n&Count&Room&Targets).
assert(Next:FLOOKUP(globals site)journal_key=Some(ValWord n))by now rewrite Key.
assert(Cells:forall off,off+8<=72 ->Yl site tx off=Yl e tx off).
{ intros off Fit;unfold Yl;apply Keep;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->Yl site(YhD log i)off=Yl e(YhD log i)off).
{ intros i off Lt Fit.
destruct(Yy7 log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(A&Z).
unfold Yl;apply Keep;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
split.
+refine(YeXg e site tx log hp n top n H Count(N.le_refl _)Old Last Grow Next D B _ Cells _).
*intros off r I S T b len x Seg In.
destruct(YC9 e hp r b len T Seg)as(L&_&Upper).
unfold YC in In;apply Keep;lia.
*intros i off Lt Fit;apply Record;lia.
+exists n;refine(conj Next(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tab&key&val&Cell&K&V&off&I&Dom&Slot).
exists tab,key,val;rewrite !Record by lia.
refine(conj Cell(conj K(conj V _)));exists off;split;[exact I|split;[now rewrite D|]].
rewrite Cells;[exact Slot|destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End Qcji.
Module Qcjj.
Import QfJ QVU.
Import panLang.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qaa Qab QN Qat Qau Qae.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yi.
Import QcD.
Import QoA Qa2 QU ProtectedGlobal QQ QZ.
Import pan_commonProps.
Import list.
Import Qcaj QJ Qab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qavs QadY QadX Qdg QaG Qao Qa2 ProtectedGlobal QU QaD QQ QN QT QJ Qab.
Open Scope N_scope.
Local Opaque evaluate.
Import Qyc QcHO Qas QT Qdv QzJ QQ QJ QcWW QcB QN Qat Qae Qak Qco.
Open Scope N_scope.
Import alignment.
Import Qui.
Import Qcd0 QaA QX6.
Local Example restore_keeps_ev:call_global_check(strlit "ev")(preserves_key(strlit "ev")9)(Yh guestFn_state_restore)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem replay_handler_cache(start h t:S)child msg bank rv bs pl rows n bo arr tx log buf address fence first floor packet:mapped h ->YH child ->YF h child ->Ya h(strlit "msg")msg ->Ya h(strlit "prep_reservoir")bank ->Yaw h ->YbX bs tx log bo arr floor ->Yke h bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx) ->cache_journal_clear h bs arr tx log ->evaluate(YkP,h)=(Some(panSem.Return rv),t) ->process_cache_exit start h bs arr tx msg fence first packet ->process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros Mh Fr Ev Msg Bank Links Bounds(prior&Live&Floor)Clear Eval Init.
destruct(YdCb h t _ Eval)as(err&Err).
destruct(YdCa h t _ Eval)as(_&EndRun);rewrite(proj2 cleanup_order)in EndRun.
destruct(YaE journal_call YyD h t _ eq_refl EndRun)as(u&Call&Rest).
pose proof(YI _ _ _ _ Call Mh)as Mu.
assert(Both:process_cache_exit start u bs arr tx msg fence first packet/\YF u child/\locals u=locals h).
{ destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&b&ls&rt&value&z&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(Yh guestFn_state_restore,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mh)Fn Look)as ->.
set(en:=set_locals ls(dec_clock h))in*.
split.
- apply(process_exit_frame start z(set_locals(locals h)z)bs arr tx msg fence first packet eq_refl).
refine(restore_process_cache start en z bs pl rows n bo arr tx log buf address msg fence first floor packet value prior Mh(Ycc h en eq_refl Links)Bounds(YKk h en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live)Floor _ Body _).
{ intros world item Cache Place b len Seg Up Late count i hp r N Lt Slot H Ready No.
exact(Clear world item(Yp3 en h world item Cache eq_refl eq_refl eq_refl)Place b len Seg Up Late count i hp r N Lt Slot H(YyR en h hp r eq_refl Ready)No). }
exact(process_exit_frame start h en _ _ _ _ _ _ _ eq_refl Init).
- split;[|reflexivity].
change(YF z child);unfold YF.
rewrite(YbN(strlit "ev")_(YbK(strlit "ev")9)_ restore_keeps_ev en z _(proj1 Mh)Body).
exact Ev. }
destruct Both as((world&item&owns&bytes&Region&MsgGap&Owned&End&Work&Place& (hp&Ptr&A&Cap&Low&Ready) &Gap&Apart&Tables) &Evu&Names).
assert(Keys:forall k,List.In k(map strlit["ws";"heap_ptr";"bs";"ts"]) ->FLOOKUP(globals t)k=FLOOKUP(globals u)k).
{ intros k I;pose proof handler_cache_keys_ok as Check;rewrite forallb_forall in Check.
exact(YbN k _(YbK k 4)YyD(Check k I)u t _(proj1 Mu)Rest). }
assert(Words:forall a,w2n a<scratchStart ->a<>(msg+n2w 48)%w ->memory t a=memory u a).
{ intros a Lo Ne;refine(YeEn u t child msg bank err rv a Mu Fr Evu _ _ _ Lo Ne Rest);unfold Ya;rewrite Names;assumption. }
pose proof Tables as(top&_&_&_&H&_&_&BT&TF&FM&MF&FH&_).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
assert(Top:Yn t hp)by(unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
assert(Keep:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory t a=memory u a).
{ intros a Bound;apply Words;change(w2n hp<=scratchStart)in Cap;lia. }
assert(Early:forall a,w2n a+8<=w2n bs ->memory t a=memory u a).
{ intros a Limit;apply Keep;[lia|intros ->;rewrite Yo in Limit by(pose proof(w2n_lt hp);lia);lia]. }
exists world,item,owns,bytes.
do 5(split;[assumption|]).
pose proof Ready as(_& (_&Slot) &_&Room&_).
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Limit&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
split.
- exists lo,hi;split;[exact Min|].
apply(YrK u t world bs lo hi(Yq item)Forest Eq Room).
intros a L R;apply Early;lia.
- split.
+exists hp;refine(conj Top(conj A(conj Cap(conj Low _)))).
refine(YiZ u t hp hp world item Ready(N.le_refl _) (Keys _(or_introl eq_refl))Dom Byte _).
intros b len a Reg Cell;pose proof(YlI u hp world item Low Ready b len Reg)as Fit.
unfold YC in Cell;destruct Reg as[(-> & ->)|Seg];[apply Early;lia|].
apply Keep;[lia|intros ->;rewrite Yo in Cell by(pose proof(w2n_lt hp);lia)].
specialize(MsgGap b len Seg);unfold YU in MsgGap;lia.
+split;[exact Gap|split;[exact Apart|]].
refine(YhpR u t bs tx msg fence first owns hp hp 48 ltac:(lia)ltac:(lia)ltac:(lia)Tables Region Ptr Top A(conj(N.le_refl _)Cap)_ Dom Byte Keep).
intros k[-> | ->];apply Keys;cbn;tauto.
Qed.
End Qcjj.
Module Qcjk.
Import Qdl Qaj.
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
Import Qas QT QcF QiS Qao Qje QJ Qab Qcan QcB Qj5 QcHI QN Qae Qbs.
Open Scope N_scope.
Local Abbreviation move:=(Yh guestFn_move_ether).
Import Parameters.
Import QwE Qcar Qab.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.
Import QGy QHq Qae.
Import alignment.
Import lemmas.
Import QcDc Q7O QcDb QbIi.
Lemma Yitd(s en after:S)bs tx msg fence first packet stop h owns:YaW s bs tx msg fence first owns ->Yeia s bs tx fence ->table_heap_frame s en packet stop ->table_heap_frame en after h h ->Yc7 after tx.
Proof.
intros(p&_&_&_&H&_&_&_&Tx&Fm&Mf&Fp&_)Cold[Ptr Top _[Mono _]_ _ Dom Byte Keep] [Ph Th _ _ _ _ D B K].
pose proof(eq_trans(eq_sym H)Ptr)as EPtr;injection EPtr as<-.
pose proof(eq_trans(eq_sym Top)Ph)as EPh;injection EPh as<-.
pose proof(YhiI s bs tx fence p Cold H ltac:(lia))as R.
pose proof(YGw s en tx p stop R H Top Mono Dom Byte ltac:(lia)Keep)as Mid.
exact(YGw en after tx stop stop Mid Top Th(N.le_refl _)D B ltac:(lia)K).
Qed.
Lemma Yite(after call head:S)tx written:Yc7 after tx ->Yx call=Yx after ->memaddrs call=memaddrs after ->be call=be after ->Yn call written ->w2n tx+72<=w2n written ->YTC call head written ->Yc7 head tx.
Proof.
intros Rd Eq D B H Fit(_&Dh&Bh& (hp&top&Hp&Ht&Le) &Keep).
pose proof(eq_trans(eq_sym H)Hp)as EHp;injection EHp as<-.
assert(Ha:Yn after written)by(unfold Yn;rewrite<-(f_equal snd Eq:globals call=globals after);exact H).
assert(R:Yc7 call tx).
{ refine(YGw after call tx written written Rd Ha H(N.le_refl _)D B Fit _).
intros a _;rewrite(f_equal fst Eq:memory call=memory after);reflexivity. }
exact(YGw call head tx written top R H Ht Le Dh Bh Fit(fun a Bound=>Keep a(or_introl Bound))).
Qed.
End Qcjk.
Module Qcjl.
Import Qfg Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT Qit Qab QJ Qae Qad.
Open Scope N_scope.
Import Qa8 QaQ QaT.
Import QcB QbOU QcZf Qas Qv8.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qau QcD Qra Qyc QoA Qhc QRm Qct.
Import Parameters.
Import QcdQ QcDL Qb3 Qkf.
Definition cache_below(s:S)cut:=forall world item,Yaz s world item ->Yb0 s cut world item.
Lemma cache_below_seed(s:S)cut:Yn s cut ->cache_below s cut.
Proof.
intros H w i(h&Ptr&_&_&_&Ready).
pose proof(Ydf s cut h H Ptr)as ->;exact Ready.
Qed.
Lemma packet_lookup(start s t:S)hp top cut bs pl rows n bo arr tx log buf msg fence first packet(other:word 64->N->Prop):Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->w2n bs<=w2n cut ->w2n cut<=w2n hp -> (forall a,w2n a+8<=w2n cut ->memory t a=memory s a) ->YikC s t bs tx msg other ->cache_below s cut ->Y7 s bs tx msg fence first other ->Yn0 s bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start s bs arr tx msg fence first packet ->cache_below t cut/\Yn0 t bs pl rows n bo arr tx log buf msg fence first/\ process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros H Top Al Grow Dom Byte BG TG W Bound Span Mem Read Below More(world&item&Gaps&Place&Live&Journal&Group) (u&q&owns&bytes&Region&MsgGap&Owned&End&Work&Placed&L&Gap&Apart&Tables).
destruct(live_cache_unique s world item u q Live L)as(-> & ->).
pose proof(Below world item Live)as Old.
pose proof(Yz7 s t cut cut world item Old(N.le_refl _)Dom Byte W(fun a _=>Mem a))as NewCut.
assert(New:Yaz t world item).
{ pose proof Live as(_&_&_&_&Low&_).
exists top;exact(conj Top(conj Al(conj(proj2 Grow)(conj Low(Yz7 s t cut top world item Old ltac:(lia)Dom Byte W(fun a _=>Mem a)))))). }
assert(P:Ych t world bs).
{ destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Limit&_).
destruct Old as(_& (_&Slot) &Size&Room&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
exists lo,hi;split;[exact Min|].
apply(YrK s t world bs lo hi(Yq item)Forest Eq Room).
intros;apply Mem;lia. }
assert(Frame:forall X,Y7 s bs tx msg fence first X ->Y7 t bs tx msg fence first X).
{ intros X RT.
pose proof(YiT s bs tx msg fence first other X More RT)as Both.
pose proof(Yhi0 s t bs tx msg fence first other _ hp top Both(fun _ _ O=>or_introl O)H Read Top Al Grow BG TG Dom Byte)as Next.
exact(Yd3 t bs tx msg fence first _ X(fun _ _ O=>or_intror O)Next). }
split.
- intros w i Actual;destruct(live_cache_unique t world item w i New Actual)as(-> & ->);exact NewCut.
- split.
+exists world,item;exact(conj Gaps(conj P(conj New(conj Journal(Frame _ Group))))).
+exists world,item,owns,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Owned(conj End(conj Work(conj P(conj New(conj Gap(conj Apart(Frame _ Tables)))))))).
Qed.
End Qcjl.
Module Qcjm.
Import QcA Qfg Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT Qaa Qit Qab QJ.
Open Scope N_scope.
Import Qa8 Qcy QaT.
Import QcB QbOU QcZf Qas Qv8.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qau QcD Qyc Qhc.
Import Parameters.
Import QcdQ QcDL.
Import Qcjl Qcas.
  Lemma Yitf(s t:S)cut world item:cache_below s cut ->Yaz s world item ->Yaz t world item ->cache_below t cut.
Proof.
intros Low Old New w i Actual.
destruct(live_cache_unique t world item w i New Actual)as(-> & ->).
destruct(Low world item Old)as(_&_&_&_&_&_&_&_&_&_&_&Limit&_).
destruct New as(_&_&_&_&_&W&Slot&B&Room&Base&Width&Stride&Min&K&N&O&_&Body).
exact(conj W(conj Slot(conj B(conj Room(conj Base(conj Width(conj Stride(conj Min(conj K(conj N(conj O(conj Limit Body)))))))))))).
Qed.
Lemma Yitg(s t:S)cut world item bs:cache_below s cut ->Yaz s world item ->Ych s world bs ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") -> (forall a,w2n world<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) ->cache_below t cut.
Proof.
intros Low Old(_&_&_&tab&_&_&_&_&Eq&Span&_)G Keep w i New.
pose proof Old as(h&_&_&_&_&Key& (_&Field) &_&Room&Ready).
pose proof New as(top&_&_&_&_&Key' & (_&Field') &_&_&Ready').
rewrite G,Key in Key';injection Key' as<-.
unfold Yl in Field,Field';rewrite Eq in Field;injection Field as ->.
rewrite Keep in Field' by(rewrite Yo by(pose proof(w2n_lt bs);lia);lia).
rewrite Eq in Field';injection Field' as Addr.
assert(Word:forall j,j<=80 ->YPX t(Yq item)j=YPX s(Yq item)j).
{ intros j J;unfold YPX,Yl;rewrite Keep;[reflexivity| |];rewrite Yo by(pose proof(w2n_lt bs);lia);lia. }
assert(Id:i=item).
{ rewrite<-(Yrq t top i(YaQ t top i Ready')),<-Addr.
rewrite<-(Yrq s h item(YaQ s h item Ready))at 2.
unfold YC5;repeat rewrite Word by lia;reflexivity. }
subst i;exact(Yitf s t cut world item Low Old New world item New).
Qed.
End Qcjm.
Module Qcjn.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT Qit QQ Qab QJ Qae.
Open Scope N_scope.
Import Qa8 QaT.
Import QcB QbOU QcZf Qas Qv8.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qau Qyc.
Import Parameters.
Import QcdQ QcDL.
Import Qcjl Qcas.
Import Qcjm Q5A Qj5 Qan Qgu Qd3 QbIi QxB Qoq Qav Qag QQ Qaj.
Definition auth_band(start:S) (bs a:word 64):=w2n a+8<=w2n bs/\w2n YG<=w2n a/\Yif start a/\Ybd start a.
Lemma auth_band_cases(start:S)bs pl bo frame msg tab a: (Yi6 pl bo a \/auth_band start bs a) \/YiR frame msg tab a -> (Yi6 pl bo a \/YiR frame msg tab a) \/auth_band start bs a.
Proof. tauto. Qed.
Local Example auth_ws:keeps_key(strlit "ws")Ynv YcA=true.
Proof. vm_compute;reflexivity. Qed.
Lemma authorization_cache_bound(start after call head u:S)q ls bs arr tx msg fence first packet written:mapped call ->Yx call=Yx after ->Yn call written ->YTC call head written ->w2n bs<=w2n written ->reached YcA call q u ->process_cache_exit start after bs arr tx msg fence first packet -> (forall a,auth_band start bs a ->memory(set_locals ls(dec_clock u))a=memory head a) ->cache_below(set_locals ls(dec_clock u))written.
Proof.
intros M Eq H(_&_&_&_&Words)Bound Path(world&item&owner&bytes&_&_&_&_&Work&Place&Live&_)Keep.
assert(G:globals call=globals after)by exact(f_equal snd Eq).
assert(Ptr:Yn after written)by(unfold Yn in*;now rewrite<-G).
refine(Yitg after _ written world item bs(cache_below_seed _ _ Ptr)Live Place _ _).
- change(FLOOKUP(globals u)(strlit "ws")=FLOOKUP(globals after)(strlit "ws")).
rewrite(proj2(Yai _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 M)auth_ws Path)),G;reflexivity.
- intros a Lo Hi;rewrite Keep.
+rewrite Words by(left;lia);now rewrite(f_equal fst Eq:memory call=memory after).
+destruct Work as(Front&_& (digits&Hp&Early) &nib&Nib&NibEarly).
split;[exact Hi|split;[lia|split]].
*intros d Hd;unfold Yn in Hp,Hd;rewrite Hp in Hd;injection Hd as<-;lia.
*intros k K;rewrite Nib in K;injection K as<-;lia.
Qed.
End Qcjn.
Module Qcjo.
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
Import QpM SiteTracker QTe.
Import QbKv QEO Qcas Qcam Qao.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QST QaQ QcD6.
Section LoopRegions.
Context(start head:S) (bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet packet_end:word 64)(msg fence first:word 64)(owns:word 64->N->Prop) (written second:word 64)(watch:word 64->Prop)(ev:word 64)(addresses Ex:word 64->N->Prop).
Local Abbreviation Data:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev addresses).
Local Abbreviation bytes:=(w2n packet_end-w2n packet).
Local Definition layout(s:S):=YlO written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s Ex.
Local Definition Inv(s:S):=layout s/\ (registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\YbI s msg) /\ YiY s written second/\forall a,watch a ->memory s a=memory head a.
  Definition reserved_loop_live u:=Inv u/\Data u.
Theorem reserve_loop(s:S)fresh:reserved_loop_live s ->Y7 s bs tx msg fence first fresh -> (YlO written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first fresh s Ex/\ (registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first fresh/\YbI s msg) /\ YiY s written second/\forall a,watch a ->memory s a=memory head a) /\ depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end fresh ev addresses s.
Proof.
intros(((hp&a0&b0&X&H&A&Cap&Pair&Bound&Pre&Cov&RC&Idx) & ((RT&Cat) &Sep) &Tb&Wt) &_&Rest)New.
split;[split;[|exact(conj(conj(conj New Cat)Sep)(conj Tb Wt))]|exact(conj(conj(conj New Cat)Sep)Rest)].
exists hp,a0,b0,X.
split;[exact H|split;[exact A|split;[exact Cap|split;[exact Pair|split;[exact Bound|split;[exact Pre|split]]]]]].
2:{ exact(conj(YhhZ s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns fresh X New RC)Idx). }
intros h' os' fs' ws' H' O' R' W' Group'.
destruct RT as(h&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&O&R&W&Group&_).
unfold Yn in Ptr,H';rewrite Ptr in H';injection H' as<-.
assert(Os:os=os').
{ apply(Ywq s h h bs _ os os' O O');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))). }
assert(Fs:fs=fs').
{ apply(Ywq s h h tx _ fs fs' R R');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))). }
assert(Ws:ws0=ws').
{ apply(Ywq s h h msg _ ws0 ws' W W');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_intror I)))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_intror I)))). }
subst os' fs' ws'.
exact(Cov h os fs ws0 Ptr O R W Group).
Qed.
Hypothesis owned:owns fence(w2n first-w2n fence).
Hypothesis ordered:w2n written+88<=w2n second.
Hypothesis rec:YH ev.
Hypothesis outside:forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a.
Lemma reserved_loop_same s t:mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->reserved_loop_live s ->reserved_loop_live t.
Proof.
intros M E D B(A&C);split.
- destruct A as(L&Gr&Pair&Words).
pose proof Pair as(h&a&b&Ptr&Al&Max&_).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
assert(Top:Yn t h)by(unfold Yn;rewrite Gl;exact Ptr).
split;[|split;[exact(Yzg s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns M Mem Gl D B owned Gr)|split]].
+refine(YRl written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s t h h Ex L(proj2 Gr)M Ptr Top Al(conj(N.le_refl _)Max)_ D B _);[intros k _;rewrite Gl;reflexivity|intros c _;rewrite Mem;reflexivity].
+exact(Yvs s t written second h h Pair Ptr Top Al ltac:(lia)D B(fun c _ _=>f_equal(fun m=>m c)Mem)ltac:(lia)).
+intros;rewrite Mem;auto.
- refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev addresses s t rec owned M(f_equal snd E)D B _ C).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal fst E:memory t=memory s)).
Qed.
Lemma reserve_forget s:reserved_loop_live s ->authorization_invariant head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch s/\Data s.
Proof.
intros((L&Rest) &Dat);exact(conj(conj(Yfor _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s Ex L)Rest)Dat).
Qed.
End LoopRegions.
End Qcjo.
Module Qcjp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdu QJ QT QcF QxB.
Import QpM SiteTracker.
Import Base.
Import words alignment.
Import lemmas.
Import QrD QeL SiteTracker QJ.
Import QaM QpM QlD QT Qab.
Import SourceSemantics Parameters.
Import QkC QcF.
Open Scope N_scope.
Import QcCw.
Definition Yith f:=YKw f&&negb(bool_decide(f=strlit "validate_authorization_checks")).
Lemma Yiti f:Yith f=true ->YKw f=true/\f<>strlit "validate_authorization_checks".
Proof.
unfold Yith;intros W;apply andb_prop in W as(A&N);split;[exact A|intros ->;discriminate N].
Qed.
End Qcjp.
Module Qcjq.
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
Import QlD Qad.
Import QpM SiteTracker QTe.
Import QbKv QEO Qcas Qcam Qao.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section loop.
Context(start head:S) (lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet packet_end:word 64)(msg fence first:word 64)(owns:word 64->N->Prop) (written second:word 64)(watch:word 64->Prop)(ev:word 64).
Local Abbreviation Data:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev owns).
Local Abbreviation bytes:=(w2n packet_end-w2n packet).
Local Definition layout(s:S):=YlO written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s(fun _ _=>False).
Local Abbreviation Inv:=(authorization_invariant head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch).
Definition cache_loop_live u:=Inv u/\Data u.
Hypothesis owned:owns fence(w2n first-w2n fence).
Hypothesis ordered:w2n written+88<=w2n second.
Hypothesis rec:YH ev.
Hypothesis outside:forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a.
Lemma loop_live_same s t:mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->cache_loop_live s ->cache_loop_live t.
Proof.
intros M E D B(A&C);split.
- exact(authorization_same_data head bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns written second watch owned ordered s t M E D B A).
- refine(depth_data_frame start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet packet_end owns ev owns s t rec owned M(f_equal snd E)D B _ C).
intros a _ _;exact(f_equal(fun m=>m a)(f_equal fst E:memory t=memory s)).
Qed.
End loop.
End Qcjq.
Module Qcjr.
Import Qcjn Qcjo.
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
Import Qas QcA Qau QbO Qa0 Qfw Qae QaT Qa8 QU QQ QN QT QJ QZ QaP QaQ Qit QdB QcB Qab QIq QHR.
Import panLang.
Import Q5S QE7 Qbs.
Import QNX QwE Qyc QbLe.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcal QcGr Qj5 Q7L.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QN QU QQ QJ QqP QaH Qfv Qj5 QcF QaQ Qae Qas QZ QcB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qau QaT QU Qae QcA.
Import QEO QGy Qcas Qa8 QSX Qa0 Qcjq QTe Qj5 Qao Qcau.
Import Q7O Qcat QrE QWO QbO.
Open Scope N_scope.
Theorem Yitj {F}(s t:state 64 F)bs tx msg fence first owns(in_block:option bool)row dst key value ret:Y7 s bs tx msg fence first owns ->List.In row(YBg in_block) -> (match in_block with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->Yl s(YLR in_block bs tx msg)(record_offset row)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yc7 s tx ->(forall off,off=16 \/off=48 ->Yl t tx off=Yl s tx off) ->Yc7 t tx.
Proof.
intros RT Rin Nrow Slot M T Kk V Run(hq&Hq&Rd)SlotK.
pose proof RT as(h1&os&fs&ws&Ptr&Al1&Cap1&_).
pose proof(QWO.YmI _ hq h1 Hq Ptr)as E0;subst hq.
destruct(YpX _ t h1 ret M Ptr Al1 Cap1 Run)as(_& (top&Ht&At&Span)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
exists top;split;[exact Ht|].
intros off Hoff.
destruct(Rd off Hoff)as(kept&Sk&Ready).
destruct(YhiG off Hoff)as(spec&Tin&Eoff).
destruct(List.In_nth_error tx_rows spec Tin)as(j&Nj).
assert(Neq:match in_block with Some false=>row<>spec|_=>True end).
{ destruct in_block as[[]|];try exact I.
intros E;subst row;cbn in Nrow;lia. }
assert(Sp:Yl s tx(record_offset spec)=Word(Yq kept))by(rewrite Eoff;exact Sk).
exists kept;split.
- rewrite(SlotK off Hoff);exact Sk.
- apply(Ycla t h1 top kept);[|lia].
apply(ready_frame s t h1 h1 kept Ready(N.le_refl _)Dm Bm).
exact(YihP s t bs tx msg fence first owns in_block row dst key value ret spec j kept h1 RT Rin Nj Neq Slot Sp(YaQ s h1 kept Ready)M T Kk V Run).
Qed.
Lemma YCx {F}(s t:state 64 F)tx:Yc7 s tx ->memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->Yc7 t tx.
Proof.
intros(h&H&Rd0)Me Ge Dm Bm.
exists h;split;[unfold Yn;rewrite Ge;exact H|].
intros off Hoff;destruct(Rd0 off Hoff)as(r&Sl&Ry).
exists r;split;[unfold Yl;rewrite Me;exact Sl|].
exact(ready_frame s t h h r Ry(N.le_refl _)Dm Bm(fun b n c _ _=>f_equal(fun m=>m c)Me)).
Qed.
End Qcjr.
Module Qcjs.
Import QL9 QRs QWk Qcjh QaE Qng Qay Qcjr Q7O QcDb Qcf QbD QfZ QcZ Qcjo.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QPL QaU QJ QQ Qdu Qj5 QfQ Qr7 Qfr Qg8 Qad Qae Qaa Qac QN QT QWM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb3q Qbc Qaj Qab QSR Qaq QaV Qa2 ProtectedGlobal Qb46 QBg QdK Qb0j Qak.
Import QcX Qbn Qhx QCx.
Import Q0j QEO QcD4 Qcas Qcam QG Qao Qaa QcF QY.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example empty_ws:call_global_check(strlit "ws")(preserves_key(strlit "ws")5)(Yh guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Import Qcjq QHr QTe.
Definition loop_readers:=map strlit["warm_address";"validate_authorization_checks";"account_exists";"get_pre_state_account";"get_code"].
Local Example Ya55:forallb(phrase_tree_check Yuc account_leaf 9)loop_readers=true.
Proof. vm_compute;reflexivity. Qed.
Definition loop_rollback(bs tx log fence:word 64)(u:S):=w2n bs+80<=w2n(YD bs) /\w2n(YD bs)+64<=w2n log/\w2n log+YP<=w2n tx/\ YeG tx log u/\Yp5 u tx fence.
Local Example empty_count:call_global_check journal_key(preserves_key journal_key 5)(Yh guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Section Dispatch.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (head:S) (written second:word 64) (watch:word 64->Prop) (addresses Ex:word 64->N->Prop).
Local Abbreviation P:=(fun u=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex u/\Yc7 u tx).
Local Abbreviation Track:=(loop_rollback bs tx log fence).
Definition loop_read_sites(body:prog 64)(call:S):= (forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->YaZ o ->lower<=clock t ->P u ->P t/\(Track u ->Track t)) /\ (forall q g xs u p loc sh o t,Yeoz q g ->g<>strlit "acct_empty" ->reached body call q u ->YN q g xs ->QJ.entry_call u g xs p loc sh ->let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yah o ->lower<=clock t ->P sub ->P t/\(Track sub ->Track t)).
Local Definition reader_plan(b:prog 64):=Ye8(fun q=>Yuc q||Yme q) (phrase_tree_check Yuc account_leaf 8)b.
Lemma getter_plan:reader_plan(Yh guestFn_get_account)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem loop_read_body input ctxt s0 k(call z:S)body r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->mapped call ->reader_plan body=true ->w2n written+88<=w2n second -> (forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a) ->evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->reached QG.entry_call start body call ->YH ev ->owns fence(w2n first-w2n fence) ->P call ->loop_read_sites body call ->P z/\(Track call ->Track z).
Proof.
intros D Init M Pass Order Outside Eval Flow Cut Root Rec Region Initial(Witness&Calls).
set(Live:=fun s=>P s/\(Track call ->Track s)).
assert(Same:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Live s ->Live t).
{ intros s t Ms E Dm Bm((Init0&Rows0) &Trk);split.
2:{ intros First;destruct(Trk First)as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first owns L s t(proj1(proj1(proj1(proj2 Init0))))Region E Dm Bm Fee St). }
split;[|exact(YCx s t tx Rows0(f_equal fst E)(f_equal snd E)Dm Bm)].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second watch ev addresses Ex Region Order Rec s t Ms E Dm Bm Init0). }
assert(Atom:forall q u o v,Yuc q=true ->reached body call q u ->evaluate(q,u)=(o,v) ->YaZ o ->lower<=clock v ->Live u ->Live v).
{ intros a u o t A At Run Out Time Prior;apply orb_true_iff in A as[A|A].
+apply Y25 in A;subst a;destruct(Witness u o t At Run Out Time(proj1 Prior))as(Post&TrackW);exact(conj Post(fun I=>TrackW(proj2 Prior I))).
+destruct(Yenl a A)as[tab ->].
destruct(YSD tab u t o(proj1(path_mapped _ _ _ _(M:mapped call)At))Run Out)as(b&ll&rs&v&fin&En&SetRun& ->).
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
refine(Same fin(set_locals(locals u)fin) (YI _ _ _ _ SetRun Mu)eq_refl eq_refl eq_refl _).
destruct(Calls(Ylm tab)(strlit "htab_set")(table_arguments tab)u b ll rs _ fin(or_intror(conj eq_refl(ex_intro _ tab eq_refl)))ltac:(discriminate)At(conj eq_refl eq_refl)En SetRun I Time(proj1(Same u(set_locals ll(dec_clock u))Mu eq_refl eq_refl eq_refl Prior)))as(Post&Transfer).
exact(conj Post(fun I=>Transfer(proj2(Same u(set_locals ll(dec_clock u))Mu eq_refl eq_refl eq_refl Prior)I))).
}
assert(Terminal:forall q g xs u child ll sh o t,account_leaf g=true ->reached body call q u ->YN q g xs ->QJ.entry_call u g xs child ll sh ->let sub:=set_locals ll(dec_clock u)in evaluate(child,sub)=(o,t) ->Yah o ->lower<=clock t ->Live sub ->Live t).
{ intros q g xs u p loc sh o t Good At H En sub Run Out Time Prior.
destruct(decide(g=strlit "acct_empty"))as[->|Other];[|destruct(Calls q g xs u p loc sh o t(or_introl Good)Other At H En Run Out Time(proj1 Prior))as(Post&Continue);exact(conj Post(fun I=>Continue(proj2 Prior I)))].
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
pose proof(reached_trans _ _ _ _ _ _ Root(YbD body call q u _ xs p loc sh At H En))as Reach.
destruct Prior as(Prior&Track0).
destruct Prior as(((Lay&_&Pair&Words) & (Gr&Ix) & (Cold&Cache) &Fields) &Rows0).
destruct(YcN u t(strlit "acct_empty")xs p loc sh o(proj1 Mu)ltac:(vm_compute;reflexivity)En Run Out)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "acct_empty")=Some([],(Yh guestFn_acct_empty,One)))by(vm_compute;reflexivity).
destruct En as(vs&Args&Look&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look)as ->.
pose proof(proj1 Gr)as(h&old&fresh&warm&Ptr&Al&Max&_).
destruct(Y3t(w2n h)sub t _ Mu(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Run I)as(top&Top&Grow).
destruct(Y3s sub t _ Mu(ex_intro _ h(conj Ptr Al))Run I)as(h1&Hp&Align).
rewrite Top in Hp;injection Hp as<-.
pose proof(YYf sub t h v Mu Ptr Max Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
assert(Keys:forall name,List.In name dispatch_names ->FLOOKUP(globals t)name=FLOOKUP(globals sub)name).
{ intros name K;pose proof empty_account_keys as Check;rewrite List.forallb_forall in Check.
exact(YbN name _(YbK name 5) (Yh guestFn_acct_empty) (Check name K)sub t _(proj1 Mu)Run). }
split.
2:{ intros First;destruct(Track0 First)as(BsKey&KeyLog&Before&Fee&St).
refine(conj BsKey(conj KeyLog(conj Before _))).
refine(fee_links_outside_message sub t bs tx log msg fence first h top owns(proj1 Gr)Region Ptr Top(proj1 Grow)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Before _ Fee St).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- exact(YbN _ _(YbK _ 5)_ empty_count sub t _(proj1 Mu)Run). }
assert(Next:registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbI t msg).
{ exact(YHA sub t bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns h top Mu Gr Ix Region Ptr Top Align Grow Keys Dom B(fun a Bound _=>Keep a ltac:(lia))). }
split.
2:{ pose proof(proj1 Gr)as(h0&_&_&_&H0&_&_&_&Tx&Fm&Mf&End&_).
unfold Yn in H0;rewrite Ptr in H0;injection H0 as<-.
exact(YGw sub t tx h top Rows0 Ptr Top(proj1 Grow)Dom B ltac:(lia) (fun a Fit=>Keep a ltac:(lia))). }
split;[|split;[exact Next|]].
+split;[|split;[exact Next|split]].
*exact(YRl written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns sub t h top _ Lay Ix Mu Ptr Top Align Grow Keys Dom B(fun c Fit=>Keep c ltac:(lia))).
*exact(Yvs sub t written second h top Pair Ptr Top Align Grow Dom B(fun c _ Fit=>Keep c ltac:(lia))ltac:(lia)).
*pose proof(Yvh sub written second h Pair Ptr)as Floor.
intros a Hit;rewrite<- (Words a Hit).
destruct(Outside _ Hit)as[Low|High];[apply Keep;lia|].
rewrite Init in Reach;exact(YT3 input ctxt s0 k sub t a v D Reach High Run).
+split.
*refine(packet_cache_message_write start sub t h top bs pl rows n bo arr tx log buf msg fence first packet 48 Ptr Top Align Grow ltac:(lia)ltac:(lia)ltac:(lia)_ _ Dom B(fun a Bound _=>Keep a ltac:(lia))Cold Cache).
-- exact(YbN _ _(YbK _ 5)_ empty_ws sub t _(proj1 Mu)Run).
-- intros name[-> | ->];apply Keys;cbn;tauto.
*refine(YvX sub t bs tx msg fence first addresses h top 48 ev owns(proj1 Gr)Region Ptr Top(proj1 Grow)ltac:(lia)ltac:(lia)ltac:(lia)Dom B _(fun a Bound _=>Keep a ltac:(lia))_ Fields).
-- apply Keys;cbn;tauto.
-- rewrite Init in Reach.
refine(YT3 input ctxt s0 k sub t(ev+n2w 112)%w v D Reach _ Run).
destruct Rec as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
}
assert(Plan:Yej body call Live body).
{ refine(Y1X body call Live(fun q=>Yuc q||Yme q) (phrase_tree_check Yuc account_leaf 8)body M Same _ _ Pass).
- intros a Good s o t V Old Run Out;apply orb_true_iff in Good as[Test|Good].
{ pose proof(YaP _ _ _ _ V)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(Atom a s o t Test V Run Out ltac:(lia)Old). }
pose proof(path_mapped body call _ _ M V)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&B&_).
exact(Same s t Ms(YdD no_reads YhH a Good s t o(proj1 Ms)Run)Domain B Old).
- intros a name argv Good H s nested loc sh0 o t V Old En Run Out.
set(entry:=set_locals loc(dec_clock s))in*;pose proof(YbD body call a s name argv nested loc sh0 V H En)as Vis;fold entry in Vis.
pose proof(YaP _ _ _ _ Vis)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(YeoY body call Live lower Yuc account_leaf M Same Atom Terminal 8 _ _ _ _ _ _ _ _ _ Good V H En Run Out ltac:(lia) (Same s entry(path_mapped body call _ _ M V)eq_refl eq_refl eq_refl Old)). }
apply(Plan call r z(reached_root _ _)(conj Initial(fun I=>I))Eval);destruct r;exact Flow||contradiction.
Qed.
Theorem loop_read_calls input ctxt s0 k(x z:S)site f args body ls rt r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->mapped x ->List.In f loop_readers ->w2n written+88<=w2n second -> (forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a) ->YN site f args ->QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->lower<=clock z ->reached QG.entry_call start body call ->YH ev ->owns fence(w2n first-w2n fence) ->P call ->loop_read_sites body call ->P z/\(Track call ->Track z).
Proof.
intros D Init M W Order Outside Here Enter call Eval Flow Cut Root Rec Region Initial(Witness&Calls).
refine(loop_read_body input ctxt s0 k call z body r D Init M _ Order Outside Eval Flow Cut Root Rec Region Initial(conj Witness Calls)).
rewrite(Qcf.entry_body _ _ _ _ _ _(proj1 M)Enter).
unfold loop_readers in W;cbn[map List.In]in W;repeat destruct W as[<-|W];try contradiction;vm_compute;reflexivity.
Qed.
End Dispatch.
End Qcjs.
Module Qcjt.
Import Qah QQ Qad QcF Qao QN QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaw Qag QQ QG Qaf QJ Qaq Qac Qae QaU QbN0 QaS Qan QbA QbK6 Q7G QxB Qcf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qeq QlG QAL Qoq Qav Qgu Qcjq QEO Qcak Qyc QGy.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition Yitk(p:prog 64):=match p with|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "recover_authority") |_=>false end.
Local Example observe_recovery:Ydsf Yitk=true.
Proof. vm_compute;reflexivity. Qed.
Local Example recovery_ws:keeps_key(strlit "ws")Ynv Yk9=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yitl input ctxt s0 k(x t:S)site args b ls rt o hp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start site x ->YN site(strlit "recover_authority")args ->QJ.entry_call x(strlit "recover_authority")args b ls rt ->let entry:=set_locals ls(dec_clock x)in evaluate(b,entry)=(o,t) ->Yah o ->Yn entry hp ->w2n hp<=w2n Yy -> (forall a,w2n YG<=w2n a ->Yif start a ->w2n a+8<=w2n hp ->memory t a=memory entry a) /\ (forall a,scratchStart<=w2n a ->memory t a=memory entry a) /\ FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals entry)(strlit "ws").
Proof.
intros D start G Here Enter entry Run Fin H Cap.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Mark:Yitk site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
destruct(Ydsh start x Yitk site M(Yac _ _ _ D) (YHh _ _ D)observe_recovery Mark G)as(digits&Hp&W&_).
pose proof(YJ _ _(proj1 M)_ _ G)as Cx.
pose proof(YbD _ _ _ _ _ _ _ _ _ G Here Enter)as Re.
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=Yk9)in Id;subst b.
split;[|split].
- intros a Sp Dig Hi.
assert(Al8:YaK(w2n a+8)(globals entry))by(exists hp;auto).
refine(Yfub start entry a digits M(Yac _ _ _ D)Re Al8 Sp(Dig _ Hp)_ o t Run ltac:(destruct o;[exact Fin|exact I])).
intros q u Path;rewrite(proj2(Yai _ _ workspace_table_checked _ _ _ _(proj1(path_mapped _ _ _ _ M Re)) (eq_refl:keeps_key Yib YLZ Yk9=true)Path));exact W.
- intros a High;exact(YhE Yk9 entry a Cx(YfmN input ctxt s0 k _ _ D Re High)(_,_)(reached_root _ _) (QbA.checked_callee _ _ _ _ _ _ Cx Enter)o t Run).
- exact(Yap _ _(proj1 decoder_keeps_ws) (_,entry)Cx recovery_ws _ _ Run).
Qed.
End Qcjt.
Module Qcju.
Import Qcjs Q3B Qa2 Qng QRs Qay Qcjr Qcjn Qau Qah QQ QcF Qao QN QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaw QQ QG Qaf QJ Qaq Qac QaU Qan Q7G QxB Qcf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qgu Qcjq QEO Qcak Qyc QGy.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcjt QbN2 QbJG QVs QaQ QHr QTe Qj5 Qa8.
Local Example recovery_count:call_global_check journal_key(preserves_key journal_key 8)Yk9=true.
Proof. vm_compute;reflexivity. Qed.
Theorem recovery_rollback input ctxt s0 k(x t:S)site args b ls rt o bs pl tx log msg fence first written second(owns:word 64->N->Prop) :evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start site x ->YN site(strlit "recover_authority")args ->QJ.entry_call x(strlit "recover_authority")args b ls rt ->let entry:=set_locals ls(dec_clock x)in evaluate(b,entry)=(o,t) ->Yah o ->owns(n2w 88)(w2n bs+80-88) ->owns(YD bs)64 ->Yif start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->Y7 entry bs tx msg fence first owns ->YiY entry written second ->loop_rollback bs tx log fence entry ->loop_rollback bs tx log fence t.
Proof.
intros D start G Here Enter entry Run Fin Pre KeyOwn Dig Sp Pl RT Tb(BSKey&KeyLog&LogTx&Fee&St).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YbD _ _ _ _ _ _ _ _ _ G Here Enter)as Re.
pose proof(path_mapped _ _ _ _ M Re)as Me.
pose proof Tb as(hp&a0&b0&H&Al&Cap&Grp).
destruct(Yitl input ctxt s0 k x t site args b ls rt o hp D G Here Enter Run Fin H Cap)as(Low&High&World).
pose proof(YJ _ _(proj1 M)_ _ G)as Cx.
pose proof(entry_body _ _ _ _ _ _ Cx Enter)as Id;change(b=Yk9)in Id;subst b.
assert(BaseE:base_addr entry=n2w sourceBase)by exact(eq_trans(YQU _ _ _ _ Re)(Yac _ _ _ D)).
pose proof(Yvh entry written second hp Tb H)as Bw.
assert(SrcHp:sourceBase<=w2n hp).
{ destruct(proj1 Grp(auth_row written a0)(or_introl eq_refl))as((L&_) &_).
change(Yq(auth_row written a0))with written in L;lia. }
destruct(YfjP entry t hp o(proj1 Me)BaseE H SrcHp Al Cap Run(Y1w o Fin))as(top&Ht&At&Sp1&Sp2).
pose proof(Yfue entry t o(proj1 Me)Run)as Names.
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|intros d Hd;pose proof(Dig _ Hd);lia|exact Hi]. }
refine(conj BSKey(conj KeyLog(conj LogTx _))).
refine(fee_links_scratch entry t bs tx log msg fence first hp top owns(YD bs) (w2n pl)ltac:(lia)BSKey KeyLog KeyOwn Pre RT H Ht Sp1(Names _(or_introl eq_refl)) (Names _(or_intror(or_introl eq_refl)))Dm Bm(fun a Lw Hi _=>Band a Lw Hi)LogTx(YbN _ _(YbK _ 8)_ recovery_count entry t _(proj1 Me)Run)Fee St).
Qed.
End Qcju.
Module Qcjv.
Import Qel QbKz Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDs Qau Qa8 Qat Qae Qa0 Qbh Qdi QbC QaT Qbl QZ QQ QJ Qab QU Qad QT QpS.
Open Scope N_scope.
Import QjQ Ql5 Qiy QdB Qb2 QFO.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QAq QaK QaC QJa Qln QeN Qe3 QIz QYG Qb48.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qcw Q6w QwM Qd6 QeN Qb48 QV3 Qg8 Qb3U QbKy Qkx.
  Theorem Yitm {F}(s t:state 64 F)hp dir parts records zones msg warm dst key value ret owns:YcW s hp dir parts records zones ->aligned 3 hp ->w2n hp<=w2n Yy ->List.Forall2(YaV s msg)message_access_rows warm ->Ydd s hp owns warm ->List.NoDup(map Yq warm) ->YBY s hp parts records zones msg ->owns msg 176 -> (forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->Yl s msg 152=Word dst -> (forall row,List.In row warm ->Yq row=dst ->YaD s hp row) ->Yca 20 owns key ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->exists top later,let more:=Yw6 parts hp top in w2n hp<=w2n top/\Yp1 hp parts records zones more records zones/\YcW t top dir more records zones/\ YBY t top more records zones msg/\List.Forall2(YaV t msg)message_access_rows later/\ Ydd t top owns later/\(forall b len a,owns b len ->YC b len a ->memory t a=memory s a) /\ (forall b len a,YeK s hp dir parts records zones b len ->YC b len a ->memory t a=memory s a).
Proof.
intros Dir A Max Bind Gr Unique Heat Msg Bounds Slot Strong(Fit&Query)M T K V Run.
pose proof(YeZ4 s hp parts records zones msg Heat warm Bind(fun r I=>proj1(proj1 Gr r I)))as Sep.
inversion Bind as[|spec item tail rest Fields Rest];subst.
destruct Fields as((_&S) &Bytes&_);change(Yl s msg 152=Word(Yq item))in S;change(Yau item=20)in Bytes;rewrite Slot in S;injection S as Addr.
assert(Ne:forall r,List.In r rest ->Yq item<>Yq r).
{ cbn[map]in Unique;apply List.NoDup_cons_iff in Unique as[NoDup RestUnique];intros r I E;apply NoDup;rewrite E;apply in_map;exact I. }
assert(Q:forall x,YcM key(Yau item)x ->exists b len,YnU owns rest b len/\YC b len x).
{ rewrite Bytes;intros x W;destruct(Query x W)as(b&len&O&Cell);exists b,len;exact(conj(or_introl O)Cell). }
destruct(Yep9 s t hp owns item rest key value dir parts records zones ret M ltac:(congruence)K V Q ltac:(congruence)Ne Bounds Dir A Max(Strong item(or_introl eq_refl)(eq_sym Addr))Gr Sep Run)as(top&arrays&Ptr&Al&Span&Final&Growth&New&Group&SepNew&ReadCells&Keep).
assert(WordFrame:forall b len a,owns b len ->YC b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(B:List.Forall2(YaV t msg)message_access_rows(YdP item arrays::rest)).
{ apply(YWq t msg _[]item rest arrays).
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(Bounds _ _ Msg);pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>WordFrame msg 176 a Msg))|exact Bind].
intros row[<-|[<-|[]]];vm_compute;discriminate. }
exists top,(YdP item arrays::rest);cbv zeta.
split;[lia|split;[exact Growth|split;[exact Final|split;[|exact(conj B(conj Group(conj WordFrame ReadCells)))]]]].
split;[exact(YZs hp _ _ _ _ _ _ _ _(proj1 Heat) (proj2(proj2(Bounds _ _ Msg)))Growth)|].
exists(YdP item arrays::rest);split;[exact B|intros r I;exact(conj(proj1(proj1 Group r I))(SepNew r I))].
Qed.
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
Import QDs Qau Qa8 Qat Qae Qa0 Qbh Qdi QbC QaT Qbl QZ QQ QJ Qab QU Qad QT QpS QjQ Ql5 Qiy QdB Qb2 QFO.
Import alignment.
Import QAq QaK QaC QJa Qln Qe3 QIz QYG Qcw Q6w QwM Qd6 QeN Qb48 QV3 Qg8 Qb3U QbKy Qkx QbKz QbL0 QbL1.
Import words alignment.
Import Qawa Qau Qa8 Qat Qel Ql5 QdB Qiy QD2 QFO QQ QT QJ QU Qae Qad Q0X QaK Qcw.
Import Parameters.
Import Qau QoL Qa8 Qat Qae QJ QZ Qad Qab QQ QT QU QaP.
Import QAq QaK QaC QIz Q8H Qcw Qd6 QYG QbL2 QbL3 QbL4 QRX Qln.
Open Scope N_scope.
  Theorem Yitn {F}(s t:state 64 F)(X:word 64->N->Prop)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first dst key value ret owns:YxB s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->YbI s msg ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Yl s msg 152=Word dst -> (forall h target,Yn s h ->Ybi s h target ->Yq target=dst ->YaD s h target) ->Yca 20 owns key ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) -> (YxB t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X/\YbI t msg) /\ forall b len a,owns b len ->YC b len a ->memory t a=memory s a.
Proof.
intros(RunTables&Catalog)Index Bo To Fence Slot Strong Query M T K V Run.
destruct(Yfp3 s t bs tx msg fence first dst key value ret owns Bo To Fence M RunTables Slot Strong Query T K V Run)as(Final&Frame).
split;[|exact Frame].
set(extra:=fun(top:word 64)parts records zones=>(YcL parts records zones packet bytes/\YBY t top parts records zones msg) /\ (forall b len,YeK t top dir parts records zones b len ->X b len)).
assert(After:YVS t bs pl rows n bo arr tx log buf cell dir floor packet bytes(fun h ps rs zs=>extra h ps rs zs/\YbI t msg)).
{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(YDj s t ret M Run(Yag false)ltac:(cbn;tauto))as Global.
refine(Yfp2 s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Catalog Dom Byte Global _).
intros hp parts records zones old fresh index Hp Name Ready Safe Apart Block Dir Regions Tx Group Sep((Packet&Heat) &Cov).
destruct(Yfp6 s hp bs tx msg fence first old fresh index owns RunTables Hp Fence Index Name Ready Block Tx(fun r I=>proj1(proj1 Group r I)))as(Bounds&warm&Bind&Unique&Gr).
set(ext:=Yfp5 owns msg old fresh index)in*.
destruct RunTables as(h&os&fs&ws&H&A&Max&_);unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
assert(Q:Yca 20 ext key).
{ split;[exact(proj1 Query)|intros a W;destruct(proj2 Query a W)as(b&len&O&C);exists b,len;split;[left;exact O|exact C]]. }
destruct(Yitm s t hp dir parts records zones msg warm dst key value ret ext Dir A Max Bind Gr Unique Heat(or_intror(or_introl(conj eq_refl eq_refl)))Bounds Slot(fun row I=>Strong hp row Hp(proj1(proj1 Gr row I)))Q M T K V Run)as(top&later&Grow&Step&EndDir&Heated&BoundRows&NewGroup&Keep&ReadCells).
exists top,(Yw6 parts hp top),records,zones;split;[exact Grow|split;[exact Step|split;[exact EndDir|split]]].
- intros b len a Fields C;apply(Keep b len a);[|exact C].
destruct Fields as[(-> & ->)|[(-> & ->)|(r& [->|I] &Piece)]].
+now left.
+now left.
+right;right;now left.
+right;right;right;exists r;auto.
- split;[split;[exact(conj(proj1(YeZ1 s t hp top dir parts records zones _ _ _ packet bytes Dir Packet Step EndDir))Heated)|]|].
{ intros b0 l0 Piece;apply Cov;exact(YwP s t hp top dir parts(Yw6 parts hp top)records zones Dir(fun b1 l1 P1 a1 C1=>ReadCells b1 l1 a1 P1 C1)b0 l0 Piece). }
refine(Yen3 t msg top index later _ _ BoundRows(fun r I=>proj1(proj1 NewGroup r I))_).
+now rewrite Global.
+destruct Ready as(L&W&Wide&Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(Yf8 s t hp top _ _ _(table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg;apply(Keep b len a);right;right;now left.
+intros b len Ix;split;[exact(proj1(Index hp index Hp Name Ready b len Ix))|].
intros r p bytes0 I Seg;exact(proj2(proj1 NewGroup r I)b len p bytes0(or_intror(or_intror(or_introl Ix)))Seg). }
destruct After as(h&ps&rs&zs&old&fresh&index&H&D&B&Tx&Group&Rdy&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Heated&IX) &Gap).
split;[split;[exact Final|]|exact IX].
exists h,ps,rs,zs,old,fresh,index;do 17(split;[assumption|]);exact(conj Heated Gap).
Qed.
End Qcjv.
Module Qcjw.
Import QcDe QlD QOE QDq.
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
Import Qas QcA Qau Qat Qfw Qae QaK QaC QaT Qa8 QU QQ QN QT QJ QZ QaP Qb2 Qbi QaQ Qit QdB QdQ QcB Qab QIq QHR QbU Qad.
Import panLang.
Import Q5S QE7 Qbs.
Import QNX Qkf QwE Qyc QbLe.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcal QcGr Qj5 Q7L.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QN QU QQ QJ QqP QaH Qfv Qj5 QcF Qkf QaQ Qfr Qg8 QaC Qat Qae QbU Qas QZ QcB Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qat Qau QaT QU Qae.
Import QEO QGy Qcas Qa8 Qad QSX Qcjq QbKv QTe Qj5 Qao Qcw Qcau Qfr Qg8 QcD6 QbLH QWO QsM QbLL Q8d Qkf QYG QdQ QcA Qbi Qlt QUi.
Open Scope N_scope.
Import Q8H Qcaw Qgm Qcjv QHr Qlt.
Theorem Yito {F}{Ex:word 64->N->Prop}(s t:state 64 F)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (packet endp msg fence first:word 64)(owns Kx:word 64->N->Prop) (dst key value:word 64)ret:mapped s ->YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns s Ex ->YbI s msg ->Y7 s bs tx msg fence first(fun b len=>owns b len \/Kx b len) -> (forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->owns b len) ->Yl s msg 152=Word dst ->Yl s dst 72=Word(n2w 0) ->w2n key+20<=dimword 64 -> (forall x,YcM key(20)x ->exists b len,Kx b len/\YC b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YlO written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns t Ex/\ (registered_scan_tables t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns/\YbI t msg) /\ Y7 t bs tx msg fence first(fun b len=>owns b len \/Kx b len) /\ (forall b len a,owns b len \/Kx b len ->YC b len a ->memory t a=memory s a) /\ (forall cell,w2n Yy<=w2n cell ->memory t cell=memory s cell) /\ Yl t dst 72=Word(n2w 0).
Proof.
intros M Lay Ix KR Sub Slot Free Fit QK T Kk V Run.
pose proof Lay as Lay0.
destruct Lay as(hp&a0&b0&X&H&Al&Cap&Group&Bound&Pre&Cov&RC&IxCov).
assert(GroupB:Yd6 s hp(YtM Ync written)[auth_row written a0;auth_row second b0]).
{ split;[|exact(proj2 Group)].
intros row I;destruct(proj1 Group row I)as(R&Apx);split;[exact R|].
intros b1 n1 c k(-> & ->)Sg;exact(Apx _ _ c k(or_introl Pre)Sg). }
pose proof(Yfpo s written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns _ Lay0 hp a0 b0 H GroupB)as PK.
set(K:=fun b len=>YnU owns[auth_row written a0;auth_row second b0]b len \/(owns b len \/Kx b len)).
assert(KK:Y7 s bs tx msg fence first K)by exact(Yrm s bs tx msg fence first _ _ PK KR).
assert(OwnsK:forall b len,owns b len ->K b len)by(intros b len O;left;left;exact O).
assert(BaseK:forall b len,Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet endp b len ->K b len)by(intros b len Bb;exact(OwnsK b len(Sub b len Bb))).
assert(QKK:forall x,YcM key(20)x ->exists b len,K b len/\YC b len x).
{ intros x W;destruct(QK x W)as(b&len&Kb&C);exists b,len;split;[right;right;exact Kb|exact C]. }
pose proof(YhhZ s bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns K X KK RC)as RCK.
assert(Bo:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(To:owns tx 72)by(apply Sub;left;left;right;auto).
assert(Fo:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
assert(Strong:forall h target,Yn s h ->Ybi s h target ->Yq target=dst ->YaD s h target).
{ intros h target P R E;apply(YihV s h target R);now rewrite E. }
destruct(Yitn s t X bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first dst key value ret K RCK Ix(OwnsK _ _ Bo)(OwnsK _ _ To)(OwnsK _ _ Fo)Slot Strong(conj Fit QKK)M T Kk V Run)as((RCt&Ixt) &FrK).
destruct(evaluate_invariants _ _ _ _ Run)as(Dm&_&Bm&_).
pose proof KK as(h1&os&fs&wl&Ptr&_&Lim&L1&L2&L3&L4&L5&Gbs&Gts&Bl&Tl&Wl&GK&ND&Bnd).
pose proof(YmI s h1 hp Ptr H)as E1;subst h1.
assert(G:Ydd s hp owns((os++fs)++wl)).
{ split;[|exact(proj2 GK)].
intros r I;destruct(proj1 GK r I)as(R&A);split;[exact R|intros b n0 c k O S;exact(A b n0 c k(OwnsK b n0 O)S)]. }
inversion Wl as[|spec item tail rest Fields Rest];subst wl.
destruct Fields as((_&SlotI) &Dw&_).
change(Yl s msg 152=Word(Yq item))in SlotI;change(Yau item=20)in Dw.
assert(Ai:Yq item=dst)by(rewrite Slot in SlotI;injection SlotI as E2;exact(eq_sym E2)).
assert(It:List.In item((os++fs)++item::rest))by(apply in_or_app;right;now left).
pose proof(proj1(proj1 GK item It))as Ri.
assert(Ti:Ya s(strlit "t")(Yq item))by(rewrite Ai;exact T).
assert(Keep:forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->Yav(fun c k=>c=base/\k=bytes)item ->YC base bytes cell ->memory t cell=memory s cell).
{ intros bq nq c0 L Bb Hb Ap Cc;exact(Yla s t hp item key value ret Ri H Cap M Ti Kk V Run bq nq c0 L Bb Hb(Yhha item bq nq Ap)Cc). }
assert(Q:forall x,YcM key(Yau item)x ->exists b len,YnU K((os++fs)++rest)b len/\YC b len x).
{ rewrite Dw;intros x W;destruct(QKK x W)as(b&len&O&Cell);exists b,len;exact(conj(or_introl O)Cell). }
destruct(YeGT s t hp K(os++fs)item rest key value ret M Ti Kk V ND Bnd Q ltac:(congruence)H Al Cap(Strong hp item H Ri Ai)GK Run)as(top&arrays&Ht&At& (Sp1&Sp2) &Origin&Rm&G2&_).
set(mv:=YdP item arrays)in*.
assert(Am:Yq mv=dst)by exact Ai.
pose proof(YaQ t top mv Rm)as Rmv.
assert(Fown:forall b len a,owns b len ->YC b len a ->memory t a=memory s a)by(intros b len a O C;exact(FrK b len a(OwnsK b len O)C)).
pose proof(YfpP s t bs tx msg fence first owns X hp os fs(item::rest)item mv top H Bl Tl Wl G Cov ltac:(lia)ltac:(lia)L3 L4 ltac:(lia)Bo To Fo Fown It Ht Rmv(eq_trans Am(eq_sym Ai))Keep)as CovT.
pose proof(proj2 RC)as(h0&parts&records&zones&old&fresh&index&HPcat&_&Block&Txw&Group2&_&_&Name&_&_&Ready&IxAp&_).
pose proof(YmI s h0 hp HPcat H)as E3;subst h0.
assert(Gz:FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false))by exact(YDj s t ret M Run(Yag false)(or_intror(or_intror(or_introl eq_refl)))).
destruct(YaQ s hp index Ready)as(Bi&Wi&Si&Rix).
destruct(YcI s hp _ _ _ _ Rix Bi Si(Yq index)88(or_introl(conj eq_refl eq_refl)))as(H88&_&Hh).
assert(Apx:Yav(fun c k=>c=Yq index/\k=88)item).
{ intros b1 n1 c k(-> & ->)Sg.
exact(proj2(Ix hp index H Name Ready(Yq index)88(or_introl(conj eq_refl eq_refl)))(item::rest)item c k Wl(or_introl eq_refl)Ri Sg). }
assert(Hd:YRf s t(Yq index)).
{ intros c Cc;exact(Keep(Yq index)88 c H88 ltac:(lia)Hh Apx Cc). }
pose proof(YfpQ s t hp top index mv X H Name Ready IxCov Gz Hd Ht)as IxCt.
assert(Gt:Yd6 t top(YtM Ync written)[auth_row written a0;auth_row second b0]).
{ apply(Yyc s t hp top _ _ GroupB Sp1 Dm Bm).
intros r bq nq a Ir Sg C.
destruct(YaQ s hp r(proj1(proj1 GroupB r Ir)))as(Br&Wr&Sr&Rr).
destruct(YcI s hp _ _ _ _ Rr Br Sr bq nq Sg)as(L88&L24&Lhp).
apply(Keep bq nq a L88 L24 Lhp);[|exact C].
intros b1 n1 c k(-> & ->)Sgi;exact(proj2(proj1 GK item It)bq nq c k(or_introl(or_intror(ex_intro _ r(conj Ir Sg))))Sgi). }
assert(I2:List.In mv((os++fs)++mv::rest))by(apply in_or_app;right;now left).
assert(PAm:forall row,List.In row[auth_row written a0;auth_row second b0] ->Yav(YV row)mv).
{ intros row Ir b1 n1 c k Sb Sm;exact(proj2(proj1 G2 mv I2)b1 n1 c k(or_introl(or_intror(ex_intro _ row(conj Ir Sb))))Sm). }
pose proof(YhiK s t t hp top X[auth_row written a0;auth_row second b0]mv Ync written Group Gt PAm eq_refl eq_refl eq_refl)as Gpair.
assert(RT2:Y7 t bs tx msg fence first owns)by exact(Yd3 t bs tx msg fence first K owns OwnsK(proj1 RCt)).
pose proof(YhhZ t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first K owns X RT2 RCt)as RCo.
split;[|split;[split;[exact(Yed t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCo)|exact Ixt]|split]].
- exists top,a0,b0,(fun b len=>X b len \/YV mv b len).
split;[exact Ht|split;[exact At|split;[exact Sp2|split;[exact Gpair|]]]].
split;[|split;[left;exact Pre|split;[exact CovT|split;[exact(YfpO t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns X _ RCo(fun b len P=>or_introl P))|exact IxCt]]]].
intros base len[Xb|Mb].
+destruct(Bound base len Xb)as(B1&B2&B3);split;[exact B1|split;[exact B2|lia]].
+destruct Rmv as(Bm2&Wm2&Sm2&Rpm);exact(YcI t top _ _ _ _ Rpm Bm2 Sm2 base len Mb).
- exact(Yd3 t bs tx msg fence first K _(fun b len O=>or_intror O)(proj1 RCt)).
- split;[intros b len a O C;exact(FrK b len a(or_intror O)C)|split].
+exact(YM2 s t hp item key value ret Ri H Cap M Ti Kk V Run).
+rewrite<-Ai;exact(YcU4 t top _ _ _ _(proj2(proj2(proj2 Rm)))).
Qed.
End Qcjw.
Module Qcjx.
Import Qcjr Q7O QcDy Qcjn QvW Qcjo Qcjw.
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
Import Qas Qau Qat Qfw QaC QaT Qa8 QU QQ QN QT QJ QZ QaP QaQ Qit QdB QcB Qab QIq QHR Qd6 QbU Qaa Qad.
Import panLang.
Import Q5S QE7 Qbs Qaa.
Import QNX Qkf Qb3 QwE Qyc QbLe QvW.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcal QcGr Qj5 Q7L.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QN QU QQ QJ QqP QaH Qfv Qj5 QcF Qkf QaQ Qfr Qg8 QaC Qat QfQ QbU Qas Qaa QZ QcB Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qat Qau QaT QU.
Import QEO QGy Qcas Qa8 Qad QSX Qcjq QTe Qj5 Q5A Qao Qaa Qcw Qd6 Qcau QfQ Qb3 Qfr Qg8.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation base:=(Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R/\YbI s msg).
Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second(fun a=>(Yi6 pl bo a \/auth_band start bs a) \/YiR ev msg tab a)ev addresses Ex).
Local Abbreviation Lay:=(fun u=>YlO written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).
Theorem loop_warm_mark(s t:S)key value ret Kx:mapped s ->YH ev ->(forall b len,base b len ->owns b len) ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->Yl head msg 152=Word tab ->Yl head tab 72=Word(n2w 0) ->Y7 s bs tx msg fence first Kx ->Yca 20 Kx key ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->live s/\Yc7 s tx ->live t/\Yc7 t tx.
Proof.
intros M Fr Sub Pl Bo Link Head Keys(Fit&Cover)T K V Run(((L& (Sc&Ix) &Tb&Wt) &Data) &Rows0).
assert(Slot:Yl s msg 152=Word tab).
{ unfold Yl;rewrite Wt by(right;left;right;left;reflexivity);exact Link. }
assert(Free:Yl s tab 72=Word(n2w 0)).
{ unfold Yl;rewrite Wt by(right;left;right;right;reflexivity);exact Head. }
assert(Step:forall R:word 64->N->Prop,Y7 s bs tx msg fence first R ->Lay t/\Scan t owns/\Y7 t bs tx msg fence first R/\ (forall b len a,owns b len ->YC b len a ->memory t a=memory s a) /\ (forall a,w2n Yy<=w2n a ->memory t a=memory s a) /\ Yl t tab 72=Word(n2w 0)).
{ intros R RT.
pose proof(YiT s bs tx msg fence first owns _(proj1 Sc) (YiT s bs tx msg fence first Kx R Keys RT))as Full.
assert(Q:forall x,YcM key 20 x ->exists b len,(Kx b len \/R b len) /\YC b len x).
{ intros x Hx;destruct(Cover x Hx)as(b&len&O&C);exists b,len;auto. }
destruct(Yito s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns _ tab key value ret M L Ix Full Sub Slot Free Fit Q T K V Run)as(Lt&St&New&Keep&High&Warm).
split;[exact Lt|split;[exact St|split;[exact(Yd3 t bs tx msg fence first _ R(fun b len O=>or_intror(or_intror O))New)|]]].
split;[intros b len a O;exact(Keep b len a(or_introl O))|exact(conj High Warm)]. }
split.
2:{ destruct(Step owns(proj1 Sc))as(_&_&_&Keep&_).
refine(Yitj s t bs tx msg fence first owns None(Build_record_table 152 20 24 4)tab key value ret(proj1 Sc)ltac:(now left)I Slot M T K V Run Rows0 _).
intros j J;unfold Yl;apply(Keep tx 72);[apply Sub;left;left;right;auto|].
pose proof(proj1 Sc)as(h&_&_&_&_&_&_&_&Tx&Fm&Mf&End&_).
unfold YC;rewrite Yo by(pose proof(w2n_lt h);lia);lia. }
split.
- destruct(Step owns(proj1 Sc))as(Lt&St&_&Keep&High&Warm).
split;[exact Lt|split;[exact St|split;[exact(Yhin t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns Lt)|]]].
pose proof(proj1 Sc)as(h&os&fs&wm&Ptr&A&Max&Bt&Tf&Fm&Mf&First&_&_&_&_&Bind&Gr&_).
pose proof(w2n_lt h)as HL.
assert(Mw:forall j,j<=168 ->memory t(msg+n2w j)%w=memory s(msg+n2w j)%w).
{ intros j Hj;apply(Keep fence(w2n first-w2n fence));[apply Sub;left;right;auto|].
unfold YC;rewrite Yo by lia;lia. }
intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo ev msg tab a W)as[Wold|(EndA&SpA&DigA&NibA)];clear W;[rename Wold into W|].
2:{ apply(Keep(n2w 88)(w2n bs+80-88));[apply Sub;left;apply YkW|].
unfold YC;change(w2n(n2w 88:word 64))with 88;change(2701132496<=w2n a)in SpA;lia. }
destruct W as[[Early|C]|[[->|[->| ->]]|[->| ->]]].
+destruct(Yy2 bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a ltac:(lia)ltac:(lia)Early)as(b&len&O&C).
apply(Keep b len a);[apply Sub;left;left;left;exact O|exact C].
+apply(Keep bo 72 a);[apply Sub;left;left;left;right;right;right;left;left;right;left;auto|exact C].
+apply High;destruct Fr as(Lo&Hi&_);change(2952790016<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
change(w2n Yy)with 2952790016;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
+apply Mw;lia.
+exact(eq_trans Warm(eq_sym Free)).
+apply Mw;lia.
+apply Mw;lia.
- refine(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t None(Build_record_table 152 20 24 4)tab key value ret M Fr Sub ltac:(now left)I Slot T K V Run _ Data).
intros R _((RT&_) &_);destruct(Step R RT)as(_& ((_&Cat) &Sep) &New&_);exact(conj(conj New Cat)Sep).
Qed.
End Storage.
End Qcjx.
Module Qcjy.
Import Qcjr Q7O QcDw QcDx QcDy Qcjn QvW Qcjo.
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
Import Qas Qau Qat Qfw Qae QaK QaC QaT Qa8 QU QQ QN QT QJ QZ QaP QaQ Qit QdB QcB Qab QIq QHR Qd6 QbU Qaa Qad.
Import panLang.
Import Q5S QE7 Qbs Qaa.
Import QNX Qkf Qb3 QwE Qyc QbLe QvW.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcal QcGr Qj5 Q7L.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QN QU QQ QJ QqP QaH Qfv Qj5 QcF Qkf QaQ Qfr Qg8 QaC Qat Qae QfQ QbU Qas Qaa QZ QcB Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qat Qau QaT QU Qae.
Import QEO QGy Qcas Qa8 Qad QSX Qcat Qcjq QTe Qj5 Q5A Qao Qaa Qnl Qcw Qd6 Qcau QfQ Qb3 Qfr Qg8.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R/\YbI s msg).
Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second(fun a=>(Yi6 pl bo a \/auth_band start bs a) \/YiR ev msg tab a)ev addresses Ex).
Local Abbreviation Lay:=(fun u=>YlO written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u Ex).
Theorem loop_read_mark(s t:S) (block:bool)row dst key value ret Kx:mapped s ->YH ev ->(forall b len,base b len ->owns b len) ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->Yl head msg 152=Word tab ->List.In row(YBg(Some block)) -> (if block then True else List.In(record_offset row)[8;24;40;56]) ->Yl s(YLR(Some block)bs tx msg)(record_offset row)=Word dst ->Y7 s bs tx msg fence first Kx ->Yca(record_key_size row)Kx key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->live s/\Yc7 s tx ->live t/\Yc7 t tx.
Proof.
intros M Fr Sub Pl Bo Link Member Off Slot Keys(Fit&Cover)T K V Run(((L& (Sc&Ix) &Tb&Wt) &Data) &Rows0).
assert(Step:forall R:word 64->N->Prop,Y7 s bs tx msg fence first R ->Lay t/\Scan t owns/\Y7 t bs tx msg fence first R/\ (forall b len a,owns b len ->YC b len a ->memory t a=memory s a) /\ (forall a,w2n Yy<=w2n a ->memory t a=memory s a) /\ (forall h r,Yn s h ->Ybi s h r ->Yl s msg 152=Word(Yq r) ->forall b len a,YV r b len ->YC b len a ->memory t a=memory s a)).
{ intros R RT.
pose proof(YiT s bs tx msg fence first owns _(proj1 Sc) (YiT s bs tx msg fence first Kx R Keys RT))as Full.
assert(Q:forall x,YcM key(record_key_size row)x ->exists b len,(Kx b len \/R b len) /\YC b len x).
{ intros x Hx;destruct(Cover x Hx)as(b&len&O&C);exists b,len;auto. }
destruct block.
- destruct(Yhim s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns _ row dst key value ret M L Ix Full Sub Member Slot Fit Q T K V Run)as(Lt&St&New&Keep&High&Warm&_).
split;[exact Lt|split;[exact St|split;[exact(Yd3 t bs tx msg fence first _ R(fun b len O=>or_intror(or_intror O))New)|]]].
split;[intros b len a O;exact(Keep b len a(or_introl O))|split;[exact High|intros h r H Rr;exact(Warm h r 152 H Rr(or_introl eq_refl))]].
- destruct(Yhik s t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns _ row dst key value ret M L Ix Full Sub Member Off Slot Fit Q T K V Run)as(Lt&St&New&Keep&High&Warm&_).
split;[exact Lt|split;[exact St|split;[exact(Yd3 t bs tx msg fence first _ R(fun b len O=>or_intror(or_intror O))New)|]]].
split;[intros b len a O;exact(Keep b len a(or_introl O))|split;[exact High|intros h r H Rr;exact(Warm h r 152 H Rr(or_introl eq_refl))]]. }
split.
2:{ destruct(Step owns(proj1 Sc))as(_&_&_&Keep&_).
refine(Yitj s t bs tx msg fence first owns(Some block)row dst key value ret(proj1 Sc)Member Off Slot M T K V Run Rows0 _).
intros j J;unfold Yl;apply(Keep tx 72);[apply Sub;left;left;right;auto|].
pose proof(proj1 Sc)as(h&_&_&_&_&_&_&_&Tx&Fm&Mf&End&_).
unfold YC;rewrite Yo by(pose proof(w2n_lt h);lia);lia. }
split.
- destruct(Step owns(proj1 Sc))as(Lt&St&_&Keep&High&Warm).
split;[exact Lt|split;[exact St|split;[exact(Yhin t written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns Lt)|]]].
pose proof(proj1 Sc)as(h&os&fs&wm&Ptr&A&Max&Bt&Tf&Fm&Mf&First&_&_&_&_&Bind&Gr&_).
pose proof(w2n_lt h)as HL.
assert(Mw:forall j,j<=168 ->memory t(msg+n2w j)%w=memory s(msg+n2w j)%w).
{ intros j Hj;apply(Keep fence(w2n first-w2n fence));[apply Sub;left;right;auto|].
unfold YC;rewrite Yo by lia;lia. }
intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo ev msg tab a W)as[Wold|(EndA&SpA&DigA&NibA)];clear W;[rename Wold into W|].
2:{ apply(Keep(n2w 88)(w2n bs+80-88));[apply Sub;left;apply YkW|].
unfold YC;change(w2n(n2w 88:word 64))with 88;change(2701132496<=w2n a)in SpA;lia. }
destruct W as[[Early|C]|[[->|[->| ->]]|[->| ->]]].
+destruct(Yy2 bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a ltac:(lia)ltac:(lia)Early)as(b&len&O&C).
apply(Keep b len a);[apply Sub;left;left;left;exact O|exact C].
+apply(Keep bo 72 a);[apply Sub;left;left;left;right;right;right;left;left;right;left;auto|exact C].
+apply High;destruct Fr as(Lo&Hi&_);change(2952790016<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
change(w2n Yy)with 2952790016;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
+apply Mw;lia.
+inversion Bind as[|a r rest tail Row _];subst wm.
destruct Row as((_&Sl) &_);change(Yl s msg 152=Word(Yq r))in Sl.
assert(E:tab=Yq r).
{ unfold Yl in Sl,Link;rewrite Wt in Sl by(right;left;right;left;reflexivity);rewrite Link in Sl;injection Sl;auto. }
subst tab.
assert(I:List.In r((os++fs)++r::tail))by(apply in_or_app;right;left;auto).
pose proof(proj1(proj1 Gr r I))as Ready.
assert(Seg:YV r(Yq r)88)by(left;auto).
pose proof(YQ1 s h r _ _ Ready Seg).
apply(Warm h r Ptr Ready Sl _ _ _ Seg);unfold YC;rewrite Yo by lia;lia.
+apply Mw;lia.
+apply Mw;lia.
- eapply(mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses s t(Some block)row dst key value ret M Fr Sub Member);[|exact Slot|exact T|exact K|exact V|exact Run| |exact Data].
+destruct block;[exact I|];split;[|intros ->;change(List.In 16[8;24;40;56])in Off];simpl in Off;lia.
+intros R _((RT&_) &_);destruct(Step R RT)as(_& ((_&Cat) &Sep) &New&_);exact(conj(conj New Cat)Sep).
Qed.
End Storage.
End Qcjy.
Module Qcjz.
Import Qcjr Q7O Qcjn Qcjo Qcjx.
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
Import Qay QZ.
Open Scope N_scope.
Import alignment.
Import Qas Qau Qa0 Qat Qfw QaC QaT Qa8 QU QQ QN QT QJ QZ QaP QaQ Qit QdB Qbl QcB QFk Qac Qab Qb4E QIq QHR Qd6 QbU.
Import panLang.
Import Q5S QE7 Qbs.
Import QNX Qkf QwE Qyc QbLe.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcal QcGr Qj5 Q7L QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QU QQ QJ QqP Qby QhV QaH Qfv Qj5 QcF Qkf QdK QaQ Qfr Qg8 QaC Qat QfQ QbU Qas QZ Qac Qay QcB QaU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qat Qau QaT QU.
Import QEO QGy Qcas Qa8 QSX QCx Qcat Qb4D Qa0 Qbl Qcjq QTe Qj5 Q5A Qao Qcw Qd6 Qcau QfQ Qfr Qg8.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QU QQ QJ QqP Qby QhV QaH Qfv Qj5 QcF Qkf QdK QaQ Qfr Qg8 QaC Qat QfQ QbU Qas QZ Qac Qay QcB QaU.
Import QbKZ Qdp Qhx QCx Qcjy.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R/\YbI s msg).
Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second(fun a=>(Yi6 pl bo a \/auth_band start bs a) \/YiR ev msg tab a)ev addresses Ex).
Theorem loop_mark_site(x z:S)field body ls rt r: (forall b len,base b len ->owns b len) ->YH ev ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->Yl head msg 152=Word tab ->Yl head tab 72=Word(n2w 0) ->Yl head ev 168=Word tab ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->mapped start ->reached QG.entry_call start(Ylm field)x ->FLOOKUP(globals x)sk_key=Some(ValWord(YD bs)) ->QJ.entry_call x(strlit "htab_set")(table_arguments field)body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->live call/\Yc7 call tx -> (match field with|transaction_code=>True|_=>exists key Kx,Ya x(strlit "addr")key/\Y7 call bs tx msg fence first Kx/\Yca 20 Kx key end) ->live z/\Yc7 z tx.
Proof.
intros Sub Rec Pl Bo Link FreeChild TabChild Ev M At Sk En call Eval Flow Seed Hint.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcN x z(strlit "htab_set") (table_arguments field)body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1(proj2(proj1 Seed)))))as RT.
pose proof RT as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&FenceStart&Fit&End&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds).
destruct(YBs x field body ls rt(proj1 Mx)En)as(-> &holder&dst&actual&Fields&Actual).
destruct field;destruct Fields as(Hg&Dom&Slot&Dst&Key&Val).
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as<-.
destruct Hint as(key&Kx&Name&R&Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as<-.
exact(loop_read_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex call z true YaJ dst key(n2w 1)v Kx Mx Rec Sub Pl Bo Link ltac:(apply in_or_app;right;now left)I Slot R Q Dst Key Val Eval Seed).
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
destruct Hint as(key&Kx&Name&R&Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as<-.
exact(loop_read_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex call z false(Build_record_table 8 20 24 32)dst key(n2w 1)v Kx Mx Rec Sub Pl Bo Link ltac:(now left)ltac:(now left)Slot R Q Dst Key Val Eval Seed).
- set(key:=YD bs).
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(Yfnv start x key(proj1 M)At Sk ltac:(lia))as K.
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
change(Ya x(strlit "k")actual)in Actual;unfold Ya in Actual,K;rewrite K in Actual;injection Actual as<-.
refine(loop_read_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex call z false(Build_record_table 40 52 56 8)dst key(n2w 1)v owns Mx Rec Sub Pl Bo Link ltac:(unfold YBg,tx_rows;cbn[List.In];tauto)ltac:(right;right;left;reflexivity)Slot RT _ Dst Key Val Eval Seed).
split;[change(w2n key+52<=dimword 64);lia|].
intros a(j&J& ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold YC;rewrite(YoB key 52 j ltac:(lia)J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
- change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord holder))in Hg;rewrite Ev in Hg;injection Hg as<-.
destruct Hint as(key&Kx&Name&R&Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as<-.
assert(SlotHead:Yl call ev 168=Word tab).
{ unfold Yl;rewrite(proj2(proj2(proj2(proj1(proj1 Seed)))))by(right;left;left;reflexivity);exact TabChild. }
change(Yl call ev 168=Word dst)in Slot;rewrite SlotHead in Slot;injection Slot as<-.
exact(loop_warm_mark start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex call z key(n2w 1)v Kx Mx Rec Sub Pl Bo Link FreeChild R Q Dst Key Val Eval Seed).
Qed.
End Storage.
End Qcjz.
Module Qck0.
Import Qcjz QcjW QL9 QRs Qb3 QcjR Qcat Qcjr Q7O Qcjn Qcjo Qcjx.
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
Import Qay QZ.
Open Scope N_scope.
Import alignment.
Import Qas Qau Qa0 Qat Qfw QaC QaT Qa8 QU QQ QN QT QJ QZ QaP QaQ Qit QdB Qbl QcB QFk Qac Qab Qb4E QIq QHR Qd6 QbU.
Import panLang.
Import Q5S QE7 Qbs.
Import QNX Qkf Qb3 QwE Qyc QbLe.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcal QcGr Qj5 Q7L QG.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QU QQ QJ QqP Qby QhV QaH Qfv Qj5 QcF Qkf QdK QaQ Qfr Qg8 QaC Qat QfQ QbU Qas QZ Qac Qay QcB QaU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qat Qau QaT QU.
Import QEO QGy Qcas Qa8 QSX QCx Qcat Qb4D Qa0 Qbl Qcjq QTe Qj5 Q5A Qao Qcw Qd6 Qcau QfQ Qb3 Qfr Qg8.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QU QQ QJ QqP Qby QhV QaH Qfv Qj5 QcF Qkf QdK QaQ Qfr Qg8 QaC Qat QfQ QbU Qas QZ Qac Qay QcB QaU.
Import QbKZ Qdp Qhx QCx Qcjy.
Section Storage.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop) (ev:word 64) (addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation base:=(Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
Local Abbreviation Scan:=(fun s R=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first R/\YbI s msg).
Variables(head:S) (written second tab:word 64)(Ex:word 64->N->Prop).
Local Abbreviation live:=(reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns written second(fun a=>(Yi6 pl bo a \/auth_band start bs a) \/YiR ev msg tab a)ev addresses Ex).
Theorem journal_loop_mark_site(x z:S)field body ls rt r: (forall b len,base b len ->owns b len) ->YH ev ->w2n pl+64<=w2n bs ->w2n bo+72<=w2n tx ->Yl head msg 152=Word tab ->Yl head tab 72=Word(n2w 0) ->Yl head ev 168=Word tab ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->mapped start ->reached QG.entry_call start(Ylm field)x ->FLOOKUP(globals x)sk_key=Some(ValWord(YD bs)) ->QJ.entry_call x(strlit "htab_set")(table_arguments field)body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->(live call/\Yc7 call tx) ->YeG tx log call ->Yp5 call tx fence -> (match field with|transaction_code=>True|_=>exists key Kx,Ya x(strlit "addr")key/\Y7 call bs tx msg fence first Kx/\Yca 20 Kx key end) ->(live z/\Yc7 z tx) /\YeG tx log z/\Yp5 z tx fence.
Proof.
intros Sub Rec Pl Bo Link FreeChild TabChild Ev M At Sk En call Eval Flow Seed Fee St Hint.
split;[exact(loop_mark_site start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses head written second tab Ex x z field body ls rt r Sub Rec Pl Bo Link FreeChild TabChild Ev M At Sk En Eval Flow Seed Hint)|].
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcN x z(strlit "htab_set") (table_arguments field)body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
pose proof(proj1(proj1(proj1(proj2(proj1 Seed)))))as RT.
pose proof RT as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&FenceStart&Fit&End&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds).
destruct(YBs x field body ls rt(proj1 Mx)En)as(-> &holder&dst&actual&Fields&Actual).
assert(Apply:forall side row Kx,List.In row(YBg side) -> (match side with Some false=>List.In(record_offset row)[8;24;40;56]|_=>True end) ->Yl call(YLR side bs tx msg)(record_offset row)=Word dst ->Y7 call bs tx msg fence first Kx -> (match side with Some block=> (block=true ->row=YaJ) /\Yca(record_key_size row)Kx actual|None=>True end) ->Ya call(strlit "t")dst ->Ya call(strlit "key")actual ->Ya call(strlit "value")(n2w 1) ->YeG tx log z/\Yp5 z tx fence).
{ intros side row Kx Member Diff Slot Extra Query D K V.
refine(mark_fee_links call z bs tx msg fence first _ log side row dst actual(n2w 1)v(YiT call bs tx msg fence first owns Kx RT Extra)Member Diff Slot Mx D K V Eval _ _ _ _ _ Fee St).
- left;apply Sub;left;left;left;left;split;reflexivity.
- left;apply Sub;left;right;split;reflexivity.
- destruct side as[block|];[|exact I].
destruct Query as(Only&Size&Cover).
split;[exact Only|right;split;[exact Size|]].
intros a W;destruct(Cover a W)as(b&len&O&C);exists b,len;split;[now right|exact C].
- left;apply Sub;left;left;right;split;reflexivity.
- left;apply Sub;left;left;left;right;right;right;left;right;split;reflexivity. }
destruct field;destruct Fields as(Hg&Dom&Slot&Dst&Key&Val).
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as<-.
destruct Hint as(key&Kx&Name&R&Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as<-.
exact(Apply(Some true)YaJ Kx ltac:(apply in_or_app;right;now left)I Slot R(conj(fun _=>eq_refl)Q)Dst Key Val).
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
destruct Hint as(key&Kx&Name&R&Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as<-.
exact(Apply(Some false) (Build_record_table 8 20 24 32)Kx ltac:(now left)ltac:(now left)Slot R ltac:(split;[discriminate|exact Q])Dst Key Val).
- set(key:=YD bs).
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(Yfnv start x key(proj1 M)At Sk ltac:(lia))as K.
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
change(Ya x(strlit "k")actual)in Actual;unfold Ya in Actual,K;rewrite K in Actual;injection Actual as<-.
refine(Apply(Some false) (Build_record_table 40 52 56 8)owns ltac:(unfold YBg,tx_rows;cbn[List.In];tauto)ltac:(right;right;left;reflexivity)Slot RT _ Dst Key Val).
split;[discriminate|].
split;[change(w2n key+52<=dimword 64);lia|].
intros a(j&J& ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold YC;rewrite(YoB key 52 j ltac:(lia)J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
- change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord holder))in Hg;rewrite Ev in Hg;injection Hg as<-.
destruct Hint as(key&Kx&Name&R&Q).
change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Name;rewrite Name in Actual;injection Actual as<-.
assert(SlotHead:Yl call ev 168=Word tab).
{ unfold Yl;rewrite(proj2(proj2(proj2(proj1(proj1 Seed)))))by(right;left;left;reflexivity);exact TabChild. }
change(Yl call ev 168=Word dst)in Slot;rewrite SlotHead in Slot;injection Slot as<-.
refine(Apply None(Build_record_table 152 20 24 4)Kx ltac:(now left)I _ R I Dst Key Val).
change(Yl call msg 152=Word tab);unfold Yl.
rewrite(proj2(proj2(proj2(proj1(proj1 Seed)))))by(right;left;right;left;reflexivity);exact Link.
Qed.
End Storage.
End Qck0.
Module Qck1.
Import Q69.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ Qao Qaa QfG QaH QJ Qaf Qa4 FrameIterationWork QaR Qab QaA QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao Qaa FrameIterationWork.
Import Parameters.
Import Qbq QaX Qcu Qeg.
Import ProtectedGlobal Qa2.
Import Qae QBz Qbk QaA Qaa Qad Qrl Qbb QJ.
Import lemmas.
Import Q68.
Import extra.
Import QaY Qcr QaP Qau Qa8 Qse QJi Qab Qb2.
Local Definition deposit_hash_statement:=discard "keccak256"[Var Local(strlit "code");Var Local(strlit "code_len");Var Local(strlit "h")].
Local Definition named:=strlit "heap_ptr"::[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;strlit "journal_n"].
Local Example hash_globals_checked:forallb(fun key=>call_global_check key(preserves_key key 6)deposit_hash_statement)named=true.
Proof. vm_compute;reflexivity. Qed.
Import alignment.
Theorem Yitp {F}(s t:state 64 F)hp n st pad frontier ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "code_len")n ->Yb6 s st pad frontier ->evaluate(Yh guestFn_set_code,s)=(Some(panSem.Return ret),t) ->exists en fin,reached(Yh guestFn_set_code)s Yjj en/\ Ya en(strlit "h")hp/\Ya en(strlit "code_len")n/\ (forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\ Yn en(Yab hp(n2w 32)) /\w2n hp+32<=w2n(Yab hp(n2w 32))<=w2n Yy/\ (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;strlit "journal_n"] ->FLOOKUP(globals en)k=FLOOKUP(globals s)k) /\ memaddrs en=memaddrs s/\be en=be s/\ (forall a,w2n frontier<=w2n a ->(w2n a+8<=w2n hp \/w2n hp+32<=w2n a) ->memory en a=memory s a) /\ evaluate(Yjj,en)=(Some(panSem.Return ret),fin) /\Qab.Yj t=Qab.Yj fin.
Proof.
intros M Ptr Fit Len Scratch Run.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&val&z&last&Args&Look&_&Al&At&Tail& ->).
change(Some[ValWord(n2w 32)]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Al with evaluate(_,?en)=_=>destruct(YdX en z(n2w 32)val(proj1 M)eq_refl Al)as(p&P&Grow&Limit& -> &Mem&G)end.
change(Yn s p)in P;unfold Yn in Ptr,P;rewrite Ptr in P;injection P as<-.
specialize(Grow Fit);change(w2n hp+32<=w2n(Yab hp(n2w 32)))in Grow.
lazymatch type of Tail with evaluate(Seq ?q ?rest,?x)=_=>set(c:=x)in*;destruct(YdA q rest c last ret(Ynh q eq_refl)Tail)as(u&Hash&Compare);pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest c u Hash))as Visit end.
assert(D:Ya c(strlit "h")hp)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Nc:Ya c(strlit "code_len")n)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
assert(S:Yb6 c st pad frontier).
{ destruct Scratch as(St&Pd&Rest);unfold Yb6;unfold c;cbn[set_var set_locals globals];rewrite G;cbn[set_locals dec_clock globals];rewrite !FLOOKUP_UPDATE;exact(conj St(conj Pd Rest)). }
pose proof(evaluate_invariants _ _ _ _ Al)as(Dz&_&Bz&_).
destruct(Ydi c u None _ _ Hash)as(hbody&hls&hsh&hval&hfin&Hen&Hrun&Hframe&Names).
change(locals u=locals c)in Names.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Visit Compare)as(vs&pc&ls&sh&v&mid&fin&_&L&_&Eq&Hit&Updates& ->).
pose proof(YJ _ _(proj1 M)_ _ Visit)as Cu;rewrite Cu in L.
pose proof(YPG(strlit "memeq")eq_refl vs pc ls sh L(set_locals ls(dec_clock u))mid _ Cu Eq)as Obs.
lazymatch type of Updates with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(V:forall k w,k<>strlit "eq" ->Ya c k w ->Ya en k w).
{ intros k w Ne H;unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|rewrite Names;exact H]. }
pose proof(evaluate_invariants _ _ _ _ Eq)as(Dm&_&Bm&_).
assert(Keys:forall k,List.In k named ->FLOOKUP(globals u)k=FLOOKUP(globals c)k).
{ intros k K;pose proof hash_globals_checked as All;rewrite forallb_forall in All.
exact(YbN k _(@YbK F k 6)deposit_hash_statement(All k K)c u None(YJ _ _(proj1 M)_ _ At)Hash). }
pose proof(evaluate_invariants _ _ _ _ Hash)as(Du&_&Bu&_).
assert(Ge:globals en=globals u)by exact(f_equal snd Obs).
exists en,fin;split;[exact Hit|split;[exact(V(strlit "h")hp ltac:(discriminate)D)|split;[exact(V(strlit "code_len")n ltac:(discriminate)Nc)|]]].
split.
- intros k Neh Nee;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|rewrite Names].
unfold c;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- split.
{ unfold Yn;rewrite Ge,(Keys _(or_introl eq_refl));change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yab hp(n2w 32))));rewrite G,FLOOKUP_UPDATE;reflexivity. }
split;[lia|split].
+intros k K;rewrite Ge,(Keys k(or_intror K));change(FLOOKUP(globals z)k=FLOOKUP(globals s)k);rewrite G,FLOOKUP_UPDATE;destruct(decide _);[cbn in K;intuition congruence|reflexivity].
+split;[exact(eq_trans Dm(eq_trans Du Dz))|split;[exact(eq_trans Bm(eq_trans Bu Bz))|split;[|exact(conj Updates eq_refl)]]].
intros a Low Old;rewrite(f_equal(fun m=>m a)(f_equal fst Obs):memory en a=memory u a).
transitivity(memory c a);[|exact(f_equal(fun m=>m a)Mem)].
destruct S as(St&Pad&Ast&Ap&Sp&Pf).
eapply(Yfr9 c u(Var Local(strlit "code")) (Var Local(strlit "code_len")) (Var Local(strlit "h"))st pad hp n a(YJ _ _(proj1 M)_ _ At)St Pad D Nc Ast Ap);try exact Hash;try lia.
pose proof(w2n_lt Yy);lia.
Qed.
Import Q68.
Import extra.
Import QbLu QajA Qbs QbLt Qab Qsy.
Local Definition copy_a:prog 64:=Call(Some(Some(Local,strlit "a"),None))(strlit "acct_copy")[Var Local(strlit "a")].
Local Example copy_names:forallb(fun key=>call_global_check key(preserves_key key 5)copy_a)[strlit "bal_accounts";strlit "bal_idx_accts";strlit "journal_n"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yitq {F}(s t:state 64 F)hp hash ret:mapped s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Ya s(strlit "h")hash ->evaluate(Y0H,s)=(Some(panSem.Return ret),t) ->exists en fin value,reached Y0H s(Yh guestFn_modify_state_commit)en/\ (forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) /\ Ya en(strlit "a")hp/\table_heap_frame s en hp(Yab hp(n2w 56)) /\ (forall key,List.In key[strlit "bal_accounts";strlit "bal_idx_accts";strlit "journal_n"] ->FLOOKUP(globals en)key=FLOOKUP(globals s)key) /\ evaluate(Yh guestFn_modify_state_commit,en)=(Some(panSem.Return value),fin) /\Yj t=Yj fin/\forall a,scratchStart<=w2n a ->memory en a=memory s a.
Proof.
intros M H Al Fit Hv Run.
unfold Y0H in Run.
lazymatch type of Run with evaluate(Seq ?q ?rest,_)=_=>destruct(YdA q rest s _ _(Ynh q eq_refl)Run)as(u&Copy&Tail);pose proof(reached_child Y0H s _ _ _ _(reached_root _ _)(seq_right_run q rest s u Copy))as At end.
destruct(YdbC s u(strlit "a")hp M H Al Fit Copy)as(Au&End&_&Fm&HighCopy).
assert(Hu:Ya u(strlit "h")hash)by(unfold Ya;rewrite(Ymy(strlit "h")copy_a eq_refl s u None Copy I);exact Hv).
lazymatch type of Tail with evaluate(Seq ?q ?rest,_)=_=>destruct(YdA q rest u _ _(Ynh q eq_refl)Tail)as(v&Put&Next);pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest u v Put))as St end.
assert(Dest:eval u(increment(strlit "a")(n2w 48))=Some(ValWord(hp+n2w 48)%w))by(exact(Ybg u _ _ _ Au)).
destruct(ProofBatch0088.QbLt.Yfr1 u v(increment(strlit "a")(n2w 48)) (Var Local(strlit "h")) (hp+n2w 48)%w hash Dest Hu Put)as(Loc&G&W).
destruct(evaluate_invariants _ _ _ _ Put)as(D&_&Bt&_).
assert(Updated:table_heap_frame s v hp(Yab hp(n2w 56))).
{ destruct Fm as[Old New Align Span Bs Ts Dom Byte Older].
constructor;[exact Old|unfold Yn;now rewrite G|exact Align|exact Span|now rewrite G|now rewrite G|exact(eq_trans D Dom)|exact(eq_trans Bt Byte)|].
intros x Bound;rewrite W;[exact(Older x Bound)|intros ->;rewrite Yo in Bound by(pose proof(w2n_lt Yy);lia);lia]. }
lazymatch type of Next with evaluate(Seq ?q ?rest,_)=_=>destruct(YdA q rest v _ _(Ynh q eq_refl)Next)as(z&Commit&Ret);pose proof(reached_child _ _ _ _ _ _ St(seq_left_run q rest v))as Site end.
destruct(Ydi v z None _ _ Commit)as(p&ls&sh&value&fin&Ent&Body&Last&Nm).
pose proof(reached_child _ _ _ _ _ _ Site(called_run _ _ _ _ _ _ _ Ent))as Visit.
pose proof Ent as(args&Get&Look&Tick).
assert(Fs:FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(Yh guestFn_modify_state_commit,One)))by(vm_compute;reflexivity).
assert(Acopy:Ya v(strlit "a")hp)by(unfold Ya;now rewrite Loc).
cbn[extra.OPT_MMAP eval]in Get;rewrite Acopy in Get;destruct(FLOOKUP(locals v)(strlit "addr"))as[addr|]eqn:Addr in Get;[injection Get as<-|discriminate Get].
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ Site),Fs in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
pose proof(Yp4 _ _ _ Ret)as ->.
eexists;exists fin,value;refine(conj Visit(conj _(conj eq_refl(conj _(conj _(conj Body(conj Last _))))))).
- intros key Key;unfold Ya in Key;rewrite Loc,(Ymy(strlit "addr")copy_a eq_refl s u None Copy I),Key in Addr;injection Addr as<-;reflexivity.
- eapply(Yd3R s v);[reflexivity|exact Updated].
- intros key K;change(FLOOKUP(globals v)key=FLOOKUP(globals s)key);rewrite G.
pose proof copy_names as All;rewrite forallb_forall in All;exact(YbN key _(YbK key 5)copy_a(All key K)s u None(proj1 M)Copy).
- intros a High;change(memory v a=memory s a);rewrite W;[exact(HighCopy a High)|].
intros ->;pose proof(proj2(table_heap_span _ _ _ _ Fm))as Bound.
change(w2n(Yab hp(n2w 56))<=2952790016)in Bound;change(2952790016<=w2n(hp+n2w 48)%w)in High;rewrite Yo in High by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qck1.
Module Qck2.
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
Import QaD QZ QT QU QSf Qaa QaE Qch1 Qit Qaxq Qng Qaao QaL QQ QJ Qab QMX Qch2 QkY QN Qdm Qae QaA Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Theorem Yitr {F}(s t:state 64 F)hp tx log tab key val ret field:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->aligned 3 hp ->w2n log+YP<=w2n tx ->w2n tx+72<=w2n hp ->List.In field[16;48;64] ->Yao s tx field tab ->YzY s tx log ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->exists en fin rv next n,reached(Yh guestFn_jset)s(Yh guestFn_htab_set)en/\ evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin) /\Yj t=Yj fin/\clock t=clock fin/\ Ya en(strlit "t")tab/\Ya en(strlit "key")key/\Ya en(strlit "value")val/\ aligned 3 next/\w2n hp<=w2n next<=w2n Yy/\w2n n<YbO/\ globals en=(globals s|+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w) /\ memaddrs en=memaddrs s/\be en=be s/\Yyo s en hp log/\ YzY en tx log.
Proof.
intros M H Fit Bound J Cap T K V Al0 Before TxFit Field Slot(Hist&num&Count&CapN&Targets)Run.
set(root:=Yh guestFn_jset);set(start:=s).
pose proof(reached_root root start)as At.
destruct(Yd3A root start s t hp log tab ret M H Fit Bound J Cap T At Run)as(z&last&next&n&Site&Pub&Frame&Cl&Al&Size&N&Room&G&D&B&Mem&L).
change(FLOOKUP(globals s)journal_key=Some(ValWord n))in N.
change(FLOOKUP(globals s)journal_key=Some(ValWord num))in Count.
rewrite Count in N;injection N as EqN;subst num.
destruct(YipM root start s t hp log n tab ret M H Fit ltac:(lia)J Cap Count T Al0 At Run)as(top&other&_&Reach&_&_&_&_&_&Ph&Retained&Older&_).
pose proof(YipN s z other(proj1 M)Site Reach)as<-.
unfold Yn in Ph;rewrite G,FLOOKUP_UPDATE in Ph;injection Ph as EqTop;subst top.
destruct(YeKN root start s t hp log n tab ret(fun tb _=>exists off,List.In off[16;48;64] /\Yao s tx off tb)M H Fit ltac:(lia)J Cap Count T(ex_intro _ field(conj Field Slot))Targets At Run)as(_&zz&_&Reach2&_&_&_&_&_&_&NewTargets).
pose proof(YipN s z zz(proj1 M)Site Reach2)as<-.
pose proof Count as N.
destruct(YaE journal_increment(Seq Yd3B(panLang.Return(Const(n2w 0))))z last ret eq_refl Pub)as(u&Inc&Tail).
assert(Nz:FLOOKUP(globals z)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(E:u=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w)z).
{ unfold journal_increment in Inc;rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc.
assert(Add:eval z(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)])=Some(ValWord(n+n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite Nz;reflexivity).
rewrite Add in Inc;destruct(is_valid_value _ _ _ _)in Inc;[now injection Inc|discriminate Inc]. }
subst u;set(u:=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w)z)in*.
assert(AtCall:reached root start Yd3B u)by(eapply reached_child;[eapply reached_child;[exact Site|apply seq_right_run;exact Inc]|apply seq_left_run]).
destruct(YaE Yd3B _ u last ret eq_refl Tail)as(after&Call&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&pc&ls&rt&rv&fin&Args&Look&Ev&_& ->).
assert(ArgsEq:vs=[ValWord tab;ValWord key;ValWord val]).
{ change(extra.OPT_MMAP(eval u)[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;change(locals u)with(locals z)in Args.
rewrite(L _(or_introl eq_refl)),(L _(or_intror(or_introl eq_refl))),(L _(or_intror(or_intror(or_introl eq_refl)))),T,K,V in Args;now injection Args. }
subst vs;assert(C:code u=Yi).
{ pose proof(evaluate_code_invariant _ _ _ _ Ev)as Cpu;change(code fin=code u)in Cpu.
pose proof(f_equal code Frame)as Ct;change(code t=code fin)in Ct;rewrite<-Cpu,<-Ct,(evaluate_code_invariant _ _ _ _ Run);exact(proj1 M). }
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
pose proof Look as LL;unfold lookup_code in LL;rewrite C,Fn in LL;destruct(_&&_)%bool in LL;[injection LL as<- <- <-|discriminate LL].
lazymatch type of Ev with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(SiteEn:reached(Yh guestFn_jset)s(Yh guestFn_htab_set)en).
{ eapply reached_child;[exact AtCall|apply called_run with(rt:=One);exists[ValWord tab;ValWord key;ValWord val];split;[exact Args|split;[exact Look|exact(Ykz _ _ _ _ Call)]]]. }
exists en,fin,rv,next,n;split;[exact SiteEn|split;[exact Ev|split;[exact Frame|split;[exact Cl|]]]].
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact Al|split;[exact Size|split;[exact Room|split;[|refine(conj D(conj B(conj Older _)))]]]]]]].
change(globals z|+(strlit "journal_n",ValWord(n+n2w 1)%w)=(globals s|+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w));now rewrite G.
assert(Small:w2n n+1<dimword 64)by(change(YbO)with 524288 in Room;change(dimword 64)with 18446744073709551616;lia).
split.
- exact(YeXi s z en tx log hp next n Hist Count H Older D B ltac:(unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity) (proj1 Size)Before TxFit Retained eq_refl Small).
- exists(n+n2w 1)%w;split.
+change(FLOOKUP(globals z|+(journal_key,ValWord(n+n2w 1)%w))journal_key=Some(ValWord(n+n2w 1)%w));rewrite FLOOKUP_UPDATE;reflexivity.
+rewrite Yo by lia;split;[lia|].
intros i Lt;destruct(NewTargets i Lt)as(tb&ky&val0&Cell&K0&V0&off&I&Dom&Sl).
exists tb,ky,val0;refine(conj Cell(conj K0(conj V0 _)));exists off;split;[exact I|split].
*assert(De:memaddrs en=memaddrs s)by exact D;rewrite De;exact Dom.
*change(Yl z tx off=Word tb).
assert(SmallOff:off+8<=72)by(clear - I;destruct I as[<-|[<-|[<-|[]]]];lia).
unfold Yl;rewrite Older;[exact Sl| |];rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qck2.
Module Qck3.
Import QaK QaQ Qcgt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qcw Qbl Qas QZ QT QU Qaa Qb51 QaE Qw8 Qng Qb3K QQ Qbh QbqT ProtectedGlobal Qcy QMX QaK Qat Qau QaT Qae QbC Qa0 QcN Qco QhD.
Import Qlc Qa8 QMq QKX Qfk.
Open Scope N_scope.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Section RuntimeMarks.
Context {F:Type}(bs tx log msg fence first:word 64).
Variable extra:word 64->N->Prop.
Lemma Yits(s t:state 64 F) (in_block:bool)row tab key value ret:Y7 s bs tx msg fence first extra ->extra bs 80 ->extra tx 72 ->extra log YP ->Yaw s -> (in_block=true ->row=YaJ) ->List.In row(if in_block then block_rows++[YaJ]else tx_rows) ->Yl s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall a,YcM key(record_key_size row)a ->exists b len,extra b len/\YC b len a) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YzY s tx log ->YzY t tx log.
Proof.
intros(hp&old&fresh&warm&H&Al&Limit&BsFit&TxBound&FloorM&MEnd&Top&Bs&Ts&Block&Tx&_&All&ND&Range)BlockOwn TxOwn Log Links BlockOnly Member Slot M T K V Fit Query Run.
assert(TxFit:w2n tx+72<=w2n hp)by lia.
assert(Unique:List.NoDup(map Yq(old++fresh))).
{ rewrite map_app in ND;now apply NoDup_app_remove_r in ND. }
assert(Group:Ydd s hp extra(old++fresh)).
{ split.
- intros r I;apply(proj1 All);apply in_or_app;now left.
- intros r q I J;apply(proj2 All);apply in_or_app;now left. }
pose proof Group as Full.
set(specs:=if in_block then block_rows++[YaJ]else tx_rows)in*.
set(owner:=if in_block then bs else tx)in*.
assert(Sel:exists pre item post,old++fresh=pre++item::post/\YaV s owner row item).
{ unfold specs in Member;unfold owner;destruct in_block.
- destruct(Ybq _ _ _ _ _ Block Member)as(pre&item&post& -> &Binding).
exists pre,item,(post++fresh);split;[rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybq _ _ _ _ _ Tx Member)as(pre&item&post& -> &Binding).
exists(old++pre),item,post;split;[rewrite app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre&item&post&ListEq& ((_&Field) &Size&Str)).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Full.
assert(Arg:Ya s(strlit "t")(Yq item))by(congruence).
destruct(Links bs tx Bs Ts)as(Floor&Fields&hb&br&Pb&Sb&Rb&Wb).
unfold Yn in Pb;rewrite H in Pb;injection Pb as<-.
assert(Live:YaR s hp item).
{ pose proof(proj1(proj1 Full item ltac:(apply in_elt)))as Ready.
unfold owner in Slot;unfold specs in Member;destruct in_block.
- specialize(BlockOnly eq_refl);subst row.
assert(E:item=br)by(apply(Ya9 s hp hp item br Ready(proj1 Rb));pose proof(proj2 Sb);change(Yl s bs 72=Word tab)in Slot;congruence).
now subst item.
- destruct(Fields row Member)as(hr&r&Pr&Sr&Tr).
unfold Yn in Pr;rewrite H in Pr;injection Pr as<-.
assert(E:item=r)by(apply(Ya9 s hp hp item r Ready(proj1 Tr));congruence).
now subst item. }
destruct(YemQ s t hp extra pre item post key value ret M Arg K V Unique Range ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b&len&O&C);exists b,len;split;[left;exact O|exact C])ltac:(rewrite Size;exact Fit)H Al Limit Live Full Run)as(stop&a&P&Align&Span&Origin&New&Kept&Keep).
assert(W:forall b len x,extra b len ->YC b len x ->memory t x=memory s x)by(intros;apply(Keep b len x);[left;assumption|assumption]).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YcyJ s t ret(proj1 M)Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(unfold YxH;cbn[List.map List.In];tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(unfold YxH;cbn[List.map List.In];tauto);exact Ts).
assert(Bframe:YoL s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BlockOwn|exact C]]. }
assert(Tframe:YoL s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxOwn|exact C]]. }
destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Byte&_).
intros(Hist&num&Count&Room&Targets).
assert(Check:globals_check journal_key(routine_keeps_global journal_key 16) (Yh guestFn_htab_set)=true)by(vm_compute;reflexivity).
assert(Ct:FLOOKUP(globals t)journal_key=Some(ValWord num)).
{ rewrite(globals_check_sound journal_key _(@YuO F journal_key 16)_ Check s t _(proj1 M)Run);exact Count. }
assert(Cells:forall off,off+8<=72 ->Yl t tx off=Yl s tx off).
{ intros off FitO;unfold Yl;apply(proj2 Tframe);unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct(Range _ _ Log)as(_&_&LogEnd).
assert(Record:forall i off,w2n i<w2n num ->off+8<=32 ->Yl t(YhD log i)off=Yl s(YhD log i)off).
{ intros i off Lt FitO.
destruct(Yy7 log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(A&Z).
unfold Yl;apply(W _ _ _ Log);unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
split.
- intros hp0 c H0 C0 off I.
unfold Yn in H0,P;rewrite P in H0;injection H0 as<-.
rewrite Ct in C0;injection C0 as<-.
destruct(Hist hp num H Count off I)as(r&S&Tr&Away&Saved).
assert(Off:off+8<=72)by(clear - I;destruct I as[<-|[<-|[<-|[]]]];lia).
assert(KeyFrame:forall i o,w2n i<w2n num ->(o=0 \/o=8) ->Yl t(YhD log i)o=Yl s(YhD log i)o).
{ intros i o Lt Case;apply Record;clear - Lt Case;lia. }
destruct(bool_decide(Yq item=Yq r))eqn:Match.
+apply bool_decide_spec in Match.
assert(E:r=item)by(exact(Ya9 s hp hp r item(proj1 Tr)(proj1 Live)(eq_sym Match))).
subst r;exists(YdP item a);split;[rewrite Cells by exact Off;exact S|].
split;[exact New|split].
*intros b len b' len' [-> ->]Seg;apply(proj2(proj1 Kept(YdP item a)ltac:(apply in_elt))_ _ _ _ Log Seg).
*refine(YM0 s t log(w2n num)(w2n num)hp stop item(YdP item a) (N.le_refl _)eq_refl KeyFrame _ Saved).
intros ky Region;destruct Origin as[Same|Fresh].
-- rewrite Same;exact(YeJN hp item ky stop Region(proj1 Span)).
-- exact(Yip4 t hp item ky stop a Fresh Region New(proj1 Span)).
+assert(Ne:Yq item<>Yq r)by(intro E;assert(Bb:bool_decide(Yq item=Yq r)=true)by(now apply bool_decide_spec);congruence).
exists r;split;[rewrite Cells by exact Off;exact S|].
split;[|exact(conj Away(YM0 s t log(w2n num)(w2n num)hp stop r r(N.le_refl _)eq_refl KeyFrame(fun k R=>YeJN hp r k stop R(proj1 Span))Saved))].
apply(Yrw t hp stop r(proj1 Span));apply(YeU s t hp r Tr Dom Byte).
intros b len x Seg InX.
assert(Ij:List.In off[16;32;48;64;24;56])by(clear - I;destruct I as[<-|[<-|[<-|[]]]];cbn[List.In];tauto).
destruct(journal_row off Ij)as(spec&Mem&Eq).
destruct(Ybq s tx _ fresh spec Tx Mem)as(xs&q&ys&E& ((_&Gq) &_)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite E;apply in_elt).
change(Yl s tx(record_offset spec)=Word(Yq q))in Gq;rewrite Eq in Gq.
assert(EqR:r=q)by(apply(Ya9 s hp hp r q(proj1 Tr) (proj1(proj1 Group q InQ)));congruence).
subst q;rewrite ListEq in InQ;apply in_app_iff in InQ.
apply(Keep b len x);[right;exists r;split;[|exact Seg]|exact InX].
apply in_or_app;destruct InQ as[L|[E1|R]];[auto|subst r;congruence|auto].
- exists num;refine(conj Ct(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tb&ky&val&Cell&K0&V0&off&I&D&Sl).
exists tb,ky,val;rewrite !Record by(clear - Lt;lia).
refine(conj Cell(conj K0(conj V0 _)));exists off;split;[exact I|split;[now rewrite Dom|]].
rewrite Cells;[exact Sl|clear - I;destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End RuntimeMarks.
End Qck3.
Module Qck4.
Import Qck3 Qd6 Qa0 QT.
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
Import QZ Qaa QaE QN Qat Qau QaT Qa0.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QL9 Qbs QaQ.
Import QRs Q37.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcat QcjU QQ QU QaP.
Import Qb94 QcjV Qa8.
Theorem mutable_set_rollback(s t:S)bs tx msg fence first owns log row dst key value ret:Y7 s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns log YP ->List.In row tx_rows ->record_offset row<>32 ->Yl s tx(record_offset row)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->Yca(record_key_size row)owns key ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YeG tx log s ->Yp5 s tx fence ->YeG tx log t/\Yp5 t tx fence.
Proof.
intros Group Bs Tx Log Member Diff Slot M T K V Q Run(Links&J)St.
split.
- split.
+exact(Yf20 s t bs tx msg fence first owns false row dst key value ret Group Bs Tx Links ltac:(discriminate)Member Slot M T K V(or_intror Q)Run).
+exact(Yits bs tx log msg fence first owns s t false row dst key value ret Group Bs Tx Log Links ltac:(discriminate)Member Slot M T K V(proj1 Q) (proj2 Q)Run J).
- refine(YitZ s t bs tx msg fence first owns(Some false)row dst key value ret Group Member Diff Slot M T K V Run St _).
pose proof(proj1(YihS s t bs tx msg fence first owns(Some false)row dst key value ret Group Member Slot M T K V Run))as Keep.
pose proof Group as(hp&_&_&_&_&_&_&_&Bound&_).
unfold Yl;apply(Keep tx 72 _ Tx).
unfold YC;rewrite Yo by(pose proof(w2n_lt fence);lia);lia.
Qed.
End Qck4.
Module Qck5.
Import Qb3M Qck2 Qck4 QL9 QRs Q37 Qcgu QbC QaQ.
Import HostMemory.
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
Import QfJ Qb2 Qas QZ QT QU Qdv Qaa QaE QQ Qac Qd6 QJ Qab QyO QcB QaT Qae Qa0 Qco.
Open Scope N_scope.
Import alignment.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Theorem mutable_jset_rollback(s t:state 64 HostMemory.HostMemory)bs tx log msg fence first(owns:word 64->N->Prop)spec dst key val rv:mapped s ->owns bs 80 ->owns tx 72 ->owns log YP ->YbF s log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->List.In spec tx_rows ->record_offset spec<=64 ->Yl s tx(record_offset spec)=Word dst ->List.In(record_offset spec)[16;48;64] ->Yca(record_key_size spec)owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->Y7 s bs tx msg fence first owns ->evaluate(jset,s)=(Some(panSem.Return rv),t) ->YeG tx log s ->Yp5 s tx fence ->YeG tx log t/\Yp5 t tx fence.
Proof.
intros Ms OwnB OwnT Jown(J&Cap)Before After Member Off Slot Mut Query Tab K0 Value R Run(Links&J0)St.
pose proof R as(h&os&fs&ws0&Ptr&Ah&Max&BL&TL&MF&Ff&Fh&Bs&Ts&_&Tr&_&_&_&Bounds).
destruct(Ybq s tx _ _ spec Tr Member)as(xs&q&ys&_& (Dd&_) &_).
destruct(Yitr s t h tx log dst key val rv(record_offset spec)Ms Ptr Max ltac:(pose proof(w2n_lt tx);lia)J Cap Tab K0 Value Ah ltac:(lia)ltac:(lia)Mut(conj Dd Slot)J0 Run)as(en&fin&v&top&count&Visit&Exec&End&_&T&K&V&Al&Span&_&Names&Dom&Byte&Write&Je).
assert(Top:Yn en top)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(YXq s en bs tx msg fence first h top owns log R Ptr Top Al Span Before After Jown(Nm _(or_introl eq_refl)) (Nm _(or_intror(or_introl eq_refl)))Dom Byte Write)as Ren.
assert(L:Yaw en).
{ refine(YON s en bs tx msg fence first h top owns log YP 0 R Ptr Top(proj1 Span) (or_intror(conj Before After)) (or_introl Jown)_ _ Dom Byte(N.le_0_l _) (or_introl eq_refl)_ Links).
- apply Nm;left;reflexivity.
- apply Nm;right;left;reflexivity.
- intros a _ Fit Away;apply Write;lia. }
assert(Field:Yl en tx(record_offset spec)=Word dst).
{ rewrite<-Slot;unfold Yl;apply Write;rewrite Yo by(pose proof(w2n_lt h);lia);lia. }
assert(Se:Yp5 en tx fence).
{ refine(YitY s en tx fence St _ Dom _).
- destruct St as((addr&_& (_&Field0) &_&Low&High) &_).
intros tab Sl;rewrite Field0 in Sl;injection Sl as<-.
split;[rewrite<-Field0|split];unfold Yl;apply Write;rewrite Yo by(pose proof(w2n_lt h);lia);lia.
- rewrite Names,!FLOOKUP_UPDATE;exact Ts. }
destruct(mutable_set_rollback en fin bs tx msg fence first owns log spec dst key val v Ren OwnB OwnT Jown Member ltac:(cbn[List.In]in Mut;lia)Field(path_mapped _ _ _ _ Ms Visit)T K V Query Exec(conj L Je)Se)as((Lf&Jf) &Sf).
split;[exact(conj(Ycc fin t End Lf)(YCm fin t tx log End Jf))|].
change(Yp5(Yj t)tx fence);rewrite End.
exact Sf.
Qed.
End Qck5.
Module Qck6.
Import Qb2 Qcjo QcDd Q7O QcDf Qcjn Qau QQ Qad QcF Qao QN QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQ QJ Qae Qan QxB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcjq QEO Qcak Qyc QGy QcHH QQW.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcjt QbMw QHr QTe Qaa Qj5 Q5A QZ QWO Qlt Qa8.
Theorem reserved_sponge_frame(start head entry t:S) (child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab hp top:mapped entry ->Yn entry hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top ->w2n top<=w2n Yy -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals entry)k) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals entry)(strlit "ws") ->memaddrs t=memaddrs entry ->be t=be entry -> (forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a) -> (forall a,w2n Yy<=w2n a ->memory t a=memory entry a) ->YH child ->owns(n2w 88)(w2n bs+80-88) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->let live:=reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second(fun a=>(Yi6 pl bo a \/auth_band start bs a) \/YiR child msg tab a)child addresses Ex in live entry ->live t/\(Yc7 entry tx ->Yc7 t tx).
Proof.
intros Me H Ht At Sp1 Sp2 Names World Dm Bm Low High Fr Pre BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw live Old.
pose proof Old as((Lay& (Sc&Ix) &Tb&Wt) &_& (Cold&Cache) &Q&Link&Src&Dst).
pose proof Tb as(hq&a0&b0&Hq&Al&Cap&Grp).
pose proof(YmI entry hq hp Hq H)as ->.
pose proof(Yvh entry written second hp Tb H)as Bw.
pose proof(proj1 Sc)as RT.
pose proof RT as(h1&_&_&_&H1&_&_&L1&L2&L3&L4&L5&Gbs&Gts&_).
pose proof(YmI entry h1 hp H1 H)as E1;subst h1.
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|exact Hi]. }
destruct(YhiJ entry t written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns hp top(w2n bs)Lay Ix Me H Ht At(conj Sp1 Sp2) (fun old fresh warm _ _ _ Gr a C=>YYD entry bs tx msg fence first hp owns old fresh warm RT Pre H Gr a C)ltac:(lia)BsA BsW Ord Names Dm Bm(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Lt&Ixt).
pose proof Lt as(ht&at0&bt0&Xt&_&_&_&_&_&_&_&RCt&_).
pose proof(Yed t bs pl rows n bo arr tx log buf ws dir floor packet(w2n endp-w2n packet)msg fence first owns _ RCt)as Next.
split.
2:{ intros R;exact(YhiL entry t bs tx msg fence first owns hp top RT Pre R H Ht Sp1 ltac:(lia)Dm Bm(fun a Bound Hi=>Band a ltac:(lia)Hi)). }
split;[split;[exact Lt|split;[exact(conj Next Ixt)|split]]|].
- exact(Yvs entry t written second hp top Tb H Ht At(conj Sp1 Sp2)Dm Bm(fun a Wa Ha=>Band a ltac:(lia)Ha)Ord).
- intros a W;rewrite<-(Wt a W).
destruct(auth_band_cases start bs pl bo child msg tab a W)as[Wold|(EndA&SpA&DigA&NibA)];clear W;[rename Wold into W|].
2:{ apply Low;[exact SpA|lia]. }
destruct(Y5a child msg tab hp pl bo a Fr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)W)as[Fit|Up];[|exact(High _ Up)].
apply Band;[|exact Fit].
pose proof(w2n_lt hp)as Hlim.
destruct W as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
+destruct Early as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo by lia;lia.
+destruct Inside;lia.
+subst a.
destruct Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi;change(w2n hp<=scratchStart)in Cap.
rewrite Yo in Fit by(change(dimword 64)with 18446744073709551616;lia);lia.
+subst a;rewrite Yo by lia;lia.
+subst a;rewrite Yo by lia;lia.
+subst a;rewrite Yo by lia;lia.
+subst a;rewrite Yo by lia;lia.
- split;[exact(conj Next Ixt)|].
pose proof Cache as(w&item&owner&bytes&_&_&_&_&Work&Place&Live0&_).
destruct Work as(Front&_& (digits&Hp&Early) &_).
pose proof Live0 as(h0&Ptr&_&_&_&Name& (_&Slot) &_&Room&_).
assert(Below:forall a,w2n w<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory entry a).
{ intros a Lo Hi;apply Low;[lia|exact Hi]. }
pose proof(Names(strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
split.
+exact(proj2(packet_interval start entry t hp top bs pl rows n bo arr tx log buf msg fence first packet owns w H Ht At(conj Sp1 Sp2)Dm Bm(Names _(or_introl eq_refl))Ts World Name Below RT Cold Cache)).
+destruct(YV4 entry t bs tx msg fence first owns hp RT Pre H Q Dm Bm Ts(fun a Lo Hi=>Band a ltac:(lia)Hi))as(Storage&Rows).
split;[exact(conj Storage(ex_intro _ top(conj Ht(YhpE t tx hp top Rows Sp1))))|].
split.
*unfold Yl in*;rewrite High;[exact Link|].
destruct Fr as(Lo&Hi&_);change(w2n child+280<=2965299200)in Hi;change(w2n Yy)with scratchStart.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
*assert(Same:forall j,j<=168 ->Yl t msg j=Yl entry msg j).
{ intros j Hj;unfold Yl;apply Band;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
rewrite(Same 16 ltac:(lia)),(Same 32 ltac:(lia));auto.
Qed.
End Qck6.
Module Qck7.
Import Qcjs Q3B QWk Qck1 Qay Qcjh QU Qb2 Qcjo Q7O Qcjn Qau QQ Qad QcF Qao QN QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qag QQ QG QJ Qac Qae Qan QxB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qoq Qav Qcjq QEO Qcak Qyc QGy.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcjt QaQ QTe Qj5 Q5A Qat QWO Qa8.
Import Qck6 QJi Qbj7 Qd6 Qcw Qoq Qag Qav QlD Q3d QG Qab.
Import lemmas.
Local Abbreviation root:=(Yh guestFn_set_code).
Local Example hash_ws:keeps_key(strlit "ws")Ynv root=true.
Proof. vm_compute;reflexivity. Qed.
Theorem reserved_code_hash(start head s t:S) (child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab hp clen ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root s ->Yn s hp ->Ya s(strlit "code_len")clen ->evaluate(root,s)=(Some(panSem.Return ret),t) ->YH child ->owns(n2w 88)(w2n bs+80-88) ->owns(YD bs)64 ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written<=w2n second ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second(fun a=>(Yi6 pl bo a \/auth_band start bs a) \/YiR child msg tab a)child addresses Ex in let larger:=fun b len=>owns b len \/(b=hp/\len=32)in live owns s ->exists en fin,reached root s Yjj en/\ Ya en(strlit "h")hp/\Ya en(strlit "code_len")clen/\ (forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\ evaluate(Yjj,en)=(Some(panSem.Return ret),fin) /\Yj t=Yj fin/\ live larger en/\Yca 32 larger hp/\(Yc7 s tx ->Yc7 en tx) /\(loop_rollback bs tx log fence s ->loop_rollback bs tx log fence en).
Proof.
intros M Base Root H Clen Run Fr Pre KeyOwn BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw live larger Old.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof Old as((_& (Sc&_) & (hq&a0&b0&Hq&Al&Cap&_) &_) &_).
pose proof(YmI _ hq hp Hq H)as ->.
destruct(Yitp s t hp clen _ _ _ ret Ms H Cap Clen(YfrE start s M Base Root)Run)as(en&fin&Visit&Hh&Hc&Loc&Top&Span&AllNames&Dm&Bm&Keep&Eu&Back).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)k=FLOOKUP(globals s)k)by(intros k I;apply AllNames;cbn[List.In]in I|-*;tauto).
pose proof(Ymf hp(n2w 32))as Ate.
assert(World:FLOOKUP(globals en)(strlit "ws")=FLOOKUP(globals s)(strlit "ws")).
{ exact(proj2(Yai _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 Ms)hash_ws Visit)). }
destruct(reserved_sponge_frame start head s en child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp _ Ms H Top Ate ltac:(lia)(proj2 Span)Names World Dm Bm(fun a Lo Hi=>Keep a Lo(or_introl Hi))ltac:(intros a Up;apply Keep;[change(w2n YG)with 2701132496;change(w2n Yy)with 2952790016 in Up;lia|right;lia])Fr Pre BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw Old)as(Mid&Rows).
assert(Group:Y7 en bs tx msg fence first larger).
{ refine(Ygpm s en bs tx msg fence first hp _ owns 32 ltac:(lia)(proj1 Sc)Pre H Top Ate(proj1 Span)(proj2 Span) (Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))Dm Bm _).
intros a A B;apply Keep;[lia|now left]. }
exists en,fin;split;[exact Visit|split;[exact Hh|split;[exact Hc|split;[exact Loc|split;[exact Eu|split;[exact Back|split]]]]]].
- exact(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns written second _ child addresses Ex en larger Mid Group).
- split.
2:{ split;[exact Rows|].
intros(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
refine(fee_links_scratch s en bs tx log msg fence first hp _ owns(YD bs) (w2n pl)ltac:(lia)A B KeyOwn Pre(proj1 Sc)H Top ltac:(lia) (Names _(or_introl eq_refl)) (Names _(or_intror(or_introl eq_refl)))Dm Bm _ L _ Fee St).
- intros a Lo Hi _;apply Keep;[lia|now left].
- apply AllNames;do 4 right;now left. }
assert(Fit:w2n hp+32<=dimword 64)by(pose proof(w2n_lt Yy);change(dimword 64)with 18446744073709551616 in*;lia).
split;[exact Fit|].
intros x(j&Jj& ->);exists hp,32;split;[right;auto|unfold YC].
rewrite(YoB hp 32 j Fit Jj).
apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia.
Qed.
End Qck7.
Module Qck8.
Import Qck1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QJ Qaf QY QQ Qao QbLt QJi QcV Qsy QbB QU QaA QBz.
Import asm.
Import extra.
Import Q6o QbLv Qbs Qab QZ Qsy QU Qac Qad Qae.
Import Parameters.
Import QbLw.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qoq Qag Qav.
  Local Example updates_ws:keeps_key(strlit "ws")Ynv Yfr2=true.
Proof. vm_compute;reflexivity. Qed.
Section UpdatesHigh.
Context {F:Type}(s:state 64 F)(P:state 64 F->Prop)(tx ptr n hash:word 64).
Local Abbreviation root:=Yjj.
Hypothesis M:mapped s.
Hypothesis Same:forall x y,mapped y ->Yj y=Yj x ->P x ->P y.
Hypothesis Heap:forall x,P x ->exists hp,Yn x hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yy.
Hypothesis Transfer:forall x y hp top,mapped x ->table_heap_frame x y hp top ->FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") -> (forall k,List.In k[strlit "bal_accounts";strlit "bal_idx_accts";strlit "journal_n"] ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) -> (forall a,scratchStart<=w2n a ->memory y a=memory x a) ->P x ->P y.
Hypothesis Publish:forall x y v tab desc,reached root s(Yh guestFn_jset)x ->Ya x(strlit "t")tab ->Ya x(strlit "key")hash ->Ya x(strlit "value")desc ->Yl x tx 48=Word tab ->P x ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),y) ->P y.
Hypothesis Account:forall b x y v,(b=Yh guestFn_get_account \/b=Yh guestFn_modify_state_commit) ->reached root s b x ->(forall key,Ya s(strlit "addr")key ->Ya x(strlit "addr")key) ->P x ->evaluate(b,x)=(Some(panSem.Return v),y) ->P y.
Theorem Yitt t ret:FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Ya s(strlit "h")hash ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")n ->evaluate(root,s)=(Some(panSem.Return ret),t) ->P s ->P t.
Proof.
intros Ts Hash Code Len Run Ps.
set(g:=If Y7t YI7 panLang.Skip).
set(q:=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]Yfr2).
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
{ eapply reached_child;[exact Guard|];pose proof(branch_run Y7t YI7 panLang.Skip s flag V)as B.
destruct(bool_decide(flag=n2w 0))eqn:Is;[apply bool_decide_spec in Is;contradiction|exact B]. }
destruct(Heap s Ps)as(hp&H&Al&Max).
destruct(Yfr5 s u hp tx hash ptr n M H Max Ts Hash Code Len Install)as(x&fin&v&tab&Visit&T&K&Val&Slot&Fm&G&Ev&Back&Hi).
assert(HS:w2n Yy<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
apply(Same fin u(YI _ _ _ _ Test M)Back).
exact(Publish x fin v tab hp(reached_trans _ _ _ _ _ _ Site Visit)T K Val Slot(Transfer s x _ _ M Fm ltac:(apply G;discriminate)ltac:(intros k[<-|[<-|[<-|[]]]];apply G;discriminate)(fun a0 A0=>Hi a0 ltac:(lia))Ps)Ev). }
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
destruct(Yitq c last hp hash ret(path_mapped _ _ _ _ M Body)Ptr Al Max Hc E)as(x&fin&v&Visit&Addr&Fresh&Frame&Keys&Exec&Back&Hi).
eapply(Same fin);[exact(YI _ _ _ _ Run M)|exact Back|].
exact(Account _ x fin v(or_intror eq_refl) (reached_trans _ _ _ _ _ _ Body Visit) (fun key K=>Addr key(Ac key K)) (Transfer c x _ _(path_mapped _ _ _ _ M Body)Frame(proj2(Yai _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1(path_mapped _ _ _ _ M Body))updates_ws Visit))Keys Hi Pc)Exec).
Qed.
End UpdatesHigh.
End Qck8.
Module Qck9.
Import Qcjs Q3B QWk Qay Qcjh QU Qb2 Qcjo Q7O Qcjn Qau QQ QcF Qao QN QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQ QG QJ QY Qac Qae Qan QxB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcjq QEO Qcak Qyc QGy.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcjt QTe Qj5 Q5A QZ Qa8.
Import Qck6 QJi Qd6 QlD QG Qab.
Import lemmas.
Local Abbreviation root:=(Yh guestFn_set_code).
Import Qck7 Qck8 Qkf Qbs.
Theorem reserved_set_code(start head s t:S) (child:word 64) (written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet endp msg fence first:word 64)(owns addresses Ex:word 64->N->Prop)tab hp clen ptr ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root s ->Yn s hp ->Ya s(strlit "code_len")clen ->evaluate(root,s)=(Some(panSem.Return ret),t) ->YH child ->owns(n2w 88)(w2n bs+80-88) ->owns(YD bs)64 ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->w2n bs<=w2n written ->w2n written+88<=w2n second ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n bo ->w2n bo+72<=w2n tx ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n written ->let live:=fun R=>reserved_loop_live start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first R written second(fun a=>(Yi6 pl bo a \/auth_band start bs a) \/YiR child msg tab a)child addresses Ex in let larger:=fun b len=>owns b len \/(b=hp/\len=32)in Ya s(strlit "code")ptr ->owns fence(w2n first-w2n fence) ->let Q:=fun x=>live larger x/\Yc7 x tx in(forall en x y v dst desc,reached root s Yjj en ->reached Yjj en(Yh guestFn_jset)x ->Yca 32 larger hp ->Ya x(strlit "t")dst ->Ya x(strlit "key")hp ->Ya x(strlit "value")desc ->Yl x tx 48=Word dst ->Q x ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),y) ->Q y/\(loop_rollback bs tx log fence x ->loop_rollback bs tx log fence y)) -> (forall b x y v,(b=Yh guestFn_get_account \/b=Yh guestFn_modify_state_commit) ->reached root s b x ->(forall key,Ya s(strlit "addr")key ->Ya x(strlit "addr")key) ->Q x ->evaluate(b,x)=(Some(panSem.Return v),y) ->Q y/\(loop_rollback bs tx log fence x ->loop_rollback bs tx log fence y)) ->live owns s ->Yc7 s tx ->(live owns t/\Yc7 t tx) /\(loop_rollback bs tx log fence s ->loop_rollback bs tx log fence t).
Proof.
intros M Base Root H Clen Run Fr Pre KeyOwn BsA ArrF BsW Ord Sp Pl Bo Bt Mt Tw live larger Code Own Q0 Publish Account Old Rd.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(reserved_code_hash start head s t child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first owns addresses Ex tab hp clen ret M Base Root H Clen Run Fr Pre KeyOwn BsA ArrF BsW ltac:(lia)Sp Pl Bo Bt Mt Tw Old)as(en&fin&Visit&Hh&Hc&Loc&Eu&Back&Jen&Words&Rows&TrackEn).
pose proof(path_mapped _ _ _ _ Ms Visit)as Men.
set(Track:=loop_rollback bs tx log fence).
set(Q:=fun y=>Q0 y/\(Track s ->Track y)).
assert(Same:forall x y,mapped y ->Yj y=Yj x ->Q x ->Q y).
{ intros x y My E((Jx&Rx) &TrackX).
assert(Mx:mapped x)by(change(mapped(Yj x));rewrite<-E;exact My).
split.
2:{ intros First;destruct(TrackX First)as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
exact(same_journal bs msg tx log fence first larger L x y(proj1(proj1(proj1(proj2 Jx)))) (or_introl Own) (f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Fee St). }
split;[|change(Yc7(Yj y)tx);rewrite E;exact Rx].
exact(reserved_loop_same start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first larger written second _ child addresses Ex(or_introl Own)Ord Fr x y Mx(f_equal(fun z=>(memory z,globals z))E)(f_equal memaddrs E)(f_equal be E)Jx). }
assert(Ts:FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx)).
{ pose proof(proj1(proj1(proj1(proj2 Jen))))as(h1&_&_&_&_&_&_&_&_&_&_&_&_&Gts&_);exact Gts. }
assert(CodeEn:Ya en(strlit "code")ptr).
{ unfold Ya in*;rewrite Loc;[exact Code|discriminate|discriminate]. }
assert(End:Q fin).
{ assert(AddrEn:forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key).
{ intros key K;unfold Ya in*;rewrite Loc;[exact K|discriminate|discriminate]. }
assert(Next:forall x y,Q x ->(Q0 y/\(Track x ->Track y)) ->Q y)by(intros x y(_&Tx) (Ly&Ty);exact(conj Ly(fun Old0=>Ty(Tx Old0)))).
refine(Yitt en Q tx ptr clen hp Men Same _ _(fun x y v dst desc R T K V Sx Qx E=>Next x y Qx(Publish en x y v dst desc Visit R Words T K V Sx(proj1 Qx)E)) (fun b x y v Kind R Inh Qx E=>Next x y Qx(Account b x y v Kind(reached_trans _ _ _ _ _ _ Visit R)(fun key K=>Inh key(AddrEn key K))(proj1 Qx)E))fin ret Ts Hh CodeEn Hc Eu(conj(conj Jen(Rows Rd))TrackEn)).
- intros x((((_&_& (h0&a0&b0&H0&Al0&Cap0&_) &_) &_) &_) &_);exists h0;exact(conj H0(conj Al0 Cap0)).
- intros x y h0 top Mx Fm World Nm High((Jx&Rx) &J0).
assert(Names:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals y)key=FLOOKUP(globals x)key).
{ intros key[<-|[<-|[<-|[<-|[]]]]];[exact(table_block_pointer _ _ _ _ Fm)|exact(table_transaction_pointer _ _ _ _ Fm)|apply Nm;left;reflexivity|apply Nm;right;left;reflexivity]. }
destruct(reserved_sponge_frame start head x y child written second bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first larger addresses Ex tab h0 top Mx(table_heap_before _ _ _ _ Fm)(table_heap_after _ _ _ _ Fm)(table_heap_aligned _ _ _ _ Fm) (proj1(table_heap_span _ _ _ _ Fm))(proj2(table_heap_span _ _ _ _ Fm))Names World(table_memory_domain _ _ _ _ Fm)(table_byte_order _ _ _ _ Fm) (fun a _=>table_older_words _ _ _ _ Fm a)High Fr(or_introl Pre)BsA ArrF BsW ltac:(lia)Sp Pl Bo Bt Mt Tw Jx)as(Jy&Ry).
split;[exact(conj Jy(Ry Rx))|].
intros First;destruct(J0 First)as(A&B&L&Fee&St).
refine(conj A(conj B(conj L _))).
exact(fee_links_outside_message x y bs tx log msg fence first h0 top larger(proj1(proj1(proj1(proj2 Jx)))) (or_introl Own) (table_heap_before _ _ _ _ Fm)(table_heap_after _ _ _ _ Fm)(proj1(table_heap_span _ _ _ _ Fm)) (table_block_pointer _ _ _ _ Fm)(table_transaction_pointer _ _ _ _ Fm) (table_memory_domain _ _ _ _ Fm)(table_byte_order _ _ _ _ Fm) (fun a Bound _=>table_older_words _ _ _ _ Fm a Bound)L(Nm _(or_intror(or_intror(or_introl eq_refl))))Fee St). }
destruct(Same fin t(YI _ _ _ _ Run Ms)Back End)as((Lt&Rt) &Jt).
split;[|exact Jt].
split;[|exact Rt].
refine(reserve_loop start head bs pl rows n bo arr tx log buf ws dir floor packet endp msg fence first larger written second _ child addresses Ex t owns Lt _).
exact(Yd3 t bs tx msg fence first larger owns(fun _ _ O=>or_introl O)(proj1(proj1(proj1(proj2 Lt))))).
Qed.
End Qck9.
Module QckA.
Import Q7O QcEH Qb4F Qcjt QcHH.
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
Import Qas Qau QoN Qat Qfw Qae QaT Qa8 QQ QN QT QJ QZ QaP QaQ QaE Qit QdB Qb3M QcB Qab Qb4F QIq QHR Qaa Qad.
Import panLang.
Import Q5S QE7 Qbs Qaa.
Import QNX Qkf Qb3 QcD QmC QoA Qhc QwE Qyc Qfg Qdv QbLe QvW.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Opaque evaluate Yi guestAst.
Import Qcal QcGr Qj5 Q7L.
Local Abbreviation move:=(Yh guestFn_move_ether).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import QEO Qcaq QGy Qfr Qg8 Qao.
Section Transfer.
Variables(start:S) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Live:=(live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Variables(ev:word 64)(addresses:word 64->N->Prop).
Local Abbreviation P:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns ev addresses).
Local Abbreviation Scan:=(fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbI u msg).
Theorem loop_journal_data(s t:S)hp top cnt:mapped s ->Yn s hp ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->globals t=(globals s|+(strlit "heap_ptr",ValWord top))|+(strlit "journal_n",ValWord cnt) ->memaddrs t=memaddrs s ->be t=be s ->YSV s t hp top log ->YH ev ->owns log YP ->YbX bs tx log bo arr floor ->P s ->Scan t ->P t/\(Yc7 s tx ->Yc7 t tx).
Proof.
intros M Ptr Al Span Gl Dom Byte Write Fr Owned(BL&LB&BA&AT&AF) ((Sc&_) &Cache& (Storage&cap&Hcap&Account) &Link& (src&From&Src) &dst&To&Dst)St.
pose proof(proj1 Sc)as Tables.
pose proof Tables as(h0&_&_&_&H0&_&_&_&Tx&Fm&Mf&Fp&_).
pose proof(eq_trans(eq_sym H0)Ptr)as Eq0;injection Eq0 as ->.
pose proof(eq_trans(eq_sym Hcap)Ptr)as Ec;injection Ec as ->.
assert(After:Yn t top)by(unfold Yn;rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
assert(Ts:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
assert(Old:Yyo s t hp log)by(intros a Ha;exact(Write a(or_introl Ha))).
split.
2:{ intros R;refine(YhjO s t bs tx msg fence first owns log YP hp top Tables Owned ltac:(lia)ltac:(lia)R Ptr After(proj1 Span)Dom Byte _).
intros a Ha Hole;apply Old;lia. }
split;[exact St|split].
2:{ destruct(YepV s t bs tx msg fence first owns hp log hp Tables Ptr Owned ltac:(lia) (N.le_refl _)Storage Account Ts Dom Byte Old)as(Empty&Ready).
split;[exact(conj Empty(ex_intro _ top(conj After(YhpE t tx hp top Ready(proj1 Span)))))|].
split.
- unfold Yl;rewrite Write;[exact Link| |];destruct Fr as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(w2n hp<=w2n top<=scratchStart)in Span;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- assert(Same:forall j,j<=168 ->Yl t msg j=Yl s msg j).
{ intros j Hj;unfold Yl;apply Old;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
rewrite(Same 16 ltac:(lia)),(Same 32 ltac:(lia));split;[exists src|exists dst];auto. }
destruct Cache as((w&item&Gaps&Place&Live0&Journal&Group) & (u&q&other&bytes&Region&MsgGap&Own&End&Work&Placed&L&Gap&Apart&Extra)).
destruct(live_cache_unique s w item u q Live0 L)as(-> & ->).
set(X:=Ynn w item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
set(R:=fun b len=>owns b len \/X b len \/other b len).
assert(Full:Y7 s bs tx msg fence first R).
{ exact(YiT s bs tx msg fence first owns _ Tables(YiT s bs tx msg fence first X other Group Extra)). }
pose proof Live0 as(h&H&A&Max&Base&Ready).
pose proof Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Fit&_).
pose proof Ready as(_& (_&Slot) &_&Size&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
set(watch:=fun a=>w2n w<=w2n a/\exists b len,R b len/\YC b len a/\ ~(w2n log<=w2n a<w2n log+YP)).
pose proof(eq_trans(eq_sym H)Ptr)as Eh;injection Eh as ->.
assert(New:Y7 t bs tx msg fence first R).
{ refine(YXq s t bs tx msg fence first hp top R log Full Ptr After Al Span BL ltac:(lia)(or_introl Owned)_ Ts Dom Byte Old).
rewrite Gl,!FLOOKUP_UPDATE;reflexivity. }
assert(Keep:forall a,watch a ->memory t a=memory s a).
{ intros a(_&b&len&O& (Low&High) &Away);apply Old;[|exact Away].
destruct Full as(h1&_&_&_&H1&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof(eq_trans(eq_sym H1)Ptr)as Eq1;injection Eq1 as ->.
destruct(Bounds b len O);lia. }
pose proof(proj1 Span)as Grow;pose proof(proj2 Span)as Limit.
assert(Stable:Ych t w bs).
{ exists lo,hi;split;[exact Min|].
apply(YrK s t w bs lo hi(Yq item)Forest Eq Size).
intros a Low High;apply Keep;split;[lia|];exists(n2w 88),(w2n bs+80-88).
split;[right;left;left;apply YkW|].
unfold YC;change(w2n(n2w 88:word 64))with 88.
assert(88<=w2n w)by(change sourceBase with 2701131776 in Base;lia).
split;[split|];lia. }
assert(Cache:Yaz t w item).
{ exists top;refine(conj After(conj Al(conj Limit(conj Base _)))).
refine(YiZ s t hp top w item Ready Grow ltac:(rewrite Gl,!FLOOKUP_UPDATE;reflexivity)Dom Byte _).
intros b len a Reg C;apply Keep;split.
{ destruct C as(Low&_);destruct Reg as[(-> & ->)|Seg];[lia|].
pose proof(Yt3 s hp item(proj2(proj2(proj2(proj2 Ready))))b len Seg);lia. }
exists b,len.
split;[right;left;now right|split;[exact C|]].
unfold YC in C;destruct Reg as[(-> & ->)|Seg];[lia|].
destruct(Gap b len Seg);lia. }
split.
+exists w,item;exact(conj Gaps(conj Stable(conj Cache(conj Journal(Yd3 t bs tx msg fence first R X(fun _ _ O=>or_intror(or_introl O))New))))).
+exists w,item,other,bytes;split;[exact Region|split;[exact MsgGap|]].
exact(conj Own(conj End(conj Work(conj Stable(conj Cache(conj Gap(conj Apart(Yd3 t bs tx msg fence first R other(fun _ _ O=>or_intror(or_intror O))New)))))))).
Qed.
End Transfer.
End QckA.
