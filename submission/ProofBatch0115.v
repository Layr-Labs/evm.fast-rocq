From Candidate Require Import ProofBatch0104 ProofBatch0103 ProofBatch0105 ProofBatch0114 ProofBatch0068 ProofBatch0023 ProofBatch0079 ProofBatch0080 ProofBatch0007 ProofBatch0002 ProofBatch0057 ProofBatch0000 ProofBatch0040 ProofBatch0046 ProofBatch0072 ProofBatch0039 ProofBatch0093 ProofBatch0067 ProofBatch0078 ProofBatch0076 ProofBatch0074 ProofBatch0013 ProofBatch0024 ProofBatch0012 ProofBatch0070 ProofBatch0020 ProofBatch0047 ProofBatch0053 ProofBatch0054 ProofBatch0003 ProofBatch0055 ProofBatch0001 ProofBatch0112 ProofBatch0006 ProofBatch0060 ProofBatch0059 ProofBatch0065 ProofBatch0069 ProofBatch0077 ProofBatch0034 ProofBatch0052 ProofBatch0009 ProofBatch0051 ProofBatch0044 ProofBatch0011 ProofBatch0028 ProofBatch0063 ProofBatch0049 ProofBatch0018 ProofBatch0036 ProofBatch0071 ProofBatch0111 ProofBatch0062 ProofBatch0088 ProofBatch0089 ProofBatch0073 ProofBatch0056 ProofBatch0021 ProofBatch0014 ProofBatch0085 ProofBatch0095 ProofBatch0090 ProofBatch0029 ProofBatch0075 ProofBatch0061 ProofBatch0037 ProofBatch0035 ProofBatch0010 ProofBatch0038 ProofBatch0032 ProofBatch0026 ProofBatch0113 ProofBatch0019 ProofBatch0058 ProofBatch0092 ProofBatch0091 ProofBatch0025 ProofBatch0087 ProofBatch0083 ProofBatch0097 ProofBatch0045 ProofBatch0098 ProofBatch0094 ProofBatch0096 ProofBatch0100 ProofBatch0102 ProofBatch0086 ProofBatch0084 ProofBatch0066 ProofBatch0082 ProofBatch0064 ProofBatch0004 ProofBatch0101 ProofBatch0022 ProofBatch0081 ProofBatch0043 ProofBatch0005 ProofBatch0107 ProofBatch0099 ProofBatch0109 ProofBatch0108 ProofBatch0110.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From InitE.Guest Require Ast HostMemory.
From Galette.cakeml.pancake Require panLang.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
Module Qc9Z.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qqb QyE QbpP Qbpn QNV QfA Qag QzB QJ Qab QaQ QN Qar QnX QcA.
Open Scope N_scope.
Import Ast.
Local Opaque guestAst Yi.
  Lemma Yhat {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:YkK s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->forall b len,X b len ->YU b len packet 96.
Proof.
intros((_&hp&parts&records&zones&old&fresh&index&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& ((origin&registry&regions&Inv&_) &_)) &_) &_)b len J.
destruct Inv as((_&Sep&_) &_&_&_&_&Out&_).
exact(proj1(proj2(proj2(proj2(Sep b len J))))packet 96 Out).
Qed.
Definition Yhau {F}(mid s:state 64 F)bs pl tx msg fence first X:=88<=w2n pl/\exists ws item,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws) /\ Yhy s ws bs pl msg X item/\ YZ s bs tx msg fence first(YdI msg item).
Import Qtr.
Definition Yhav(X:word 64->N->Prop)sources(p:word 64)k:=X p k/\forall q l,Ydd sources q l ->YU q l p k.
Lemma Yhaw {F}(mid s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources:YS3 mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->Yhau mid s bs pl tx msg fence first(Yhav X sources).
Proof.
intros(L&ws&item&W&Data&Peer&Rt&_).
split;[exact L|exists ws,item;split;[exact W|split;[|exact Rt]]].
refine(YwM s ws bs pl msg X _ item Data _).
intros p k High J;split;[exact J|].
intros q l S;exact(proj1(Peer p k High)q l(or_introl S)).
Qed.
Lemma Yhax {F}(b mid s final:state 64 F)bs pl tx msg fence first X:code b=Yi ->reached Ybp b YbH mid ->evaluate(Ybp,b)=(None,final) ->Yl final=Yl s ->Yhau mid s bs pl tx msg fence first X ->Yh1v final bs pl tx msg fence first X.
Proof.
intros C At Run E(L&ws&item&W&Data&Rt).
apply(Yh1y s final bs pl tx msg fence first X E).
split;[exact L|exists ws,item;split;[|exact(conj Data Rt)]].
rewrite(proj2(Yaj _ _(proj1 decoder_keeps_ws)Ybp b _ _ C ltac:(vm_compute;reflexivity)At))in W.
rewrite<-(f_equal(@globals 64 F)E:globals final=globals s).
rewrite(Yap _ _(proj1 decoder_keeps_ws)(Ybp,b)C ltac:(vm_compute;reflexivity)_ _ Run);exact W.
Qed.
End Qc9Z.
Module Qc9a.
Import Qqx QJw Qbpn QeY Qbpm Qaa Qlr Qb7Z QboW Qew QU QGF QUd Qno QwL QW2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q6l QQ QG QY Qab Qac QT QJ Qp8 Qb7 Qay Qeg Qa9 Qah.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qc4C Qb7R QaC Qat QbS QU QbT QfA QcA QfD SiteTracker Qaa QJ.
Import alignment.
Import Qc4D QAg QgI QboP QUh QauL Qew QcR Qan Qai.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import Qc4E Qc4F.
Import panLang.
Import Qc4G QfC Qag QAg QaT.
Local Abbreviation YHu:=(While outer_guard YcB).
Import QCx QL7 Qau Qar Qae.
Import Qc4Y Qc4Z QzN QDm QwL Qk3.
  Import QboW QCr Qc4c QwX QtL Qah Qew Qai QzB.
Import list.
Import pan_commonProps.
Import Qay Qan QeW Qau Qar Qfq Qae QaC QaT Qa7 QU QY QQ QT QJ QaP Qiq Qdr Qat.
Import Base.
Import words alignment.
Import QT QU Qiq QQ Qab QJ Qar Qae Qa7 QayV Qag Qlr.
Import QbS QaC ProtectedGlobal Qac Qaa.
Import QaP QG QgI QfA Qat QwL Qbow Qb7Z QzN Qbos Qk3.
Import QJv Quu Qay QzB QAg QwX Qvp Qtr.
Import QCe Qc5U QCr Qau.
  Import Qc8p QNV Qbq3 QXf Qc9Y QnX.
  Import Qc5V Qc3g Qxr Qb9Q QgN Qc9Z Qm9 Q3w QUd.
Theorem Yhay input ctxt s0 k out(sys:state 64 HostMemory.HostMemory)en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(wanted:word 64->Prop)(seed:word 64->N->Prop)hp0 outer sources(len0:N):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YPq u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Ydf u bs tx buf arr msg owns X in let Inv:=fun u=>(Tables u/\YbG u msg) /\YnW b u tx/\forall a,wanted a ->memory u a=memory b a in let InvX:=fun(x u:state 64 HostMemory.HostMemory)=>(Tables u/\YbG u msg) /\YnW x u tx/\forall a,wanted a ->memory u a=memory x a in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out Yba en ->reached Yba en Ybp b ->w2n(YD bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yal bs tx ->w2n(YD bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YD bs)+52<=w2n bo ->w2n bo+72<=dimword 64 -> (forall a,wanted a ->104<=w2n a/\w2n a+8<=floor) -> (forall a,wanted a ->(88<=w2n a/\w2n a+8<=w2n bs) \/Ygt pl bo a) ->sourceBase<=w2n msg ->Tables b ->FLOOKUP(globals b)Ybt=Some(ValWord buf) ->FLOOKUP(globals b)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbG b msg -> (forall a,wanted a ->Yfd owns lo bs arr buf a) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock final ->YjC b bs tx buf arr ->YeZ b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Yba en ->FLOOKUP(globals sys)Ybt=Some(ValWord buf) ->w2n bs+80<=w2n(YD bs) ->w2n bo+72<=floor ->YvV b bs ->YhW b tx hp0 outer sources ->YhC b hp0 sources seed -> (forall p k,Ydd sources p k ->w2n fence<=w2n p/\ w2n p+k<=w2n fence+len0) ->YbD b msg ->w2n msg+176<=w2n fence+len0 ->YjT b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence len0(Ydd sources) ->Yh1w b fence ->(forall hp,Yn b hp ->w2n hp<=w2n fence+len0) -> (wanted(pl+n2w 48)%w/\ Yh1v b bs pl tx msg fence first seed/\ forall(_:exists v,Ygm sources v),YhYd b bs pl msg sources/\ forall mid,reached Ybp b YbH mid ->let Loop:=fun X u=>YkK u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Done:=fun u=>((exists X,Loop X u/\Ydf u bs tx buf arr msg owns X/\YhC u hp0 sources X/\YlS u bs bo buf(Ydd sources) /\YjC u bs tx buf arr) /\YbG u msg) /\YmW b u tx wanted/\Yj4 mid u tx in(forall s X,reached YbH mid(Yh guestFn_idx_start_storage)s ->Done s ->Ymh s msg ->Loop X s ->Ydf s bs tx buf arr msg owns X ->YS3 mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->FLOOKUP(globals s)Ybt=Some(ValWord buf) -> (forall addr,Ya s(strlit "addr")addr ->YnD s tx addr) ->YUA start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X(YvB s sources) /\ forall t v,evaluate(Yh guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->Loop(Yg0 s t X)t ->Ydf t bs tx buf arr msg owns(Yg0 s t X) ->YhC t hp0 sources(Yg0 s t X) ->YS3 mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(Yg0 s t X)sources)) ->evaluate(Ybp,b)=(None,final) -> (exists Z,YkK final bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Z/\ Yh1v final bs pl tx msg fence first(Yhav Z sources) /\ YhC final hp0 sources Z/\YhW final tx hp0 outer sources/\ Ydf final bs tx buf arr msg owns Z/\YXm final bs tx sources/\ YlS final bs bo buf(Ydd sources)) /\ (YcM b bs ->YcM final bs) /\Yoo b bs bo arr tx buf lo final/\(forall a,YA tx 72 a ->memory final a=memory b a) /\YmW b final tx wanted/\Ylv final dir/\Ymh final msg/\YhZx final bs.
Proof.
intros owns Reg Tables Inv InvX D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib lo L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor SysR SiteS BufKey BsKey BoFloor Emp Dir0 Rows0 Inside Warm Fit Seed Ceiling Limit0(WantedPl&InitCache&Sites0)Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
set(Need:=fun a=>wanted a \/ (lo<=w2n a/\Yh1s pl bs a)).
assert(Sp:104<=lo)by(unfold lo;change(w2n YG)with 2701132496;lia).
assert(RangeN:forall a,Need a ->104<=w2n a/\w2n a+8<=floor).
{ intros a[W|(L0&_&E)];[exact(Range a W)|lia]. }
assert(SelN:forall a,Need a ->(88<=w2n a/\w2n a+8<=w2n bs) \/Ygt pl bo a).
{ intros a[W|(L0&_&E)];[exact(Selected a W)|left;lia]. }
assert(WordsN:forall a,Need a ->Yfd owns lo bs arr buf a).
{ intros a[W|(L0&E)];[exact(Words a W)|].
exact(Yh1t bs pl rows n bo arr tx log buf fence first packet stop lo a ltac:(lia)L0 ltac:(lia)E). }
destruct(Yh1x b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first len0 seed(Ydd sources)True Seed Ceiling Limit0(fun _=>InitCache))as(Extra&Joined&InsideEx&Bind).
set(AllParts:=fun p k=>Ydd sources p k \/Extra p k).
assert(AllInside:forall p k,AllParts p k ->w2n fence<=w2n p/\ w2n p+k<=w2n fence+len0).
{ intros p k0[J|J];[exact(Inside p k0 J)|exact(InsideEx p k0 J)]. }
destruct(YhTd input ctxt s0 k out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib Need seed len0 AllParts D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend RangeN SelN Msg Init KB Nib L F I Before Hi Align Stable WordsN U P Cut Cb Rb BoArr88 ArrBuf ArrFloor AllInside Warm Fit Joined Run)as(mid&TailS& (((Facts&Sep) &Dsc&KeepN) &LinkMid&WarmMid&Src&SnapMid&Em&CarryMid&TxMid) &Empty&LastS).
pose proof(fun a(W:wanted a)=>KeepN a(or_introl W))as Keep.
destruct LastS as(endTail&returnTail&Eval&Exit&Clock).
destruct Facts as(Y&Ext& (RegisteredMid&NamedSpan&SepMid&ReadMid&CoverMid) &WorkMid).
assert(HeadFloor:Y2y mid bs).
{ intros hp ix Pt Named Rd;pose proof(proj1(NamedSpan hp ix Pt Named Rd(Yq ix)88(or_introl(conj eq_refl eq_refl))));lia. }
pose proof Src as(Slab&RtAll&KeepAll&Kai).
pose proof(Yet mid bs tx msg fence first(fun p k=>owns p k \/Ydd sources p k)_ RtAll ltac:(intros p k0[J|J];[now left|right;now left]))as Rt.
assert(Kept:Ycd(Ydd sources)b mid)by(intros p k0 a J;exact(KeepAll p k0 a(or_introl J))).
pose proof Rt as(_&_&_&_&_&_&_&_&_&_&_&_&_&TsMid&_).
pose proof(YL4 b mid tx hp0 outer sources Dir0 SnapMid TsMid)as Directory.
pose proof(YgH6 b mid hp0 sources seed Y Rows0(proj1 SnapMid) (proj1(proj2 SnapMid))Ext Kept)as InitialRows.
pose proof(source_peers mid bs tx msg fence first bo buf dir owns(Ydd sources)Rt NamedSpan Before Hi(fun p l S=>proj1(Inside p l S)))as GeometryMid.
assert(K88:88<=w2n(YD bs))by(unfold lo in L;change(w2n YG)with 2701132496 in L;lia).
pose proof(reached_trans _ _ _ _ _ _ SiteS(reached_trans _ _ _ _ _ _ Build TailS))as ToMid.
pose proof(YhTj mid bs tx msg fence first owns sources Rt(Em Emp))as St.
destruct(Bind Logic.I)as(ws0&item&W0&Data&EqExtra).
pose proof(proj1 InitCache)as Lpl.
assert(Mb:=path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys Build))).
assert(Input:YmW b mid tx(Yh1s pl bs)).
{ split;[exact Dsc|].
pose proof(proj1(Words _ WantedPl))as Limit.
rewrite Yo in Limit by(pose proof(w2n_lt bs);lia).
intros a W;apply KeepN;right;split;[destruct W;lia|exact W]. }
assert(RowSeed:YhYd b bs pl msg sources).
{ destruct(classic(exists v,Ygm sources v))as[Used|NoneUsed].
- exact(proj1(Sites0 Used)).
- intros w q V Name Scan p len High c k0(r&Ir&Width&Seg).
exfalso;apply NoneUsed;exists(Yq r),r;exact(conj Ir(conj eq_refl Width)). }
assert(CacheMid:YS3 mid mid bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop Y sources).
{ refine(YhYr b mid bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop Y sources item len0 AllParts ws0 seed Src RegisteredMid NamedSpan Hi _ AllInside RowSeed Lpl W0 _ Data Ext(proj1 SnapMid)(proj1(proj2 SnapMid))Input).
- intros p k0 J;right;now rewrite EqExtra.
- rewrite(proj2(Yaj _ _(proj1 decoder_keeps_ws)Ybp b _ _(proj1 Mb)ltac:(vm_compute;reflexivity)TailS));exact W0.
}
assert(HdrMid:YbD mid msg ->Ymh mid msg).
{ destruct Rt as(hM&oM&fM&wM&_&_&_&_&TX&FM&_).
exact(Yh3i mid msg dir buf NamedSpan ltac:(lia)). }
assert(End:exists u Z,Ymh u msg/\YS3 mid u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop Z sources/\Yl final=Yl u/\ YkK u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Z/\ Ydf u bs tx buf arr msg owns Z/\YhC u hp0 sources Z/\ YlS u bs bo buf(Ydd sources) /\YXm u bs tx sources/\ (YcM b bs ->YcM u bs) /\Yoo b bs bo arr tx buf lo u/\(forall a,YA tx 72 a ->memory u a=memory b a) /\ YmW b u tx wanted/\Yj4 mid u tx).
{ destruct(classic(exists v,Ygm sources v))as[Used|NoneUsed].
2:{ destruct Directory as(Ts&Slot&Ready&Term).
destruct(Yf2r mid hp0 outer sources(proj1 Ready) (YeGp mid hp0 outer sources Ready Term))as(count&order&nodes&Count&_&_&Items).
assert(Zero:count=n2w 0).
{ destruct(N.eq_dec(w2n count)0)as[Z|NZ];[rewrite<-(n2w_w2n count),Z;reflexivity|].
destruct(Items(n2w 0)ltac:(change(w2n(n2w 0:word 64))with 0;lia))as(i&v&_&_&V).
exfalso;apply NoneUsed;exists v;exact V. }
subst count.
assert(Short:Yqh mid).
{ exists tx,(Yq outer);exact(conj Ts(conj Slot(proj2 Count))). }
exists mid,Y;split;[exact(HdrMid WarmMid)|split];[exact CacheMid|].
exact(conj(Empty Short)(conj(conj RegisteredMid(conj CoverMid(conj SepMid HeadFloor))) (conj WorkMid(conj InitialRows(conj GeometryMid(conj St(conj LinkMid(conj CarryMid(conj TxMid(conj(conj Dsc Keep)(YTi mid tx))))))))))). }
pose proof(Sites0 Used)as(_&SiteMid).
pose proof(SiteMid mid TailS)as Sites.
assert(AtEnd:=Yhas input ctxt s0 k sys mid endTail b b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo returnTail lower hp0 outer sources lo D SysR ToMid U P BufKey(conj(conj(ex_intro _ Y(conj(conj RegisteredMid(conj CoverMid(conj SepMid HeadFloor)))(conj WorkMid(conj InitialRows(conj GeometryMid(conj St(conj HdrMid(conj CacheMid(conj LinkMid(conj CarryMid TxMid))))))))))Sep)(conj(conj Dsc Keep)(YTi mid tx)))ltac:(lia)ArrFloor ltac:(unfold sourceBase;change(w2n YG)with 2701132496 in*;unfold lo in L;lia)ltac:(unfold lo in L;lia)ltac:(lia)BoFloor BOend Before Hi Align Words Directory K88 BO BoArr88 ArrBuf BsKey(fun s0' X0 Here Live Ts Work Payload=>Sites s0' X0 Here ltac:(destruct Live as(((X1&T1&W1&R1&G1&_&_&_&_& ((P1&_) &_)) &S1) &O1&N1);exact(conj(conj(ex_intro _ X1(conj T1(conj W1(conj R1(conj G1 P1)))))S1)(conj O1 N1)))ltac:(destruct Live as(((x1&_&_&_&_&_&HM&_) &_) &_);exact(HM WarmMid))Ts Work Payload)Eval ltac:(lia)).
destruct AtEnd as(((Z&Post&Work&RowsDone&GeoDone&StableDone&HeaderEnd&PayloadDone&LinkDone& (CarryDone&TxDone)) &StableZ) &Obs&Snap).
exists endTail,Z;split;[exact(HeaderEnd WarmMid)|split];[exact PayloadDone|].
exact(conj Exit(conj Post(conj Work(conj RowsDone(conj GeoDone(conj StableDone(conj LinkDone(conj CarryDone(conj TxDone(conj Obs Snap)))))))))). }
clear Exit Eval Clock endTail.
destruct End as(endTail&Z&Header&Protected&Exit&Post&Work&RowsDone&GeoDone&StableDone&LinkDone&CarryDone&TxDone&Obs&Snap).
pose proof(Y5o endTail final _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Z Exit Post)as LF.
pose proof(proj1(Yd6 final _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 LF)))as(hN&osN&fsN&wsN&_&_&_&_&_&_&_&_&_&TsN&_).
pose proof(YEv mid endTail final tx Exit Snap)as SnapN.
pose proof(Yhaw mid endTail bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop Z sources Protected)as CacheDone.
pose proof(Yhax b mid endTail final bs pl tx msg fence first(Yhav Z sources) (proj1 Mb)TailS Run Exit CacheDone)as FinalCache.
split;[exists Z;split;[exact LF|refine(conj FinalCache _);split;[exact(YUH endTail final hp0 sources Z Exit RowsDone)|split;[exact(YL4 mid final tx hp0 outer sources Directory SnapN TsN)|exact(conj(YxT endTail final bs tx buf arr msg owns Z Exit Work)(conj(YhTi endTail final bs tx sources Exit StableDone)(YXO endTail final bs bo buf _ Exit GeoDone)))]]]|split;[intro Link;exact(YnZ endTail final bs Exit(LinkDone Link))|split]].
- destruct CarryDone as(P1&R1&W1&B1);split;[exact(YNM endTail final bs tx buf arr Exit P1)|split;[exact(YqI endTail final bs _ Exit R1)|split]].
+intros y G Ly Ky;rewrite<-(W1 y G Ly Ky);exact(f_equal(fun z=>memory z y)Exit).
+intros off FitOff;rewrite<-(B1 off FitOff);exact(f_equal(fun z=>memory z(bo+n2w off)%w)Exit).
- split.
2:{ split;[exact(Yu2 b endTail final tx wanted Obs(YE0 endTail final tx wanted Exit))|].
assert(KeysEnd:FLOOKUP(globals endTail)(strlit "ws")=FLOOKUP(globals mid)(strlit "ws")).
{
rewrite<- (f_equal(@globals 64 HostMemory.HostMemory)Exit:globals final=globals endTail).
rewrite(proj2(Yaj _ _(proj1 decoder_keeps_ws)Ybp b _ _(proj1 Mb)ltac:(vm_compute;reflexivity)TailS)).
exact(Yap _ _(proj1 decoder_keeps_ws)(Ybp,b)(proj1 Mb)ltac:(vm_compute;reflexivity)_ _ Run). }
split.
2:{ split;[exact(Yh3h endTail final msg Exit Header)|].
exact(YhZz endTail final bs Exit(YhZy mid endTail bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop Z sources Protected KeysEnd)). }
apply(Yhaf endTail final dir Exit);split.
- exact(YhZw mid endTail bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop Z sources Protected KeysEnd ltac:(lia)ArrFloor).
- exact(Yhac mid endTail bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop Z sources Protected KeysEnd ltac:(lia)ArrFloor). }
intros a Ca;rewrite<-(TxDone a Ca);exact(f_equal(fun z=>memory z a)Exit).
Qed.
End Qc9a.
Module QB6.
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
Import QWX Qbk Qey QwS Qbh Qab QMw QaL QaQ Qar Qau Qlr QzN Qbov Qtr Qa0.
Open Scope N_scope.
  Definition YqN {F}(origin s:state 64 F)bs tx sources:=exists h os fs,List.Forall2(YaU s bs)block_rows os/\ List.Forall2(YaU s tx)tx_rows fs/\ (forall r,List.In r(os++fs) ->Ybj s h r) /\ (forall r,List.In r(os++fs) ->Yau(Ydd sources)r) /\Ycd(YRX bs tx(os++fs))origin s.
Lemma Yhaz {F}(origin s:state 64 F)bs tx sources h os fs:YqN origin s bs tx sources ->List.Forall2(YaU s bs)block_rows os ->List.Forall2(YaU s tx)tx_rows fs -> (forall r,List.In r(os++fs) ->Ybj s h r) -> (forall r,List.In r(os++fs) ->Yau(Ydd sources)r) /\ Ycd(YRX bs tx(os++fs))origin s.
Proof.
intros(h0&os0&fs0&B&T&R&Apart&Earlier)Bl Tr Ready.
assert(Eo:os0=os)by(exact(Ytw s h0 h bs _ _ _ B Bl(fun r I=>R r(in_or_app _ _ _(or_introl I)))(fun r I=>Ready r(in_or_app _ _ _(or_introl I))))).
assert(Ef:fs0=fs)by(exact(Ytw s h0 h tx _ _ _ T Tr(fun r I=>R r(in_or_app _ _ _(or_intror I)))(fun r I=>Ready r(in_or_app _ _ _(or_intror I))))).
subst os0 fs0;exact(conj Apart Earlier).
Qed.
Lemma Yhb0 {F}(origin s t:state 64 F)bs tx sources h os fs:YqN origin s bs tx sources ->List.Forall2(YaU s bs)block_rows os ->List.Forall2(YaU s tx)tx_rows fs -> (forall r,List.In r(os++fs) ->Ybj s h r) ->w2n bs+72<dimword 64 ->w2n tx+72<dimword 64 ->memaddrs t=memaddrs s ->be t=be s ->Ycd(YRX bs tx(os++fs))s t ->YqN origin t bs tx sources.
Proof.
intros St B T R LB LT D Byte Keep.
exists h,os,fs;split;[|split;[|split]].
- exact(Y6a s t bs _ _ 72 D LB Yh03(fun a C=>Keep bs 72 a(or_introl(conj eq_refl eq_refl))C)B).
- exact(Y6a s t tx _ _ 72 D LT YC9(fun a C=>Keep tx 72 a(or_intror(or_introl(conj eq_refl eq_refl)))C)T).
- exact(Yh04 s t h h bs tx _ D Byte(N.le_refl _)Keep R).
- destruct(Yhaz origin s bs tx sources h os fs St B T R)as(Away&Earlier).
split;[exact Away|].
intros b len a J C;exact(eq_trans(Keep b len a J C)(Earlier b len a J C)).
Qed.
Lemma Yhb1 {F}(origin s t:state 64 F)bs tx msg fence first owns X sources:YZ s bs tx msg fence first owns ->YjX s bs tx msg owns X ->memaddrs t=memaddrs s ->be t=be s ->Ycd X s t ->YqN origin s bs tx sources ->YqN origin t bs tx sources.
Proof.
intros(h&old&fs&ws&H&_&_&B&T&MF&Fst&Limit&_&_&Bl&Tr&W&Group&_)Cover D Byte Keep St.
specialize(Cover h old fs ws H Bl Tr W Group).
destruct(List.Forall2_app_inv_l _ _ Bl)as(os&tail&Bo&_& ->).
assert(Incl:forall r,List.In r(os++fs) ->List.In r(((os++tail)++fs)++ws)).
{ intros r I;apply in_or_app;left;apply in_app_or in I as[A|A];apply in_or_app;[left;apply in_or_app;now left|now right]. }
refine(Yhb0 origin s t bs tx sources h os fs St Bo Tr(fun r I=>proj1(proj1 Group r(Incl r I)))_ _ D Byte _);try(pose proof(w2n_lt h);lia).
intros b n a Owned C.
assert(Cell:YiD bs tx msg(((os++tail)++fs)++ws)a).
{ destruct Owned as[(-> & ->)|[(-> & ->)|(r&I&S)]].
- left;unfold YA in*;lia.
- right;left;exact C.
- right;right;right;exists r,b,n;exact(conj(Incl r I)(conj S C)). }
destruct(Cover a Cell)as(p&k&A&L);exact(Keep p k a A L).
Qed.
Lemma Yhb2 {F}(origin s t:state 64 F)bs tx sources:Yl t=Yl s ->YqN origin s bs tx sources ->YqN origin t bs tx sources.
Proof.
intros Frame(h&os&fs&B&T&R&Apart&Em). exists h,os,fs;split;[|split;[|split]].
- change(List.Forall2(YaU(Yl t)bs)block_rows os);now rewrite Frame.
- change(List.Forall2(YaU(Yl t)tx)tx_rows fs);now rewrite Frame.
- intros r I;exact(Yzp s t h r Frame(R r I)).
- split;[exact Apart|].
intros b len a J C;exact(eq_trans(f_equal(fun z=>memory z a)Frame)(Em b len a J C)).
Qed.
Lemma Yhb3 {F}(s:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)sources:YZ s bs tx msg fence first(fun b n=>owns b n \/Ydd sources b n) ->YqN s s bs tx sources.
Proof.
intros(h&old&fs&ws&H&_&_&_&_&_&_&_&_&_&Bl&Tr&_&Group&_).
destruct(List.Forall2_app_inv_l _ _ Bl)as(os&tail&Bo&_& ->).
assert(Incl:forall r,List.In r(os++fs) ->List.In r(((os++tail)++fs)++ws)).
{ intros r I;apply in_or_app;left;apply in_app_or in I as[A|A];apply in_or_app;[left;apply in_or_app;now left|now right]. }
exists h,os,fs;split;[exact Bo|split;[exact Tr|split]].
- intros r I;exact(proj1(proj1 Group r(Incl r I))).
- split;[|intros b len a J C;reflexivity];intros r I b n c k S;exact(proj2(proj1 Group r(Incl r I))b n c k(or_intror S)).
Qed.
End QB6.
Module Qc9b.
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
Import QaC QeY Qbk Qat QCr QZ QT QQm QbS QJU Qxr Qbou Qc9N QMW QwS Qbh Qcv QB6 QCB Qfi Qk3 QaL QaQ QN QUm Qau Qay QwL QzN Qtr Qb9M Quu Qae QdS Qcy.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yhb4 {F}(start s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 sources X(extra reserve:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let bytes:=w2n stop-w2n packet in YdW s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Yms X s dir packet) ->Ydf s bs tx buf arr msg owns X ->YqN start s bs tx sources ->YlS s bs bo buf(Ydd sources) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->owns bs 80 ->owns tx 72 ->88<=w2n(YD bs) ->w2n(YD bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->YeZ s bs arr ->Yb6 s tx ->YhC s hp0 sources X -> (forall r,List.In r sources ->w2n tx+72<=w2n(Yq r)) -> (forall r q,List.In r sources ->List.In q sources ->Yq r<>Yq q ->Yau(YV r)q) ->YZ s bs tx msg fence first extra -> (forall r,List.In r sources ->Yav r=32 ->Yau extra r) -> (forall b k,reserve b k ->88<=w2n b/\24<=k/\w2n b+k<=w2n tx) -> (forall h old,List.Forall2(YaU s bs)(block_rows++[YaJ])old -> (forall r,List.In r old ->YaC s h r) ->forall r,List.In r old ->Yau reserve r) ->exists hp old others,Yh1 s hp(fun b k=>merge_protected bs tx extra b k \/reserve b k)bs tx arr old others/\ (forall v,Ygm sources v ->Y3r others v).
Proof.
intros owns bytes Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields R Floor Pair Extra Sep Limits Prior.
destruct(YWP s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X Reg Work Order Front Small Before Fit)as(origin&registry&reg&ks&ns&ord&half&parts1&records1&zones1&hpt&row&st&Name&Size& (Live&_) &Ht&_&_&_&_&_&SlotRow&ReadyRow&_&_&_&_&_&RetRow&_).
destruct(Peers hpt row st Ht RetRow Name Size Live)as(End&_&ReadApart&_).
pose proof(Y0b s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(Yd6 s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as Begin.
pose proof(YH8 s bs tx msg fence first owns(fun _ _=>False)extra(Yet s bs tx msg fence first(fun b k=>owns b k \/False)owns(proj1 Reg)ltac:(intros b k[J|J];[exact J|contradiction]))Extra)as Combined.
destruct Reg as(_&top&parts&records&zones&os&fs&ix&Pt&_&Os&_&Gr&Strong&_).
pose proof Combined as(hp&old&fresh&warm&H&A&Max&BL&_&_&_&_&Bs&Ts&Old&Fresh&_&Group&ND&Bounds).
assert(Eh:hpt=hp)by(unfold Yn in Ht,H;rewrite H in Ht;now injection Ht);subst hpt.
assert(Et:top=hp)by(unfold Yn in Pt,H;rewrite H in Pt;now injection Pt);subst top.
assert(Eo:os=old).
{ refine(Ytw s hp hp bs _ os old Os Old _ _).
- intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))).
- intros r I;exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))). }
subst os.
assert(Rd:forall r,List.In r old ->YaC s hp r).
{ intros r I;exact(Strong r(in_or_app _ _ _(or_introl I))(or_introl I)). }
set(Rgn:=fun b k=>merge_protected bs tx extra b k \/reserve b k).
assert(Inc:forall b k,merge_protected bs tx extra b k ->owns b k \/False \/extra b k).
{ intros b k[[(-> & ->)|(-> & ->)]|[(-> & ->)|J]];[now left|now left| |now right;right].
left;left;left;left;right;right;right;right;right;split;reflexivity. }
assert(Avoid:forall r,List.In r(old++fresh) ->Yau(Ydd sources)r).
{ destruct(List.Forall2_app_inv_l _ _ Old)as(o1&o2&B1&B2& ->).
inversion B2 as[|spec r' sl ol Br Bnil];subst;inversion Bnil;subst.
assert(Er:r'=row).
{ apply(Ya8 s hp hp r' row(proj1(proj1 Group r' ltac:(apply in_or_app;left;apply in_or_app;left;apply in_or_app;right;left;reflexivity)))(YaQ s hp row ReadyRow)).
destruct Br as((_&S1) &_);destruct SlotRow as(_&S2);change(Yj s bs 72=panSem.Word(Yq r'))in S1;rewrite S1 in S2;now injection S2. }
subst r'.
assert(R1:forall r,List.In r(o1++fresh) ->Ybj s hp r).
{ intros r I;refine(proj1(proj1 Group r _));apply in_or_app;left;apply in_app_or in I as[J|J];apply in_or_app;[left;apply in_or_app;now left|now right]. }
pose proof(Yhaz start s bs tx sources hp o1 fresh St B1 Fresh R1)as(Gap&_).
intros r I;apply in_app_or in I as[J|J];[apply in_app_or in J as[J|[<-|[]]]|].
- exact(Gap r(in_or_app _ _ _(or_introl J))).
- exact ReadApart.
- exact(Gap r(in_or_app _ _ _(or_intror J))). }
assert(Sub:Ydc s hp(fun b k=>Rgn b k \/Ydd sources b k)(old++fresh)).
{ split.
- intros r I;destruct(proj1 Group r(in_or_app _ _ _(or_introl I)))as(G&Apart).
split;[exact G|intros b k c l[[O|P]|S]Seg].
+exact(Apart b k c l(Inc b k O)Seg).
+apply in_app_or in I as[J|J];[exact(Prior hp old Old Rd r J b k c l P Seg)|].
destruct(YhRE _ _ _ r Fresh J)as(spec&Ispec& ((_&Slot) &_)).
pose proof(Fields spec(Yq r)Ispec Slot).
pose proof(Yue s hp r c l G Seg).
destruct(Limits b k P)as(_&_&Cut);left;lia.
+exact(Avoid r I b k c l S Seg).
- intros r q I J;exact(proj2 Group r q(in_or_app _ _ _(or_introl I))(in_or_app _ _ _(or_introl J))). }
assert(U:List.NoDup(map Yq(old++fresh))).
{ rewrite map_app in ND;exact(proj1(YOm _ _ ND)). }
assert(Src:forall r,List.In r sources ->Yav r=32 ->Ybj s hp r/\w2n tx+72<=w2n(Yq r)).
{ intros r I W;split;[|exact(Floor r I)].
destruct(proj1(R r I W))as(B&Key&Str&Cont).
split;[exact B|split;[exact Key|split;[exact Str|]]].
destruct Cont as(Min&Ak&An&Ao&_&Shape).
split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[|exact Shape]]]]].
exact(proj1(proj2(proj2(End _ _(ex_intro _ r(conj I(conj W(or_intror(or_intror(or_intror(conj eq_refl eq_refl))))))))))). }
assert(Away:forall r,List.In r sources ->Yav r=32 ->Yau Rgn r).
{ intros r I W b k c l J Seg.
destruct(Src r I W)as(Ready&Lo).
pose proof(Yue s hp r c l Ready Seg).
destruct J as[J|P];[|destruct(Limits b k P)as(_&_&Cut);left;lia].
destruct J as[[(-> & ->)|(-> & ->)]|[(-> & ->)|E]].
- left;lia.
- left;lia.
- left;change(w2n(n2w 88:word 64))with 88;lia.
- exact(Sep r I W b k c l E Seg). }
assert(Wide:forall b k,Rgn b k ->88<=w2n b/\24<=k/\w2n b+k<=w2n hp).
{ intros b k[O|P];[exact(Bounds b k(Inc b k O))|].
destruct(Limits b k P)as(Lb&Lk&Cut).
destruct(Bounds tx 72(or_introl OT))as(_&_&Hi);lia. }
destruct(YhU4 s hp Rgn bs tx arr old fresh sources H A Max Bs Ts Old Fresh Rd Sub U Wide K L T(or_introl(or_introl(or_introl(conj eq_refl eq_refl))))(or_introl(or_introl(or_intror(conj eq_refl eq_refl))))Rows Fields Src Pair Away)as(others&Top&Cover).
exists hp,old,others;exact(conj Top Cover).
Qed.
End Qc9b.
Module Qc9c.
Import Qc96 QZ Qae Qc9M Qc5m Qfi Q9d.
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
Import QaC Qat QCr QZ QT Qdg QbS QQ Qc5l Qc9N QwS QJ QVX Qc9b QB6 QCB Qk3 QaQ QN Qau QG Qc5V Qay QwL Qvp Qtr Quu QdS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yhb5 {F}(initial s z:state 64 F)ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X(extra:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let bytes:=w2n stop-w2n packet in w2n msg+176<=w2n packet ->mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)s ->YdW s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Yms X s dir packet) ->Ydf s bs tx buf arr msg owns X ->YXm s bs tx sources ->YlS s bs bo buf(Ydd sources) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->owns bs 80 ->owns tx 72 ->88<=w2n(YD bs) ->w2n(YD bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->YeZ s bs arr ->Yb6 s tx ->YhW s tx hp0 outer sources ->YhC s hp0 sources X -> (forall r,List.In r sources ->w2n tx+72<=w2n(Yq r)) -> (forall r q,List.In r sources ->List.In q sources ->Yq r<>Yq q ->Yau(YV r)q) -> (forall bw,Yj s bs 32=panSem.Word bw ->Yej s bw) ->evaluate(Yh guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->YZ s bs tx msg fence first extra -> (forall r,List.In r sources ->Yav r=32 ->Yau extra r) ->exists h rows peers oldOwn,Yh1 z h oldOwn bs tx arr rows peers/\ oldOwn(n2w 88:word 64)(w2n bs+80-88) /\ (forall b k,extra b k ->oldOwn b k) /\ (exists bound,YhZX z bs dir bound/\w2n bound<=w2n h/\ forall start,Yn s start ->w2n start<=w2n bound) /\ YhZg z bs arr/\(forall later:word 64,w2n h<=w2n later ->YtX z h bs later rows peers).
Proof.
intros owns bytes Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Extra Sep.
assert(Stable:YqN s s bs tx sources).
{ destruct St as(h&os&fs&B&F0&Ready&Away&_).
exists h,os,fs;refine(conj B(conj F0(conj Ready(conj Away _)))).
intros b len a Part Cell;reflexivity. }
destruct(Yhb4 s s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 sources X extra(fun _ _=>False)Reg Work Stable Peers Order Front Small Before Fit OB OT K L T Rows Fields R Floor Pair Extra Sep ltac:(intros b k Bad;contradiction)ltac:(intros h os Bl Rd r In b k c len Bad;contradiction))as(hp&old&others&Top&Cover).
destruct(YhU9 s hp _ bs tx arr old others hp0 outer sources Top D Cover Empty)as(bw&Seed).
destruct(Yha6 initial s z ret hp _ bs tx arr old others _ bw _ M At Top Seed Run)as(h&rows' &peers&Final&All).
pose proof(Y0b s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(Yd6 s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as Begin.
destruct(YhUA s z ret Run)as(y&Route&Tail).
destruct(YhZs initial s y z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ret hp _ old others _ bw _ M At Route Tail Room Begin Top Seed(Empty bw(proj1 Seed)))as(_& (bound&Le&Frontier&Ceiling) &Late&_).
assert(Age:forall start,Yn s start ->w2n start<=w2n bound).
{ intros start H;pose proof(proj1 Top)as P.
unfold Yn in P,H;rewrite P in H;injection H as<-;exact Le. }
exists h,rows',peers,(fun b k=>merge_protected bs tx extra b k \/False).
split;[exact Final|split;[left;right;left;split;reflexivity|split;[|exact(conj(ex_intro _ bound(conj Frontier(conj(Ceiling h(proj1 Final))Age)))(conj Late All))]]].
intros b k J;left;right;right;exact J.
Qed.
End Qc9c.
Module Qc9d.
Import Qc96 Qae Q9d.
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
Import QaC Qat QCr QZ QT Qdg QbS QQ QwS QJ QVX QCB Qk3 QaQ QN Qau QG Qc5V Qay QwL Qvp Qtr Quu QdS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qc9c QeY QIg Qar.
Lemma Yhb6 {F}(s:state 64 F)bs tx msg fence first packet bytes X:YZ s bs tx msg fence first X ->X packet bytes ->96<=bytes ->YZ s bs tx msg fence first(fun p k=>(p=packet/\k=96) \/False).
Proof.
intros(h&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm& (Gr&Pairs) &ND&Bounds)Part Size.
exists h,os,fs,ws;do 13(split;[assumption|]).
specialize(Bounds packet bytes Part).
split;[split;[|exact Pairs]|split;[exact ND|intros b k[(-> & ->)|[]];lia]].
intros r I;destruct(Gr r I)as(R&Ap);split;[exact R|].
intros b k c l[(-> & ->)|[]]P.
specialize(Ap packet bytes c l Part P);unfold YU in*;lia.
Qed.
Theorem Yhb7 {F}(initial s z:state 64 F)ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X(extra:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let bytes:=w2n stop-w2n packet in w2n msg+176<=w2n packet ->mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)s ->YdW s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Yms X s dir packet) ->Ydf s bs tx buf arr msg owns X ->YXm s bs tx sources ->YlS s bs bo buf(Ydd sources) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->owns bs 80 ->owns tx 72 ->88<=w2n(YD bs) ->w2n(YD bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->YeZ s bs arr ->Yb6 s tx ->YhW s tx hp0 outer sources ->YhC s hp0 sources X -> (forall r,List.In r sources ->w2n tx+72<=w2n(Yq r)) -> (forall r q,List.In r sources ->List.In q sources ->Yq r<>Yq q ->Yau(YV r)q) -> (forall bw,Yj s bs 32=panSem.Word bw ->Yej s bw) ->evaluate(Yh guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->YZ s bs tx msg fence first extra -> (forall r,List.In r sources ->Yav r=32 ->Yau extra r) ->96<=bytes ->(forall r,List.In r sources ->Yav r=32 ->w2n packet+96<=w2n(Yq r)) ->exists h rows peers oldOwn,Yh1 z h oldOwn bs tx arr rows peers/\ oldOwn(n2w 88:word 64)(w2n bs+80-88) /\oldOwn packet 96/\ (forall b k,extra b k ->oldOwn b k) /\ (exists bound,YhZX z bs dir bound/\w2n bound<=w2n h/\ forall start,Yn s start ->w2n start<=w2n bound) /\ YhZg z bs arr/\(forall later:word 64,w2n h<=w2n later ->YtX z h bs later rows peers).
Proof.
intros owns bytes Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Extra Sep Size Late.
pose proof(Yhb6 s bs tx msg fence first packet bytes owns(proj1 Reg) (or_intror(conj eq_refl eq_refl))Size)as Packet.
pose proof(YH8 s bs tx msg fence first(fun p k=>p=packet/\k=96) (fun _ _=>False)extra Packet Extra)as Together.
destruct(Yhb5 initial s z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X _ Room M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run Together)as(h&rows' &peers&oldOwn&Top&Prefix&All&Ready).
{ intros r I Width b len c k[(-> & ->)|[[]|Part]]Piece.
- left;pose proof(Late r I Width).
pose proof(YnM s hp0 r c k(proj1(R r I Width))Piece);lia.
- exact(Sep r I Width b len c k Part Piece). }
exists h,rows',peers,oldOwn;split;[exact Top|split;[exact Prefix|split;[|split;[|exact Ready]]]].
- apply All;left;auto.
- intros b k J;apply All;right;now right.
Qed.
End Qc9d.
Module Qmi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QavL Qvc QbW QacO QacQ Qaci QacG Qhk Qcc Qao Qaa Q12 ProtectedGlobal Qa2 QZ Qdi QaC Qat Qae Qab Qai QaP Qac QN QT QJ Qaf QQ QG.
Import Qavp Qlz Qfo Qeh Qar Qau.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QxB Qeh Qau.
Definition Yc0(area:word 64->N->Prop) (tx b:word 64)len:=w2n b+len<=w2n tx/\area b len.
Lemma Yhb8 {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor area:Yo4 s bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx) ->Ygy s bs pl rows n bo arr tx log buf cell directory floor(w2n tx).
Proof.
intros(h&ps&rs&zs&D&Snap&Ix&L&B&Regions&Pieces&Index&_).
exists h,ps,rs,zs;do 6(split;[assumption|]);split.
- intros b len P;exact(proj1(Pieces b len P)).
- intros item I R b len P;exact(proj1(Index item I R b len P)).
Qed.
Section RegionStores.
Variable area:word 64->N->Prop.
Local Lemma Yhb9 {F}(s t:state 64 F)hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->YaV s bs tx msg fence first owns ->Yo4 s bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx) ->Yn s hp ->Yn t hp ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yaf false)=FLOOKUP(globals s)(Yaf false) -> (forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n msg \/w2n msg+176<=w2n a) ->memory t a=memory s a) ->Yo4 t bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx).
Proof.
intros Cover M Tables C Ptr Top D B Names Index Keep.
pose proof Tables as(h&old&fresh&warm&H&_&_&_&TxFit&Low&High&First&_).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
destruct C as(h&parts&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&Reads).
pose proof(proj1 Dir)as H;unfold Yn in H;rewrite Ptr in H;injection H as<-.
assert(Weak:Ygy s bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
{ exists hp,parts,records,zones;split;[exact Dir|split;[exact Snap|split;[exact Ix|split;[exact Floor|split;[exact Bound|split;[exact Regions|]]]]]].
split;[intros b len P;pose proof(proj1(proj1 Reads b len P));lia|].
intros item I R b len S;pose proof(proj1(proj1(proj2 Reads)item I R b len S));lia. }
pose proof(YeDJ s t hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns Cover M Tables Weak Ptr Top D B Names Index Keep)as After.
apply(history_scan_region t bs pl rows n bo arr tx log buf cell directory floor _(YTl _ _ _ _ _ _ _ _ _ _ _ _ _ _ After)).
destruct Snap as(os&fs&Bl&Tr&Group&_).
destruct(Ix hp os fs Ptr Bl Tr Group)as(item&Name&_&_&Ready&_).
assert(Seed:Yrw s directory(w2n tx)parts records zones item).
{ exists hp;split;[exact Dir|split;[|auto]];split.
- intros b len P;exact(proj1(proj1 Reads b len P)).
- intros i I R b len P;exact(proj1(proj1(proj2 Reads)i I R b len P)). }
assert(Frame:forall b len,YeE s hp directory parts records zones b len \/YV item b len ->forall a,YA b len a ->memory t a=memory s a).
{ intros b len[P|P]a(L&R).
- pose proof(proj1(proj1 Reads b len P));apply Keep;[lia|left;lia].
- pose proof(proj1(proj1(proj2 Reads)item Name Ready b len P));apply Keep;[lia|left;lia]. }
destruct(YOf s t directory _ _ _ _ _ hp hp Seed M Ptr Top(N.le_refl _)D B Names Index Frame)as(final&Last&_&_&New).
exists final,parts,records,zones;split;[exact Last|].
exact(YhYv s t hp final directory parts parts records zones _ item Dir Reads(fun b len P=>Frame b len(or_introl P))Name Index Ready New).
Qed.
Local Definition catalog_keys:=[strlit "heap_ptr";strlit "bal_accounts";Yaf false].
Section DispatchCatalog.
Context {F} (en:state 64 F) (child msg bs pl rows n bo arr tx log buf cell directory:word 64) (floor:N) (fence first:word 64).
Context(owns:word 64->N->Prop).
Hypothesis Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis M:mapped en.
Hypothesis Ev:FLOOKUP(globals en)(strlit "ev")=Some(ValWord child).
Hypothesis Cells:Yd4 child.
Hypothesis Fr:YH child.
Hypothesis Link:Yj en child 112=Word msg.
Local Lemma dispatch_catalog_message_frame(s t:state 64 F)p res depth:forallb(fun k=>call_global_check k(preserves_key k depth)p)catalog_keys=true ->reached YaL en p s ->YaV s bs tx msg fence first owns ->Yo4 s bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx) ->evaluate(p,s)=(res,t) -> (forall a,w2n a<scratchStart ->(forall i,i<=168 ->a<>(msg+n2w i)%w) -> (forall i,i<=192 ->a<>(child+n2w i)%w) ->memory t a=memory s a) ->Yo4 t bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx).
Proof.
intros Check At G Bound Run Keep.
pose proof G as(hp&old&fresh&warm&Ptr&A&Hi&_&_&_&MsgEnd&End&_).
assert(Names:forall k,List.In k catalog_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;rewrite forallb_forall in Check.
exact(YbP k _(YbL k depth)p(Check k In)s t _(YJ _ _(proj1 M)_ _ At)Run). }
assert(Top:Yn t hp)by(unfold Yn;rewrite Names by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
apply(Yhb9 s t hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns Cover(path_mapped _ _ _ _ M At)G Bound Ptr Top Domain Byte(Names _(or_intror(or_introl eq_refl))) (Names _(or_intror(or_intror(or_introl eq_refl))))).
intros a Old Outside;change(w2n hp<=scratchStart)in Hi.
apply Keep;[lia| |].
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by(pose proof(w2n_lt hp);lia);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia.
Qed.
Theorem YhbA(s t:state 64 F):reached YaL en Yo6 s ->YaV s bs tx msg fence first owns ->Yo4 s bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx) ->evaluate(Yo6,s)=(None,t) ->YaV t bs tx msg fence first owns/\ Yo4 t bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx).
Proof.
intros At G Bound Run.
assert(Region:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
split;[exact(Yd6y en s t child bs tx msg fence first owns M Ev Cells Fr Link At Region G Run)|].
refine(dispatch_catalog_message_frame s t _ _ 0 delegated_catalog_globals At G Bound Run _).
intros a Below Outside Above;refine(delegated_result_away en child msg a(memory s a)M Ev Cells Link _ Above s _ t At eq_refl Run Logic.I).
intros i[<-|[<-|[<-|[<-|[]]]]];apply Outside;lia.
Qed.
Theorem YhbB(start s t:state 64 F)lower rv:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaL en ->reached YaL en YfZ s ->YaV s bs tx msg fence first owns ->Yo4 s bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx) ->evaluate(YfZ,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YaV t bs tx msg fence first owns/\ Yo4 t bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx).
Proof.
intros Mapped Base Un Saved AtDispatch At G Bound Run Time.
assert(Region:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
split.
- exact(Yd71 start en s t lower child bs tx msg fence first owns rv Mapped Base Un Saved AtDispatch Ev Cells Fr Link At Region G Run Time).
- refine(dispatch_catalog_message_frame s t _ _ 6 final_catalog_globals At G Bound Run _).
intros a Low Outside _.
exact(YTS start en s t lower child msg rv a Mapped Base Un Saved AtDispatch Ev Cells Fr Link At Low(Outside 112 ltac:(lia)) (Outside 120 ltac:(lia))Run Time).
Qed.
End DispatchCatalog.
End RegionStores.
End Qmi.
Module Qns.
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
Import Qdr QcC QkZ Qcv Qab QN Qar Qau Qae Qcy.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcx.
Import Qm9 Qlz Qmi Qok QxB Qfo.
Import QJw QrU QEi QBq.
Definition Yh3(s:S)(b:word 64)len:=forall w item,Yaz s w item ->forall c k,YV item c k ->YU b len c k.
Lemma YhbC(s:S)dir:YLn s dir ->Yhaa s dir ->Yiu s(Yc0(Yh3 s)).
Proof.
intros(h&ps&rs&zs&ix&D&Name&Ready&Gap) (h0&more&others&extras&Alt&Away)hp tab H A.
pose proof(proj1 D)as Ptr;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
rewrite(proj1(proj2 D))in A;injection A as<-.
destruct(YeD2 s hp dir ps rs zs(w2n hp)D(N.le_refl _))as(B&I).
pose proof(proj1 Alt)as Ptr0;unfold Yn in Ptr0;rewrite H in Ptr0;injection Ptr0 as<-.
exists hp,more,(YtV s hp dir),extras.
refine(conj(YMx s hp dir more others extras Alt)(conj _(conj _ _))).
- intros b len J;pose proof(YHU s hp dir more ps rs extras zs b len D J)as P;split;[exact(B b len P)|].
intros w item Live;exact(Gap w item Live b len(or_introl P)).
- intros q N R b len P;split;[exact(I q N R b len P)|].
assert(q=ix).
{ refine(Ya8 s hp hp q ix(YaQ _ _ _ R) (YaQ _ _ _ Ready)_);rewrite Name in N;now injection N. }
subst q;intros w item Live;exact(Gap w item Live b len(or_intror P)).
- intros ad R k;pose proof(R _ _ _ Alt)as A0.
destruct Alt as(_&_&_&_&_& [Lists _ _ _ _ Limit]).
refine(YEX s(extras ad k)_ ad _ _ _(Lists ad A0 k)).
intros b len Z;split;[exact(Limit ad k b len A0 Z)|].
intros w item Live c n Q;exact(Away w item Live c n Q ad k b len A0 Z).
Qed.
  Lemma YhbD(s t:S)dir tx parts records zones ix w item:YdF t dir(Yc0(Yh3 s)tx) ->Yrw t dir(w2n tx)parts records zones ix ->Yaz s w item ->YbY t tx w item ->YLn t dir.
Proof.
intros(h&ps&rs&zs&D&B&I&_)(hp&Dir&_&Name&Ready)Prior(World& (_&Slot) &_&_&R).
pose proof(proj1 D)as H;pose proof(proj1 Dir)as A;unfold Yn in H,A;rewrite H in A;injection A as<-.
exists h,ps,rs,zs,ix;refine(conj D(conj Name(conj Ready _))).
intros v q(top&_&_&_&_&W& (_&SlotQ) &_&_&Rq)b len Read.
rewrite World in W;injection W as<-.
assert(q=item).
{ refine(Ya8 t top tx q item(YaQ _ _ _ Rq) (YaQ _ _ _ R)_);rewrite Slot in SlotQ;now injection SlotQ. }
subst q;destruct Read as[P|P].
- exact(proj2(B b len P)w item Prior).
- exact(proj2(I ix Name Ready b len P)w item Prior).
Qed.
Lemma YhbE {F}(s:state 64 F)hp dir ps rs zs area:YcV s hp dir ps rs zs ->YhYs s rs area ->YcV s hp dir ps rs(YHK zs(fun _ _=>area)).
Proof.
intros(H&Name&Minimum&Bounds&Index& [L R C A P B])Lists.
refine(conj H(conj Name(conj Minimum(conj Bounds(conj Index _)))));constructor.
- intros ad Known k;exact(Yex3 s zs(fun _ _=>area)ad k(L ad Known k)(Lists ad Known k)).
- exact R.
- intros ad k b len Known[(v&n&Z&Low&High)_].
destruct(C ad k v n Known Z)as(x&size&Own&Start&End);exists x,size;split;[exact Own|lia].
- intros ad peer k b len Known Other[(v&n&Z&Low&High)_].
destruct(A ad peer k v n Known Other Z);unfold YU;lia.
- intros ad peer k j Known Other Ne b len q size[(v&n&Z&Low&High)_] [(w&m&Q&Start&End)_].
destruct(P ad peer k j Known Other Ne v n w m Z Q);unfold YU;lia.
- intros ad k b len Known[(v&n&Z&Low&High)_];specialize(B ad k v n Known Z);lia.
Qed.
Lemma YhbF(s t:S)dir tx w item:YdF t dir(Yc0(Yh3 s)tx) ->Yaz s w item ->YbY t tx w item ->Yhaa t dir.
Proof.
intros(h&ps&rs&zs&D&_&_&Lists)Prior(World& (_&Slot) &_&_&R).
exists h,ps,rs,(YHK zs(fun _ _=>Yc0(Yh3 s)tx)).
split;[exact(YhbE t h dir ps rs zs _ D Lists)|].
intros v q(top&_&_&_&_&W& (_&SlotQ) &_&_&Rq)c k Seg ad j b n Known[_(p&len& (_&Gap) &Lo&Hi)].
rewrite World in W;injection W as<-.
assert(q=item).
{ refine(Ya8 t top tx q item(YaQ _ _ _ Rq) (YaQ _ _ _ R)_);rewrite Slot in SlotQ;now injection SlotQ. }
subst q;destruct(Gap w item Prior c k Seg);unfold YU;lia.
Qed.
End Qns.
Module Qc9e.
Import Qns.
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
Import Qdr QcC QkZ Qab QN Qar Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qm9 Qmi.
Import QJw QEi QBq.
Import Q9w Qfk.
  Lemma YhbG(s t:S)dir ws item:Y4Z s t dir ->Yaz s ws item ->Yaz t ws item ->Yhaa s dir ->Yhaa t dir.
Proof.
intros Pass Old New(hp&ps&rs&zs&D&Gap).
set(area:=fun b len=>forall c k,YV item c k ->YU b len c k).
assert(Seed:YhYx s dir area).
{ exists hp,ps,rs,zs;split;[exact D|].
destruct D as(_&_&_&_&_& [Lists _ _ _ _ _]).
intros ad A k;refine(YEX s(zs ad k)area ad _ _ _(Lists ad A k)).
intros b len Z c n I;exact(Gap ws item Old c n I ad k b len A Z). }
destruct(Pass area Seed)as(h&a&r&z&Dir&L).
exists h,a,r,(YHK z(fun _ _=>area));split.
- exact(YhbE t h dir a r z _ Dir L).
- intros w q Q c k J ad i b n A[_(u&m&Safe&Lo&Hi)].
destruct(live_cache_unique t ws item w q New Q)as(-> & ->).
destruct(Safe c k J);unfold YU;lia.
Qed.
End Qc9e.
Module Qc9f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qhb Qqb QyE Qpb Qaa QwS Qb0 Qab Qcv QpU QN Qar Qau Qlr Quu Qae Qcy Qcx.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yi.
Definition YhbH(start t:state 64 HostMemory.HostMemory) (bs arr packet:word 64):= (exists hp world item,Yn t hp/\Ya5 start world/\ YbY t hp world item/\Ych t world bs/\ forall b len,YV item b len ->w2n b+len<=w2n bs \/ (w2n arr+128<=w2n b/\ YuI t bs(fun old=>forall r,List.In r old ->forall c k,YV r c k ->YU b len c k))) /\ forall h world q,Yn t h ->YbY t h world q ->forall b len,YV q b len ->~YA b len(packet+n2w 40)%w.
  Lemma YhbI(start s t w:state 64 HostMemory.HostMemory)bs pl msg tx arr hp old others(owns:word 64->N->Prop)ws item(packet:word 64):88<=w2n pl ->w2n arr+128<=w2n msg+176 ->w2n bs<=w2n packet ->w2n packet+96<=dimword 64 ->Ya5 start ws ->FLOOKUP(globals t)(strlit "ws")=Some(ValWord ws) ->Yhy s ws bs pl msg(YdI msg item)item -> (forall b len,YdI msg item b len ->YU b len packet 96) ->owns(n2w 88:word 64)(w2n bs+80-88) -> (forall b len,YdI msg item b len ->owns b len) ->memaddrs t=memaddrs s ->be t=be s ->Ycd owns s t ->Yl w=Yl t ->Yh1 w hp owns bs tx arr old others ->YhbH start t bs arr packet.
Proof.
intros Low Floor Before End Work W Data Gap Early High Dom Byte Keep Frame Top.
destruct Top as(Hw&A&Cap&Bs&Ts&Bl&Tr&Rd&Gr&ND&Ap&Bounds&_&_&_&OB&OT).
assert(H:Yn t hp).
{ change(Yn(Yl t)hp);rewrite<-Frame;exact Hw. }
assert(New:Yhy t ws bs pl msg(YdI msg item)item).
{ refine(Yh1B s t ws bs pl msg _ item Low Dom Byte _ _ Data).
- intros p k a J;exact(Keep p k a(High p k J)).
- intros a L U;apply(Keep _ _ a Early);unfold YA;change(w2n(n2w 88:word 64))with 88;lia. }
pose proof(YVS t ws bs pl msg _ item hp New W ltac:(pose proof(Bounds bs 80 OB);lia) (fun p k J=>proj2(proj2(Bounds p k(High p k J)))))as Cache.
destruct New as(_&Placed&_&_&_&_&Loc&_).
split.
- exists hp,ws,item;refine(conj H(conj Work(conj Cache(conj Placed _)))).
intros b len Seg;destruct(Loc b len Seg)as[(_&L)|Late];[now left|right;split;[lia|]].
apply(YqI w t bs _(eq_sym Frame)).
intros top xs Bind Ready r I c k Sg.
assert(E:xs=old).
{ refine(YhR w top hp bs _ xs old Bind Bl _ _).
- intros q Iq;exact(YaQ w top q(Ready q Iq)).
- intros q Iq;exact(YaQ w hp q(Rd q Iq)). }
subst xs;exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I)))b len c k(High b len(conj Seg Late))Sg).
- intros h world q P(Name& (_&Slot0) &_&_&R0)b len Seg Cell.
destruct Cache as(_& (_&Slot) &_&_&R).
rewrite W in Name;injection Name as<-.
rewrite Slot in Slot0;injection Slot0 as Addr.
assert(E:item=q)by exact(Ya8 t hp h item q(YaQ _ _ _ R)(YaQ _ _ _ R0)Addr).
subst q;unfold YA in Cell;rewrite Yo in Cell by lia.
destruct(Loc b len Seg)as[(_&L)|Late];[lia|].
specialize(Gap b len(conj Seg Late));unfold YU in Gap;lia.
Qed.
End Qc9f.
Module Qc9g.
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
Import Qdr QcC QkZ Qcv Qab QN Qau Qae Qcy.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qqb Qeo QbM.
Import QrU Qm9 QHM QeJ QyE.
  Lemma YhbJ(s:S)bs pl rows n bo arr tx log buf cell dir floor packet bytes ws item c k:Yzq s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->YLn s dir ->Yaz s ws item ->YV item c k ->Yzq s bs pl rows n bo arr tx log buf cell dir floor c k.
Proof.
intros(hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&_) (top&ps&rs&zs&ix&D&N&R&Gap)Live Seg.
assert(top=hp)by(pose proof(proj1 D)as A;unfold Yn in A,H;rewrite H in A;now injection A);subst top.
assert(ix=index).
{ refine(Ya8 s hp hp ix index(YaQ _ _ _ R) (YaQ _ _ _ Ready)_);rewrite Name in N;now injection N. }
subst ix.
assert(Sub:forall v,YtV s hp dir v ->records v)by(intros v V;exact(V _ _ _ Dir)).
assert(Shrink:forall p len,YcI parts records zones p len ->YcI parts(YtV s hp dir)zones p len).
{ intros p len(C&A&Z);split;[exact C|split].
- intros v V;exact(A v(Sub v V)).
- intros v j q l V;exact(Z v j q l(Sub v V)). }
exists hp,parts,(YtV s hp dir),zones,old,fresh,index.
split;[exact H|split;[exact(YMx _ _ _ _ _ _ Dir)|]].
split;[exact B|split;[exact T|split;[exact Group|split;[exact Strong|split]]]].
- intros r I b len P;exact(Shrink b len(Sep r I b len P)).
- split;[exact Name|split;[exact Width|split;[exact Start|split;[exact Ready|split;[exact Apart|split;[exact Scratch|split]]]]]].
+intros b len P;exact(Shrink b len(Safe b len P)).
+split.
*destruct Floor as(L&A&Z);split;[exact L|split].
-- intros ad V;exact(A ad(Sub ad V)).
-- intros ad j b len V;exact(Z ad j b len(Sub ad V)).
*split;[exact Bound|split].
-- destruct Regions as(C&A&E&G&I).
exact(conj(Shrink _ _ C)(conj(Shrink _ _ A)(conj(Shrink _ _ E)(conj(Shrink _ _ G)(Shrink _ _ I))))).
-- split;intros b len P;refine(Gap ws item Live b len _ c k Seg).
++left;exact(YHU _ _ _ _ _ _ _ _ _ _ D P).
++now right.
Qed.
Lemma YhbK(s:S)bs pl rows n bo arr tx log buf cell dir floor packet bytes ws msg X item:Yzq s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->Yhy s ws bs pl msg X item -> (forall c k,YdI msg item c k ->Yzq s bs pl rows n bo arr tx log buf cell dir floor c k) ->YLn s dir.
Proof.
intros(hp&parts&records&zones&old&fresh&index&H&Dir&_&_&_&_&_&Name&_&Start&Ready&_&_&_&Floor&_)Low Above W Data Frames.
exists hp,parts,(YtV s hp dir),zones,index.
refine(conj(YMx _ _ _ _ _ _ Dir)(conj Name(conj Ready _))).
intros w q Live b len Read c k Seg.
pose proof(YhZv s ws bs pl msg X item W Data w q Live)as ->.
pose proof Data as(_&_&_&_&_&_&Loc&_).
destruct(Loc c k Seg)as[(_&Small)|High].
- right;destruct Read as[P|I].
+pose proof Dir as(_&_&_&_&_&Lists).
pose proof(Yvq s hp dir parts records zones floor Lists Floor b len(YHU _ _ _ _ _ _ _ _ _ _ Dir P));lia.
+pose proof(Ydn s hp index b len Ready I);lia.
- destruct(Frames c k(conj Seg High))as(top&ps&rs&zs&_&_&ix&Ptr&D&_&_&_&_&_&N&_&_&R&_&_&_&_&_&_&Gap&GapI).
assert(top=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst top.
destruct Read as[P|I].
+exact(Gap b len(YHU _ _ _ _ _ _ _ _ _ _ D P)).
+assert(ix=index).
{ refine(Ya8 s hp hp ix index(YaQ _ _ _ R) (YaQ _ _ _ Ready)_);rewrite Name in N;now injection N. }
subst ix;exact(GapI b len I).
Qed.
End Qc9g.
Module Qc9h.
Import QZW Q2Q Qc9d QuX Q9w Qqx Qc9e Qfk.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qar Qau QZ Qae QJ Qaf QQ QbX Qab QiG Qay Qg2 QN QT QaX Qw9 QG.
Import finite_map.
Import string.
Import mlstring.
Import Qa7 Qjj Qaj Quu Qar Qbk Qay Qaa QaT Qau Qg2 QJ Qeg.
Import alignment.
Import Q2q Quu.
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
Import QN QT QQ Qaj QaP Qaa QhS Qeg QJ Qaf Qms QG Qhi Qgq Qdg Qae Qj0 Qab.
Import alignment.
Import Qh8 QlP QnZ Qn0 QZ.
Import Qp2 Qar Q0a QZO QaN7 Qnk Qj0 QRM Qo9 Qa0 Qag Qa7 Qau Qbk QaT QaX QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QwS QdS Qg2 Qay.
Import Qtr Qc5j Quu.
Import QMW Qb9Q Qc5k Qvp Qdg.
Import Qc5l QzN Qoq Qae.
Import Qc5V QCr QwL Qa7 Qc5q Qc4c QzB QwX Qab Qaa QJv.
  Import Qlr Qawa QaC QbS Qat QfD Qk3 Qc9N QgN Qc9f Qc9Z Qbpn QyE QbpP QKm Qag QnX Qb0 Qfi Qan Qc9g Qm9 QcC Qqb Q29 Qc9O Q3w QGF QUd.
Theorem YhbL(initial b next en z t:state 64 HostMemory.HostMemory)ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources lo:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in w2n msg+176<=w2n packet ->mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)en ->Yl en=Yl next ->evaluate(Yh guestFn_merge_tx_into_block,en)=(Some(panSem.Return ret),z) ->Yl t=Yl z -> (exists Z,YkK next bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Z/\ Yh1v next bs pl tx msg fence first(Yhav Z sources) /\ YhC next hp0 sources Z/\YhW next tx hp0 outer sources/\ Ydf next bs tx buf arr msg owns Z/\YXm next bs tx sources/\ YlS next bs bo buf(Ydd sources)) ->Yoo b bs bo arr tx buf lo next -> (forall a,YA tx 72 a ->memory next a=memory b a) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->88<=w2n(YD bs) ->w2n(YD bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->Yb6 b tx -> (forall r,List.In r sources ->w2n tx+72<=w2n(Yq r)) -> (forall r q,List.In r sources ->List.In q sources ->Yq r<>Yq q ->Yau(YV r)q) -> (forall r,List.In r sources ->Yav r=32 ->w2n packet+96<=w2n(Yq r)) ->96<=w2n stop-w2n packet -> (forall bw,Yj next bs 32=panSem.Word bw ->Yej next bw) ->w2n packet+96<=dimword 64 ->w2n buf+64<=w2n tx ->Ylv next dir/\Ymh next msg/\YhZx next bs -> ((forall ws,FLOOKUP(globals t)(strlit "ws")=Some(ValWord ws) ->Ya5 initial ws) ->YhbH initial t bs arr packet/\exists directory,Ylv t directory/\YFE t bs/\(YhaS t bs arr packet/\YhaM t bs arr packet buf) /\(forall world q,Yaz t world q ->Yiq bs buf q)) /\ YeZ t bs arr/\Ycd(YDq bs arr)next t/\ (YcM en bs ->YcM z bs) /\ YOd bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)z/\ forall a,(88<=w2n a/\w2n a+8<=w2n bs) \/Ygt pl bo a ->memory z a=memory en a.
Proof.
intros owns Room M At E Run Exit(X&Loop& (Lpl&ws0&item&W0&Data&Runtime) &R&D&W&St&Peer) (Protected&Rows&_)Tx Order Front Low Before Fit K L T Fields Floor Pair Late SizePacket Empty Limit BufEnd((Layout&Zones) &Headers&Storage).
pose proof(Y5o next en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E Loop)as En.
pose proof(proj1(proj1 En))as(hp&os&fs&ws&_&_&_&_&TF&_&_&_&_&Ts&_).
assert(FieldsE:Yb6 en tx).
{ apply(Yh7 b en tx Fields).
intros spec I;pose proof(YC9 spec I).
transitivity(Yj next tx(record_offset spec));[exact(f_equal(fun x=>Yj x tx(record_offset spec))E)|].
unfold Yj;apply Tx;unfold YA;rewrite Yo by(pose proof(w2n_lt fence);lia);lia. }
assert(OB:owns bs 80)by(left;left;left;left;split;reflexivity).
assert(OT:owns tx 72)by(left;left;right;split;reflexivity).
assert(EmptyEn:forall bw,Yj en bs 32=panSem.Word bw ->Yej en bw).
{ change(forall bw,Yj(Yl en)bs 32=panSem.Word bw ->Yej(Yl en)bw);now rewrite E. }
pose proof(Yhat next bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns X Loop)as Pkt.
pose proof Data as(_&_&_&_&_&_&_&High).
assert(Away:forall r,List.In r sources ->Yav r=32 ->Yau(YdI msg item)r).
{ intros r I Wd p k c l J Seg.
destruct(proj2(High p k J)c l(ex_intro _ r(conj I(conj Wd Seg))))as[AwayL|AwayR];[now right|now left]. }
destruct(YhZu initial en z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X(YdI msg item)Room M At(proj1 En) (YxT next en bs tx buf arr msg owns X E W) (YhTi next en bs tx sources E St)(YXO next en bs bo buf _ E Peer)Order Front Low Before Fit OB OT K L T(YqI next en bs _ E Rows)FieldsE(YL4 next en tx hp0 outer sources D(YEv next next en tx E(YTi next tx))Ts) (YUH next en hp0 sources X E R)Floor Pair EmptyEn Run(YvA next en bs tx msg fence first _ E Runtime)Away)as(Intervals& (region&Inc&Keep&End) &Final&Words&IndexResult&CatalogResult&Carry&IxTrace&Early).
assert(Extended:forall a,(88<=w2n a/\w2n a+8<=w2n bs) \/Ygt pl bo a ->memory z a=memory en a).
{ intros a[Lo|Old];[|exact(Early a Old)].
refine(Keep(n2w 88)(w2n bs+80-88)a(Inc _ _(or_intror(or_introl(conj eq_refl eq_refl))))_).
unfold YA;change(w2n(n2w 88:word 64))with 88;lia. }
pose proof(conj IndexResult(conj CatalogResult Extended))as Route.
split.
{ intros Work.
destruct End as(w&h&old&others&Fw&Top).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Wt:FLOOKUP(globals t)(strlit "ws")=Some(ValWord ws0)).
{ rewrite(f_equal(@globals 64 HostMemory.HostMemory)Exit:globals t=globals z).
rewrite(Yap _ _(proj1 decoder_keeps_ws)(Yh guestFn_merge_tx_into_block,en) (YJ _ _(proj1 M)_ _ At)ltac:(vm_compute;reflexivity)_ _ Run).
cbn[snd];rewrite(f_equal(@globals 64 HostMemory.HostMemory)E:globals en=globals next);exact W0. }
pose proof(proj1(proj1 En))as(h0&os0&fs0&ws1&_&_&_&BT0&TF0&FM0&_).
split.
2:{ exists dir;pose proof(Y0b en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(Yd6 en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 En)))as Begin.
pose proof(YwM next ws0 bs pl msg _ _ item Data(fun p k J _=>J))as Small.
pose proof Runtime as(hCache&os1&fs1&warm&Ptr&A&Cap&Bl&Tl&Fm&Mf&Fh&_&_&_&_&_&_&_&Bounds).
assert(Live:Yaz next ws0 item).
{ exists hCache;split;[exact Ptr|split;[exact A|split;[exact Cap|split]]].
- pose proof(proj1(Work _ Wt))as Bound;change(w2n YG)with 2701132496 in Bound;unfold sourceBase;lia.
- exact(YVS next ws0 bs pl msg _ item hCache Small W0 ltac:(lia) (fun p k J=>proj2(proj2(Bounds p k J)))). }
assert(Wz:FLOOKUP(globals z)(strlit "ws")=Some(ValWord ws0)).
{ rewrite<-(f_equal(@globals 64 HostMemory.HostMemory)Exit:globals t=globals z);exact Wt. }
assert(DataZ:Yhy z ws0 bs pl msg(YdI msg item)item).
{ refine(Yh1B next z ws0 bs pl msg _ item Lpl(eq_trans Dom(f_equal(@memaddrs 64 HostMemory.HostMemory)E)) (eq_trans Byte(f_equal(@be 64 HostMemory.HostMemory)E))_ _ Small).
+intros p k a J C;exact(eq_trans(Keep p k a(Inc _ _(or_intror(or_intror J)))C)(f_equal(fun x=>memory x a)E)).
+intros a L0 U;transitivity(memory en a);[|exact(f_equal(fun x=>memory x a)E)].
apply(Keep _ _ a(Inc _ _(or_intror(or_introl(conj eq_refl eq_refl))))).
unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
}
assert(LiveZ:Yaz z ws0 item).
{ pose proof Top as(Hz&AlignZ&CapZ&_&_&_&_&_&_&_&_&BoundsZ&_&_&_&OBz&_).
exists h;split;[change(Yn(Yl z)h);rewrite<-Fw;exact Hz|].
refine(conj AlignZ(conj CapZ(conj _ _))).
- pose proof(proj1(Work _ Wt))as Bound;change(w2n YG)with 2701132496 in Bound;unfold sourceBase;lia.
- exact(YVS z ws0 bs pl msg _ item h DataZ Wz ltac:(pose proof(BoundsZ bs 80 OBz);lia) (fun p k J=>proj2(proj2(BoundsZ p k(Inc _ _(or_intror(or_intror J))))))). }
split;[|split;[|split]].
3:{ destruct(Yhb7 initial en z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X(YdI msg item)Room M At(proj1 En) (YxT next en bs tx buf arr msg owns X E W) (YhTi next en bs tx sources E St)(YXO next en bs bo buf _ E Peer)Order Front Low Before Fit OB OT K L T(YqI next en bs _ E Rows)FieldsE(YL4 next en tx hp0 outer sources D(YEv next next en tx E(YTi next tx))Ts) (YUH next en hp0 sources X E R)Floor Pair EmptyEn Run(YvA next en bs tx msg fence first _ E Runtime)Away SizePacket Late)as(regHp&regRows&regPeers&regOwn&RegTop&RegLow&RegPacket&RegMore&Frontier&Registry).
split.
2:{ intros sys top Htop Mark MarkIx NameSys Grow DomSys ByteSys Write world q Q.
pose proof(YpV z t ws0 item LiveZ(f_equal(@Yx HostMemory.HostMemory)Exit) (f_equal(@memaddrs 64 HostMemory.HostMemory)Exit)(f_equal(@be 64 HostMemory.HostMemory)Exit))as LiveT.
destruct(live_cache_unique t ws0 item world q LiveT Q)as(-> & ->).
assert(Hreg:Yn t regHp).
{ change(Yn(Yl t)regHp);rewrite Exit;exact(proj1 RegTop). }
unfold Yn in Hreg,Htop;rewrite Hreg in Htop;injection Htop as<-.
pose proof(YhaE initial en z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X Room M At(proj1 En) (YxT next en bs tx buf arr msg owns X E W) (YhTi next en bs tx sources E St)(YXO next en bs bo buf _ E Peer)Order Front Low Before Fit OB OT K L T(YqI next en bs _ E Rows)FieldsE(YL4 next en tx hp0 outer sources D(YEv next next en tx E(YTi next tx))Ts) (YUH next en hp0 sources X E R)Floor Pair EmptyEn Run(YNM next en bs tx buf arr E Protected) (Yh3h next en msg E Headers))as Identity.
pose proof(YwM next ws0 bs pl msg _ X item Data(fun p k J _=>proj1(High p k J)))as CacheX.
destruct(YhaK next en z t sys bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns X ws0 item regHp regOwn regRows regPeers Loop W CacheX Storage E Identity Exit Mark RegTop RegPacket ltac:(lia)Frontier Grow(eq_trans DomSys(f_equal(@memaddrs 64 HostMemory.HostMemory)Exit)) (fun a Bound Ne=>eq_trans(Write a Bound Ne)(f_equal(fun x=>memory x a)Exit)))as(Floors&registry&regions&hpA&_&_&Archive).
split;[exists pl,registry,regions;exact Archive|].
exists initial,next,en,z,sys,ret,pl,rows,n,bo,tx,log,cell,dir,floor,packet,stop,msg,fence,first,hp0,outer,sources,X,ws0,regHp.
cbv zeta.
do 28(split;[assumption|]).
split;[reflexivity|split;[exact(proj1 RegTop)|]].
split.
{ exact(YBp next en sys(YEg next en E) (YBp en z sys IxTrace(YBp z t sys(YEg z t Exit)MarkIx))). }
split;[exact Storage|split;[exact Headers|split]].
{ exact(YhaD next en sys(YhaJ next en E) (YhaD en z sys Identity(YhaD z t sys(YhaJ z t Exit)Mark))). }
split.
{ rewrite NameSys.
change(FLOOKUP(globals(Yl t))(strlit "bal_accounts")=Some(ValWord dir)).
rewrite Exit.
pose proof CatalogResult as(_&_&_&_&_&_&_&_&_& (_&NameAfter&_) &_).
exact NameAfter. }
split.
- intros p HeapOld;split;[exact(Floors p HeapOld)|].
destruct Frontier as(bound&_&MaxOld&Age).
refine(N.le_trans _ _ _ _ MaxOld);apply Age.
change(Yn(Yl en)p);now rewrite E.
- refine(conj Grow(conj(eq_trans DomSys(f_equal(@memaddrs 64 HostMemory.HostMemory)Exit)) (conj(eq_trans ByteSys(f_equal(@be 64 HostMemory.HostMemory)Exit))_))).
intros a Bound Ne;exact(eq_trans(Write a Bound Ne)(f_equal(fun x=>memory x a)Exit)). }
refine(YhaT t z regHp regRows regPeers regOwn tx ws0 item bs pl arr msg packet Exit _ _ RegTop RegLow RegPacket RegMore Registry).
- exact(YpV z t ws0 item LiveZ(f_equal(@Yx HostMemory.HostMemory)Exit) (f_equal(@memaddrs 64 HostMemory.HostMemory)Exit)(f_equal(@be 64 HostMemory.HostMemory)Exit)).
- destruct DataZ as(_&_&_&_&_&_&Loc&_);exact Loc. }
3:{ intros world q Q.
pose proof(YpV z t ws0 item LiveZ(f_equal(@Yx HostMemory.HostMemory)Exit) (f_equal(@memaddrs 64 HostMemory.HostMemory)Exit)(f_equal(@be 64 HostMemory.HostMemory)Exit))as LiveT.
destruct(live_cache_unique t ws0 item world q LiveT Q)as(-> & ->).
exact(Yhag z ws0 bs pl msg _ item buf ltac:(lia)DataZ). }
2:{ apply(Yha0 z t bs Exit).
refine(YhaF initial en z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X Room M At(proj1 En) (YxT next en bs tx buf arr msg owns X E W) (YhTi next en bs tx sources E St)(YXO next en bs bo buf _ E Peer)Order Front Low Before Fit OB OT K L T(YqI next en bs _ E Rows)FieldsE(YL4 next en tx hp0 outer sources D(YEv next next en tx E(YTi next tx))Ts) (YUH next en hp0 sources X E R)Floor Pair EmptyEn Run(YNM next en bs tx buf arr E Protected) (Yh3h next en msg E Headers) (YhZz next en bs E Storage)ws0 item _ LiveZ).
exact(YpV next en ws0 item Live(f_equal(@Yx HostMemory.HostMemory)E) (f_equal(@memaddrs 64 HostMemory.HostMemory)E)(f_equal(@be 64 HostMemory.HostMemory)E)). }
apply(Yhaf z t dir Exit);split.
2:{ exact(YhbG next z dir ws0 item(fun area R0=>Carry area(YhYy next en dir E area R0))Live LiveZ Zones). }
destruct Route as(_& (_&FinalCatalog) &_).
refine(YhbK z bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)ws0 msg(YdI msg item)item FinalCatalog Order Front Wz DataZ _).
intros c k J;apply(Intervals c k J(proj2 J)).
exact(YhbJ en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)ws0 item c k(proj2 Begin)(layout_same next en dir E Layout) (YpV next en ws0 item Live(f_equal(@Yx HostMemory.HostMemory)E) (f_equal(@memaddrs 64 HostMemory.HostMemory)E)(f_equal(@be 64 HostMemory.HostMemory)E)) (proj1 J)). }
refine(YhbI initial next t w bs pl msg tx arr h old others region ws0 item packet Lpl ltac:(lia)ltac:(lia)Limit(Work _ Wt)Wt(YwM next ws0 bs pl msg _ _ item Data(fun p k J _=>J)) (fun p k J=>Pkt p k(proj1(High p k J))) (Inc _ _(or_intror(or_introl(conj eq_refl eq_refl)))) (fun p k J=>Inc p k(or_intror(or_intror J)))_ _ _(eq_trans Fw(eq_sym Exit))Top).
- exact(eq_trans(f_equal(@memaddrs 64 HostMemory.HostMemory)Exit)(eq_trans Dom(f_equal(@memaddrs 64 HostMemory.HostMemory)E))).
- exact(eq_trans(f_equal(@be 64 HostMemory.HostMemory)Exit)(eq_trans Byte(f_equal(@be 64 HostMemory.HostMemory)E))).
- intros p k a J C;exact(eq_trans(f_equal(fun x=>memory x a)Exit)(eq_trans(Keep p k a J C)(f_equal(fun x=>memory x a)E))). }
split;[exact(YqI z t bs _ Exit Final)|split;[|exact Route]].
intros base len a G C.
exact(eq_trans(f_equal(fun x=>memory x a)Exit)(eq_trans(Words base len a G C)(f_equal(fun x=>memory x a)E))).
Qed.
End Qc9h.
Module Qc9i.
Import Q2Q QuX Qqx QcC Qbpn Qb7Z QboW Qew QU QGF Qno Qawa QwL QW2 Qb7c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaQ QQ QG QY Qab QT Qaf QJ Qp8 Qb7 Qay Qeg Qa9 Qah.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qc4C Qb7R QaC QZ Qat QbS QU QbT QfA QcA QfD Qaf SiteTracker QJ.
Import alignment.
Import Qc4D QAg QgI Qb6Y QboP QUh QauL Qew QcR Qan Qai QaW.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import Qc4E Qc4F.
Import panLang.
Import Qc4G QfC QAg QaT.
Local Abbreviation YHu:=(While outer_guard YcB).
Import QCx QL7 Qau Qae.
Import Qc4Y Qc4Z QzN QDm QwL Qb6Y QaQ.
  Import QboW QCr QwX QtL Qah Qew Qai QzB.
Import list.
Import pan_commonProps.
Import Qay Qan QeW Qau Qfq Qae QBr QaC QaT Qa7 QU QY QQ QT Qaf QJ QZ QaP QaQ Qiq Qdr Qat.
Import Base.
Import words alignment.
Import QT QU Qiq QQ Qab QJ Qae Qa7 QayV.
Import QbS QaC ProtectedGlobal.
Import QaP QG Qb6Y QgI QfA Qat QwL Qbow QaW Qb7Z QzN Qbos QaQ.
Import QJv Quu Qay QzB QAg QwX Qvp Qtr.
Import Qc5U QCr Qau QZ.
  Import Qc5V Qc5Y Qc3g Qc5h QXf Qy0 Ql3 Qno QJI Qb7c QBr QdS Qxr Qc8p QNV Qbq3 Qbq2 Qc5s Qc9a Qc9h QgN Qc9f Qb0 Q29.
Definition YhbM(start sys t:state 64 HostMemory.HostMemory)bs arr packet:= (forall ws,FLOOKUP(globals t)(strlit "ws")=Some(ValWord ws) ->Ya5 start ws) ->YhbH start t bs arr packet/\exists dir,Ylv t dir/\YFE t bs/\YhaS t bs arr packet/\ forall buf,FLOOKUP(globals sys)Ybt=Some(ValWord buf) ->YhaM t bs arr packet buf/\forall w q,Yaz t w q ->Yiq bs buf q.
Theorem YhbN input ctxt s0 k out(sys en t tailfin:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib livefloor kbuf address(wanted:word 64->Prop):let seed:=YWK en dir buf packet in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YPq u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Ydf u bs tx buf arr msg owns X in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out Yba en ->w2n(YD bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yal bs tx ->w2n(YD bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YD bs)+52<=w2n bo ->w2n bo+72<=dimword 64 -> (forall a,wanted a ->104<=w2n a/\w2n a+8<=floor) -> (forall a,wanted a ->(88<=w2n a/\w2n a+8<=w2n bs) \/Ygt pl bo a) ->sourceBase<=w2n msg ->Tables en ->FLOOKUP(globals en)Ybt=Some(ValWord buf) ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbG en msg -> (forall a,wanted a ->Yfd owns lo bs arr buf a) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->YjC en bs tx buf arr ->YeZ en bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Yba en ->FLOOKUP(globals sys)Ybt=Some(ValWord buf) ->w2n bs+80<=w2n(YD bs) ->w2n bo+72<=floor ->let P:=fun t=>Yh2S bs pl rows n bo arr tx livefloor log kbuf address(BuilderKeyBuffer buf)msg fence first(cache_safe_row tailfin)t(w2n packet+96)in((exists h0 o,Yn tailfin h0/\YhW tailfin tx h0 o nil) \/P tailfin \/exists ep fin,mapped ep/\P ep/\evaluate(YoN,ep)=(None,fin) /\Yl tailfin=Yl fin) ->let bytes:=w2n stop-w2n packet in YZ tailfin bs tx msg fence first owns ->96<=bytes ->w2n msg+176<=w2n packet ->memaddrs en=memaddrs tailfin ->be en=be tailfin -> (forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory en a=memory tailfin a) -> (forall k,List.In k YrQ ->FLOOKUP(globals en)k=FLOOKUP(globals tailfin)k) ->YFx en bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->Yj en dir 24=Word(n2w 0) ->YbD tailfin msg ->Yb6 tailfin tx ->YvV tailfin bs ->evaluate(Yba,en)=(None,t) ->exists b final hp0 outer sources,reached Yba en Ybp b/\ evaluate(Ybp,b)=(None,final) /\Yl b=Yl en/\ YhW b tx hp0 outer sources/\ ((exists h0 o,Yn tailfin h0/\YhW tailfin tx h0 o nil) ->sources=nil) /\ (forall r,List.In r sources ->Yav r=32 ->cache_safe_row tailfin r) /\ ( (wanted(pl+n2w 48)%w/\ Yh1v b bs pl tx msg fence first seed/\ forall(_:exists v,Ygm sources v),YhYd b bs pl msg sources/\ forall mid,reached Ybp b YbH mid ->let Loop:=fun X u=>YkK u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Done:=fun u=>((exists X,Loop X u/\Ydf u bs tx buf arr msg owns X/\YhC u hp0 sources X/\YlS u bs bo buf(Ydd sources) /\YjC u bs tx buf arr) /\YbG u msg) /\YmW b u tx wanted/\Yj4 mid u tx in(forall s X,reached YbH mid(Yh guestFn_idx_start_storage)s ->Done s ->Ymh s msg ->Loop X s ->Ydf s bs tx buf arr msg owns X ->YS3 mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->FLOOKUP(globals s)Ybt=Some(ValWord buf) -> (forall addr,Ya s(strlit "addr")addr ->YnD s tx addr) ->YUA start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X(YvB s sources) /\ forall t v,evaluate(Yh guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->Loop(Yg0 s t X)t ->Ydf t bs tx buf arr msg owns(Yg0 s t X) ->YhC t hp0 sources(Yg0 s t X) ->YS3 mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(Yg0 s t X)sources)) ->YhbM start sys t bs arr packet/\(YcM en bs ->YcM t bs) /\ YeZ t bs arr/\YhUL en t bs bo/\Yoo b bs bo arr tx buf lo final/\YmW b final tx wanted/\ ((forall a,Ygt pl bo a ->wanted a) ->YOd bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)t/\ (forall a,wanted a ->memory t a=memory en a))).
Proof.
intros seed owns Reg Tables D start Base Root Sys KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg(X&Ext&RegE&Work)KB Nib lo L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor SysR SiteS BufKey BsKey BoFloor Live Ret bytes Rt Len Packet Dom Byte Keep Keys Cat Zero Warm Fields0 Em0 Run.
destruct(YhTm tailfin en bs tx msg fence first owns packet bytes Rt(or_intror(conj eq_refl eq_refl))Len Packet Keep Fields0 Em0)as(Fields&Em).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root Sys)as At.
destruct(Y19 en t(YJ _ _(proj1 M)_ _ At)Run)as(b&final&x&z&rv&Build&BRun&Frame&Merge&Ex&Eval&Exit&Time).
destruct(YhTy tailfin en b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first livefloor kbuf address(cache_safe_row tailfin)Ret Rt Len Packet Hi Dom Byte Keep Keys Cat Zero Warm Frame)as(hp0&outer&sources&HeapB&WarmB&FitB&Nil&SafeRows&Floor&Pair&Dir&Rows&Inside&Seed).
exists b,final,hp0,outer,sources;split;[exact Build|split;[exact BRun|split;[exact Frame|split;[exact Dir|split;[exact Nil|split;[exact(fun r I B=>proj1(SafeRows r I B))|]]]]]].
intros Sites.
pose proof(YaP _ _ _ _ Build)as Ct;rewrite Run,BRun in Ct;cbn[snd]in Ct.
assert(Init:Tables b).
{ exists X;split;[exact Ext|split;[exact(Yez5 en b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Frame RegE)|exact(YxT en b bs tx buf arr msg owns X Frame Work)]]. }
assert(G:globals b=globals en)by exact(f_equal(@globals 64 HostMemory.HostMemory)Frame).
destruct(Yhay input ctxt s0 k out sys en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed hp0 outer sources(w2n hp0-w2n fence)D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init ltac:(now rewrite G)ltac:(now rewrite G)L F I Before Hi Align(YnJ en b msg Frame Stable)Words U P(N.le_trans _ _ _ Cut Ct) (YNM en b bs tx buf arr Frame Cb)(YqI en b bs _ Frame Rb)BoArr88 ArrBuf ArrFloor SysR SiteS BufKey BsKey BoFloor(YhRI en b bs Frame Em)Dir Rows Inside WarmB FitB Seed(Yh1z en b bs pl rows n bo arr tx log buf cell dir floor fence Frame Cat)ltac:(intros q Q;unfold Yn in Q,HeapB;rewrite HeapB in Q;injection Q as<-;lia)Sites BRun)as(Post&Link&Carry&Tx&Obs&ScanLayout).
assert(Empty:YvV final bs).
{ destruct Post as(Z&_&_&_&_&_&St&_);exact(YhTe final bs tx sources St). }
assert(FB:Yb6 b tx).
{ change(Yb6(Yl b)tx);now rewrite Frame. }
unfold lo in L;change(w2n YG)with 2701132496 in L.
destruct(YhbL start b final x z t rv bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources lo Packet M(reached_trans _ _ _ _ _ _ At Merge)Ex Eval Exit Post Carry Tx ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)BOend ltac:(lia)ltac:(lia)ltac:(lia)FB Floor Pair(fun r I B=>proj2(SafeRows r I B))Len Empty ltac:(unfold bytes in Len;pose proof(w2n_lt stop);lia)Hi ScanLayout)as(Cache&Result&Gap&MergeIndex&End&Rest).
split;[|split].
{ intros WorkAt;destruct(Cache WorkAt)as(Back&tab&LayoutEnd&HeaderEnd& (Saved&Pending) &BoundEnd).
split;[exact Back|exists tab;split;[exact LayoutEnd|split;[exact HeaderEnd|split;[exact Saved|]]]].
intros other NameOther;rewrite BufKey in NameOther;injection NameOther as<-;exact(conj Pending BoundEnd). }
{ intro Index.
exact(YnZ z t bs Exit(MergeIndex(YnZ final x bs Ex(Link(YnZ en b bs Frame Index))))). }
split;[exact Result|split;[exact(YhUM en b final t bs bo arr tx buf lo Frame Carry Gap L BsKey BO BoArr88)|split;[exact Carry|split;[exact Obs|]]]].
intros All.
split;[exact(Y7z z t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit End)|].
intros a W;change(memory(Yl t)a=memory(Yl en)a);rewrite Exit,<-Frame.
exact(eq_trans(Rest a(Selected a W))(eq_trans(f_equal(fun st=>memory st a)Ex)(proj2 Obs a W))).
Qed.
End Qc9i.
Module Qc9j.
Import Qan.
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
Import Qar Qae Qaa Qau QG QQ QJ QU.
Open Scope N_scope.
Import QaQ QbA Qbk.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Qan Qau Qar Qae Qa7 QU QQ QJ Qbi QaQ Qbk QbA.
Import Base.
Import words alignment.
Import QU Qaa QQ QJ Qar Qae Qbi Qbk QbA Qa7 QaQ.
Import Qc2p QaCp Qd6 Qai.
  Import Qcv QgN QkU QaT Qfj QZ.
Theorem YhbO {F}(start s t:state 64 F)lower rv bs tx packet(stop:word 64)msg fence first(owns:word 64->N->Prop):w2n YG<=w2n bs ->mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YoD s ->Ya s(strlit "out")packet ->evaluate(YoD,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YZ s bs tx msg fence first owns ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->owns packet(w2n stop-w2n packet) ->YcM s bs ->YcM t bs.
Proof.
intros Sponge M Base U P Site Out Done Cut Tables Msg Ext Own R.
pose proof Tables as(hp&os&fs&ws&H&Al&Max&BH&TH&Fence&MH&First&_&_&Block&_&_&Group&_&Bounds).
pose proof(proj2(proj2(Bounds packet _ Own)))as RoomEnd.
assert(Valid:Yuj hp).
{ unfold Yuj;change(w2n hp<=scratchStart)in Max;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Max Al)]. }
destruct(YhPS start s t lower packet hp rv M Base U P Site Out H Valid Done Cut)as(top&Top&AlTop&Span&Dom&Byte&Names&Write).
destruct R as(h&item&P0& (D&Cell) &R&W).
unfold Yn in H,P0;rewrite H in P0;injection P0 as<-.
assert(In:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybo s bs _ _ _ Block In)as(pre&q&post&ListEq&Sq&_).
assert(I:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;rewrite ListEq;apply in_elt).
destruct(proj1 Group q I)as(Ready&Apart).
assert(E:item=q).
{ apply(Ya8 s hp hp item q(proj1 R)Ready).
pose proof(proj2 Sq)as Q;cbn[YaJ record_offset]in Q;congruence. }
subst item.
assert(Off:w2n(packet+n2w 40)%w=w2n packet+40)by(rewrite Yo by(pose proof(w2n_lt hp);lia);reflexivity).
exists top,q;split;[exact Top|split;[split;[now rewrite Dom|]|split;[|exact W]]].
- assert(Slot:w2n(bs+n2w 72)%w=w2n bs+72)by(rewrite Yo by(pose proof(w2n_lt hp);lia);reflexivity).
unfold Yj in*;rewrite Write;[exact Cell|lia|intros Eq;rewrite Eq in Slot;lia].
- apply(Yrr t hp top q(proj1 Span));apply(YeM s t hp q R Dom Byte).
intros b len x Seg[L End].
pose proof Ready as(Base0&Width&Wide&Live).
destruct(YcF s hp _ _ _ _ Live Base0 Wide b len Seg)as(_&_&Roof).
pose proof(Apart packet _ b len Own Seg)as A.
unfold YU in A;apply Write;[lia|intros ->;lia].
Qed.
End Qc9j.
Module Qc9k.
Import Q6V Qm0 QAg Qbpn Qaa Qb7Z QboW Qew QU QGF Qno QN Qaf Qbqp Qbqq Qb5E Qavx Qfp Qb2 QwL Qb7c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaQ QQ QG QY Qab QT QJ Qb7 Qah.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import QaC QZ Qat QbS QU QbT QfA QcA QfD Qaa QJ.
Import alignment.
Import QAg QgI Qew Qan Qai QaW.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import panLang.
Import QAg.
Local Abbreviation YHu:=(While outer_guard YcB).
Import QL7 Qau Qar Qae.
Import QzN QDm QwL QaQ.
  Import QCr QwX QtL Qah Qew Qaw Qai QzB.
Import list.
Import pan_commonProps.
Import Qan Qau Qar Qae QBr QaC QU QY QQ QT QJ QZ QaQ Qat.
Import Base.
Import words alignment.
Import QT QU QQ Qab QJ Qar Qae.
Import QbS QaC QG QgI QfA Qat QwL Qbow.
Import QzN QaQ Quu QzB QAg QwX Qvp Qtr QCr Qau QZ Qc3g Qy9 Ql3 Qno Qb7c QBr QdS Qxr Qaa Qc6C Qc5s QKZ QaCp QbT QtL QaW Qah.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import Qbpp Qc8p QNV Qbq3 Qbq2 Qc9i QaY Qc9j QgN QaW Qah Qavz QZ.
Definition YhbP {F}(en returned:state 64 F)bs:=w2n YG<=w2n bs ->YcM en bs ->YcM returned bs.
Theorem YhbQ input ctxt s0 k out beacon(sys en t tailfin last returned after:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower livefloor kbuf address target rv child:let wanted:=scan_words(set_clock k s0)pl bo in let seed:=YWK en dir buf packet in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YPq u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Ydf u bs tx buf arr msg owns X in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out sys_body sys ->reached QG.entry_call start YaO beacon ->Ya beacon(strlit "pl")pl ->reached YaO beacon sys_body sys ->Yl sys=Yl beacon ->Ya sys(strlit "target")target ->Y8l sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->system_builder_geometry sys bs tx arr buf floor ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->evaluate(sys_body,sys)=(Some(panSem.Return rv),returned) ->lower<=clock returned ->reached sys_body sys YeH en ->Ya en(strlit "out")packet ->evaluate(Yba,en)=(None,t) ->evaluate(YoD,t)=(Some(panSem.Return rv),last) ->Yl returned=Yl last ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Tables en ->YjC en bs tx buf arr ->YeZ en bs arr ->reached sys_body sys YaA after ->evaluate(YaA,after)=(Some(panSem.Return(ValWord child)),tailfin) ->let P:=fun t=>Yh2S bs pl rows n bo arr tx livefloor log kbuf address(BuilderKeyBuffer buf)msg fence first(cache_safe_row tailfin)t(w2n packet+96)in((exists h0 o,Yn tailfin h0/\YhW tailfin tx h0 o nil) \/P tailfin \/exists ep fin,mapped ep/\P ep/\evaluate(YoN,ep)=(None,fin) /\Yl tailfin=Yl fin) ->let bytes:=w2n stop-w2n packet in 96<=bytes ->w2n msg+176<=w2n packet ->YFx en bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->Yj en dir 24=Word(n2w 0) ->YbD tailfin msg ->Yb6 tailfin tx ->YvV tailfin bs ->exists b final hp0 outer sources,reached Yba en Ybp b/\ evaluate(Ybp,b)=(None,final) /\Yl b=Yl en/\ YhW b tx hp0 outer sources/\ ((exists h0 o,Yn tailfin h0/\YhW tailfin tx h0 o nil) ->sources=nil) /\ (forall r,List.In r sources ->Yav r=32 ->cache_safe_row tailfin r) /\ ((wanted(pl+n2w 48)%w/\ Yh1v b bs pl tx msg fence first seed/\ forall(_:exists v,Ygm sources v),YhYd b bs pl msg sources/\ forall mid,reached Ybp b YbH mid ->let Loop:=fun X u=>YkK u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Done:=fun u=>((exists X,Loop X u/\Ydf u bs tx buf arr msg owns X/\YhC u hp0 sources X/\YlS u bs bo buf(Ydd sources) /\YjC u bs tx buf arr) /\YbG u msg) /\YmW b u tx wanted/\Yj4 mid u tx in(forall s X,reached YbH mid(Yh guestFn_idx_start_storage)s ->Done s ->Ymh s msg ->Loop X s ->Ydf s bs tx buf arr msg owns X ->YS3 mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->FLOOKUP(globals s)Ybt=Some(ValWord buf) -> (forall addr,Ya s(strlit "addr")addr ->YnD s tx addr) ->YUA start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X(YvB s sources) /\ forall t v,evaluate(Yh guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->Loop(Yg0 s t X)t ->Ydf t bs tx buf arr msg owns(Yg0 s t X) ->YhC t hp0 sources(Yg0 s t X) ->YS3 mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(Yg0 s t X)sources)) ->YhbM start sys t bs arr packet/\YNt sys returned rv bs pl rows n bo arr cell/\YhbP en returned bs/\(forall a,wanted a ->memory t a=memory en a)).
Proof.
intros wanted seed owns Reg Tables D start Out Site Beacon Local First Frame Target Pair Cell Geo Journal Run Cut Tail Name Inc Mark Last U P Init Cb Rb After Child Live Ret bytes Len Packet Cat Zero Warm Fields0 Em0.
pose proof(YesH sys bo arr pl rows n bs cell Pair)as Prior.
destruct(YeEV input ctxt s0 k out sys returned lower bs pl rows n bo arr cell rv en packet D Out Site U P Cut Run Prior Cell Tail Name)as(Early&_).
destruct(Yh3W input ctxt s0 k out sys returned lower bs pl rows n bo arr cell rv D Out Site U P Cut Run Pair Cell)as(a2&f2&c2&b2&p2&A2&T2&B2&O2&D2&E2&K2&G2).
destruct(Yh3Z sys after tailfin en a2 f2 b2 child c2 packet p2(YJ _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(reached_trans _ _ _ _ _ _ Out Site))After Child Tail Name A2 T2 B2 O2 D2 E2 K2 G2)as(Dom&Byte&Keep&Keys).
  assert(Rt:YZ tailfin bs tx msg fence first owns).
{ destruct Init as(X&_& ((TablesE&_) &_) &_).
pose proof TablesE as(_&_&_&_&_&_&_&BL0&TL0&MF0&_).
refine(Yh23 en tailfin bs tx msg fence first owns packet bytes TablesE(or_intror(conj eq_refl eq_refl))Len ltac:(lia)ltac:(lia)Packet ltac:(unfold bytes in Len;pose proof(w2n_lt stop);lia)_ _ _(eq_sym Dom) (eq_sym Byte) (fun a Outside=>eq_sym(Keep a Outside))).
all:symmetry;apply Keys;cbn;tauto. }
assert(Stable:YbG en msg/\w2n dir<=w2n buf).
{ destruct Init as(X&_& ((TablesE&Catalog) &Span&_) &_).
split.
- assert(Fit:w2n packet+96<=dimword 64)by(unfold bytes in Len;pose proof(w2n_lt stop);lia).
assert(W:YbD en msg).
{ refine(YrU tailfin en msg ltac:(lia)_ Warm).
intros a Within;apply Keep;intros i I E;subst a.
unfold YA in Within;rewrite Yo in Within by lia;lia. }
exact(Yemb en bs pl rows n bo arr tx log buf cell dir floor msg fence first owns Cat TablesE(proj1 W)(proj2 W)).
- destruct Catalog as(h&parts&records&zones&old&fresh&index&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_&_&ix&Nix&_&Ready&_) &_).
pose proof(Span h ix H Nix Ready(Yq ix)88(or_introl(conj eq_refl eq_refl)));lia. }
destruct Stable as(Stable&DirBuf).
assert(Here:reached sys_body sys Yba en).
{ eapply reached_child;[exact Tail|rewrite system_incorporate_shape;apply seq_left_run]. }
pose proof(evaluate_clock _ _ _ _ Run)as FirstTime.
pose proof(YaP _ _ _ _ Here)as Time;rewrite Run,Inc in Time;cbn[snd]in Time.
destruct(YhUv input ctxt s0 k beacon sys en lower bs pl rows n bo arr tx log buf cell floor fence first packet stop target D Beacon Local First Frame ltac:(lia)U P Target Here Prior Geo)as(nib&Ni&PL&BO&BOend&Fields).
assert(KB:FLOOKUP(globals en)Ybt=Some(ValWord buf)).
{ rewrite(YRZ sys en _(YJ _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(reached_trans _ _ _ _ _ _ Out Site))Here).
exact(system_builder_key _ _ _ _ _ _ Geo). }
destruct Geo as[BufKey Ord Bound Buf Align Bend Floor].
pose proof(proj1 Ord)as O.
pose proof Prior as((BsG&_) & (idx&hp&key&j&bl&tab&_&_&_&_&_&_&_&Arr&_&BG&_&Sp&_) &_).
rewrite BsG in BG;injection BG as<-.
assert(DirLow:floor<=w2n dir).
{ destruct Cat as(hc&pts&rs&zs&os0&fs0&ix&Hc&Dir&Blocks&Trans&GroupC&StrongC&Apart&N0&Width0&Low0&Ready0&Area&Scratch0&Spec&Floors&_);exact(proj1 Floors). }
assert(Ms:sourceBase<=w2n msg).
{ pose proof Rt as(_&_&_&_&_&_&_&BL&TL&MF&_).
assert(sourceBase<=w2n YG)by(vm_compute;discriminate);lia. }
pose proof(proj1(proj2(Fields(pl+n2w 48)%w(or_introl eq_refl))))as Low.
rewrite Yo in Low by(pose proof(w2n_lt bs);lia).
assert(Wide:forall a,wanted a ->(104<=w2n a/\w2n a+8<=floor) /\ Yfd owns(N.max(w2n nib+64)(w2n YG))bs arr buf a).
{ intros a[Old|(L&S&Nib)];[exact(Fields a Old)|].
specialize(Nib nib).
rewrite<-(Yj3 input ctxt s0 k sys Yba en D(reached_trans _ _ _ _ _ _ Out Site)Here)in Nib.
specialize(Nib Ni).
assert(104<=w2n YG)by(vm_compute;discriminate).
unfold Yfd;split;[lia|].
split;[lia|split;[lia|split;[left;lia|split;[left;lia|]]]].
exists(n2w 88:word 64),(w2n bs+80-88);split.
- left;left;left;right;right;right;right;right;split;reflexivity.
- unfold YA;change(w2n(n2w 88:word 64))with 88;lia. }
assert(Selected:forall a,wanted a ->(88<=w2n a/\w2n a+8<=w2n bs) \/Ygt pl bo a).
{ intros a W;pose proof(proj1(Wide a W));destruct W as[H0|[H0 _]];[right;exact H0|left;lia]. }
destruct(YhbN input ctxt s0 k out sys en t tailfin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib livefloor kbuf address wanted D(Yab _ _ _ D)Out(reached_trans _ _ _ _ _ _ Site Here)ltac:(lia)DirBuf Ord ltac:(lia)PL BO BOend(fun a W=>proj1(Wide a W))Selected Ms Init KB Ni ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Bend Align Stable(fun a W=>proj2(Wide a W))U P ltac:(lia)Cb Rb Arr Buf Floor(reached_trans _ _ _ _ _ _ Out Site)Here BufKey O ltac:(lia)Ret Rt Len Packet Dom Byte Keep Keys Cat Zero Warm Fields0 Em0 Inc)as(b&final&hp0&outer&sources&Build&BRun&Fr&Dir&Nil&SafeRows&End).
exists b,final,hp0,outer,sources;split;[exact Build|split;[exact BRun|split;[exact Fr|split;[exact Dir|split;[exact Nil|split;[exact SafeRows|]]]]]].
intros Sites;destruct(End Sites)as(CacheMark&Index&Rows&Output&_&_&Post).
destruct(Post(fun _ W=>or_introl W))as(Catalog&Words).
split;[exact CacheMark|split].
{ exists en,t,last,packet,tx,log,buf,dir,floor,msg,fence,first,stop.
refine(conj Tail(conj Name(conj Inc(conj Mark(conj Last(conj _(conj Journal(conj Early(conj Packet(conj _(conj Rows(conj Output(conj(fun a H=>Words a(or_introl H))Catalog))))))))))))).
- constructor;assumption.
- unfold bytes in Len;lia. }
split;[|exact Words].
intros Sponge Next.
assert(Visit:reached sys_body sys YoD t)by(eapply reached_child;[exact Tail|rewrite system_incorporate_shape;apply seq_right_run;exact Inc]).
assert(OutM:Ya t(strlit "out")packet)by(unfold Ya;rewrite(Yh8 _ _ _ _ Inc);exact Name).
pose proof(YaP _ _ _ _ Visit)as VisitTime;rewrite Run,Mark in VisitTime;cbn[snd]in VisitTime.
assert(EntryMap:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
apply(YnZ last returned bs Last).
exact(YhbO start t last lower rv bs tx packet stop msg fence first _ Sponge EntryMap(Yab _ _ _ D)U P(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Visit))OutM Mark ltac:(lia) (proj1 Catalog)Packet ltac:(unfold bytes in Len;lia) (or_intror(conj eq_refl eq_refl))(Index Next)).
Qed.
End Qc9k.
Module Qc9l.
Import Qb8Y Qb8X Qan Q6V QAg Qbpn Qaa Qb7Z Qb7c QboW QU QGF Qno Qet Q8L Qkh QbI Qb5s QbRu QbQy QoD Qc2g Qb8R QE1 QGi Qag Qew QbW Q2M Qc8o Qb8T.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC QbS Qdi Qat Qee Qcf Qai QbT Qfp QZ QaI QU QaG Qab QN QT QJ QG QtL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qbqc QaI Qcf Q9t Q6S.
Import Qc2g Qy9 FrameIterationWork QaF Ql3 Qb5k.
Import QN Qb5E Qfp Qb2 QwL Qb7c.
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
Import QaC QZ Qat QbS QU QbT QfA QcA QJ.
Import alignment.
Import QAg QgI Qai.
Import panLang.
Import QAg Qae.
Import QzN QDm QwL.
  Import QCr QwX QtL Qai QzB.
Import list.
Import pan_commonProps.
Import Qae QaC QU QT QJ QZ Qat.
Import Base.
Import words alignment.
Import QT QU Qab QJ Qae.
Import QbS QaC QG QgI QfA Qat QwL Qbow.
Import QzN Quu QzB QAg QwX Qvp Qtr QCr QZ Qc3g Qy9 Ql3 Qno Qb7c QdS Qxr QKZ QaCp QbT QtL.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import QaD Qc6A Qc6E.
  Import Qc3j Qaf QTp QdT QaiT Q63 Qcb Qan QG QY Qac Qah Qb9 QpW QaW Qc6G Qayb Qbqp Qbqq QwS QaT Qaa Qar Qc6H QGi Qb8F Qc65 Qc8p QNV Qbq3 Qbq2 Qau Qc9k Ql3 QQ Qab.
Theorem YhbR input ctxt s0 k beacon sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO beacon ->Ya beacon(strlit "pl")pl ->YxO Yk3 beacon sys ->reached QG.entry_call start sys_body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(sys_body,sys)=(Some(panSem.Return rv),fin) ->YbR beacon bo arr pl rows n bs cell ->w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->exists after tailfin child msg before mark last packet tx log buf dir floor fence first target stop address,YNj after tx log address/\fresh_keep_h sys after tx/\ Ya after(strlit "msg")msg/\YbD after msg/\ FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ reached sys_body sys YaA after/\evaluate(YaA,after)=(Some(panSem.Return(ValWord child)),tailfin) /\ reached sys_body sys YeH before/\Ya before(strlit "out")packet/\ evaluate(Yba,before)=(None,mark) /\evaluate(YoD,mark)=(Some(panSem.Return rv),last) /\ Yl fin=Yl last/\clock fin=clock last/\ Ya sys(strlit "target")target/\system_builder_geometry sys bs tx arr buf floor/\ w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop/\ let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let wanted:=scan_words start pl bo in let FrameOK:=Y8G dir buf sys before \/Yeyq start sys lower dir buf in let Shared:=(FrameOK \/Y8G dir buf sys tailfin) /\YeZ tailfin bs arr/\YvV tailfin bs in let Common:=Shared/\YbD tailfin msg in let Inv:=YDe bs pl rows n bo arr tx log buf cell dir msg fence first floor owns in let Goal:=Qc9i.YhbM start sys mark bs arr packet/\YNt sys fin rv bs pl rows n bo arr cell/\YhbP before fin bs/\(forall a,wanted a ->memory mark a=memory before a)in(exists launch launched head endrun ret,reached YaA after Yce launch/\ evaluate(Yce,launch)=(Some(panSem.Return(ValWord child)),launched) /\ Yko launch child/\YE launch child/\YaV launch bs tx msg fence first owns/\ reached Yce launch driver head/\evaluate(driver,head)=(Some(panSem.Return ret),endrun) /\ Yl tailfin=Yl endrun/\YGw head tx log address/\ YaV head bs tx msg fence first owns/\Inv head/\(Ycp head/\(forall ev,YE head ev ->Yad head ev) /\Y4m head/\((forall ev,YE head ev ->YdH head ev) /\YIT head) /\(forall ev,YE head ev ->Yj head ev 112=panSem.Word msg)) /\Yr6 msg tx head/\YhUk head tx/\lower<=clock endrun/\ (forall parent,packet_live head head parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)) /\ let Live:=YhG bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in((forall x y,reached driver head Ybq x ->Ya x(strlit "done")(n2w 1) ->evaluate(Ybq,x)=(None,y) ->lower<=clock y ->Yetm head x y ->~Yeu3 x ->Inv x ->Ycp x ->driver_orders bs pl bo msg tx head x ->Live x ->((Inv y/\driver_orders bs pl bo msg tx head y) /\Yetf bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)y) /\(Ya y(strlit "go")(n2w 0) \/Ycp y/\Live y)) -> (forall x y(op:word 8),reached driver head Yz x ->eval x Yar=Some(ValWord(w2w op)) ->~Ye5 x op ->evaluate(Yz,x)=(None,y) ->lower<=clock y ->Inv x ->Ycp x ->driver_orders bs pl bo msg tx head x ->Live x ->(Inv y/\driver_orders bs pl bo msg tx head y) /\Ycp y/\(~YetU x ->Live y)) ->Inv tailfin/\Inv before/\Yr6 msg tx tailfin/\YezV sys lower pl bo/\ (forall a,Yezo head bs pl bo a ->memory endrun a=memory head a) /\ Yetf bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)tailfin) /\ ((exists ep fin0,mapped ep/\Yh2S bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(cache_safe_row tailfin)ep(w2n packet+96) /\evaluate(YoN,ep)=(None,fin0) /\Yl tailfin=Yl fin0) ->Inv tailfin ->Inv before ->Common ->Yb6 tailfin tx ->exists b final hp0 outer sources,reached Yba before Ybp b/\ evaluate(Ybp,b)=(None,final) /\Yl b=Yl before/\ YhW b tx hp0 outer sources/\ ((exists h0 o,Yn tailfin h0/\YhW tailfin tx h0 o nil) ->sources=nil) /\ (forall r,List.In r sources ->Yav r=32 ->cache_safe_row tailfin r) /\ ((wanted(pl+n2w 48)%w/\ Yh1v b bs pl tx msg fence first(YWK before dir buf packet) /\ forall(_:exists v,Ygm sources v),YhYd b bs pl msg sources/\ forall mid,reached Ybp b YbH mid ->let Loop:=fun X u=>YkK u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Done:=fun u=>((exists X,Loop X u/\Ydf u bs tx buf arr msg owns X/\YhC u hp0 sources X/\YlS u bs bo buf(Ydd sources) /\YjC u bs tx buf arr) /\YbG u msg) /\YmW b u tx wanted/\Yj4 mid u tx in(forall s X,reached YbH mid(Yh guestFn_idx_start_storage)s ->Done s ->Ymh s msg ->Loop X s ->Ydf s bs tx buf arr msg owns X ->YS3 mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->FLOOKUP(globals s)Ybt=Some(ValWord buf) -> (forall addr,Ya s(strlit "addr")addr ->YnD s tx addr) ->YUA start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X(YvB s sources) /\ forall t v,evaluate(Yh guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->Loop(Yg0 s t X)t ->Ydf t bs tx buf arr msg owns(Yg0 s t X) ->YhC t hp0 sources(Yg0 s t X) ->YS3 mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(Yg0 s t X)sources)) ->Goal))).
Proof.
intros D start Beacon Local Entry Root U P Time Run Prior Sp Cell.
assert(Cut:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(YhRR input ctxt s0 k beacon sys lower bo arr pl rows n bs cell D Beacon Local Root Entry Cut U P Prior Sp Cell)as(First&Frame&Pair).
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Y0g sys fin rv(YJ _ _ C0 _ _ Root)Run)as(ptr&Operand).
destruct(YdYs input ctxt s0 k sys lower ptr D Root Operand Cut U P)as(out&si&pl' &bs' &hp&_&_&Out&Site&_).
destruct(YhUt input ctxt s0 k out beacon sys fin lower bs pl rows n bo arr cell rv D Beacon First Frame Out Site U P Time Run Pair Cell)as(after&tailfin&child&msg&before&last&packet&tx&log&buf&dir&floor&fence&first&target&stop&address&AF&TA&MsgA&WarmA&Journal&At&Child&Tail&Name&Both&End&Clock&Target&Geo&Packet&Span96&Publish&TxKeep&Branch).
assert(Len:96<=w2n stop-w2n packet)by lia.
rewrite system_incorporate_shape in Both.
destruct(YaE Yba YoD _ _ _ eq_refl Both)as(mark&Inc&Mark).
exists after,tailfin,child,msg,before,mark,last,packet,tx,log,buf,dir,floor,fence,first,target,stop,address.
split;[exact AF|];split;[exact TA|];split;[exact MsgA|];split;[exact WarmA|].
split;[exact Journal|split;[exact At|split;[exact Child|]]].
split;[exact Tail|split;[exact Name|split;[exact Inc|split;[exact Mark|]]]].
split;[exact End|split;[exact Clock|split;[exact Target|split;[exact Geo|]]]].
split;[exact Packet|split;[exact Span96|]].
intros owns wanted FrameOK Shared Common Inv Goal.
destruct(Yh3W input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Time Run Pair Cell)as(a2&f2&c2&b2&p2&A2&T2&B2&O2&D2&E2&K2&G2).
destruct(Yh3Z sys after tailfin before a2 f2 b2 child c2 packet p2(YJ _ _ C0 _ _ Root)At Child Tail Name A2 T2 B2 O2 D2 E2 K2 G2)as(Dom&Byte&Keep&Keys).
assert(Build:Inv before ->FrameOK ->Yj before dir 24=Word(n2w 0) /\YeMp(fun _ _=>False)buf dir buf before/\YzG before).
{ intros(_& (hpB&parts&recs&zones&os&fs&ix&_& (_&Acc&_) &_) &_)Ok.
exact(YhV0 input ctxt s0 k beacon sys before fin rv lower dir buf D Beacon Entry Root U P Time Run Tail(system_builder_key _ _ _ _ _ _ Geo)Acc Ok). }
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(InitScan:Inv before ->Yb6 tailfin tx ->YbD tailfin msg ->Yj before dir 24=Word(n2w 0) ->YeMp(fun _ _=>False)buf dir buf before ->YzG before ->let X:=YWK before dir buf packet in YPq before bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\ Ydf before bs tx buf arr msg owns X).
{ intros Published Fields Warm Zero Slab Pairs.
pose proof(proj1 Published)as(_&_&_&_&_&_&_&_&TF&_).
assert(Bs:88<=w2n bs)by(pose proof Prior as((_&PlLow&Lo&_) &_);lia).
apply(YhUz sys before bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns Published Pairs Geo Bs(or_intror(conj eq_refl eq_refl))Len Packet);[| |exact Zero|exact Slab].
- apply(Yh7 tailfin before tx Fields).
intros spec I;pose proof(YC9 spec I).
unfold Yj;apply TxKeep;unfold YA;rewrite Yo by(pose proof(w2n_lt fence);lia);lia.
- pose proof(w2n_lt stop).
refine(YrU tailfin before msg ltac:(lia)_ Warm).
intros a Within;apply Keep;intros i I E;subst a.
unfold YA in Within;rewrite Yo in Within by lia;lia. }
destruct Branch as(launch&launched&head&endrun&ret&Visit&Launch&Quiet&Active&Group&Head&Drive&E&Seed&Joint&Placed&Orders&Marks&_).
pose proof(YezO head bs pl rows n bo arr tx log buf cell dir msg fence first floor owns Joint)as Initial.
exists launch,launched,head,endrun,ret.
split;[exact Visit|split;[exact Launch|split;[exact Quiet|split;[exact Active|split;[exact Group|]]]]].
split;[exact Head|split;[exact Drive|split;[exact E|split;[exact Seed|split;[exact(proj1 Joint)|split;[exact Initial|]]]]]].
assert(EndTime:lower<=clock endrun).
{ pose proof(YaP _ _ _ _ At)as T;rewrite Run,Child in T;cbn[snd]in T.
pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ Visit Head))as R.
rewrite Child,Drive in R;cbn[snd]in R;lia. }
split;[exact Placed|split;[exact Orders|split;[exact Marks|split;[exact EndTime|]]]].
assert(Low:sourceBase<=w2n bs)by(unfold sourceBase;change(w2n YG)with 2701132496 in Sp;lia).
pose proof(Yg8b bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)head owns(proj1 Joint)(fun _ _ W=>or_introl W)Low Seed)as Packets.
split;[exact Packets|].
intros Live;split.
{ intros Done Step.
assert(B80:w2n bs+80<=w2n log)by exact(YhPC input ctxt s0 k out sys lower bs pl rows n bo arr cell tx buf floor log D Out Site Cut U P Pair Geo Journal).
pose proof Seed as(_&Addr&AfterLog&_).
assert(LS:Live head).
{ destruct(Packets child)as(prior&R&Fl&_);exists prior;exact(conj R Fl). }
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))as Seen.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YezS head endrun ret lower bs pl rows n bo arr tx log buf cell dir floor msg fence first owns address(w2n packet+96) (driver_orders bs pl bo msg tx head)Low B80 AfterLog Addr LS(fun _ _ W=>or_introl W) (path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Seen))Initial(conj Orders(fun _ _=>eq_refl)) (proj1 Placed) (Yezr bs pl bo msg tx head) (fun x y hp _ _ H Keep G=>Yezs head x y bs pl rows n bo arr tx log buf msg fence first packet stop hp H Keep(proj1 G))Done Step Drive EndTime)as((EndInv&EndOrders&Early) &Returned).
pose proof(YezQ endrun tailfin bs pl rows n bo arr tx log buf cell dir msg fence first floor owns E EndInv)as Final.
assert(Cs:code sys=Yi)by exact(YJ _ _ C0 _ _ Root).
assert(Kt:keeps_key(Yaf true)YhK YaA=true)by(vm_compute;reflexivity).
assert(St:FLOOKUP(globals before)(Yaf true)=FLOOKUP(globals tailfin)(Yaf true)).
{ rewrite(proj1(YeMt sys before _ Cs Tail)).
rewrite(Yap _ _(proj1 system_keeps_builder_globals)(YaA,after)(YJ _ _ Cs _ _ At)Kt _ _ Child).
symmetry;exact(proj1(YeMt sys after _ Cs At)). }
assert(Mt:mapped tailfin)by exact(YI _ _ _ _ Child(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)At)).
pose proof(YhYb tailfin before bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Mt Final Packet(or_intror(conj eq_refl eq_refl))Len Dom Byte Keep Keys St)as Published.
split;[exact Final|split;[exact Published|split;[exact(Y8a msg tx endrun tailfin(f_equal(@memory _ _)E)EndOrders)|]]].
split;[|split;[exact Early|];exact(Yetg bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)endrun tailfin E Returned)].
exact(YezX input ctxt s0 k beacon out sys fin lower bs pl rows n bo arr cell rv head endrun ret D Beacon First Frame Out Site U P Time Run(YesH sys bo arr pl rows n bs cell Pair)Cell Seen Drive(fun a W=>Early a(or_introl W))). }
intros Result Final Pub((SlabCase&Rows&Em) &Warm)Fields.
pose proof(YhYa tailfin before bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(proj1 Final)(proj1(proj2 Final))Packet(or_intror(conj eq_refl eq_refl))Dom Byte ltac:(intros h H a _ Ap;apply Keep;intros i I E0;subst a;pose proof(w2n_lt stop);rewrite Yo in Ap by lia;lia)Rows)as Rb.
assert(Ok:FrameOK).
{ destruct SlabCase as[Ok|Old];[exact Ok|left].
pose proof(proj1 Final)as(_&_&_&_&_&_&_&_&TxEnd&Fence&_).
pose proof(w2n_lt stop);pose proof(system_builder_buffer_bound _ _ _ _ _ _ Geo).
intros a Lo Hi;rewrite Keep;[exact(Old a Lo Hi)|].
intros i I E0;subst a;rewrite Yo in Hi by lia;lia. }
destruct(Build Pub Ok)as(Zero&Slab&Pairs).
pose proof(InitScan Pub Fields Warm Zero Slab Pairs)as Scan.
destruct Pub as(_&Cat& (Cb&_)).
exact(YhbQ input ctxt s0 k out beacon sys before mark tailfin last fin after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower first(n2w 0)address target rv child D Out Site Beacon Local First Frame Target Pair Cell Geo Journal Run Time Tail Name Inc Mark End U P(ex_intro _ _(conj(fun _ _ I=>I)Scan))Cb Rb At Child(or_intror(or_intror Result))Len Packet Cat Zero Warm Fields Em).
Qed.
End Qc9l.
Module Qc9m.
Import Qeg.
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
Import alignment.
Import Ast.
Import Parameters SourceSemantics.
Import Parameters.
Import SourceSemantics.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import list.
Import finite_map alist.
Import Base.
Import SourceSemantics Parameters.
Import QaD Q8E QasP Qew QT Qb7Z QU QwM QaN QQ QKI Qac QJ Qab Qfn QN Qa1 QcE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation Yp1:=(Yh guestFn_get_pre_tx_storage).
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
Import QbpP ProtectedGlobal.
Section Completed.
Context {F:Type}(en:state 64 F)(addr buf:word 64).
Hypothesis M:mapped en.
Hypothesis Fit:w2n buf+64<=dimword 64.
Local Definition complete p:=forall s t rv,reached index_body en p s ->Ya s(strlit "addr")addr ->Ya s(strlit "kb")buf ->evaluate(p,s)=(Some(panSem.Return rv),t) ->(globals t=globals s/\Yh1F buf s t) \/Yh1G en buf t rv.
Local Lemma complete_key p q:YBw p ->falls_through p=true ->complete q ->complete(Seq p q).
Proof.
intros Piece Fall Next s t rv At A K Run.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YaE _ _ _ _ _ Fall Run)as(u&Put&Tail).
destruct(YMe s u buf p Piece(proj1 Ms)K Fit Put)as(Loc&Around).
destruct(Next u t rv(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Put))ltac:(unfold Ya;rewrite Loc;exact A)ltac:(unfold Ya;rewrite Loc;exact K)Tail)as[(Global&D&B&Keep)|Done];[left|now right].
destruct(evaluate_invariants _ _ _ _ Put)as(Dom&_&Byte&_).
split.
- rewrite Global;apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _(YvL k 5)p _ s u _(proj1 Ms)Put).
destruct Piece as[->|[->| ->]];reflexivity.
- split;[now rewrite D|split;[now rewrite B|intros a J;rewrite(Keep a J);exact(Around a J)]].
Qed.
Local Lemma complete_lookup retshape args g e:complete(DecCall(strlit "m")retshape(strlit "htab_get")args(Seq(If g(panLang.Return e)Skip)(Yrd true))).
Proof.
intros s t rv At A K Run.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Yfc _ _ _ _ _ _ _ _ _ _ At Run)as(vs&body&ls&rt&val&mid&last&Args&Look&Enter&Get&Post&Tail&Exit&Cl).
rewrite(proj1 Ms)in Look;lookup_merge_table_body Look(Yh guestFn_htab_get).
pose proof(YwX(set_locals ls(dec_clock s))mid val(proj1 Ms)Get)as Frame.
lazymatch type of Tail with evaluate(_,?x)=_=>set(pre:=x)in*end.
assert(Fr:Yl pre=Yl s)by exact Frame.
assert(Same:forall a,memory pre a=memory s a)by(intro a;exact(f_equal(fun x=>memory x a)Fr)).
destruct(Ye4r _ _ _ _ _ _ _ _ Post Tail)as[Hit|(Visit&Body)].
- left;pose proof(eq_trans Exit(eq_trans Hit Fr))as E.
split;[exact(f_equal(@globals 64 F)E)|].
exact(conj(f_equal(@memaddrs 64 F)E)(conj(f_equal(@be 64 F)E)(fun z _=>f_equal(fun a=>memory a z)E))).
- right.
assert(Loc:forall n,n<>strlit "m" ->FLOOKUP(locals pre)n=FLOOKUP(locals s)n).
{ intros n Ne;unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
destruct(Ye4p true index_body en pre last addr buf rv(proj1 M)Visit ltac:(unfold Ya;rewrite Loc by discriminate;exact A)ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Body)as(g0&mid0&u&z&val0&_&_&_&_&AtU&_&KB&Alloc&Ez&Cz&_).
exists u,z;exact(conj AtU(conj KB(conj Alloc(conj(eq_trans Exit Ez)(eq_trans Cl Cz))))).
Qed.
Theorem YhbS t rv:Ya en(strlit "addr")addr ->FLOOKUP(globals en)Ybt=Some(ValWord buf) ->evaluate(index_body,en)=(Some(panSem.Return rv),t) -> (globals t=globals en/\Yh1F buf en t) \/Yh1G en buf t rv.
Proof.
intros Addr Key Run.
pose proof(reached_root index_body en)as At.
destruct(YC4 _ _ _ _ _ _ _ _ _ At Run)as(x&last&Read&_&Visit&Tail).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w&z&R&E&Final).
rewrite Read in R;injection R as<-;rewrite Tail in E;injection E as<-.
change(FLOOKUP(globals en)Ybt=Some x)in Read;rewrite Key in Read;injection Read as<-.
assert(Ex:Yl t=Yl last)by(rewrite Final;reflexivity).
assert(Cl:clock t=clock last)by(rewrite Final;reflexivity).
lazymatch type of Tail with evaluate(?q,?st)=_=>assert(P:complete q); [|destruct(P st last rv Visit ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[discriminate Bad|exact Addr])ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Bad];[reflexivity|exfalso;apply Bad;reflexivity])Tail)as[(Global&D&B&Keep)|(u&z&Au&Ku&Ev&Ez&Cz)]]end.
- repeat first[solve[apply complete_lookup]|apply complete_key;[unfold YBw;auto 6|reflexivity|]].
- left;rewrite Final;exact(conj Global(conj D(conj B Keep))).
- right;exists u,z;exact(conj Au(conj Ku(conj Ev(conj(eq_trans Ex Ez)(eq_trans Cl Cz))))).
Qed.
End Completed.
End Qc9m.
Module Qc9n.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qdr QeJ Qks QDN Qie Qar QQ Qae Qeh.
Open Scope N_scope.
  Lemma YhbT {F}(s t:state 64 F)h top dir parts records zones(old next:word 64->N->Prop):YcV s h dir parts records zones ->mapped s ->memaddrs t=memaddrs s ->be t=be s ->Yn t top ->w2n h<=w2n top ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") -> (forall b len,YeE s h dir parts records zones b len ->forall a,YA b len a ->memory t a=memory s a) -> (forall p k,old p k ->YcI parts records zones p k) -> (forall p k,next p k ->old p k \/ (w2n h<=w2n p/\24<=k/\w2n p+k<=w2n top)) ->exists more,YpS h parts records zones more records zones/\ YcV t top dir more records zones/\ forall p k,next p k ->YcI more records zones p k.
Proof.
intros Cat M D B Pt Grow Name Keep Prev Origin.
destruct(N.le_gt_cases(w2n h+24)(w2n top))as[Large|Small].
- exists(Yqg parts h top);split.
+split;[intros b l P;now left|split;[intros ad R;now left|intros b l R;now left]].
+split;[exact(Yp0 s t h top dir parts _ records zones Cat M D B Pt Grow(or_intror(conj eq_refl Large))Name Keep)|].
intros p k J;destruct(Origin p k J)as[Old|(Low&Wide&End)].
*destruct(Prev p k Old)as((b&l&P&A) &Rest).
split;[exists b,l;split;[now left|exact A]|exact Rest].
*destruct Cat as(_&_&_&Fit&_&Lists).
destruct Lists as[_ Rows _ _ _ Limit].
split;[exists h,(w2n top-w2n h);split;[right;auto|lia]|split].
-- intros ad R;destruct(Rows ad R)as(b&l&S&U&V).
pose proof(Fit b l S);left;lia.
-- intros ad j b l R Z;pose proof(Limit ad j b l R Z);left;lia.
- exists parts;split;[apply Y5a|split].
+exact(Yp0 s t h top dir parts _ records zones Cat M D B Pt Grow(or_introl eq_refl)Name Keep).
+intros p k J;destruct(Origin p k J)as[Old|(Low&Wide&End)];[exact(Prev p k Old)|lia].
Qed.
End Qc9n.
Module Qc9o.
Import Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT Qiq Qey Qab QJ QaL Qae Qad.
Open Scope N_scope.
Import Qbi Qbk QbA Qde Qa0 Qa7 QaQ QaT.
Import QMw Qlr.
Lemma YhbU {F}(s t:state 64 F)bs tx msg fence first hp stop(owns X:word 64->N->Prop) (oldParts next:word 64->N->Prop):YZ s bs tx msg fence first(fun b n=>owns b n \/oldParts b n) ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->YjX s bs tx msg owns X ->Ycd X s t -> (forall p k,next p k ->oldParts p k \/ (88<=w2n p/\24<=k/\w2n hp<=w2n p/\w2n p+k<=w2n stop)) ->YZ t bs tx msg fence first(fun b n=>owns b n \/next b n).
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Ptr.
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
intros Stop Al Span BG TG Dom Byte Cover Kept Origin.
assert(Small:Ydc s hp owns((old++fresh)++warm)).
{ split;[|exact(proj2 Gr)];intros r I;destruct(proj1 Gr r I)as(Rd&Gap).
split;[exact Rd|intros u k b n J;exact(Gap u k b n(or_introl J))]. }
assert(Keep:forall a,YiD bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a C;destruct(Cover hp old fresh warm Ptr Block Tx Warm Small a C)as(p&l&J&W);exact(Kept p l a J W). }
exists stop,old,fresh,warm.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|split;[exact Unique|]].
-- pose proof(Yls s t hp stop _ _ Gr(proj1 Span)Dom Byte(fun r b len a I Seg W=>Keep a(or_intror(or_intror(or_intror(ex_intro _ r(ex_intro _ b(ex_intro _ len(conj I(conj Seg W))))))))))as After.
split;[|exact(proj2 After)];intros r I;destruct(proj1 After r I)as(Rd&Gap).
split;[exact Rd|intros p k q l[J|J]S].
++exact(Gap p k q l(or_introl J)S).
++destruct(Origin p k J)as[Prev|(_&_&Low&_)].
**exact(Gap p k q l(or_intror Prev)S).
**destruct(proj1(proj1 Gr r I))as(Base&_&Wide&Live).
pose proof(YcF s hp _ _ _ _ Live Base Wide q l S).
right;lia.
-- intros b len[J|J].
++pose proof(Bounds b len(or_introl J));lia.
++destruct(Origin b len J)as[Old|New];[pose proof(Bounds b len(or_intror Old))|];lia.
Qed.
End Qc9o.
Module Qc9p.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaC QbW Qat QeJ QbS Qk3 Qau Qae.
Open Scope N_scope.
Import alignment.
Import Parameters.
Import QeY.
Import Qc9n Qc9o Qb6w Qeh Qlr QMw Qad QQ Qb4t Qa7 Qcy Qcv.
Import list.
Definition YhbV {F}(s:state 64 F)dir(X Y:word 64->N->Prop)h parts records zones:= (forall b n,YeE s h dir parts records zones b n ->X b n) /\ (forall p k,Y p k ->YcI parts records zones p k) /\ forall ix,FLOOKUP(globals s)(Yaf false)=Some(ValWord(Yq ix)) ->YaC s h ix ->Yau Y ix.
Lemma YhbW {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)h top(X old next:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u(Y:word 64->N->Prop)extra=>YdW u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first(fun b k=>owns b k \/Y b k)extra in mapped s ->Reg s old(YhbV s dir X old) ->Yn s h ->Yn t top ->aligned 3 top ->w2n h<=w2n top<=w2n Yy ->YjX s bs tx msg owns X -> (forall ix,FLOOKUP(globals s)(Yaf false)=Some(ValWord(Yq ix)) ->YaC s h ix ->forall b n,YV ix b n ->X b n) -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yaf false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->Ycd X s t -> (forall p k,next p k ->old p k \/ (88<=w2n p/\24<=k/\w2n h<=w2n p/\w2n p+k<=w2n top)) ->Reg t next(fun hp ps rs zs=>(forall p k,next p k ->YcI ps rs zs p k) /\ forall ix,FLOOKUP(globals t)(Yaf false)=Some(ValWord(Yq ix)) ->YaC t hp ix ->Yau next ix).
Proof.
intros owns Reg M(Rt&Catalog)H P Al Span Cover Ic Names D B Keep Origin.
split.
- exact(YhbU s t bs tx msg fence first h top owns X old next Rt H P Al Span(Names _(or_introl eq_refl))(Names _(or_intror(or_introl eq_refl)))D B Cover Keep Origin).
- assert(Pre:YdW s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YhbV s dir X old)).
{ split;[exact(Yet s bs tx msg fence first _ _ Rt(fun _ _ J=>or_introl J))|exact Catalog]. }
destruct Catalog as(hp&a&r&z&os&fs&index&Ptr&_&_&_&_&_&_&Name&_&_&Rd&_).
assert(hp=h)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst hp.
refine(proj2(Yewg s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first h top X _(fun hp ps rs zs=>(forall p k,next p k ->YcI ps rs zs p k) /\ forall ix,FLOOKUP(globals t)(Yaf false)=Some(ValWord(Yq ix)) ->YaC t hp ix ->Yau next ix)M Pre H P Al Span Cover _ Ic Names D B Keep)).
intros parts records zones o f(Read&Prot&Gap)Dir _ _ _ _.
destruct(YhbT s t h top dir parts records zones old next Dir M D B P(proj1 Span) (Names _(or_intror(or_intror(or_introl eq_refl)))) (fun p l J a=>Keep p l a(Read p l J))Prot ltac:(intros p k J;destruct(Origin p k J)as[O|N0];[now left|right;lia]))as(more&Growth&Cat&Safe).
exists more,records,zones;split;[exact Growth|split;[exact Cat|split;[exact Safe|]]].
intros ix N0 R.
rewrite Names,Name in N0 by(cbn;tauto);injection N0 as Eq.
assert(After:YaC t top index).
{ pose proof Rd as(Base&W&Wide&Live).
refine(conj Base(conj W(conj Wide _))).
refine(Yf3 s t h top _ _ _(table_lanes index)_ Live(proj1 Span)W eq_refl D B _).
intros b len x J;exact(Keep b len x(Ic index Name Rd b len J)). }
assert(index=ix)by(exact(Ya8 t top top index ix(YaQ t top index After)(YaQ t top ix R)Eq)).
subst ix;intros p k q l J S;destruct(Origin p k J)as[Old|(_&_&Low&_)].
+exact(Gap index Name Rd p k q l Old S).
+right;exact(N.le_trans _ _ _(YerS s h index Rd q l S)Low).
Qed.
End Qc9p.
Module Qc9q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaC Qboz QbW Qat Qeo Qeh QbS Qcv Qk3 QjQ QpU Qbi Qar Qau Qlr QayG Qae Qcy.
Open Scope N_scope.
Import alignment.
Import QbpB Qc9p QMw.
Theorem YhbX {F}(s:state 64 F)h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item:88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->Yn s h ->Yh0c s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Y:=Yh0b msg st item in Y6m s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(fun X=>YdW s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first(fun p k=>owns p k \/Y p k)(YhbV s dir X Y) /\YBc s h buf X/\Yau X item/\Yau(YV st)item).
Proof.
intros L PL B O A K F0 H(Named&Size&Live&Loc&Gap&Order&Runtime&hp&parts&records&zones&old&fresh&index&Ptr&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat&Shield&Clear) &Last).
assert(hp=h)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst hp.
intros owns Y.
pose proof(YdZ s bs tx msg fence first _ owns(fun _ _ Z=>or_introl Z)Runtime)as Base.
split;[exact Base|exists h,parts,records,zones,old,fresh,index];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact Last].
intros ix N R.
pose proof Runtime as(top&os&fs&ws&P&_&_&Bt&Tf&Fm&_&_&_&_&Block&Tx&Warm&Gr&_).
assert(top=h)by(unfold Yn in P,H;rewrite H in P;now injection P);subst top.
set(X:=Yh0D s h bs tx msg pl bo owns dir parts records zones ix).
split.
{ split;[exact Runtime|exists h,parts,records,zones,old,fresh,index];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact Last].
split;[intros b len C;do 5 right;left;exact C|exact(conj Shield Clear)]. }
assert(Disjoint:forall b len p k,X b len ->Y p k ->YU b len p k).
{ intros b len p k C J;destruct(Order p k J)as(Low&Tx0&Msg&Buf).
destruct C as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[D|[I|(oo&ff&ww&q&B0&T0&W0&Gr0&InQ&S)]]]]]]].
1-5:unfold YU in*;lia.
- destruct(Shield p k J)as(Cov&Rec&Lists).
pose proof(proj2(proj2(proj2(proj2(proj2 Dir)))))as Cat.
pose proof(YCL s h dir parts records zones p k Cat Cov Rec Lists b len D);unfold YU in*;lia.
- pose proof(Clear ix N R p k b len J I);unfold YU in*;lia.
- assert(oo=os)by(apply(YhR s h h bs _ _ _ B0 Block);intros r InR;[exact(proj1(proj1 Gr0 r ltac:(repeat rewrite in_app_iff;tauto)))|exact(proj1(proj1 Gr r ltac:(repeat rewrite in_app_iff;tauto)))]).
assert(ff=fs)by(apply(YhR s h h tx _ _ _ T0 Tx);intros r InR;[exact(proj1(proj1 Gr0 r ltac:(repeat rewrite in_app_iff;tauto)))|exact(proj1(proj1 Gr r ltac:(repeat rewrite in_app_iff;tauto)))]).
assert(ww=ws)by(apply(YhR s h h msg _ _ _ W0 Warm);intros r InR;[exact(proj1(proj1 Gr0 r ltac:(repeat rewrite in_app_iff;tauto)))|exact(proj1(proj1 Gr r ltac:(repeat rewrite in_app_iff;tauto)))]).
subst oo ff ww;pose proof(proj2(proj1 Gr q InQ)p k b len(or_intror J)S);unfold YU in*;lia. }
split;[|split;[|exact Gap]].
- exists st;refine(conj Named(conj Size(conj(Live h H)_))).
intros b len p k[C|(-> & ->)]Seg;[exact(Disjoint b len p k C(or_introl Seg))|exact(proj2(proj2(proj2(Order p k(or_introl Seg))))) ].
- intros b len p k C Seg;destruct(Loc p k Seg)as[(StartP&EndP)|High].
+assert(Q:owns(n2w 88)(w2n bs+80-88))by(left;left;left;do 5 right;auto).
assert(index=ix)by(apply(Ya8 s h h index ix(YaQ s h index Ready)(YaQ s h ix R));rewrite N in Name;now injection Name).
subst ix.
destruct C as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[D|[I|(oo&ff&ww&q&B0&T0&W0&Gr0&InQ&S)]]]]]]].
1-5:unfold YU;lia.
*pose proof(proj2(proj2(proj2(proj2(proj2 Dir)))))as Cat.
pose proof(Yvq s h dir parts records zones floor Cat Floor b len D);right;lia.
*pose proof(YQK s h index R b len I);right;lia.
*pose proof(proj2(proj1 Gr0 q InQ)_ _ b len Q S)as Away.
destruct(proj1(proj1 Gr0 q InQ))as(Bq&_&Wq&Rq).
pose proof(YcF s h _ _ _ _ Rq Bq Wq b len S).
unfold YU in*;change(w2n(n2w 88:word 64))with 88 in Away;lia.
+exact(Disjoint b len p k C(or_intror(conj Seg High))).
Qed.
Lemma YhbY {F}(s:state 64 F)h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Y:=Yh0b msg st item in 88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->Yn s h ->Yh0c s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->exists X,YdW s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first(fun p k=>owns p k \/Y p k)(YhbV s dir X Y) /\ YBc s h buf X/\Yau X item/\ (forall b len,X b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h/\w2n pl<=w2n b/\YU b len buf 64) /\ YjX s bs tx msg owns X/\ (forall ix,FLOOKUP(globals s)(Yaf false)=Some(ValWord(Yq ix)) ->YaC s h ix ->forall b n,YV ix b n ->X b n).
Proof.
intros owns Y L PL B O A K F0 H R.
destruct(Yh0H s h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ L PL B O A K F0 H(YhbX s h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item L PL B O A K F0 H R))as(X& (Reg&Live&Gap&_) &Bounds&Cover&_&Ic&_).
exists X;exact(conj Reg(conj Live(conj Gap(conj Bounds(conj Cover Ic))))).
Qed.
End Qc9q.
Module Qc9r.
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
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qat QT Qag Qan Qah QQ QcR Qac Qai Q6B QJ Qab QY Qar Qau QG Qb9f Qae Qad.
Open Scope N_scope.
Import QbOB Qb0 Qqb QyE Qb7Z Qa7 Qcx.
Import Qc9q Qc9p QbpB QbpP Qbqt QbpG.
Theorem YhbZ input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp nib lower ret ws item X st:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ycs s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yn s hp ->aligned 3 hp ->sourceBase<=w2n hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->w2n nib+64<=w2n pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->Ya5 start ws ->YbY s hp ws item ->Yhy s ws bs pl msg X item ->Yh0c s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->evaluate(Ycs,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists top next,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\ Yh0c t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st next/\ YbY t top ws next/\Yhy t ws bs pl msg(Yg0 s t X)next.
Proof.
intros Decl start Sys At U Pair H Al Low Limit Nib NB SB PL B O A K F0 Bs Work Ready Data Res Run Time.
assert(L:88<=w2n pl)by(change(w2n YG)with 2701132496 in SB;lia).
destruct(YhbY s hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item L PL B O A K F0 H Res)as(Y&Reg&_&Away&Bounds&Cover&Ic).
destruct Res as(Named&Size&Live&Loc&Gap&Order&_).
pose proof(proj1 Reg)as(h&_&_&_&Ptr&_&_&_&Tx&FM&MF&FH&_).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
pose proof(YwM s ws bs pl msg X(YdI msg item)item Data(fun p l J _=>J))as Exact.
destruct(Yh3e input ctxt s0 k sys s t bs pl msg hp nib lower ret ws item _ st Decl Sys At U Pair H Al Low Limit Nib ltac:(lia)ltac:(lia)Bs ltac:(lia)ltac:(lia)Named(Live hp H)ltac:(intros p l J;pose proof(proj1(Order p l(or_introl J)));lia)Work Ready Exact Gap Run Time)as(top&next&P&Al' &Span&Name' &Live' &Gap' &WC&DM).
exists top,next;split;[exact P|split;[exact Al'|split;[exact Span|split]]].
2:{ split;[exact WC|].
pose proof Data as(_&_&_&_&_&_&_&InX).
refine(YwM t ws bs pl msg _ _ next DM _).
intros p l _[J|J];[left;exact(InX p l J)|now right]. }
destruct DM as(_&_&_&_&_&_&Loc' &Origin).
split;[exact Name'|split;[exact Size|split]].
- intros x Pt;unfold Yn in Pt,P;rewrite P in Pt;injection Pt as<-;exact Live'.
- split;[exact Loc'|split;[exact Gap'|split]].
+intros p l[J|J];[exact(Order p l(or_introl J))|].
destruct(Origin p l J)as[Old|(_&_&From&_)].
*exact(Order p l(or_intror Old)).
*pose proof(From hp H);unfold YU;lia.
+assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Decl)(YQ guestAst _ s0 Decl)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
refine(YhbW s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp top Y(Yh0b msg st item)(Yh0b msg st next)Ms Reg H P Al' Span Cover Ic _ D Byte _ _).
*intros key In;pose proof ProofBatch0104.QbpG.storage_witness_frame_keys as All.
apply List.forallb_forall with(x:=key)in All;[|cbn in In|-*;tauto].
apply Bool.andb_true_iff in All as(Closed&AtKey);exact(Yap _ _ Closed(_,s)(proj1 Ms)AtKey _ _ Run).
*pose proof(YDJ input ctxt s0 k sys s hp ws item lower Y Decl Sys At U Pair H Limit Work Ready Away ltac:(rewrite Run;exact Time))as Sites.
intros p l a J C;pose proof C as(Q&E);destruct(Bounds p l J)as(F&W&End&Front&_).
apply(Yf39 input ctxt s0 k sys s t ret nib hp a lower Y Decl Sys At U Pair H Limit Nib ltac:(lia)ltac:(lia));[exists p,l;auto|exact Sites|exact Run|exact Time].
*intros p l[J|J];[left;now left|].
destruct(Origin p l J)as[Old|(Q&W&From&To)];[left;now right|].
right;exact(conj Q(conj W(conj(From hp H)(To top P)))).
Qed.
End Qc9r.
Module Qc9s.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qat Qar Qau Qae.
Open Scope N_scope.
Import alignment.
Import Parameters.
Import QbpB QQ Qb4t Qa7 Qcy Qcv.
Import list.
Import Qc9p Qc9q Qb4s Qzv Qac QU QG QJ Qag Qb6c Qb7Z Qcx.
Import SourceSemantics.
Open Scope N_scope.
Theorem Yhba {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)h ws st item ret:mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial(YhT true)s ->88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->Yn s h ->sourceBase<=w2n h ->aligned 3 buf ->Ya s(strlit "kb")buf ->Yh0c s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->YbY s h ws item ->evaluate(YhT true,s)=(Some(panSem.Return ret),t) ->exists next,Yh0c t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop next item.
Proof.
intros M Base Root L PL B O A K F0 H Low Align KB Res Cache Run.
destruct(YhbY s h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item L PL B O A K F0 H Res)as(X&Reg& (ix&Name&Width&R&Gap) &_&Bounds&Cover&Ic).
destruct Res as(Nst&Size&Live&Loc&Apart&Order&_).
assert(ix=st)by(apply(Ya8 s h h ix st(YaQ s h ix R)(YaQ s h st(Live h H)));rewrite Name in Nst;now injection Nst).
subst ix.
pose proof(proj1 Reg)as(hp&_&_&_&H0&Al&Max&_&Tx&FM&MF&FH&_).
assert(hp=h)by(unfold Yn in H0,H;rewrite H in H0;now injection H0);subst hp.
assert(Entry:YerO st h buf X s).
{ exists h,st;exact(conj H(conj Al(conj(conj(N.le_refl _)Max)(conj Name(conj Width(conj R(conj Gap(conj eq_refl(or_introl eq_refl))))))))). }
destruct(YerQ initial(YhT true)s h buf X M Base Root ltac:(intros p k J;pose proof(Bounds p k J);lia) (fun p k J=>proj2(proj2(proj2(proj2(Bounds p k J)))))ltac:(lia)ltac:(lia)Align Low st s t ret(reached_root _ _)KB Entry Run)as((top&next&Ptr&Atop&Span&Named&SizeN&Ready&_&Addr&Orig) &Kept).
assert(Origin:forall p k,YV next p k ->YV st p k \/ (88<=w2n p/\24<=k/\w2n h<=w2n p/\w2n p+k<=w2n top)).
{ intros p k Seg.
destruct(Yexd s t h top(YV st)st next H Ptr Ready Addr Orig(fun _ _ S=>S)p k Seg)as[J|(J&Wide&From&To)].
- now left.
- right;exact(conj J(conj Wide(conj(From h H)(To top Ptr)))). }
exists next;split;[exact Named|split;[exact SizeN|split]].
- intros x P;unfold Yn in P,Ptr;rewrite Ptr in P;injection P as<-;exact Ready.
- split;[exact Loc|split].
+intros p k q l Seg S;destruct(Origin p k Seg)as[J|(_&_&Fresh&_)].
*exact(Apart p k q l J S).
*destruct Cache as(_&_&_&_&Rd);right;exact(N.le_trans _ _ _(YerS s h item Rd q l S)Fresh).
+split.
*intros p k[Seg|J];[|exact(Order p k(or_intror J))].
destruct(Origin p k Seg)as[J|(_&_&Fresh&_)].
-- exact(Order p k(or_introl J)).
-- unfold YU;lia.
*destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
refine(YhbW s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h top X(Yh0b msg st item)(Yh0b msg next item)Ms Reg H Ptr Atop Span Cover Ic _ D Byte Kept _).
-- intros key In;pose proof Qb6c.storage_allocation_frame_keys as All.
apply List.forallb_forall with(x:=key)in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed&AtKey);exact(Yap _ _ Closed(_,s)(proj1 Ms)AtKey _ _ Run).
-- intros p k[Seg|J];[|left;now right].
destruct(Origin p k Seg)as[S|S];[left;now left|now right].
Qed.
End Qc9s.
Module Qc9t.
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
Import Qqb QbpP Qbqr Qbqs QbpB QbpE QbpC Qew QT Qag Qb7Z QU Qaw Qan Qah QboW Qm0 QQ Qac Qai Q6B QJ QaW Qb0 Qab QY QN Qar Qau QG QnX QayN QayG Qae Qd2 Qcx.
Open Scope N_scope.
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import panLang.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Local Opaque Yi guestAst evaluate.
Import Qc8p Qc9m Qc9r Qc9s.
Theorem Yhbb input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X ws item st addr hp rv t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let root:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start root sys ->reached root sys index_body en ->lower<=clock(snd(evaluate(root,sys))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->aligned 3 buf ->FLOOKUP(globals en)Ybt=Some(ValWord buf) ->Ya en(strlit "addr")addr ->YnD en tx addr ->Yh0c en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->Yhy en ws bs pl msg X item ->Yn en hp ->YbY en hp ws item ->w2n ws+40<=w2n bs ->Ya5 start ws ->evaluate(index_body,en)=(Some(panSem.Return rv),t) ->forall Y q,Yhy t ws bs pl msg Y q ->exists st',Yh0c t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st' q.
Proof.
intros D start root Sys At Time U Pair Nib Front PL B O A K F0 Align KB Key ArgIx R Data Ptr Cache End Work Run Y q Q.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Me.
pose proof(Yab _ _ _ D)as Base.
assert(L:88<=w2n pl)by(change(w2n YG)with 2701132496 in Front;lia).
assert(BM:w2n buf+64<=w2n msg).
{ destruct R as(_&_&_&_&_&_& (_&_&_&_&_&_&_&_&Tf&Fm&_) &_);lia. }
destruct(YhbS en addr buf Me ltac:(pose proof(w2n_lt msg);lia)t rv Key KB Run)as[(Gl&Scratch)|(u&last&Hit&LocalK&Ev&E&Cl)].
- pose proof(Yh1I en t ws bs pl msg X item buf L ltac:(lia)BM Data Scratch)as AtT.
pose proof(YhYc t ws bs pl msg _ _ item q AtT Q)as Eq;subst q.
destruct Scratch as(Dom&Byte&Keep).
exists st;exact(Yh0e en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item Me R ltac:(lia)K Gl Dom Byte Keep).
- pose proof(YQN t last ws bs pl msg Y q L(eq_sym E)Q)as LastData.
pose proof(reached_trans _ _ _ _ _ _ Origin Hit)as Root.
assert(Prefix:forall p z h,reached index_body en p z ->Yn z h ->scan_words en z bs msg item ->Yhy z ws bs pl msg X item/\YbY z h ws item).
{ intros p z h Site H Words.
refine(Yh3d en z ws bs pl msg X item hp h L End Ptr H _ Data Cache Words).
exact(proj2(Yaj _ _(proj1 decoder_keeps_ws)index_body en p z(proj1 Me)ltac:(vm_compute;reflexivity)Site)). }
destruct(Yh0m en u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item Me Key KB ltac:(lia)K ArgIx R Hit)as[(R1&Words)|(before&mid&val&Seen& (R1&Words) &Mark&Exit)];pose proof R1 as(Named&Size&Live&Loc&Gap&Order& (h&os&fs&ws0&H&Al&Lim&Bt&Tf&Fm&Mf&Fh&Bs&_) &_);assert(Low:sourceBase<=w2n h)by(unfold sourceBase;change(w2n YG)with 2701132496 in Front;lia);assert(Floor:forall b len,YV st b len ->w2n bs<=w2n b/\YU buf 64 b len)by(intros b len J;destruct(Order b len(or_introl J))as(A0&_&_&Away);split;[lia|exact Away]).
+destruct(Prefix _ _ _ Hit H Words)as(DataU&CacheU).
destruct(Yh3c start u last h buf rv bs msg st ws pl X item M Base Root H Al Lim Low L PL ltac:(lia)BM ltac:(lia)Align LocalK DataU CacheU Named Size(Live h H)Floor Gap Ev)as(Final&_).
pose proof(YhYc last ws bs pl msg _ _ item q Final LastData)as Eq;subst q.
destruct(Yhba start u last bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h ws st item rv M Base Root L PL B O A K F0 H Low Align LocalK R1 CacheU Ev)as(st' &New).
exists st';exact(Yh0e last t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st' item(YI _ _ _ _ Ev(path_mapped _ _ _ _ M Root))New ltac:(lia)K(f_equal(@globals 64 _)E) (f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E)(fun a _=>f_equal(fun z=>memory z a)E)).
+destruct(Prefix _ _ _ Seen H Words)as(DataB&CacheB).
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Site.
pose proof(Yj3 input ctxt s0 k sys Ycs before D Sys Site)as Eq.
pose proof Work as(_&_&_&nib&N&_).
pose proof(Nib nib N).
pose proof(YaP _ _ _ _ Site)as Clock;rewrite Mark in Clock;cbn[snd]in Clock.
destruct(YhbZ input ctxt s0 k sys before mid bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop h nib lower val ws item X st D Sys Site U Pair H Al Low Lim ltac:(now rewrite Eq)ltac:(lia)Front PL B O A K F0 Bs Work CacheB DataB R1 Mark ltac:(lia))as(top&next&P&Al' &Grow&Rmid&WC&DM).
pose proof Rmid as(Name' &_&Ready' &_&Gap' &_).
pose proof(Ready' top P)as Live'.
pose proof(Yh0e mid u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st next(YI _ _ _ _ Mark(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site)))Rmid ltac:(lia)K(f_equal(@globals 64 _)Exit)(f_equal(@memaddrs 64 _)Exit)(f_equal(@be 64 _)Exit) (fun a _=>f_equal(fun z=>memory z a)Exit))as Ru.
assert(Pu:Yn u top)by(change(Yn(Yl u)top);rewrite Exit;exact P).
assert(Gu:globals u=globals mid)by exact(f_equal(@globals 64 _)Exit);rewrite<-Gu in Name'.
destruct(Yh3c start u last top buf rv bs msg st ws pl(Yg0 before mid X)next M Base Root Pu Al' (proj2 Grow)ltac:(lia)L PL ltac:(lia)BM ltac:(lia)Align LocalK(YQN mid u ws bs pl msg _ next L Exit DM)(Yxv mid u top ws next Exit WC)Name' Size(QayG.ready_frame mid u top st Exit Live')Floor Gap' Ev)as(Final&G).
pose proof(YhYc last ws bs pl msg _ _ next q Final LastData)as Equal;subst q.
destruct(Yhba start u last bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop top ws st next rv M Base Root L PL B O A K F0 Pu ltac:(lia)Align LocalK Ru(Yxv mid u top ws next Exit WC)Ev)as(st' &New).
exists st';exact(Yh0e last t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st' next(YI _ _ _ _ Ev(path_mapped _ _ _ _ M Root))New ltac:(lia)K(f_equal(@globals 64 _)E) (f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E)(fun a _=>f_equal(fun z=>memory z a)E)).
Qed.
End Qc9t.
Module Qc9u.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaC QyE Qat QbS QzB Qar Qau Qae.
Open Scope N_scope.
Import alignment.
Import Parameters.
Import Qc8s QOP QeY Qtr.
Import QbpB Qcv Qcy.
  Lemma Yhbc {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)X sources item st:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in YkK s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->Yh0c s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item -> (forall p k,YdI msg item p k ->forall q l,Ydd sources q l ->YU q l p k) ->Yh3a s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item.
Proof.
intros owns(Reg&_) (Name&_&Ready&_&Apart&_&Rt&hp&parts&records&zones&old&fresh&index&H&B&C&D&E&F1&G&I&J&K&L&M&N1&O&P&Q&R& (Heat&Protect&Ix) &IX)Peer.
split.
- intros p k High;split.
+intros q l[S|(h&r&Ptr&N0&Rd&Seg)];[exact(Peer p k High q l S)|].
rewrite Name in N0;injection N0 as Eq.
assert(r=st)by(exact(Ya8 s h h r st(YaQ s h r Rd) (YaQ s h st(Ready h Ptr))(eq_sym Eq))).
subst r;exact(Apart q l p k Seg(proj1 High)).
+intros h r Ptr N0 Rd q l S.
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
destruct(Ix r N0 Rd p k q l(or_intror High)S);[now right|now left].
- split.
+exact(Yet s bs tx msg fence first _ _ Rt(fun _ _ A=>or_intror(or_intror A))).
+apply(YhYp s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X _ Reg).
split;[exact(proj1 Reg)|exists hp,parts,records,zones,old,fresh,index];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact IX].
intros p k High;exact(Protect p k(or_intror High)).
Qed.
End Qc9u.
Module Qc9v.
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
Import QaC Qqb Qbqu Qbp2 Q6V QGF QbpK QbpL Qew Qat QCr QT Qb7Z QU QbS Qan Qbou QzB QboW Qa9 Qai QJ QN QG QwL QzN Qtr Qd2.
Open Scope N_scope.
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import panLang.
Import Qc9t Qc9u Qbqv QOP QyE QbpP QNV.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Local Opaque Yi guestAst evaluate.
Theorem Yhbd input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item rv t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let root:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start root sys ->reached root sys index_body en ->lower<=clock(snd(evaluate(root,sys))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybc start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->Yal bs tx ->aligned 3 buf ->Ydf en bs tx buf arr msg(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)X ->FLOOKUP(globals en)Ybt=Some(ValWord buf) -> (exists addr,Ya en(strlit "addr")addr/\YnD en tx addr) ->YjC en bs tx buf arr ->YlS en bs bo buf(Ydd sources) ->YkK en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)X ->Ymh en msg ->Yhy en ws bs pl msg X item ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->Yh18 en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->evaluate(index_body,en)=(Some(panSem.Return rv),t) ->Yh3a en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item ->YkK t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) (Yg0 en t X) ->forall mid:state 64 HostMemory.HostMemory,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws) ->YS3 mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(Yg0 en t X)sources.
Proof.
intros D start root Sys At Time U Pair Nib Front PL B O A K ArrFloor Ord Align Workspace KB(addr&Key&ArgIx)Prot Peers LoopU Heads Data World Body Run Old Post mid Wmid.
assert(L:88<=w2n pl)by(change(w2n YG)with 2701132496 in Front;lia).
destruct(YWP en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first _ X(proj1 LoopU)Workspace ltac:(lia)ArrFloor ltac:(lia)B ltac:(pose proof(w2n_lt arr);lia))as(origin&registry&Rr&ks&ns&ord&half&parts1&records1&zones1&hp&r&ix&Named&Width& (Ix&_) &H&_&_&_&_&_&_&_&_&_&_&_&_&Ret&_).
pose proof(Yh3g en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item World Data Body)as Geometry.
assert(Cut:lower<=clock sys).
{ destruct(evaluate(root,sys))as[result last]eqn:E;cbn[snd]in Time;pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(Yh0x input ctxt s0 k sys lower index_body en bs ws D Sys At Cut U Pair(proj1 Ret)World)as(End&Work).
assert(LowWs:sourceBase<=w2n ws)by(pose proof(proj1 Work)as StartWs;change(w2n YG)with 2701132496 in StartWs;unfold sourceBase;lia).
pose proof(Yh0O en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item hp r LowWs End Ord ltac:(lia)Prot Peers H Ret Geometry)as Route.
destruct(Yh0v en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item ltac:(lia)A K LoopU Prot(fun h q P N R=>proj2(Heads h q P N R))Route)as(st&Res).
pose proof(Yh1D en ws bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first _ X item hp LoopU Data World H)as Cache.
pose proof(YwM en ws bs pl msg X(YdI msg item)item Data(fun p k J _=>J))as Exact.
destruct(Yh3f input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(YdI msg item)ws item st addr hp rv t D Sys At Time U Pair Nib Front PL B O A K Align KB Key ArgIx Res Exact H Cache End Work Run)as(next&Result).
destruct(Yhbb input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X ws item st addr hp rv t D Sys At Time U Pair Nib Front PL B O A K ltac:(lia)Align KB Key ArgIx Res Data H Cache End Work Run _ next Result)as(st' &New).
split;[exact L|exists ws,next;split;[exact Wmid|split]].
- pose proof Data as(_&_&_&_&_&_&_&Owned).
refine(YwM t ws bs pl msg _ _ next Result _).
intros p len _[J|J];[left;exact(Owned p len J)|now right].
- apply(Yhbc t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ sources next st' Post New).
destruct Result as(_&_&_&_&_&_&_&Origin).
intros p len High q l S;destruct(Origin p len High)as[J|(_&_&Fresh&_)].
+exact(proj1(proj1 Old p len J)q l(or_introl S)).
+pose proof(proj1(Peers hp r ix H Ret Named Width Ix)q l S)as(_&_&Bound&_).
left;exact(N.le_trans _ _ _ Bound(Fresh hp H)).
Qed.
End Qc9v.
Module Qc9w.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaT Qc3g Quu QZ Qay Qaa QaE QGi Qc3h Qar Qg2.
Open Scope N_scope.
  Definition Yhbe(bs tab log buf a:word 64):Prop:= (w2n log+YP<=w2n a/\w2n a+8<=w2n buf) \/a=(bs+n2w 32)%w \/a=(tab+n2w 56)%w.
Definition Ypc {F}(s t:state 64 F)bs tab log buf:=forall a,Yhbe bs tab log buf a ->memory t a=memory s a.
Lemma YIg {F}(s t u:state 64 F)bs tab log buf:Ypc s t bs tab log buf ->Ypc t u bs tab log buf ->Ypc s u bs tab log buf.
Proof. intros A B a P;rewrite(B a P);exact(A a P). Qed.
Lemma Yhbf {F}(sys after t:state 64 F)bs tab log buf env bo dir:w2n log+YP<=w2n env ->w2n env+8<=w2n bo ->w2n bo+88<=w2n dir ->w2n bo+88<=w2n buf ->Y8G dir buf sys after ->Yf7 after bs tab ->Ypc after t bs tab log buf ->Yj t bo 24=Yj after bo 24/\memory t env=memory after env/\ Y8G dir buf sys t/\YvV t bs.
Proof.
intros L E B D Slab Root Keep.
split;[unfold Yj;apply Keep;left;rewrite Yo by(pose proof(w2n_lt buf);lia);lia|].
split;[apply Keep;left;lia|].
split.
- intros a Lo Hi;rewrite(Keep a);[exact(Slab a Lo Hi)|left;lia].
- exact(YhRM after t bs tab Root(Keep _(or_intror(or_introl eq_refl))) (Keep _(or_intror(or_intror eq_refl)))).
Qed.
  Definition YCH(buf:word 64):word 64:=n2w(w2n buf-128).
Lemma Yhbg(buf:word 64):128<=w2n buf ->w2n(YCH buf)+128=w2n buf.
Proof.
intros B;unfold YCH;rewrite w2n_n2w,N.mod_small by(pose proof(w2n_lt buf);lia);lia.
Qed.
Lemma Yhbh {F}(s:state 64 F)bs arr buf:w2n(YD bs)<=w2n arr+128 ->w2n arr+128<=w2n buf ->YeZ s bs(YCH buf) ->YeZ s bs arr.
Proof.
intros L H Rows hp items B R q I b n Seg.
pose proof(Rows hp items B R q I b n Seg)as A.
unfold YU,Ydk in*;rewrite Yhbg in A by lia;lia.
Qed.
End Qc9w.
Module Qc9x.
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
Import Qb8T Qc9w QQm Qbh QRP Qg2 Qdi QN Qar Qau Qay Quu QdS Qa0 Qcy.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Yhbi {F}(s:state 64 F)tx specs fresh:Yb6 s tx ->List.Forall2(YaU s tx)specs fresh -> (forall spec,List.In spec specs ->List.In spec tx_rows) ->forall q,List.In q fresh ->w2n tx+72<=w2n(Yq q).
Proof.
intros O B;induction B as[|spec r rest rs Bind More IH];intros Sub q I;[contradiction|].
destruct I as[<-|I].
- exact(O spec _(Sub spec(or_introl eq_refl))(proj2(proj1 Bind))).
- apply IH;[intros i J;apply Sub;right;exact J|exact I].
Qed.
Definition band_owns owns bs buf:=YM1 owns(YD bs)(YCH buf).
Theorem Yhbj {F}(s:state 64 F)bs tx msg fence first owns buf:YaV s bs tx msg fence first owns ->Yr6 msg tx s ->88<=w2n(YD bs) ->w2n(YD bs)+64<=w2n buf ->w2n buf<=w2n tx ->YeZ s bs(YCH buf) ->YaV s bs tx msg fence first(band_owns owns bs buf).
Proof.
intros(h&os&fs&ws&Ptr&A&Max&B&T&Fm&M&H&Bs&Ts&O&R&W&Group&ND&Bounds) ((WA&WK) &Tx)Low Fit End Rows.
pose proof(Yhbg buf ltac:(lia))as Eq.
exists h,os,fs,ws;repeat match goal with|- _/\ _=>split;[assumption|]end.
split;[|split;[exact ND|intros b len[I|[-> ->]];[exact(Bounds b len I)|unfold Ydk;lia]]].
apply Yeh5;[exact Group|].
assert(Warm:Yfn0 s msg fence)by(intros i[->| ->];lia).
intros q I b len Seg.
pose proof(Yue s h q b len(YaQ s h q(proj1(proj1 Group q I)))Seg)as L.
apply in_app_or in I as[J|J].
- apply in_app_or in J as[K|K].
+assert(Go:forall r,List.In r os ->YaC s h r).
{ intros r Ir;assert(Ir0:List.In r((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;exact Ir).
exact(proj1(proj1 Group r Ir0)). }
exact(Rows h os O Go q K b len Seg).
+pose proof(Yhbi s tx _ fs Tx R(fun _ i=>i)q K).
unfold YU,Ydk;lia.
- pose proof(Yfn2 s msg fence ws Warm W q J).
unfold YU,Ydk;lia.
Qed.
End Qc9x.
Module Qc9y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qr8 QJ Qc9x Qc3h Qc9w Qb3 QU QaF Qaa FrameIterationWork QbU QQ Qb9 QCI Qab QaQ QN Qay.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Definition band_state {F}(head:state 64 F)bs tx msg fence first owns tab log buf(x:state 64 F):=YZ x bs tx msg fence first(band_owns owns bs buf) /\Ypc head x bs tab log buf.
Lemma band_state_frame {F}(head x y:state 64 F)bs tx msg fence first owns tab log buf:Yl y=Yl x ->band_state head bs tx msg fence first owns tab log buf x ->band_state head bs tx msg fence first owns tab log buf y.
Proof.
intros E(R&W);split;[exact(Ya3 x y bs tx msg fence first E _ R)|].
intros a A;rewrite(f_equal(@memory _ _)E:memory y=memory x);exact(W a A).
Qed.
Section Step.
Context {F:Type}(head:state 64 F)(bs tx msg fence first:word 64)(owns:word 64->N->Prop)(tab log buf:word 64).
Let I:=band_state head bs tx msg fence first owns tab log buf.
Theorem Yhbk(x y:state 64 F):mapped x ->Ycp x ->Yf7 head bs tab ->w2n(YD bs)<=w2n buf ->w2n buf<=w2n tx ->evaluate(YR,dec_clock x)=(None,y) ->I x -> (forall mid fin,reached YR(dec_clock x)Ybq mid ->Yl mid=Yl x ->Ya mid(strlit "done")(n2w 1) ->evaluate(Ybq,mid)=(None,fin) ->Yl y=Yl fin ->I mid ->I fin) -> (forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in reached YR(dec_clock x)Yz a ->eval a Yar=Some(ValWord(w2w op)) ->~Ye5 a op ->evaluate(Yz,a)=(None,u) ->Yl y=Yl u ->I a ->I u) ->I y.
Proof.
intros M Pl Seed Key End Run Ix Finish Dispatch.
destruct(YbMV _ _(dec_clock x)y(proj1 M)(reached_root _ _)Run)as[(mid&fin&Visit&_&Done&Frame&Call&Y)|(pc&u&Visit&Call&Y)].
- assert(E:Yl y=Yl fin)by(now rewrite Y).
exact(band_state_frame head fin y _ _ _ _ _ _ _ _ _ E(Finish mid fin Visit Frame Done Call E(band_state_frame head x mid _ _ _ _ _ _ _ _ _ Frame Ix))).
- set(a:=Ybg(YaX(dec_clock x))pc)in*.
assert(Ia:I a)by exact(band_state_frame head x a _ _ _ _ _ _ _ _ _ eq_refl Ix).
assert(E:Yl y=Yl u)by(now rewrite Y).
apply(band_state_frame head u y bs tx msg fence first owns tab log buf E).
destruct(YTW a u Call)as(op&Fetch).
destruct(classic(Ye5 a op))as[Test|Other];[|exact(Dispatch pc u op Visit Fetch Other Call E Ia)].
destruct Pl as(ev&rec&Fr&Low&Gap&St).
destruct Ia as(Rt&W).
split;[exact(proj1(YfKP a u ev rec op bs tx msg fence first _ Test Fetch M Fr Low Gap St Call Rt))|].
destruct Rt as(hp&os&fs&ws&H&_&Max&_&Tx&Fm&Msg&Top&_).
destruct(YGE a u ev rec hp op Test Fetch M Fr Low Gap St H Max Call)as(_&_&Keep).
destruct Seed as(_&_&Bt&Tk).
intros p A;rewrite Keep;[exact(W p A)|].
destruct A as[Inside|[-> | -> ]];try rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Step.
End Qc9y.
Module Qc9z.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaT Qc3g Qdg Quu QZ QaE QGi Qc3h Qc9w Qb8R QtL QBr.
Open Scope N_scope.
Lemma YyG {F}(s t:state 64 F)bs tab log buf:Yf7 s bs tab ->Ypc s t bs tab log buf ->Yf7 t bs tab.
Proof.
intros(Slot&Root&H)Keep;split;[|split;[|exact H]].
- unfold Yj;rewrite(Keep _(or_intror(or_introl eq_refl)));exact Slot.
- unfold Yej,Yj;rewrite(Keep _(or_intror(or_intror eq_refl)));exact Root.
Qed.
Lemma Yhbl {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor ceiling:YFx s bs pl rows n bo arr tx log buf cell dir floor ceiling ->floor<=w2n dir.
Proof.
intros(h&parts&records&zones&old&fresh&ix&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (Lo&_) &_);exact Lo.
Qed.
Theorem Yhbm {F}(sys after t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns env tab:system_builder_geometry sys bs tx arr buf floor ->w2n bo+88<=w2n arr ->w2n log+YP<=w2n env ->w2n env+8<=w2n bo ->Yf7 sys bs tab ->YDe bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t ->Ypc sys after bs tab log buf ->Ypc after t bs tab log buf ->YeZ t bs(YCH buf) ->Yj t bo 24=Yj after bo 24/\memory t env=memory after env/\ Y8G dir buf sys t/\YeZ t bs arr/\YvV t bs.
Proof.
intros Geo BA Low Room Seed(_&Cat&_)Init Keep Rows.
pose proof(Yhbl _ _ _ _ _ _ _ _ _ _ _ _ _ _ Cat)as D.
destruct Geo as[_ _ Key Buf _ _ Floor].
assert(Slab:Y8G dir buf sys after)by(intros a A B;apply Init;left;lia).
destruct(Yhbf sys after t bs tab log buf env bo dir Low Room ltac:(lia)ltac:(lia)Slab(YyG _ _ _ _ _ _ Seed Init)Keep)as(O&E&S&R).
exact(conj O(conj E(conj S(conj(Yhbh t bs arr buf ltac:(lia)Buf Rows)R)))).
Qed.
End Qc9z.
Module QcA0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qbk QYd Qde QZ QT QU QQ QAt Qbh QaQ Qar Qau Qg0 QaT QbA Qa0 QbNJ QbNI.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qc3h Qaa Qay.
Lemma Yhbn {F}(s:state 64 F)bs tx dst old fresh tab:List.Forall2(YaU s bs)(block_rows++[YaJ])old ->List.Forall2(YaU s tx)tx_rows fresh ->YfvA s bs tx dst ->Yf7 s bs tab ->exists front item post,old++fresh=front++item::post/\Yq item=dst/\ exists q,List.In q front/\Yq q=tab.
Proof.
intros Block Tx Mark(Slot&_).
destruct(List.Forall2_app_inv_l _ _ Block)as(pre&tail&Pre&Last&Eold).
destruct(Ybo s bs block_rows pre(Build_record_table 32 20 24 32)Pre ltac:(right;right;right;left;reflexivity))as(l&q&u&Eq& ((_&Q) &_)).
change(Yj s bs 32=Word(Yq q))in Q.
assert(Addr:Yq q=tab)by congruence.
assert(InQ:List.In q pre)by(rewrite Eq;apply in_elt).
destruct Mark as[D|(spec&Tin&Mut&D)].
- inversion Last as[|spec r sl ol Br Bnil];subst.
inversion Bnil;subst.
pose proof(proj2(proj1 Br))as Hit.
change(Yj s bs 72=Word(Yq r))in Hit.
exists(l++q::u),r,fresh;split;[rewrite<-app_assoc;reflexivity|split;[congruence|exists q;auto]].
- destruct(Ybo s tx _ _ spec Tx Tin)as(prefix&item&rest&E& ((_&W) &_)).
exists(old++prefix),item,rest;split;[rewrite E,<-app_assoc;reflexivity|split;[congruence|]].
exists q;split;[apply in_or_app;left;rewrite Eold;apply in_or_app;now left|exact Addr].
Qed.
Theorem Yhbo {F}(s t:state 64 F)bs tx msg fence first dst key value ret tab(owns:word 64->N->Prop):owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->mapped s ->YZ s bs tx msg fence first owns ->YfvA s bs tx dst ->Yfv5 s owns dst key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->Yf7 s bs tab -> (forall b len a,owns b len ->YA b len a ->memory t a=memory s a) /\ Yj t tab 56=Yj s tab 56.
Proof.
intros BsOwn TxOwn FenceOwn M(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Slot Supported ArgD Key Val Run Seed.
destruct(Yhbn s bs tx dst old fresh tab Block Tx Slot Seed)as(front&target&post&Rows&Di&q0&Iq&Aq).
set(tail:=post++warm).
assert(Eq:(old++fresh)++warm=front++target::tail)by(unfold tail;rewrite Rows,<-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
pose proof(Supported hp target Ptr ltac:(congruence)Rt)as Rq.
assert(Ne:forall q,List.In q(front++tail) ->Yq target<>Yq q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yq front)(map Yq tail)(Yq target)ND);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(YBZ s hp owns _(target::front++tail) (fun r=>proj2(middle_members front tail target r))Gr)as Group.
destruct(Yfv8 s t hp owns target(front++tail)key value ret Rq Group Ne Bounds Ptr A Max M ltac:(congruence)Key Val Run)as(top&arrays&P&Al&Span&Origin&Members&Keep).
split;[intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)|].
unfold Yj;apply(Keep tab 88).
- right;exists q0;split;[apply in_or_app;now left|left;auto].
- destruct Seed as(_&_&_&End).
unfold YA;rewrite Yo by(pose proof(w2n_lt(YD bs));lia);lia.
Qed.
End QcA0.
Module QcA1.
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
Import Qez Qzw QbNI Qt4 Qat QZ QT QU Qaa QQ Qod Qab QN Qar Qau QaT Qae QcI QbNJ Qqa Qt5.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QcA0 QbNM Qc3h Qdg QaQ QbbH.
Lemma Yhbp {F}(s t:state 64 F)bs tx msg fence first dst key value ret(owns:word 64->N->Prop)outer:owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->mapped s ->YZ s bs tx msg fence first owns ->YfvA s bs tx dst ->mark_key s dst key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yf7 s bs outer ->Yf7 t bs outer.
Proof.
intros B T F0 M R Slot Target D K V Run Seed.
destruct(Yhbo s t bs tx msg fence first dst key value ret outer owns B T F0 M R Slot(Yfv6 s owns dst key Target)D K V Run Seed)as(W&E).
destruct Seed as(Name&Root&Low&High).
split;[unfold Yj;rewrite(W bs 80 _ B);[exact Name|unfold YA;rewrite Yo by(pose proof(w2n_lt outer);lia);lia]|].
unfold Yej in*;rewrite E;auto.
Qed.
Lemma Yhbq {F}phase(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)outer name key:YZ s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Yf7 s bs outer ->mapped s ->account_key_phase phase s tx key ->Ya s(strlit name)key ->evaluate(Yd5 8 name,s)=(None,t) ->Yf7 t bs outer.
Proof.
intros Before B Tx F0 Seed M Ready K Run.
pose proof Before as(hp&os&fs&ws&H&A&_&_&_&_&_&_&_&Ts&_).
destruct(YfvG phase s tx key hp H A Ready)as(tab&Slot&Target).
destruct(YlX s t 8 name tx tab key(proj1 M)Ts Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en tx 8=Word tab)by(change(Yj(Yl en)tx 8=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h&r&P&R&Row&Q);exists h,r;split.
- change(Yn(Yl en)h);now rewrite Entry.
- exact(conj R(conj(YiF s en h r Entry Row)Q)). }
change(Yf7(Yl t)bs outer);rewrite Exit.
exact(Yhbp en fin bs tx msg fence first tab key(n2w 1)ret owns outer B Tx F0 Me(YTu s en _ _ _ _ _ _ Entry Before) (or_intror(ex_intro _(Build_record_table 8 20 24 32)(conj(or_introl eq_refl)(conj(or_introl eq_refl)SlotE))))TargetE T Key V Body ltac:(change(Yf7(Yl en)bs outer);rewrite Entry;exact Seed)).
Qed.
Lemma Yhbr {F}(s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)outer key result:YZ s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Yf7 s bs outer ->mapped s ->Yfm s bs key ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return result),t) ->Yf7 t bs outer.
Proof.
intros Before B Tx F0 Seed M Ready K Run.
pose proof Before as(hp&os&fs&ws&H&A&_&_&_&_&_&_&Bs&_).
destruct(YfvI s bs key hp H A Ready)as(tab&Slot&Target).
destruct(YpK s t bs tab result(proj1 M)Bs Slot Run)as(en&fin&ret&addr&Entry&Exit&Input&T&Key&V&Body).
unfold Ya in K,Input;rewrite K in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en bs 72=Word tab)by(change(Yj(Yl en)bs 72=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h&r&P&R&Row&Q);exists h,r;split.
- change(Yn(Yl en)h);now rewrite Entry.
- exact(conj R(conj(YiF s en h r Entry Row)Q)). }
change(Yf7(Yl t)bs outer);rewrite Exit.
exact(Yhbp en fin bs tx msg fence first tab key(n2w 1)ret owns outer B Tx F0 Me(YTu s en _ _ _ _ _ _ Entry Before) (or_introl SlotE)TargetE T Key V Body ltac:(change(Yf7(Yl en)bs outer);rewrite Entry;exact Seed)).
Qed.
End QcA1.
Module QcA2.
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
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Ast HostMemory.
Import asm.
Import Parameters SourceSemantics.
Import extra.
Import QjC Qez QaC QaD QcA1 Qc9x Qc3h Qc9w QeY QcQ Qat QZ QT Q70 QU Qdg Qan Qaa Qah Q0Z QgN QSt QQ QbO Q9s Qt5 Qod QQb QxQ Qb9l QYh QY6 Qac Qai QjH QJ QgS Qab Qg2 QY Qbi QaL QaQ QQX QN Qar QG Qay Qae Qbs QyJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Yhbs {F} bs outer(s t:state 64 F):Yl t=Yl s ->Yf7 s bs outer ->Yf7 t bs outer.
Proof. intros E Z;change(Yf7(Yl t)bs outer);rewrite E;exact Z. Qed.
Lemma Yhbt {F}(s t:state 64 F)bs outer tx msg fence first hp owns:YZ s bs tx msg fence first owns ->Yn s hp ->w2n(YD bs)+64<=w2n tx -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yf7 s bs outer ->Yf7 t bs outer.
Proof.
intros(h&os&fs&ws&H&_&_&L&T&F1&F2&F3&_)P Key Words(Handle&Root&B&E).
unfold Yn in H,P;rewrite P in H;injection H as<-.
unfold Yf7,Yej,Yj in*;pose proof(w2n_lt hp).
rewrite !Words by(rewrite Yo by lia;lia);auto.
Qed.
Theorem Yhbu {F} root(start s t:state 64 F)outer key ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first(owns:word 64->N->Prop):let RM:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in let RO:=fun u=>YZ u bs tx msg fence first owns in mapped start ->reached root start block_lookup_tail s ->RM s ->RO s ->Yf7 s bs outer ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Yfm s bs key ->Ya s(strlit "addr")key ->YHt root start(fun u=>RM u/\RO u/\Yf7 u bs outer) ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->RM t/\RO t/\Yf7 t bs outer.
Proof.
intros RM RO Map Visit Tables TablesO Fz BsR TxR MsgR Phase Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(Yqj _ _ s t key ret Visit(proj1 Ms)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&Key&Write&Next&_&AtWitness&Read&Exit)].
- exact(conj(Ycr s t _ _ _ _ _ _ _ _ _ _ _ _ Frame Tables)(conj(YhI s t _ _ _ _ _ _ Frame TablesO)(Yhbs bs outer s t Frame Fz))).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Ms).
pose proof(Ycr s mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Tm.
pose proof(YhI s mark _ _ _ _ _ _ Entry TablesO)as TmO.
pose proof(Yhbs bs outer s mark Entry Fz)as Fm.
assert(Tz:RM marked/\RO marked).
{ destruct(YiP s mark bs key Entry Phase)as[(Linked&Lo&Hi)|Heap].
- split;[exact(proj1(Y9U mark marked bs pl rows n bo arr tx log builder msg fence first key value Tm Linked Lo Hi Mm Key Write))|].
exact(proj1(Yf3Z mark marked bs pl rows n bo arr tx log builder msg fence first owns key value TmO BsR TxR MsgR Linked Lo Hi Mm Key Write)).
- split;[exact(YdaB mark marked bs pl rows n bo arr tx log builder msg fence first key value Tm Heap Mm Key Write)|].
exact(Yf3a mark marked bs pl rows n bo arr tx log builder msg fence first owns key value TmO BsR TxR MsgR Heap Mm Key Write). }
pose proof(Yhbr mark marked bs tx msg fence first owns outer key value TmO BsR TxR MsgR Fm Mm(YiP s mark bs key Entry Phase)Key Write)as Fz2.
destruct Tz as(Tz&TzO).
pose proof(Ycr marked before _ _ _ _ _ _ _ _ _ _ _ _ Next Tz)as Tb.
pose proof(YhI marked before _ _ _ _ _ _ Next TzO)as TbO.
destruct(Witness before done_ ret AtWitness(conj Tb(conj TbO(Yhbs bs outer marked before Next Fz2)))Read)as(Wd&WdO&WdF).
exact(conj(Ycr done_ t _ _ _ _ _ _ _ _ _ _ _ _ Exit Wd)(conj(YhI done_ t _ _ _ _ _ _ Exit WdO)(Yhbs bs outer done_ t Exit WdF))).
Qed.
Local Definition optional_tail_t:=YnA(Yh guestFn_get_account_optional).
Theorem Yhbv {F} root(start s t:state 64 F)outer key ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first(owns:word 64->N->Prop):let RM:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in let RO:=fun u=>YZ u bs tx msg fence first owns in mapped start ->reached root start(Yh guestFn_get_account_optional)s ->RM s ->RO s ->Yf7 s bs outer ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->account_key_phase true s tx key ->Yfm s bs key ->Ya s(strlit "addr")key ->YHt root start(fun u=>RM u/\RO u/\Yf7 u bs outer) ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->RM t/\RO t/\Yf7 t bs outer.
Proof.
intros RM RO Map Visit Tables TablesO Fz BsR TxR MsgR Phase Block Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
destruct(YaE(Yd5 8 "addr")optional_tail_t s t ret eq_refl Run)as(u&Mark&Tail).
destruct(account_mark_step true s u bs pl rows n bo arr tx log builder msg fence first key Tables Phase Ms Addr Mark)as(Ru&PhaseU).
destruct(Yf3Q true s u bs pl rows n bo arr tx log builder msg fence first owns key TablesO BsR TxR MsgR Phase Ms Addr Mark)as(RuO&_).
pose proof(Yhbq true s u bs tx msg fence first owns outer "addr" key TablesO BsR TxR MsgR Fz Ms Phase Addr Mark)as Fu.
pose proof(Y1C s u bs pl rows n bo arr tx log builder msg fence first key Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start optional_tail_t u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YED s u key Addr Mark)as Au.
destruct(YyX _ _ u t key ret AtTail(proj1 Mu)Au Tail)as[Same|(mark&marked&last&value&AddrM&Entry&MarkM&AtBlock&Read&Exit)].
- exact(conj(Ycr u t _ _ _ _ _ _ _ _ _ _ _ _ Same Ru)(conj(YhI u t _ _ _ _ _ _ Same RuO)(Yhbs bs outer u t Same Fu))).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Mu).
pose proof(Ycr u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
pose proof(YhI u mark _ _ _ _ _ _ Entry RuO)as RmO.
pose proof(Yhbs bs outer u mark Entry Fu)as Fm.
destruct(account_mark_step false mark marked bs pl rows n bo arr tx log builder msg fence first key Rm(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(Rmark&_).
destruct(Yf3Q false mark marked bs pl rows n bo arr tx log builder msg fence first owns key RmO BsR TxR MsgR(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(RmarkO&_).
pose proof(Yhbq false mark marked bs tx msg fence first owns outer "addr" key RmO BsR TxR MsgR Fm Mm(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))AddrM MarkM)as Fmk.
pose proof(Y1C mark marked bs pl rows n bo arr tx log builder msg fence first key Rm(YiP u mark bs key Entry BlockU)Mm AddrM MarkM)as BlockZ.
destruct(Yhbu root start marked last outer key value bs pl rows n bo arr tx log builder msg fence first owns Map AtBlock Rmark RmarkO Fmk BsR TxR MsgR BlockZ(YED mark marked key AddrM MarkM)Witness Read)as(Lm&Lo&Lf).
exact(conj(Ycr last t _ _ _ _ _ _ _ _ _ _ _ _ Exit Lm)(conj(YhI last t _ _ _ _ _ _ Exit Lo)(Yhbs bs outer last t Exit Lf))).
Qed.
Lemma Yhbw input ctxt initial k s t ret0 lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first(owns:word 64->N->Prop)outer:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret0),t) ->lower<=clock t ->w2n YG<=w2n bs ->owns(n2w 88)(w2n bs+80-88) ->w2n(YD bs)+64<=w2n tx ->YHt(Yh guestFn_get_account)s(fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first/\YZ u bs tx msg fence first owns/\Yf7 u bs outer).
Proof.
intros D start Root U P Run Low Sponge P88 KeyGap en last v AtW(Rm&Ro&Fz)Read.
destruct(Yf3g input ctxt initial k s t ret0 lower bs pl rows n bo arr tx log builder msg fence first owns D Root U P Run Low Sponge P88 en last v AtW(conj Rm Ro)Read)as(Rl&Rol).
split;[exact Rl|split;[exact Rol|]].
pose proof(QY.reached_trans _ _ _ _ _ _ Root AtW)as Visit.
destruct(indexed_witness_nibble_order input ctxt initial k en D Visit)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya7 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yx6 input ctxt initial k en last lower bs hp nib v D Visit U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
exact(Yhbt en last bs outer tx msg fence first hp owns Ro H KeyGap Keep Fz).
Qed.
Theorem Yhbx input ctxt initial k root scope s t ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first outer(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in let RM:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in let RO:=fun u=>YZ u bs tx msg fence first owns in reached QG.entry_call start root scope ->reached root scope(Yh guestFn_get_account)s ->RM s ->RO s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n YG<=w2n bs ->forall key,account_key_phase true s tx key ->Yfm s bs key ->Ya s(strlit "addr")key ->Yf7 s bs outer ->w2n(YD bs)+64<=w2n tx ->YHt root scope(fun u=>RM u/\RO u/\Yf7 u bs outer) ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->RM t/\RO t/\Yf7 t bs outer.
Proof.
intros D start RM RO Root Visit Tables TablesO BsR TxR MsgR Sponge key Kp Kb Ka Seed KeyGap Witness Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
refine(YNH input ctxt initial k root scope s t ret(fun u=>RM u/\RO u/\Yf7 u bs outer)D Root Visit(conj Tables(conj TablesO Seed))_ _ _ _ Run).
- intros u v E(A&B&C);exact(conj(Ycr u v bs pl rows n bo arr tx log builder msg fence first E A)(conj(YhI u v bs tx msg fence first owns E B)(Yhbs bs outer u v E C))).
- intros u(Live&_);destruct Live as(hp&old&fresh&warm&Ptr&Align&Hi&BsFit&TxFit&Fence&Msg&First&_).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u v hp next(A&B&C)Fr;split;[exact(YJl u v bs pl rows n bo arr tx log builder msg fence first hp next A Fr)|split;[exact(YtW u v bs tx msg fence first owns hp next B Fr)|]].
exact(Yhbt u v bs outer tx msg fence first hp owns B(table_heap_before _ _ _ _ Fr)KeyGap(fun a _ H=>table_older_words _ _ _ _ Fr a H)C).
- intros en last v At Fr Ad(A&B&C)Opt.
pose proof(account_key_phase_frame true s en tx key Fr Kp)as Phase.
pose proof(YiP s en bs key Fr Kb)as Block.
pose proof(Ad key Ka)as Addr.
exact(Yhbv root scope en last outer key v bs pl rows n bo arr tx log builder msg fence first owns Ms At A B C BsR TxR MsgR Phase Block Addr Witness Opt).
Qed.
Theorem Yhby input ctxt initial k en z ret lower outer buf baseLog region bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->Yam en bs pl rows n bo arr tx log builder msg fence first ->w2n YG<=w2n bs ->forall key,account_key_phase true en tx key ->Yfm en bs key ->Ya en(strlit "addr")key ->YZ en bs tx msg fence first(band_owns region bs buf) ->Yf7 en bs outer ->w2n(YD bs)+64<=w2n baseLog ->w2n baseLog<=w2n buf ->w2n buf<=w2n tx ->YZ z bs tx msg fence first(band_owns region bs buf) /\ Ypc en z bs outer baseLog buf.
Proof.
intros D start At U P Run Low RM Sponge key Kp Kb Ka Rt Seed Gap L B.
set(owns:=band_owns region bs buf)in*.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:YZ en bs tx msg fence first O)by exact(Yrg en bs tx msg fence first owns _ Rt RM).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(right;left;left;right;right;right;right;right;split;reflexivity).
destruct(tri_account_tables_k input ctxt initial k(Yh guestFn_get_account)en en z ret bs pl rows n bo arr tx log builder msg fence first O D At(reached_root _ _)RM RO BsR TxR MsgR Sponge key Kp Kb Ka(witness_tri input ctxt initial k en z ret lower bs pl rows n bo arr tx log builder msg fence first O en D At U P Run Low Sponge P88)Run)as(RMz&ROz&Fz).
split;[exact(Yet z bs tx msg fence first owns O ROz(fun b len Own=>or_introl Own))|].
pose proof Seed as(Name&Root&Bt&Tk).
intros a[Inside|[-> | -> ]].
- apply Fz;split;[lia|].
exists(YD bs),(Ydk(YD bs)(YCH buf)).
split;[left;right;auto|unfold YA,Ydk;rewrite Yhbg by lia;lia].
- apply Fz;split;[rewrite Yo by(pose proof(w2n_lt outer);lia);lia|].
exists bs,80;split;[exact BsR|unfold YA;rewrite Yo by(pose proof(w2n_lt outer);lia);lia].
- destruct(Yhbx input ctxt initial k(Yh guestFn_get_account)en en z ret bs pl rows n bo arr tx log builder msg fence first outer O D At(reached_root _ _)RM RO BsR TxR MsgR Sponge key Kp Kb Ka Seed ltac:(lia) (Yhbw input ctxt initial k en z ret lower bs pl rows n bo arr tx log builder msg fence first O outer D At U P Run Low Sponge P88 ltac:(lia))Run)as(_&_&_&Final&_).
exact(eq_trans Final(eq_sym Root)).
Qed.
End QcA2.
Module QcA3.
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
Import Qez QbNI QbNJ QbNK QbcG QcQ Qat QZ QT QU Qqa QaK QQ QJ Qab QnN QaL QaQ QN Qar Qau QKm QaT Qae QcI.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QjC Qez QaC Qc9x Qc3h Qc9w QeY QcQ Qat QZ QT Q70 QU Qan Qaa Qah QQ QbO QxQ QYh Qac Qai QJ QgS Qab Qg2 Qbi QaL QaQ QN Qar QG Qay Qae Qbs QyJ.
Import QcA2 QcA1 QnN.
Section Owner.
Variable outer:word 64.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qat.builder_region.
Variables msg fence first:word 64.
Variable O:word 64->N->Prop.
Hypothesis BsR:O bs 80.
Hypothesis TxR:O tx 72.
Hypothesis MsgR:O fence(w2n first-w2n fence).
Local Abbreviation S:=(state 64 F).
Local Abbreviation Own:=(fun x:S=>YZ x bs tx msg fence first O).
Local Abbreviation RM:=(fun x:S=>Yam x bs pl rows n bo arr tx log builder msg fence first).
Variable origin:S.
Local Abbreviation P:=(fun x:S=>Yf7 x bs outer/\frozen O bs origin x).
Lemma Yhbz(s t en fin:S)base off key ret:mapped s ->Yl en=Yl s ->Yl t=Yl fin ->Yfr s base off 20 key -> (forall tab,Yao s base off tab ->YfvA en bs tx tab/\Ya en(strlit "t")tab) ->Ya en(strlit "key")key ->Ya en(strlit "value")(n2w 1) ->evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return ret),fin) ->Own s/\P s ->Own t/\P t.
Proof.
intros M Entry Exit(hp&r&H&Slot&R&W&Q)Pick Key V Body(Tables&Seed&I).
destruct(Pick _ Slot)as(A&T).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Target:mark_key en(Yq r)key).
{ exists hp,r;split;[change(Yn(Yl en)hp);now rewrite Entry|].
exact(conj eq_refl(conj(YiF s en hp r Entry R)(or_intror Q))). }
destruct(YfvC en fin bs tx msg fence first _ key(n2w 1)ret O BsR TxR MsgR Me(YvA s en bs tx msg fence first O Entry Tables)A(Yfv6 en O _ key Target)T Key V Body)as(Final&Protected&_).
split;[exact(YvA fin t bs tx msg fence first O Exit Final)|].
split.
- apply(Yhbs bs outer fin t Exit).
exact(Yhbp en fin bs tx msg fence first _ key(n2w 1)ret O outer BsR TxR MsgR Me(YvA s en bs tx msg fence first O Entry Tables)A Target T Key V Body(Yhbs bs outer s en Entry Seed)).
- refine(frozen_owned O bs origin s t _ I);intros b len a B C.
rewrite(f_equal memory Exit:memory t=memory fin), (Protected b len a B C), (f_equal memory Entry:memory en=memory s);reflexivity.
Qed.
Theorem Yhc0 root(start s t:S)key ret:mapped start ->reached root start(Yh guestFn_get_account_optional)s ->RM s ->Yfr s tx 8 20 key ->Yfr s bs 72 20 key ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) -> (forall x y v,reached root start after_block_read x ->RM x ->evaluate(after_block_read,x)=(Some(panSem.Return v),y) ->Own x/\P x ->RM y/\Own y/\P y) ->Own s/\P s ->RM t/\Own t/\P t.
Proof.
intros Map Visit R TxK BlK K Run W I.
refine(YgYB bs pl rows n bo arr tx log builder msg fence first root start Map(fun x=>Own x/\P x)_ _ _ W s t key ret Visit R TxK BlK K Run I).
- intros x y _ E(O0&I0);split;[exact(YvA x y bs tx msg fence first O E O0)|].
exact(conj(Yhbs bs outer x y E(proj1 I0))(frozen_frame O bs origin x y E(proj2 I0))).
- intros x y addr(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_)_ M Q A Mark.
pose proof Q as(hp&row&H&Slot&_).
destruct(YlX x y 8 "addr" tx(Yq row)addr(proj1 M)Ts Slot A Mark)as(en&fin&rv&T&Arg&V&Entry&Body&Exit).
refine(Yhbz x y en fin tx 8 addr rv M Entry Exit Q _ Arg V Body).
intros tab Other;pose proof(proj2 Other)as Cell;rewrite(proj2 Slot)in Cell;injection Cell as<-.
split;[right;exists(Build_record_table 8 20 24 32);split;[left;reflexivity|split;[left;reflexivity|]]|exact T].
change(Yj(Yl en)tx 8=Word(Yq row));rewrite Entry;exact(proj2 Slot).
- intros x y addr val(_&_&_&_&_&_&_&_&_&_&_&_&Bs&_)_ M Q A Mark.
pose proof Q as(hp&row&H&Slot&_).
destruct(YpK x y bs(Yq row)val(proj1 M)Bs Slot Mark)as(en&fin&rv&arg&Entry&Exit&Input&T&Key&V&Body).
unfold Ya in A,Input;rewrite A in Input;injection Input as<-.
refine(Yhbz x y en fin bs 72 addr rv M Entry Exit Q _ Key V Body).
intros tab Other;pose proof(proj2 Other)as Cell;rewrite(proj2 Slot)in Cell;injection Cell as<-.
split;[left|exact T].
change(Yj(Yl en)bs 72=Word(Yq row));rewrite Entry;exact(proj2 Slot).
Qed.
End Owner.
Theorem Yhc1 input ctxt initial k en z ret lower outer buf baseLog region bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->Yam en bs pl rows n bo arr tx log builder msg fence first ->w2n YG<=w2n bs ->forall key,Yfr en tx 8 20 key ->Yfr en bs 72 20 key ->Ya en(strlit "addr")key ->YZ en bs tx msg fence first(band_owns region bs buf) ->Yf7 en bs outer ->w2n(YD bs)+64<=w2n baseLog ->w2n baseLog<=w2n buf ->w2n buf<=w2n tx ->YZ z bs tx msg fence first(band_owns region bs buf) /\ Ypc en z bs outer baseLog buf.
Proof.
intros D start At U P Run Low RM Sponge key Kp Kb Ka Rt Seed Gap L B.
set(owns:=band_owns region bs buf)in*.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:YZ en bs tx msg fence first O)by exact(Yrg en bs tx msg fence first owns _ Rt RM).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(right;left;left;right;right;right;right;right;split;reflexivity).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ _ _ _ D)]).
assert(G:w2n(YD bs)+64<=w2n tx)by lia.
set(R:=fun x=>Yam x bs pl rows n bo arr tx log builder msg fence first/\ YZ x bs tx msg fence first O/\Yf7 x bs outer/\frozen O bs en x).
assert(Post:R z).
{ refine(YNH input ctxt initial k(Yh guestFn_get_account)en en z ret R D At(reached_root _ _) (conj RM(conj RO(conj Seed(fun a _=>eq_refl))))_ _ _ _ Run).
- intros u v E(A&X&C&Y);exact(conj(Ycr u v bs pl rows n bo arr tx log builder msg fence first E A) (conj(YhI u v bs tx msg fence first O E X)(conj(Yhbs bs outer u v E C)(frozen_frame O bs en u v E Y)))).
- intros u((hp&os&fs&ws&H&Al&Max&BL&TL&MF&Fst&Limit&_) &_).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next(A&X&C&Y)Fr;split;[exact(YJl u v bs pl rows n bo arr tx log builder msg fence first hp next A Fr)|split;[exact(YtW u v bs tx msg fence first O hp next X Fr)|split]].
+exact(Yhbt u v bs outer tx msg fence first hp O X(table_heap_before _ _ _ _ Fr)G(fun a _ H=>table_older_words _ _ _ _ Fr a H)C).
+intros a T;rewrite(table_older_words _ _ _ _ Fr a(tracked_below u bs tx msg fence first O hp a X(table_heap_before _ _ _ _ Fr)T));exact(Y a T).
- intros u v rv Site Eq Ad(A&Rest)Opt.
refine(Yhc0 outer bs pl rows n bo arr tx log builder msg fence first O BsR TxR MsgR en _ en u v key rv(path_mapped _ _ _ _ M At)Site A(YoG en u tx 8 20 key Eq Kp) (YoG en u bs 72 20 key Eq Kb) (Ad key Ka)Opt _ Rest).
intros x y val W Rx Read(X&C&Y).
destruct(Yhbw input ctxt initial k en z ret lower bs pl rows n bo arr tx log builder msg fence first O outer D At U P Run Low Sponge P88 G x y val W(conj Rx(conj X C))Read)as(Ay&Xy&Cy).
exact(conj Ay(conj Xy(conj Cy(proj2(proj2(witness_tri input ctxt initial k en z ret lower bs pl rows n bo arr tx log builder msg fence first O en D At U P Run Low Sponge P88 x y val W(conj Rx(conj X Y))Read)))))). }
destruct Post as(_&ROz& (_&Final&_) &Fz).
split;[exact(Yet z bs tx msg fence first owns O ROz(fun b len Own=>or_introl Own))|].
pose proof Seed as(Name&Root&Bt&Tk).
intros a[Inside|[-> | -> ]].
- apply Fz;split;[lia|].
exists(YD bs),(Ydk(YD bs)(YCH buf)).
split;[left;right;auto|unfold YA,Ydk;rewrite Yhbg by lia;lia].
- apply Fz;split;[rewrite Yo by(pose proof(w2n_lt outer);lia);lia|].
exists bs,80;split;[exact BsR|unfold YA;rewrite Yo by(pose proof(w2n_lt outer);lia);lia].
- exact(eq_trans Final(eq_sym Root)).
Qed.
End QcA3.
Module QcA4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import ListNotations.
Import QjC QXI QbFW Qlt Q9p QZY QgW QbVt QGC Qbh5 QdU Qbk5 QbgM Q6E QFt QZ QT QkL Qan Qvk Qaa Qah Qql QaE Qgy QaU QsP QdI QdN QQ QwS Qa9 QbF Qe8 Qac Qai QJ QaW QY QN QkG QG QKH QdS.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import Qc9y Qc9z QcA3 QcA2 Qc3h Qc9w QbNG Qab QnA QrL Qay.
Lemma Y6V {F}(head x y:state 64 F)bs tx msg fence first region tab log buf:Yf7 head bs tab ->w2n(YD bs)+64<=w2n tx ->w2n buf<=w2n tx ->memaddrs y=memaddrs x ->be y=be x -> (forall k,List.In k Yi7 ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) -> (forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf y.
Proof.
intros(_&_&Bt&Tk)Gap EndBuf Dom Byte Keys Words(R&W).
split;[exact(Yjg x y bs tx msg fence first _ R Dom Byte Keys Words)|].
pose proof R as(h&_&_&_&_&_&Hi&_&Tx&Fm&M&Top&_).
change(w2n h<=scratchStart)in Hi.
intros a A;rewrite Words;[exact(W a A)|].
destruct A as[Inside|[-> | -> ]];try rewrite Yo by(pose proof(w2n_lt h);lia);lia.
Qed.
Theorem Yhc2 input ctxt s0 k sys h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target floor kbuf address lo items head region tab buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let body:=Yh guestFn_op_selfbalance in reached QG.entry_call start main sys ->reached main sys body h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->nested_frames root stack((ev,rec)::tail) -> (w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ycv bs tx msg fence first h target ->Yb6 h tx ->Yf7 head bs tab ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->let P:=fun s=>band_state head bs tx msg fence first region tab log buf s/\ YbK s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items/\ Yfk h s bs tx msg fence first/\rj_inv h ev rec tail l bs tx msg fence first s/\ YeT s bs pl rows n bo arr tx log builder msg fence first/\ exists a b,Ydg s bs pl rows n bo arr tx log builder msg fence first ev a b in P h ->evaluate(body,h)=(r,t) ->Yah r ->P t.
Proof.
intros D start main body Sys At U V Time Floor Order Before After N Lim C Target TK Fields Seed KeyGap LogBuf EndBuf P Live Run End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof Live as(_&_&_&J0&Ix0&_).
refine(Ygl5 body h h t ev cm target r P(reached_root _ _) (path_mapped _ _ _ _ M Root)Fr Lim C Target _ _ _ _ Live Run End).
- intros x(_&_&_&J&_);exact(proj1(proj1(proj1(proj1 J)))).
- intros x y F(Cc&Rows&Rec&J&Ix&a&b&L).
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(band_state_frame head x y bs tx msg fence first region tab log buf F Cc)|].
split;[exact(YcW x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After F Rows)|].
split;[exact(Yvk h x y _ _ _ _ _ F Rec)|].
exact(conj(YjV x y h root stack ev rec tail l bs tx msg fence first N F J) (conj(proj2(YkF x y ev rec bs pl rows n bo arr tx log builder msg fence first F(conj St Ix))) (ex_intro _ a(ex_intro _ b(proj2(Yhw x y ev rec bs pl rows n bo arr tx log builder msg fence first a b F(conj St L))))))).
- intros stmt x y o fuel Check Mx(Cc&Rows&Rec&J&Ix&a&b&L)Call Flow.
pose proof(proj1(proj1(proj1 J)))as St.
destruct(Yt1 stmt x y ev rec fuel o Check Mx Fr St Call Flow)as(_&Keys&Words).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
split;[exact(Y6V head x y bs tx msg fence first region tab log buf Seed(proj2 Order)EndBuf Dom Byte(fun k I=>Keys k(in_or_app _ _ _(or_intror I)))Words Cc)|].
split;[exact(Yfe0 stmt x y ev rec fuel o bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Check Mx Fr St Call Flow Before After Rows)|].
split;[exact(YgLb stmt h x y ev rec fuel o _ _ _ _ _ Check Mx Fr St Call Flow Rec)|].
exact(conj(Yt5 x y h root stack ev rec tail l bs tx msg fence first stmt fuel o Check Mx N J Call Flow) (conj(proj2(YrG stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first Check Mx Fr(conj St Ix)Call Flow)) (ex_intro _ a(ex_intro _ b(proj2(Ytd stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first a b Check Mx Fr(conj St L)Call Flow)))))).
- intros en z v Site(mid&Fee&Eq)Key(Cc&Rows&Rec&J&Ix&a&b&L)Get.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(YaP _ _ _ _ Visit)as T;rewrite Get in T;cbn[snd]in T.
destruct(Yfo en ev rec(proj1(proj1 J)))as(sp&Sp&Low&Cap).
destruct TK as[Sep|TK].
{ assert(Mode:Yec en bs tx target).
{ destruct Sep as[Lo|Hi];[exact(YpH en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(Ygl en bs tx target(proj2(proj2(proj1 Ix)))Mode)as(Kp&Kb).
destruct(Yhby input ctxt s0 k en z v lower tab buf log region bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T) (proj1 L)Floor target Kp Kb Key(proj1 Cc) (YyG head en bs tab log buf Seed(proj2 Cc))KeyGap LogBuf EndBuf)as(New&Frame).
split;[exact(conj New(YIg head en z bs tab log buf(proj2 Cc)Frame))|].
split;[exact(YgJf input ctxt s0 k en z v lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items D(reached_trans _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T)Floor Before After target Kp Kb Key Rows)|].
destruct(Y84 input ctxt s0 k en z v lower ev rec bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T) (proj1(proj1 J)) (proj1 L)Floor target Kp Kb Key)as(Reg&High).
split;[exact(YqH h en z _ _ _ _ _ Rec Reg)|].
split;[exact(YPn input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(reached_trans _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T)N J(proj1 L)Floor target Kp Kb Key Sp Low Cap)|].
destruct(YfYj input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D Sys Visit U V Time Floor Order Ix Key Mode Fr L Sp ltac:(lia)Get)as(I&Lz).
split;[exact I|now exists a,b]. }
assert(FieldsE:Yb6 en tx).
{ apply(Yh7 h en tx Fields).
intros spec I;pose proof(YC9 spec I)as Small.
pose proof(proj1(proj1 Ix0))as(hp&_&_&_&_&_&Max&_&Tf&Fm&Mf&Fh&_).
change(w2n hp<=scratchStart)in Max.
unfold Yj;rewrite(f_equal(@memory 64 _)Eq:memory en=memory mid).
apply(proj2(proj2(Yt1 YsX h mid ev rec 2%nat None eq_refl(path_mapped _ _ _ _ M Root)Fr(proj1(proj1(proj1 J0)))Fee Logic.I))).
rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
pose proof(YTI h en bs tx msg fence first target Rec TK)as KeyE.
destruct(YlT en bs tx msg fence first target KeyE(proj2(proj2(proj1 Ix))))as(Kp&Kb).
destruct(YgiV input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D Sys Visit U V Time Floor Order Ix Key Kp Kb FieldsE Fr L Sp ltac:(lia)Get)as(Iz&Linked&_&Protected&Pass&Marks&Words).
pose proof(Ygl4 en z h root stack ev rec tail l bs tx msg fence first sp N J Sp Low Cap Protected Pass Words)as Jz.
destruct(Yhc1 input ctxt s0 k en z v lower tab buf log region bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T) (proj1 L)Floor target Kp Kb Key(proj1 Cc) (YyG head en bs tab log buf Seed(proj2 Cc))KeyGap LogBuf EndBuf)as(New&Frame).
split;[exact(conj New(YIg head en z bs tab log buf(proj2 Cc)Frame))|].
split;[exact(Ygqf input ctxt s0 k lower sys en z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items target v D M Sys Visit U V Rows Before After Floor Kp Kb Key Get ltac:(lia))|].
split;[refine(YqH h en z _ _ _ _ _ Rec _);intros owns O;exists owns;exact(conj(Pass owns O)(fun _ _ I=>I))|].
exact(conj Jz(conj Iz Linked)).
Qed.
End QcA4.
Module QcA5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr Qlt Q9p QbWJ QdU QbNG QFt QZ QT Qan Qvk QaF Qah QaE QaU QsP QdI QQ Qa9 QbF Qe8 Qac Qai Qcp QJ Qab QY QN QG QdS.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import QcA4 Qc9y Qc3h Qay.
Theorem Yhc3 input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b floor kbuf address lo items head region tab buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let body:=Yh guestFn_op_selfbalance in reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->nested_frames root stack((ev,rec)::tail) -> (w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w) ->Yj s ev 112=Word cm ->Yj s cm 32=Word target ->Ycv bs tx msg fence first s target ->Yb6 s tx ->scratchStart<=w2n rec ->rj_inv s ev rec tail l bs tx msg fence first s ->YeT s bs pl rows n bo arr tx log builder msg fence first ->Ydg s bs pl rows n bo arr tx log builder msg fence first ev a b ->Yf7 head bs tab ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf s ->YbK s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->eval s Yar=Some(ValWord(n2w 71)) ->evaluate(Yz,s)=(None,t) ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main body Sys At U V Time Floor Order Before After N Lim C Target TK Fields Lo J Ix L Seed KeyGap LogBuf EndBuf Prefix Rows Fetch Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
assert(Both:forall h y r,reached main sys(Yh guestFn_op_selfbalance)h ->Yl h=Yl s ->evaluate(Yh guestFn_op_selfbalance,h)=(r,y) ->Yah r ->Ya6 y ev rec/\band_state head bs tx msg fence first region tab log buf y/\ YbK y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items).
{
intros h y r Site Eq Run Good.
destruct(Ygr s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq(conj N(conj J(conj(conj St L)Ix))))as(_& (X&R&_) & (_&Lh) &Ih).
pose proof(YcW s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Rows)as Bh.
assert(Mem:memory h=memory s)by exact(f_equal(@memory 64 _)Eq).
assert(Ch:Yj h ev 112=Word cm)by(unfold Yj;rewrite Mem;exact C).
assert(Th:Yj h cm 32=Word target)by(unfold Yj;rewrite Mem;exact Target).
assert(RegH:Yfk s h bs tx msg fence first).
{ refine(Yvk s s h _ _ _ _ _ Eq _);intros owns T;exists owns;auto. }
assert(FieldsH:Yb6 h tx).
{ apply(Yh7 s h tx Fields);intros;unfold Yj;now rewrite Mem. }
pose proof(band_state_frame head s h bs tx msg fence first region tab log buf Eq Prefix)as Cache.
assert(Id:Yfk h h bs tx msg fence first)by(intros owns Q;exists owns;auto).
destruct(Yhc2 input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target floor kbuf address lo items head region tab buf D Sys Site U V Time Floor Order Before After N Lim Ch Th(Ymg bs tx msg fence first s h target RegH TK)FieldsH Seed KeyGap LogBuf EndBuf(conj Cache(conj Bh(conj Id(conj(conj X(conj R(fun a _=>eq_refl)))(conj Ih(ex_intro _ a(ex_intro _ b Lh)))))))Run Good)as(Cy&By&_&Jy&_).
exact(conj(proj1(proj1(proj1 Jy)))(conj Cy By)). }
set(Q:=band_state head bs tx msg fence first region tab log buf).
assert(Keep:forall x y,YU6 x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y[F|(_&Dom&Byte&Keys&_)]Words Old.
- exact(band_state_frame head x y bs tx msg fence first region tab log buf F Old).
- exact(Y6V head x y bs tx msg fence first region tab log buf Seed(proj2 Order)EndBuf Dom Byte Keys Words Old). }
refine(proj1(proj2(Yfuv Q Keep main sys s t ev rec 71 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items(or_introl eq_refl)At Fetch Ms Fr Gap Lo Before After _ Call))).
intros h y r S E R G;destruct(Both h y r S E R G)as(A&C0&B);exact(conj B(conj C0 A)).
Qed.
End QcA5.
Module QcA6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbFa QbED Q8R Qc9y Qc3h QU QaF Qaa FrameIterationWork QbU QlY QQ Qb9 QJ Qab QrL QY QN QG Qay Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import SourceSemantics.
Definition Yhc4(op:word 64):Prop:=YfHG op=true \/YfYt op=true.
Theorem Yhc5 input ctxt s0 k(head a out:state 64 HostMemory.HostMemory)bs tx msg fence first(owns:word 64->N->Prop)tab log buf op:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a ->Ycp a ->Yf7 head bs tab ->w2n(YD bs)<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->owns(n2w 88)(w2n bs+80-88) ->Yhc4 op ->eval a Yar=Some(ValWord op) ->evaluate(Yz,a)=(None,out) ->band_state head bs tx msg fence first owns tab log buf a ->band_state head bs tx msg fence first owns tab log buf out.
Proof.
intros D start Site(ev&rec&Fr&Low&Gap&St) (_&_&Bt&Tk)Key Before End Pfx Check Fetch Call(Rt&Old).
destruct(Y7G input ctxt s0 k a D Site)as(bsg&ws&B&W&Fit).
pose proof Rt as(hp&_&_&_&H&_&Hi&_&Tx&Fm&M&Top&Bs&_).
rewrite Bs in B;injection B as<-.
change(w2n hp<=scratchStart)in Hi.
assert(Frame:(forall j,List.In j Yi7 ->FLOOKUP(globals out)j=FLOOKUP(globals a)j) /\ forall p,w2n ws+640<=w2n p ->w2n p+8<=scratchStart ->memory out p=memory a p).
{ destruct Check as[C|C].
- exact(proj2(YfRw input ctxt s0 k a out ev rec op ws D Site C Fetch Fr Low Gap St W Call)).
- exact(proj2(YfYz input ctxt s0 k a out ev rec op ws D Site C Fetch Fr Low Gap St W Call)). }
destruct Frame as(Keys&Keep).
split.
- destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
apply(YfZ1 a out bs tx msg fence first _ _(w2n ws+640)Rt Rt(or_introl Pfx)Fit); [apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|exact Dom|exact Be|].
intros h Hp x X Y;unfold Yn in Hp,H;rewrite H in Hp;injection Hp as<-;exact(Keep x X ltac:(lia)).
- intros p A;rewrite<-(Old p A);apply Keep;destruct A as[Inside|[-> | -> ]];try rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
Definition Yhc6 {F}(head x y:state 64 F)bs tx msg fence first owns tab log buf:=let I:=band_state head bs tx msg fence first owns tab log buf in(forall mid fin,reached YR(dec_clock x)Ybq mid ->Yl mid=Yl x ->Ya mid(strlit "done")(n2w 1) ->evaluate(Ybq,mid)=(None,fin) ->Yl y=Yl fin ->I mid ->I fin) /\ (forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in reached YR(dec_clock x)Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye5 a op ->~Yhc4(w2w op) ->evaluate(Yz,a)=(None,u) ->Yl y=Yl u ->I a ->I u).
Theorem Yhc7 input ctxt s0 k(head x y:state 64 HostMemory.HostMemory)bs tx msg fence first(owns:word 64->N->Prop)tab log buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YR(dec_clock x) ->mapped x ->Ycp x ->Yf7 head bs tab ->w2n(YD bs)<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->owns(n2w 88)(w2n bs+80-88) ->evaluate(YR,dec_clock x)=(None,y) ->band_state head bs tx msg fence first owns tab log buf x ->Yhc6 head x y bs tx msg fence first owns tab log buf ->band_state head bs tx msg fence first owns tab log buf y.
Proof.
intros D start At M Pl Seed Key Before End Pfx Run Ix(Finish&Dispatch).
apply(Yhbk head bs tx msg fence first owns tab log buf x y M Pl Seed ltac:(lia)End Run Ix Finish).
intros pc u op a Site Fetch NotPlaced Call E Ia.
destruct(classic(Yhc4(w2w op)))as[Check|Other].
- assert(Pa:Ycp a).
{ destruct Pl as(ev&rec&Fr&Lo&Gap&St);exists ev,rec;exact(conj Fr(conj Lo(conj Gap St))). }
exact(Yhc5 input ctxt s0 k head a u bs tx msg fence first owns tab log buf(w2w op)D(reached_trans _ _ _ _ _ _ At Site)Pa Seed Key Before End Pfx Check Fetch Call Ia).
- exact(Dispatch pc u op Site Fetch NotPlaced Other Call E Ia).
Qed.
End QcA6.
Module QcA7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QZ6 QbVe QcA6 Qc9y QbVd Qbmu QbTl Qc87 QgG Qc3h Qe5 QA6 Qg6 QbVk Qbk Qde QZ QT QU Qan QaF Qaa FrameIterationWork QbU QQ QaI Qa9 Qai Qb9 QJ Qab QrL QY QN QgC QG Qay QaT Qae QbEE.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import SourceSemantics.
  Lemma Yhc8 {F}(head s t:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)tab log buf:Yf7 head bs tab ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->owns(n2w 88)(w2n bs+80-88) ->owns(YD bs)64 -> (forall k,List.In k Yi7 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s -> (forall hp a,Yn s hp ->w2n bs<=w2n a ->w2n a+8<=w2n hp ->YgJF bs log a ->YQy bs a ->memory t a=memory s a) ->band_state head bs tx msg fence first owns tab log buf s ->band_state head bs tx msg fence first owns tab log buf t.
Proof.
intros(_&_&Bt&Tk)Gap Hi End Pfx K Keys Dom Byte W(Rt&Old).
pose proof Rt as(h&_&_&_&Ptr&_&_&_&Tx&Fm&M&Top&_).
pose proof(w2n_lt h)as Cap.
split.
- apply(YfSF s t bs tx msg fence first _ _ Rt Rt(or_introl Pfx) (or_introl K)ltac:(unfold Yal;split;lia)); [apply Keys;cbn;tauto|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte| |].
+intros row In;unfold Yj;apply(W h _ Ptr).
all:assert(Off:record_offset row+8<=56 \/record_offset row=72)by(apply in_app_or in In as[Orig|[<-|[]]];[left;pose proof(Yi9 56 block_rows eq_refl row Orig);lia|right;reflexivity]).
all:unfold YgJF,YQy;rewrite Yo by lia;lia.
+intros hp H a L A Safe;apply(W hp _ H);[lia|exact A|intros _ _;exact Safe|right;lia].
- intros a P;rewrite<-(Old a P);apply(W h _ Ptr).
all:unfold YgJF,YQy;destruct P as[Inside|[-> | -> ]];try rewrite Yo by lia;lia.
Qed.
Definition Yhc9 {F}(s:state 64 F)(op:word 8):Prop:=w2n op=64 \/ (Yk0 op \/w2n op=92) \/Ym8 s(w2n op).
Theorem YhcA input ctxt s0 k sys head s t lower(op:word 8)bs pl rows n bo arr tx log buf address msg fence first lo(owns:word 64->N->Prop)tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yve start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->Yh6 start pl ->YNs start pl ->w2n pl+64<=w2n bs ->w2n YG<=w2n bs ->Ycp s ->Yf7 head bs tab ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->owns(n2w 88)(w2n bs+80-88) ->owns(YD bs)64 ->Yhc9 s op ->eval s Yar=Some(ValWord(w2w op)) ->evaluate(Yz,s)=(None,t) ->band_state head bs tx msg fence first owns tab log buf s ->band_state head bs tx msg fence first owns tab log buf t.
Proof.
intros D start main M U P Root Path At Time Fund Digits KeyFloor PL Sp Pl Seed Key Hi End Pfx K Kind Fetch Run I.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(proj1 I)as(h&os&fs&ws&Ptr&_&Max&Bt&Tx&Gap&Mt&Top&Bs&_).
change(w2n h<=scratchStart)in Max.
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
destruct Kind as[Hash|[Ar|MemOp]].
- unfold w2w in Fetch;rewrite Hash in Fetch.
destruct Pl as(ev&rec&Fr&Low&Ge&St).
destruct(YgJH start s t ev rec _ bs M(reached_trans _ _ _ _ _ _ Root Site)ancestor_byte_checked Fetch Fr Low Ge St Bs ltac:(lia)Run)as(_&Keys&Mem).
refine(Yhc8 head s t bs tx msg fence first owns tab log buf Seed Key Hi End Pfx K Keys Dom Byte _ I).
intros hp a H _ Bound _ Away;unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-;apply Mem;auto;lia.
- destruct(YgJT input ctxt s0 k sys s t op bs pl tx msg fence first _ log D M Root Site Ar Fetch Run Digits KeyFloor PL Key(proj1 I)Pl)as(_&Keys&_&_&Mem).
refine(Yhc8 head s t bs tx msg fence first owns tab log buf Seed Key Hi End Pfx K Keys Dom Byte _ I).
intros hp a H L Bound Safe _;unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-;apply Mem;auto;lia.
- destruct(YhXe input ctxt s0 k sys head s t lower(w2n op)h bs pl rows n bo arr tx log buf address msg fence first lo D M U P Root Path At Time Fund Ptr Max Pl MemOp Fetch Run)as(_&Keys&_&_&Mem).
refine(Yhc8 head s t bs tx msg fence first owns tab log buf Seed Key Hi End Pfx K Keys Dom Byte _ I).
intros hp a H L Bound _ _;unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-;apply Mem;lia.
Qed.
Definition YhcB {F}(head x y:state 64 F)bs tx msg fence first owns tab log buf:=let I:=band_state head bs tx msg fence first owns tab log buf in(forall mid fin,reached YR(dec_clock x)Ybq mid ->Yl mid=Yl x ->Ya mid(strlit "done")(n2w 1) ->evaluate(Ybq,mid)=(None,fin) ->Yl y=Yl fin ->I mid ->I fin) /\ (forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in reached YR(dec_clock x)Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye5 a op ->~Yhc4(w2w op) ->List.In(w2n op)YfP ->evaluate(Yz,a)=(None,u) ->Yl y=Yl u ->I a ->I u).
Theorem YhcC input ctxt s0 k sys head x y lower bs pl rows n bo arr tx log buf address msg fence first lo(owns:word 64->N->Prop)tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YR(dec_clock x) ->lower<=clock(snd(evaluate(main,sys))) ->Yve start head x lower bs pl rows n bo arr tx log buf address msg fence first lo ->Yh6 start pl ->YNs start pl ->w2n pl+64<=w2n bs ->w2n YG<=w2n bs ->Ycp x ->Yf7 head bs tab ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->owns(n2w 88)(w2n bs+80-88) ->owns(YD bs)64 ->YhcB head x y bs tx msg fence first owns tab log buf ->Yhc6 head x y bs tx msg fence first owns tab log buf.
Proof.
intros D start main M U P Root Path At Time Fund Digits KeyFloor PL Sp Pl Seed Key Hi End Pfx K(Fin&Disp).
split;[exact Fin|].
intros pc u op a Site Fetch Unpriced NotArith Call E Ia.
assert(Fa:Yve start head a lower bs pl rows n bo arr tx log buf address msg fence first lo)by exact Fund.
destruct(classic(Yhc9 a op))as[Kind|Other].
- assert(Pa:Ycp a).
{ destruct Pl as(ev&rec&Fr&Low&Gap&St);exists ev,rec;exact(conj Fr(conj Low(conj Gap St))). }
exact(YhcA input ctxt s0 k sys head a u lower op bs pl rows n bo arr tx log buf address msg fence first lo owns tab D M U P Root Path(reached_trans _ _ _ _ _ _ At Site)Time Fa Digits KeyFloor PL Sp Pa Seed Key Hi End Pfx K Kind Fetch Call Ia).
- unfold Yhc9 in Other.
assert(Case:YH2(w2n op))by exact(YgAk a op ltac:(tauto)ltac:(tauto)ltac:(tauto)Unpriced).
destruct(YgDa a(w2n op)ltac:(tauto)Case)as[W|(_&Bad)].
+exact(Disp pc u op Site Fetch Unpriced NotArith W Call E Ia).
+destruct(Y7P start head a lower bs pl rows n bo arr tx log buf address msg fence first lo Fa)as(_&_&Safe).
contradiction(Safe _ Bad).
Qed.
End QcA7.
Module QcA8.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC QbNV QXO Qat QZ QT QU QvH Qvk QaE Qiq QQ Qha Qac QbC QJ Qab QbLm QkQ QN Qar Qau QG Qay QaT Qae QcI Qad QbbH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb4m QQm QaL QL3.
  Lemma YhcD {F}(s t:state 64 F)hp tab key rv r(base limit:word 64):mapped s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->88<=w2n base ->w2n base+24<=w2n limit ->w2n limit<=w2n hp ->w2n limit<=w2n tab ->Yq r=tab ->YaR s hp r ->YZC hp r key ->Ya s(strlit "t")tab ->Ya s(strlit "key")key -> (evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return rv),t) \/ (exists value,Ya s(strlit "value")value/\evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return rv),t))) ->forall a,w2n base<=w2n a ->w2n a+8<=w2n limit ->memory t a=memory s a.
Proof.
intros M H Al Hi Low Bt Bound Order A R Key T K Run.
set(X:=fun b len=>b=base/\len=w2n limit-w2n base).
assert(G:Ydc s hp X[r]).
{ split.
- intros q[<-|[]];split;[exact(proj1 R)|].
intros b len c n[-> ->]Seg;pose proof(Yue s hp r c n(proj1 R)Seg)as Le;rewrite A in Le.
unfold YU;lia.
- intros q u[<-|[]] [<-|[]]Ne;contradiction. }
assert(ND:List.NoDup(map Yq[r]))by(constructor;[simpl;tauto|constructor]).
destruct(YerF s t hp X[r]tab key rv r M H Al Hi G ND ltac:(intros b n[-> ->];lia) (or_introl A)A R Key T K Run)as(_&_&_&_&_&_&_&Keep&_).
intros a L U;apply(Keep base(w2n limit-w2n base)a(conj eq_refl eq_refl));unfold YA;lia.
Qed.
Theorem YhcE {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first rowfloor kbuf address lo L tab ret:mapped start ->YbK s bs pl rows n bo arr tx rowfloor log kbuf address(BuilderKeyBuffer buf)msg fence first lo L ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yj s tx 64=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")(YD bs) -> ((exists value,Ya s(strlit "value")value/\reached QG.entry_call start(Yh guestFn_jset)s/\ evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t)) \/ (reached QG.entry_call start(Yh guestFn_jdel)s/\ evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t))) ->88<=w2n bs ->w2n tx<=w2n tab ->forall x,w2n bs<=w2n x ->w2n x+8<=w2n tx -> ~(w2n log<=w2n x<w2n log+YP) ->memory t x=memory s x.
Proof.
intros Ms Facts Before After Slot T K Cases Low Floor x X Lo Away.
destruct Facts as(prior& (rn&N&_&D&_&R&O&_) &_).
set(owns:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
assert(Own:owns log YP)by(left;left;unfold Ybz;right;right;right;left;right;split;reflexivity).
assert(Buf:owns(YD bs)64)by(left;left;unfold Ybz;right;right;right;left;left;left;split;reflexivity).
pose proof R as(hp&old&fresh&warm&H&Al&Lim&_&TF&FM&MF&FH&_).
pose proof D as(_&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_).
assert(Fit:w2n log+YP<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct Cases as[(value&V&At&Run)|(At&Run)].
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YEt QG.entry_call start s t hp log tab(YD bs)value ret M H Lim Fit J Cap T K V At Run)as(en&fin&rv&next&nj&AtE&Ev&Ft&_&Te&Ke&Ve&Aln&Span&_&Ge&De&Be&Jf).
destruct(YgVB s en bs tx log msg fence first hp next _ rn tab owns M R H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen&Hen&Se&r&A&Tr).
pose proof(YfvZ en bs tx msg fence first owns tab next r Pen Buf Se Hen A Tr)as Un.
pose proof(proj2(Yf0S en tab _ next r Un Hen A(proj1 Tr)))as Reg.
rewrite(f_equal(@memory _ _)Ft:memory t=memory fin).
refine(eq_trans _(Jf x ltac:(left;lia)Away)).
exact(YhcD en fin next tab _ rv r bs tx(path_mapped _ _ _ _ Ms AtE)Hen Aln(proj2 Span)Low ltac:(lia)ltac:(lia)Floor A Tr Reg Te Ke(or_intror(ex_intro _ value(conj Ve Ev)))x X Lo).
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YfqN QG.entry_call start s t hp log tab(YD bs)rn ret M H Lim Fit J Cap T K N At Run)as[Same|(en&fin&rv&next&AtE&Ev&Ft&Te&Ke&Aln&Span&Ge&De&Be&Jf)].
+injection Same as Mem Glob.
now rewrite Mem.
+destruct(YgVB s en bs tx log msg fence first hp next _ rn tab owns M R H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen&Hen&Se&r&A&Tr).
pose proof(YfvZ en bs tx msg fence first owns tab next r Pen Buf Se Hen A Tr)as Un.
pose proof(proj2(Yf0S en tab _ next r Un Hen A(proj1 Tr)))as Reg.
rewrite(f_equal(@memory _ _)Ft:memory t=memory fin).
refine(eq_trans _(Jf x ltac:(left;lia)Away)).
exact(YhcD en fin next tab _ rv r bs tx(path_mapped _ _ _ _ Ms AtE)Hen Aln(proj2 Span)Low ltac:(lia)ltac:(lia)Floor A Tr Reg Te Ke(or_introl Ev)x X Lo).
Qed.
End QcA8.
Module QcA9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QFt QbNg Qat QU QLG Qww Qvk Qhq QaE QQ Qj6 Qaf Qaq QbLs QJ QN QG Qay Qaz QanG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import ListNotations.
Import list.
Import alist.
Import ListNotations.
Import QZ QcA8.
Theorem YhcF {F}(start u t:state 64 F)f rest ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L:let args:=Yfvv::Var Local(strlit "k")::rest in let site:=panLang.Call(Some(None,None))f args in let builder:=BuilderKeyBuffer buf in mapped start ->reached QG.entry_call start site u ->f=strlit "jset" \/f=strlit "jdel" ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya u(strlit "k")(YD bs) ->YbK u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->evaluate(Seq site(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->88<=w2n bs ->(forall tab,Yj u tx 64=Word tab ->w2n tx<=w2n tab) ->forall x,w2n bs<=w2n x ->w2n x+8<=w2n tx ->~(w2n log<=w2n x<w2n log+YP) ->memory t x=memory u x.
Proof.
intros args site builder M At Kind Before After Key Rows Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid&Call&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
destruct(YbM _ _ u mid None Call Logic.I)as(vs&b&ls&rt&v&z&A&D&Body&_& ->).
assert(En:QJ.entry_call u f args b ls rt).
{ exists vs;exact(conj A(conj D(Y4X _ _ _ _ _ Call))). }
pose proof(YJ _ _(proj1 M)_ _ At)as C.
pose proof Rows as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_) &_).
pose proof Lay as(_&_&_&_&_&_&_&_&_&Ts&_&Tx&_).
destruct(YeV3 u f tx 64 _ b ls rt C Kind Ts En)as(tab&T&Slot).
pose proof(Yfvu u f Yfvv rest b ls rt _ C Kind Key En)as K.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(YcW u en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rows)as Inp.
intros Low Floor x X Lo Away.
refine(YhcE start en z bs pl rows n bo arr tx log buf msg fence first floor kbuf address lo L tab v M Inp Before After Slot T K _ Low(Floor tab Slot)x X Lo Away).
assert(Here:YN site f args)by(split;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(Qj6.call_child _ _ _ _ _ _ _ Here En))as Visit.
destruct Kind as[->| ->].
- pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _ C En YeV5)as ->.
destruct(YfqT false start en(proj1 M)Visit)as(_&_&_&_&Value).
destruct(Value eq_refl)as(val&V).
left;exists val;exact(conj V(conj Visit Body)).
- pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _ C En YeV6)as ->.
right;exact(conj Visit Body).
Qed.
End QcA9.
Module QcAA.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qbw Qbf QaD QFt QbNi QbIS QbFM Qex QZ QT QU Qw8 Qd8 QvH Qvk Qaa Qnr QCA Qhq QaE QQ Qa9 Qax Qac QId Qj6 QJ Qab QY QN SiteTracker QG Qay Qbx QHD Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import ListNotations.
Import lemmas.
Import alignment.
Import QcA9.
Theorem YhcG {F}(start e t:state 64 F)bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret:let builder:=BuilderKeyBuffer buf in let P:=fun s=>YbK s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in mapped start ->reached QG.entry_call start YBf e ->Yal bs tx ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals e)sk_key=Some(ValWord(YD bs)) -> (forall tab,Yj e tx 64=Word tab ->w2n tx<=w2n tab) ->sok(params(strlit "set_transient_storage"))e ->P e ->evaluate(YBf,e)=(Some(panSem.Return ret),t) ->88<=w2n bs ->forall x,w2n bs<=w2n x ->w2n x+8<=w2n tx -> ~(w2n log<=w2n x<w2n log+YP) -> (w2n x+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n x) ->memory t x=memory e x.
Proof.
intros builder P M0 At(Early&_)KeyGap After Sk Floor So Rows Run BsLow x X Lo Away GapX.
assert(Before:w2n bs+80<=w2n log)by lia.
assert(Low:88<=w2n log)by lia.
pose proof(path_mapped _ _ _ _ M0 At)as M.
pose proof Rows as(_& (_&_&_&_&_&R&_) &_).
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv&Lv&Sv).
destruct(shape4 vv Sv)as(w1&w2&w3&w4& ->).
pose proof R as(h&_&_&_&Hp&Al&Hi&_&TxF&FM&MF&FH&_&_&_&_&_&_&_&Bnd).
assert(Fit:w2n(YD bs)+52<=scratchStart)by(change scratchStart with 2952790016;rewrite YF0 in Hi;lia).
cbn[YBf Yh guestFn_set_transient_storage body]in Run.
destruct(Yxj YBf e e t _ _ _ _ _ ret(lr0 _ _)Run)as(b1&ls1&rt1&v1&z1&t1&En1&Run1&L1&Post1& ->).
pose proof(Qhq.lookup_body e _ _ _ _ _ _ _ _ C En1 YeV9)as ->.
destruct(YjL(set_locals ls1(dec_clock e))z1(YD bs)v1 C Sk ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Run1)as(G1&W1).
pose proof(YFw(set_locals ls1(dec_clock e))z1(YD bs)v1 C Sk ltac:(pose proof(w2n_lt tx);lia)Run1)as Ekey.
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in*.
destruct(Yxj _ _ _ _ _ _ _ _ _ _ L1 Post1)as(b2&ls2&rt2&v2&z2&t2&En2&Run2&L2&Post2& ->).
pose proof(Yda _ _ _ _ C L1)as C1.
destruct En2 as(vs2&_&D2&_);rewrite C1 in D2.
pose proof(Yb2 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in*.
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom2&_&B2&_).
assert(W:forall a,w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a ->memory x2 a=memory e a).
{ intros a Good;change(memory z2 a=memory e a);rewrite W2;exact(W1 a Good). }
assert(R2:P x2).
{ exact(YDR e x2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Early KeyGap After(eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1)W Rows). }
assert(K2:Ya x2(strlit "k")(YD bs)).
{ unfold Ya,x2,x1;lk;now rewrite Ekey. }
assert(Adr:w2n(tx+n2w 64)%w=w2n tx+64)by(rewrite Yo by(pose proof(w2n_lt fence);lia);reflexivity).
assert(F2:forall tab,Yj x2 tx 64=Word tab ->w2n tx<=w2n tab).
{ intros tab S;apply Floor;unfold Yj in*;rewrite W in S by(right;lia);exact S. }
change(memory t2 x=memory e x).
destruct(YfgF _ _ _ _ _ _ _ L2 Post2)as[(Ly&Ey)|[(Ln&En)|(u&Bad)]].
- refine(eq_trans _(W x GapX)).
exact(YhcF start x2 t2(strlit "jdel") []ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(Yaa _ _ _ _(lrs _ _ _ _ _ _ Ly(l_seql _ _ _))))) (or_intror eq_refl)Before After K2 R2 Ey BsLow F2 x X Lo Away).
- pose proof(Yda _ _ _ _ C Ln)as C2.
destruct(Yxj _ _ _ _ _ _ _ _ _ _ Ln En)as(b4&ls4&rt4&v4&z4&t4& (vs4&A4&D4&_) &Run4&L4&Post4& ->).
rewrite C2 in D4.
destruct(Yd8 _ _ _ _ _ _ _ _ Yex D4)as(size& -> &N4& ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as<-.
destruct(YdU(set_locals ls4(dec_clock x2))z4(n2w 32)v4 C2 N4 Run4)as(p0&Pp&Room&Lim& -> &Mem&G4).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(Yn e p0)in Pp;unfold Yn in Hp,Pp;rewrite Hp in Pp;injection Pp as<-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in*.
destruct(YaE(panLang.Store(Var Local(strlit "v")) (Var Local(strlit "value")))_ x4 t4 ret eq_refl Post4)as(x5&E5&Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
destruct(YeSp _ _ _ _ E5)as(Names&G5&_&Writes).
assert(Keep:forall a,w2n a+8<=w2n h ->memory x5 a=memory x2 a).
{ intros a Earlier.
rewrite Writes;[change(memory z4 a=memory x2 a);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite YoO in D.
injection D as<-;injection E as<-;apply YeKY;[exact Earlier|].
change(w2n h+8*4<dimword 64);pose proof(w2n_lt(Yac h(n2w 32)));lia. }
set(stop:=Yac h(n2w 32))in*.
assert(G:globals x5=globals x2|+ (strlit "heap_ptr",ValWord stop))by exact(eq_trans G5 G4).
assert(RestG:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x5)k=FLOOKUP(globals x2)k).
{ intros k Ne;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(evaluate_invariants _ _ _ _ Run4)as(D4' &_&B4&_).
destruct(evaluate_invariants _ _ _ _ E5)as(D5&_&B5&_).
assert(R5:P x5).
{ refine(Yxr x2 x5 h stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L R2 _ _ Before After).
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
change(memory t4 x=memory e x).
assert(F5:forall tab,Yj x5 tx 64=Word tab ->w2n tx<=w2n tab).
{ intros tab S;apply F2;unfold Yj in*;rewrite Keep in S by lia;exact S. }
assert(K5:Ya x5(strlit "k")(YD bs))by(unfold Ya;rewrite Names;unfold x4;lk;exact K2).
refine(eq_trans _(eq_trans(Keep x ltac:(lia))(W x GapX))).
exact(YhcF start x5 t4(strlit "jset") [Var Local(strlit "v")]ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(Yaa _ _ _ _(lrs _ _ _ _ _ _ L5(l_seql _ _ _))))) (or_introl eq_refl)Before After K5 R5 Rest BsLow F5 x X Lo Away).
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
End QcAA.
Module QcAB.
Import Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QkO QeR Qbf QbNm QtI QPE QFt QbIR QbNj QbIU QbIT QZ QT Qa2 QDr Qvk Qaa Qao Qhq QaE QaU QqW QQ Qa9 Qy6 QfH Qac QdH Qj6 Qcp QJ Qaj QfU Qb5T QY QN Qyv SiteTracker QG QKH Qay Qbx Qae Qad.
Import QbNk Qb9F QbC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbOE QcAA Qc9w Qc3h Qat.
Theorem YhcH {F}(start h t:state 64 F)bs pl rows n bo arr tx floor log kbuf address buf0 msg fence first lo L ev rec kb r outer:let builder:=BuilderKeyBuffer buf0 in let Guard:=fun a=>Yfxc bs pl rows n bo arr tx log builder fence first kb a \/Yhbe bs outer log buf0 a in let Q:=fun x=>YbK x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in mapped start ->reached QG.entry_call start(Yh guestFn_op_tstore)h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YCD ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+32<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals h)sk_key=Some(ValWord(YD bs)) ->Yal bs tx -> (forall tab,Yj h tx 64=Word tab ->w2n tx<=w2n tab) ->Yf7 h bs outer ->w2n buf0<=w2n tx ->Ya6 h ev rec ->Q h ->evaluate(Yh guestFn_op_tstore,h)=(r,t) ->Yah r ->Q t/\beacon_pair_step bs pl rows n bo arr tx log builder msg fence first h t/\(forall a,Guard a ->memory t a=memory h a) /\Ya6 t ev rec.
Proof.
intros builder Guard Q M0 Site Rh Ev Fr Gap Kb Low Kgap KeyGap After Sk Order Floor(_&_&Bt&Tk)EndBuf Live Rows Run Good.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Rows as(_& (_&_&_& (hp0&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_) &_& (hp&_&_&_&_&_&Max&_&TxEnd&FM&MF&FH&_&_&_&_&_&_&_&Bnd) &_) &_).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Fit:w2n kb+32<=scratchStart)by(change scratchStart with 2952790016;change(w2n Yy)with 2952790016 in Max;lia).
assert(Adr:YA tx 72(tx+n2w 64)%w)by(unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia).
assert(Tx:forall a,Guard a ->w2n a+8<=scratchStart)by(intros a G;change(w2n hp<=scratchStart)in Max;destruct G as[(_&_&_&b&len&Rg&Cell)|W]; [pose proof(Bnd b len Rg);unfold YA in Cell;lia|destruct W as[H|[-> | -> ]];try rewrite Yo by(pose proof(w2n_lt hp);lia);lia]).
set(P:=fun x=>Q x/\beacon_pair_step bs pl rows n bo arr tx log builder msg fence first h x/\(forall a,Guard a ->memory x a=memory h a) /\Ya6 x ev rec).
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx E D B(Rx&PairX&Slot&Current).
split;[|split].
2:{ refine(Yfw0 h x y bs pl rows n bo arr tx log builder msg fence first PairX(Yfvz x y bs pl rows n bo arr tx log builder msg fence first Mx Before After D B _ _ _));intros;rewrite ?(f_equal fst E:memory y=memory x), ?(f_equal snd E:globals y=globals x);reflexivity. }
2:{ split;[rewrite(f_equal fst E:memory y=memory x);exact Slot|exact(YiC x y ev rec E Current)]. }
refine(Yzk x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After _ Rx).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;rewrite(f_equal fst E:memory y=memory x);reflexivity. }
refine(Y2W(Yh guestFn_op_tstore)h P Move YL8 _ M tstore_checked r t(conj Rows(conj(Yfw1 h h bs pl rows n bo arr tx log builder msg fence first eq_refl)(conj(fun _ _=>eq_refl)Live)))Run _).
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
destruct(YEu _ h x ev rec M Fr site f args Stack Here x b ls rt o z At(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(StackZ&Keys&LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split;[|split].
2:{ pose proof(path_mapped _ _ _ _ M At)as Mx.
refine(Yfw0 h x z bs pl rows n bo arr tx log builder msg fence first PairX(Yfvz x z bs pl rows n bo arr tx log builder msg fence first Mx Before After D B _ _ LowW)).
- intros k In;apply Keys;apply in_or_app;now right.
- destruct En as(vs&_&Lookup&_);rewrite(proj1 Mx)in Lookup.
exact(YbL _ 7 f((proj1(forallb_forall _ _))stack_storage_key f(YCi f Stack))vs b ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
2:{ split;[intros i Hi;rewrite LowW by exact(Tx i Hi);exact(Slot i Hi)|exact StackZ]. }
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
+refine(Yfw0 h x z bs pl rows n bo arr tx log builder msg fence first PairX _).
intros buf cell dir lower packet last Eq IdxLo FloorLo owns Inv Pair;unfold builder in Eq;injection Eq as<-.
pose proof Rx as(_& (_&_&_&_&_&RM&_) &_).
refine(Yf23 x z bs pl rows n bo arr tx log buf0 cell dir msg fence first lower owns kb 32(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))Pair RM ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia) (or_introl Kgap)_ G D B Words).
exists(n2w 88),(w2n bs+80-88);split;[left;left;unfold Ybz;right;right;right;right;right;split;reflexivity|change(w2n(n2w 88:word 64))with 88;lia].
+split.
*intros i Hi;rewrite<-(Slot i Hi);apply Words;destruct Hi as[(A&_)|W];[exact A|].
right;destruct W as[Inside|[-> | -> ]];try rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
*apply(Yfxb x z ev rec Fr Current);[intros k _;now rewrite G|].
intros a A;exact(Words a(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx&PairX&Slot&Current)En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(YeVI h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt M Rh Ev Fr Kb Fit64 At Here En)as(_&_&G).
pose proof(Yda _ _ _ _(proj1 M)At)as C.
pose proof(Yfxb x z ev rec Fr Current(YfgD x z args b ls rt o C En Body) (YfgH h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow))as End.
assert(Quiet:YeV(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(YcN _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(ret& ->).
pose proof(Qyv.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _ C En YeVJ)as ->.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Site(Yaa _ _ _ _ At))as Hit.
pose proof(reached_child _ _ _ _ _ _ Hit(Qj6.call_child _ _ _ _ _ _ _ Here En))as Reached.
assert(FloorEn:forall tab,Yj en tx 64=Word tab ->w2n tx<=w2n tab).
{ intros tab F0;apply Floor;exact(eq_trans(eq_sym(Slot(tx+n2w 64)%w(or_introl(Yfxd bs pl rows n bo arr tx log builder fence first kb _ Kgap Before KeyGap After TxEnd(or_introl Adr)))))F0). }
pose proof(YcW x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx)as RowsEn.
destruct(Yfvy start en z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ret M0 Reached Order KeyGap After ltac:(rewrite G;exact Sk) (fun tab F0=>N.le_trans _ _ _ After(FloorEn tab F0))So RowsEn Body)as(Rz&PairEn&Keep).
split;[exact Rz|split].
+exact(Yfw0 h x z bs pl rows n bo arr tx log builder msg fence first PairX(Yfw0 x en z bs pl rows n bo arr tx log builder msg fence first(Yfw1 x en bs pl rows n bo arr tx log builder msg fence first eq_refl)PairEn)).
+split;[|exact End].
intros i Hi;rewrite<-(Slot i Hi).
destruct Hi as[(_&KeyAway&Away&b0&len&Rg&Cell)|Band].
*exact(Keep b0 len i Rg Cell Away KeyAway).
*apply(YhcG start en z bs pl rows n bo arr tx floor log kbuf address buf0 msg fence first lo L ret M0 Reached Order KeyGap After ltac:(rewrite G;exact Sk)FloorEn So RowsEn Body ltac:(lia)).
all:destruct Band as[Inside|[-> | -> ]];try rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QcAB.
Module QcAC.
Import Qab.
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
Import QbNG QFt QZ QT Qag QZy QSb QJ8 Qayy Qayx QDr QI6 Qvk QaF Qaa Qao Qaz0 QyX QaE QaxP QQ Qbd Qac Qai Qcp Qaf Qc0 QJ Qaj QY QaxO QN QG QaT.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import extra.
Import QcAB Qc3h Qc9w Qat.
Theorem YhcI input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower floor kbuf address lo items outer:let builder:=BuilderKeyBuffer buf in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Ya6 s ev rec -> (forall tab,Yj s tx 64=Word tab ->w2n tx<=w2n tab) ->YbK s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->eval s Yar=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) ->Yf7 s bs outer ->w2n buf<=w2n tx ->Ypc s t bs outer log buf.
Proof.
intros builder D start main M Base Sys Path Time U P After Fr Gap Lim Live Floor Rows Fetch Run Seed EndBuf.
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
assert(Fresh:reached QG.entry_call start Qc0.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YGg;constructor]. }
destruct(YHQ start sys Qc0.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yeo=Some(ValWord kb)).
{ rewrite(proj2(Yaj _ _ Stable _ _ _ _(YJ _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
destruct(YLx input ctxt s0 k s D Site)as(bs' &kb' &_&B&K&Hi).
rewrite Bs in B;injection B as<-;rewrite Key in K;injection K as<-.
assert(Lo:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
set(Q:=fun y:state 64 HostMemory.HostMemory=>Ypc s y bs outer log buf).
assert(KeepTx:forall x y,YU6 x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y Frame LowWords Old i Offset;rewrite LowWords;[exact(Old i Offset)|].
destruct Seed as(_&_&Bt&Tk);change(w2n hp<=scratchStart)in Top.
destruct Offset as[Inside|[-> | -> ]];try rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
assert(Result:YbK t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items/\Q t/\Ya6 t ev rec).
2:{ exact(proj1(proj2 Result)). }
refine(Yfuv Q KeepTx main sys s t ev rec 93 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ltac:(cbn;auto 9)Path Fetch(path_mapped _ _ _ _ M Site)Fr Gap Lim Before After _ Run).
intros h y r Hit Eq Body Good.
pose proof(YcW s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Rows)as H.
pose proof H as(_& (_&_&_&_&_&Rh&_) &_).
pose proof(YRw h bs pl rows n bo arr tx log builder msg fence first kb Lo Hi)as Apart.
pose proof(YRy h bs pl rows n bo arr tx log builder msg fence first ev kb(YRx h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
pose proof(YiC s h ev rec(f_equal(@Yx _)Eq)Live)as Stack.
pose proof(f_equal(@globals 64 _)Eq:globals h=globals s)as G.
assert(F:forall tab,Yj h tx 64=Word tab ->w2n tx<=w2n tab).
{ unfold Yj;rewrite(f_equal(@memory 64 _)Eq:memory h=memory s);exact Floor. }
assert(SeedH:Yf7 h bs outer)by(change(Yf7(Yl h)bs outer);rewrite Eq;exact Seed).
destruct(YhcH start h y bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo items ev rec kb r outer M(reached_trans _ _ _ _ _ _ Sys Hit)Ready(proj1 Stack)Fr Gap ltac:(rewrite G;exact Key)Lo ltac:(lia)KeyGap After ltac:(rewrite G;exact K0)Order F SeedH EndBuf Stack H Body Good)as(Ry&Py&Fields&St).
split;[exact Ry|split;[|exact St]].
intros i Offset;exact(eq_trans(Fields i(or_intror Offset)) (f_equal(fun m=>m i) (f_equal(@memory 64 _)Eq:memory h=memory s))).
Qed.
End QcAC.
Module QcAD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qlt Qbkl QblH QbiY Qbbt Qy7 QbRx Qnf QbiF QbiL Qbfw Qbie QbgW Qbis Qbig Qbip Qbdi Qbik Qbbp Qbii Qbh2 QC8 QbWV QbmA Qat QZ QT Qaw QZy Qgi QlQ Qcq QaF Qaa FrameIterationWork QaG Qah QaE Qn2 QfJ QQ Qbd Qai QJ Qab QN QG QdS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Import Parameters SourceSemantics.
Import Qc9y QeY QcAC Qc9z Qc9w Qc3h QaT.
Theorem YhcJ input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb head owns outer:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in Yem s ->reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock sys ->w2n log+YP<=w2n tx ->Yb6 s tx ->FLOOKUP(globals s)Yeo=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->eval s Yar=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) ->Yf7 head bs outer ->w2n buf<=w2n tx ->band_state head bs tx msg fence first owns outer log buf s ->band_state head bs tx msg fence first owns outer log buf t.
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
intros Seed EndBuf(Group&OldFrame).
destruct(Watch 72(or_introl eq_refl))as(_&Regions&_).
destruct(Regions _ Group)as(more&New&Sub).
split;[exact(Yet t bs tx msg fence first _ more New Sub)|].
destruct Layout as(ws&item&items&_&_&_&_&_&_&Rows).
assert(Floor:forall tab,Yj s tx 64=Word tab ->w2n tx<=w2n tab).
{ intros tab Slot;pose proof(Fields(Build_record_table 64 52 56 8)tab ltac:(cbn;auto 10)Slot);lia. }
exact(YIg head s t bs outer log buf OldFrame(YhcI input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower first(n2w 0)address lo items outer D M Base Root Site Cut U P After Fr Gap Lo St Floor Rows Fetch Call(YyG head s bs outer log buf Seed OldFrame)EndBuf)).
Qed.
End QcAD.
Module QcAE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QZ6 QcA6 Qc9y Qc3h Qe5 QT QU QaF FrameIterationWork QbU QaI Qai Qb9 QJ Qab QY QN QG QaT.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import SourceSemantics.
Import BBCopy QblH QbiY QeD Qy7 QbRx Qnf QC8 QbWV QcM Qat QT QZy Qgi QaF FrameIterationWork QbU QaE Qn2 QfJ Qai QJ Qab QY QN QG QdS.
Import QcA7 QcAD QaJ.
Import ListNotations.
Definition YhcK(done:list N) {F}(head x y:state 64 F)bs tx msg fence first owns tab log buf:=let I:=band_state head bs tx msg fence first owns tab log buf in(forall mid fin,reached YR(dec_clock x)Ybq mid ->Yl mid=Yl x ->Ya mid(strlit "done")(n2w 1) ->evaluate(Ybq,mid)=(None,fin) ->Yl y=Yl fin ->I mid ->I fin) /\ (forall pc u(op:word 8),let a:=Ybg(YaX(dec_clock x))pc in reached YR(dec_clock x)Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye5 a op ->~Yhc4(w2w op) ->List.In(w2n op)YfP ->~List.In(w2n op)done ->evaluate(Yz,a)=(None,u) ->Yl y=Yl u ->I a ->I u).
Theorem YhcL input ctxt s0 k sys head x y lower bs pl rows n bo arr tx log buf address msg fence first lo owns tab kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR(dec_clock x) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock sys ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yb6 x tx ->FLOOKUP(globals x)Yeo=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbX start x ->Yfh bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->Yli x ->Yf7 head bs tab ->w2n buf<=w2n tx ->YhcK[93]head x y bs tx msg fence first owns tab log buf ->YhcB head x y bs tx msg fence first owns tab log buf.
Proof.
intros D start main Sys At U P Cut Before After Fields Key Kpl PL Layout Sep Bank Live Fuel Seed EndBuf(Fin&Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Call End Ia.
destruct(N.eq_dec(w2n op)93)as[Hit|Other].
2:{ exact(Disp pc u op Site Fetch Cheap Arith Writers ltac:(cbn;intuition)Call End Ia). }
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Eq:Yl en=Yl x)by reflexivity.
assert(Le:clock en<=clock x)by(pose proof(Yay _ _ _ _ Site)as H;change(clock en<=clock x-1)in H;lia).
refine(YhcJ input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb head owns tab D(proj1(Yry x en Fuel Eq))Sys(reached_trans _ _ _ _ _ _ At Site)U P Cut After _ _ Kpl PL(YjF start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout) (YAR start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq(YtZ start x en Eq Le Bank)Sep) (YpD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en Eq Live)Fetch Call Seed EndBuf Ia).
- change(Yb6(Yl en)tx);rewrite Eq;exact Fields.
- rewrite(f_equal globals Eq:globals en=globals x);exact Key.
Qed.
End QcAE.
Module QcAF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qez QaC QhH Qbf QaD QT Q70 QU Qbc QbI1 Qd8 Qbj QQv QaE QtX QQ QcW Qax QYh Qac QbJ Qaj Q9J Q6h QaL QaQ QN Qay QaT Qae Qak Qad.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yi guestAst.
Import Qez Qzw Qb93 QbNI Qt4 QZ QU QtX QQ Qab QN Qau QaT Qae QcI.
Import QcA0 Qc9z Qc9x Qc3h Qc9w QDT QeY Qc9y Qg2 Qar Qaa.
Lemma YhcM {F}(s t:state 64 F)bs tx msg fence first key(O:word 64->N->Prop)outer log buf:mapped s ->YZ s bs tx msg fence first O ->Yf5 s tx key ->Ya s(strlit "k")key ->evaluate(Yd5 40 "k",s)=(None,t) ->O bs 80 ->O tx 72 ->O fence(w2n first-w2n fence) ->O(YD bs)(Ydk(YD bs)(YCH buf)) ->Yf7 s bs outer ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->Ypc s t bs outer log buf.
Proof.
intros M Before(h&item&P&Slot&Tr&Width&Bound)K Run.
pose proof Before as(hp&os&fs&ws&H&A&_&_&_&_&_&_&_&Ts&_).
assert(h=hp)by(unfold Yn in H,P;rewrite H in P;now injection P);subst h.
set(tab:=Yq item)in*.
assert(Target:mark_key s tab key).
{ exists hp,item;split;[exact H|split;[reflexivity|split;[exact Tr|]]].
apply(Yf1Q true s hp item key Tr A).
left;rewrite Width;fold tab;lia. }
destruct(YlX s t 40 "k" tx tab key(proj1 M)Ts Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en tx 40=Word tab)by(change(Yj(Yl en)tx 40=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h&r&Ptr&R&Row&Q);exists h,r;split.
- change(Yn(Yl en)h);now rewrite Entry.
- exact(conj R(conj(YiF s en h r Entry Row)Q)). }
intros B Tx Msg Band Seed Gap EndBuf.
assert(Se:Yf7 en bs outer)by(change(Yf7(Yl en)bs outer);rewrite Entry;exact Seed).
destruct(Yhbo en fin bs tx msg fence first tab key(n2w 1)ret outer O B Tx Msg Me(YhI s en bs tx msg fence first O Entry Before) (or_intror(ex_intro _(Build_record_table 40 52 56 8)(conj(or_intror(or_intror(or_intror(or_intror(or_introl eq_refl)))))(conj(or_intror(or_intror(or_introl eq_refl)))SlotE)))) (Yfv6 en O _ key TargetE)T Key V Body Se)as(Keep&Root).
destruct Seed as(_&_&Bt&Tk).
intros x A0;rewrite(f_equal(@memory 64 _)Exit:memory t=memory fin),<-(f_equal(@memory 64 _)Entry:memory en=memory s).
destruct A0 as[In|[-> | -> ]].
- apply(Keep _ _ x Band);unfold YA,Ydk;rewrite Yhbg by lia;lia.
- apply(Keep _ _ _ B);unfold YA;rewrite Yo by(pose proof(w2n_lt outer);lia);lia.
- exact Root.
Qed.
Theorem YhcN {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret head region outer stop:let buf:=YD bs in Yam s bs pl rows n bo arr tx log builder msg fence first ->Yf5 s tx buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return ret),t) ->Yf7 head bs outer ->w2n log<=w2n stop ->w2n stop<=w2n tx ->band_state head bs tx msg fence first region outer log stop s ->band_state head bs tx msg fence first region outer log stop t.
Proof.
intros buf Prefix Cache Lo Hi After M Buf Run Seed EndLog Stop(Rt&Old).
split.
{ destruct(YgPD s t bs pl rows n bo arr tx log builder msg fence first ret Prefix Cache Lo Hi After M Buf Run _ Rt)as(more&Final&Sub).
exact(Yet t bs tx msg fence first _ more Final Sub). }
apply(YIg head s t bs outer log stop Old).
set(owns:=band_owns region bs stop)in*.
assert(Floor:w2n buf+64<=w2n tx)by lia.
assert(BeforeLog:w2n bs+80<=w2n log)by lia.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:YZ s bs tx msg fence first O)by exact(Yrg s bs tx msg fence first owns _ Rt Prefix).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(BufR:O buf 64)by(right;left;apply active_key_region).
pose proof RO as(hp&_&_&_&Ptr&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
destruct(YPE _(Yb2 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
intros x _;exact(f_equal(fun m=>m x)(f_equal fst Data)).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
pose proof(YSW s en _ _ _ _ _ _ RO Before De Be)as Pre.
assert(Ce:Yf5 en tx buf)by(apply(Yw0 s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfC val(Ypw _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf).
pose proof(YQV entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id).
destruct(YjL entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as(Gz&Around).
pose proof(YfeA entry z bs tx msg fence first O(YhI en entry _ _ _ _ _ _ eq_refl Pre)BufR Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Ck.
assert(Centry:Yf5 entry tx buf)by(exact(Yw0 en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(YdZZ entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaE(Yd5 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaT).
pose proof(YI _ _ _ _ Write Mu)as Mm;pose proof(YI _ _ _ _ Run M)as Mt.
pose proof(YdA _(Yb2 8)YIR(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
assert(Cu:Yf5 u tx buf)by(exact(Yw0 z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
assert(S0:Yf7 s bs outer)by exact(YyG head s bs outer log stop Seed Old).
assert(Band:Ypc s u bs outer log stop).
{ intros a0 W;change(memory z a0=memory s a0);rewrite(Around a0).
- exact(f_equal(fun m=>m a0)(f_equal fst Before)).
- destruct S0 as(_&_&Bt&Tk);fold buf in Tk.
destruct W as[In|[-> | -> ]];try rewrite Yo by(pose proof(w2n_lt tx);lia);lia. }
pose proof(YhcM u mid bs tx msg fence first buf O outer log stop Mu(YhI z u _ _ _ _ _ _ eq_refl Ck)Cu Key Write BsR TxR MsgR(or_introl(or_intror(conj eq_refl eq_refl))) (YyG s u bs outer log stop S0 Band)Hi EndLog)as Bmid.
intros a0 W;rewrite(f_equal fst All:memory t=memory mid);exact(eq_trans(Bmid a0 W)(Band a0 W)).
Qed.
End QcAF.
Module QcAG.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjC QxN Qjr Qat QT QU QbI2 QbI3 Qan Qah QaE Qgy QtX QQ QbO Qa9 Qac Qai QJ Qeq QgS Qab QY QaL QN QG Qay Qak Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qjr QbI4 QT QU Qan Qaa QaE Qa9 QbF Qai Qcp QJ QaW QN QG Qay Qas Qad.
Import QcA2 QcAF Qc9z Qc9y Qc3h Qc9w.
Theorem YhcO input ctxt s0 k sys ex ef v lower head region tab buf bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Yf7 head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf ex ->Yam ex bs pl rows n bo arr tx log builder msg fence first ->Yf5 ex tx(YD bs) ->Yb1 ex bs tx ->Yal bs tx ->Ya ex(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->band_state head bs tx msg fence first region tab log buf ef.
Proof.
intros D start Sys Visit U P Time Sponge Gap After Seed LogBuf EndBuf Prefix RM C Idx Order Addr High Fit Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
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
assert(Key:Yec en bs tx target)by(left;exact(conj High Fit)).
destruct(Ygl en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yam en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycr ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
assert(Move:forall x y,Yl y=Yl x ->band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf y)by exact(fun x y=>band_state_frame head x y bs tx msg fence first region tab log buf).
pose proof(Move ex en eq_refl Prefix)as Pre.
destruct(Yhby input ctxt s0 k en z v1 lower tab buf log region bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia)RMen Sponge target Kp Kb Kaddr(proj1 Pre)(YyG head en bs tab log buf Seed(proj2 Pre))Gap LogBuf EndBuf)as(New&Frame).
assert(CacheZ:band_state head bs tx msg fence first region tab log buf z)by exact(conj New(YIg head en z bs tab log buf(proj2 Pre)Frame)).
destruct(YfeI input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(YjB ex en _ _ eq_refl C)Idxen Order Kaddr High Fit Body)as(RMz&Cz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
assert(RM1:Yam u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycr z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:Yf5 u1 tx(YD bs))by exact(YjB z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(Move last1 ef Ft1).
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
pose proof(YhcN en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 head region tab buf RM2 C2(proj1 Order)Gap After Me2 Sk Body2 Seed LogBuf EndBuf(Move z en2 eq_refl CacheZ))as Cache2.
apply(Move last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
assert(Final:Yl last2=Yl u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _<-;reflexivity. }
exact(Move u2 last2 Final(Move z2 u2 eq_refl Cache2)).
Qed.
Theorem YhcP input ctxt s0 k sys en z v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b head region tab buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_ext_code_of)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->Y7 en ->Ycj o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b en ->Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(Yh guestFn_ext_code_of,en)=(Some(panSem.Return v),z) ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Yf7 head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf en ->Ya6 z ev rec/\band_state head bs tx msg fence first region tab log buf z.
Proof.
intros D start main Sys Site U P Time Sponge Order Arena B Key Run Gap After Seed LogBuf EndBuf Rows.
pose proof B as(N&_&_& (R&Cache&Idx) &_).
destruct(YaM _ _ _ N)as((Fr&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
split.
- destruct(YfeR input ctxt s0 k sys en z(ev+n2w 240)%w v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Sys Site U P Time Sponge Order Arena B Key Hi Fit Run)as(aa&ak&_&_& (Stack&_) &_);exact Stack.
- pose proof(YaP _ _ _ _ Site)as Ck;rewrite Run in Ck.
exact(YhcO input ctxt s0 k sys en z v lower head region tab buf bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w D Sys Site U P(N.le_trans _ _ _ Time Ck)Sponge Gap After Seed LogBuf EndBuf Rows R Cache Idx Order Key Hi Fit Run).
Qed.
End QcAG.
Module QcAH.
Import Qad Qaa QaT.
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
Import Qjr QbI0 Qat QZ QT QU Qcq Qao QQ QbF Qab Qbl QaL QN Qau QaT.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import extra.
Import alignment.
Import QbYR QbWl Qc9y QeY Qc3h Qay Qaa QcI QrW Qar Qno Qls QQm Qae.
Lemma YhcQ {F}(s t:state 64 F)hp item addr(base limit:word 64):mapped s ->Yn s hp ->w2n hp<=w2n Yy ->YaR s hp item ->88<=w2n base ->w2n base+24<=w2n limit ->w2n limit<=w2n hp ->w2n limit<=w2n(Yq item) ->YgPn s t(Yq item)addr ->forall a,w2n base<=w2n a ->w2n a+8<=w2n limit ->memory t a=memory s a.
Proof.
intros M H Hi R L Gap Cap Ord[E|(en&fin&ret&Start&End&T&K&V&SetCall)]a Lo Up.
- exact(f_equal(fun x:state 64 F=>memory x a)E).
- rewrite(f_equal(@memory 64 _)End:memory t=memory fin),<-(f_equal(@memory 64 _)Start:memory en=memory s).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Start;exact M).
assert(He:Yn en hp)by(change(Yn(Yl en)hp);rewrite Start;exact H).
assert(Re:Ybj en hp item)by exact(proj1(YiF s en hp item Start R)).
set(X:=fun b len=>b=base/\len=w2n limit-w2n base).
assert(A:Yau X item).
{ intros b len c n[-> ->]Seg;pose proof(Yue s hp item c n(proj1 R)Seg).
unfold YU;lia. }
exact(Yk7 en fin hp item addr(n2w 1)ret Re He Hi Me T K V SetCall base(w2n limit-w2n base)a L ltac:(lia)ltac:(lia) (proj1(YfH X item)A _ _(conj eq_refl eq_refl))ltac:(unfold YA;lia)).
Qed.
Lemma YhcR {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first a b c ck head region tab buf:mapped s ->Ycj o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s ck c ->evaluate(YB5 ck,s)=(None,t) ->Yf7 head bs tab ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n tx ->w2n buf<=w2n tx ->YbD s msg ->88<=w2n bs ->band_state head bs tx msg fence first region tab log buf s ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros M Bal Addr C E(_&_&Bt&Tk)Gap LogEnd EndBuf(Ord&_)Base(Rt&Old).
destruct(YgLa s t o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c ck M Bal Addr C E _ Rt)as(more&R&Sub).
split;[exact(Yet t bs tx msg fence first _ more R Sub)|].
destruct Bal as(N&Ix&LF&LH).
destruct(YaM _ _ _ N)as((Fr&_&_) &_).
pose proof LF as((Act&_) & (hp&old&fresh&warm&Lay) & (fl&Rows) &Links).
pose proof Rows as(TA&_).
assert(S168:Yj s ev 168=Word(Yq a))by(rewrite TA;apply Ybs).
assert(S152:Yj s msg 152=Word(Yq a))by(rewrite TA,(proj1 Links);apply Ybs).
destruct(Ydi s t None _ _ E)as(bd&ls&sh&rv&z& (vals&Read&L&_) &Body&Ft&Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,C;rewrite Addr,C in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yh guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(YgPo s t en z _ _ eq_refl Ft(YgPq en z ev a(ev+n2w 240)%w c rv Fr M Act S168 eq_refl eq_refl Body))as Event.
pose proof Lay as(H&_&Max&BL&TL&MF&Fst&Limit&_).
pose proof(proj2(proj2 LF))as((fl0&Rows0) &Links0).
pose proof(YyA s bs tx hp msg fence first _ ev fl0 a b(proj1(proj2 LF))H Rows0(proj1 Links0)(proj2 Links0))as(_&_&_&_&Ra&_).
assert(Off:w2n tx<=w2n(Yq a))by(rewrite TA,(proj1 Links);lia).
pose proof(YhcQ s t hp a _ bs tx M H Max Ra Base ltac:(lia)ltac:(lia)Off Event)as W.
intros x A;rewrite W;[exact(Old x A)| |].
all:destruct A as[Inside|[-> | -> ]];try rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QcAH.
Module QcAI.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjC QeR Qjr QXJ QbI5 QPE QbI0 Qat QfK QT QU QkL Qoo Qaw Qan Qaa QcT Qah Qql QaE Qgy QaU Qbm QsP QdN QQ QbO Qa9 QbF Qfd Qac Qai Qcp QJ Qeq QY QN QkG QG Qas Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qc9y QcA2 QcAH QcA4 Qc9z Qc9w Qc3h Qay Qno Qar QKH Qab.
Theorem YhcS input ctxt s0 k fb T chg(ext:bool)sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first a b head region tab buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[] (panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")] (panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")] (panLang.Seq chg(panLang.Seq YxW(panLang.DecCall(if ext then strlit "code" else strlit "a")(YR7 ext)(Yxw ext)[panLang.Var Local(strlit "addr")]T))))) ->Yel(effect_function YcP 3)T=true -> (Yel(effect_function YcP 2)chg=true/\ keeps_local(strlit "addr")chg=true/\keeps_local(strlit "c")chg=true) ->reached QG.entry_call start main sys ->reached main sys fb h ->lower<=clock(snd(evaluate(main,sys))) ->Yal bs tx ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yf7 head bs tab ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->YbD h msg ->88<=w2n bs ->let Rows:=band_state head bs tx msg fence first region tab log buf in(ext=true ->forall en z v aa ak,reached main sys(YB8 ext)en ->Y7 en ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en ->Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(YB8 ext,en)=(Some(panSem.Return v),z) ->Rows en ->Ya6 z ev rec/\Rows z) ->Rows h ->Rows t.
Proof.
intros D start main Shape Ct Ch Sys At Time Order Bh Sponge U P Run Good Low Before After Seed Gap Bound Buf Warm Base Rows Code Init.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaM _ _ _ N)as((Fr&_&_) &_).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaZ r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
assert(Move:forall x y,Yl y=Yl x ->Rows x ->Rows y)by exact(fun x y=>band_state_frame head x y bs tx msg fence first region tab log buf).
assert(Operand:forall x y,YlP x y ->Rows x ->Rows y).
{ intros x y(G&Dom&Byte&Words);exact(Y6V head x y bs tx msg fence first region tab log buf Seed(proj2 Order)Buf Dom Byte ltac:(now rewrite G)Words). }
assert(Stack:forall stmt x y fuel out,Yel(effect_function YcP fuel)stmt=true ->mapped x ->Ya6 x ev rec ->evaluate(stmt,x)=(out,y) ->YaZ out ->Rows x ->Rows y).
{ intros stmt x y fuel out Check Mx St RunX Flow.
destruct(Yt1 stmt x y ev rec fuel out Check Mx Fr St RunX Flow)as(_&Keys&Words).
destruct(evaluate_invariants _ _ _ _ RunX)as(Dom&_&Byte&_).
exact(Y6V head x y bs tx msg fence first region tab log buf Seed(proj2 Order)Buf Dom Byte(fun k I=>Keys k(in_or_app _ _ _(or_intror I)))Words). }
destruct(Yfe4 _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)as[(_& (_&Done) &_)|(u1&l1&_&S1&M1&B1& (_&Keep1) &_&_&R1&F1)];[exact(Operand h t Done Init)|apply(Move l1 t F1)].
pose proof(Operand h u1 Keep1 Init)as Rows1.
destruct(Yfe7 _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2& (_&Keep2) &_&A2&_&R2&F2);apply(Move l2 l1 F2).
pose proof(Operand u1 u2 Keep2 Rows1)as Rows2.
destruct(Yfe5 _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)as[(_& (_&Done) &_)|(u3&l3&c&S3&M3&B3& (_&Keep3) &_&Loc3&R3&F3)];[exact(Operand u2 l2 Done Rows2)|apply(Move l3 l2 F3)].
pose proof(Operand u2 u3 Keep3 Rows2)as Rows3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YlA _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(Stack chg u3 l3 2%nat _ Cc M3(proj1 LF3)E Lf Rows3). }
pose proof(Stack chg u3 u4 2%nat _ Cc M3(proj1 LF3)E Logic.I Rows3)as Rows4.
pose proof(Yt5 u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(YrG chg u3 u4 ev rec 2%nat None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ytd chg u3 u4 ev rec 2%nat None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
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
assert(Warm4:YbD u4 msg).
{ pose proof(proj1 Init)as(hp&_&_&_&_&_&Hi&_&_&_&Mf&Fh&_).
change(w2n hp<=scratchStart)in Hi.
refine(YrU h u4 msg ltac:(pose proof(w2n_lt hp);lia)_ Warm).
intros x Cell;unfold YA in Cell.
rewrite(proj2(proj2(Yt1 chg u3 u4 ev rec 2%nat None Cc M3 Fr(proj1 LF3)E Logic.I))x ltac:(lia)).
destruct Keep1 as(_&_&_&W1);destruct Keep2 as(_&_&_&W2);destruct Keep3 as(_&_&_&W3).
rewrite W3,W2,W1 by lia;reflexivity. }
pose proof(YhcR u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")head region tab buf M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 Seed Gap ltac:(lia)Buf Warm4 Base Rows4)as Rows5.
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
apply(Move last l3 Ft).
pose proof(YjV u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(Yfo en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Ygr h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
assert(Site:reached main sys(YB8 ext)en).
{ eapply reached_trans;[exact At|rewrite Shape;exact In]. }
assert(RowsE:Rows en)by exact(Move u5 en eq_refl Rows5).
assert(HZ:Ya6 z ev rec/\Rows z).
{ destruct ext.
- exact(Code eq_refl en z v aa ak Site Arena5 Ben Kaddr Body RowsE).
- assert(Key:Yec en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(Ygl en bs tx _(YdY u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
pose proof(YPn input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(QY.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(proj1(proj2(proj1(proj2(proj2 Ben)))))Sponge _ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
split;[exact(proj1(proj1(proj1 Iz)))|].
destruct(Yhby input ctxt s0 k en z v lower tab buf log region bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia) (proj1(proj2(proj1(proj2(proj2 Ben)))))Sponge _ Kp Kb Kaddr(proj1 RowsE) (YyG head en bs tab log buf Seed(proj2 RowsE))Gap Bound Buf)as(New&Frame).
exact(conj New(YIg head en z bs tab log buf(proj2 RowsE)Frame)). }
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
exact(Stack T u6 last 3%nat r Ct(path_mapped _ _ _ _ Ms Next) (YiC z u6 ev rec eq_refl(proj1 HZ))Tail Lf(Move z u6 eq_refl(proj2 HZ))).
Qed.
End QcAI.
Module QcAJ.
Import QcAG Qab QbW0 QWe Qay.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr QbW2 QbI5 QbNG QbT0 QFt QT Qan Qvk QaF Qah QaE QsP QdI QQ Qa9 QbF Qbd Qe8 Qac Qai QJ QaW QY QN QJV QG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Local Opaque dispatcher.
Import QcAI Qc9y QcA4 Qc3h Qno.
Theorem YhcT input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items head region tab buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in(op=49 \/op=63 \/op=59) ->reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->nested_frames root stack((ev,rec)::tail) ->scratchStart<=w2n rec ->rj_inv s ev rec tail l bs tx msg fence first s ->YeT s bs pl rows n bo arr tx log builder msg fence first ->Ydg s bs pl rows n bo arr tx log builder msg fence first ev a b ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YD bs)+64<=w2n log ->YbK s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->Yf7 head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->YbD s msg ->88<=w2n bs ->band_state head bs tx msg fence first region tab log buf s ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main Kind Sys At U V Time Floor Order N Lo J Ix L Before After KeyGap Init Fetch Call Seed LogBuf EndBuf Warm Base Old.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
assert(Byte:List.In op YB2)by(destruct Kind as[->|[->| ->]];cbn;auto 8).
set(Q:=band_state head bs tx msg fence first region tab log buf).
assert(Keep:forall x y,YU6 x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y[F|(_&Dom&ByteEq&Keys&_)]Words Start.
- exact(band_state_frame head x y bs tx msg fence first region tab log buf F Start).
- exact(Y6V head x y bs tx msg fence first region tab log buf Seed(proj2 Order)EndBuf Dom ByteEq Keys Words Start). }
refine(proj1(proj2(Yfuv Q Keep main sys s t ev rec op bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Byte At Fetch Ms Fr Gap Lo Before After _ Call))).
intros h y r Site Eq Run Good.
destruct(Ygr s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq(conj N(conj J(conj(conj St L)Ix))))as(_& (X&R&_) &LF&Ih).
pose proof(YcW s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Init)as Bh.
assert(Ty:lower<=clock y).
{ pose proof(YaP _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
assert(Post:exists aa ak,Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak y).
{ destruct Kind as[->|[->| ->]].
- exact(YfeT input ctxt s0 k _ YCb Ykl false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D op_balance_shape(proj1 account_tails_checked)Yzw Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty).
- exact(YfeT input ctxt s0 k _ hash_tail Ykl false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D op_extcodehash_shape(proj2 account_tails_checked)Yzw Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty).
- exact(YfeT input ctxt s0 k _ size_tail YBa true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty). }
destruct Post as(aa&ak&_&Jy&Ly&Iy).
split;[|split;[|exact(proj1 Ly)]].
2:{ pose proof(band_state_frame head s h bs tx msg fence first region tab log buf Eq Old)as Ih0.
assert(Wh:YbD h msg)by(change(YbD(Yl h)msg);rewrite Eq;exact Warm).
destruct Kind as[->|[->| ->]].
- exact(YhcS input ctxt s0 k _ YCb Ykl false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b head region tab buf D op_balance_shape(proj1 account_tails_checked)Yzw Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Before After Seed KeyGap LogBuf EndBuf Wh Base ltac:(discriminate)Ih0).
- exact(YhcS input ctxt s0 k _ hash_tail Ykl false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b head region tab buf D op_extcodehash_shape(proj2 account_tails_checked)Yzw Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Before After Seed KeyGap LogBuf EndBuf Wh Base ltac:(discriminate)Ih0).
- refine(YhcS input ctxt s0 k _ size_tail YBa true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b head region tab buf D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Before After Seed KeyGap LogBuf EndBuf Wh Base _ Ih0).
intros _ en z v aa' ak' Visit Arena Ben Addr Body Rows.
exact(YhcP input ctxt s0 k sys en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa' ak' head region tab buf D Sys Visit U V Time Floor Order Arena Ben Addr Body KeyGap After Seed LogBuf EndBuf Rows).
}
destruct Kind as[->|[->| ->]].
- exact(YgJp input ctxt s0 k _ YCb Ykl false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items D op_balance_shape(proj1 account_tails_checked)Yzw Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Before After ltac:(discriminate)Bh).
- exact(YgJp input ctxt s0 k _ hash_tail Ykl false sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items D op_extcodehash_shape(proj2 account_tails_checked)Yzw Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Before After ltac:(discriminate)Bh).
- refine(YgJp input ctxt s0 k _ size_tail YBa true sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)Sys Site Time Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Floor U V Run Good Ty Before After _ Bh).
intros _ en z v aa' ak' Visit Arena Ben Addr Body Rows.
exact(YgJm input ctxt s0 k sys en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa' ak' floor kbuf address lo items D Sys Visit U V Time Floor Order Arena Ben Addr Body KeyGap After Rows).
Qed.
End QcAJ.
Module QcAK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qbkl QblH QbiY Qbbt Qy7 QbRx Qnf QbiF QbiL Qbfw Qbie Qbis Qbig Qbip Qbik Qbbp Qbii QC8 QbWV QbmA QcM Qat QT Qgi Qan QaF FrameIterationWork QaG QyX QaE Qn2 QfJ QsP Qbd Qai QJ Qab QY QN QG Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Import Parameters SourceSemantics.
Import QcAE Qc9y Qc3h Qay QaJ.
Import ListNotations.
Import QcAJ Qno.
Theorem YhcU input ctxt s0 k sys s t op lower bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in(op=49 \/op=63 \/op=59) ->reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YD bs)+64<=w2n log ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->Yf7 head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->YbD s msg ->88<=w2n bs ->band_state head bs tx msg fence first region tab log buf s ->band_state head bs tx msg fence first region tab log buf t.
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
exact(YhcT input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak first(n2w 0)address lo items head region tab buf D Kind Root Site U P Time Floor Order N Lo J Ix L Before After KeyGap Rows Fetch Call).
Qed.
Theorem YhcV input ctxt s0 k sys lower(x t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:let s:=dec_clock x in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->YbD x msg ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbX start x ->Yfh bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->88<=w2n bs ->Yf7 head bs tab ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->YhcK[49;63;59;71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf ->YhcK[71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf.
Proof.
intros s D start main Sys At U P Time Floor Warm Before After Layout Sep Bank Live Base Seed KeyGap LogBuf EndBuf(Fin&Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
destruct(classic(w2n op=49 \/w2n op=63 \/w2n op=59))as[Kind|Ne].
2:{ refine(Disp pc u op Site Fetch Cheap Arith Writers _ Call End Ia).
intros[E|[E|[E|Bad]]];[apply Ne;left;auto|apply Ne;right;left;auto|apply Ne;right;right;auto|contradiction]. }
assert(Eq:Yl en=Yl x)by reflexivity.
pose proof(Yay _ _ _ _ Site)as Clock.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(YhcU input ctxt s0 k sys en u(w2n op)lower bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab D Kind Sys(reached_trans _ _ _ _ _ _ At Site)U P Time Floor Before After KeyGap(YAR start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq(YtZ start x en Eq Le Bank)Sep) (YpD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live) (YjF start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)Fetch Call Seed LogBuf EndBuf _ Base Ia).
change(YbD(Yl en)msg);rewrite Eq;exact Warm.
Qed.
End QcAK.
Module QcAL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QeR Qjr QbI5 QYV QbI6 QtI QL4 QPE QbI0 QrA Qat QfK QZ QU Qaw Qet QcT QbI Qah Qql QaE QaU Qbm QsP QdN QQ QbO QbF Qfd Qac Qai QJ Qab Qaj Qbl QY QN QG Qas.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qcp QcA4 Qc9y Qc3h QcAH Qay Qno Qa9 Qao QKH Qar QfK.
Lemma YhcW {F}(head x y:state 64 F)bs tx msg fence first region tab log buf:Yf7 head bs tab ->w2n(YD bs)+64<=w2n tx ->w2n buf<=w2n tx ->YlP x y ->band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf y.
Proof.
intros Seed Gap EndBuf(G&Dom&Byte&Words).
exact(Y6V head x y bs tx msg fence first region tab log buf Seed Gap EndBuf Dom Byte ltac:(now rewrite G)Words).
Qed.
Lemma YhcX {F} stmt(x y:state 64 F)ev rec fuel out head bs tx msg fence first region tab log buf:Yf7 head bs tab ->w2n(YD bs)+64<=w2n tx ->w2n buf<=w2n tx ->Yel(effect_function YcP fuel)stmt=true ->mapped x ->YH ev ->Ya6 x ev rec ->evaluate(stmt,x)=(out,y) ->YaZ out ->band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf y.
Proof.
intros Seed Gap EndBuf Check Mx Fr St RunX Flow.
destruct(Yt1 stmt x y ev rec fuel out Check Mx Fr St RunX Flow)as(_&Keys&Words).
destruct(evaluate_invariants _ _ _ _ RunX)as(Dom&_&Byte&_).
exact(Y6V head x y bs tx msg fence first region tab log buf Seed Gap EndBuf Dom Byte(fun k I=>Keys k(in_or_app _ _ _(or_intror I)))Words).
Qed.
Theorem YhcY input ctxt s0 k q h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first a b head region tab buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(copy_prefix q)h ->Yad h ev ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yf7 head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->YbD h msg ->88<=w2n bs ->Yal bs tx ->w2n(YD bs)+64<=w2n log ->band_state head bs tx msg fence first region tab log buf h ->evaluate(copy_prefix q,h)=(r,t) ->Yah r ->lower<=clock t ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\band_state head bs tx msg fence first region tab log buf t/\(YdH h ev ->Yie h t ev rec) \/YAU(copy_prefix q)h ev(strlit "warm_after_charge") /\ (exists u last aa ak,reached(copy_prefix q)h q u/\mapped u/\Yad u ev/\Y7 u/\ Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\band_state head bs tx msg fence first region tab log buf u/\(YdH h ev ->Yie h u ev rec) /\ Ya u(strlit "addr")(ev+n2w 240)%w/\evaluate(q,u)=(r,last) /\Yl t=Yl last).
Proof.
intros D start Root Buf Bh U P Before After Seed LogBuf EndBuf Warm0 Base Ord KeyGap Rows Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
assert(Lf:YaZ r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
assert(Gh:YdH h ev ->Yie h h ev rec)by(intro Al;exact(conj(conj(proj1(proj1(proj1(proj2 Bh))))Al)(N.le_refl _))).
destruct(YfeU h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)as[(Done& (K&H) &_)|(u3&l3&c&S3&M3&Buf3&B3& (K3&H3) &A3&C3&R3&F3)].
{ left;split;[exact Done|];split;[exact(YhcW head h t bs tx msg fence first region tab log buf Seed(proj2 Ord)EndBuf H Rows)|intro Al;exact(YqE h h t ev rec(Gh Al) (proj1(proj1(proj1(proj2 Done))))K)]. }
pose proof(YhcW head h u3 bs tx msg fence first region tab log buf Seed(proj2 Ord)EndBuf H3 Rows)as Rows3.
assert(G3:YdH h ev ->Yie h u3 ev rec)by(intro Al;exact(YqE h h u3 ev rec(Gh Al) (proj1(proj1(proj1(proj2 B3))))K3)).
assert(Fee:Yel(effect_function YtU 2)Yfj=true)by(vm_compute;reflexivity).
assert(Ch:Yel(effect_function YcP 2)Yfj=true/\ keeps_local(strlit "addr")Yfj=true/\keeps_local(strlit "acc")Yfj=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YlA _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ left;split.
2:{ split.
{ exact(band_state_frame head l3 t bs tx msg fence first region tab log buf F3(YhcX Yfj u3 l3 ev rec 2 _ head bs tx msg fence first region tab log buf Seed(proj2 Ord)EndBuf Cc M3 Fr(proj1 LF3)E Lf Rows3)). }
intro Al;apply(Yny h l3 t ev rec(f_equal(@Yx _)F3)).
exact(YHf h u3 l3 ev rec(G3 Al)(YEn Yfj u3 l3 ev rec 2 _ Fee M3 Fr Gap(proj1(G3 Al))E Lf)). }
apply(Ygr h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(YP0 h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Yfj 2 _ Cc M3 B3 E Lf). }
pose proof(YhcX Yfj u3 u4 ev rec 2 _ head bs tx msg fence first region tab log buf Seed(proj2 Ord)EndBuf Cc M3 Fr(proj1 LF3)E Logic.I Rows3)as Rows4.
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
assert(Warm4:YbD u4 msg).
{ pose proof(proj1 Rows)as(hp&_&_&_&_&_&Hi&_&_&_&Mf&Fh&_).
change(w2n hp<=scratchStart)in Hi.
refine(YrU h u4 msg ltac:(pose proof(w2n_lt hp);lia)_ Warm0).
intros x Cell;unfold YA in Cell.
rewrite(proj2(proj2(Yt1 Yfj u3 u4 ev rec 2%nat None Cc M3 Fr(proj1 LF3)E Logic.I))x ltac:(lia)).
exact(proj2(proj2(proj2 H3))x ltac:(lia)). }
pose proof(YhcR u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")head region tab buf M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 Seed KeyGap ltac:(lia)EndBuf Warm4 Base Rows4)as Rows5.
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
split;[exact Rows5|].
split;[|exact(conj A5(conj R5 F3))].
intro Al;refine(YqE h u4 u5 ev rec _(proj1(proj1 I5))ltac:(intros i I;apply High5;lia)).
exact(YHf h u3 u4 ev rec(G3 Al)(YEn Yfj u3 u4 ev rec 2 None Fee M3 Fr Gap(proj1(G3 Al))E Logic.I)).
Qed.
End QcAL.
Module QcAM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr Qag QiP QQH QbI QzK QQ QbF Qir QJ QN QG Qas.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qc9y QcA4 Qc3h Qa9 QrL.
Example expand_catalog_frame:List.Forall YdFA Yi7.
Proof. repeat(apply Forall_cons;[unfold YdFA;split;vm_compute;reflexivity|]);constructor. Qed.
Lemma YhcZ {F}(start x t o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args ls rt rv head region tab buf:let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in panSem.code start=Yi ->reached QG.entry_call start site x ->mapped x ->Ycj o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yad x ev ->Y7 x ->QJ.entry_call x(strlit "extend_memory")args Ydb ls rt ->evaluate(Ydb,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->Yf7 head bs tab ->Yal bs tx ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf t.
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
intros Seed Ord EndBuf Rows.
refine(Y6V head x t bs tx msg fence first region tab log buf Seed(proj2 Ord)EndBuf Dom Be _ Low Rows).
intros key I;destruct(proj1(Forall_forall _ _)expand_catalog_frame key I)as(Closed&Ok).
exact(Yap key YdF4 Closed(Ydb,u) (proj1 M)Ok _ t Body).
Qed.
End QcAM.
Module QcAN.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr QYV QbIB QbT1 QbI4 QtI QL4 Qat QT QU Qoo QiP Qan Qet Qaa QbI Qah QzK QaE QaU QQ Qa9 QbF Qac Qai QJ QaW Qab Qaj Qbl QY QN QbH4 QG QdY Qay Qak Qas Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qc9y QcAL Qc3h Qa9 QcAG QcAM Qno.
Theorem Yhca input ctxt s0 k sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first a b head region tab buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let fb:=Yh guestFn_op_extcodecopy in reached QG.entry_call start main sys ->reached main sys fb h ->lower<=clock(snd(evaluate(main,sys))) ->Yal bs tx ->Yad h ev ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Yf7 head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->YbD h msg ->88<=w2n bs ->band_state head bs tx msg fence first region tab log buf h ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\band_state head bs tx msg fence first region tab log buf t/\(YdH h ev ->Yie h t ev rec) \/YAU fb h ev(strlit "warm_after_charge") /\YAU fb h ev(strlit "ext_code_of") /\ (exists u last aa ak,reached fb h YAw u/\mapped u/\Yad u ev/\Y7 u/\ Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\band_state head bs tx msg fence first region tab log buf u/\(YdH h ev ->Yie h u ev rec) /\ evaluate(YAw,u)=(r,last) /\Yl t=Yl last).
Proof.
intros D start main fb Sys At Time Order Buf Bh Sponge U P Before KeyGap After Seed LogBuf EndBuf W0 Floor Rows Run Good Low.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof Bh as(N&_).
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
destruct(YhcY input ctxt s0 k Yun h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b head region tab buf D Root Buf Bh U P Before After Seed LogBuf EndBuf W0 Floor Order KeyGap Rows Run Good Low)as[Done|(Warm&x&last&a1&b1&S&M&Bf&Ba&Bx&RowsX&Gx&Addr&Rx&F)].
{ left;exact Done. }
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
pose proof(YhcZ start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv head region tab buf C Hit M Bx Bf Ba Ent Eval Seed Order EndBuf RowsX)as RowsY.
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
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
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
pose proof(reached_trans _ _ _ _ _ _ At In)as CodeSite.
pose proof(YaP _ _ _ _ CodeSite)as Ct;rewrite Body in Ct.
pose proof(YhcO input ctxt s0 k sys en z v lower head region tab buf bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w D Sys CodeSite U P(N.le_trans _ _ _ Time Ct)Sponge KeyGap After Seed LogBuf EndBuf(band_state_frame head y en bs tx msg fence first region tab log buf Frame RowsY)RM CodeCache Idx Order Kaddr Hi Fit Body)as RowsZ.
destruct(YfeQ input ctxt s0 k sys en z(ev+n2w 240)%w v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 D Sys(reached_trans _ _ _ _ _ _ At In)U P Time Sponge Order Arena5 Ben Kaddr Hi Fit Body)as(Az&Keep&aa&ak&Bz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
pose proof Ben as(_&_& ((_&_&_&Stack) &_) &Ix&_).
destruct(YfcY input ctxt s0 k sys en en z(ev+n2w 240)%w v ev lower bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ At In) (reached_root _ _)U P Time Sponge Ix Order Kaddr(or_introl(conj Hi Fit))Stack Fr Body)as(Cells&_).
right;split;[exact Warm|split].
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(Yh guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;exact(Cells i ltac:(intuition lia)). }
assert(Gu:YdH h ev ->Yie h u ev rec).
{ intro Al.
set(dx:=set_locals ls0(dec_clock x))in*.
assert(Inside:reached QG.entry_call start Ydb dx).
{ eapply reached_child;[exact Hit|econstructor;exact Ent]. }
destruct(Ysz start dx C Inside)as(amount&Arg&Small).
pose proof(Y1E start h ev rec Ms Fr Gap dx y amount rv Inside M(Gx Al) (proj1(proj1(proj1(proj2 Bx))))Bf Ba Arg Small Eval)as Gy.
pose proof(Yny h y u5 ev rec(f_equal(@Yx _)Frame)Gy)as G5.
refine(YqE h u5 u ev rec G5(proj1(proj1(proj1(proj2 Bz))))_).
intros i I;exact(Cells i ltac:(lia)). }
exists u,fin,aa,ak;split;[exact Next|split;[exact(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)Next)|]].
split;[exact(Keep Buf5)|split;[exact Az|split;[exact(Ygr h z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl Bz)|exact(conj(band_state_frame head z u bs tx msg fence first region tab log buf eq_refl RowsZ)(conj Gu(conj Tail(eq_trans F Ft))))]]].
Qed.
End QcAN.
Module QcAO.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QeR Qjr QbI5 QYV Q8K QqN QbDR QfK QT QmF QbIC QbI QaU Qbm QkD QQ QbF Qfd Qac Qcp Qaq QJ QbD Qaj QN QkG QdY Qak.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qc9y QcAL Qc3h Qa9 QbWS.
Lemma Yhcb {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt r head region tab buf:Yf7 head bs tab ->Yal bs tx ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf x ->panSem.code x=Yi ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yad x ev ->copy_span x ev args ->QJ.entry_call x(strlit "buffer_read")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b z/\Yad z ev/\band_state head bs tx msg fence first region tab log buf z.
Proof.
intros Seed Ord EndBuf Rows Cy(N&J&LF&LH)Buf Span En Body Flow.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(Yk2 _(YkB 6)(Yh guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(YfNG x z args p ls rt rv ev rec bs pl rows n bo arr tx log builder msg fence first a b Cy Fr En Span LF Buf Body)as(Lz&Bz).
destruct(YfNZ x z args p ls rt rv ev Cy En Span Buf Body)as(G&W).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
destruct(Buf)as(fp&Fp&Base&Len&Cap).
destruct(Yfo x ev rec(proj1(proj1 J)))as(sp&Top&_&Bound).
destruct(proj1 LF)as(_&_&_&base&ht&cap&fp0&top&_&_&_&_&_&_&_&T&Fp0&_&Le&_).
rewrite T in Top;injection Top as<-;rewrite Fp0 in Fp;injection Fp as<-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
split.
2:{ split;[exact Bz|].
exact(YhcW head x z bs tx msg fence first region tab log buf Seed(proj2 Ord)EndBuf(conj G(conj D(conj B Low)))Rows). }
split;[exact N|split;[exact(Yfeu x z h root stack ev rec tail l bs tx msg fence first N J G D B Low High)|split;[exact Lz|]]].
apply(YUa x z bs pl rows n bo arr tx log builder msg fence first LH);[intros;rewrite G;reflexivity|exact D|exact B|exact Low].
Qed.
Lemma Yhcc {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b r head region tab buf:Yf7 head bs tab ->Yal bs tx ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf x ->mapped x ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yad x ev -> (forall site args u,reached copy_guard x site u ->YN site(strlit "buffer_read")args ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u ->Yad u ev ->copy_span u ev args) ->evaluate(YAw,x)=(r,z) ->Yah r ->Ya6 z ev rec/\band_state head bs tx msg fence first region tab log buf z.
Proof.
intros Seed Ord EndBuf Rows M B Buf Span Run Good.
assert(Lf:YaZ r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=fun u:state 64 F=>Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\Yad u ev/\band_state head bs tx msg fence first region tab log buf u).
assert(Move:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t E D H(I&Fp&G);exact(conj(Y6U h s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b E D H I)(conj(Yed s t ev E Fp)(YhcW head s t bs tx msg fence first region tab log buf Seed(proj2 Ord)EndBuf(conj(f_equal snd E)(conj D(conj H(fun a _=>f_equal(fun m=>m a)(f_equal fst E:memory t=memory s)))))G))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:Yel Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->YN site f args ->YcQ copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I&Fp&K)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
destruct(Yhcb u y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt o head region tab buf Seed Ord EndBuf K(proj1(path_mapped _ _ _ _ M At))I Fp(Span site args u At Here I Fp)Entry Body Flow)as(By&Fy&Cells).
exact(conj By(conj Fy Cells)). }
pose proof(Yu9 copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
destruct(YlA _ x x z copy_guard copy_pc r(reached_root _ _)Run)as[(o&E& ->)|(y&E&S&R)].
- destruct(Guard _ _(reached_root _ _)(conj B(conj Buf Rows))E Lf)as(I&_&K);exact(conj(proj1(proj1(proj2(proj2 I))))K).
- destruct(Guard _ _(reached_root _ _)(conj B(conj Buf Rows))E Logic.I)as(I&_&K).
destruct(YaM _ _ _(proj1 B))as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ M S)as My.
pose proof(proj1(proj1(proj2(proj2 I))))as St.
assert(CheckPC:Yel(effect_function YcP 3)copy_pc=true)by(vm_compute;reflexivity).
split.
+exact(proj1(proj1(proj2(proj2(YP0 h y z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_pc 3 r CheckPC My I R Lf))))).
+exact(YhcX copy_pc y z ev rec 3 r head bs tx msg fence first region tab log buf Seed(proj2 Ord)EndBuf CheckPC My Fr St R Lf K).
Qed.
End QcAO.
Module QcAP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qjr QbT6 QbT7 Q8K QbWS QbNG QFt QT QkL Qan Qvk QaF QaG QbI Qah Qql QaE QaU QsP QdI QdN QQ Qa9 QbF Qbd Qe8 Qac Qai Qcp Qaq QJ QaW Qab Qaj QY QN QG QdY Qay.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Local Opaque dispatcher.
Import Qc9y QcA4 Qc3h Qa9 QcAN QcAO Qno QbWT QbNG.
Theorem Yhcd input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b head region tab buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in Yem h ->Yad h ev ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_extcodecopy)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Yf7 head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->YbD h msg ->88<=w2n bs ->band_state head bs tx msg fence first region tab log buf h ->evaluate(Yh guestFn_op_extcodecopy,h)=(r,y) ->Yah r ->Ya6 y ev rec/\band_state head bs tx msg fence first region tab log buf y.
Proof.
intros D start main Ready Bh Sys Site U V Time Floor Order Live Before KeyGap After Seed LogBuf EndBuf W0 FloorBs Rows Run Good.
pose proof Live as(N&J&_).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
assert(Ty:lower<=clock y).
{ pose proof(YaP _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
destruct(Yhca input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b head region tab buf D Sys Site Time Order Bh Live Floor U V Before KeyGap After Seed LogBuf EndBuf W0 FloorBs Rows Run Good Ty)as[(Done&Saved&K)|(Warm&Code&u&last&aa&ak&Su&Mu&Bu&Au&Iu&Cu&G&Tail&Frame)].
- exact(conj(proj1(proj1(proj2(proj2 Done))))Saved).
- assert(Span:forall site args v,reached copy_guard u site v ->YN site(strlit "buffer_read")args ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak v ->Yad v ev ->copy_span v ev args).
{ intros site args v Here AtCall _ Bv.
exact(Y9l h ev rec Ms Fr Gap(proj1(proj1 J))Bh Ready h eq_refl(YgDS h ev(proj1 Ms)Warm Code)u Su site args v Here AtCall Bv). }
destruct(Yhcc u last h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak r head region tab buf Seed Order EndBuf Cu Mu Iu Bu Span Tail Good)as(St&Cl).
exact(conj(YiC last y ev rec(f_equal(@Yx _)Frame)St)(band_state_frame head last y bs tx msg fence first region tab log buf Frame Cl)).
Qed.
Theorem Yhce input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items head region tab buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in Yem s ->Yad s ev ->reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->nested_frames root stack((ev,rec)::tail) ->scratchStart<=w2n rec ->rj_inv s ev rec tail l bs tx msg fence first s ->YeT s bs pl rows n bo arr tx log builder msg fence first ->Ydg s bs pl rows n bo arr tx log builder msg fence first ev a b ->eval s Yar=Some(ValWord(n2w 60)) ->evaluate(Yz,s)=(None,t) ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Yf7 head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->YbD s msg ->88<=w2n bs ->YbK s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->band_state head bs tx msg fence first region tab log buf s ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main Ready Buf Sys At U V Time Floor Order N Lo J Ix L Fetch Call Before KeyGap After Seed LogBuf EndBuf W0 FloorBs Cells Rows.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
set(Q:=band_state head bs tx msg fence first region tab log buf).
assert(Keep:forall x y,YU6 x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y[F|(_&Dom&ByteEq&Keys&_)]Words Start.
- exact(band_state_frame head x y bs tx msg fence first region tab log buf F Start).
- exact(Y6V head x y bs tx msg fence first region tab log buf Seed(proj2 Order)EndBuf Dom ByteEq Keys Words Start). }
refine(proj1(proj2(Yfuv Q Keep main sys s t ev rec 60 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ltac:(cbn;auto 8)At Fetch Ms Fr Gap Lo Before After _ Call))).
intros h y r Site Eq Run Good.
pose proof(YkF s h ev rec bs pl rows n bo arr tx log builder msg fence first Eq(conj St Ix))as(_&Ih).
pose proof(Yhw s h ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq(conj St L))as LF.
pose proof(band_state_frame head s h bs tx msg fence first region tab log buf Eq Rows)as Ch0.
change(reached main sys(Yh guestFn_op_extcodecopy)h)in Site.
change(evaluate(Yh guestFn_op_extcodecopy,h)=(r,y))in Run.
destruct(YjV s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X&R&_).
pose proof(Yed s h ev(f_equal(@Yx _)Eq)Buf)as Bh.
assert(Rh:Yem h).
{ intros child A;change(Yzc(memory(Yl h))child=true);rewrite Eq.
apply Ready;change(YE(Yl s)child);rewrite<-Eq;exact A. }
assert(Wh:YbD h msg)by(change(YbD(Yl h)msg);rewrite Eq;exact W0).
destruct(YgKe input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items D Rh Bh Sys Site U V Time Floor Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Before KeyGap After(YcW s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Cells)Run Good)as(Stack&Ry);refine(conj Ry(conj _ Stack)).
destruct(Yhcd input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b head region tab buf D Rh Bh Sys Site U V Time Floor Order(conj N(conj(conj X(conj R(fun a _=>eq_refl)))(conj LF Ih)))Before KeyGap After Seed LogBuf EndBuf Wh FloorBs Ch0 Run Good)as(_&By);exact By.
Qed.
End QcAP.
Module QcAQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qbkl QblH QbiY Qbbt QeD Qy7 QbRx Qnf QbiF QbiL Qbfw Qbie Qbis Qbig Qbip Qbik Qbbp Qbii QC8 QbWV QbmA QcM Qat QT Qgi Qan QaF FrameIterationWork QaG QyX QaE Qn2 QfJ QsP Qbd Qai QJ Qab QY QN QG Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Import Parameters SourceSemantics.
Import QcAE Qc9y Qc3h Qay QaJ.
Import ListNotations.
Import QcAP Qno.
Theorem Yhcf input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in Yem s ->reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YD bs)+64<=w2n log ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->eval s Yar=Some(ValWord(n2w 60)) ->evaluate(Yz,s)=(None,t) ->Yf7 head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->YbD s msg ->88<=w2n bs ->band_state head bs tx msg fence first region tab log buf s ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder Ready Root Site U P Time Floor Before After KeyGap(((B&Xs) &Chain) &_) (Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf) (ws&item&items&Work&_&Placed&Loc&Prefix&_&Rows)Fetch Call.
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
intros Seed LogBuf EndBuf W0 FloorBs.
exact(Yhce input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak first(n2w 0)address lo items head region tab buf D Ready Buf Root Site U P Time Floor Order N Lo J Ix L Fetch Call Before KeyGap After Seed LogBuf EndBuf W0 FloorBs Rows).
Qed.
Theorem Yhcg input ctxt s0 k sys lower(x t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:let s:=dec_clock x in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->YbD x msg ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbX start x ->Yfh bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->Yli x ->88<=w2n bs ->Yf7 head bs tab ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->YhcK[60;49;63;59;71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf ->YhcK[49;63;59;71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf.
Proof.
intros s D start main Sys At U P Time Floor Warm Before After Layout Sep Bank Live Fuel Base Seed KeyGap LogBuf EndBuf(Fin&Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
destruct(classic(w2n op=60))as[Kind|Ne].
2:{ refine(Disp pc u op Site Fetch Cheap Arith Writers _ Call End Ia).
intros[E|Bad];[apply Ne;auto|exact(Other Bad)]. }
unfold w2w in Fetch;rewrite Kind in Fetch.
assert(Eq:Yl en=Yl x)by reflexivity.
pose proof(Yay _ _ _ _ Site)as Clock.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(Yhcf input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab D(proj1(Yry x en Fuel Eq))Sys(reached_trans _ _ _ _ _ _ At Site)U P Time Floor Before After KeyGap(YAR start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq(YtZ start x en Eq Le Bank)Sep) (YpD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live) (YjF start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)Fetch Call Seed LogBuf EndBuf _ Base Ia).
change(YbD(Yl en)msg);rewrite Eq;exact Warm.
Qed.
End QcAQ.
Module QcAR.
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
Import Qzw Qb9g Qat QT Qan Qvk QaE QcR Qai Q6B QJ QN Qar QG Qb9f QasI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qc9y Qc9z Qc3h QbhD Qbk QbA Qaa Qay QaT QZ Qau.
Theorem Yhch input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo L nib lower ret outer region:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbK x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in let X:=Yf3A s bs pl rows n bo arr tx log builder msg fence first L in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ycs s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->w2n nib+64<=w2n pl ->YFF s X ->evaluate(Ycs,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yf7 head bs outer ->w2n(YD bs)+64<=w2n log ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region outer log buf s ->band_state head bs tx msg fence first region outer log buf t.
Proof.
intros Decl start builder G R X Sys At U Pair Gs Rs PL BL After O BA DirLow Sponge Nib Bound Cache Run Time Init Gap EndBuf(Own&Old).
pose proof Rs as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
pose proof RM as(hp&old&fresh&warm&H&Al&Limit&BT&TF&FM&MF&FH&_).
assert(LowPl:sourceBase<=w2n pl)by(change(2701132496<=w2n pl)in Sponge;unfold sourceBase;lia).
assert(Low:sourceBase<=w2n hp)by lia.
split;[exact(YglE input ctxt s0 k sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo L nib lower ret Decl Sys At U Pair Gs Rs PL BL After O BA DirLow Sponge Nib Bound Cache Run Time _ Own)|].
assert(Pl88:88<=w2n pl)by(unfold sourceBase in LowPl;lia).
assert(J:24<=YP)by reflexivity|| (vm_compute;discriminate).
assert(W:forall b len a,X b len ->YA b len a ->88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->w2n pl<=w2n a ->memory t a=memory s a).
{ intros b len a Part C B Sz Max Lw.
apply(Yf39 input ctxt s0 k sys s t ret nib hp a lower X Decl Sys At U Pair H Limit Nib ltac:(lia)ltac:(lia));[exists b,len;auto|exact Cache|exact Run|exact Time]. }
pose proof RM as(h&os&fs&ws&Lay).
destruct(YyG head s bs outer log buf Init Old)as(Slot&_&Bt&Tk).
intros a Wd;rewrite<-(Old a Wd).
destruct Wd as[Inside|[-> | -> ]].
- apply(W log(w2n fence-w2n log)a);[right;left;auto|unfold YA;lia|lia|lia|lia|lia].
- apply(W bs 80(bs+n2w 32)%w);[left;left;auto| |lia|lia|lia|];unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- pose proof Lay as(_&_&_&_&_&_&_&_&_&_&Block&_).
destruct(List.Forall2_app_inv_l _ _ Block)as(pre&tail&Pre&Last&Eold).
destruct(Ybo s bs block_rows pre(Build_record_table 32 20 24 32)Pre ltac:(right;right;right;left;reflexivity))as(l&q&u&Eq& ((_&Q) &_)).
change(Yj s bs 32=Word(Yq q))in Q.
assert(Addr:Yq q=outer)by congruence.
apply(W outer 88(outer+n2w 56)%w).
+left;right;right;right;right;exists q;split.
*exists h,os,fs,ws;split;[exact Lay|split;[exact Ext|]].
apply in_or_app;right;apply in_or_app;left;apply in_or_app;left;rewrite Eold;apply in_or_app;left;rewrite Eq;apply in_elt.
*left;auto.
+unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
+lia.
+lia.
+lia.
+rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QcAR.
Module QcAS.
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
Import Qez QaC QhH QbNI QbNJ Qzw Qb3 Qt4 QbO0 Qat QZ QT QU Qqa Qvk QaE QQ Qa9 Qab QN Qau Qay QKm QaT Qae QbA Qa0 QcI QbhK QbhQ.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QcA0 Qc9z Qc9x Qc3h Qc9w Qc9y Qg2 Qar Qaa QbhB.
Theorem Yhci {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L key result outer region:let builder:=BuilderKeyBuffer buf in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp in let R:=fun x=>YbK x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in mapped s ->w2n log+YP<=w2n tx ->Yg6 s bs key ->G s ->R s ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return result),t) ->Yf7 head bs outer ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->band_state head bs tx msg fence first region outer log buf s ->band_state head bs tx msg fence first region outer log buf t.
Proof.
intros builder G R M After Ready Before Rows K Run Init Gap EndBuf(Rx&Old).
set(X:=band_owns region bs buf)in*.
split.
{ exact(Yglp head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L key result M After Ready Before Rows K Run X Rx). }
assert(Seed:Yf7 s bs outer)by exact(YyG head s bs outer log buf Init Old).
intros x A0;rewrite<-(Old x A0).
pose proof Rows as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun b len=>base b len \/X b len).
pose proof(YiM s bs tx msg fence first base X RM Rx)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
pose proof Tables as(hp&os&fs&ws&H&A&Lim&_&_&_&_&_&Bsg&_).
destruct(YglN s bs key hp H A Ready)as(tab&Slot&Target).
destruct(YpK s t bs tab result(proj1 M)Bsg Slot Run)as(en&fin&ret&addr&Entry&Exit&Input&T&Key&V&Body).
unfold Ya in K,Input;rewrite K in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en bs 72=Word tab)by(change(Yj(Yl en)bs 72=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h&r&P&Rq&Row&Q);exists h,r;split.
- change(Yn(Yl en)h);now rewrite Entry.
- exact(conj Rq(conj(YiF s en h r Entry Row)Q)). }
assert(Band:O(YD bs)(Ydk(YD bs)(YCH buf)))by(right;right;split;reflexivity).
assert(Se:Yf7 en bs outer)by(change(Yf7(Yl en)bs outer);rewrite Entry;exact Seed).
destruct(Yhbo en fin bs tx msg fence first tab key(n2w 1)ret outer O BsR TxR MsgR Me(YvA s en bs tx msg fence first O Entry Tables) (or_introl SlotE) (Yfv6 en O tab key TargetE)T Key V Body Se)as(Keep&Root).
destruct Seed as(_&_&Bt&Tk).
rewrite(f_equal(@memory 64 _)Exit:memory t=memory fin),<-(f_equal(@memory 64 _)Entry:memory en=memory s).
destruct A0 as[In|[-> | -> ]].
- apply(Keep _ _ x Band);unfold YA,Ydk;rewrite Yhbg by lia;lia.
- apply(Keep _ _ _ BsR);unfold YA;rewrite Yo by(pose proof(w2n_lt outer);lia);lia.
- exact Root.
Qed.
Theorem Yhcj {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L outer region:let builder:=BuilderKeyBuffer buf in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp in let R:=fun x=>YbK x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in mapped s ->w2n log+YP<=w2n tx ->Yal bs tx ->G s ->R s ->Ya s(strlit "k")(YD bs) ->evaluate(Yd5 24 "k",s)=(None,t) ->Yf7 head bs outer ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->band_state head bs tx msg fence first region outer log buf s ->band_state head bs tx msg fence first region outer log buf t.
Proof.
intros builder G R M After Order Before Rows K Run Init Gap EndBuf(Rx&Old).
set(X:=band_owns region bs buf)in*.
split.
{ exact(YglC head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L M After Order Before Rows K Run X Rx). }
assert(Seed:Yf7 s bs outer)by exact(YyG head s bs outer log buf Init Old).
intros x A0;rewrite<-(Old x A0).
pose proof Rows as(_& (_&_&_&_&_&RM&_&Ext&_) &_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun b len=>base b len \/X b len).
pose proof(YiM s bs tx msg fence first base X RM Rx)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
pose proof Tables as(hp&os&fs&ws&H&A&Lim&_&_&_&_&_&_&Tsg&_&Tx&_).
destruct(Ybo s tx _ _ spec Tx Member)as(pre&item&post&Parts& (Slot&_)).
set(tab:=Yq item).
set(key:=YD bs).
destruct(YlX s t 24 "k" tx tab key(proj1 M)Tsg Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en tx 24=Word tab)by(change(Yj(Yl en)tx 24=Word tab);rewrite Entry;exact(proj2 Slot)).
pose proof(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp s en Entry Before)as Pre.
assert(Mark:YfvA en bs tx tab)by(right;exists spec;split;[exact Member|split;[cbn;tauto|exact SlotE]]).
pose proof(active_key_region bs pl rows n bo arr tx log builder)as Reg.
assert(Q:Yfv5 en O tab key).
{ exact(YfwV head en bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp tab O Pre SlotE(or_introl(or_introl Reg))Order). }
assert(Band:O(YD bs)(Ydk(YD bs)(YCH buf)))by(right;right;split;reflexivity).
assert(Se:Yf7 en bs outer)by(change(Yf7(Yl en)bs outer);rewrite Entry;exact Seed).
destruct(Yhbo en fin bs tx msg fence first tab key(n2w 1)ret outer O BsR TxR MsgR Me(YvA s en bs tx msg fence first O Entry Tables)Mark Q T Key V Body Se)as(Keep&Root).
destruct Seed as(_&_&Bt&Tk).
rewrite(f_equal(@memory 64 _)Exit:memory t=memory fin),<-(f_equal(@memory 64 _)Entry:memory en=memory s).
destruct A0 as[In|[-> | -> ]].
- apply(Keep _ _ x Band);unfold YA,Ydk;rewrite Yhbg by lia;lia.
- apply(Keep _ _ _ BsR);unfold YA;rewrite Yo by(pose proof(w2n_lt outer);lia);lia.
- exact Root.
Qed.
End QcAS.
Module QcAT.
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
Import QbhA QbNu QFe Qjn QbNQ QbNP Qzw Qb3 Qt4 QFt QbO1 QbNi QbO0 QbFO QbFM Qat QT QEa QU Qbc Qd8 FirstDirectRows Qww Qan Qvk Qhq QaE QQ Qa9 Qab QN SiteTracker Qay Qbx QHD Qaz.
Import QbhK.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QcAS Qc9y Qc3h Qaa.
Theorem Yhck {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws cache kb outer region:let builder:=BuilderKeyBuffer buf in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbK x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in w2n YG<=w2n pl ->mapped c ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YbQ c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yg6 c bs addr ->G c ->R c ->evaluate(YfU,c)=(Some(panSem.Return v),t) ->Yf7 head bs outer ->w2n log<=w2n buf ->band_state head bs tx msg fence first region outer log buf c ->exists mid last,lreach YfU c YCw mid/\ evaluate(YCw,mid)=(Some(panSem.Return v),last) /\Yl t=Yl last/\ band_state head bs tx msg fence first region outer log buf mid/\ Ya mid(strlit "addr")addr/\Yg6 mid bs addr/\YbQ mid ws cache kb bs pl rows n bo arr tx log builder msg fence first/\G mid/\R mid.
Proof.
intros builder G R Sponge M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run Init Bound(Own&Old).
pose proof(proj1 M)as C.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
cbn[YfU Yh guestFn_get_storage body]in Run.
destruct(Yxj YfU c c t _ _ _ _ _ v(lr0 _ _)Run)as(b&ls&rt&val&z1&last&En&Run1&L&Tail& ->).
pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _ C En YB3)as ->.
set(c1:=set_locals ls(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YD bs)))by exact Sk.
assert(Fit:w2n(YD bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YFw c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(YjL c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
set(x1:=set_var(strlit "k")(ValWord(YD bs))(set_locals(locals c)z1))in*.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid&Mark&End).
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- assert(Mx:mapped x1)by exact(YI _ _ _ _ Run1 M).
pose proof(YkG bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
assert(Pre:Ycc c x1 bs tx msg fence first).
{ pose proof Rc0 as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
refine(YJB c x1(n2w 88)bs pl rows n bo arr tx log builder msg fence first Rc0(N.le_refl 88)_ Order G1 D1 B1(fun a _ _ W=>U1 a W)).
change(w2n(n2w 88:word 64))with 88;change(2701132496<=w2n pl)in Sponge;lia. }
assert(I:band_state head bs tx msg fence first region outer log buf x1).
{ split;[exact(Pre _ Own)|].
intros a W;change(memory z1 a=memory head a).
rewrite(U1 a);[exact(Old a W)|].
destruct Init as(_&_&Bt&Tk).
destruct W as[In|[-> | -> ]];try rewrite Yo by(pose proof(w2n_lt tx);lia);lia. }
assert(Gx:G x1).
{ apply(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 x1 eq_refl).
exact(YZD head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)PL BL Gap ltac:(lia)O BA Low G1 D1 B1 U1). }
refine(Yhcj head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items outer region Mx After Order Gx _(YaT _ _ _)Mark Init Gap Bound I).
apply(YcW z1 x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(YDR c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1(YcW c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)).
- split.
+destruct(YbM _ _ x1 mid None Mark Logic.I)as(vs&p2&ls2&rt2&v2&u2&_&_&_&_& ->).
change(Ya x1(strlit "addr")addr);apply Yat;[discriminate|exact Addr].
+split.
{ pose proof(YkG bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof(Yhd c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YHs c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(YglR c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1(Yii c c1 bs addr eq_refl Key))as Kz.
exact(YglT x1 mid bs pl rows n bo arr tx log builder msg fence first addr(YD bs) (Yhd z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl) (Yii z1 x1 bs addr eq_refl Kz) (YI _ _ _ _ Run1 M) (YaT _ _ _)Mark). }
assert(Mx:mapped x1)by exact(YI _ _ _ _ Run1 M).
assert(Gx:G x1).
{ apply(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 x1 eq_refl).
exact(YZD head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)PL BL Gap ltac:(lia)O BA Low G1 D1 B1 U1). }
split.
*pose proof(Y4W c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first(YcT c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache)Order G1 D1 B1 U1)as Cz.
exact(YfwZ head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ws cache kb Gx(YcT z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz)Order Mx(YaT _ _ _)Mark).
*refine(YfwX head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items Mx After Order Gx _(YaT _ _ _)Mark).
apply(YcW z1 x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(YDR c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1(YcW c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)).
Qed.
End QcAT.
Module QcAU.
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
Import QFe Qjn Qzw Qt4 QFt QbNy QbFO QbO6 Qat QT QU Qan Qvk QaE Qm0 QQ Qa9 Qac Qai Q6B Qgq QJ Qb0 Qab QY QN SiteTracker QG Qay QbOB Qbx Qd2.
Import QbhK QbhQ QbhL.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QcAR QcAT QcAS Qc9y Qc3h.
Theorem Yhcl input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb outer region:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbK x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys YfU c ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->Ya5 start ws ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->Yg6 c bs addr ->YbQ c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yhe bs pl bo tx log msg fence items item ->G c ->R c ->evaluate(YfU,c)=(Some(panSem.Return v),t) ->lower<=clock t ->Yf7 head bs outer ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region outer log buf c ->band_state head bs tx msg fence first region outer log buf t.
Proof.
intros D start main builder G R Map Sys At U P Sponge NOrder Work Addr Sk Order PL Gap After O BA Low Key Cache Sep Gc Rc Run Time Init Bound EndBuf Live.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall x y,Yl y=Yl x ->G x/\R x ->G y/\R y).
{ intros x y Eq(Gx&Rx);split.
- exact(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(YcW x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(Yhck head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb outer region Sponge M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run Init Bound Live)as(mid&last&L&End&Close&Prefix&A&Km&Cm&Gm&Rm).
refine(band_state_frame head last t bs tx msg fence first region outer log buf Close _).
pose proof(Yaa _ _ _ _ L)as Reached.
destruct(YfxV YfU c mid last addr v Reached(proj1(path_mapped _ _ _ _ M Reached))A End)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- exact(band_state_frame head mid last bs tx msg fence first region outer log buf Frame Prefix).
- destruct(Move mid mark Entry(conj Gm Rm))as(Gk&Rk).
pose proof(Yglo head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value(path_mapped _ _ _ _ M AtMark)After(Yii mid mark bs addr Entry Km)Gk Rk K Write)as(Slab&W).
destruct(Move marked before Next W)as(Gb&Rb).
pose proof(Yhci head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value outer region(path_mapped _ _ _ _ M AtMark)After(Yii mid mark bs addr Entry Km)Gk Rk K Write Init Gap Bound(band_state_frame head mid mark bs tx msg fence first region outer log buf Entry Prefix))as Updated.
refine(band_state_frame head done_ last bs tx msg fence first region outer log buf Exit _).
pose proof(Y4b mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value(YcT mid mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cm) (Yii mid mark bs addr Entry Km) (path_mapped _ _ _ _ M AtMark)K Write)as Ck.
pose proof(YcT marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
assert(Cut:clock(snd(evaluate(YfU,c)))<=clock(snd(evaluate(Ycs,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(YFb _ _ _ _ H)]. }
rewrite Run,Read in Cut.
pose proof(reached_trans _ _ _ _ _ _ At AtWitness)as Visit.
pose proof(proj1 Cb)as(hp&Ptr&_&Limit&_&Ready).
pose proof Work as Proj.
destruct Proj as(_&_&_&nib&Nib&_).
pose proof(Yj3 input ctxt s0 k sys Ycs before D Sys Visit)as Eq.
change(clock t<=clock done_)in Cut.
assert(Timed:lower<=clock done_)by lia.
refine(Yhch input ctxt s0 k sys head before done_ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items nib lower v outer region D Sys Visit U P Gb Rb PL _ After O BA Low Sponge(eq_trans Eq Nib) (NOrder nib Nib)_ Read Timed Init Gap EndBuf(band_state_frame head marked before bs tx msg fence first region outer log buf Next Updated)).
+destruct Order;lia.
+apply(YDJ input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready(YfwS before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact Timed.
Qed.
End QcAU.
Module QcAV.
Import QcR QdV Qau Qb9g.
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
Import QFe Qjn Qzw Qt4 QbNx QFt QbNy Qih Qat QZ QT Qan Qvk Qao QaE QdI QQ Qa9 Qac Qai Qaq QJ Qb0 QY QN SiteTracker QG Qay Qbx Qd2 Qad.
Import QbZn QU QbhK QbhP QbhR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qc9y QcAU Qc3h.
Theorem Yhcm input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v outer region:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbK s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sload)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->Ya5 start ws ->Ydg h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) -> (Yr2 ev cm kb \/ (w2n cm+40<=scratchStart/\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Yg6 h bs target ->YbQ h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhe bs pl bo tx log msg fence items cache ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->Yau(YKd pl)cache ->G h ->R h ->lreach(Yh guestFn_op_sload)h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->Yf7 head bs outer ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region outer log buf x ->band_state head bs tx msg fence first region outer log buf t/\G t/\R t.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Slot Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh At Here En Run Time Init LBuf EndBuf Live.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(Yglk head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache At Here)as(Gx&Rx&Cx&Keys&Shape&Slab).
subst site.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
assert(T:Ya x(strlit "target")target).
{ destruct Slot as[Safe|(Top&Away)].
- exact(YgT0 h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At).
- exact(YfwQ h x ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell At). }
destruct(YfwR x target args p ls rt(Yda _ _ _ _(proj1 M)At)T Here En)as(-> &Addr).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeS _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
split.
exact(Yhcl input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws cache kb outer region D Map Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low(Yii x c bs target eq_refl(Keys target Key)) (YcT x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx) (YcW x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run Time Init LBuf EndBuf(band_state_frame head x c bs tx msg fence first region outer log buf eq_refl Live)).
exact(Yglt input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low(Yii x c bs target eq_refl(Keys target Key)) (YcT x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep HeadNib InputGap(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx) (YcW x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run Time).
Qed.
End QcAV.
Module QcAW.
Import QCA.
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
Import QbNQ QbNP Qzw Qt4 Qat QDO Qi5 Qb1 QZ QT QEa Qxm Qd8 FirstDirectRows Qww QEI Qvk Qao QaE QIv QQ Qa9 Qha Qax QaB Qab Qbv QjQ QaL QN Qau Qay Qbx QHD QaT Qa7 Qaz.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
  Import QcAH Qc9y QbhG QbYR Qc3h Qaa.
Lemma Yhcn {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ev fl a b prior kbuf address lo items v outer region:let builder:=BuilderKeyBuffer buf in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbK x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in 216<=w2n bs ->mapped c ->YH ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yfp c fl ev a b ->Ybi c ev msg ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->G c ->R c ->evaluate(Yh guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->Yf7 head bs outer ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region outer log buf c ->band_state head bs tx msg fence first region outer log buf t.
Proof.
intros builder G R Floor M Fr Ev Sk Car Links Order PL Gap After O BA Low Gc Rc Run Init Bound EndBuf(Own&Old).
split;[exact(YglI head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ev fl a b prior kbuf address lo items v Floor M Fr Ev Sk Car Links Order PL Gap After O BA Low Gc Rc Run _ Own)|].
pose proof(proj1 M)as C.
pose proof Car as(_&_&_&Wb0&_).
pose proof(YkG bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rx.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
cbn[Yh guestFn_warm_storage_key body]in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs1&b1&ls1&rt1&v1&z1&u1&_&L1&Run1&Tail& ->).
assert(Cc:code c=Yi)by exact C.
unfold lookup_code in L1;lazymatch type of L1 with context[code ?st]=>assert(Cst:code st=Yi)by exact C;rewrite Cst,YB3 in L1 end;destruct(_&&_)%bool in L1;[injection L1 as<- <- <-|discriminate L1].
set(c1:=set_locals(FEMPTY|++list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs1))(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YD bs)))by exact Sk.
assert(Fit:w2n(YD bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YFw c1 z1 _ v1 C Sk1 Fit Run1)as ->.
destruct(YjL c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
assert(C1:code z1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
pose proof(Yhd c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YHs c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
destruct(YdBG c1 z1 bs pl rows n bo arr tx log builder msg fence first ev fl a b Rc1(YiU c c1 fl ev a b eq_refl Car)Links Fr Order D1 B1 U1)as(Car1&Lz1).
set(x1:=set_var(strlit "k")(ValWord(YD bs))(set_locals(locals c)z1))in Tail.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(m&Em&Er).
destruct(YbM _ _ x1 m None Em Logic.I)as(vs2&p2&ls2&rt2&v2&u2&A2&Lk2&Run2&_& ->).
assert(Cx1:code x1=Yi)by exact C1.
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite G1;exact Ev).
assert(Kl:FLOOKUP(locals x1)(strlit "k")=Some(ValWord(YD bs)))by(unfold x1;lk;reflexivity).
destruct(YeWW x1 ev(YD bs)vs2 p2 ls2 rt2 Cx1 Ev1 Kl A2 Lk2)as(tab& -> &Slot&T&K&V).
set(e:=set_locals ls2(dec_clock x1))in*.
pose proof Car1 as(_&Pb1&_).
assert(Tb:Yq b=tab)by(rewrite Pb1;unfold Y8;change(memory z1)with(memory x1);unfold Yj in Slot;rewrite Slot;reflexivity).
assert(Field:Yj e(owner_record warm_fields bs tx msg)(record_offset(Build_record_table 160 52 56 4))=Word(Yq b)).
{ unfold Yj in*;cbn[owner_record record_offset];rewrite Tb;exact(Y8O x1 _ _ tab Slot(proj2 Lz1)). }
assert(Re:Yam e bs pl rows n bo arr tx log builder msg fence first)by exact(Yhd z1 e _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl).
pose proof Re as(hp&old&fresh&warm&Layout).
pose proof Layout as(Hp&Al&Lim&_&_&_&_&_&_&_&_&_&Wm&Gr&_&Bounds).
destruct(YVR e hp fl ev msg old fresh warm a b _ Wm Gr(YiU z1 e fl ev a b eq_refl Car1)Lz1)as(Warm&_&Tb2).
assert(Me:mapped e)by(split;[exact Cx1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]).
assert(Ge:G e).
{ apply(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 e eq_refl).
exact(YZD head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)PL BL Gap ltac:(lia)O BA Low G1 D1 B1 U1). }
change(Yj e msg 160=Word(Yq b))in Field.
pose proof Ge as(_& (WarmOrder&_) &_).
pose proof(proj1(proj1 Ge))as(_&_&_&_&_&_&_&_&TF&FM&_).
rewrite<-Tb in T.
assert(Final:Yl(YcU c u1(strlit "k"))=Yl u2).
{ change(Yl u1=Yl u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _<-;reflexivity. }
assert(Event:YgPn e u2(Yq b)(YD bs)).
{ right;exists e,u2,v2;exact(conj eq_refl(conj eq_refl(conj T(conj K(conj V Run2))))). }
assert(High:w2n tx<=w2n(Yq b)).
{ destruct WarmOrder as(A&B).
unfold Y8 in B;unfold Yj in Field;rewrite Field in B.
change(w2n(Y8(memory e)msg 152)+88<=w2n(Yq b))in B;lia. }
pose proof Layout as(_&_&_&_&_&_&MF&FH&_).
pose proof(YhcQ e u2 hp b _ bs tx Me Hp Lim Tb2 ltac:(lia)ltac:(lia)ltac:(lia)High Event)as W.
destruct Init as(_&_&Bt&Tk).
intros x A0;rewrite(f_equal(@memory 64 _)Final:memory(YcU c u1(strlit "k"))=memory u2).
rewrite W;[change(memory z1 x=memory head x);rewrite(U1 x);[exact(Old x A0)|]| |].
all:destruct A0 as[Inside|[-> | -> ]];try rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QcAW.
Module QcAX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QbhA QPE Qzw QbIP Qt4 QbNl QbIQ QFt QbIR Qat QT Qa2 Qxm Qww QDr Qvk Qaa Qao Qhq QaE QdI QQ Qa9 Qbb Qac Qjo Qaq QJ QN SiteTracker Qay Qbx Qad.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Local Example warm_ev:call_global_check(strlit "ev")(preserves_key(strlit "ev")8)(Yh guestFn_warm_storage_key)=true.
Proof. vm_compute;reflexivity. Qed.
Import QcAW Qc9y Qc3h Qaa.
Theorem Yhco {F}(head h x y:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b site f args body ls rt v outer region:let builder:=BuilderKeyBuffer buf in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbK s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped h ->Ydg h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->FLOOKUP(globals h)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->lreach(Yh guestFn_op_sload)h site x ->YN site f args ->YG0 f=true ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)sk_key=Some(ValWord(YD bs)) ->G x ->R x ->Yf7 head bs outer ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region outer log buf x ->band_state head bs tx msg fence first region outer log buf y.
Proof.
intros builder G R M Links Ev Fr Kb K88 Kpl Sk Order PL Gap After O BA Low At Here Allow En Run Ex Sx Gx Rx Init Bound EndBuf Live.
assert(KB:w2n kb+128<=w2n bs)by lia.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
pose proof(proj1 Mx)as C.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
set(c:=set_locals ls(dec_clock x))in*.
unfold YG0 in Allow;apply existsb_exists in Allow as(q&I&E);apply bool_decide_spec in E;subst q.
destruct(classic(f=strlit "warm_storage_key"))as[->|Other].
{ pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _ C En YwR)as ->.
pose proof(YVn h bs pl rows n bo arr tx log builder msg fence first ev kb a b Links K88 KB)as Cold.
destruct(YfgA h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 Links)Ev Fr(proj2(proj2 Links))Kb K88 KB Sk Order Cold x site _ args At Here(or_introl eq_refl))as((_&_&_&L) &_&Ready).
destruct(Ready eq_refl)as(fl&a' &b' &Car&_).
exact(Yhcn head c y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ev fl a' b' prior kbuf address lo items v outer region ltac:(lia)Mx Fr Ex Sx(YiU x c fl ev a' b' eq_refl Car)L Order PL Gap After O BA Low(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx) (YcW x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run Init Bound EndBuf(band_state_frame head x c bs tx msg fence first region outer log buf eq_refl Live)). }
assert(Foot:globals y=globals x/\ ((forall u,w2n u+8<=w2n Yy ->memory y u=memory x u) \/YdS x y(w2n kb)32 \/YdS x y(w2n(YD bs))52)).
{ cbn[List.map List.In]in I.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];[ | | | |contradiction].
- destruct(YWm x ev(strlit "stack_pop")args 1 _ ls rt _ y eq_refl Mx Fr Ex En Run Logic.I)as(A&_&_&W).
split;[exact A|left;exact W].
- pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
destruct(Yxa guestFn_op_sload h x y site args body ls rt _ kb(or_introl eq_refl)(proj1 M)Kb Fit At Here En Run Logic.I)as(A&W).
split;[exact A|right;now left].
- pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _ C En YJQ)as ->.
destruct(YLz c y v(YD bs)C Sx ltac:(pose proof(w2n_lt log);lia)Run)as(A&_&_&_&W&_).
split;[exact A|right;right;exact W].
- pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _ C En QDr.charge_lookup)as ->.
destruct(YIX c y ev v Ex Run)as(A&W).
split;[exact A|left].
destruct Fr as(Start&Top&_);change scratchEnd with 2965299200 in Top;change scratchStart with(w2n Yy)in Start.
intros u H;apply W;intros ->;rewrite Yo in H by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Foot as(Gl&W).
pose proof Rx as(_& (_&_&_&_&_&RM&_) &_).
destruct Live as(Own&Old).
split.
- refine(YJB x y kb bs pl rows n bo arr tx log builder msg fence first RM K88 KB Order Gl D B _ _ Own).
intros u End A H;destruct W as[Heap|[Key|Block]];auto.
- pose proof RM as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
destruct Init as(_&_&Bt&Tk).
intros u A;rewrite<-(Old u A).
destruct W as[Heap|[Key|Block]];[apply Heap|apply Key|apply Block].
all:destruct A as[Inside|[-> | -> ]];try rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QcAX.
Module QcAY.
Import QcR QdV Qau Qb9g.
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
Import panLang.
Import QkO QeR Qbf QbhA Qjn QbNQ QtI Qy7 QPE QbNk Qzw QbNl QbNo QbIV QFt QbNy QbIR QbOE Qih Qat QZ QT Qa2 Qan Qvk Qao QaE QaU QdI QQ QbO Qa9 Qy6 QfH Qac Qai QdH QJ Qb0 Qaj Qb5T QY QN SiteTracker QG QKH Qay Qbx Qae Qd2 Qad.
Import QbZn QlQ QbhK QbhP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Example stack_ws:forallb(preserves_key(strlit "ws")7)Y5c=true.
Proof. vm_compute;reflexivity. Qed.
Import Qc9y QcA4 Qc3h Qaa QcAV QcAX.
Theorem Yhcp input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target rec r outer region:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbK s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sload)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->Ya5 start ws ->Ydg h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,reached(Yh guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) -> (Yr2 ev cm kb \/ (w2n cm+40<=scratchStart/\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Yg6 h bs target ->YbQ h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhe bs pl bo tx log msg fence items cache ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->Yau(YKd pl)cache ->G h ->R h ->w2n rec+104<=w2n ev ->Yh4 h ev rec ->YQJ h rec bs pl rows n bo arr tx log builder msg fence first ev ->evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yah r ->lower<=clock t ->Yf7 head bs outer ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region outer log buf h ->band_state head bs tx msg fence first region outer log buf t/\R t/\YdL h t ev rec.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Slot Ptr Cell Key Cache Sep HeadNib InputGap Gh Rh Room Live Frames Run Good Time Init LBuf EndBuf IH.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(YfgM h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r M Links Ev Fr Room Kb K88 ltac:(lia)All Order Frames Live Run Good)as(Bank&Meter&Sites).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(LiveCache:=fun y=>band_state head bs tx msg fence first region outer log buf y).
set(Q:=fun y=>LiveCache y/\G y/\R y).
assert(Limit:w2n bs+80<=scratchStart).
{ pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
change(w2n Yy)with scratchStart in Lim;lia. }
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mx Eq Dom Byte(Hx&Gx&Rx).
split.
{ refine(Y6V head x y bs tx msg fence first region outer log buf Init(proj2 Order)EndBuf Dom Byte _ _ Hx).
- intros;now rewrite(f_equal snd Eq:globals y=globals x).
- intros;now rewrite(f_equal fst Eq:memory y=memory x). }
assert(Op:YlP x y).
{ refine(conj(f_equal snd Eq)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Eq:memory y=memory x). }
exact(conj(YO6 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx) (Yzk x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Op Rx)). }
assert(Post:Q t).
2:{ exact(conj(proj1 Post)(conj(proj2(proj2 Post))Bank)). }
refine(Y2W(Yh guestFn_op_sload)h Q Move YOF _ M sload_checked r t(conj IH(conj Gh Rh))Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here x body ls rt o z Visit(LiveX&Gx&Rx)En Body Flow.
pose proof(Yaa _ _ _ _ Visit)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(Sites site x Visit)))as Current.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
unfold YOF in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:Yz7 f=true \/f=strlit "charge_gas").
{ unfold YtU in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcP f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
destruct(YEu _ h x ev rec M Fr site f args Stack Here x body ls rt o z At(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(_&Keys&LowW).
split.
{ refine(Y6V head x z bs tx msg fence first region outer log buf Init(proj2 Order)EndBuf Dom Byte _ LowW LiveX).
intros name In;apply Keys;apply in_or_app;now right. }
split.
{ refine(YvS head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx Dom Byte _ _ LowW Gx).
- intros name In;apply Keys;apply in_or_app;now right.
- destruct En as(vs&_&Lookup&_);rewrite(proj1 Mx)in Lookup.
exact(YbL _ 7 f((proj1(forallb_forall _ _))stack_storage_key f(YCi f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
pose proof Rx as(_& (_&_&_&_&_& (top&_&_&_&Hp&A&Lim&_) &_) &_).
refine(Yxr x z top top bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Rx _ _ Before After).
+constructor;[exact Hp|unfold Yn;rewrite Keys by(cbn;tauto);exact Hp|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros addr End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+intros key In;destruct En as(vs&_&Lookup&_).
rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(YbL key 7 f((proj1(forallb_forall _ _))Check f(YCi f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body).
- destruct En as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
exact(Move x z Mx(Yb2 8 f Ch vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)Dom Byte(conj LiveX(conj Gx Rx))).
- apply bool_decide_spec in Ch;subst f.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
destruct(Yxa guestFn_op_sload h x z site args body ls rt o kb(or_introl eq_refl)(proj1 M)Kb Fit Visit Here En Body Flow)as(Gl&Words).
destruct(Ygli head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte(or_intror(or_introl Words)))as(Gz&Rz&_&Cp).
split;[|exact(conj Gz Rz)].
destruct LiveX as(Own&Old);split.
+pose proof Rx as(_& (_&_&_&_&_&RM&_) &_).
refine(YJB x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 ltac:(lia)Order Gl Dom Byte _ _ Own).
intros u _ I _;exact(Words u I).
+destruct Init as(_&_&Bt&Tk).
intros u A;rewrite<-(Old u A);apply Words.
destruct A as[Inside|[-> | -> ]];try rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- apply bool_decide_spec in Ch.
assert(Quiet:YeV f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcN _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v& ->).
destruct(classic(f=strlit "get_storage"))as[->|Other].
+pose proof(YeS _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya7 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
destruct(Yhcm input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args body ls rt v outer region D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low(fun q u L=>All q u(Yaa _ _ _ _ L))Slot Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh Visit Here En Body ltac:(lia)Init LBuf EndBuf LiveX)as(Keep&Rest).
exact(conj Keep Rest).
+assert(Allowed:YG0 f=true)by(destruct Ch as[->|[->|Bad]];[reflexivity|reflexivity|contradiction]).
destruct(Yglj head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b site f args body ls rt v M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(reached_root _ _))Order PL Gap After O BA Low Visit Here Allowed En Body(proj1 Current) (All _ _ At)Gx Rx)as(_&Gz&Rz&W&_&Cp).
split;[|exact(conj Gz Rz)].
exact(Yhco head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b site f args body ls rt v outer region M Links Ev Fr Kb K88 Kpl(All _ _(reached_root _ _))Order PL Gap After O BA Low Visit Here Allowed En Body(proj1 Current) (All _ _ At)Gx Rx Init LBuf EndBuf LiveX).
Qed.
End QcAY.
Module QcAZ.
Import Qb9h QbOJ Qm0.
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
Import extra.
Import QbND QFe Qjn Qy7 Qzw QA6 Qt4 QbNG QbNA QbNw QFt QbNy QbN9 QbIc QbId QbIb Qat QZ QT Qag QZy Qfb QSb Qayy Qayx Qan Qvk QaF Qao QyX QaE QaxP QdI QQ Qac Qai Qaf Qc0 QJ QaW Qb0 Qaj QY QaxO QN SiteTracker QG Qay Qbx Qd2.
Import QbZn.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qc9y QcA4 Qc3h QcAY QbhK.
Theorem Yhcq input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b ws kb cache items cm target outer region:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->(exists p,reached main sys p head) ->(YNs start pl \/w2n kb+128<=w2n pl) ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YH ev ->w2n rec+104<=w2n ev ->Yh4 s ev rec ->Ydg s bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals s)Yeo=Some(ValWord kb) -> (Yr2 ev cm kb \/ (w2n cm+40<=scratchStart/\(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32))) ->Yj s ev 112=Word cm ->Yj s cm 32=Word target ->Yg6 s bs target ->Ya5 start ws ->YbQ s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhe bs pl bo tx log msg fence items cache ->Yk9 pl bs msg cache ->YbK s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->G s ->eval s Yar=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->Yf7 head bs outer ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region outer log buf s ->band_state head bs tx msg fence first region outer log buf t.
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib HeadPath Early PL KeyGap After O BA LowFloor Fr Gap Live R Key0 Slot Ptr Cell Account Work Prefix Sep Loc Rows Gs Fetch Run OuterInit LBuf EndBuf IH.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfN input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YId input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc0.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YGg;constructor]. }
destruct(YHQ start sys Qc0.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yeo=Some(ValWord kb0)).
{ rewrite(proj2(Yaj _ _ Stable _ _ _ _(YJ _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite Key0 in Key;injection Key as<-.
destruct HeadPath as(phead&AtHead).
pose proof(Yj3 input ctxt s0 k sys phead head D Sys AtHead)as OriginHead.
assert(KeyHead:FLOOKUP(globals head)Yeo=Some(ValWord kb)).
{ rewrite(proj2(Yaj _ _ Stable _ _ _ _(YJ _ _(proj1 M)_ _ Sys)Keep AtHead));exact Ksys. }
pose proof(YBL pl bs msg cache ltac:(change(2701132496<=w2n pl)in Sponge;lia)ltac:(lia)Loc)as InputGap.
assert(Kpl:w2n kb+128<=w2n pl)by(destruct Early as[BeforeKey|Bound];[exact(BeforeKey kb Init)|exact Bound]).
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Q:=band_state head bs tx msg fence first region outer log buf).
assert(KeepBand:forall x y,YU6 x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y[F|(_&Dom&ByteEq&Keys&_)]Words Start.
- exact(band_state_frame head x y bs tx msg fence first region outer log buf F Start).
- exact(Y6V head x y bs tx msg fence first region outer log buf OuterInit(proj2 Order)EndBuf Dom ByteEq Keys Words Start). }
refine(proj1(proj2(Yfuv Q KeepBand main sys s t ev rec 84 bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ltac:(cbn;auto 9)Path Fetch Ms Fr Gap(YcS s ev rec(proj1 Live))Before After _ Run))).
intros h y r Body Eq Eval Good.
change(reached main sys(Yh guestFn_op_sload)h)in Body.
change(evaluate(Yh guestFn_op_sload,h)=(r,y))in Eval.
pose proof(f_equal(@Yx _)Eq:Yx h=Yx s)as Data.
pose proof(YnF s h bs pl rows n bo arr tx log builder msg fence first ev a b Data(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(Ysb s h ev rec Data Live)as Stack.
pose proof(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Gh.
pose proof(YcW s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(YcT s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)Yeo=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Key0).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
assert(Entry:Yfuh start h bs pl rows n bo arr tx log builder msg fence first).
{ intros site x args ls rt Visit Here En.
destruct(YfwP head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b site args ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl(Sk _ _(reached_root _ _))Order PL KeyGap After O BA LowFloor(fun q u L=>Sk q u(Yaa _ _ _ _ L))Gh Rh Ch Visit Here)as(_&_&Cx&_).
split;[exact(Sk _ _(Yaa _ _ _ _ Visit))|exists ws,cache;split;[exact Work|]].
split;[exact(proj1(proj2 Cx))|].
exact(YfYW _ ws cache kb bs pl rows n bo arr tx log builder msg fence first(YcT x(set_locals ls(dec_clock x))ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)). }
pose proof(Yfuj input ctxt s0 k sys h lower bs pl rows n bo arr tx log builder msg fence first D M Sys Body Time U P Order Entry)as Cache.
pose proof(YfuO start _ rec lower M Base(reached_trans _ _ _ _ _ _ Sys Body)U P Cache)as Writers.
pose proof(Yfgb start _ rec lower M Base(reached_trans _ _ _ _ _ _ Sys Body) (N.le_trans _ _ _ Time(YaP _ _ _ _ Body))U P(fun x z v sp At Ptr Bound End T=>Yfge input ctxt s0 k x(w2n rec)D(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Sys Body)At) (YcS s ev rec(proj1 Live))(YfuL input ctxt s0 k sys x z sp lower v bs(w2n rec)D M Base Sys(reached_trans _ _ _ _ _ _ Body At)U P Bs0 ltac:(lia)Ptr T End(YcS s ev rec(proj1 Live))Bound(Writers x z v sp At Ptr Bound End T))))as Sites.
pose proof(YfgZ input ctxt s0 k sys _ rec bs pl rows n bo arr tx log builder msg fence first ev D M Sys Body Bs0 ltac:(lia)Sites)as Frames.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Body))as End;rewrite Eval in End.
unfold Yj in Ptr,Cell;rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
destruct(Yhcp input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target rec r outer region D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl Order PL KeyGap After O BA LowFloor Sk Slot Ptr Cell(Yii s h bs target Eq Account)Ch Sep OriginHead InputGap Gh Rh Gap Stack Frames Eval Good End OuterInit LBuf EndBuf(band_state_frame head s h bs tx msg fence first region outer log buf Eq IH))as(Reserve&Ry&Bank).
split;[exact Ry|split;[|exact(proj1(proj1 Bank))]].
exact Reserve.
Qed.
End QcAZ.
Module QcAa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qy7 Qnf Q8M Qbbk Qbbp Qbh9 QbbN QbaT QC8 QbY5 Qat QT Qaw QZy Qan Qcq QaF QaG Qah QaE Qn2 QQ Qbd Qai QJ QN QG Qay Qd2.
Import Qbbt Qbfw QbhK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Import BBCopy Qbkl QblH QbiY Qbbt QeD Qy7 QbRx Qnf QbiF QbiL Qbfw Qbie Qbis Qbig Qbip Qbik Qbbp Qbii QC8 QbWV QbmA QcM Qat QT Qaw QZy Qgi Qan Qcq QaF FrameIterationWork QaG Qah QaE Qn2 QfJ QQ Qbd Qai QJ Qab QY QN QG Qay.
Import Qt4 QcAZ Qc9y Qc3h QcAE Qzw QaJ.
Theorem Yhcr input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb head cell dir floor packet stop region tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in Yem s ->reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybc start pl ->(exists p,reached main sys p head) ->w2n(YD bs)+64<=w2n log ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)Yeo=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->eval s Yar=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->YeW bs tx msg fence first s ->Yf7 head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf s ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder Copy Root Site U P Time Sponge Nib HeadPath KeyGap G O BA Low After Key Kpl PL Layout(((B&Xs) &Chain) &_) (Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf)Fetch Call Saved.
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
destruct Layout as(ws&cache&items&Work&_&_&Loc&Prefix&Sep&Rows).
destruct(YFH s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Saved ev Ev))as(cm&target&Ptr&Cell&Slot&Account).
exact(Yhcq input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec aa ak ws kb cache items cm target tab region D M Base Root Site Time U P Sponge Nib HeadPath(or_intror Kpl)PL KeyGap After O BA Low Fr Gap Align L Key(or_introl Slot)Ptr Cell Account Work Prefix Sep Loc Rows G Fetch Call).
Qed.
Import ListNotations.
Theorem Yhcs input ctxt s0 k sys lower(x t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab cell dir floor packet stop:let s:=dec_clock x in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybc start pl ->(exists p,reached main sys p head) ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->FLOOKUP(globals x)Yeo=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->YeW bs tx msg fence first x ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbX start x ->Yfh bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->Yli x ->Yf7 head bs tab ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->YhcK[84;60;49;63;59;71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf ->YhcK[60;49;63;59;71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf.
Proof.
intros s D start main Sys At U P Time Floor Nib HeadPath G O BA Low Key Kpl PL Read Before After Layout Sep Bank Live Fuel Seed KeyGap LogBuf EndBuf(Fin&Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
destruct(classic(w2n op=84))as[Kind|Ne].
2:{ refine(Disp pc u op Site Fetch Cheap Arith Writers _ Call End Ia).
intros[E|Bad];[apply Ne;auto|exact(Other Bad)]. }
unfold w2w in Fetch;rewrite Kind in Fetch.
assert(Eq:Yl en=Yl x)by reflexivity.
pose proof(Yay _ _ _ _ Site)as Clock.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(Yhcr input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb head cell dir floor packet stop region tab D(proj1(Yry x en Fuel Eq))Sys(reached_trans _ _ _ _ _ _ At Site)U P Time Floor Nib HeadPath KeyGap(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en Eq G)O BA Low After Key Kpl PL(YjF start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout) (YAR start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq(YtZ start x en Eq Le Bank)Sep) (YpD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live)Fetch Call(Yn6 bs tx msg fence first x en Eq Read)Seed LogBuf EndBuf Ia).
Qed.
End QcAa.
Module QcAb.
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
Import QT Qag QU QSw QfX Qcl QaF QbL Qao QaG QaU QQ Qbd QaA Qcp QJ Qab QgM QN QJV QbFZ Qap.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Import QrL Qc9y Qc3h QcA4 Qay.
Lemma Yhct {F} (op:N) (Kind:List.In op YfYp)main(start a out:state 64 F)ev rec head bs tx msg fence first region tab log buf:Ya6 a ev rec ->reached main start Yz a ->eval a Yar=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Yf7 head bs tab ->w2n(YD bs)+64<=w2n tx ->w2n buf<=w2n tx ->let I:=band_state head bs tx msg fence first region tab log buf in let Q:=fun y:state 64 F=>I y/\YE y ev/\ FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\empty_word y in(forall h y r,reached main start(Yh(Yvm op))h ->Yl h=Yl a ->evaluate(Yh(Yvm op),h)=(r,y) ->Yah r ->I y) ->evaluate(Yz,a)=(None,out) ->I out.
Proof.
intros Live Site Fetch M Fe Gap Low Seed Order EndBuf I Q Body Call.
set(en:=YaY a(n2w op)).
pose proof(Yix main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,Yl y=Yl x ->Q x ->Q y).
{ intros x y SF(W&St).
split;[exact(band_state_frame head x y bs tx msg fence first region tab log buf SF W)|].
unfold YE,empty_word in*;now rewrite(f_equal(@globals 64 _)SF:globals y=globals x). }
assert(Post:forall h y r,reached main start(Yh(Yvm op))h ->Yl h=Yl a ->evaluate(Yh(Yvm op),h)=(r,y) ->Yah r ->Q y).
{ intros h y r Visit Eq Eval Good.
split;[exact(Body h y r Visit Eq Eval Good)|].
destruct Live as(Ev&Cur& (w&W) &_).
pose proof(f_equal(@globals 64 _)Eq:globals h=globals a)as G.
assert(Code:code h=Yi)by(rewrite(f_equal(@code 64 _)Eq:code h=code a);exact(proj1 M)).
unfold YE in*.
assert(Keep:forall(key:mlstring)allow,List.forallb(entry_ok key allow)(functions guestAst)=true ->keeps_key key allow(Yh(Yvm op))=true ->FLOOKUP(globals y)key=FLOOKUP(globals h)key).
{ intros key allow Table Ok;exact(Yap _ _ Table(Yh(Yvm op),h)Code Ok r y Eval). }
split;[rewrite(Keep _ _(proj1 active_writer_table)ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact Ev|].
split;[rewrite(Keep _ _(proj2 active_writer_table)ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact Cur|].
exists w;rewrite(Keep _ _ empty_key_call_graph ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact W. }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->Q z).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YAG main start en z op _ _ ret(YVZ op Kind) (YVY op Kind)(proj1 M)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YAF main start en z op _ _ exn(YVZ op Kind) (YVY op Kind)(proj1 M)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval eq_refl)).
}
destruct(YaD YF Yz a)as(k&W).
destruct(YgS a out _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Act z _ Run Logic.I)as(Wz&Ez&_);exact(band_state_frame head z(set_locals(locals a)z)bs tx msg fence first region tab log buf eq_refl Wz).
- destruct(Act z _ Run eq_refl)as(Qz&Ez&Cz&Bz).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yh5 caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(Yup entry u ev rec err v Mz Bz Ez Fe Cz Low Gap Arg Exec)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
refine(band_state_frame head u out bs tx msg fence first region tab log buf End _).
exact(Y6V head entry u bs tx msg fence first region tab log buf Seed Order EndBuf Dom Byte Keys(fun addr H0=>Words addr ltac:(lia)) (band_state_frame head z entry bs tx msg fence first region tab log buf eq_refl Qz)).
Qed.
End QcAb.
Module QcAc.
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
Import QFe Qjn QbTF Qzw QbhK QbhQ QbhL Qt4 QFt QbNy Qat QT QU Qan Qvk QaE Qm0 QQ Qa9 Qac Qai Q6B Qgq QJ Qb0 Qab QY QN Qau QG Qay QbOB Qbx Qd2.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Local Abbreviation original:=(Yh guestFn_get_storage_original).
Import QcAR QcAS Qc9y Qc3h.
Theorem Yhcu input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb outer region:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbK x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys original c ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->Ya5 start ws ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->Yg6 c bs addr ->YbQ c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yhe bs pl bo tx log msg fence items item ->G c ->R c ->evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->Yf7 head bs outer ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region outer log buf c ->band_state head bs tx msg fence first region outer log buf t.
Proof.
intros D start main builder G R Map Sys At U P Sponge NOrder Work Addr Sk Order PL Gap After O BA Low Key Cache Sep Gc Rc Run Time Init Bound EndBuf Live.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as M.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall x y,Yl y=Yl x ->G x/\R x ->G y/\R y).
{ intros x y Eq(Gx&Rx);split.
- exact(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(YcW x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(Y1O original c c t addr v(reached_root _ _) (proj1 M)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- exact(band_state_frame head c t bs tx msg fence first region outer log buf Frame Live).
- destruct(Move c mark Entry(conj Gc Rc))as(Gk&Rk).
pose proof(Yglo head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value(path_mapped _ _ _ _ M AtMark)After(Yii c mark bs addr Entry Key)Gk Rk K Write)as(Slab&W).
destruct(Move marked before Next W)as(Gb&Rb).
pose proof(Yhci head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value outer region(path_mapped _ _ _ _ M AtMark)After(Yii c mark bs addr Entry Key)Gk Rk K Write Init Gap Bound(band_state_frame head c mark bs tx msg fence first region outer log buf Entry Live))as Updated.
refine(band_state_frame head done_ t bs tx msg fence first region outer log buf Exit _).
pose proof(Y4b mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value(YcT c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache) (Yii c mark bs addr Entry Key) (path_mapped _ _ _ _ M AtMark)K Write)as Ck.
pose proof(YcT marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
assert(Cut:clock(snd(evaluate(original,c)))<=clock(snd(evaluate(Ycs,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(YFb _ _ _ _ H)]. }
rewrite Run,Read in Cut.
pose proof(reached_trans _ _ _ _ _ _ At AtWitness)as Visit.
pose proof(proj1 Cb)as(hp&Ptr&_&Limit&_&Ready).
pose proof Work as Proj.
destruct Proj as(_&_&_&nib&Nib&_).
pose proof(Yj3 input ctxt s0 k sys Ycs before D Sys Visit)as Eq.
change(clock t<=clock done_)in Cut.
assert(Timed:lower<=clock done_)by lia.
refine(Yhch input ctxt s0 k sys head before done_ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items nib lower v outer region D Sys Visit U P Gb Rb PL _ After O BA Low Sponge(eq_trans Eq Nib) (NOrder nib Nib)_ Read Timed Init Gap EndBuf(band_state_frame head marked before bs tx msg fence first region outer log buf Next Updated)).
+destruct Order;lia.
+apply(YDJ input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready(YfwS before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact Timed.
Qed.
End QcAc.
Module QcAd.
Import Qb9h QcR QdV Qau Qb9g.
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
Import QFe Qjn Qhb QbZn Qyx Qzw QbhK QbhU QbhV QbhR Qt4 QbOJ QbUY QbUZ QbUg QFt QbNy Qih Qat QZ QT QU Qan Qvk Qao QaE QdI QQ Qa9 Qac Qai Qaq QJ Qb0 Qab QY QN Qau SiteTracker QG Qay Qbx Qd2 Qad.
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
Import Qc9y QcAU Qc3h QcAc.
Theorem Yhcv input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v outer region:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbK s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->Ya5 start ws ->Ydg h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Yr2 ev cm kb ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Yg6 h bs target ->YbQ h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhe bs pl bo tx log msg fence items cache ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->Yau(YKd pl)cache ->G h ->R h ->lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "get_storage_original")args ->QJ.entry_call x(strlit "get_storage_original")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->Yf7 head bs outer ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region outer log buf x ->(G t/\R t) /\band_state head bs tx msg fence first region outer log buf t.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh At Here En Run Time Init LBuf EndBuf Live.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(YgmB head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache At Here)as(_&Gx&Rx&Cx&Keys&Shape).
subst site.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(YXk h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At)as T.
destruct(YNL x target args p ls rt(Yda _ _ _ _(proj1 M)At)T Here En)as(-> &Addr).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeS _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
split.
- exact(Ygm1 input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low(Yii x c bs target eq_refl(Keys target Key)) (YcT x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep HeadNib InputGap(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx) (YcW x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run Time).
- exact(Yhcu input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws cache kb outer region D Map Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low(Yii x c bs target eq_refl(Keys target Key)) (YcT x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx) (YcW x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run Time Init LBuf EndBuf(band_state_frame head x c bs tx msg fence first region outer log buf eq_refl Live)).
Qed.
Theorem Yhcw input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v outer region:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbK s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->Ya5 start ws ->Ydg h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Yr2 ev cm kb ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Yg6 h bs target ->YbQ h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhe bs pl bo tx log msg fence items cache ->w2n pl+64<=w2n ws ->Ych h ws bs ->Yk9 pl bs msg cache ->Yg6 x bs target ->G h ->R h ->lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->Yf7 head bs outer ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region outer log buf x -> (G t/\R t) /\band_state head bs tx msg fence first region outer log buf t.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep PW Placed Loc Position Gh Rh At Here En Run Time Init LBuf EndBuf Live.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(YMU h x site args At Here)as(-> &u&op&ol&ort&value&z&Visit&Called&Enter&Read&Resume).
assert(Close:Yl x=Yl z)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock t<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock z)by(rewrite Resume;reflexivity);lia. }
destruct(YgmB head h u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b YpG read_args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache Visit Called)as(Slab&Gu&Ru&Cu&Keys&_).
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(YXk h u ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell Visit)as Tu.
destruct(YNL u target read_args op ol ort(Yda _ _ _ _(proj1 M)Visit)Tu Called Enter)as(-> &Addr).
set(e:=set_locals ol(dec_clock u))in*.
pose proof(YeS _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ Visit)Called Enter)as Original.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(proj1 Links)as(hp0&_&_&_&_&_&Lim0&BT0&TF0&FM0&MF0&FH0&_).
pose proof(YBL pl bs msg cache ltac:(lia)ltac:(lia)Loc)as InputGap.
destruct(Ygm1 input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target value ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Original)U P Sponge Nib Work Addr(All _ _ Visit)Order PL Gap After O BA Low(Yii u e bs target eq_refl(Keys target Key)) (YcT u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Sep OriginHead InputGap(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu) (YcW u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)Read Tz)as(Gz&Rz).
pose proof(Yhn h e ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed(fun a L H=>Slab a ltac:(lia)H))as Pe.
destruct(Ygm5 input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target value ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Original)U P Sponge Nib Work Addr Order PL Gap After O BA Low(Yii u e bs target eq_refl(Keys target Key)) (YcT u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Sep K88 ltac:(lia)PW Pe Loc(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu) (YcW u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)Read Tz)as(Pz&next&Cz&GapZ&LocZ&First).
pose proof(Yii x z bs target(eq_sym Close)Position)as Kz.
assert(Tx:Ya x(strlit "target")target)by(rewrite Resume;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tu).
destruct(YgHl x target args p ls rt(Yda _ _ _ _(proj1 M)At)Tx Here En)as(-> &Ax).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeS _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Body.
split.
{ exact(Yglt input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws next kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Ax(All _ _ At)Order PL Gap After O BA Low(Yii z c bs target Close Kz) (YcT z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)GapZ OriginHead(YBL pl bs msg next ltac:(lia)ltac:(lia)LocZ) (Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz) (YcW z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)Run Time). }
{
exact(Yhcl input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws next kb outer region D Map Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Ax(All _ _ At)Order PL Gap After O BA Low(Yii z c bs target Close Kz) (YcT z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)GapZ(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz) (YcW z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)Run Time Init LBuf EndBuf(band_state_frame head x c bs tx msg fence first region outer log buf eq_refl Live)). }
Qed.
End QcAd.
Module QcAe.
Import Qb9h QcR QdV.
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
Import Qjn QbNQ QgW Qhb QbZn Qbkb QbNP QKa Qzw Qbr5 Qbuz Qbr7 QbhK Qbhc QbhV Qb3 Qt4 Qbhe Qbhh QbNo QbOJ QbUY QbUb QbUw QbUc QFt QbNy Qc8M Qbv9 Qc8f QbvL Qat QZ QT Qxm Qcl Qww Qan Qvk Qao Qhq Qni QaE QaU QAJ QdI QQ Qa9 Qac Qai Qaq QJ Qb0 QY QaQ QN Qau SiteTracker QG Qay Qbx Qd2 Qad.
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
Import QcAW QcAd Qc9y Qc3h Qc9w Qaa.
Theorem Yhcx sel origin input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target r tab region:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s L=>YbK s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->Ya5 start ws ->Ydg h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Yr2 ev cm kb ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Yg6 h bs target ->YbQ h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhe bs pl bo tx log msg fence items cache -> (Yci h bs tx msg fence first target \/YcL bs target) ->w2n pl+64<=w2n ws ->Ych h ws bs ->Yk9 pl bs msg cache ->YZ h bs tx msg fence first sel ->Yau sel cache ->Yf7 head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf h ->G h ->R h items ->let Live:=fun u=>G u/\Ypi origin u bs tx msg/\Ypc head u bs tab log buf/\Y1S h u bs pl rows n bo arr tx log builder msg fence first in Ypi origin h bs tx msg -> (forall site args x p ls rt v z,lreach opcode h site x ->YN site(strlit "set_storage")args ->Live x ->QJ.entry_call x(strlit "set_storage")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Live z) ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep Position PW Placed Loc Own Away Init LBuf EndBuf(Start&Old)Gh Rh Live Ih Write Run Good Time.
pose proof(proj1 Links)as(gp&_&_&_&_&_&gtop&gbt&gtf&gfm&gmf&gfh&_).
pose proof(YBL pl bs msg cache ltac:(lia)ltac:(lia)Loc)as InputGap.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose(RM:=YkG bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
pose proof Own as(top0&_&_&_&_&_&Hi0&_&TF0&FM0&MF0&FH0&_&_&_&_&_&_&_&Bounds).
assert(Range:forall ptr,Yhbe bs tab log buf ptr ->w2n bs<=w2n ptr/\w2n ptr+8<=w2n tx/\ (w2n ptr+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n ptr)).
{ intros ptr A0;destruct Init as(_&_&Bt&Tk).
destruct A0 as[Inside|[-> | -> ]];try rewrite Yo by(pose proof(w2n_lt top0);lia);lia. }
change(w2n top0<=scratchStart)in Hi0.
assert(Done:Live t).
2:{ destruct Done as(Gt&_&Bt&Pt);exact(conj(Pt(RM t Gt)_ Start)Bt). }
refine(YgIF h t ev Live r lower M Ev Fr _ _(conj Gh(conj Ih(conj Old(fun _ _ RX=>RX))))Run Good Time).
- intros x y Mx Op(Gx&Ix&Mem&Pre).
pose proof(YO6 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)as Gy.
assert(My:Ypc head y bs tab log buf).
{ intros loc A0;destruct(Range loc A0)as(Lx&Hx&Side).
rewrite(proj2(proj2(proj2 Op))loc ltac:(lia));exact(Mem loc A0). }
refine(conj Gy(conj _(conj My(YgmW h x y kb bs pl rows n bo arr tx log builder msg fence first K88 ltac:(lia)Order Op Pre)))).
destruct Op as(_&Dm&B&W).
pose proof(RM x Gx)as(hp&_&_&_&H&_&Lim&_).
refine(Y8f origin x y bs pl rows n bo arr tx log builder msg fence first(RM x Gx)(RM y Gy) (proj2(Yh45 bs pl rows n bo arr tx log builder msg fence first x y hp(RM x Gx)(RM y Gy)H Dm B _))Dm Ix).
change(w2n hp<=scratchStart)in Lim;intros;apply W;lia.
- intros site f args x p ls rt v z In At Here(Gx&Ix&Mem&Pre)En Body Bound.
cbn[YXl List.map List.In]in In.
assert(Split:prefix_call f=true \/f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage").
{ destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[left;reflexivity|left;reflexivity| | | | ];right;auto. }
destruct Split as[Allowed|[->|[->|[->| ->]]]].
+ {
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(YpE _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YCB At))Ev)as Ex.
destruct(YH0 h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)At Here Allowed En Body Ex(All site x At))as(Gl&Eff).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
assert(Gz:G z).
{ destruct Eff as[S|[W|W]].
- refine(YO6 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx(conj Gl(conj Dom(conj Byte _)))Gx).
intros ptr H;change scratchStart with(w2n Yy)in H;apply S;intro Bad;pose proof(Yux ev ptr Fr Bad);lia.
- exact(Yfw7 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z kb Mx Gx PL KeyHead K88 ltac:(lia)Before ltac:(lia)O BA Low Gl Dom Byte W).
- exact(YZD head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx Gx PL(proj1 Order)Gap ltac:(lia)O BA Low Gl Dom Byte W). }
split;[exact Gz|split].
{ refine(Y8f origin x z bs pl rows n bo arr tx log builder msg fence first(RM x Gx)(RM z Gz)_ Dom Ix).
pose proof(RM x Gx)as(top&_&_&_&H&_&Cap&_).
destruct Eff as[S|[W|W]].
- refine(proj2(Yh45 bs pl rows n bo arr tx log builder msg fence first x z top(RM x Gx)(RM z Gz)H Dom Byte _)).
intros ptr A B;apply S;intro Bad;pose proof(Yux ev ptr Fr Bad);lia.
- refine(proj2(Yh45 bs pl rows n bo arr tx log builder msg fence first x z top(RM x Gx)(RM z Gz)H Dom Byte _)).
intros;apply W;right;lia.
- exact(YhCG x z bs pl rows n bo arr tx log builder msg fence first(proj1 Order)(proj2 Order)Gl Dom Byte W(RM x Gx)). }
split.
{ intros loc A0;destruct(Range loc A0)as(Lx&Hx&Side);rewrite<-(Mem loc A0);destruct Eff as[S|[W|W]].
- apply S;intro Bad;pose proof(Yux ev loc Fr Bad)as LL;change(scratchStart<=w2n loc)in LL;lia.
- apply W;right;lia.
- apply W;lia. }
refine(YgmV h x z kb bs pl rows n bo arr tx log builder msg fence first K88 ltac:(lia)Order Gl Dom Byte _ Pre).
intros ptr H Buf Block;destruct Eff as[S|[W|W]];[apply S;intro Bad;pose proof(Yux ev ptr Fr Bad);lia|exact(W ptr Buf)|exact(W ptr Block)]. }
+destruct(YgmZ head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache x site args At Here)as(_&Rx).
destruct(proj2(YgmA head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache)x site args p ls rt v z At Here En Body)as(Post&Iwarm&c&d&_& (fl&Car) &ML).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
pose proof(eq_trans(proj2(YpE _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YCB At))Ev)as Ex.
pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En YwR)as ->.
set(e:=set_locals ls(dec_clock x))in*.
pose proof(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)as Ge.
split;[exact(proj1 Post)|split].
{ exact(YhCT origin e z bs pl rows n bo arr tx log builder msg fence first ev fl c d v Mx Fr Ex(All site x At) (YiU x e fl ev c d eq_refl Car)ML Order(RM e Ge) (proj1(proj1(proj2 Ge))) (pinned_frame origin x e bs tx msg eq_refl Ix)Body). }
pose proof(YhXy sel head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ev fl c d prior kbuf address lo items v ltac:(lia)Mx Fr Ex(All site x At) (YiU x e fl ev c d eq_refl Car)ML Order PL Gap After O BA Low Ge(YcW x e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Body)as Wp.
pose proof(Yhcn head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ev fl c d prior kbuf address lo items v tab region ltac:(lia)Mx Fr Ex(All site x At) (YiU x e fl ev c d eq_refl Car)ML Order PL Gap After O BA Low Ge(YcW x e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Body Init LBuf EndBuf(band_state_frame head x e bs tx msg fence first region tab log buf eq_refl(conj(Pre(RM x Gx)_ Start)Mem)))as BandWarm.
assert(Next:YlM x z bs tx msg fence first sel)by exact(YiN x e z bs tx msg fence first sel(Yph x e bs tx msg fence first sel eq_refl)Wp).
split.
{ exact(proj2 BandWarm). }
intros _ X RX;exact(proj1(Next X(Pre(RM x Gx)X RX))).
+destruct(YgmQ input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep Gh Rh At Here En Body Bound)as(Rx&Step).
destruct(Yhcv input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v tab region D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep OriginHead KeyHead InputGap Gh Rh At Here En Body Bound Init LBuf EndBuf(conj(Pre(RM x Gx)_ Start)Mem))as(_&NextBand).
destruct(YhCi origin input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep OriginHead KeyHead InputGap Gh Rh At Here En Body Bound)as((Gz&_) &Keep). refine(conj Gz(conj(Keep Ix) (conj _ _))).
*exact(proj2 NextBand).
*intros _;exact(Yfa h x z bs tx msg fence first(Pre Rx)Step).
+pose proof(proj1(proj2(proj1 Ix)))as Index.
assert(Q:Yg6 x bs target).
{ destruct Position as[Created|Pos].
- destruct(proj2(YlT x bs tx msg fence first target(Ycf h x bs tx msg fence first target(Pre(RM x Gx))Created)Index))as(hq&item&Pq&Sq&Rq&Wq&Q).
exists hq,item;exact(conj Pq(conj Sq(conj Rq(conj Wq(or_intror Q))))).
- exact(Ygre x bs pl rows n bo arr tx log builder msg fence first target(RM x Gx)Index Pos). }
destruct(YhYS sel input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep PW Placed Loc Q Gh Rh At Here En Body Bound Own Away)as(_&Next).
destruct(Yhcw input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v tab region D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep PW Placed Loc Q Gh Rh At Here En Body Bound Init LBuf EndBuf(conj(Pre(RM x Gx)_ Start)Mem))as(_&NextBand).
destruct(YhCj origin input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep PW Placed Loc Q Gh Rh At Here En Body Bound Ix)as((Gz&_) &Iz).
refine(conj Gz(conj Iz(conj _ _))).
*exact(proj2 NextBand).
*intros _ X RX;exact(proj1(Next X(Pre(RM x Gx)X RX))).
+exact(Write site args x p ls rt v z At Here(conj Gx(conj Ix(conj Mem Pre)))En Body Bound).
Qed.
End QcAe.
Module QcAf.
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
Import QaC Qb3 QT QU Qan Qah QSt QQ QbO Qt5 Qod QY6 Qac Qai QJ QjQ QnN QY QQ6 QaL QaQ QQX QN Qar QG QyJ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QcA3 QcA2 Qc9x Qc9z Qc9y Qc3h Qc9w Qay Qg2 Qaa.
Theorem optional_band input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first head region outer buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account_optional)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,((account_key_phase true s tx key/\Yfm s bs key) \/ (Yfr s tx 8 20 key/\Yfr s bs 72 20 key)) ->Ya s(strlit "addr")key ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Yf7 head bs outer ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region outer log buf s ->band_state head bs tx msg fence first region outer log buf t.
Proof.
intros D start Visit U P Run Time Sponge key Kind Ka RM Init Gap L B0(RX&Old).
set(X:=band_owns region bs buf)in*.
pose proof(YyG head s bs outer log buf Init Old)as Seed.
assert(G:w2n(YD bs)+64<=w2n tx)by lia.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YiM s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qah.YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
assert(W:YHt(Yh guestFn_get_account_optional)s(fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first/\YZ u bs tx msg fence first O/\frozen O bs s u)).
{ intros en last v AtW(Rm&Ro&Fz)Read.
pose proof(QY.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya7 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yx6 input ctxt initial k en last lower bs hp nib v D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
split;[exact(Y4o en last bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn Aln Span BG TG Dom Be Keep)|].
split;[exact(Yf3f en last bs tx msg fence first O hp next Ro P88 H Hn Aln Span BG TG Dom Be Keep)|].
intros a T;rewrite(Keep a(proj1 T)(tracked_below en bs tx msg fence first O hp a Ro H T));exact(Fz a T). }
assert(W0:YHt(Yh guestFn_get_account_optional)s(fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first/\YZ u bs tx msg fence first O/\Yf7 u bs outer)).
{ intros en last v AtW(Rm&Ro&Fz)Read.
pose proof(QY.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k en D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya7 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yx6 input ctxt initial k en last lower bs hp nib v D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
split;[exact(Y4o en last bs pl rows n bo arr tx log builder msg fence first hp next Rm H Hn Aln Span BG TG Dom Be Keep)|].
split;[exact(Yf3f en last bs tx msg fence first O hp next Ro P88 H Hn Aln Span BG TG Dom Be Keep)|].
exact(Yhbt en last bs outer tx msg fence first hp O Ro H G Keep Fz). }
assert(Result:YZ t bs tx msg fence first O/\Yf7 t bs outer/\frozen O bs s t).
{ destruct Kind as[(Kp&Kb)|(Kp&Kb)].
- destruct(tri_optional_account_tables(Yh guestFn_get_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O Ms(reached_root _ _)RM Tables(fun a _=>eq_refl)BsR TxR MsgR Kp Kb Ka W Run)as(_&Own&Keep).
exact(conj Own(conj(proj2(proj2(Yhbv _ s s t outer key ret bs pl rows n bo arr tx log builder msg fence first O Ms(reached_root _ _)RM Tables Seed BsR TxR MsgR Kp Kb Ka W0 Run)))Keep)).
- refine(proj2(Yhc0 outer bs pl rows n bo arr tx log builder msg fence first O BsR TxR MsgR s _ s s t key ret Ms(reached_root _ _)RM Kp Kb Ka Run _(conj Tables(conj Seed(fun a _=>eq_refl))))).
intros x y v Hit R Read(T&A&Y).
destruct(W0 x y v Hit(conj R(conj T A))Read)as(Ry&Ty&Ay).
exact(conj Ry(conj Ty(conj Ay(proj2(proj2(W x y v Hit(conj R(conj T Y))Read)))))). }
destruct Result as(Own& (_&Final&_) &Fz).
split;[exact(YdZ t bs tx msg fence first O X(fun ptr len I=>or_intror I)Own)|].
refine(YIg head s t bs outer log buf Old _).
pose proof Seed as(Name&Root&Bt&Tk).
intros a[Inside|[-> | -> ]].
- apply Fz;split;[lia|].
exists(YD bs),(Ydk(YD bs)(YCH buf)).
split;[right;right;auto|unfold YA,Ydk;rewrite Yhbg by lia;lia].
- apply Fz;split;[rewrite Yo by(pose proof(w2n_lt outer);lia);lia|].
exists bs,80;split;[exact BsR|unfold YA;rewrite Yo by(pose proof(w2n_lt outer);lia);lia].
- exact(eq_trans Final(eq_sym Root)).
Qed.
End QcAf.
Module QcAg.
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
Import list.
Import pan_commonProps.
Import QgW Qbha QbUU QbNP Qc8a QKa Qzw Qb3 Qt4 QbUI QFt QbU1 Qat QT QU Qan Qvk QaE QQ QbO Qt5 Qod Qb9l Qac Qai QJ Qeq Qab QY QN QG QG3 Qd2.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_set_storage).
Import Qc9y QcAf Qc3h Qay.
Theorem Yhcy input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret tab region:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbK x bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys body s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->account_key_phase true s tx target ->Yfm s bs target ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yf7 head bs tab ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf s ->exists en fin hp outer registry count,(YFU s ->YFU en) /\band_state head bs tx msg fence first region tab log buf en/\mapped en/\G en/\R en/\Ya en(strlit "addr")target/\ Ya en(strlit "key")kb/\Ya en(strlit "outer")address/\ YGO en tx prior log kb address lo items hp outer registry count/\ evaluate(Yrp,en)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Phase Block Addr Key Run Time Init Gap LBuf EndBuf IH.
pose proof(path_mapped _ _ _ _ Map(QY.reached_trans _ _ _ _ _ _ Sys Path))as M.
destruct(YgGq s t target kb ret M Addr Key Run)as(account&after&v&en&fin&At&Arg&Read&Entry&Frame&Exit&Width&Ad&K&Outer&Tail).
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Read)as Cut.
pose(MoveG:=Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(MoveR:forall x y,Yl y=Yl x ->R x ->R y).
{ intros x y;exact(YcW x y bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items B L). }
destruct(YgHa input ctxt s0 k lower sys head account after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v D Map Sys(QY.reached_trans _ _ _ _ _ _ Path At)U P(MoveG s account Entry Tables) (MoveR s account Entry Rows)PL B L O BA Low Sponge Order OriginHead(account_key_phase_frame true s account tx target Entry Phase) (YiP s account bs target Entry Block)Arg Read ltac:(lia))as(Ga&Ra).
assert(Save:band_state head bs tx msg fence first region tab log buf after).
{
exact(optional_band input ctxt s0 k account after v lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first head region tab buf D(QY.reached_trans _ _ _ _ _ _(QY.reached_trans _ _ _ _ _ _ Sys Path)At)U P Read ltac:(lia)ltac:(lia)target(or_introl(conj(account_key_phase_frame true s account tx target Entry Phase) (YiP s account bs target Entry Block)))Arg(YkG bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account(MoveG s account Entry Tables))Init Gap LBuf EndBuf(band_state_frame head s account bs tx msg fence first region tab log buf Entry IH)). }
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc&Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:Ya en(strlit "outer")address).
{ destruct Ra as(reg& (rn&_&_& (hp&outer&members&_&_&Id& (Ts&Slot&_) &_) &_) &_).
subst address;exact(Outer tx _ Ts Slot). }
destruct(YgHH head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret Me(MoveG after en Frame Ga) (MoveR after en Frame Ra)B L Ad K Ox Tail)as(x&y&hp&outer&registry&count&W&Eq&Rest).
exists x,y,hp,outer,registry,count;split;[intro A;exact(W(Width A))|].
pose proof(eq_trans Eq Frame)as E.
split;[exact(band_state_frame head after x bs tx msg fence first region tab log buf E Save)|].
destruct Rest as(A&X&Y&Z&I&J&Q&T&F).
exact(conj A(conj X(conj Y(conj Z(conj I(conj J(conj Q(conj T(eq_trans Exit F))))))))).
Qed.
Theorem Yhcz input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret tab region:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbK x bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys body s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->Yci s bs tx msg fence first target ->Yb1 s bs tx ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yf7 head bs tab ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf s ->exists en fin hp outer registry count,(YFU s ->YFU en) /\band_state head bs tx msg fence first region tab log buf en/\Ycc s en bs tx msg fence first/\mapped en/\G en/\R en/\Ya en(strlit "addr")target/\ Ya en(strlit "key")kb/\Ya en(strlit "outer")address/\ YGO en tx prior log kb address lo items hp outer registry count/\ evaluate(Yrp,en)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Created Ix Addr Key Run Time Init Gap LBuf EndBuf IH.
pose proof(path_mapped _ _ _ _ Map(QY.reached_trans _ _ _ _ _ _ Sys Path))as M.
destruct(YgGq s t target kb ret M Addr Key Run)as(account&after&v&en&fin&At&Arg&Read&Entry&Frame&Exit&Width&Ad&K&Outer&Tail).
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Read)as Cut.
pose(MoveG:=Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(MoveR:forall x y,Yl y=Yl x ->R x ->R y).
{ intros x y;exact(YcW x y bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items B L). }
pose proof(Ya3 s account bs tx msg fence first Entry)as Pre.
destruct(YlT account bs tx msg fence first target(Ycf s account bs tx msg fence first target Pre Created) (YdY s account bs tx Entry Ix))as(Phase&Block).
destruct(YgmK input ctxt s0 k lower sys head account after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v D Map Sys(QY.reached_trans _ _ _ _ _ _ Path At)U P(MoveG s account Entry Tables) (MoveR s account Entry Rows)PL B L O BA Low Sponge Order OriginHead Phase Block Arg Read ltac:(lia))as(Ga&Ra).
assert(Save:band_state head bs tx msg fence first region tab log buf after).
{
exact(optional_band input ctxt s0 k account after v lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first head region tab buf D(QY.reached_trans _ _ _ _ _ _(QY.reached_trans _ _ _ _ _ _ Sys Path)At)U P Read ltac:(lia)ltac:(lia)target(or_intror(conj Phase Block))Arg(YkG bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account(MoveG s account Entry Tables))Init Gap LBuf EndBuf(band_state_frame head s account bs tx msg fence first region tab log buf Entry IH)). }
assert(Saved:YlM s after bs tx msg fence first(fun _ _=>False)).
{ apply(YiN s account after bs tx msg fence first(fun _ _=>False) (Yph s account bs tx msg fence first(fun _ _=>False)Entry)).
exact(YhYJ(fun _ _=>False)input ctxt s0 k account after v lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D(QY.reached_trans _ _ _ _ _ _(QY.reached_trans _ _ _ _ _ _ Sys Path)At)U P Read ltac:(lia)ltac:(lia)target Phase Block Arg(YkG bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account(MoveG s account Entry Tables))). }
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc&Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:Ya en(strlit "outer")address).
{ destruct Ra as(reg& (rn&_&_& (hp&outer&members&_&_&Id& (Ts&Slot&_) &_) &_) &_).
subst address;exact(Outer tx _ Ts Slot). }
destruct(YgHH head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret Me(MoveG after en Frame Ga) (MoveR after en Frame Ra)B L Ad K Ox Tail)as(x&y&hp&outer&registry&count&W&Eq&Rest).
exists x,y,hp,outer,registry,count;split;[intro A;exact(W(Width A))|].
pose proof(eq_trans Eq Frame)as E.
split;[exact(band_state_frame head after x bs tx msg fence first region tab log buf E Save)|].
split;[exact(Yfa s after x bs tx msg fence first(fun X R0=>proj1(Saved X R0)) (Ya3 after x bs tx msg fence first E))|].
destruct Rest as(A&X&Y&Z&I&J&Q&T&F).
exact(conj A(conj X(conj Y(conj Z(conj I(conj J(conj Q(conj T(eq_trans Exit F))))))))).
Qed.
End QcAg.
Module QcAh.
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
Import QbUA QbkO QbUM QbUI QU QaE QaxT QQ QaL QN Qar Qau QG3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QnA QQm Qc3h Qc9w Qay Qaa.
Import ListNotations.
  Theorem Yhd0 {F}(s t:state 64 F)bs tx floor log kb address lo items hp outer registry count target ret tab buf:mapped s ->YGO s tx floor log kb address lo items hp outer registry count ->Yf7 s bs tab ->88<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->w2n tx<=lo ->w2n tx+72<=w2n address ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address -> (eval s YEw=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/YAI s hp outer target) ->evaluate(Yrp,s)=(Some(panSem.Return ret),t) ->Ypc s t bs tab log buf.
Proof.
intros M(Count&_&Id&Live&Targets&Ptr&Keys&Inner&Floor&Cover&Choice) (_&_&Bt&Tk)Low Gap After EndBuf Lower Before Addr K Table Query Run.
subst address.
pose proof Live as(_&Slot&Base&Al&H&Fit&J&Cap& (Ro&_&Each&_) &_).
assert(OH:w2n(Yq outer)<=w2n hp).
{ pose proof(YRL s hp outer(Yq outer)88(proj1 Ro) (or_introl(conj eq_refl eq_refl)));lia. }
set(post:=(n2w(w2n log+YP):word 64)).
assert(Post:w2n post=w2n log+YP)by(unfold post;rewrite w2n_n2w,N.mod_small;[reflexivity|pose proof(w2n_lt hp);lia]).
set(X:=fun(b:word 64)len=>(b=log/\len=YP) \/(b=bs/\len=w2n log-w2n bs) \/ (b=post/\len=w2n buf-w2n post)).
assert(Size:24<=YP)by(vm_compute;discriminate).
assert(Bounds:forall b len,X b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[[-> ->]|[[-> ->]|[-> ->]]];lia. }
assert(Group:forall r,Ybj s hp r ->w2n tx<=w2n(Yq r) ->Ydc s hp X[r]).
{ intros r R Above;split.
- intros q[<-|[]];split;[exact R|].
intros b len c n Own Seg;pose proof(Yue s hp r c n R Seg).
unfold YU;destruct Own as[[-> ->]|[[-> ->]|[-> ->]]];lia.
- intros q u[<-|[]] [<-|[]]Ne;contradiction. }
assert(Keep:forall b len a,X b len ->YU b len log YP ->YA b len a ->memory t a=memory s a).
{ destruct Choice as[Miss|(r&I&W&Pair)].
- assert(Q:YAI s hp outer target).
{ destruct(Query Miss)as[Early|Q];[left;exact(YgHM s tx hp log kb outer registry target Live Early)|exact Q]. }
destruct(YgrB s t hp log outer target kb ret X[]M H Base Al Fit J Cap Ro Q Table Addr(Group outer(proj1 Ro)ltac:(lia))ltac:(intros q[])Bounds(or_introl(conj eq_refl eq_refl))K Miss Run)as(_&_&_&_&_&_&_&_&_&_&_&_&_&Save&_);exact Save.
- destruct(Each r I)as(Tr&Earlier&_).
pose proof(Floor(Yq r)(ex_intro _ r(conj I(conj eq_refl W))))as Hi.
pose proof(YeIi s hp kb r Al Tr Earlier)as Q.
destruct(YgH2 s t hp log r kb ret X[]M H Fit J Cap Tr Q Pair K(Group r(proj1 Tr)ltac:(lia))ltac:(intros q[])Bounds(or_introl(conj eq_refl eq_refl))Run)as(_&_&_&_&_&_&_&_&_&Save&_);exact Save. }
intros a[Inside|[-> | -> ]].
- apply(Keep post(w2n buf-w2n post));[right;right;auto|unfold YU;lia|unfold YA;lia].
- apply(Keep bs(w2n log-w2n bs));[right;left;auto|unfold YU;lia|unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia].
- apply(Keep bs(w2n log-w2n bs));[right;left;auto|unfold YU;lia|unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia].
Qed.
End QcAh.
Module QcAi.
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
Import list.
Import pan_commonProps.
Import QgW Qbka Qzw QbaK Qat QT QU Qan Qvk Qni QaE QQ Qt5 Qod Qai QJ Qeq QaQ QN Qau QG QaT Qa0 Qd2.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QcAg QcAh Qc9y Qc9z Qc3h Qc9w Qay.
Theorem Yhd1 input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v tab region:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let R:=fun s rows'=>YbK s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in mapped start ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_set_storage)y ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->Yb1 y bs tx ->YcL bs target ->Ya y(strlit "addr")target ->Ya y(strlit "key")kb ->w2n kb+128<=w2n pl ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->evaluate(Yh guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->Yf7 head bs tab ->w2n(YD bs)+64<=w2n log ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf y ->Ypc head z bs tab log buf.
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Addr Arg Kpl Older Above Packet Body Bound Init Gap Room EndBuf Live.
assert(Keys:account_key_phase true y tx target/\Yfm y bs target).
{ destruct Position as[Early|Hi].
- exact(YgTj y bs pl rows n bo arr tx log builder msg fence first target(Yqa y bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gy))) (proj2(proj1(proj2 Gy)))Iy Early).
- split;left;[exact(conj(proj1 Iy)Hi)|exact(conj(proj2 Iy)Hi)]. }
destruct Keys as(Phase&Block).
destruct(Yhcy input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v tab region D Map Sys Path U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Phase Block Addr Arg Body Bound Init Gap ltac:(lia)EndBuf Live)as(en&fin&hp&outer&registry&count&_&Save&Me&Ge&We&A&K&T&Selected&Update&Frame).
destruct(Ygrb head en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo L hp outer registry count target v Me Ge We Selected PL Before After O BA Low Above Position A K T Update)as(Gf&Query).
pose proof Save as(RX&Words).
pose proof RX as(_&_&_&_&_&_&_&_&TF&FM&_).
assert(Lo:88<=w2n bs)by(change(2701132496<=w2n pl)in Sponge;lia).
refine(YIg head en z bs tab log buf Words _).
intros a0 W;rewrite(f_equal(@memory _ _)Frame:memory z=memory fin).
exact(Yhd0 en fin bs tx prior log kb address lo L hp outer registry count target v tab buf Me Selected(YyG head en bs tab log buf Init Words)Lo Gap Room EndBuf ltac:(lia)Older A K T(fun _=>Query)Update a0 W).
Qed.
Theorem Yhd2 input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v tab region:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let R:=fun s rows'=>YbK s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in mapped start ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_set_storage)y ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->Yb1 y bs tx ->Yci y bs tx msg fence first target ->Ya y(strlit "addr")target ->Ya y(strlit "key")kb ->w2n kb+128<=w2n pl ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->evaluate(Yh guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->Yf7 head bs tab ->w2n(YD bs)+64<=w2n log ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf y ->Ypc head z bs tab log buf.
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Addr Arg Kpl Older Above Packet Body Bound Init Gap Room EndBuf Live.
destruct(Yhcz input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v tab region D Map Sys Path U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Position Iy Addr Arg Body Bound Init Gap ltac:(lia)EndBuf Live)as(en&fin&hp&outer&registry&count&_&Save&Keep&Me&Ge&We&A&K&T&Selected&Update&Frame).
pose proof Selected as(_&_&_& (_&Slot&_&_&Ptr&_&_&_& (Ro&_) &_) &_).
pose proof(YgTe en bs tx msg fence first target(Build_record_table 32 20 24 8)hp outer(Ycf y en bs tx msg fence first target Keep Position)ltac:(cbn[tx_rows List.In];tauto)eq_refl(proj2 Slot)Ptr(proj1 Ro))as Query.
pose proof Save as(RX&Words).
pose proof RX as(_&_&_&_&_&_&_&_&TF&FM&_).
assert(Lo:88<=w2n bs)by(change(2701132496<=w2n pl)in Sponge;lia).
refine(YIg head en z bs tab log buf Words _).
intros a0 W;rewrite(f_equal(@memory _ _)Frame:memory z=memory fin).
exact(Yhd0 en fin bs tx prior log kb address lo L hp outer registry count target v tab buf Me Selected(YyG head en bs tab log buf Init Words)Lo Gap Room EndBuf ltac:(lia)Older A K T(fun _=>(or_intror(or_introl(or_intror Query))))Update a0 W).
Qed.
End QcAi.
Module QcAj.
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
Import list.
Import pan_commonProps.
Import Qjn QgW QbvN Qbha Qbhf Qhb QbvJ QbZn Qbkb QbNP Qzw Qbr7 QbhK Qb3 Qt4 Qbhs QbOJ Qba2 QbVI QFt QbNy Qc8g Qr2 Qih Qat QZ QT Qan Qvk Qao Qni QaE QaU QdI QQ Qa9 Qac Qai QJ Qb0 Qeq QY QaL QaQ QN Qau SiteTracker QG Qay Qbx Qd2 Qad.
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
Import QcAe QcAi Qc9y Qc3h.
Theorem Yhd3 sel origin input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target r tab region:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s L=>YbK s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->Ya5 start ws ->Ydg h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Yr2 ev cm kb ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Yg6 h bs target ->YbQ h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhe bs pl bo tx log msg fence items cache -> (Yci h bs tx msg fence first target \/YcL bs target) ->w2n pl+64<=w2n ws ->Ych h ws bs ->Yk9 pl bs msg cache ->Ygg h tx ->YZ h bs tx msg fence first sel ->Yau sel cache ->lo<=w2n stop ->Yf7 head bs tab ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf h ->G h ->R h items ->Ypi origin h bs tx msg ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep Position PW Placed Loc Marks Own Away Packet Init Room EndBuf Initial Gh Rh Reads Older Above Run Good Time.
pose proof(proj1(proj2(proj1 Reads)))as Ih.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose(RM:=YkG bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
refine(Yhcx sel origin input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target r tab region D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After ltac:(lia)BA ltac:(lia)All Safe Ptr Cell Key Cache Sep Position PW Placed Loc Own Away Init ltac:(lia)EndBuf Initial Gh Rh Reads _ Run Good Time).
intros site args x p ls rt v z At Here(Gx&Pins&Mem&Pre)En Body Bound.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
destruct(YSO h x ev cm target kb site args p ls rt M Fr Ev Kb Fit Safe Ptr Cell At Here En)as(-> &Addr&KeyArg).
set(y:=set_locals ls(dec_clock x))in*.
assert(R0:R x items).
{ destruct Position as[Created|Pos].
- destruct(YgmX input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After ltac:(lia)BA ltac:(lia)All Safe Ptr Cell Key Cache Sep Created PW Placed Loc Marks Gh Rh Ih Run Time At Here)as((_&Rows&_) &_);exact Rows.
- destruct(Ygrf input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After ltac:(lia)BA ltac:(lia)All Safe Ptr Cell Key Cache Sep Pos Marks PW Placed Loc Gh Rh Ih Run Time At Here)as(_&Rows&_);exact Rows. }
pose proof(proj1(proj2(proj1 Pins)))as Ix.
pose proof(YeS _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Site.
pose proof(YcW x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl R0)as Ry.
pose proof(YC7 y bs pl rows n bo arr tx prior log kbuf kb address builder msg fence first lo items ltac:(lia)Ry)as Wy.
pose proof(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)as Gy.
pose proof(YdY x y bs tx eq_refl Ix)as Iy.
assert(Result:G z/\Ypi origin z bs tx msg/\ (Yam z bs pl rows n bo arr tx log builder msg fence first ->Ycc y z bs tx msg fence first)).
{ destruct Position as[Position|Pos].
- pose proof(YgmM input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v D Map Sys(reached_trans _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Iy(Ycf h y bs tx msg fence first target(Yfa h x y bs tx msg fence first(Pre(RM x Gx)) (Ya3 x y bs tx msg fence first eq_refl))Position)Addr KeyArg Older Body Bound)as Post.
destruct(YhCm origin input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v D Map Sys(reached_trans _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy(Ycf h y bs tx msg fence first target(Yfa h x y bs tx msg fence first(Pre(RM x Gx)) (Ya3 x y bs tx msg fence first eq_refl))Position) (pinned_frame origin x y bs tx msg eq_refl Pins)Addr KeyArg Older Above Body Bound)as(Gz&Iz).
exact(conj Gz(conj Iz Post)).
- destruct(YhCg origin input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v D Map Sys(reached_trans _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Pos(pinned_frame origin x y bs tx msg eq_refl Pins)Addr KeyArg Older Above Body Bound)as(Gz&Iz).
exact(conj Gz(conj Iz(Ygmw input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v D Map Sys(reached_trans _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Iy Pos Addr KeyArg Older Body Bound))). }
destruct Result as(Gz&Iz&Post).
refine(conj Gz(conj Iz(conj _ _))).
{ pose proof(band_state_frame head x y bs tx msg fence first region tab log buf eq_refl(conj(Pre(RM x Gx)_(proj1 Initial))Mem))as Y.
destruct Position as[Position|Pos].
- exact(Yhd2 input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v tab region D Map Sys(reached_trans _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy(Ycf h y bs tx msg fence first target(Yfa h x y bs tx msg fence first(Pre(RM x Gx)) (Ya3 x y bs tx msg fence first eq_refl))Position)Addr KeyArg Kpl Older Above Packet Body Bound Init Gap Room EndBuf Y).
- exact(Yhd1 input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v tab region D Map Sys(reached_trans _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Pos Addr KeyArg Kpl Older Above Packet Body Bound Init Gap Room EndBuf Y). }
intro Rt;refine(Yfa h x z bs tx msg fence first(Pre(RM x Gx))_).
exact(Yfa x y z bs tx msg fence first(Ya3 x y bs tx msg fence first eq_refl) (Post Rt)).
Qed.
End QcAj.
Module QcAk.
Import Qm0.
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
Import QFe Qjn QLn QgW Qhb Qy7 Qyx Qzw Qbr7 Qb8v QbhK QdU Qb3 Qt4 QbOJ QFt QbNy Qc8h Qr2 Qat QZ QT Qag QZy Qfb QSb Qayy Qayx Qan Qvk QaF Qao QyX Qni QaE Qgy QaxP QdI QQ Qac Qai Qaf Qc0 QJ QaW Qb0 Qaj QY QaxO QaQ QN Qau SiteTracker QG Qay Qbx Qd2.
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
Import QeY QcAb Qc9y QcAj Qc3h Qb3.
Theorem Yhd4 ws cache items input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec a b kb tab region:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->(exists p,reached main sys p head) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->Yh4 s ev rec ->Ydg s bs pl rows n bo arr tx log builder msg fence first ev a b ->Yd2 s bs pl rows n bo arr tx log builder msg fence first ->YcD bs tx msg fence first s ev ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n tx+72<=w2n address ->Ygg s tx ->w2n msg+176<=lo ->YLl s bs tx msg ->FLOOKUP(globals s)Yeo=Some(ValWord kb) ->Ya5 start ws ->w2n pl+64<=w2n ws ->Ych s ws bs ->Yk9 pl bs msg cache ->YbQ s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhe bs pl bo tx log msg fence items cache ->YbK s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->lo<=w2n stop ->Yf7 head bs tab ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf s ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder M Base Sys Path Time U P Sponge Nib HeadPath Kpl PL Fr Gap Live R Ix Loc Gs GapK After O BA LowF Older Marks Above Reads K Work PW Placed Location Prefix Sep Rows Packet Seed Room EndBuf Initial Fetch Run.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfN input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YId input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc0.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YGg;constructor]. }
destruct(YHQ start sys Qc0.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yeo=Some(ValWord kb0)).
{ rewrite(proj2(Yaj _ _ Stable _ _ _ _(YJ _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K in Key;injection Key as<-.
pose proof Loc as(pm0&addr0&P0&C0&K0&L0).
destruct(YFH s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix(ex_intro _ pm0(ex_intro _ addr0(conj P0(conj C0(conj K0 L0))))))as(cm&target&Ptr&Cell&Safe&Account).
destruct HeadPath as(phead&AtHead).
pose proof(Yj3 input ctxt s0 k sys phead head D Sys AtHead)as OriginHead.
assert(KeyHead:FLOOKUP(globals head)Yeo=Some(ValWord kb)).
{ rewrite(proj2(Yaj _ _ Stable _ _ _ _(YJ _ _(proj1 M)_ _ Sys)Keep AtHead));exact Ksys. }
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof Top as Ceiling;change(w2n hp<=scratchStart)in Ceiling.
pose proof(YcS s ev rec(proj1 Live))as Lrec.
set(sel:=fun(_:word 64) (_:N)=>False).
assert(Own:YZ s bs tx msg fence first sel).
{ exact(Yet s bs tx msg fence first sel _(proj1 Initial) (fun _ _ H0=>False_rect _ H0)). }
refine(Yhct 85(or_introl eq_refl)main sys s t ev rec head bs tx msg fence first region tab log buf(proj1(proj1 Live))Path Fetch Ms Fr Gap Lrec Seed(proj2 Order)EndBuf _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yh guestFn_op_sstore)h)in Body.
change(evaluate(Yh guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal(@Yx _)Eq:Yx h=Yx s)as Data.
pose proof(YnF s h bs pl rows n bo arr tx log builder msg fence first ev a b Data(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(Ysb s h ev rec Data Live)as Stack.
pose proof(YcT s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)Yeo=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact K).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yh guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Body))as End;rewrite Eval in End.
destruct Loc as(pm&addr&Ep&Ec&Position&_).
rewrite Ptr in Ep;injection Ep as<-;rewrite Cell in Ec;injection Ec as<-.
unfold Yj in Ptr,Cell;rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
assert(Hm:Ygg h tx)by(exact(proj2(YgP s h tx msg Eq)Marks)).
assert(Mode:Yci h bs tx msg fence first target \/Qni.YcL bs target).
{ destruct Position as[Pos|Created];[now right|left].
exact(Ycf s h bs tx msg fence first target(Ya3 s h bs tx msg fence first Eq)Created). }
exact(Yhd3 sel s input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target r tab region D M Sys Body U P Sponge Nib OriginHead Work Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl Order PL GapK After O BA LowF(fun p u A=>Sk p u(Yaa _ _ _ _ A))Safe Ptr Cell(Yii s h bs target Eq Account)Ch Sep Mode PW(YoJ s h ws bs Eq Placed)Location Hm(Ya3 s h bs tx msg fence first Eq sel Own)ltac:(intros ? ? ? ? H0;contradiction)Packet Seed Room EndBuf(band_state_frame head s h bs tx msg fence first region tab log buf Eq Initial) (Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs) (YcW s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ltac:(pose proof(proj1 Order);lia)After Eq Rows) (pinned_frame s s h bs tx msg Eq(conj Reads(fun _ _=>eq_refl)))Older Above Eval Good End).
Qed.
End QcAk.
Module QcAl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qy7 Qnf Q8M Qbbk Qbbp Qbh9 QbbN QbaT QC8 QbY5 Qat QT Qaw QZy Qan Qcq QaF QaG Qah QaE Qn2 QQ Qbd Qai QJ QN QG Qay Qd2.
Import Qbbt Qbfw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Import BBCopy Qbkl QblH QbiY Qbbt QeD Qy7 QbRx Qnf QbiF QbiL Qbfw Qbie Qbis Qbig Qbip Qbik Qbbp Qbii QC8 QbWV QbmA QcM Qat QT Qaw QZy Qgi Qan Qcq QaF FrameIterationWork QaG Qah QaE Qn2 QfJ QQ Qbd Qai QJ Qab QY QN QG Qay.
Import Qt4 Qc9y Qc3h QcAE Qzw QaJ QcAk QbQw.
Theorem Yhd5 input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb head cell dir floor packet stop region tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in Yem s ->reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybc start pl ->(exists p,reached main sys p head) ->w2n(YD bs)+64<=w2n log ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)Yeo=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->YeW bs tx msg fence first s ->Yf7 head bs tab ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf s ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder Copy Root Site U P Time Sponge Nib HeadPath KeyGap G O BA Low Older Above Len After Key Kpl PL Layout(((B&Xs) &Chain) &_)Joint Fetch Call Saved.
pose proof(YRv s bs pl rows n bo arr tx log builder msg fence first Joint)as ReadFacts.
destruct Joint as(Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf).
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
destruct Layout as(ws&cache&items&Work&PW&Placed&Location&Prefix&Sep&Rows).
intros Seed Room EndBuf Initial.
exact(Yhd4 ws cache items input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec aa ak kb tab region D M Base Root Site Time U P Sponge Nib HeadPath Kpl PL Fr Gap Align L(proj1 Ix) (proj1 Saved ev Ev)G KeyGap After O BA Low Older(proj1(proj2 Saved))Above ReadFacts Key Work PW Placed Location Prefix Sep Rows Len Seed Room EndBuf Initial Fetch Call).
Qed.
Import ListNotations.
Theorem Yhd6 input ctxt s0 k sys lower(x t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab cell dir floor packet stop:let s:=dec_clock x in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybc start pl ->(exists p,reached main sys p head) ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->FLOOKUP(globals x)Yeo=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->YeW bs tx msg fence first x ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbX start x ->Yfh bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->Yli x ->Yf7 head bs tab ->w2n(YD bs)+64<=w2n log ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->YhcK[85;84;60;49;63;59;71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf ->YhcK[84;60;49;63;59;71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf.
Proof.
intros s D start main Sys At U P Time Floor Nib HeadPath G O BA Low Older Above Len Key Kpl PL Read Before After Layout Sep Bank Live Fuel Seed KeyGap LogBuf EndBuf(Fin&Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
destruct(classic(w2n op=85))as[Kind|Ne].
2:{ refine(Disp pc u op Site Fetch Cheap Arith Writers _ Call End Ia).
intros[E|Bad];[apply Ne;auto|exact(Other Bad)]. }
unfold w2w in Fetch;rewrite Kind in Fetch.
assert(Eq:Yl en=Yl x)by reflexivity.
pose proof(Yay _ _ _ _ Site)as Clock.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(Yhd5 input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb head cell dir floor packet stop region tab D(proj1(Yry x en Fuel Eq))Sys(reached_trans _ _ _ _ _ _ At Site)U P Time Floor Nib HeadPath KeyGap(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en Eq G)O BA Low Older Above Len After Key Kpl PL(YjF start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout) (YAR start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq(YtZ start x en Eq Le Bank)Sep) (YpD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live)Fetch Call(Yn6 bs tx msg fence first x en Eq Read)Seed LogBuf EndBuf Ia).
Qed.
End QcAl.
Module QcAm.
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
Import Qjr Qbkl QbYT QbmU Qat QZ QT QU Qcq Qaa QaE QQ QbF Qac Qaq QJ Qls QN Qau SiteTracker Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import extra.
Import alignment.
Import Qbv QYh Qay QcAH QaC Qaa Qc9y Qc9x Qc3h QbWl QeY QbYR Qno Q70 QaQ.
Section Warm.
Context {F:Type}(o:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:state 64 F=>Yn4 o x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Lemma Yhd7 head region tab(h x z:state 64 F)root stack ev rec tail l a b site args body ls rt v:mapped h ->Ycj o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->lreach opcode h site x ->YN site(strlit "warm_address")args ->QJ.entry_call x(strlit "warm_address")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->88<=w2n bs ->YbD x msg ->Yf7 head bs tab ->w2n(YD bs)+64<=w2n log ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf z.
Proof.
intros M B At Here En Run Low(Ord&_) (_&_&Bt&Tk)Gap EndBuf(Own&Old).
destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Ygr o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)as(N&Ix&LF&LH).
destruct(YaM _ _ _ N)as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(Hp&Al&Lim&_).
pose proof(YyA y bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yj y ev 168=Word(Yq a))by(rewrite TA;apply Ybs).
assert(S152:Yj y msg 152=Word(Yq a))by(rewrite TA,(proj1 Links);apply Ybs).
assert(Key:Ya y(strlit "addr")(ev+n2w 240)%w)by reflexivity.
pose proof Lay as(_&_&_&BT&TF&FM&MF&FH&_&_&_&_&Warm&Gr&_).
set(X:=band_owns region bs buf).
set(O:=fun ptr size=>X ptr size \/YS bs pl rows n bo arr tx log builder fence first ptr size).
assert(RO:YZ y bs tx msg fence first O).
{ exact(Yrg y bs tx msg fence first X _(YhI x y bs tx msg fence first X eq_refl Own)RM). }
split.
- refine(Yet z bs tx msg fence first X O _(fun ptr size I=>or_introl I)).
refine(YgLY y z ev a hp _ v bs tx msg fence first O Fr Mx Act S168 Row Hp Lim Key Run S152 Hi ltac:(rewrite Bytes;exact Fit)_ _ _ RO).
+right;left;left;left;split;reflexivity.
+right;left;right;split;reflexivity.
+right;right;split;reflexivity.
- assert(Above:w2n tx<=w2n(Yq a)).
{ rewrite TA,(proj1 Links);change(w2n msg+176<=w2n(Y8(memory y)msg 152))in Ord;lia. }
pose proof(YhcQ y z hp a _ bs tx Mx Hp Lim Row Low ltac:(lia)ltac:(lia)Above(YgPp y z ev a _ v Fr Mx Act S168 Key Run))as Keep.
intros ptr W;rewrite Keep;[exact(Old ptr W)| |].
all:destruct W as[Inside|[-> | -> ]];try rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Warm.
End QcAm.
Module QcAn.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjC Qjr QgW Qbkk Qbkm Qbi2 QGC QdU Qb3 Qih Qat QT QU Qan QaE Qgy QQ Qa9 Qac Qai Qaq QJ Qab QY QN SiteTracker QG.
Import Qbkl.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Import QcA3 QcA2 Qc9z Qc9y Qc3h Qc9w Qay QaL QgS.
Theorem Yhd8 input ctxt s0 k sys(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower bs pl rows n bo arr tx log buf msg fence first head region tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let C:=band_state head bs tx msg fence first region tab log buf in reached QG.entry_call start main sys ->reached main sys opcode h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yf7 head bs tab ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->Yam x bs pl rows n bo arr tx log builder msg fence first ->mapped h ->Ycj o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->Yl h=Yl o ->YcD bs tx msg fence first o ev ->Yal bs tx ->lreach opcode h site x ->YN site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->C x ->C z.
Proof.
intros D start main builder C Sys Hit U P Time Sponge Before After Seed Gap LBuf EndBuf Layout M B Eq Loc Order At Here En Run Bound Old.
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
pose proof(Ycr x y bs pl rows n bo arr tx log builder msg fence first eq_refl Layout)as RM.
destruct(band_state_frame head x y bs tx msg fence first region tab log buf eq_refl Old)as(Own&Pre).
pose proof(YyG head y bs tab log buf Seed Pre)as Sy.
destruct Key as[Sep|New].
- assert(Mode:Yec y bs tx key).
{ destruct Sep as[Low|Hi];[exact(YpH y bs pl rows n bo arr tx log builder msg fence first key I Low)|now left]. }
destruct(Ygl y bs tx key(proj2(proj2 I))Mode)as(Kp&Kb).
destruct(Yhby input ctxt s0 k y z v lower tab buf log region bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Path)U P Run Bound RM Sponge key Kp Kb A Own Sy Gap LBuf EndBuf)as(Rz&Post).
exact(conj Rz(YIg head y z bs tab log buf Pre Post)).
- destruct(YlT y bs tx msg fence first key(Ycf x y _ _ _ _ _ _(Ya3 x y _ _ _ _ _ eq_refl)New)(proj2(proj2 I)))as(Tx&Bl).
destruct(Yhc1 input ctxt s0 k y z v lower tab buf log region bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Path)U P Run Bound RM Sponge key Tx Bl A Own Sy Gap LBuf EndBuf)as(Rz&Post).
exact(conj Rz(YIg head y z bs tab log buf Pre Post)).
Qed.
End QcAn.
Module QcAo.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjC Qbf Qjr Qbkk Qbkm QbYT Qih Qat QT QU Qan Qaa Qah QaE Qgy QQ QbF Qac Qai Qaq QJ QaW QY QN SiteTracker QG Qad.
Import Qbkl.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Import QgS QcAf Qc9y QcAL Qc3h Qay QaL.
Theorem Yhd9 input ctxt s0 k sys(en z:S)ret lower bs pl rows n bo arr tx log buf msg fence first target head region tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let C:=band_state head bs tx msg fence first region tab log buf in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_is_account_alive)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yf7 head bs tab ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->Yam en bs pl rows n bo arr tx log builder msg fence first ->Yd2 en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")target ->(w2n Yy<=w2n target/\w2n target+20<=dimword 64) ->C en ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->C z.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Seed Gap LBuf EndBuf Layout Ix Addr Mode Live Run.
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
assert(Mid:C y).
{ exact(optional_band input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first head region tab buf D(reached_trans _ _ _ _ _ _ Sys At)U P B ltac:(lia)Sponge target(or_introl(conj Kp Kb))eq_refl(Ycr en x bs pl rows n bo arr tx log builder msg fence first eq_refl Layout)Seed Gap LBuf EndBuf(band_state_frame head en x bs tx msg fence first region tab log buf eq_refl Live)). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YI _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdA _(Yb2 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
refine(YhcW head y _ bs tx msg fence first region tab log buf Seed ltac:(lia)EndBuf _ Mid).
refine(conj(f_equal snd Data)(conj Dom(conj Byte _))).
intros q _;exact(f_equal(fun g=>fst g q)Data).
Qed.
Theorem YhdA input ctxt s0 k sys(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower bs pl rows n bo arr tx log buf msg fence first head region tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let C:=band_state head bs tx msg fence first region tab log buf in reached QG.entry_call start main sys ->reached main sys opcode h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yf7 head bs tab ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->Yam x bs pl rows n bo arr tx log builder msg fence first ->mapped h ->Ycj o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->lreach opcode h site x ->YN site(strlit "is_account_alive")args ->QJ.entry_call x(strlit "is_account_alive")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->C x ->C z.
Proof.
intros D start main builder C Sys Hit U P Time Sponge Before After Seed Gap LBuf EndBuf Layout M B At Here En Run Old.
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
exact(Yhd9 input ctxt s0 k sys y z v lower bs pl rows n bo arr tx log buf msg fence first(ev+n2w 240)%w head region tab D Sys(reached_trans _ _ _ _ _ _ Hit Into)U P Time Sponge Before After Seed Gap LBuf EndBuf(Ycr x y bs pl rows n bo arr tx log builder msg fence first eq_refl Layout) (YiT x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)eq_refl(conj Hi Fit) (band_state_frame head x y bs tx msg fence first region tab log buf eq_refl Old)Run).
Qed.
End QcAo.
Module QcAp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbf QT QbMP Qb0c Qav Qd8 QajC QaE QQ Qa9 QdX QfH QdH Qaf Qaq QacZ QJ QbMN Qaj QN Qdm Qay QbMU Qbx Qak QEJ.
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
Import Qac QrW QnA Qaa QaT QUZ Qau Qa0 Qc3h Qc9w QQm Qar.
Theorem YhdB {F}(en caller:state 64 F)bs pl rows n bo arr tx log builder msg fence first root buf:mapped en ->Ybw en bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Yf7 en bs root ->88<=w2n bs ->w2n buf<=w2n tx ->reached clear_storage en YJq caller ->Ypc en caller bs root log buf.
Proof.
intros Map(Ready&Reads&Floor&Linked)Order Key High After(_&_&Bt&Tk)Low EndBuf At.
set(P:=fun s=>Ypc en s bs root log buf).
assert(Same:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Data Dom Byte Old a A;rewrite(f_equal fst Data:memory t=memory s);exact(Old a A). }
assert(Seed:P en)by(intros a A;reflexivity).
assert(Range:forall a,Yhbe bs root log buf a ->w2n bs<=w2n a/\w2n a+8<=w2n tx/\ (w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a)).
{ intros a[Inside|[-> | -> ]];try rewrite Yo by(pose proof(w2n_lt tx);lia);lia. }
assert(Fit:w2n(YD bs)+52<=dimword 64).
{ pose proof(proj2 Order);pose proof(w2n_lt tx);lia. }
assert(Mark:clear_site YJq=true)by(vm_compute;reflexivity).
destruct storage_clear_prefix_checked as(Closed&Prefix).
refine(YdaT clear_storage en P Same Map clear_site in_clear prefix_leaf prefix_callee clear_storage en YJq caller _ _ Closed Prefix(reached_root _ _)Seed At Mark).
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
pose proof(YVj en s p(strlit "htab_set")xs bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here ltac:(vm_compute;reflexivity))as Init.
destruct Init as(Tables&Indexes&Ordered&Links&_).
pose proof(Yeg s z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl(conj Tables(conj Indexes(conj Ordered Links))))as Tz.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(Y2X en z tx(proj1 Map)Entered Ts)as(tab&key&_&Field&T&K&V).
pose proof(YfsN en s p xs(YD bs)ls rt(proj1 Map)Key Fit Visit Here Enter)as Arg.
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(right;right;left;reflexivity).
destruct(YzN z bs pl rows n bo arr tx log builder msg fence first spec tab(proj1 Tz)Member Field)as(hp&row&H&Hi&Id&_&R&_).
pose proof(proj1(proj2(proj2 Tz))spec tab Member Field)as Above.
subst tab.
pose proof(YRL z hp row(Yq row)88 R(or_introl(conj eq_refl eq_refl)))as Top.
set(X:=fun b len=>b=bs/\len=w2n tx-w2n bs).
assert(A:Yau X row).
{ intros b len c n0[-> ->]Seg;pose proof(Yue z hp row c n0 R Seg).
unfold YU;lia. }
intros a B;destruct(Range a B)as(L&U&_).
refine(eq_trans _(Live a B)).
exact(Yk7 z t hp row(YD bs) (n2w 1)ret R H Hi(path_mapped _ _ _ _ Map Entered)T Arg V Run bs(w2n tx-w2n bs)a Low ltac:(lia)ltac:(lia) (proj1(YfH X row)A _ _(conj eq_refl eq_refl))ltac:(unfold YA;lia)).
+unfold key_call in Make;apply bool_decide_spec in Make;subst name.
destruct(YcN s t(strlit "sk_make")xs body ls rt r Code(proj2(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret& ->).
pose proof(Yak s _ _ _ _ _ _ _ _ Code(proj1(proj2 clear_prefix_decls))Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in*.
assert(Entered:reached clear_storage en Yu4 z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
assert(Installed:FLOOKUP(globals z)sk_key=Some(ValWord(YD bs))).
{ rewrite(Ynz en z clear_storage Yu4(or_intror(or_introl eq_refl))(proj1 Map)Entered).
- exact Key.
- do 2 right;left;reflexivity. }
destruct(YjL z t(YD bs)ret Code Installed Fit Run)as(Names&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
intros a B;exact(eq_trans(Words a(proj2(proj2(Range a B))))(Live a B)).
Qed.
End QcAp.
Module QcAq.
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
Import QBK QbVX QbkO Qc3h Qc9w QT QQm QU Qaa QaE QQ QJ QaL QnA QN Qar Qau Qay Qae QcI Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Theorem YhdC {F}(s t:state 64 F)bs(tx:word 64)log hp target key ret tab buf:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->YaR s hp target ->Ya s(strlit "t")(Yq target) ->Ya s(strlit "key")key ->Yf7 s bs tab ->88<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->w2n tx<=w2n(Yq target) -> ((exists val,YAI s hp target key/\Ya s(strlit "value")val/\ evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t)) \/ (exists root start n,mapped start/\reached root start(Yh guestFn_jdel)s/\ FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) /\ evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t))) ->Ypc s t bs tab log buf.
Proof.
intros M H Fit J Cap Tr T K(_&_&Bt&Tk)Low Gap After EndBuf Upper Run.
assert(OH:w2n(Yq target)<=w2n hp).
{ pose proof(YRL s hp target(Yq target)88(proj1 Tr) (or_introl(conj eq_refl eq_refl)));lia. }
set(post:=(n2w(w2n log+YP):word 64)).
assert(Post:w2n post=w2n log+YP)by(unfold post;rewrite w2n_n2w,N.mod_small;[reflexivity|pose proof(w2n_lt hp);lia]).
set(X:=fun(b:word 64)len=>(b=log/\len=YP) \/(b=bs/\len=w2n log-w2n bs) \/ (b=post/\len=w2n buf-w2n post)).
assert(Size:24<=YP)by(vm_compute;discriminate).
assert(Bounds:forall b len,X b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[[-> ->]|[[-> ->]|[-> ->]]];lia. }
assert(Group:forall r,Ybj s hp r ->w2n tx<=w2n(Yq r) ->Ydc s hp X[r]).
{ intros r R Above;split.
- intros q[<-|[]];split;[exact R|].
intros b len c n Own Seg;pose proof(Yue s hp r c n R Seg).
unfold YU;destruct Own as[[-> ->]|[[-> ->]|[-> ->]]];lia.
- intros q u[<-|[]] [<-|[]]Ne;contradiction. }
assert(Keep:forall b len a,X b len ->YU b len log YP ->YA b len a ->memory t a=memory s a).
{ destruct Run as[(val&Q&V&Run)|(root&start&n&Ms&At&N&Run)].
- destruct(Ygs3 s t hp log target key val ret X[]M H Fit J Cap Tr Q T K V(Group target(proj1 Tr)Upper)ltac:(intros q[])Bounds(or_introl(conj eq_refl eq_refl))Run)as(_&_&_&_&_&_&_&_&_&Save&_);exact Save.
- destruct(YgJ8 root start s t hp log target key n ret X[]Ms At H Fit J Cap N Tr T K(Group target(proj1 Tr)Upper)ltac:(intros q[])Bounds(or_introl(conj eq_refl eq_refl))Run)as(_&_&_&_&Save);exact Save. }
intros a[Inside|[-> | -> ]].
- apply(Keep post(w2n buf-w2n post));[right;right;auto|unfold YU;lia|unfold YA;lia].
- apply(Keep bs(w2n log-w2n bs));[right;left;auto|unfold YU;lia|unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia].
- apply(Keep bs(w2n log-w2n bs));[right;left;auto|unfold YU;lia|unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia].
Qed.
End QcAq.
Module QcAr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import alignment.
Import extra.
Import QcAq QgW Qc3h Qc9w QdU QZ QT QHZ QHn QU Qvk QaE QQ Qac QJ Qcv Qwy QY QN Qau QG Qay QaT QdS QbA Qa0.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Definition spec:=Build_record_table 16 20 24 32.
Theorem YhdD(start en s t:S)ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L root buf key:let Rows:=fun x:S=>YbK x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in mapped start ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YP<=w2n tx ->reached QG.entry_call start commit en ->Ya en(strlit "addr")key ->reached commit en jset s ->evaluate(jset,s)=(Some(panSem.Return ret),t) ->Yb6 s tx ->Ycv bs tx msg fence first s key ->Rows s ->Yf7 s bs root ->88<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->Ypc s t bs root log buf.
Proof.
intros Rows M Before Low After At Addr Site Run Fields Read R Seed Base Fit Above EndBuf.
destruct R as(prior& (rn&N&_&D&_& (hp&old&fresh&warm&Lay) &O&_) &_).
pose proof Lay as(H&Al&Lim&_&_&_&_&_&_&Ts&_&Bind&_&Gr&_).
destruct D as(_&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_).
pose proof(proj1(path_mapped _ _ _ _ M At))as Code.
destruct(Yzb en s tx Code Site Ts)as(tab&arg&value&Dom&Slot&T&K&V).
pose proof(Yyw en s key Code Addr Site)as Exact.
change(FLOOKUP(locals s)(strlit "key")=Some(ValWord key))in Exact.
assert(arg=key)by(unfold Ya in K;rewrite Exact in K;now injection K).
subst arg.
assert(Member:List.In spec tx_rows)by(right;now left).
pose proof(Fields spec tab Member Slot)as Bound.
destruct(O hp rn H N 16(or_introl eq_refl))as(r&Sr&Tr&_).
assert(Ar:Yq r=tab)by(rewrite Slot in Sr;injection Sr;auto).
subst tab.
refine(YhdC s t bs tx log hp r key ret root buf(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ At Site))H Lim J Cap Tr T K Seed Base Fit Above EndBuf ltac:(lia) (or_introl(ex_intro _ value(conj _(conj V Run))))).
destruct Read as[Sep|Created].
2:{ left;right;exact(YgTe s bs tx msg fence first key spec hp r Created Member eq_refl Slot H(proj1 Tr)). }
destruct(Ybo s tx tx_rows fresh spec Bind Member)as(pre&actual&post&Ord& (Field&Bytes&_)).
assert(I:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Ord;apply in_elt).
assert(r=actual)by(apply(Ya8 s hp hp r actual(proj1 Tr)(proj1(proj1 Gr actual I)));pose proof(proj2 Field)as B;change(Yj s tx 16=Word(Yq actual))in B;rewrite Slot in B;now injection B).
subst actual;change(Yav r=20)in Bytes.
destruct Sep as[Small|High].
- left;right;pose proof Tr as((_&_&_&_&_&_&_&End&pos&_&_&_&Layout&_) &_).
assert(SmallKey:w2n key+Yav r+7<=w2n(Yq r))by lia.
exact(proj2(YdB0 s(Yq r)hp _ _ _ pos _ key _ _ Layout End Al(or_introl SmallKey))).
- right;rewrite Bytes;exact High.
Qed.
Theorem YhdE(start s t:S)ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L root buf key:mapped start ->reached QG.entry_call start(Yh guestFn_jdel)s ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->Ya s(strlit "t")address ->Ya s(strlit "key")key ->YbK s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->Yf7 s bs root ->88<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->w2n tx<=w2n address ->Ypc s t bs root log buf.
Proof.
intros M At Run T K(prior& (rn&N&_&D&_) &_)Seed Base Fit Above EndBuf Floor.
destruct D as(hp&outer&registry&_&_&Id& (_&_&_&_&H&Lim&J&Cap& (Tr&_) &_) &_).
subst address.
exact(YhdC s t bs tx log hp outer key ret root buf(path_mapped _ _ _ _ M At)H Lim J Cap Tr T K Seed Base Fit Above EndBuf Floor(or_intror(ex_intro _ _(ex_intro _ _(ex_intro _ rn(conj M(conj At(conj N Run)))))))).
Qed.
End QcAr.
Module QcAs.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbf QZY Qjn QbZL QgW QEF QbfH QdU QFt QbNy QFw QZ QT QHn QbMQ QU Qvk QaE QQ Qa9 Qac QE4 QJ Qeq Qab Qaj QeP QbMW QbMV QaL QN8 QN Qau QG Qay Qbx QaT Qae QdS QkR Qa0 QEJ.
Open Scope N_scope.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:FLOOKUP Yi(strlit "jset")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\ FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi arithmetic_reader.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qc9z QcAr Qc9w Qc3h.
Theorem YhdF(start en t:S)floor kbuf address lo L ws item kb bs pl rows n bo arr tx log builder msg fence first ret ca root buf:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in let Rows:=fun x:S=>YbK x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in let Cache:=fun x:S=>YbQ x ws item kb bs pl rows n bo arr tx log builder msg fence first in mapped start ->reached QG.entry_call start commit en ->88<=w2n log ->88<=w2n ws ->w2n ws+40<=w2n bs ->Yhe bs pl bo tx log msg fence L item ->Rows en ->Cache en -> (forall u v value,reached commit en clear_storage u ->R u ->Yb1 u bs tx ->Yb6 u tx -> (forall spec,List.In spec tx_rows ->Ygq u tx spec) ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs)) ->Rows u ->Cache u ->evaluate(clear_storage,u)=(Some(panSem.Return value),v) ->Yf7 u bs root ->Rows v/\Cache v/\Ypc u v bs root log buf) ->mapped en ->R en ->Yb1 en bs tx ->Yb6 en tx -> (forall spec,List.In spec tx_rows ->Ygq en tx spec) ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->Ya en(strlit "addr")ca ->Ycv bs tx msg fence first en ca ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->Yf7 en bs root ->88<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->Ypc en t bs root log buf.
Proof.
intros R Rows Cache M At Low Base Span Gap R0 C0 Clear Map Ready Reads Floor Links Order Key Before After Log Cap Addr CK Run Seed BsLow GapKey Above EndBuf.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st/\Yb1 st bs tx/\Yb6 st tx/\ (forall spec,List.In spec tx_rows ->Ygq st tx spec) /\ Ycv bs tx msg fence first st ca/\Rows st/\Cache st/\Ypc en st bs root log buf).
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked&Read&Ru&Cu&Bu);split.
- exact(Yzr u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YFt u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+split.
*apply(Yh7 u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
*split.
{ intros spec Member;exact(YCm u v tx spec Data Dom Byte(Linked spec Member)). }
split.
{ destruct Read as[K|K];[now left|right].
refine(Ycf u v _ _ _ _ _ _ _ K).
intros X H;exact(proj1(proj2(Yuh u v bs tx msg fence first Data Dom Byte)X H)). }
assert(G:globals v=globals u)by exact(f_equal snd Data).
assert(E:memory v=memory u)by exact(f_equal fst Data).
split.
{ pose proof Ru as(prior& (rn&_&_&_&_& (hp&old&fresh&warm&H&A&Max&_) &_) &_).
refine(Yxr u v hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Ru _ _ Before After).
- constructor;[exact H|unfold Yn;rewrite G;exact H|exact A|exact(conj(N.le_refl _)Max)|now rewrite G|now rewrite G|exact Dom|exact Byte|].
intros;now rewrite E.
- intros;now rewrite G. }
split;[|intros q B;rewrite E;exact(Bu q B)].
refine(YyK ws item kb bs pl rows n bo arr tx log builder msg fence first u v _ _ Dom Byte _ Cu).
all:intros;first[now rewrite G|now rewrite E]. }
assert(Writers:Yx5 commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same(Yl u)u eq_refl eq_refl eq_refl Inv)as(Tables&Indexes&Ordered&Linked&Read&Ru&Cu&Bu).
pose proof(Ynz en u commit body(or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|do 3 right;left;reflexivity]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbN)))by(rewrite Bind;[exact Cap|do 4 right;left;reflexivity]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
destruct(Ygs9 start en u v value bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb ca M Before Low After At Addr Visit Eval Ordered Read Ru Base Span Cu Gap)as(Rv&Cv&_).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
pose proof(YhdD start en u v value bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L root buf ca M Before Low After At Addr Visit Eval Ordered Read Ru(YyG _ _ _ _ _ _ Seed Bu)BsLow GapKey Above EndBuf)as Bw.
pose proof(YIg _ _ _ _ _ _ _ Bu Bw)as Bv.
destruct Read as[Sep|Created].
+assert(Supported:forall z hp row key,Ya u(strlit "key")key ->reached jset u(Yh guestFn_htab_set)z ->Yn z hp ->Yj z tx 16=Word(Yq row) ->Ybj z hp row ->Ya z(strlit "key")key ->Yav row=20 ->w2n tx+72<=w2n(Yq row) ->YOB z hp row key).
{ intros z hp row key Arg _ _ _ _ _ Width Lower.
pose proof(Yyw en u ca Code Addr Visit)as Exact.
change(FLOOKUP(locals u)(strlit "key")=Some(ValWord ca))in Exact.
assert(key=ca)by(unfold Ya in Arg;rewrite Exact in Arg;now injection Arg).
subst key;left;rewrite Width;destruct Sep as[Small|High];[left;left;lia|right;exact High]. }
destruct(YfsT en u v bs pl rows n bo arr tx log builder msg fence first value Map Tables Indexes Ordered Linked Before After J C Visit Supported Eval)as(New&NewIndexes&NewOrder&NewLinks&_).
exact(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(conj(or_introl Sep)(conj Rv(conj Cv Bv))))))).
+destruct(Ygft en u v bs pl rows n bo arr tx log builder msg fence first value ca Map Tables Indexes Ordered Linked Before After J C Visit Addr Created Eval)as(New&NewIndexes&NewOrder&NewLinks&Own&_).
exact(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(conj(or_intror(Ycf u v _ _ _ _ _ _ Own Created))(conj Rv(conj Cv Bv))))))).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YD bs)))by(rewrite Bind;[exact Key|do 2 right;left;reflexivity]).
destruct(Y6g u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)as(New&NewIndexes&NewOrder&NewLinks&Keep&KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
destruct(Clear u v value Visit Tables Indexes Ordered Linked K Ru Cu Eval(YyG _ _ _ _ _ _ Seed Bu))as(Rv&Cv&Bw).
split;[|exact(conj Rv(conj Cv(YIg _ _ _ _ _ _ _ Bu Bw)))].
destruct Read as[Sep|Created];[now left|right].
refine(Ycf u v _ _ _ _ _ _ _ Created).
intros X H;exact(proj1(proj2(YgSL u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)X H)). }
destruct(Y18 en t ret P Code Same Writers Run(conj Ready(conj Reads(conj Floor(conj Links(conj CK(conj R0(conj C0(fun q _=>eq_refl)))))))))as(_&_&_&_&_&_&_&Result).
exact Result.
Qed.
End QcAs.
Module QcAt.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbNu Qjn Qbkw Qbkz Qbl0 QPE QdU QbNy Qat QZ QT QT4 QbMP QU Qvk QaE QQ Qa9 Qac QJ Qab Qaj QY QN Qdm QG Qay QbMU Qbx QaT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Import Qc9z QcAp Qc3h Qc9w QcAr.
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
  Theorem YhdG start u t ret L ws item kb root:mapped start ->reached QG.entry_call start clear_storage u ->88<=w2n ws ->w2n ws+40<=w2n bs ->Yhe bs pl bo tx log msg fence L item ->Yal bs tx ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Tables u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs)) ->Rows L u ->Cache ws item kb u ->evaluate(clear_storage,u)=(Some(panSem.Return ret),t) ->Yf7 u bs root ->88<=w2n bs ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->Ypc u t bs root log buf.
Proof.
intros M Visit Base Span Gap Order KeyGap After Init Key Ru Cu Run Seed Low Above EndBuf.
pose proof(path_mapped _ _ _ _ M Visit)as Map.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
set(P:=fun x:S=>Rows L x/\Cache ws item kb x).
assert(Same:forall a b:S,Yx b=Yx a ->memaddrs b=memaddrs a ->be b=be a ->P a ->P b).
{ intros a b Data Dom Byte(Ra&Ca);split.
- refine(Yzk a b bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Before After _ Ra).
exact(conj(f_equal snd Data)(conj Dom(conj Byte(fun c _=>f_equal(fun m=>m c)(f_equal fst Data))))).
- exact(YfwK a b ws item kb bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Ca). }
destruct(Yfsb u t ret(proj1 Map)Run)as[Early|(caller&z&last&value&At&Seen&Entry&Eval&Exit)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
intros q B;now rewrite(f_equal fst Early:memory t=memory u).
- assert(Pre:P caller).
{ refine(YgsT u caller bs pl rows n bo arr tx log builder msg fence first first(n2w 0)address lo L ws item kb Map Init Order Key KeyGap After Ru Cu At _).
intros x y rv tab Entered Tx Field T K V Rx Cx Step.
exact(YgsS x y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ws item kb tab rv(path_mapped _ _ _ _ Map Entered)Order After Tx Field T K V Rx Cx Step). }
destruct(Same caller z(f_equal(@Yx _)Entry)(f_equal memaddrs Entry)(f_equal be Entry)Pre)as(Rz&Cz).
pose proof Init as(Ready&Reads&Floor&Links).
destruct(YVj u caller YJq(strlit "jdel")Y8J bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At ltac:(split;reflexivity)ltac:(vm_compute;reflexivity))as(R&Indexes&Ordered&Linked&Whole&Scratch&Message).
pose proof(Yeg caller z _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)Entry)(f_equal memaddrs Entry)(f_equal be Entry) (conj R(conj Indexes(conj Ordered Linked))))as Tz.
assert(Eq:Yj z tx 32=Yj u tx 32).
{ change(Yj(Yl z)tx 32=Yj u tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)). }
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
pose proof(YhdB u caller bs pl rows n bo arr tx log builder msg fence first root buf Map Init Order Key KeyGap After Seed Low EndBuf At)as Bc.
assert(Bz:Ypc u z bs root log buf).
{ intros q B;rewrite(f_equal(@memory 64 _)Entry:memory z=memory caller);exact(Bc q B). }
pose proof(YhdE start z last value bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L root buf addr M Path Eval T K Rz(YyG _ _ _ _ _ _ Seed Bz)Low KeyGap Above EndBuf ltac:(lia))as Bl.
intros q B;rewrite(f_equal(@memory 64 _)Exit:memory t=memory last).
exact(eq_trans(Bl q B)(Bz q B)).
Qed.
Import QcAs Qbl1.
Theorem YhdH start u t ret ca L ws item kb root:mapped start ->reached QG.entry_call start commit u ->88<=w2n ws ->w2n ws+40<=w2n bs ->Yhe bs pl bo tx log msg fence L item ->Yal bs tx ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Tables u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs)) ->Rows L u ->Cache ws item kb u ->Ya u(strlit "addr")ca ->Ycv bs tx msg fence first u ca ->evaluate(commit,u)=(Some(panSem.Return ret),t) ->Yf7 u bs root ->88<=w2n bs ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->Ypc u t bs root log buf.
Proof.
intros M Visit Base Span Gap Order High After(RM&Index&Floor&All)Key Ru Cu Arg Read Run Seed Low Above EndBuf.
pose proof Ru as(_& (_&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
pose proof Dir as(_&_&_&_&_&_&J&Cap&_).
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
refine(YhdF start u t first(n2w 0)address lo L ws item kb bs pl rows n bo arr tx log builder msg fence first ret ca root buf M Visit ltac:(lia)Base Span Gap Ru Cu _(path_mapped _ _ _ _ M Visit)RM Index Floor All Order Key Before After J Cap Arg Read Run Seed Low High Above EndBuf).
intros x y v Site R I F Links Installed Rx Cx Eval Sx.
destruct(YgsV bs pl rows n bo arr tx log buf address msg fence first lo start x y v L ws item kb M(reached_trans _ _ _ _ _ _ Visit Site)Base Span Gap Order High After(conj R(conj I(conj F Links)))Installed Rx Cx Eval)as(Ry&Cy).
refine(conj Ry(conj Cy _)).
exact(YhdG start x y v L ws item kb root M(reached_trans _ _ _ _ _ _ Visit Site)Base Span Gap Order High After(conj R(conj I(conj F Links)))Installed Rx Cx Eval Sx Low Above EndBuf).
Qed.
End Loss.
End QcAt.
Module QcAu.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics.
Import Qjn QbYE QbZG QbYB Qbi5 QgW Qbi7 Qbl1 Qbl2 Qbkk Qbfi Qbkm QTd Qfk QdU QbYA QbZK QE2 Qb3 QC8 Q0u Qbl4 QFw QFh Qat QT QD4 QU QcK Qan Qah Qvg Qni QaE QQ QbO Qa9 QfH Qac Qai QdH Qaf QJ Qb0 QY QN Qdm QG Qay Qbx Qak QEJ QbMY Q2A Qbkl.
Open Scope N_scope.
Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).
Local Example get_declaration:FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\YeV get=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import QaG QbWZ Qae QcAt QcA2 QcA3 Qc9z Qc9y Qc9w Qc3h Qc9x QaQ Qgy QjC Qaa QgW.
Theorem YhdI input ctxt initial k sys origin en fin value lower buf address lo kb bs pl rows n bo arr tx log msg fence first sender recipient root region:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let Step:=fun y=>Yn4 origin y bs pl rows n bo arr tx log buf address msg fence first lo kb in let R:=fun s=>Ybw s bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call start main sys ->reached main sys move en ->storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n(YD bs)+64<=w2n log ->Step en ->R en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->w2n YG<=w2n bs ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient -> (YcL bs sender \/Yci en bs tx msg fence first sender) -> (YcL bs recipient \/Yci en bs tx msg fence first recipient) ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)) ->YfW origin bs pl rows n bo arr tx log buf address msg fence first lo -> (exists ev,YE origin ev) ->Yf7 en bs root ->88<=w2n bs ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->YZ en bs tx msg fence first(band_owns region bs buf) ->YZ fin bs tx msg fence first(band_owns region bs buf) /\ Ypc en fin bs root log buf.
Proof.
intros D start main builder Step R Sys FromSys Layout High Initial Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Good(ev&Ev)Seed0 BaseBs Above EndBuf Rt.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys FromSys)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>Ypc en x bs root log buf/\ Step x/\ R x/\ YMX en x bs tx msg fence first).
assert(Range:forall addr,YcL bs addr ->YoB tx addr).
{ pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&Al&Max&BsTx&_).
intros addr[Older|Upper];[left;lia|right;exact Upper]. }
assert(Work:forall ws item,Qjn.YbQ origin ws item kb bs pl rows n bo arr tx log builder msg fence first ->Qb0.Ya5 start ws).
{ intros ws item Prefix;destruct Layout as(w&row&_&W&_&_&_&C&_).
destruct(live_cache_unique origin ws item w row(proj1 Prefix)(proj1 C))as(-> & ->);exact W. }
assert(Done:P fin).
2:{ destruct Done as(Band&_&_&W);exact(conj(proj1(proj2 W _ Rt))Band). }
apply(Ygsb en fin P value M(conj(fun q _=>eq_refl)(conj Initial(conj Live(Yuh en en bs tx msg fence first eq_refl eq_refl eq_refl)))));[| | | | |exact Whole].
- intros x y Same Domain Byte(Bx&Old&Tables&Word);split.
{ intros a A;rewrite(f_equal fst Same:memory y=memory x);exact(Bx a A). }
split.
{ apply(Y98 origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y);[|exact Old].
exact(conj(f_equal snd Same)(conj Domain(conj Byte(fun a _=>f_equal(fun p=>fst p a)Same)))). }
split.
+exact(Yeg x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+exact(YEz en x y bs tx msg fence first Word(Yuh x y bs tx msg fence first Same Domain Byte)).
- intros x(_&_& (Tables&_) &_);destruct Tables as(hp&old&fresh&warm&Ptr&Al&Max&_);exists hp;auto.
- intros x y hp top Mx My(Bx&Old& (Tables&Idx&Floor&Links) &Word)Frame Upper Keys;split.
{ intros a A;destruct Frame as[Ptr Pt Al Span Bg Tg Dom Byte Below].
destruct Tables as(hp' &os&fs&wm&Ptr' &_&_&_&TF&FM&MF&FH&_).
unfold Yn in Ptr,Ptr';rewrite Ptr in Ptr';injection Ptr' as<-.
destruct Seed0 as(_&_&Bt&Tk).
rewrite Below;[exact(Bx a A)|].
destruct A as[Inside|[-> | -> ]];try rewrite Yo by(pose proof(w2n_lt tx);lia);lia. }
split.
{ intros ws item L Placed Gap Seed Prefix.
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows&Cache).
destruct Frame as[Ptr Pt Al Span Bg Tg Dom Byte Below].
exact(fresh_layout x y hp top bs pl rows n bo arr tx log buf msg fence first address lo L ws item kb(@Build_fresh_output _ _ _ _ _ Ptr Pt Al Span Keys Dom Byte(fun a _=>Below a)Upper)Sponge(proj1(Work ws item Prefix))Before After Rows Cache). }
split.
+exact(Ysn x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame).
+pose proof(Ysn x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame)as Post.
refine(YEz en x y bs tx msg fence first Word(conj _(Yxq x y bs tx msg fence first hp top Frame))).
destruct Frame as[Ptr Pt Al Span _ _ Dom Byte Early].
refine(Y7d x y tx msg hp top Ptr Pt(proj1 Span)Dom Byte(marked_links x tx Links)_).
exact(YgP6 x y bs pl rows n bo arr tx log builder msg fence first hp Tables(proj1 Post)Ptr Dom Byte(fun a _=>Early a)).
- intros site args Here x body ls rt r y At(Bx&Old&Tables&Word)Enter Run Flow.
pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(YcN x y get args body ls rt r C(proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs&_&Lookup&_);pose proof(Yak x _ _ _ _ _ _ _ _ C(proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in*.
pose proof(YbI _ _ _ _ _ _ _ _ _ At Here Enter)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Root Seen)as Visit.
pose proof(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ Seen Whole Run))as Time.
pose proof(Yeg x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tz.
assert(Oz:Ycc en z bs tx msg fence first).
{ intros X V;exact(Ya3 x z _ _ _ _ _ eq_refl X(proj1(proj2 Word X V))). }
assert(Case:exists key,Ya z(strlit "addr")key/\ (YcL bs key \/Yci z bs tx msg fence first key)).
{ destruct(YPS en z sender recipient(proj1 M)Seen Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(Ycf en z _ _ _ _ _ _ Oz K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(Ycf en z _ _ _ _ _ _ Oz K)]. }
destruct Case as(key&Addr&Safe).
assert(Out:R y/\YMX z y bs tx msg fence first).
{ destruct Safe as[K|K].
- split.
+exact(proj1(YXe input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v D Visit Releases Saved Tz Addr K Sponge Run Time)).
+exact(conj(YgSD input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key D Visit Releases Saved Run Time Sponge Addr K Tz) (Y9Q input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key D Visit Releases Saved Run Time Sponge Addr K Tz)).
- exact(YgnL input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key D Visit Releases Saved Run Time Sponge Addr K Tz). }
split.
{ assert(Bz:Ypc en z bs root log buf)by exact Bx.
pose proof(YyG _ _ _ _ _ _ Seed0 Bz)as Sz.
pose proof(Oz _ Rt)as Rz.
pose proof(proj1 Tz)as RM.
pose proof(proj1(proj2 Tz))as Ix.
apply(YIg en z y bs root log buf Bz).
destruct Safe as[Sep|New].
- assert(Mode:Yec z bs tx key).
{ destruct Sep as[Small|Hi];[exact(transfer_low_key z bs pl rows n bo arr tx log builder msg fence first key(conj RM Ix)Small)|now left]. }
destruct(Ygl z bs tx key Ix Mode)as(Kp&Kb).
exact(proj2(Yhby input ctxt initial k z y v lower root buf log region bs pl rows n bo arr tx log builder msg fence first D Visit Releases Saved Run Time RM Sponge key Kp Kb Addr Rz Sz High ltac:(lia)EndBuf)).
- destruct(YlT z bs tx msg fence first key New Ix)as(Tx&Bl).
exact(proj2(Yhc1 input ctxt initial k z y v lower root buf log region bs pl rows n bo arr tx log builder msg fence first D Visit Releases Saved Run Time RM Sponge key Tx Bl Addr Rz Sz High ltac:(lia)EndBuf)). }
split.
{ intros ws item L Placed Gap Seed Prefix.
destruct(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x z eq_refl Old ws item L Placed Gap Seed Prefix)as(Rows&Cache).
exact(YgsZ input ctxt initial k sys z y v lower ws item kb bs pl rows n bo arr tx log buf address msg fence first lo L key D Sys(reached_trans _ _ _ _ _ _ FromSys Seen)Releases Saved Run Time(Work ws item Prefix)Sponge Before After Tz Addr Safe Rows Cache). }
exact(conj(proj1 Out)(YEz en x y bs tx msg fence first Word(YEz x z y bs tx msg fence first(Yuh x z bs tx msg fence first eq_refl eq_refl eq_refl)(proj2 Out)))).
- intros u last rv Seen(Bu&Old&Ready&Word)Run.
assert(Lift:forall key,YcL bs key \/Yci en bs tx msg fence first key ->YoB tx key \/Yci u bs tx msg fence first key).
{ intros key[K|K];[left;exact(Range key K)|right;exact(Ycf en u _ _ _ _ _ _(fun X V=>proj1(proj2 Word X V))K)]. }
destruct(YgnO en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready Sender Recipient(Lift _ SenderRange) (Lift _ RecipientRange)Order Buffer Before After Log Cap Seen Run)as(New&Upper).
assert(Both:Ypc u last bs root log buf/\Step last).
{ pose proof(Ynz en u move(Yh guestFn_modify_state_commit) (or_intror(or_intror eq_refl))(proj1 M)Seen)as Bind.
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YD bs)))by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(Addr:exists key,Ya u(strlit "addr")key/\Ycv bs tx msg fence first u key).
{ destruct(YL7 en u sender recipient(proj1 M)Sender Recipient Seen)as[From|To].
- exists sender;split;[exact From|];destruct SenderRange as[K0|K0];[now left|right;exact(Ycf en u _ _ _ _ _ _(fun X V=>proj1(proj2 Word X V))K0)].
- exists recipient;split;[exact To|];destruct RecipientRange as[K0|K0];[now left|right;exact(Ycf en u _ _ _ _ _ _(fun X V=>proj1(proj2 Word X V))K0)]. }
destruct Addr as(key&A&Read).
split.
{ destruct(Y9A origin bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Good Ev)as(ws&item&L&Placed&Gap&Rest&Prefix).
destruct(Ylq origin ws bs item(proj1 Prefix)Placed)as(Base&Span).
destruct(Old ws item L Placed Gap Rest Prefix)as(Rows&Cache).
exact(YhdH bs pl rows n bo arr tx log buf address msg fence first lo start u last rv key L ws item kb root Map(reached_trans _ _ _ _ _ _ Root Seen)Base Span(proj1 Gap)Order High After Ready K Rows Cache A Read Run(YyG _ _ _ _ _ _ Seed0 Bu)BaseBs Above EndBuf). }
intros ws item L Placed Gap Seed Prefix.
destruct(Old ws item L Placed Gap Seed Prefix)as(Rows&Cache).
destruct(Ylq origin ws bs item(proj1 Prefix)Placed)as(Base&Span).
exact(commit_layout bs pl rows n bo arr tx log buf address msg fence first lo start u last rv key L ws item kb Map(reached_trans _ _ _ _ _ _ Root Seen)Base Span(proj1 Gap)Order High After Ready K Rows Cache A Read Run). }
split;[exact(YIg en u last bs root log buf Bu(proj1 Both))|split;[exact(proj2 Both)|]].
exact(conj New(YEz en u last bs tx msg fence first Word Upper)).
Qed.
End QcAu.
Module QcAv.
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
Import QCN Qjr Qbkk Qbkm QA3 QIJ QIh QdU Qb3 QC8 Qbl5 Qih Qgf QeB Qat QT Qag QU Qaw Qan QaF QaV Qah Qa8 Qni QaE Qxn Qce Qbg QQ Qa9 Qac Qai Qdh Qaf Qaq QsM QJ Qab Qaj QY QN Qdm SiteTracker QG Qay Qbx.
Import Qbkl.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Import QcAu Qc9y Qc9z Qc9w Qc3h QbWZ QaG.
Theorem YhdJ input ctxt s0 k sys origin address lo kb lower en v t bs pl rows n bo arr tx log buf msg fence first sender recipient anchor region tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let Step:=fun y=>Yn4 origin y bs pl rows n bo arr tx log buf address msg fence first lo kb in reached QG.entry_call start main sys ->reached main sys move en ->storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(move,en)=(Some(panSem.Return v),t) ->lower<=clock t ->Ybw en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Ycv bs tx msg fence first en sender ->YcL bs recipient ->Step en ->YfW origin bs pl rows n bo arr tx log buf address msg fence first lo -> (exists ev,YE origin ev) ->Yf7 anchor bs tab ->88<=w2n bs ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->band_state anchor bs tx msg fence first region tab log buf en ->band_state anchor bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder Step Sys Site Layout U P Whole Cut Live Journal Sender Recipient SR RR Old Packet Ev Seed Low Above EndBuf(Own&Bx).
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Pro.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct ProofBatch0087.QsM.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Good move_initialized Pro)as(q&st&Q&Init&Path).
pose proof(Yc3 Yd7 _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YJ _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YBH input ctxt s0 k st move en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yaj _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yaj _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YGr input ctxt s0 k st D Init)as(sk&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(Yz5 start st M(Yab _ _ _ D)Init)as(buf' &log' &stop& (_&JJ&Cap&_) &_).
assert(AboveKey:w2n block+80<=w2n(YD block))by(apply YlJ;lia).
assert(Order:Yal block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YD block)))by(rewrite(proj2(Yaj _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yaj _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbN)))by(rewrite(proj2(Yaj _ _ CK _ _ _ _ C CapStable Path));exact Cap).
destruct(YhdI input ctxt s0 k sys origin en t v lower buf address lo kb block pl rows n bo arr tx j msg fence first sender recipient tab region D Sys Site Layout AfterKey Old Live U P Whole Cut Sponge Sender Recipient SR(or_introl RR)Order Buf Before BeforeTx Log Cap0 Packet Ev(YyG _ _ _ _ _ _ Seed Bx)Low Above EndBuf Own)as(Rt&Post).
exact(conj Rt(YIg _ _ _ _ _ _ _ Bx Post)).
Qed.
Theorem YhdK input ctxt initial k address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower anchor region tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let Step:=fun y=>Yn4 s y bs pl rows n bo arr tx log buf address msg fence first lo kb in storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->reached QG.entry_call boot main start ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped start ->reached main start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->Ycj s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcD bs tx msg fence first s ev ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybw s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->reached main start opcode h ->Yl h=Yl s ->lreach opcode h site x ->YN site(strlit "move_ether")args ->QJ.entry_call x(strlit "move_ether")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Step x ->YfW s bs pl rows n bo arr tx log buf address msg fence first lo ->Yf7 anchor bs tab ->88<=w2n bs ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->band_state anchor bs tx msg fence first region tab log buf x ->band_state anchor bs tx msg fence first region tab log buf z.
Proof.
intros D boot main builder Step Layout Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old Good Seed Low Above EndBuf Band.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yeg s h bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Init)as Ih.
destruct(YgnH input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower D Sys Hit U P Mh Eq(Ygr s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)Loc Floor Order Time Ih At Here)as(Ix&key&Sender&SR&Recipient&RR& ->).
pose proof(Yaa _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ Mh Path)as Mx.
pose proof(YeS _ _ _ _ _ _ _ _ _ Path Here En)as Into.
assert(Jx:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ assert(Keep:keeps_key(strlit "journal")Ydu opcode=true)by(vm_compute;reflexivity).
rewrite(proj2(Yaj _ _(proj2(proj1 journal_globals_fixed))_ _ _ _(proj1 Mh)Keep Path)).
exact(eq_trans(f_equal(fun st=>FLOOKUP(globals st)(strlit "journal"))Eq)Journal). }
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Sender,Recipient;rewrite Sender,Recipient in Read.
destruct(FLOOKUP(locals x)(strlit "bal"))as[amount|]eqn:A in Read;[injection Read as<-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_move_ether,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
exact(YhdJ input ctxt initial k start s address lo kb lower y v z bs pl rows n bo arr tx log buf msg fence first key(ev+n2w 240)%w anchor region tab D Sys(reached_trans _ _ _ _ _ _ Hit Into)Layout U P Call Bound(Yeg x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)Jx eq_refl eq_refl(YgU x y bs tx msg fence first key(Ya3 x y bs tx msg fence first eq_refl)SR)RR(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x y eq_refl Old)Good(ex_intro _ ev(proj1(proj1(proj1(proj2(proj2 B))))))Seed Low Above EndBuf(band_state_frame anchor x y bs tx msg fence first region tab log buf eq_refl Band)).
Qed.
End QcAv.
Module QcAw.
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
Import Qjr Qc9y Qbkl QBG QbZ3 Qbl7 Qbl8 QbXG QbYL QbWZ Qc3h Qc9w QbiB QdU Qb3 QbiJ QC8 Qih Qat QZ QT Qag Qcl Qan QaF Qaa QfI QaG Qah QaE QQ Qa9 QbF Qac Qai Qaq QJ Qab QY QN Qdm SiteTracker QG Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Theorem YhdL input ctxt initial k address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower head region tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let Step:=fun y=>Yn4 s y bs pl rows n bo arr tx log buf address msg fence first lo kb in storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfW s bs pl rows n bo arr tx log buf address msg fence first lo ->reached QG.entry_call boot main start ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped start ->reached main start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->Ycj s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcD bs tx msg fence first s ev ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybw s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->reached main start opcode h ->Yl h=Yl s ->lreach opcode h site x ->YN site(strlit "emit_transfer_log")args ->QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yf7 head bs tab ->w2n(YD bs)+64<=w2n tx ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf s ->band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf z.
Proof.
intros D boot main builder Step Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Seed Low EndBuf(R&_) (Rx&Old).
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:YcC s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaM _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YE h ev)by(unfold YE;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(YKY input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDK h x site args At Here))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YGV s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ guestAst _ initial D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yaa _ _ _ _ At)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeS _ _ _ _ _ _ _ _ _ Trail Here En)as Into.
pose proof(eq_trans(proj2(Yaj _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Ywi Trail))Eh)as Ex.
destruct En as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Ygsf input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDK h x site args At Here))as Rel.
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit Into))as Path.
pose proof(proj1(proj1 Good)ev Ev)as Res.
split.
- refine(Ygnm input ctxt initial k s y z ev rec bs tx msg fence first v D M0 Path Fr Ex Packet Res Header _ Call _ R).
intros owns Rt;exact(Ya3 x y _ _ _ _ _ eq_refl owns(proj1(Rel owns Rt))).
- apply(YIg head x z bs tab log buf Old).
intros q W.
destruct Seed as(_&_&BaseTab&Key).
assert(LowQ:w2n q+8<=w2n tx).
{ destruct W as[Inside|[-> | -> ]];try rewrite Yo by(pose proof(w2n_lt tx);lia);lia. }
destruct Rx as(hp&os&fs&wm&H&_&Max&_&T&F&G&Top&_).
refine(Y06 input ctxt initial k y z ev hp v q D M0 Path Fr Ex H Max ltac:(lia)_ Call).
refine(Ygsg s y ev rec l q Packet Fr Slot Header _ _).
+change(w2n hp<=scratchStart)in Max;lia.
+intros data cap Data Size Small Heap.
destruct(Res l data cap Slot Data Size Small Heap)as(Above&_);lia.
Qed.
End QcAw.
Module QcAx.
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
Import Qc9x Qc9y QbYB QbZ7 Qbkj QBG Qc3h Qc9w Qb3 QJN Qex Qci QZ QT Qa2 QGI Qcl Qaa Qao QfI QaG QAJ QbDV QQ Qjs Qac Qbn Qaq QJ QeK Q2D QaL QN Qjc SiteTracker Qay Qc2 QiN Qae Qak.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Open Scope N_scope.
Import ListNotations.
Theorem YhdM {F}(s h x t:state 64 F)ev rec tail bs tx msg fence first hp site args body ls rt ret head region root log buf:Yf7 head bs root ->w2n(YD bs)+64<=w2n tx ->w2n buf<=w2n tx ->Ycc s x bs tx msg fence first ->band_state head bs tx msg fence first region root log buf x ->mapped h ->YE h ev ->YH ev ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yn s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->YcC s ev rec ->covered_step s x tx msg ->memaddrs x=memaddrs s -> (forall tab,Yj s ev 136=Word tab ->forall a,YyM s tab ev a ->memory x a=memory s a) ->YgD x ->lreach opcode h site x ->YN site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return ret),t) ->band_state head bs tx msg fence first region root log buf t.
Proof.
intros Seed Lower EndBuf Pres(Rx&Old)M Ev Fr Res H Msg Tx(tab&ok&on&oo&oc&size&stride&Pub&R&Order&_&BoundRec&_)Step Dom Keep Heap At Here(vs&Args&Look&Tick)Run.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mu.
pose proof(eq_trans(proj2(YpE _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Ywi At))Ev)as Eu.
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mu)setter_decl Look)as Eq;subst body.
rewrite(proj1 Mu)in Look;destruct(Y2p _ _ _ Look)as(d&key&val& -> &T&K&V).
pose proof(Yf0 _ _ _ _ _ _ At Here)as In;rewrite deletion_arguments in In.
destruct In as[<-|[]].
destruct(Qex.mmap_nth _ _ _ 0%nat _ Args eq_refl)as(w& [= <-] &Arg).
assert(Slot:Yj x ev 136=Word tab).
{ unfold Yj;rewrite(Keep tab Pub _(or_intror(or_introl eq_refl)));exact Pub. }
change(eval x(YgT 136)=Some(ValWord d))in Arg.
rewrite(Ye1 x ev 136 tab Eu(Ycm x ev 136 Mu Fr ltac:(lia)eq_refl)Slot)in Arg.
injection Arg as<-.
set(y:=set_locals ls(dec_clock x)).
pose proof(YG3 s x y tx msg Step(YN3 x y tx msg eq_refl eq_refl eq_refl))as Sy.
assert(My:mapped y)by exact Mu.
pose proof Heap as(cursor&P&Lo&Max&Ax).
assert(Py:Yn y cursor)by exact P.
destruct(YHv(w2n cursor)y t _ My(ex_intro _ cursor(conj Py(conj(N.le_refl _)Max)))Run Logic.I)as(top&Pt&More&Cap).
destruct(Y0r y t _ My(ex_intro _ cursor(conj Py Ax))Run Logic.I)as(q&Qp&Al);rewrite Pt in Qp;injection Qp as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
pose proof Rx as(h0&os&fs&wm&Ptr&_&_&Bt&Tf&Fm&Mf&Fh&_).
unfold Yn in Ptr,P;rewrite P in Ptr;injection Ptr as<-.
assert(Frame:forall a,w2n a+8<=w2n tx \/YfOL x cursor bs tx msg(band_owns region bs buf)a ->memory t a=memory x a).
{ intros a A.
refine(Ygrp s y t ev tx msg hp a tab ok on oo oc size stride key(Word val)ret H Pub Order R Sy Dom(fun p B=>Keep tab Pub p(or_intror(or_intror B)))My Heap T K V Run(ex_intro _ cursor(conj Py _))_).
- destruct A as[L|Fz];[lia|exact(YfOM x cursor bs tx msg fence first _ Rx P a Fz)].
- intros data len Seg;destruct Res as(owns&Rt&Tickets).
destruct(Tickets ev rec(or_introl eq_refl)data len Seg)as(O&Above).
destruct A as[LowA|(old&fresh&warm&L1&L2&L3&Gr&A)];[lia|].
destruct(YfGI x bs tx msg fence first owns data _(Pres owns Rt)O Above)as(h1&old' &fresh' &warm' &H1&B1&B2&B3&Ready&Apart).
assert(Rl:forall r,List.In r((old++fresh)++warm) ->Ybj x cursor r)by(intros r InRow;exact(proj1(proj1 Gr r InRow))).
assert(E1:old=old').
{ apply(Y3b x x cursor h1 bs _ _ _ eq_refl L1 B1);intros r InRow;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;left;exact InRow. }
assert(E2:fresh=fresh').
{ apply(Y3b x x cursor h1 tx _ _ _ eq_refl L2 B2);intros r InRow;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;right;exact InRow. }
assert(E3:warm=warm').
{ apply(Y3b x x cursor h1 msg _ _ _ eq_refl L3 B3);intros r InRow;[apply Rl|apply Ready];apply in_or_app;right;exact InRow. }
subst old' fresh' warm'.
exact(Apart a A).
}
split.
- refine(YewI x t bs tx msg fence first cursor top _ Rx P Pt Al(conj More Cap)_ _ D Byte _).
+exact(YbP _ _(YbL(strlit "bs")10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+exact(YbP _ _(YbL(strlit "ts")10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+intros o f w O F0 W G a A;apply Frame;right;exists o,f,w;auto.
- apply(YIg head x t bs root log buf Old).
intros a A;apply Frame;left.
destruct Seed as(_&_&BaseTab&Key).
destruct A as[Inside|[-> | -> ]];try rewrite Yo by(pose proof(w2n_lt tx);lia);lia.
Qed.
End QcAx.
Module QcAy.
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
Import Qjr QcAx Qc9y QbZ4 Qbkl QBG QbZ3 Qbl7 QbYL Qb8T QbWZ Qc3h QbiF QbiB QbiD QdU Qb3 QbiJ QC8 Qr2 Qih Qat QZ QT Qag Qcl Qan QaF QfI QaG Qah QaE QQ Qa9 QbF Qac Qai Qaq QJ Qab QY QnA QN Qdm SiteTracker QG Qay.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Theorem YhdN input ctxt initial k address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower head region tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let Step:=fun y=>Yn4 s y bs pl rows n bo arr tx log buf address msg fence first lo kb in Yr6 msg tx s ->Ygg s tx ->storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfW s bs pl rows n bo arr tx log buf address msg fence first lo ->reached QG.entry_call boot main start ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped start ->reached main start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->Ycj s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcD bs tx msg fence first s ev ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybw s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->reached main start opcode h ->Yl h=Yl s ->lreach opcode h site x ->YN site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yf7 head bs tab ->w2n(YD bs)+64<=w2n tx ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf z.
Proof.
intros D boot main builder Step Orders Links Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Seed Lower EndBuf Old.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:YcC s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaM _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YE h ev)by(unfold YE;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(proj1(proj1 Good)ev Ev)as Log.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Prev:Ycc s x bs tx msg fence first).
{ refine(YgRr h x site args(fun u=>Ycc s u bs tx msg fence first)Mh _ _ _ At Here).
- intros u w Data Dm By Pre owns Rt.
refine(Yjg u w bs tx msg fence first owns(Pre owns Rt)Dm By _ _).
+intros name _;now rewrite(f_equal snd Data:globals w=globals u).
+intros p _;now rewrite(f_equal fst Data:memory w=memory u).
- intros mid Path owns Rt.
exact(proj1(Ygsf input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path owns Rt)).
- intros q u argv p ls0 rt0 w val A C Ent R Pre.
pose proof(YKY input ctxt initial k main start h u s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDK h u q argv A C))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YGV s u ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ guestAst _ initial D)).
pose proof(Yaa _ _ _ _ A)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeS _ _ _ _ _ _ _ _ _ Trail C Ent)as Into.
pose proof(eq_trans(proj2(Yaj _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Ywi Trail))Eh)as Ex.
destruct Ent as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of R with evaluate(_,?st)=_=>set(y:=st)in*end.
exact(Ygnm input ctxt initial k s y w ev rec bs tx msg fence first val D M0(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit Into))Fr Ex Packet Log Header(Yfa s u y _ _ _ _ _ Pre(Ya3 u y _ _ _ _ _ eq_refl))R). }
destruct(Ygna input ctxt initial k main start s boot address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log(fun h' mid H E Path=>Y12 input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)h site args x Hit Eq At Here)as(Hx&Cov&Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
pose proof(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
exact(YhdM s h x z ev rec tail bs tx msg fence first hp site args body ls rt v head region tab log buf Seed Lower EndBuf Prev Old Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call).
Qed.
End QcAy.
Module QcAz.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr Qbkk Qbkn Qbko Qbkm Qbkp QdU QC8 Qat QT Qfb Qan QaF Qah QaE QQ Qa9 QbF Qac Qai QJ Qab QN SiteTracker QG.
Import Qbl6 Qr2 Qb8T Qbkl QblD QbWZ QblG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Import QaW QcAm QcAn QcAo QcAv QcAw QcAy QcAb Qc9y QcAL QbYT QBG Qc3h Qay Qno QaG QaL.
Section Sites.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:S=>Yn4 s x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Theorem YhdO input ctxt s0 k sys t lower root stack ev rec tail l a b head region tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yr6 msg tx s ->Ygg s tx ->YfW s bs pl rows n bo arr tx log buf address msg fence first lo ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ycj s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcD bs tx msg fence first s ev ->Yal bs tx ->eval s Yar=Some(ValWord(n2w 255)) ->evaluate(Yz,s)=(None,t) ->Yf7 head bs tab ->88<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->let C:=band_state head bs tx msg fence first region tab log buf in C s ->C t.
Proof.
intros D start main Sys Site U P Time Floor Before After Orders Marks Packet Layout B Loc Order Fetch Run Seed Low High Above EndBuf C Initial.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Sys)as M.
destruct(YaM _ _ _(proj1 B))as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1(proj2 B))))as St.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
refine(Yhct 255(or_intror(or_introl eq_refl))main sys s t ev rec head bs tx msg fence first region tab log buf(proj1 St)Site Fetch Ms Fr Gap(YcS s ev rec St)Seed(proj2 Order)EndBuf _ Run).
intros h y r Hit Eq Eval Good.
change(reached main sys opcode h)in Hit.
change(evaluate(opcode,h)=(r,y))in Eval.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Hit))as End;rewrite Eval in End.
assert(Ev:YE h ev)by(unfold YE;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1(proj1 St))).
enough(Done:Step y/\C y)by exact(proj2 Done).
refine(YgPL h y ev(fun u=>Step u/\C u)r lower(path_mapped _ _ _ _ M Hit)Ev Fr _ _ _ Eval Good End).
- intros x z Mx Move(Old&Bx);split.
+exact(Y98 s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x z Move Old).
+exact(YhcW head x z bs tx msg fence first region tab log buf Seed(proj2 Order)EndBuf Move Bx).
- intros site f args x body ls rt v z Name At Here(Old&Bx)En Call Bound.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Ygr s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)as Bh.
destruct(Y9R start s bs pl rows n bo arr tx log buf address msg fence first lo kb Layout(proj1(proj2(proj2(proj2 B))))Orders Marks)as(Init&Journal).
split.
{ destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- exact(Ygry s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After h x z root stack ev rec tail l a b site args body ls rt v Mh Bh At Here En Call Old).
- exact(Ygrw input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh At Here En Call Old).
- exact(Ygrx input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh Eq Loc Order At Here En Call Bound Old).
- exact(Ygse input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old).
- exact(Ygsm input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old).
- exact(Ygsp input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Orders Marks Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old).
}
assert(RM:Yam x bs pl rows n bo arr tx log builder msg fence first).
{ destruct(Y9A s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet(proj1(proj1 St)))as(ws&item&items&Placed&Gap0&Rows&Prefix).
destruct(Old ws item items Placed Gap0 Rows Prefix)as((_& (_&_&_&_&_&R&_) &_) &_);exact R. }
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
+destruct(destruct_warm_site h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args Mh Bh At Here)as(Bal&_).
assert(W:YbD x msg).
{ destruct(proj1(proj2(proj2 B)))as(_&_& (p&A&B0&_) &L1&L2).
destruct(proj1(proj2(proj2 Bal)))as(_&_& (q&A' &B' &_) &L1' &L2').
unfold YbD;rewrite<-L1',<-L2',<-A',<-B',A,B0,L1,L2;exact(proj1 Orders). }
exact(Yhd7 s bs pl rows n bo arr tx log buf msg fence first Before After head region tab h x z root stack ev rec tail l a b site args body ls rt v Mh Bh At Here En Call Low W Seed High EndBuf Bx).
+exact(YhdA input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower bs pl rows n bo arr tx log buf msg fence first head region tab D Sys Hit U P Time Floor Before After Seed High ltac:(lia)EndBuf RM Mh Bh At Here En Call Bx).
+exact(Yhd8 input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower bs pl rows n bo arr tx log buf msg fence first head region tab D Sys Hit U P Time Floor Before After Seed High ltac:(lia)EndBuf RM Mh Bh Eq Loc Order At Here En Call Bound Bx).
+exact(YhdK input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower head region tab D Layout Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old Packet Seed Low Above EndBuf Bx).
+exact(YhdL input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower head region tab D Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Seed(proj2 Order)EndBuf Initial Bx).
+exact(YhdN input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower head region tab D Orders Marks Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Seed(proj2 Order)EndBuf Bx).
- split;[|exact(band_state_frame head s h bs tx msg fence first region tab log buf Eq Initial)].
apply(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After s h Eq).
intros w item L _ _ Rows Cache;exact(conj Rows Cache).
Qed.
End Sites.
End QcAz.
Module QcB0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qbkl QblH Qb8T QbWa QbiY QbWZ Qbbt Qy7 QbRx Qnf QbiF QbiL Qbfw Qbie Qbis Qbig Qbip Qbik Qbbp Qbii QC8 QbWV QbmA QcM Qat QT Qgi Qan QaF FrameIterationWork QaG Qah QyX QaE Qn2 QfJ QsP QQ Qbd Qac Qai QJ Qab QY QN QG Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Import Parameters SourceSemantics.
Import QaJ QcAz Qc9y Qc3h QcAE.
Import ListNotations.
Theorem YhdP input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yr6 msg tx s ->YfW s bs pl rows n bo arr tx log buf address msg fence first lo ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->eval s Yar=Some(ValWord(n2w 255)) ->evaluate(Yz,s)=(None,t) ->YeW bs tx msg fence first s ->Yf7 head bs tab ->88<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf s ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder Root Site U P Time Floor Before After Orders Good Layout(((B&Xs) &Chain) &_) (Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf)Fetch Call Saved Seed Low High Above EndBuf Initial.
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
exact(YhdO s bs pl rows n bo arr tx log buf address msg fence first lo kb input ctxt s0 k sys t lower root stack ev rec tail l aa ak head region tab D Root Site U P Time Floor Before After Orders Marks Good Layout(conj N(conj J(conj(conj St L)Ix))) (Loc ev Ev)Order Fetch Call Seed Low High Above EndBuf Initial).
Qed.
Theorem YhdQ input ctxt s0 k sys lower(x t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:let s:=dec_clock x in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yr6 msg tx x ->YfW x bs pl rows n bo arr tx log buf address msg fence first lo ->YeW bs tx msg fence first x ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbX start x ->Yfh bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->88<=w2n bs ->Yf7 head bs tab ->w2n(YD bs)+64<=w2n log ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->YhcK[255;85;84;60;49;63;59;71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf ->YhcK[85;84;60;49;63;59;71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf.
Proof.
intros s D start main Sys At U P Time Floor Orders Good Read Before After Layout Sep Bank Live Low Seed KeyGap LogBuf EndBuf(Fin&Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
destruct(classic(w2n op=255))as[Kind|Ne].
2:{ refine(Disp pc u op Site Fetch Cheap Arith Writers _ Call End Ia).
intros[E|Bad];[apply Ne;auto|exact(Other Bad)]. }
unfold w2w in Fetch;rewrite Kind in Fetch.
assert(Eq:Yl en=Yl x)by reflexivity.
pose proof(Yay _ _ _ _ Site)as Clock.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
exact(YhdP input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab D Sys(reached_trans _ _ _ _ _ _ At Site)U P Time Floor Before After(Y8a msg tx x en eq_refl Orders) (Ywm bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Good) (YjF start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout) (YAR start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq(YtZ start x en Eq Le Bank)Sep) (YpD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live)Fetch Call(Yn6 bs tx msg fence first x en Eq Read)Seed Low KeyGap LogBuf EndBuf Ia).
Qed.
End QcB0.
Module QcB1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QC9 Qc1w QQ7 Qc1u Qbbt Q7r QQx QbyE QGb QbYe QbYd QC8 QbYk Qat QT Qfb QbZ Qan Qao QaG QbI QGa Q6L QaE QbK QaU QbDy Qbm Qmf QaN QQ QbO QjG Qa9 Qac Qai Qb9 Qqr QJ QaW Qab Qaj QlC QY QN QG Qay Qld Qas Qa6.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Import Qc9y QcAL QcA4 Qc3h QLm.
Lemma YhdR {F}(head x y:state 64 F)bs tx msg fence first region tab log buf:Yf7 head bs tab ->w2n(YD bs)+64<=w2n tx ->w2n buf<=w2n tx ->refund_path x y ->band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf y.
Proof.
intros Seed Gap EndBuf Path.
induction Path as[x y Op|stmt x y ev rec fuel r Check M Fr St Run Flow|stmt x y r Run Keys Low|x y z A IH B J].
- exact(YhcW head x y bs tx msg fence first region tab log buf Seed Gap EndBuf Op).
- exact(YhcX stmt x y ev rec fuel r head bs tx msg fence first region tab log buf Seed Gap EndBuf Check M Fr St Run Flow).
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Bt&_).
refine(Y6V head x y bs tx msg fence first region tab log buf Seed Gap EndBuf D Bt _ Low).
intros k I;apply Keys;cbn in I;repeat destruct I as[<-|I];try discriminate;contradiction.
- intro R;exact(J(IH R)).
Qed.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(YkL bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhdS head region tab input ctxt s0 k sys lower h t f0 r ev rec kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->Yal bs tx -> (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->Yl h=Yl s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad s ev ->Y7 s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->QbZ.YaB s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ykx s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in Yf7 head bs tab ->w2n buf<=w2n tx ->let W:=band_state head bs tx msg fence first region tab log buf in(forall pre rr,evaluate(Ydz(Yh f0),h)=(rr,pre) ->YaZ rr ->Live ev rec(ev+n2w 112)%w pre ->W pre) -> (forall pre en mid,evaluate(Ydz(Yh f0),h)=(None,pre) ->Yx pre=Yx en ->reached(Yh f0)h Ybm en ->Ymy en ->evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Live ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->W pre ->(exists v,r=Some(panSem.Return v)) ->Yl t=Yl mid ->W mid) ->W t/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycp t).
Proof.
intros D start main Sys Hit U P Time Sponge KeyGap Order Kind H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Layout Outer EndBuf W Write Push.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Mx).
pose proof(YcS s ev rec St)as Lo.
pose proof(YhHm s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h)as PrefixRule.
assert(Prefix:forall pre result,evaluate(Ydz(Yh f0),h)=(result,pre) ->YaZ result ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\Layout pre).
{ intros pre result Run Fl;exact(PrefixRule pre f0 result ev rec kb D Sys Hit U P Time Sponge KeyGap Order Kind H Run Fl Before After Buf Arena Mx Fr Gap St LayoutS Init Seed). }
assert(Reject:forall pre,Live ev rec(ev+n2w 112)%w pre ->W pre ->YsJ pre t ev ->W t/\Ycp t).
{ intros pre((Watch&_) &_)L Tail.
destruct(YkJ s ev rec 112 Fr Gap St eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Cls:YeN ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply Ydy in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Away:forall i,List.In i Ykb ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply Ydy in Eq;cbn[Ykb List.In]in I;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(Tail s bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_& (Stack&_) &_) &Path).
split;[exact(YhdR head pre t bs tx msg fence first region tab log buf Outer(proj2 Order)EndBuf Path L)|].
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
{ apply(band_state_frame head mid t bs tx msg fence first region tab log buf(One Yes)).
subst flag;exact(Push pre en mid Run Data R Q E LiveP Record L(Write pre None Run I LiveP) (ex_intro _ _ eq_refl) (One eq_refl)). }
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit R))as ReachG.
destruct(YeQ input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty&Empty).
assert(A:YE en ev)by(unfold YE;rewrite<-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveP))))))).
pose proof(YgQN en mid ev empty flag(proj1(path_mapped _ _ _ _ Mh R))A Empty E No)as Depth.
exact(proj1(Reject pre LiveP(Write pre None Run I LiveP) (YgQT h pre en mid post fin t f0 ev flag value Mh Run Data R Depth Fp Mp Tail Exit))).
- change(tag=strlit "EvmErr")in Flow;subst tag.
enough(Ok:W t/\Ycp t)by exact(conj(proj1 Ok)(fun _ _=>proj2 Ok)).
destruct(YfQY op _ h t exn Op Args Cut Mh Exec)as[Early|(pre&en&mid&Run&Data&R&Q&E&F)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP&_&L);exact(Reject t LiveP(Write t _ Early eq_refl LiveP)(Y0c t ev)). }
destruct(Prefix pre None Run I)as(LiveP&Record&L).
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit R))as ReachG.
destruct(YeQ input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty&Empty).
assert(A:YE en ev)by(unfold YE;rewrite<-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveP))))))).
pose proof(Ya7 _ _ _ _ _ _ _ _ R Exec E)as Le.
pose proof(evaluate_clock _ _ _ _ E)as Le'.
pose proof(Ywj input ctxt s0 k lower en D U P ReachG ltac:(lia))as Ga.
exact(Reject pre LiveP(Write pre None Run I LiveP) (YgQZ h pre en mid t f0 ev exn Mh Run Data R A(ex_intro _ empty Empty)Ga E F)).
Qed.
End Loss.
End QcB1.
Module QcB2.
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
Import QcC Qc1u Qb3 QC8 QFh Qat QvH QaE Qm4 QlE Qey QN Qae Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import ListNotations.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qc9y Qc3h Qaa Qay.
Lemma YhdT(start origin x z:S)region tab hp stop bs pl rows n bo arr tx log buf address msg fence first lo kb:let builder:=BuilderKeyBuffer buf in Yn x hp ->Yn z stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->memaddrs z=memaddrs x ->be z=be x -> (forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ws";strlit "bs";strlit "ts"] ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (forall ws item,Yaz x ws item ->forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a) ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yf7 origin bs tab ->w2n(YD bs)+64<=w2n log ->w2n buf<=w2n tx ->band_state origin bs tx msg fence first region tab log buf x ->band_state origin bs tx msg fence first region tab log buf z.
Proof.
intros builder P T Al Span D B0 Keys Before After Keep(ws&item&items&Work&PW&Placed&Loc&Cache&Gap&Rows) (_&_&Bt&Tk)High EndBuf(Rx&Old).
pose proof(Keep ws item(proj1 Cache))as Mem.
destruct(Ylq x ws bs item(proj1 Cache)Placed)as(Wlo&Floor).
pose proof Cache as(_&_&_&p&old&fresh&warm&Lay&_).
pose proof(Yde x hp p P(proj1 Lay))as E;subst p.
pose proof Lay as(_&_&_&BT&TF&FM&Top&FH&_).
assert(Bs:FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals x)(strlit "bs"))by(apply Keys;cbn;tauto).
assert(Ts:FLOOKUP(globals z)(strlit "ts")=FLOOKUP(globals x)(strlit "ts"))by(apply Keys;cbn;tauto).
split.
- refine(Y1t x z bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay T Al Span Bs Ts D B0 _ _ Rx).
intros a A;apply Mem;[pose proof(YJf x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A);lia|exact(YtT x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A)].
- intros a A;rewrite Mem;[exact(Old a A)| |].
all:destruct A as[Inside|[-> | -> ]];try rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QcB2.
Module QcB3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZY Qbkm Qat QT QU QbFB QfX QaF QfE QaU QbF8 QQ Qbd QaA Qb9 Qcp QJ Qab Qaj QrL QgM QN Qap.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qc9y QcA4 Qc3h Qay.
Lemma YhdU(s u:S)head region tab op bs tx log buf msg fence first:let Q:=band_state head bs tx msg fence first region tab log buf in mapped s ->Yf7 head bs tab ->w2n(YD bs)+64<=w2n tx ->w2n buf<=w2n tx -> ((op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250)) ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,u) -> (forall h t r,reached Yz s(Yh(Yax op))h ->Yl h=Yl s ->evaluate(Yh(Yax op),h)=(r,t) ->Yah r ->(forall v,r=Some(panSem.Return v) ->Yl u=Yl t) ->Q t/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycp t)) ->Q u.
Proof.
intros Q M Seed Order EndBuf K Fetch Call Step.
destruct(YaD YF Yz s)as(j&W).
pose proof(Yix _ s s u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(YaY s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:code(YaY s(n2w op))=Yi)by exact(proj1 M).
destruct(YgS s u _ j(proj1 M)Fetch Call W)as(z&jj&J& [(rv&Run& -> &_)|(exn&hh&Run&Handler&HH&_)]).
- assert(Body:exists h t value,reached Yz s(Yh(Yax op))h/\ Yl h=Yl s/\evaluate(Yh(Yax op),h)=(Some(panSem.Return value),t) /\Yl z=Yl t).
{ destruct K as[C|A];[exact(YfXi _ s _ z op rv C Cen Hop DL Run)|exact(YfXQ _ s _ z op rv A Cen Hop DL Run)]. }
destruct Body as(h&t&v&At&En&Hr&Fin).
exact(band_state_frame head t(set_locals(locals s)z)bs tx msg fence first region tab log buf Fin(proj1(Step h t _ At En Hr I(fun _ _=>Fin)))).
- assert(Body:exists h t,reached Yz s(Yh(Yax op))h/\ Yl h=Yl s/\evaluate(Yh(Yax op),h)=(Some(Exception(strlit "EvmErr")exn),t) /\Yl z=Yl t).
{ destruct K as[C|A];[exact(YfXj _ s _ z op exn C Cen Hop DL Run)|exact(YfXR _ s _ z op exn A Cen Hop DL Run)]. }
destruct Body as(h&t&At&En&Hr&Fin).
destruct(Step h t _ At En Hr eq_refl ltac:(intros;discriminate))as(Layout&Stack).
destruct(Stack exn eq_refl)as(ev&rec&Fr&Lo&Gap&St).
pose proof(YI _(YaY s(n2w op))_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yh5 caught u exn(proj1 Mz)eq_refl Handler)as(err&ls&last&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof(band_state_frame head t entry bs tx msg fence first region tab log buf Fin Layout)as InBand.
destruct(YiC t entry ev rec(f_equal(@Yx _)Fin)St)as(Ev&Cur&Empty&_).
destruct(Yup entry last ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Exec)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D&_&B&_).
apply(band_state_frame head last u bs tx msg fence first region tab log buf End).
refine(Y6V head entry last bs tx msg fence first region tab log buf Seed Order EndBuf D B _ _ InBand).
+intros key I;apply Keys;exact I.
+intros q Bound;apply Words;lia.
Qed.
End QcB3.
Module QcB4.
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
Import Qbdn QbdZ Qb8T QQ7 Qc1u Qbmu QbTl Qfk QbdA Q4j QbYw QbdC Qbmw Qc1x Qbfw QbYn QTq Qbeg QC8 Qbdk Qc1y Qbn6 Qat QZ QT QbZ Qan QaF Qbj QbR QaG QfE QyX QaE Qn2 Qbm QQ QaI Qbd Qac Qh3 Qai QJ QaW Qab QlC QY QN QG Qay Qae Qad Qc26.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbI Qas Qmf Qa9 Qao QcB1 QcB2 QcB3 Qc9y Qc3h Qbm.
Theorem YhdV anchor region tab op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yve start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->(op=244 \/op=250) ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->Yr6 msg tx s ->YeW bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n YG<=w2n pl -> (exists stop,Yn t stop/\aligned 3 stop/\w2n stop<=w2n Yy) ->Yf7 anchor bs tab ->w2n buf<=w2n tx ->let I0:=band_state anchor bs tx msg fence first region tab log buf in(forall h pre r ev rec,reached main sys(Yh(Yax op))h ->Yl h=Yl s ->evaluate(Ydz(Yh(Yax op)),h)=(r,pre) ->YaZ r ->Yad s ev ->Y7 s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->QbZ.YaB s ev rec ->Ykx s bs pl rows n bo arr tx log builder msg fence first ev ->Yal bs tx ->I0 pre) ->I0 t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_&Fields) (_&Marks&_)Layout SP(stop&Hstop&Al&Lim)Seed EndBuf I0 PrefixProof.
destruct(YgwY start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf&Chain).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof Joint as Joint0;destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YE in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(YfN input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Site))as Ms.
refine(YhdU s t anchor region tab op bs tx log buf msg fence first Ms Seed(proj2 Order)EndBuf ltac:(tauto)Fetch Call _).
intros h y r Hit Eq Run Flow End.
assert(Kind:Yax op=guestFn_op_staticcall \/Yax op=guestFn_op_delegatecall)by(destruct Op as[->| ->];[right|left];reflexivity).
refine(YhdS s bs pl rows n bo arr tx log buf address msg fence first lo anchor region tab input ctxt s0 k sys lower h y(Yax op)r ev rec kb D Root(reached_trans _ _ _ _ _ _ Site Hit)U P Time Floor KeyGap Order Kind Eq Run Flow Before After Buf Arena Ms Fr Sep(proj1 X)Layout(ex_intro _ aa(ex_intro _ ak L)) (conj Ix(conj Fields Marks))Seed EndBuf _ _).
{ intros pre rr Prefix Fl _.
exact(PrefixProof h pre rr ev rec(reached_trans _ _ _ _ _ _ Site Hit)Eq Prefix Fl Buf Arena Ms Fr Sep(proj1 X) (ex_intro _ aa(ex_intro _ ak L))Order). }
intros pre en mid Prefix Data Reach Args Launch Live Record LayoutPre Held(value&Result)ReturnFrame.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as LocalHit.
pose proof(reached_trans _ _ _ _ _ _ Root LocalHit)as GlobalHit.
assert(Ok:YD2 s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(YgaO input ctxt s0 k sys s s op lower bs pl rows n bo arr tx log buf address msg fence first lo D Root Site U P Time Floor Order Arena Joint0).
apply(YgaL s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys s op lower kb D Root Site U P Time Floor KeyGap After Order Layout).
apply(YgRJ s bs pl rows n bo arr tx log buf address msg fence first lo start s op Ms Before After).
exact(YgR3 s bs pl rows n bo arr tx log buf address msg fence first lo start s op ev root stack rec tail l kb Before After M Buf Arena Ms eq_refl N X Layout(ex_intro _ aa(ex_intro _ ak L))h(Yax op)pre None Kind eq_refl GlobalHit Hit Eq Prefix I Missing). }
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
refine(YhdT start anchor pre mid region tab top stop bs pl rows n bo arr tx log buf address msg fence first lo kb Htop Hz Al(conj Growth Lim)_ _ _ Before After _ LayoutPre Seed KeyGap EndBuf Held).
- rewrite D1,D0,(proj2 Men);symmetry;exact(proj2(path_mapped _ _ _ _ M GlobalHit)).
- rewrite B1,B0;exact(reached_byte_order _ _ _ _ Reach).
- intros key Ikey;rewrite(f_equal snd Data:globals pre=globals en);exact(Keys key Ikey).
- intros ws item Live a0 Above Below.
destruct(live_cache_unique pre w q ws item(proj1 Cache)Live)as(-> & ->).
destruct Live as(_&_&_&_&_&World&_).
rewrite(f_equal snd Data:globals pre=globals en)in World.
rewrite(f_equal fst Data:memory pre=memory en).
exact(Ygwu input ctxt s0 k op h en mid ev rec tail root stack w top D GlobalHit Op Reach Entry World ltac:(lia)He HighTop a0 Above Below).
Qed.
End QcB4.
Module QcB5.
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
Import Qb9G Qbk QYd Qde QZ QT QU QvH QQ Qcv Qadt QrW Qb8e Qbi QaQ QN Qar Qau QaT QxZ Qae Qa7 QbA Qa0 QcI.
Open Scope N_scope.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Local Opaque evaluate Yi guestAst.
Import QbNp Qc3h Qaa Qay.
Theorem YhdW {F}(s t:state 64 F)bs tx msg fence first r hp key value ret tab(owns:word 64->N->Prop):owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->mapped s ->YZ s bs tx msg fence first owns ->warm_binding s msg r ->YaR s hp r ->Yn s hp ->YK8(Yq r)(array_order(table_arrays_at r))(Yc9(table_arrays_at r))key hp(Yav r) ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->Yf7 s bs tab ->Yj t tab 56=Yj s tab 56.
Proof.
intros BsOwn TxOwn FenceOwn M(h0&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Slot Row H Q ArgD Key Val Run(Outer&_&Bt&Tk).
pose proof(Yde s hp h0 H Ptr)as E;subst h0.
destruct(Yfw9 s msg r Slot)as(spec&Member&AtSlot).
destruct(Ybo s msg _ _ spec Warm Member)as(pre&target&post&WarmEq& ((_&Dptr) &_)).
rewrite AtSlot in Dptr;injection Dptr as Di.
set(front:=(old++fresh)++pre).
assert(Eq:(old++fresh)++warm=front++target::post)by(unfold front;rewrite WarmEq;repeat rewrite<-app_assoc;reflexivity).
assert(Iw:List.In target warm)by(rewrite WarmEq;apply in_elt).
assert(It:List.In target((old++fresh)++warm))by(apply in_or_app;now right).
assert(target=r)by exact(Ya8 s hp hp target r(proj1(proj1 Gr target It))(proj1 Row)(eq_sym Di)).
subst target.
pose proof(Yk7 s t hp r key value ret(proj1 Row)H Max M ArgD Key Val Run)as Keep.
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
End QcB5.
Module QcB6.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaC QaD QbYf QbYr QbNp Qat QZ QT Q70 Qp0 QU QCV Qcq Qao QQ Qha QYh Qbn Qab QzY Qbv Qae0 Qbl QaQ QN Qau QaT Qc2 QiN Qae QcI.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import alignment.
Import ListNotations.
Import QjQ.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qar Qc9y Qc9z QcB5 Qc3h Qc9x Qc9w Qay Qg2 Qaa.
Lemma YhdX head region outer buf(s t:S)ev rec addr ret bs pl rows n bo arr tx log builder msg fence first:YH ev ->mapped s ->Yga s ev rec ev bs pl rows n bo arr tx log builder msg fence first ->YxS s(Y8(memory s)ev 168)addr ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->Yf7 head bs outer ->w2n(YD bs)+64<=w2n log ->128<=w2n buf ->band_state head bs tx msg fence first region outer log buf s ->band_state head bs tx msg fence first region outer log buf t.
Proof.
intros Fr M Setup RelKey Addr Run Seed Gap EndBuf(Rt&Old).
set(owns:=band_owns region bs buf)in*.
pose proof Setup as(_&_& (Ev&_) &_&r&b&Tables& (floor&Rows) & (A&B)).
destruct(YFu s bs pl rows n bo arr tx log builder msg fence first ev floor r b Tables Rows A B)as(hp&H&Al&Lim&Pa&Pb&Wa&Wb&Row&_).
assert(S168:Yj s ev 168=Word(Yq r))by(rewrite Pa;apply Ybs).
assert(S152:Yj s msg 152=Word(Yq r))by(rewrite Pa,A;apply Ybs).
destruct RelKey as(start&Start&Rel).
rewrite<-Pa in Rel;unfold Yn in Start,H;rewrite H in Start;injection Start as<-.
pose proof(proj1 Row)as Ready;pose proof Ready as(Base&Width&Wide&Contents);pose proof Contents as(_&_&_&_&OrdEnd&_).
destruct Contents as(_&_&_&_&_&pos&next&live&slots&Lay&Header&_).
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&Order).
destruct(Header 80 _(or_intror(or_intror(or_introl eq_refl))))as(_&Cap).
unfold Y8 in Rel;unfold Yj in Order,Cap;rewrite Order,Cap in Rel;cbn[theWord]in Rel.
rewrite w2n_n2w,N.mod_small in Rel by(pose proof(w2n_lt hp);lia);rewrite<-Wa in Rel.
set(tab:=Yq r)in*.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycm s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yj s ev 168=Word(Y8(memory s)ev 168))by apply Ybs.
assert(Tab:Y8(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaE warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Ydi s mid None _ _ Write)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[YgT 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(Ye1 s ev 168(Y8(memory s)ev 168)Ev D(Ybs s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Men:mapped en)by exact M.
assert(Ft:Yl t=Yl fin)by exact(eq_trans EndFrame Inner).
pose proof(Yid s en hp r eq_refl eq_refl eq_refl Row)as RowEn.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:YZ s bs tx msg fence first O)by exact(Yrg s bs tx msg fence first owns _ Rt Tables).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
destruct(YfwC en fin bs tx msg fence first r hp addr(n2w 1)rv O BsR TxR MsgR Men(YhI s en bs tx msg fence first O eq_refl RO) (or_introl S152)RowEn H Rel eq_refl eq_refl eq_refl SetCall)as(Post&Keep&_).
split.
- exact(YdZ t bs tx msg fence first O owns(fun b len I=>or_introl I) (YhI fin t bs tx msg fence first O Ft Post)).
- pose proof(YyG head s bs outer log buf Seed Old)as Now.
assert(Se:Yf7 en bs outer)by exact Now.
pose proof(YhdW en fin bs tx msg fence first r hp addr(n2w 1)rv outer O BsR TxR MsgR Men(YhI s en bs tx msg fence first O eq_refl RO) (or_introl S152)RowEn H Rel eq_refl eq_refl eq_refl SetCall Se)as Root.
pose proof(Yhbg buf EndBuf)as Exact.
apply(YIg head s t bs outer log buf Old).
intros q A0;rewrite(f_equal memory Ft:memory t=memory fin).
destruct A0 as[Inside|[-> | -> ]].
+apply(Keep(YD bs)(Ydk(YD bs)(YCH buf)));[left;right;auto|].
unfold YA,Ydk;lia.
+apply(Keep bs 80 _ BsR);unfold YA;destruct Seed as(_&_&Bt&Tk).
rewrite Yo by(pose proof(w2n_lt log);lia);lia.
+exact Root.
Qed.
Import Q7r QGb QYz QbWV Qat QT QbZ QQ QJ QN QG Qay Qak QsJ Qc23 QTq Qas Qmf Qao QaU.
Lemma YhdY head region outer(x z:state 64 HostMemory.HostMemory)ev rec args p ls rt r bs pl rows n bo arr tx log buf msg fence first:mapped x ->YH ev ->Y7 x ->YaB x ev rec ->Ykx x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev ->QJ.entry_call x(strlit "warm_address")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YGe(set_locals ls(dec_clock x))ev ->Yf7 head bs outer ->w2n(YD bs)+64<=w2n log ->128<=w2n buf ->band_state head bs tx msg fence first region outer log buf x ->band_state head bs tx msg fence first region outer log buf z.
Proof.
intros M Fr Ga Sx Root Enter Body Fl(addr&Arg&Rel).
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Y4D en z ex(proj1 M)Body). }
pose proof(YK4 bs pl rows n bo arr tx log buf msg fence first x en ev rec eq_refl Ga Sx Root)as Setup.
intros Seed Gap EndBuf Old.
exact(YhdX head region outer buf en z ev rec addr rv bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Fr M Setup Rel Arg Body Seed Gap EndBuf(band_state_frame head x en bs tx msg fence first region outer log buf eq_refl Old)).
Qed.
End QcB6.
Module QcB7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbYf QTq QqN Qat QT QiP Qao QbI QzK QaU QfJ QQ Qir Qaq QJ QN QG Qak Qas Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Q0e Qbs QxQ QbZ.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qc9y Qc3h Qaa Qay Qc1z.
Lemma YhdZ head region tab log buf(x t:S)bs tx msg fence first:Yf7 head bs tab ->w2n(YD bs)+64<=w2n tx ->w2n buf<=w2n tx ->fresh_step x t ->band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros(_&_&Bt&Tk)Gap EndBuf(hp&stop&Frame&_) (Rx&Old).
split;[exact(YtW x t _ _ _ _ _ _ hp stop Rx Frame)|].
destruct Rx as(q&_&_&_&H&_&_&_&TF&FM&MF&FH&_).
destruct Frame as[P _ _ _ _ _ _ _ Keep].
unfold Yn in H,P;rewrite P in H;injection H as<-.
intros a A;rewrite Keep;[exact(Old a A)|].
destruct A as[Inside|[-> | -> ]];try rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
Lemma Yhda head region tab log buf(start x t:S)ev rec site args p ls rt r bs tx msg fence first:panSem.code start=Yi ->reached QG.entry_call start site x ->YN site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->YaB x ev rec ->Yad x ev ->Y7 x ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yah r ->Yf7 head bs tab ->w2n(YD bs)+64<=w2n tx ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros Cs Root Here M Fe Gap Sx Bf Ba Enter Body Fl.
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
intros(_&_&Bt&Tk)Order EndBuf(Rx&Old).
split.
- exact(proj1(YhO4(fun _ _=>False)start x t ev rec site args _ ls rt _ bs tx msg fence first Cs Root Here M Fe Gap Sx Bf Ba Enter Body Fl _ Rx)).
- destruct Rx as(hp&_&_&_&H&_&Hi&_&TF&FM&MF&FH&_).
change(w2n hp<=scratchStart)in Hi.
intros a A;rewrite Low;[exact(Old a A)|].
destruct A as[Inside|[-> | -> ]];try rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QcB7.
Module QcB8.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QcB6 QcB7 Qc9y QcB1 Qc3h Qay QcAL QC9 QbYh Qbbt QbWm Q7r QbcD QQx Q1q Qbd5 Q0e Qbda QGb QYz Qbmx QLm QbYf QbYg QTq QQh Qbwb QbWV QbYt Qat QZ QT QkW Q0t QDS QbZ Qao Qcd QbI QaE QfJ Qbm Qqf QdI Qmf QQ QfH Qe8 Qac Qaq QJ Qab Qaj QlC QN QG QCE Qak QBB QbS6 Qas Qa6 Qc1w Qc1z Qc24.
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
Local Abbreviation LiveAt:=(Yw8 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Yvl s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YvM s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(YkL bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma Yhdb head region tab start h pre f0 r ev rec: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached QG.entry_call start(Yh f0)h ->Yl h=Yl s ->evaluate(Ydz(Yh f0),h)=(r,pre) ->YaZ r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped start ->Yad s ev ->Y7 s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->QbZ.YaB s ev rec ->Ykx s bs pl rows n bo arr tx log builder msg fence first ev ->YgRP s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->YgbZ bs pl rows n bo arr tx log buf msg fence first h f0 ev ->Yf7 head bs tab ->w2n(YD bs)+64<=w2n log ->128<=w2n buf ->w2n buf<=w2n tx ->let Layout:=band_state head bs tx msg fence first region tab log buf in Layout s -> (forall site args x p ls rt v z,YaB x ev rec ->YeT x bs pl rows n bo arr tx log builder msg fence first ->YN site(strlit "ext_code_of")args ->reached(Ydz(Yh f0))h site x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YF1 bs tx(set_locals ls(dec_clock x)) ->record_words x z rec/\(Layout x ->Layout z)) ->Tables s ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\Layout pre.
Proof.
intros Kind Hit H Run Flow Before After M0 Buffer Arena M Fr Gap Stack Init Safe Price Outer BandGap B128 EndBuf Layout StartBand Lookup Seed.
assert(OrderBand:w2n(YD bs)+64<=w2n tx)by lia.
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
{ intros x z D0(Lx&T);exact(conj(YhdR head x z bs tx msg fence first region tab log buf Outer OrderBand EndBuf(refund_memory x z(proj1 D0))Lx)(Move x z D0 T)). }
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
3:{ exact(Yhda head region tab log buf start x z ev rec site' args p ls rt v bs tx msg fence first(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Outer OrderBand EndBuf Lx0). }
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
3:{ exact(YhdY head region tab x z ev rec args p ls rt _ bs pl rows n bo arr tx log buf msg fence first Mx Fr Ga(proj1(proj2 Wa))Lx Enter Body Good Key Outer BandGap B128 Lx0). }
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
2:{ refine(YhcW head u y bs tx msg fence first region tab log buf Outer OrderBand EndBuf _ Su).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
intros i I;unfold Yj;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
*intros u y Fresh(Lu&Ru&Su);split.
-- exact(YgXu s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- split;[|exact(YhdZ head region tab log buf u y bs tx msg fence first Outer OrderBand EndBuf Fresh Su)].
destruct Fresh as(_&_&_&_&Hi).
exact(Yq7 s u y rec Ru(YS6 u y ev rec(proj1(proj2(proj1(proj1 Lu))))Gap Hi)).
*intros b ls0 ty val0 y Ent Run0.
destruct(Ext Yjn en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly&Kp&Pass).
exact(conj Ly(conj(Yq7 s x y rec Rx Kp)(Pass(band_state_frame head x en bs tx msg fence first region tab log buf eq_refl Lx0)))).
+destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz&Kp&Pass).
exact(Join Lz(Yq7 s x z rec Rx Kp)(Pass Lx0)).
- split.
2:{ intros i _;unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H) (conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split;[exact(band_state_frame head s h bs tx msg fence first region tab log buf H StartBand)|].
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
End QcB8.
Module QcB9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjC QxN Qjr Qat QT QU QbI3 Qan Qah QaE Qgy QtX QQ QbO Qa9 Qac Qai QJ Qeq QgS Qab QY QaL QN QG Qay Qak.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qjr QT QU Qan QaE Qa9 QbF Qai QJ QaW QN QG Qay.
Import QcA2 QcAF Qc9z Qc9y Qc3h Qc9w QRR QSv QbYV QyO.
Theorem Yhdc input ctxt s0 k sys ex ef v lower head region tab buf bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qat.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Yf7 head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf ex ->Yam ex bs pl rows n bo arr tx log builder msg fence first ->Yf5 ex tx(YD bs) ->Yb1 ex bs tx ->Yal bs tx ->Ya ex(strlit "addr")target ->Yec ex bs tx target ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->band_state head bs tx msg fence first region tab log buf ef.
Proof.
intros D start Sys Visit U P Time Sponge Gap After Seed LogBuf EndBuf Prefix RM C Idx Order Addr Mode Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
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
assert(Move:forall x y,Yl y=Yl x ->band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf y)by exact(fun x y=>band_state_frame head x y bs tx msg fence first region tab log buf).
pose proof(Move ex en eq_refl Prefix)as Pre.
destruct(Yhby input ctxt s0 k en z v1 lower tab buf log region bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia)RMen Sponge target Kp Kb Kaddr(proj1 Pre)(YyG head en bs tab log buf Seed(proj2 Pre))Gap LogBuf EndBuf)as(New&Frame).
assert(CacheZ:band_state head bs tx msg fence first region tab log buf z)by exact(conj New(YIg head en z bs tab log buf(proj2 Pre)Frame)).
destruct(Y7y input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(YjB ex en _ _ eq_refl C)Idxen Order Kaddr Key Body)as(RMz&Cz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
assert(RM1:Yam u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycr z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:Yf5 u1 tx(YD bs))by exact(YjB z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(Move last1 ef Ft1).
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
pose proof(YhcN en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 head region tab buf RM2 C2(proj1 Order)Gap After Me2 Sk Body2 Seed LogBuf EndBuf(Move z en2 eq_refl CacheZ))as Cache2.
apply(Move last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
assert(Final:Yl last2=Yl u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _<-;reflexivity. }
exact(Move u2 last2 Final(Move z2 u2 eq_refl Cache2)).
Qed.
Import Q7r QGb QbWV Qat QT QkW QbZ Qan Qah QaE QyO QQ Qa9 Qe8 Qac Qai Qaq QJ QaW QlC QY QN QG Qay Qak.
Lemma Yhdd head region tab buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n rec+104<=w2n ev ->YaB x ev rec ->YeT x bs pl rows n bo arr tx log builder msg fence first ->YN site(strlit "ext_code_of")args ->reached(Ydz(Yh f0))h site x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YF1 bs tx(set_locals ls(dec_clock x)) ->Yf7 head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf z.
Proof.
intros D start builder main Sys Handler U P Time Sponge Order Before KeyGap After Gap St Handles Here At Enter Run Key Seed B1 B2 Old.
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
exact(Yhdc input ctxt s0 k sys en z v lower head region tab buf bs pl rows n bo arr tx log builder msg fence first target D Sys Path U P ltac:(lia)Sponge KeyGap After Seed B1 B2(band_state_frame head x en bs tx msg fence first region tab log buf eq_refl Old)RM C Idx Order Addr Mode Run).
Qed.
End QcB9.
Module QcBA.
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
Import Qbdn QbdZ Qb8T Qc1u QbTl QbdA Q4j QbYw Qbmw Qc1x Qbfw QbYn QTq Qbeg QC8 Qbdk Qc1y Qbn6 Qat QT Qan QaF QfE QaE Qn2 QQ QaI Qbd Qai QJ Qab QY QN QG Qay Qae Qad Qc26.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qao QcB1 QcB2 QcB3 Qc9y Qc3h QcB4 QcB8 QcB9 QYz Q7r Qbda QQx.
Theorem Yhde anchor region tab op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yve start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->(op=244 \/op=250) ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->Yr6 msg tx s ->YeW bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n YG<=w2n pl -> (exists stop,Yn t stop/\aligned 3 stop/\w2n stop<=w2n Yy) ->Yf7 anchor bs tab ->w2n buf<=w2n tx ->let I0:=band_state anchor bs tx msg fence first region tab log buf in 128<=w2n buf ->w2n log<=w2n buf ->I0 s ->I0 t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint Orders Read Layout SP EndHeap Seed EndBuf I0 B128 LogBuf Initial.
refine(YhdV anchor region tab op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint Orders Read Layout SP EndHeap Seed EndBuf _).
intros h pre result ev rec Hit Eq Run Flow Buf Arena Mx Fr Gap St Init Order.
assert(Kind:Yax op=guestFn_op_staticcall \/Yax op=guestFn_op_delegatecall)by(destruct Op as[->| ->];[right|left];reflexivity).
pose proof(proj1 Joint)as Ix.
pose proof(conj Ix(conj(proj2 Orders)(proj1(proj2 Read))))as Tables.
pose proof(YPx s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Root Hit U P Time Floor KeyGap After Order Layout)as Safe.
pose proof(Ygba s bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h(Yax op)ev rec lower D Root Hit U P Time Floor Order Kind Eq Arena Fr St Init Ix)as Pricing.
refine(proj2(proj2(Yhdb s bs pl rows n bo arr tx log buf address msg fence first lo anchor region tab start h pre(Yax op)result ev rec Kind(reached_trans _ _ _ _ _ _ Root Hit)Eq Run Flow Before After M Buf Arena Mx Fr Gap St Init Safe Pricing Seed KeyGap B128 EndBuf Initial _ Tables))).
intros site args x p ls rt v z StX Handles Here AtX Enter RunX Key. split.
- exact(YgXx input ctxt s0 k sys lower h(Yax op)site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first D Root Hit U P Time Floor Order Gap StX Handles Here AtX Enter RunX Key).
- exact(Yhdd anchor region tab buf input ctxt s0 k sys lower h(Yax op)site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first D Root Hit U P Time Floor Order Before KeyGap After Gap StX Handles Here AtX Enter RunX Key Seed LogBuf EndBuf).
Qed.
End QcBA.
Module QcBB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QblH Qb8T QbiY Qbbt Qy7 QbRx Qnf QbiF QbiL Qbfw Qbie Qbis Qbig Qbip Qbik Qbbp Qbii QC8 QbWV QbmA QcM Qat QT Qgi Qan FrameIterationWork QaE Qn2 QfJ QQ Qbd Qai QJ Qab QY QN QG Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Import Parameters SourceSemantics.
Import QaJ QcAz Qc9y Qc3h QcAE.
Import ListNotations.
Import Qbdn QbdZ Qb8T Qc1u QbdA Q4j QbYw Qbmw Qc1x Qbfw QTq Qbeg QC8 Qbdk Qc1y Qbn6 Qat QT Qan QaE Qn2 QQ QaI Qbd Qai QJ Qab QY QN QG Qay Qae Qad Qc26 QcBA QbTl.
Import alignment.
Theorem Yhdf input ctxt s0 k sys lower(x t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:let s:=dec_clock x in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YR s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yr6 msg tx x ->w2n YG<=w2n pl ->Yve start head x lower bs pl rows n bo arr tx log buf address msg fence first lo -> (exists stop,Yn t stop/\aligned 3 stop/\w2n stop<=w2n Yy) ->YeW bs tx msg fence first x ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbX start x ->Yfh bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->128<=w2n buf ->Yf7 head bs tab ->w2n(YD bs)+64<=w2n log ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->YhcK[244;250;255;85;84;60;49;63;59;71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf ->YhcK[255;85;84;60;49;63;59;71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf.
Proof.
intros s D start main M Base Sys Path At U P Time Floor Orders SP Funding(stop&H&Al&Lim)Read Before After Layout Sep Bank Live Low Seed KeyGap LogBuf EndBuf(Fin&Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
destruct(classic(w2n op=244 \/w2n op=250))as[Kind|Ne].
2:{ refine(Disp pc u op Site Fetch Cheap Arith Writers _ Call End Ia).
intros[E|[E|Bad]];[apply Ne;auto|apply Ne;auto|exact(Other Bad)]. }
assert(Eq:Yl en=Yl x)by reflexivity.
assert(Le:clock en<=clock x)by(pose proof(Yay _ _ _ _ Site)as Hc;change(clock en<=clock x-1)in Hc;lia).
refine(Yhde head region tab(w2n op)input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M Base U P Sys Path(reached_trans _ _ _ _ _ _ At Site)Time _ Floor KeyGap Kind Fetch Call After Before(YpD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live) (Y8a msg tx x en eq_refl Orders) (Yn6 bs tx msg fence first x en Eq Read) (YjF start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)SP(ex_intro _ stop(conj _(conj Al Lim)))Seed EndBuf Low ltac:(lia)Ia).
- destruct Funding as(cut&pre&A&B&C&L&E&Rest).
exists cut,pre;exact(conj A(conj B(conj C(conj L(conj(eq_trans Eq E)Rest))))).
- change(Yn(Yl u)stop);rewrite<-End;exact H.
Qed.
End QcBB.
Module QcBC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QCN QdE QgW QKx Qb3 QbmU QbnK QFw Qgf QeB QZ QT Qag Qaw QcK Qao Qbj QaV QaG Qah Qa8 Qni QaE Qxn Qce Qbg QaU QQ QbO Qa9 Qac Qai Qbn Qdh QdH QdD Qzj Qaf Qaq QsM QJ QY QN Qdm QG Qay Qbx Qat Qbl5 Qbkm QC8 Qbkl QcAu QbWZ QaQ Qc9x Qc9w Qc3h Qdg.
Open Scope N_scope.
Local Abbreviation move:= (Yh guestFn_move_ether).
Import Parameters.
Local Opaque evaluate Yi guestAst.
Import extra.
  Theorem transfer_switch_band root region origin buf address lo kb sys input ctxt s0 k lower en r fin ev msg bs pl rows n bo arr tx log anchor fence first sender recipient:let builder:=BuilderKeyBuffer buf in let Step:=fun y=>Yn4 origin y bs pl rows n bo arr tx log buf address anchor fence first lo kb in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys prologue en ->storage_layout start origin bs pl rows n bo arr tx log buf address anchor fence first lo kb ->Step en ->evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->YE en ev ->YH ev ->Yj en ev 112=panSem.Word msg ->Ybw en bs pl rows n bo arr tx log builder anchor fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Yj en msg 16=panSem.Word sender ->Yj en msg 32=panSem.Word recipient -> (YcL bs sender \/Yci en bs tx anchor fence first sender) -> (YcL bs recipient \/Yci en bs tx anchor fence first recipient) ->YfW origin bs pl rows n bo arr tx log buf address anchor fence first lo -> (exists e,YE origin e) ->Yf7 en bs root ->88<=w2n bs ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->YZ en bs tx anchor fence first(band_owns region bs buf) ->forall site s args body ls rt,reached prologue en site s ->YN site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yah outcome ->Ypc en t bs root log buf.
Proof.
intros builder Step D start U P Sys ProSite Layout Old Whole Cut Ev Fr Msg Live Journal From To SR RR Logs Act Outer BaseBS AboveBuf EndBuf Rt.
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
assert(Mem:memory m=memory en)by exact(f_equal fst Same).
assert(Seed:Yf7 m block root)by(unfold Yf7,Yej in*;unfold Yj in*;now rewrite Mem).
intros a InBand.
rewrite<- (f_equal(fun d=>d a)Mem:memory m a=memory en a).
refine(proj2(YhdI input ctxt s0 k sys origin m t v lower buf address lo kb block pl rows n bo arr tx j anchor fence first sender recipient root region D Sys(reached_trans _ _ _ _ _ _ ProSite Move)Layout AfterKey _ Initial U P Run Time Sponge Sender Recipient(Lift _ SR) (Lift _ RR)Order ltac:(rewrite G;exact Buf)Before BeforeTx ltac:(rewrite G;exact Log)ltac:(rewrite G;exact Cap0)Logs Act Seed BaseBS AboveBuf EndBuf(Preserve _ Rt))a InBand).
apply(Y98 origin block pl rows n bo arr tx j buf address anchor fence first lo kb Before BeforeTx en m);[|exact Old].
exact(conj G(conj Dom(conj(reached_byte_order _ _ _ _ Visit)(fun a _=>f_equal(fun d=>fst d a)Same)))).
Qed.
End QcBC.
Module QcBD.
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
Import QDI QA3 QMx QFp QGQ Qb3 QbmU QbnL QZ QT Qao QaG Qah QaU QQ Qac Qai QdD Qaq QJ Qab Qaj Qps QY QN Qdm QG Qld QC8 Qbkl Qat QbWZ QaQ Qc9x Qc9w Qc3h QcBC QaE.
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
Lemma Yhdg root region sys input ctxt s0 k lower(en entry p:S)child cm:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ybm en ->storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step p ->Yx en=Yx pre ->memaddrs entry=memaddrs pre ->be entry=be pre ->reached Ybm en(Yh guestFn_frame_start)entry -> (forall key,List.In key Yy1 ->FLOOKUP(globals entry)key=FLOOKUP(globals en)key) -> (forall a,w2n a<scratchStart ->memory entry a=memory en a) ->transfer_arguments en entry cm ->YZ4 pre en bs tx msg fence first ->Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->YE entry child ->YH child ->Yj entry child 112=panSem.Word cm ->reached(Yh guestFn_frame_start)entry prologue p ->Yl p=Yl entry ->lower<=clock(snd(evaluate(prologue,p))) ->YfW origin bs pl rows n bo arr tx log buf address msg fence first lo -> (exists e,YE origin e) ->Yf7 p bs root ->88<=w2n bs ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->YZ p bs tx msg fence first(band_owns region bs buf) ->forall site s args body ls rt,reached prologue p site s ->YN site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yah outcome ->Ypc p t bs root log buf.
Proof.
intros D start U P Sys Main Layout Old Data Dom Byte At Keys Low Args Rows T J Ev Fr Ptr Pro E Time Logs Act Outer BaseBS AboveBuf EndBuf Rt.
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
exact(transfer_switch_band root region origin buf address lo kb sys input ctxt s0 k lower p r last child cm bs pl rows n bo arr tx log msg fence first sender recipient D U P Sys(reached_trans _ _ _ _ _ _ Main(reached_trans _ _ _ _ _ _ At Pro))Layout Old Whole Time ltac:(unfold YE;rewrite G;exact Ev)Fr(eq_trans(Cells _ _)Ptr)Tp ltac:(rewrite G;exact Je) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgU entry p _ _ _ _ _ sender(Ya3 entry p _ _ _ _ _ E)A) (YgU entry p _ _ _ _ _ recipient(Ya3 entry p _ _ _ _ _ E)C)Logs Act Outer BaseBS AboveBuf EndBuf Rt site s args body ls rt Reach Here Enter outcome t Run Good).
Qed.
End Prologue.
End QcBD.
Module QcBE.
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
Import QbnC Qbew Qbkm.
Import QDI QbWi QT Qag QQ QJ Qaj QN Qdm Qac Qah Qat Qbes Qao QaU QdD Qab Qaq QY QG QaG QFp QbXG Qjd Qbs Qaa Qbeu QfK Qzi QbBw QjS Q0I Qkp Qjt Qaf QcK QdH Qch QbD Qbex Qgk QxH Qbez Qbkl Qbey.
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
Context(a:word 64).
Hypothesis Range:w2n bs<=w2n a/\ w2n a+8<=w2n tx.
Local Abbreviation Step:=(fun x:S=>memory x a=memory pre a).
Local Abbreviation Both:=(fun x:S=>Ready x/\Step x).
Lemma Yhdh(Low:sourceBase<=w2n bs)input ctxt s0 k(p:S)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start prologue p ->YE p child ->YH child ->forall site args,YN site(strlit "run_precompile")args ->YcQ prologue p(fun u=>Ready u/\Step u)site(strlit "run_precompile")args.
Proof.
intros D start Root Ev Fr site args Here x b ls rt r y At(Init&Old)Enter Run Flow.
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
- transitivity(memory x a);[|exact Old].
exact(Ygf8 input ctxt s0 k p en child bs hp a r y D Root Visit A Fr Bs Ptr Lim(proj1 Range)ltac:(lia)Run Flow).
Qed.
Lemma Yhdi input ctxt s0 k(x y:S)child floor rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)x ->YH child ->YE x child ->scratchStart<=w2n floor ->Yhu x child floor ->Ready x ->Step x ->evaluate(Yh guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->Step y.
Proof.
intros D start M Reach Fr Ev Lo Fresh Init Old Run.
pose proof(proj1(proj1 Init))as(hp&old&fresh&warm&Ptr&Al&Lim&BT&TF&FM&Top&FH&_).
transitivity(memory x a);[|exact Old].
refine(Y06 input ctxt s0 k x y child hp rv a D M Reach Fr Ev Ptr Lim ltac:(lia)_ Run).
destruct Fresh as(l&data&L&Fit&Hi&Slot&Data&Count&Cap).
exists l,data,0,4;refine(conj Slot(conj(conj Data(conj Count Cap))_)).
change(w2n hp<=scratchStart)in Lim.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(child+n2w 88)%w=w2n child+88)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
split;[lia|split;[lia|split;[lia|split;[lia|split;[lia|]]]]].
intros q Q V.
assert(LogSpan:w2n data<=w2n q<w2n child).
{ destruct V as[(i&I& ->)|Band];[rewrite Yo by(pose proof(w2n_lt child);cbn in I;lia);cbn in I;lia|lia]. }
destruct Q as[->| ->];lia.
Qed.
Lemma Yhdj(x y:S):Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Both x ->Both y.
Proof.
intros E D B(Init&Old);split.
- exact(Ygf5 pre bs pl rows n bo arr tx log builder msg fence first x y E D B Init).
- now rewrite(f_equal fst E:memory y=memory x).
Qed.
Lemma Yhdk input ctxt s0 k(p z:S)child floor lower r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start prologue p ->YE p child ->YH child ->scratchStart<=w2n floor ->Yhu p child floor -> (forall w,w2n floor<w2n w ->Yxs p w) ->Both p ->evaluate(prologue,p)=(r,z) ->Yah r ->lower<=clock z -> (forall site s args body ls rt,reached prologue p site s ->YN site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yah outcome ->Both t) -> (forall site args,YN site(strlit "run_precompile")args ->YcQ prologue p Both site(strlit "run_precompile")args) ->Both z.
Proof.
intros D start Root Ev Fr Lo Fresh Protect Init Run Flow Time Move Precompile.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof Ygf4 as Check.
refine(Yu9 prologue p Both Yhdj YHj _ Mp _ Check p r z(reached_root _ _)Init Run _).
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
- intros q u args0 bd ls0 rt0 rr t R Call Entry E Fl _;exact(Protect w Later q u args0 bd ls0 rt0 R Call Entry rr t E Fl). }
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
+exact(Yhdi input ctxt s0 k(set_locals ls(dec_clock x))y child floor rv D M(reached_trans _ _ _ _ _ _ Root Visit)Fr A Lo F TablesX(proj2 Prev)Body).
Qed.
End Prologue.
End QcBE.
Module QcBF.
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
Import QDI QbnB QbnD QFp QbnE QbnF QbgF QGQ Qbg9 QbnM Qbg8 QbmO QT Qjd Qan Qaa Qbj QaG Qah QbK QQ Qac Qai QJ QaW Qab Qaj QY QN Qdm QG Qld QHo QbnO QbnP QbnR QbnS QbnN QC8 Qbkl Qbkm Qat QaE Qae QcBD QcBE Qc2I Qc9y Qlw Qd3 Qao QbWZ Qc9w Qc3h Qc9z Qay.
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
Lemma Yhdl head region tab sys input ctxt s0 k lower(en t:S)rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ybm en ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n pl ->storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step pre ->Yx en=Yx pre ->memaddrs en=memaddrs pre ->be en=be pre ->lower<=clock(snd(evaluate(Ybm,en))) ->sourceBase<=w2n bs ->Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->YZ4 pre en bs tx msg fence first ->YgxP en t rec ->memaddrs t=memaddrs en ->be t=be en ->YfW origin bs pl rows n bo arr tx log buf address msg fence first lo -> (exists e,YE origin e) ->Yf7 head bs tab ->88<=w2n bs ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->w2n(YD bs)+64<=w2n log ->band_state head bs tx msg fence first region tab log buf pre ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start U P Sys Main Before After Front Layout Prior Data Dom Byte Time Low T J Rows Opened Dt Bt Logs Act Outer BaseBS AboveBuf EndBuf KeyGap(Rt&Old).
split.
{ exact(proj1(YhOY pre bs pl rows n bo arr tx log builder msg fence first(fun _ _=>False)input ctxt s0 k lower en t rec D U P(reached_trans _ _ _ _ _ _ Sys Main)Data Dom Byte Time Low T J Rows Opened Dt Bt _ Rt)). }
destruct Opened as(entry&final&child&cr&cm&out&At&Run&End&Ev&Cur&Fr&Lo&Gap&_&_&Ptr&Mode&Args&Keys&Older&Globals).
pose proof(reached_trans _ _ _ _ _ _ Sys Main)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mi.
pose proof(reached_trans _ _ _ _ _ _ Root At)as R.
pose proof(YeQ input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
assert(Di:memaddrs entry=memaddrs en)by(now rewrite(proj2 Mi),(proj2 Me)).
pose proof(reached_byte_order _ _ _ _ At)as Bi.
destruct(evaluate_invariants _ _ _ _ Run)as(Df&_&Bf&_).
pose proof(YyG _ _ _ _ _ _ Outer Old)as SeedPre.
pose proof SeedPre as(_&_&Bt0&Tk).
pose proof(proj1 T)as(h0&_&_&_&_&_&Lim0&_&TF&FM&Top&FH&_).
change(w2n h0<=scratchStart)in Lim0.
intros a0 Inside.
assert(Span:w2n bs<=w2n a0/\w2n a0+8<=w2n tx).
{ destruct Inside as[Range|[->| ->]];try rewrite Yo by(pose proof(w2n_lt tx);lia);lia. }
assert(Away:Ye3 child cr a0).
{ pose proof(proj2 Fr)as(Roof&_).
change scratchEnd with 2965299200 in Roof.
split;[intros i I|];intro Eq;subst a0.
- cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;rewrite Yo in Span by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite Yo in Span by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite(f_equal fst End:memory t=memory final).
transitivity(memory entry a0).
2:{ rewrite Older by lia;rewrite(f_equal fst Data:memory en=memory pre);exact(Old a0 Inside). }
refine(proj2(Y2x entry final child cr a0 out Mi Empty Ev Cur Fr Gap Away _ Run)).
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
assert(PriorMem:forall a,Yhbe bs tab log buf a ->memory p a=memory pre a).
{ intros a I;rewrite(f_equal memory E:memory p=memory entry),Older,(f_equal fst Data:memory en=memory pre);[reflexivity|].
destruct I as[Range|[->| ->]];try rewrite Yo by(pose proof(w2n_lt tx);lia);lia. }
pose proof(Yhdg pre bs pl rows n bo arr tx log origin buf address lo kb msg fence first tab region sys input ctxt s0 k lower en entry p child cm D U P Sys Main Layout Initial Data(eq_trans Di Dom) (eq_trans Bi Byte)At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP Logs Act(YyG _ _ _ _ _ _ SeedPre PriorMem)BaseBS AboveBuf EndBuf(proj1(proj2 Seed)_ Rt))as Frame.
rewrite Body in TimeP;cbn[snd]in TimeP.
transitivity(memory pre a0);[|symmetry;exact(PriorMem a0 Inside)].
refine(proj2(Yhdk pre bs pl rows n bo arr tx log buf msg fence first a0 Span input ctxt s0 k p z child(cr+n2w 103)%w lower r D Visit A Fr ltac:(lia)_ _(conj Seed(PriorMem a0 Inside))Body Flow TimeP _(Yhdh pre bs pl rows n bo arr tx log buf msg fence first a0 Span Low input ctxt s0 k p child D Visit A Fr))).
- change(Yhu(Yl p)child(cr+n2w 103)%w);rewrite E;exact(proj2(proj2 Mode)).
- intros w High.
exact(Y11 input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
- intros site x args body ls rt Seen Here Enter v y Call Good.
split;[exact(Move site x args body ls rt Seen Here Enter v y Call Good)|].
rewrite(Frame site x args body ls rt Seen Here Enter v y Call Good a0 Inside);exact(PriorMem a0 Inside).
Qed.
End Prologue.
End QcBF.
Module QcBG.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjC QX4 QcA2 QcAo Qc9z QcA3 Qc9y QC9 QgW Qc3h QGC Q7r QbcD QQx Qc9w Qbfy QbgA QdU QNU QTq QC8 QFh Qat Qzr QT QU QkW Qan Qaa Qao Qbp QaG QfE Qah QaE Qgy QfJ Qmf QQ Qa9 QYh Qac Qai Qaq QJ QaW Qab QY QN QG Qay Qak Qas Qad.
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
Theorem Yhdm head region tab input ctxt s0 k sys h op ev rec a lower kb:let f0:=Yax op in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb -> (op=241 \/op=242) ->mapped h ->YE h ev ->Yl h=Yl s ->Y7 s ->Ykx s bs pl rows n bo arr tx log builder msg fence first ev ->YkL bs pl rows n bo arr tx log buf msg fence first s ->YcD bs tx msg fence first s ev ->YH ev ->w2n rec+104<=w2n ev ->YeN ev rec a ->cellP s ev rec a(memory s a) ->forall site f args x p ls rt val z,(f=strlit "get_account" \/f=strlit "is_account_alive") ->YN site f args ->reached(before_mark Yb4(Yh f0))h site x ->Live ev rec a x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) -> (f=strlit "get_account" ->sender_site site=true) ->Yf7 head bs tab ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf z.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Op Mh Ev E Ga Root Tables Loc Fr Gap Clear Cell site f args x p ls rt val z Names Here At LiveX Enter Run Sender.
pose proof Layout as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Ylq s ws bs item(proj1 Cx)Placed)as(Low&End).
intros Seed KeyGap LogBuf EndBuf Old.
destruct(band_state_frame head x(set_locals ls(dec_clock x))bs tx msg fence first region tab log buf eq_refl Old)as(Own0&Pre).
pose proof(YyG _ _ _ _ _ _ Seed Pre)as Sy.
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
destruct(Yhby input ctxt s0 k en z val lower tab buf log region bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Path)U P Run(N.le_trans _ _ _ Time T) (proj1(proj1 Ix))Floor target Kp Kb Addr Own0 Sy KeyGap LogBuf EndBuf)as(Rz&Post).
exact(conj Rz(YIg head en z bs tab log buf Pre Post)).
+assert(Held:Yci en bs tx msg fence first target).
{ exact(conj Al(conj Wide(ex_intro _ owns(conj(YhI x en bs tx msg fence first owns eq_refl R)Own)))). }
destruct(YlT en bs tx msg fence first target Held(proj2(proj2(proj1 Ix))))as(Kp&Kb).
destruct(Yhc1 input ctxt s0 k en z val lower tab buf log region bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Path)U P Run(N.le_trans _ _ _ Time T) (proj1(proj1 Ix))Floor target Kp Kb Addr Own0 Sy KeyGap LogBuf EndBuf)as(Rz&Post).
exact(conj Rz(YIg head en z bs tab log buf Pre Post)).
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
exact(Yhd9 input ctxt s0 k sys en z val lower bs pl rows n bo arr tx log buf msg fence first(ev+n2w 240)%w head region tab D Sys Path U P Time Floor Before After Seed KeyGap LogBuf EndBuf(proj1(proj1 Ix)) (proj1 Ix)Addr KeyArg(conj Own0 Pre)Run).
Qed.
End Loss.
End QcBG.
Module QcBH.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QcAL QcB7 QcB6 QcB9 QcBG QcB1 Qc9y QC9 Qwd Qbbt Qc3h QbWm Q7r QbcD QUX QbdD QQx Q1q Qbd5 Q0e QbgB QdU QGb QYz QLm QbYf QbYg QTq QQh QC8 Qat Qzr QZ QT QkW Q0t QDS QbZ Qan Qao Qcd Qbp QaG QfE QbI Qah QaE QfJ Qbm Qqf QdI Qmf QyO QQ Qa9 QfH Qe8 Qac Qai Qaq QJ QaW Qab Qaj QY QN QG Qay QCE Qak QbS6 Qas Qa6.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Lemma Yhdn head region tab buf input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n rec+104<=w2n ev ->YaB x ev rec ->YeT x bs pl rows n bo arr tx log builder msg fence first ->YN site(strlit "ext_code_of")args ->reached(before_mark Yb4(Yh f0))h site x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YF1 bs tx(set_locals ls(dec_clock x)) ->Yf7 head bs tab ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf z.
Proof.
intros D start builder main Sys Handler U P Time Sponge Order Before KeyGap After Gap St Handles Here At Enter Run Key.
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
intros Outer LogBuf EndBuf Old.
exact(Yhdc input ctxt s0 k sys en z v lower head region tab buf bs pl rows n bo arr tx log builder msg fence first target D Sys Path U P ltac:(lia)Sponge KeyGap After Outer LogBuf EndBuf(band_state_frame head x en bs tx msg fence first region tab log buf eq_refl Old)RM C Idx Order Addr Mode Run).
Qed.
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
Lemma Yhdo head region tab input ctxt s0 k sys lower h pre op r ev rec kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let f0:=Yax op in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n(YD bs)+64<=w2n log -> (op=241 \/op=242) ->Yl h=Yl s ->evaluate(before_mark Yb4(Yh f0),h)=(r,pre) ->YaZ r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad s ev ->Y7 s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ykx s bs pl rows n bo arr tx log builder msg fence first ev ->YgRP s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->Tables s ->YcD bs tx msg fence first s ev ->Yf7 head bs tab ->128<=w2n buf ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf s ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\ band_state head bs tx msg fence first region tab log buf pre.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order KeyGap Op H Run Flow Before After Buffer Arena Fr Gap Stack Layout Init Safe Seed Target Outer B128 LogBuf EndBuf StartBand.
pose proof(proj2 Order)as OrderBand.
pose proof KeyGap as BandGap.
pose proof(reached_trans _ _ _ _ _ _ Sys Handler)as Hit.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
pose proof(YgaQ s bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h op ev rec lower D Sys Handler U P Time Floor Order Op Mh H Arena Init(proj1 Seed)Fr Stack)as Price.
set(LayoutAt:=band_state head bs tx msg fence first region tab log buf).
assert(M:mapped s)by(change(mapped(Yl s));rewrite<-H;exact Mh).
assert(Ev:YE h ev)by(change(YE(Yl h)ev);rewrite H;exact(proj1(proj1 Stack))).
pose proof(Yghy s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec(ev+n2w 112)%w lower kb D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap)as Accounts.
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
{ intros x z D0(Lx&T);exact(conj(YhdR head x z bs tx msg fence first region tab log buf Outer OrderBand EndBuf(refund_memory x z(proj1 D0))Lx)(Move x z D0 T)). }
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
3:{ exact(Yhda head region tab log buf start x z ev rec site' args p ls rt v bs tx msg fence first(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Outer OrderBand EndBuf Lx0). }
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
split.
+exact(proj1(YgaR input ctxt s0 k sys lower h f0 q args' y p' ls' rt' val' z' ev rec bs pl rows n bo arr tx log builder msg fence first D Sys Handler U P Time Floor Order Fr Gap St Ix Here' Path Enter' Body' Key)).
+intros Ry;exact(Yhdn head region tab buf input ctxt s0 k sys lower h f0 q args' y p' ls' rt' val' z' ev rec bs pl rows n bo arr tx log msg fence first D Sys Handler U P Time Floor Order Before KeyGap After Gap St Ix Here' Path Enter' Body' Key Outer LogBuf EndBuf Ry). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[YN]in Here';try contradiction;destruct Here' as[->_];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _(fun _ _=>Miss))));discriminate. }
destruct(classic(f=strlit "get_account" \/f=strlit "is_account_alive"))as[Account|OtherName].
{ destruct(Accounts Cls Cell site f args x p ls rt val z Account Here Visit I0 Enter Body Sender)as(Lz&W&Len).
apply Join;[exact Lz|exact(Yq7 s x z rec Rx W)|].
exact(Yhdm s bs pl rows n bo arr tx log buf address msg fence first lo head region tab input ctxt s0 k sys h op ev rec a lower kb D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap Cls Cell site f args x p ls rt val z Account Here Visit I0 Enter Body Sender Outer KeyGap LogBuf EndBuf Lx0). }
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
3:{ exact(YhdY head region tab x z ev rec args p ls rt _ bs pl rows n bo arr tx log buf msg fence first Mx Fr Ga(proj1(proj2 Wa))Lx Enter Body Good Key Outer BandGap B128 Lx0). }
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
2:{ refine(YhcW head u y bs tx msg fence first region tab log buf Outer OrderBand EndBuf _ Su).
refine(conj(f_equal snd E)(conj Dom(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory u). }
intros i I;unfold Yj;rewrite(f_equal fst E:memory y=memory u);exact(Ru i I).
*intros u y Fresh(Lu&Ru&Su);split.
-- exact(YgXu s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- split;[|exact(YhdZ head region tab log buf u y bs tx msg fence first Outer OrderBand EndBuf Fresh Su)].
destruct Fresh as(_&_&_&_&Hi).
exact(Yq7 s u y rec Ru(YS6 u y ev rec(proj1(proj2(proj1(proj1 Lu))))Gap Hi)).
*intros b ls0 ty val0 y Ent Run0.
destruct(Ext Yjn en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly&Kp&Pass).
exact(conj Ly(conj(Yq7 s x y rec Rx Kp)(Pass(band_state_frame head x en bs tx msg fence first region tab log buf eq_refl Lx0)))).
+destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz&Kp&Pass).
exact(Join Lz(Yq7 s x z rec Rx Kp)(Pass Lx0)).
- split.
2:{ intros i _;unfold Yj;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H) (conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split;[exact(band_state_frame head s h bs tx msg fence first region tab log buf H StartBand)|].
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
End QcBH.
Module QcBI.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QcBH QcB1 Qc9y QC9 QbeU QbeW QQ7 Qbbt Qc3h Q5O Q7r Qc1G QQx QdU QGb QbYe QC8 QbYk Qat Qzr QT Qfb QbZ Qan Qao Qbp QaG QfE QbI Q6L QaE QaU Qbm Qmf QaN QQ Qa9 Qai Qb9 QJ QaW Qab Qaj QY QN QG Qay Qld Qas Qa6.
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
Local Abbreviation Tables:=(YkL bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma Yhdp head region tab input ctxt s0 k sys lower h t op r ev rec kb:let f0:=Yax op in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->Yal bs tx -> (op=241 \/op=242) ->Yl h=Yl s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad s ev ->Y7 s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->QbZ.YaB s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ykx s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YcD bs tx msg fence first s ev ->let Layout:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in Yf7 head bs tab ->128<=w2n buf ->w2n log<=w2n buf ->w2n buf<=w2n tx ->let W:=band_state head bs tx msg fence first region tab log buf in W s -> (forall pre u en mid val,evaluate(before_mark Yb4(Yh f0),h)=(None,pre) -> (exists target,caller_path Yb4 target u(Yh f0)h) ->Yx pre=Yx u ->r=Some(panSem.Return val) ->reached(Yh f0)h Ybm en ->YE en ev ->Yx en=Yx u ->evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Yl t=Yl mid ->YFr u en ->Live ev rec(ev+n2w 112)%w pre ->record_words s pre rec ->Layout pre ->W pre ->W mid) ->W t/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycp t).
Proof.
intros f0 D start main Sys Hit U P Time Sponge KeyGap Order Op H Exec Flow Before After Buf Arena Mx Fr Gap St LayoutS Init Seed Target Layout Outer B128 LogBuf EndBuf W StartBand Push.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite H;exact Mx).
pose proof(YcS s ev rec St)as Lo.
pose proof(YPx s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h f0 ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutS)as Safe.
assert(Prefix:forall pre result,evaluate(before_mark Yb4(Yh f0),h)=(result,pre) ->YaZ result ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec/\Layout pre).
{ intros pre result Run Fl;exact(YhMy s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h pre op result ev rec kb D Sys Hit U P Time Sponge Order KeyGap Op H Run Fl Before After Buf Arena Fr Gap St LayoutS Init Safe Seed Target). }
assert(Write:forall pre result,evaluate(before_mark Yb4(Yh f0),h)=(result,pre) ->YaZ result ->W pre).
{ intros pre result Run Fl.
exact(proj2(proj2(Yhdo s bs pl rows n bo arr tx log buf address msg fence first lo head region tab input ctxt s0 k sys lower h pre op result ev rec kb D Sys Hit U P Time Sponge Order KeyGap Op H Run Fl Before After Buf Arena Fr Gap St LayoutS Init Safe Seed Target Outer B128 LogBuf EndBuf StartBand))). }
assert(Reject:forall pre,Live ev rec(ev+n2w 112)%w pre ->W pre ->YsJ pre t ev ->W t/\Ycp t).
{ intros pre((Watch&_) &_)L Tail.
destruct(YkJ s ev rec 112 Fr Gap St eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Cls:YeN ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply Ydy in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Away:forall i,List.In i Ykb ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply Ydy in Eq;cbn[Ykb List.In]in I;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(Tail s bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_& (Stack&_) &_) &Path).
split;[exact(YhdR head pre t bs tx msg fence first region tab log buf Outer(proj2 Order)EndBuf Path L)|].
exists ev,rec;auto. }
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Flow]. }
destruct(Ygdr h t f0 r ev(fun _=>True)Kind Shape Exec(fun _ _=>Logic.I))as[(ex&Early&_)|(target&pre&u&last&Cut&Run&Data&Path&At&Bind&Exit&_)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP&_&L).
destruct(Reject t LiveP(Write t _ Early eq_refl)(Y0c t ev))as(R&S0);auto. }
destruct(Prefix pre None Run I)as(LiveP&Record&L).
destruct(classic(YsJ pre t ev))as[Tail|No].
{ destruct(Reject pre LiveP(Write pre None Run I)Tail)as(R&S0);auto. }
assert(Arenas:forall en,reached(Yh f0)h Ybm en ->Y7 en).
{ intros en Here.
pose proof(reached_trans _ _ _ _ _ _ Hit Here)as A.
refine(Ywj input ctxt s0 k lower en D U P(reached_trans _ _ _ _ _ _ Sys A)_).
pose proof(YaP _ _ _ _ A)as T.
destruct(evaluate(Ybm,en))as[res z]eqn:E;cbn[snd]in T;pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(Yge6 f0 h t r ev Kind Mh Shape Arenas(ex_intro _ target(ex_intro _ pre(ex_intro _ u(ex_intro _ last(conj Cut(conj Run(conj Data(conj Path(conj At(conj Bind(conj Exit(or_intror No)))))))))))))as(p0&u0&R0&Path0&Data0& (en&mid&val&Eq&Reach&Act&E&Call&Back&Args) &_).
rewrite Run in R0;injection R0 as<-.
split;[|rewrite Eq;intros;discriminate].
exact(band_state_frame head mid t bs tx msg fence first region tab log buf Back(Push pre u0 en mid val Run Path0 Data0 Eq Reach Act E Call Back Args LiveP Record L(Write pre None Run I))).
Qed.
End Loss.
End QcBI.
Module QcBJ.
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
Import Qbdn QnS Qb8T QQ7 Qbyo Q4j Qbdx Qbdv Q7r QbcD Qc28 QQx Qbdu Qbfy Qbg6 Qbfw QbnU QbgA QbYn Qbdk Qr2 QFh QbZ QaF QbR QfE QyX Qn2 Qbm Qmf QaI Qbd Qay Qas QbWZ QbnT QbTl Qbmu QcC QDI QbnB QbnD QFp QbnE QbnF QbgF QGQ Qbg9 QbnM Qbg8 QbmO QT Qjd Qan Qbj QaG QQ Qac Qai QJ QaW Qab Qaj QY QN QG QHo QbnO QbnP QbnR QbnS QC8 Qbkl Qbkm Qat QaE Qc2E Qc1u Qc2I QcBF QcBI Qc9y Qc3h QcB3 Qc2D.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem paid_dispatch_band anchor region tab op input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yve start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->(op=241 \/op=242) ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->Yr6 msg tx s ->YeW bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfW s bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n pl ->Yf7 anchor bs tab ->88<=w2n bs ->128<=w2n buf ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->band_state anchor bs tx msg fence first region tab log buf s ->band_state anchor bs tx msg fence first region tab log buf t.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor KeyGap Op Fetch Call After Before Joint(_&Fields) (Target0&Marks&_)Layout Good SP Outer BaseBS B128 AboveBuf EndBuf StartBand.
destruct(YgwY start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf&Chain).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof Joint as Joint0;destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YE in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(YfN input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Site))as Ms.
refine(YhdU s t anchor region tab op bs tx log buf msg fence first Ms Outer(proj2 Order)EndBuf ltac:(tauto)Fetch Call _).
intros h y r LocalHit H Run Fl End.
pose proof(reached_trans _ _ _ _ _ _ Site LocalHit)as Hit.
assert(Kind:Yax op=guestFn_op_call \/Yax op=guestFn_op_callcode)by(destruct Op as[->| ->];[left|right];reflexivity).
pose proof(ex_intro _ aa(ex_intro _ ak L):Ykx s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(conj Ix(conj Fields Marks):YkL bs pl rows n bo arr tx log buf msg fence first s)as Seed.
pose proof(Target0 ev E)as Target.
refine(Yhdp s bs pl rows n bo arr tx log buf address msg fence first lo anchor region tab input ctxt s0 k sys lower h y op r ev rec kb D Root Hit U P Time Floor KeyGap Order Op H Run Fl Before After Buf Arena Ms Fr Sep(proj1 X)Layout Init Seed Target Outer B128 ltac:(lia)EndBuf StartBand _).
intros pre u en mid value Exec(target&PaidPath)Eq Ret Reach Act Data Gen Out Addresses Live Keep LayoutPre Held.
pose proof(reached_trans _ _ _ _ _ _ Root Hit)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Mh.
assert(Eh:YE h ev)by(change(YE(Yl h)ev);rewrite H;exact E).
assert(Flow:YaZ(@None(result 64)))by exact Logic.I.
pose proof(YPx s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Root Hit U P Time Floor KeyGap After Order Layout)as Safe.
assert(Ok:YD2 s pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(YgcX s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Root Hit U P Time Floor Order Before After Layout).
apply(Yghx s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb h op ev D Root Hit U P Time Floor Order Before After Layout Op Mh Eh H Arena Init Seed Target).
apply(YgcU s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Root Hit U P Time Floor Order Before After Layout).
apply(YgcS s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev lower D Root Hit U P Time Floor Order Op Mh H Arena Init Ix).
apply(YgXw s bs pl rows n bo arr tx log buf address msg fence first lo h op ev Op H Arena Init Mh Before After Safe).
refine(YgRR s bs pl rows n bo arr tx log buf address msg fence first lo start h pre _ None ev root stack rec tail l kb Kind Origin H Exec Flow Before After M Buf Arena Ms N X Layout Init Safe Seed _).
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
pose proof LayoutPre as(ws&item&labels&Work&PW&Placed&Loc&Prefix&Gap0&Regions).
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
pose proof(YgxR pre en mid ev rec tail root stack Men Aen Same Fr Sep Stack PreChain N Log Rows Gen)as Opened.
pose proof(proj1 Prefix)as PreCache.
destruct(Ylq pre ws bs item PreCache Placed)as(Bottom&Ceiling).
pose proof(YpV pre en ws item PreCache Same De Be)as(hp1&_&_&_&BaseWs&Name&_).
assert(BaseLow:sourceBase<=w2n bs)by lia.
refine(Yhdl pre bs pl rows n bo arr tx log s buf address lo kb msg fence first anchor region tab sys input ctxt s0 k lower en mid rec D U P Root AtEn Before After SP Layout _ Same De Be Clock BaseLow Tables Journal Keys Opened Dt Bt Good(ex_intro _ ev E)Outer BaseBS AboveBuf EndBuf KeyGap Held).
destruct(YhOK s bs pl rows n bo arr tx log buf address msg fence first lo(fun _ _=>False)input ctxt s0 k sys lower h pre op None ev rec kb D Root Hit U P Time Floor Order KeyGap Op H Exec Flow Before After Buf Arena Fr Sep(proj1 X)Layout Init Safe Seed Target)as(((_& ((Data1&_) &_)) &_) &_&_).
intros ws0 item0 L0 _ _ Rows0 Cache;exact(conj(proj1 Data1 L0 Rows0)(proj2 Data1 ws0 item0 kb Cache)).
Qed.
End QcBJ.
Module QcBK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QblH Qb8T QbWa QbiY QbWZ Qbbt Qy7 QbRx Qnf QbiF QbiL Qbfw Qbie Qbis Qbig Qbip Qbik Qbbp Qbii QC8 QbWV QbmA QcM Qat QT Qgi Qan FrameIterationWork QaE Qn2 QfJ QQ Qbd Qai QJ Qab QY QN QG Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Import Parameters SourceSemantics.
Import QaJ QcAz Qc9y Qc3h QcAE.
Import ListNotations.
Import Qbdn QbdZ Qb8T Qc1u QbdA Q4j QbYw Qbmw Qc1x Qbfw QTq Qbeg QC8 Qbdk Qc1y Qbn6 Qat QT Qan QaE Qn2 QQ QaI Qbd Qai QJ Qab QY QN QG Qay Qc26 QcBA QbTl.
Import alignment.
Import QcBJ QbWa QbWZ.
Theorem Yhdq input ctxt s0 k sys lower(x t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo kb head region tab:let s:=dec_clock x in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head YR s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yr6 msg tx x ->w2n YG<=w2n pl ->Yve start head x lower bs pl rows n bo arr tx log buf address msg fence first lo ->YfW x bs pl rows n bo arr tx log buf address msg fence first lo ->88<=w2n bs ->YeW bs tx msg fence first x ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbX start x ->Yfh bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->128<=w2n buf ->Yf7 head bs tab ->w2n(YD bs)+64<=w2n log ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->YhcK[241;242;244;250;255;85;84;60;49;63;59;71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf ->YhcK[244;250;255;85;84;60;49;63;59;71;93;160;161;162;163;164]head x t bs tx msg fence first region tab log buf.
Proof.
intros s D start main M Base Sys Path At U P Time Floor Orders SP Funding Good BaseBS Read Before After Layout Sep Bank Live Low Seed KeyGap LogBuf EndBuf(Fin&Disp).
split;[exact Fin|].
intros pc u op en Site Fetch Cheap Arith Writers Other Call End Ia.
destruct(classic(w2n op=241 \/w2n op=242))as[Kind|Ne].
2:{ refine(Disp pc u op Site Fetch Cheap Arith Writers _ Call End Ia).
intros[E|[E|Bad]];[apply Ne;auto|apply Ne;auto|exact(Other Bad)]. }
assert(Eq:Yl en=Yl x)by reflexivity.
assert(Le:clock en<=clock x)by(pose proof(Yay _ _ _ _ Site)as Hc;change(clock en<=clock x-1)in Hc;lia).
refine(paid_dispatch_band head region tab(w2n op)input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M Base U P Sys Path(reached_trans _ _ _ _ _ _ At Site)Time _ Floor KeyGap Kind Fetch Call After Before(YpD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live) (Y8a msg tx x en eq_refl Orders) (Yn6 bs tx msg fence first x en Eq Read) (YjF start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout) (Ywm bs pl rows n bo arr tx log buf address msg fence first lo x en eq_refl Good)SP Seed BaseBS Low LogBuf EndBuf Ia).
- destruct Funding as(cut&pre&A&B&C&L&E&Rest).
exists cut,pre;exact(conj A(conj B(conj C(conj L(conj(eq_trans Eq E)Rest))))).
Qed.
End QcBK.
Module QcBL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjC QC9 QBJ QgW QGC Q7r QbcD QQx Qbfz Qbfy QdU QbYf QTq QC8 Qat QZ QT QU QkW Qan Qao Qah QaE Qgy Q4F QQ Qa9 QYh Qac Qai Qaq QJ QaW Qb0 Qab QY QN QG Qak Qc9y Qc3h QcB1 Qay QcA3 QcA2 Qc9z Qc9w.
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
Theorem create_account_band head region tab ws input ctxt s0 k sys h ev rec lower kb a:let f0:=guestFn_op_create in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped h ->Yl h=Yl s ->YkL bs pl rows n bo arr tx log buf msg fence first s ->YcD bs tx msg fence first s ev ->YH ev ->w2n rec+104<=w2n ev ->YeN ev rec a ->forall site args x p ls rt val z,YN site(strlit "get_account")args ->reached(creation_prefix false)h site x ->Live ev rec a x ->Yj x ev 112=Yj s ev 112 ->QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->88<=w2n ws ->w2n ws+40<=w2n bs ->Ya5 start ws ->Yf7 head bs tab ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf z.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Mh E Tables Loc Fr Gap Clear site args x p ls rt val z Here At LiveX Keep Enter Run Low End Work Outer KeyGap LogBuf EndBuf Prior.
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
destruct(band_state_frame head x en bs tx msg fence first region tab log buf eq_refl Prior)as(Rg&Old).
pose proof(YyG _ _ _ _ _ _ Outer Old)as Seed.
enough(Held:band_state en bs tx msg fence first region tab log buf z)by exact(conj(proj1 Held)(YIg _ _ _ _ _ _ _ Old(proj2 Held))).
destruct Mode as[Mode|(Al&Wide&owns&R&Own)].
+assert(KeyArg:Yec en bs tx target).
{ destruct Mode as[Lo|Hi];[exact(YpH en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left]. }
destruct(Ygl en bs tx target(proj2(proj2(proj1 Ix)))KeyArg)as(Kp&Kb).
exact(Yhby input ctxt s0 k en z val lower tab buf log region bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Path)U P Run(N.le_trans _ _ _ Time T) (proj1(proj1 Ix))Floor target Kp Kb Addr Rg Seed KeyGap LogBuf EndBuf).
+assert(Held:Yci en bs tx msg fence first target).
{ exact(conj Al(conj Wide(ex_intro _ owns(conj(YhI x en bs tx msg fence first owns eq_refl R)Own)))). }
destruct(YlT en bs tx msg fence first target Held(proj2(proj2(proj1 Ix))))as(Kp&Kb).
exact(Yhc1 input ctxt s0 k en z val lower tab buf log region bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Path)U P Run(N.le_trans _ _ _ Time T) (proj1(proj1 Ix))Floor target Kp Kb Addr Rg Seed KeyGap LogBuf EndBuf).
Qed.
End Loss.
End QcBL.
Module QcBM.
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
Import QC9 QbdF QTd QbWm Q7r QQx Qbcw Qbcs QGb QTq QC8 Qat QvH Qan Qao QbI QaE QQ QN Qas Qad QbcY Qc9y Qc3h QcB1 Qay Qaa.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section Prefix.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Context(ev rec watch:word 64)(Level:w2n rec<=w2n watch).
Local Abbreviation Live:=(fun x=>Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch x/\record_words s x rec).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Floor:w2n YG<=w2n bs) (Before:w2n bs+80<=w2n log)(After:w2n log+YP<=w2n tx).
Context(start:S)(kb:word 64).
Hypothesis Layout:storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Context(head:S)(region:word 64->N->Prop)(tab:word 64).
Local Abbreviation Has:=(fun x=>band_state head bs tx msg fence first region tab log buf x).
Theorem Yhdr h early second:Yf7 head bs tab ->w2n(YD bs)+64<=w2n log ->w2n buf<=w2n tx ->mapped h ->YgaW s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch h second ->Y5X(creation_cut early second)h(fun x=> ((Ylk s x bs tx msg fence first ev rec watch/\ Has x/\YvM s bs pl rows n bo arr tx log buf address msg fence first lo ev x/\ YkL bs pl rows n bo arr tx log buf msg fence first x/\Ymi s x ev msg) /\ Yad x ev/\Y7 x) /\record_words s x rec).
Proof.
intros Seed KeyGap EndBuf M Steps;apply(YgZk _ h _ M).
intros k size f args x hp en b ls rt val z Fill Visit(((W&Lx&Rest) &Bg) &Rx)H Max Room Mem Gl D B Key Enter Run.
assert(I:Live x)by exact(conj(conj(conj W Rest)Bg)Rx).
assert(Out:fresh_output x z hp(Yac hp size)).
{ refine(Steps k size f args x hp en b ls rt val z Fill(YgZZ early second _ _ _ _ Visit)I H Max(Room _)Mem Gl D B Key Enter Run).
destruct I as((_&_&q&fp&sp& (Q&_) &_&Bound&_) &_).
pose proof(Yde x hp q H Q)as ->;exact Bound. }
destruct(YgaV s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch Level Fr Gap Floor Before After start kb Layout x z hp _ Out I)as(((Wz&RestZ) &BgZ) &Rz).
refine(conj(conj(conj Wz(conj _ RestZ))BgZ)Rz).
pose proof(proj1(YgYq s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch Level Fr Gap Floor Before After start kb Layout x z hp _ Out(proj1 I)))as Res.
destruct Lx as(R&Old);split;[exact(Res _ R)|].
destruct R as(hp0&_&_&_&Ptr&_&_&BT&TF&FM&MF&FH&_).
pose proof(Yde x hp hp0 H Ptr)as Eq;subst hp0.
pose proof Seed as(_&_&G1&G2).
intros q Iq.
assert(Range:w2n bs<=w2n q/\w2n q+8<=w2n tx).
{ destruct Iq as[Range|[->| ->]];try rewrite Yo by(pose proof(w2n_lt tx);lia);lia. }
rewrite(fresh_low _ _ _ _ Out q ltac:(lia)ltac:(lia));exact(Old q Iq).
Qed.
End Prefix.
End QcBM.
Module QcBN.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdG QC9 QbdM QbnW QbdL QBJ Qbwx QbeO QbdF QbWm Q7r QQx Qbcs Qbfz QdU QGb QYz Qbmx QLm QbYf QbYg QTq QQh Qbwb QC8 QbWV QFh Qat QZ QT Qag QkW Qaw Qd3 QbZ Qan QaF Qao QbI Qah QaE QfJ QbEz Qcm Q4F Qbm Qqf QdI Qmf QQ Qa9 QfH Qac Qai Qaq QJ Qab Qaj QY QlJ QN QG Qas Qc2K Qc2L Qc1w Qc1z Qc9y Qc3h QcB1 Qay QcBL QcBM QcB7.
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
Theorem Yhds head region tab input ctxt s0 k sys d lower h pre early second r ev rec kb watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Yz d ->reached Yz d(Yh(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->Yl h=Yl s ->evaluate(Qbcs.creation_cut early second,h)=(r,pre) ->YaZ r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad s ev ->Y7 s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->YeN ev rec watch ->Ye3 ev rec watch ->cellP s ev rec watch(memory s watch) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ykx s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->YcD bs tx msg fence first s ev ->Yf7 head bs tab ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf s ->Live ev rec watch pre/\record_words s pre rec/\ band_state head bs tx msg fence first region tab log buf pre.
Proof.
intros D start main Sys Dispatch Handler U P Time Floor Order H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell Layout Init Seed Target Outer KeyGap LogBuf EndBuf Prior.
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
pose proof(Yhdr s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch(proj1(proj2(proj2 Cls)))Fr Gap Floor Before After start kb Layout head region tab h early second Outer KeyGap EndBuf Mh Out)as Pair.
set(LayoutAt:=fun x=>band_state head bs tx msg fence first region tab log buf x).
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
{ intros x z D0(Lx&T);exact(conj(YhdR head x z bs tx msg fence first region tab log buf Outer(proj2 Order)EndBuf(refund_memory x z(proj1 D0))Lx)(Move x z D0 T)). }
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
+split;[exact(band_state_frame head s h bs tx msg fence first region tab log buf H Prior)|].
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
destruct(YghJ s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h ev rec lower kb a D Sys Handler0 U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z Here Visit I0 Keep Enter Body)as(Lz&W&_).
apply Join;[exact Lz|exact(Yq7 s x z rec Rx W)|].
pose proof Layout as(ws&item&items&Work&PW&Placed&Loc&Cx&_).
destruct(Ylq s ws bs item(proj1 Cx)Placed)as(Low&End).
exact(create_account_band s bs pl rows n bo arr tx log buf address msg fence first lo head region tab ws input ctxt s0 k sys h ev rec lower kb a D Sys Handler0 U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z Here Visit I0 Keep Enter Body Low End Work Outer KeyGap LogBuf EndBuf Lx0). }
subst f.
{ destruct(YgZ Yjy _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;apply Join.
3:{ exact(Yhda head region tab log buf start x z ev rec site' args p ls rt v bs tx msg fence first(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Outer(proj2 Order)EndBuf Lx0). }
2:{ exact(Yq7 s x z rec Rx(Y57 start x z site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good)). }
split.
- destruct(YYP start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y5W _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(YqY s x z ev msg Saved(conj Low High))).
- exact(proj2(YGx start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
Qed.
End Loss.
End QcBN.
Module QcBO.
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
Import QDI QgW QKB Qbkl Qbkm QA3 QbnS QbnP QFp QbnO QdU Qb3 QC8 Qat QZ QT QcP Qch QcK Qjd Qan Qaa QaG Qah QaE QbK QQ QbO Qac Qai QAl Qaf QJ Qab QY QN Qdm QG QcBC QcBE QbWZ Qc3h Qc9x QaQ Qc9z Qc9w Qlw Qd3 Qao Qay.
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
Lemma creation_child_band region tab sys input ctxt s0 k lower(entry final:S)child cr cm sender recipient out:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_frame_start)entry ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n pl ->storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step entry ->evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->lower<=clock final ->sourceBase<=w2n bs ->YE entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yj entry child 112=panSem.Word cm ->Yek(w2n cr)(globals entry) ->Yhu entry child(cr+n2w 103)%w ->Ready entry ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->Yj entry cm 16=panSem.Word sender ->Yj entry cm 32=panSem.Word recipient ->Ycv bs tx msg fence first entry sender ->Yci entry bs tx msg fence first recipient ->YfW origin bs pl rows n bo arr tx log buf address msg fence first lo -> (exists e,YE origin e) ->Yf7 pre bs tab ->88<=w2n bs ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->w2n(YD bs)+64<=w2n log ->YZ pre bs tx msg fence first(band_owns region bs buf) ->Ypc pre entry bs tab log buf ->Ypc pre final bs tab log buf.
Proof.
intros D start U P Sys Main Before After Front Layout Prior Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C Logs Current SeedPre BaseBS AboveBuf EndBuf KeyGap Rt0 OpenKeep.
pose proof(reached_trans _ _ _ _ _ _ Sys Main)as R.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M R)as Mi.
pose proof(YeQ input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
pose proof SeedPre as(_&_&Bt0&Tk).
pose proof(proj1(proj1 Init))as(h0&_&_&_&_&_&Lim0&_&TF&FM&Top&FH&_).
change(w2n h0<=scratchStart)in Lim0.
intros a0 Inside.
assert(Span:w2n bs<=w2n a0/\w2n a0+8<=w2n tx).
{ destruct Inside as[Range|[->| ->]];try rewrite Yo by(pose proof(w2n_lt tx);lia);lia. }
assert(Away:Ye3 child cr a0).
{ pose proof(proj2 Fr)as(Roof&_).
change scratchEnd with 2965299200 in Roof.
split;[intros i I|];intro Eq;subst a0.
- cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;rewrite Yo in Span by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite Yo in Span by(change(dimword 64)with 18446744073709551616;lia);lia. }
transitivity(memory entry a0).
2:exact(OpenKeep a0 Inside).
refine(proj2(Y2x entry final child cr a0 out Mi Empty Ev Cur Fr Gap Away _ Run)).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ Pro Run Body))as Cut.
pose proof(YQB pre bs pl rows n bo arr tx log builder msg fence first entry p E Init)as Seed.
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Act:YE p child)by(change(YE(Yl p)child);now rewrite E).
assert(Cells:forall q i,Yj p q i=Yj entry q i)by(intros;unfold Yj;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
pose proof(Ycf entry p _ _ _ _ _ _(Ya3 entry p _ _ _ _ _ E)C)as Key.
pose proof(Yggl input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient D U P Visit Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgU entry p _ _ _ _ _ sender(Ya3 entry p _ _ _ _ _ E)A) (or_intror Key))as Move.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yo;pose proof(w2n_lt child);lia).
pose proof(layout_same origin bs pl rows n bo arr tx log buf address msg fence first lo kb Before After entry p E Prior)as Initial.
assert(Old:Ypc pre p bs tab log buf).
{ intros q I;rewrite(f_equal memory E:memory p=memory entry);exact(OpenKeep q I). }
pose proof(transfer_switch_band tab region origin buf address lo kb sys input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log msg fence first sender recipient D U P Sys(reached_trans _ _ _ _ _ _ Main Pro)Layout Initial Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgU entry p _ _ _ _ _ sender(Ya3 entry p _ _ _ _ _ E)A) (or_intror Key)Logs Current(YyG _ _ _ _ _ _ SeedPre Old)BaseBS AboveBuf EndBuf(proj1(proj2 Seed)_ Rt0))as KeepLayout.
transitivity(memory pre a0);[|symmetry;exact(Old a0 Inside)].
refine(proj2(Yhdk pre bs pl rows n bo arr tx log buf msg fence first a0 Span input ctxt s0 k p z child(cr+n2w 103)%w lower r D Visit Act Fr ltac:(lia)_ _(conj Seed(Old a0 Inside))Body Flow Cut _(Yhdh pre bs pl rows n bo arr tx log buf msg fence first a0 Span Low input ctxt s0 k p child D Visit Act Fr))).
- change(Yhu(Yl p)child(cr+n2w 103)%w);now rewrite E.
- intros w High site s args b ls rt Reach Here Enter outcome t Call Good.
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(_&_&Keep).
refine(Keep w ltac:(lia)_).
intros u y rv Seen Exit.
pose proof(YbI _ _ _ _ _ _ _ _ _ Reach Here Enter)as At.
pose proof(YJ _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Visit Reach))as Cs.
assert(B:b=Yh guestFn_move_ether)by(rewrite(Qch.entry_body s _ _ _ _ _ Cs Enter);reflexivity).
rewrite B in At.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Read.
refine(YftS input ctxt s0 k p u y rv w lower D U P(N.le_trans _ _ _ Cut(Ya7 _ _ _ _ _ _ _ _ Read Body Exit))Visit Read ltac:(lia)_ Exit).
rewrite G;destruct Order as(fp&sp&Fp&Sp&Le);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
- intros site s args b ls rt Reach Here Enter outcome t Call Good.
split.
2:{ rewrite(KeepLayout site s args b ls rt Reach Here Enter outcome t Call Good a0 Inside);exact(Old a0 Inside). }
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(Tt& (Rt&Kt&Lt) &_).
destruct Seed as(_&Rp&Kp&_).
split;[exact Tt|split;[intros owns H;exact(Rt owns(Rp owns H))|]].
split;[intros i I;exact(eq_trans(Kt i I)(Kp i I))|exact Lt].
Qed.
End Prologue.
End QcBO.
Module QcBP.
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
Import QDI Qbnf Qbng QJO Qbyw Qbfh QJP Qbfg Qbkm QbWZ QxH QbgR Qb3 QbnN Qag Qb9 Qab Qae Qas QgW Qbfr Qbye Qbnh Qbyv QbfY Qblz Qbkl QA3 Q4j QdU QC8 QbWV Qat QZ Qhg QT QU QbZ Qan QaF Qaa QbL Qao Qbj QbR QaE QQ QbF Qai QAI QJ QaW QY Qdm QG Qay Qba Qc2R QMD QcBO Qc9y Qc9z Qc3h Qc9w Qc2S.
Open Scope N_scope.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yhdt(head:S) (region:word 64->N->Prop) (tab:word 64) (start s:S)bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=forall(a z last:S)ev rec ca sender sp m v,reached Yz s Yfw z/\evaluate(Yfw,z)=(Some(panSem.Return v),last) /\ mapped z/\YH ev/\w2n rec+104<=w2n ev/\ w2n m+176<=w2n sp/\w2n sp<=w2n rec/\ empty_word z/\FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\ FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\ Ya z(strlit "cm")m/\Ya z(strlit "kind")(n2w 2) /\ YiX z(strlit "csnap"::YfT) /\Ya z(strlit "child_mark")sp/\ Ya z(strlit "out_start")(n2w 0) /\Ya z(strlit "out_size")(n2w 0) /\ Ya z(strlit "contract_address")ca/\ Yj z m 16=panSem.Word sender/\Yj z m 32=panSem.Word ca/\ Ybw z bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ Ycv bs tx msg fence first z sender/\Yci z bs tx msg fence first ca/\ (forall q,w2n sp<=w2n q ->memory z q=memory a q) /\ scratchStart<=w2n rec/\YaB a ev rec/\YaB z ev rec/\ Ypu a ev rec/\Yj a ev 216=panSem.Word(n2w 0) /\ (exists tail root stack,YaI a ev rec tail/\nested_frames root stack((ev,rec)::tail)) /\ storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb/\ Yn4 s z bs pl rows n bo arr tx log buf address msg fence first lo kb ->band_state head bs tx msg fence first region tab log buf z ->band_state head bs tx msg fence first region tab log buf last.
Theorem Yhdu head region tab input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let boot:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->reached QG.entry_call boot main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n YG<=w2n pl ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfW s bs pl rows n bo arr tx log buf address msg fence first lo ->Ycp s ->Yf7 head bs tab ->88<=w2n bs ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->w2n(YD bs)+64<=w2n log ->Yhdt head region tab boot s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D boot main builder U P Sys Dispatch Clock Floor Front Before After Layout Good Placed Outer BaseBS AboveBuf EndBuf KeyGap.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
pose proof(N.le_trans _ _ _ Clock(YaP _ _ _ _ Dispatch))as Time.
unfold Yhdt.
pose proof(YhOj input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf address msg fence first lo kb D U P Sys Dispatch Clock Floor Front Before After Layout Good Placed)as Rel.
intros a z last ev rec ca sender sp m v Data(X&Old).
split;[exact(proj1(proj2(Rel a z last ev rec ca sender sp m v Data)_ X))|].
destruct Placed as(parent&pr&_&_&_&E0&_).
destruct Data as(Reach&Eval&Mz&Fr&Sep&Room&Cap&Empty&Ez&Cz&Ptr&Cm&Kind&Sc&Sp&Off&Size&Ca&From&Target&Tbl&Sender&K&High&_&_&_&_&_&_&Stored&Prior).
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(Yggg Yz s z last m ca ev rec sp v Mz Cm Kind Sc Sp Off Size Ca Ez Cz Reach Eval)as(op&opened&child&cr&entry&final&out&Path&E&Msg&Tag&Open&At&_&G&Act&C&_&Record&SavedMark&_&Output&_&Other&Call&End).
pose proof(YZj input ctxt s0 k lower _ s z D U P Site Reach Time)as Arena.
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YWE op opened entry m ca ev rec child cr Mop ltac:(change(Y7(Yl op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Empty)Fr ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)Bound BeforeEv ltac:(unfold Yj;rewrite Me;exact Target)Msg Tag Open G C Other)as(Fc&Bottom&Gap&Cut&Link&To&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yn in Hp;rewrite Ge in Hp.
destruct(YNE bs pl rows n bo arr tx log buf msg fence first z op ca E Tbl K)as(Tp&Kp).
pose proof(YWD op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop(eq_trans(YbJ _ _ _ _ At)(eq_sym(YbJ _ _ _ _ Path))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J).
rewrite Ge in J.
assert(Sw:YnX z entry bs tx msg fence first).
{ destruct Switch as(Preserve&Fields&Links).
split.
- intros owns Rt;exact(Preserve owns(Ya3 z op bs tx msg fence first E owns Rt)).
- split;[|exact Links].
intros i I;rewrite(Fields i I);unfold Yj;now rewrite Me. }
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J.
pose proof Stored as(_&_&LL&_&_&_&_&_&_&Seed).
destruct Seed as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
destruct Dir as(_&_&_&_&_&_&J0&_);exact J0. }
assert(Sent:Yj entry m 16=panSem.Word sender).
{ unfold Yj;rewrite Upper by(rewrite Yo by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:Ycv bs tx msg fence first entry sender).
{ exact(YgU z entry _ _ _ _ _ sender(proj1 Sw)Sender). }
assert(Keys:forall key,In key Yro ->FLOOKUP(globals entry)key=FLOOKUP(globals z)key).
{ intros key I0.
pose proof(proj1(forallb_forall _ _)Y0Y key I0)as Pass;apply andb_true_iff in Pass as[Cl B].
rewrite G,(Yap _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge. }
pose proof(proj1 Tbl)as(hp&old&fresh&warm&H&Al&Lim&BT0x&TF0&FM0&Top0&FH0&_).
change(w2n hp<=scratchStart)in Lim.
assert(Initial:Yn4 s entry bs pl rows n bo arr tx log buf address msg fence first lo kb).
{ refine(YgxN s z entry hp hp bs pl rows n bo arr tx log buf address msg fence first lo kb H(Hp hp H)Al(conj(N.le_refl _)Lim) (eq_trans(YbJ _ _ _ _ At)(eq_sym(YbJ _ _ _ _ Reach))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Reach)))Keys Before After _ Prior).
intros;apply Lower;lia. }
assert(Low:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Floor).
assert(Mem:Ypc z entry bs tab log buf).
{ pose proof Outer as(_&_&BT0&TK).
intros q I;apply Lower.
destruct I as[Range|[->| ->]];try rewrite Yo by(pose proof(w2n_lt tx);lia);lia. }
pose proof(creation_child_band z bs pl rows n bo arr tx log s buf address lo kb msg fence first region tab sys input ctxt s0 k lower entry final child cr m sender ca out D U P Sys(reached_trans _ _ _ _ _ _ Dispatch At)Before After Front Layout Initial Call TimeE Low Act C Fc Bottom Gap Link Order Fresh(conj Te Sw)Journal Sent To SenderEntry Ke Good(ex_intro _ parent E0) (YyG _ _ _ _ _ _ Outer Old)BaseBS AboveBuf EndBuf KeyGap X Mem)as Final.
intros q I;rewrite(f_equal fst End:memory last=memory final), (Final q I);exact(Old q I).
Qed.
End QcBP.
Module QcBQ.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qez QaD QgW QZ QT QU QQ Qab Qdm Qau QaT Qae QbA Qa0 Qaz QcAH.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_mark_account_created).
Local Definition created_row:=Build_record_table 56 20 24 8.
Local Definition created_mark:=Yd5 56 "addr".
Local Definition marked_return:prog 64:=panLang.Return(Const(n2w 0)).
Local Example created_mark_shape:body=Seq created_mark marked_return.
Proof. reflexivity. Qed.
Theorem Yhdv {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr ret:let R:=fun st=>Ybw st bs pl rows n bo arr tx log builder msg fence first in mapped s ->R s ->Ya s(strlit "addr")addr ->Yci s bs tx msg fence first addr ->evaluate(body,s)=(Some(panSem.Return ret),t) ->88<=w2n bs ->forall a,w2n bs<=w2n a ->w2n a+8<=w2n tx ->memory t a=memory s a.
Proof.
intros R Map Ready Addr Safe Run.
rewrite created_mark_shape in Run.
destruct(YaE created_mark marked_return s t ret eq_refl Run)as(mid&Mark&Tail).
change(evaluate(panLang.Return(Const(n2w 0)),mid)=(Some(panSem.Return ret),t))in Tail.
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
intros Base.
pose proof(proj1(proj2(proj2 Ready))created_row _ Member Cell)as Bound.
refine(YhcQ s mid hp row addr bs tx Map Ptr Hi Live Base ltac:(lia)ltac:(lia)ltac:(lia)_).
right;exists en,fin,value;exact(conj Entry(conj Exit(conj T(conj K(conj V Body))))).
Qed.
End QcBQ.
Module QcBR.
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
Import QFe Qjn QgW QUl Qblr Qbl2 QTd Qbf8 QE2 Qb3 QbmU QFt QbNy Q1d Qat QT QU Qan Qvk QaF Qah Qvg QyM QaE QQ QbO Qa9 Qai QJ QaW Qb0 Qab Qaj QY QN Qdm QG Qay Qae QcA3 QcAt Qc9z Qc9x QaQ Qc9w Qc3h Qaa.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation nonce:=(Yh guestFn_increment_nonce).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Theorem Yhdw tab region input ctxt initial k sys d(s t:S)ca lower ws item kb L bs pl rows n bo arr tx log buf address msg fence first lo ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let Tables:=fun u:S=>Ybw u bs pl rows n bo arr tx log builder msg fence first in let Rows:=fun x:S=>YbK x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in let Cache:=fun x:S=>YbQ x ws item kb bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call boot main sys ->reached main sys Yz d ->reached Yz d nonce s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->lower<=clock(snd(evaluate(main,sys))) ->mapped s ->Tables s ->Ya s(strlit "addr")ca ->Yci s bs tx msg fence first ca ->w2n YG<=w2n bs ->Yal bs tx ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Ya5 boot ws ->88<=w2n ws ->w2n ws+40<=w2n bs ->Yhe bs pl bo tx log msg fence L item ->Rows s ->Cache s ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->Yf7 s bs tab ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->YZ s bs tx msg fence first(band_owns region bs buf) ->Ypc s t bs tab log buf.
Proof.
intros D boot main builder Tables Rows Cache Sys Dispatch Path U P Clock M I Addr Key Floor Order High After Work Base Span Gap Rs Cs Call Outer AboveBuf EndBuf Rt.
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
pose proof Ru as(prior& (rn&_&_& (ptr&outer&registry&_&_&_&Dir&_) &_) &_).
pose proof Dir as(_&_&_&_&_&_&J&Cap&_).
pose proof New as(R&Index&Ord1&All).
pose proof(Yeg s g bs pl rows n bo arr tx log builder msg fence first(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)I)as Tg.
pose proof(Ycf s g _ _ _ _ _ _(Ya3 s g _ _ _ _ _ E)Key)as Kg.
destruct(YlT g bs tx msg fence first ca Kg(proj1(proj2 Tg)))as(Tk&Bk).
pose proof(Ya7 _ _ _ _ _ _ _ _ Visit Call Get)as Tl.
assert(Mem:memory g=memory s)by exact(f_equal memory E).
destruct(Yhc1 input ctxt initial k g z val lower tab buf log region bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Site Visit)U P Get ltac:(lia) (proj1 Tg)Floor ca Tk Bk Arg(Ya3 s g _ _ _ _ _ E _ Rt) (YyG s g bs tab log buf Outer ltac:(intros q Iq;now rewrite Mem))High ltac:(lia)EndBuf)as(_&Band).
destruct Live as(p&_&_&_&Hp&_&_&BT&TF&FM&MF&FH&_).
pose proof(fresh_old _ _ _ _ Fresh)as Hp0.
unfold Yn in Hp,Hp0;rewrite Hp in Hp0;injection Hp0 as<-.
assert(Init:Ypc s u bs tab log buf).
{ intros a InBand.
pose proof Outer as(_&_&G1&G2).
assert(Bounds:w2n bs<=w2n a/\w2n a+8<=w2n tx).
{ destruct InBand as[Range|[->| ->]];try rewrite Yo by(pose proof(w2n_lt tx);lia);lia. }
rewrite(fresh_low _ _ _ _ Fresh a ltac:(pose proof(proj1 Work);lia)ltac:(lia)),(Band a InBand),Mem;reflexivity. }
pose proof(YhdH bs pl rows n bo arr tx log buf address msg fence first lo boot u last v ca L ws item kb tab M0(reached_trans _ _ _ _ _ _ Site At)Base Span Gap Order High After New K Ru Cu A(or_intror(Ycf s u _ _ _ _ _ _ Pass Key))Body(YyG _ _ _ _ _ _ Outer Init)ltac:(lia)AboveBuf EndBuf)as Last.
intros q Iq;rewrite(f_equal memory End:memory t=memory last),(Last q Iq);exact(Init q Iq).
Qed.
End QcBR.
Module QcBS.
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
Import QFe Qjn Qbni QgW Qbl1 Qblq QxL Qbls QbfY QbgR Qbfa QbmU QFt QbNy QC8 Qat QT Qan Qvk QaF Qah QyM QaE QQ Qa9 Qac Qai QJ Qb0 Qab QY QN Qdm QG Qay Qb3 QcBQ QcBR QcAt Qc9z Qc9x QaQ Qc9w Qc3h Qaa.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yhdx tab region input ctxt initial k sys d(s z:S)ca lower ws item kb L bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let Tables:=fun u:S=>Ybw u bs pl rows n bo arr tx log builder msg fence first in let Rows:=fun x:S=>YbK x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L in let Cache:=fun x:S=>YbQ x ws item kb bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call boot main sys ->reached main sys Yz d ->reached Yz d(Yh guestFn_start_child)s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->lower<=clock(snd(evaluate(main,sys))) ->storage_layout boot d bs pl rows n bo arr tx log buf address msg fence first lo kb ->Tables s ->Yci s bs tx msg fence first ca ->w2n YG<=w2n bs ->Yal bs tx ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Ya5 boot ws ->88<=w2n ws ->w2n ws+40<=w2n bs ->Yhe bs pl bo tx log msg fence L item ->Rows s ->Cache s ->creation_trace s ca z ->Yf7 s bs tab ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->YZ s bs tx msg fence first(band_owns region bs buf) ->Ypc s z bs tab log buf.
Proof.
intros D boot main builder Tables Rows Cache Sys Dispatch Path U P Clock Layout Ts Ks Floor Order High After Work Base Span Gap Rs Cs(a&b&c&v&e&f&A& (Del&_&ret&Done) &B& (Mark&Arg&rv&Mk) &E& (Inc&Addr&ri&Run) &F)Outer AboveBuf EndBuf Rt.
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
destruct(Ygg1 input ctxt initial k d d a b bs pl rows n bo arr tx log buf address msg fence first lo kb ca ret D Sd Da eq_refl Layout Ma Ta Ka Order Before After Done)as(Tb&Kb&Transfer&_).
destruct(Frame b c B Rb Cb)as(Rc&Cc).
destruct(YNE bs pl rows n bo arr tx log buf msg fence first b c ca B Tb Kb)as(Tc&Kc).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sd(reached_trans _ _ _ _ _ _ Path Mark)))as Mc.
destruct(Ygtx c v bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ws item kb ca rv Mc Before After Tc Arg Kc Rc Cc Mk)as(Rv&Cv).
destruct(YUr c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Arg Kc Mk)as(Tv&Pass&_).
destruct(Frame v e E Rv Cv)as(Re&Ce).
destruct(YNE bs pl rows n bo arr tx log buf msg fence first v e ca E Tv(Ycf c v _ _ _ _ _ _ Pass Kc))as(Te&Ke).
pose proof(reached_trans _ _ _ _ _ _ Path Inc)as De.
pose proof(YhdG bs pl rows n bo arr tx log buf address msg fence first lo boot a b ret L ws item kb tab M0 Sa Base Span Gap Order High After Ta K Ra Ca Done(YyG s a bs tab log buf Outer ltac:(intros q I;now rewrite(f_equal memory A:memory a=memory s)))ltac:(lia)AboveBuf EndBuf)as Clear.
pose proof(Yhdv c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Arg Kc Mk ltac:(lia))as Marked.
assert(Init:Ypc s e bs tab log buf).
{ intros q I.
pose proof Outer as(_&_&G1&G2).
assert(Bounds:w2n bs<=w2n q/\w2n q+8<=w2n tx).
{ destruct I as[Range|[->| ->]];try rewrite Yo by(pose proof(w2n_lt tx);lia);lia. }
rewrite(f_equal memory E:memory e=memory v),(Marked q(proj1 Bounds)(proj2 Bounds)), (f_equal memory B:memory c=memory b),(Clear q I),(f_equal memory A:memory a=memory s);reflexivity. }
pose proof(Yhdw tab region input ctxt initial k sys d e f ca lower ws item kb L bs pl rows n bo arr tx log buf address msg fence first lo ri D Sys Dispatch De U P Clock(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sd De))Te Addr Ke Floor Order High After Work Base Span Gap Re Ce Run(YyG _ _ _ _ _ _ Outer Init)AboveBuf EndBuf(Ya3 v e _ _ _ _ _ E _(Pass _(Ya3 b c _ _ _ _ _ B _(proj1(proj2 Transfer _(Ya3 s a _ _ _ _ _ A _ Rt)))))))as Nonce.
intros q I;rewrite(f_equal memory F:memory z=memory f),(Nonce q I);exact(Init q I).
Qed.
End QcBS.
Module QcBT.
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
Import QZY QgW QbfY Qbnk Qbkl QFt QC8 QbWV QFh Qat QT Qan QaF Qbj QaE Qa9 Qai QJ Qab QN Qdm QG Qay Qae Qba QcBS Qc9z Qc9x QaQ Qc9w Qc3h Qaa QnA.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yhdy tab region input ctxt initial k sys d(s a en z t:S)ca lower kb m(fp:word 64)root site bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let Step:=fun x:S=>Yn4 s x bs pl rows n bo arr tx log buf address msg fence first lo kb in reached QG.entry_call boot main sys ->reached main sys Yz d ->reached Yz d(Yh guestFn_start_child)en ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->lower<=clock(snd(evaluate(main,sys))) ->storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yl d=Yl s ->Ybw en bs pl rows n bo arr tx log builder msg fence first ->Yci en bs tx msg fence first ca ->w2n YG<=w2n bs ->Yal bs tx ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->reached root a site en ->globals en=globals a|+ (strlit "scratch_ptr",ValWord m) ->scratchStart<=w2n fp ->(forall q,w2n q<w2n fp ->memory en q=memory a q) ->creation_trace en ca z ->Yl t=Yl z ->storage_layout boot a bs pl rows n bo arr tx log buf address msg fence first lo kb ->Step a ->Yf7 a bs tab ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->YZ a bs tx msg fence first(band_owns region bs buf) ->Ypc a t bs tab log buf.
Proof.
intros D boot main builder Step Sys Dispatch Path U P Clock Layout Frame Tables K Floor Order High After Reach Gl Low Outside Trace End Stored Old Outer AboveBuf EndBuf Rt.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
destruct Stored as(ws&item&L&Work&PW&Placed&LL&C&Gap&Rows).
pose proof Rows as Ra;pose proof C as Ca.
destruct(Ylq a ws bs item(proj1 Ca)Placed)as(Base&Span).
assert(Initial:Ypc a en bs tab log buf).
{ pose proof Outer as(_&_&G1&G2).
pose proof Rt as(h0&_&_&_&_&_&Lim0&BT&TF&FM&MF&FH&_).
change(w2n h0<=scratchStart)in Lim0.
intros q I;apply Outside.
destruct I as[Range|[->| ->]];try rewrite Yo by(pose proof(w2n_lt tx);lia);lia. }
pose proof(YbJ _ _ _ _ Reach)as Dom.
pose proof(reached_byte_order _ _ _ _ Reach)as Byte.
unshelve epose proof(Yhdx tab region input ctxt initial k sys d en z ca lower ws item kb L bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Path U P Clock(YjF boot s d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Layout)Tables K Floor Order High After Work Base Span Gap _ _ Trace(YyG _ _ _ _ _ _ Outer Initial)AboveBuf EndBuf(Yjg a en _ _ _ _ _ _ Rt Dom Byte _ _))as Result.
- pose proof Ra as(prior& (rn&_&_&_&_& (hp&old&fresh&warm&H&A&Max&_) &_) &_).
refine(Yxr a en hp hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra _ _ Before After).
+constructor;[exact H|unfold Yn;rewrite Gl,FLOOKUP_UPDATE;exact H|exact A|exact(conj(N.le_refl _)Max)|rewrite Gl,FLOOKUP_UPDATE;reflexivity|rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact Dom|exact Byte|].
change(w2n hp<=scratchStart)in Max;intros;apply Outside;lia.
+intros key[<-|[<-|[<-|[]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- refine(YyK ws item kb bs pl rows n bo arr tx log builder msg fence first a en _ _ Dom Byte _ Ca).
+intros key[<-|[<-|[<-|[]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+intros;apply Outside;lia.
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;lia.
- intros q I;rewrite(f_equal memory End:memory t=memory z),(Result q I);exact(Initial q I).
Qed.
End QcBT.
Module QcBU.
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
Import QbfF Qbfr Qbye Qbnh Qbyv QKf QbfY Qblz QA3 QbWV Qhg Qbj QFv QaW Qaj QnA QkG Qba Qc2Q Qc2S QE2 Qbkm Qar QbfA QbnY Qbyk Qbcu QbdQ QZZ Qbyp QbdS QgW Qbyg Qbyh QbfN Qbyq QbnZ Qbyr QbdU Qbyf Qbyj Qbkl Q4j QAB Qbyu QbgN QdU Qbmx QC8 Qat QZ QT QU QbZ QvH Qan QaF Qaa Qao QbR QfE QaE QaU QQ Qa9 QbF Qac Qai Qb9 QJ Qab QY QN Qdm QG Qay QcBP QcBT Qc9y Qc9z Qc9w Qc3h.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yhdz(head:S) (region:word 64->N->Prop) (tab:word 64) (start s t:S)op bs pl rows n bo arr tx log buf address msg fence first lo kb:Prop:=let Q:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in forall second h y r ev rec after stop o ca sender,Yh(Yax op)=creation_body second ->reached Yz s(creation_body second)h ->Yl h=Yl s ->evaluate(creation_body second,h)=(r,y) ->Yah r -> (forall v,r=Some(panSem.Return v) ->Yl t=Yl y) ->Ygg2 y r stop o ->reached(creation_body second)h(nonce_tail false)after ->evaluate(nonce_tail false,after)=(o,stop) -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YaB after ev rec ->Ybw after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Ya after(strlit "sender_address")sender ->Ycv bs tx msg fence first after sender ->Ya after(strlit "contract_address")ca ->Yci after bs tx msg fence first ca ->Ypu after ev rec ->Yj after ev 216=panSem.Word(n2w 0) -> (exists tail root stack,YaI after ev rec tail/\nested_frames root stack((ev,rec)::tail)) ->Q after ->Yn4 s after bs pl rows n bo arr tx log buf address msg fence first lo kb ->band_state head bs tx msg fence first region tab log buf after ->band_state head bs tx msg fence first region tab log buf y/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycp y).
Theorem Yhe0 head region tab op input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n(YD bs)+64<=w2n log ->Yf7 head bs tab ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->Yhdt head region tab start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yhdz head region tab start s t op bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main M U P Sys Site Time Floor Order Before After Layout KeyGap Outer AboveBuf EndBuf Next. unfold Yhdz.
intros second h y r ev rec a stop o ca sender K LocalHit Hframe Run Fl End Return Path Exec Flow Fr Lo Gap Stack Tables Sender Key Ca New Between Zero Chain Stored Step(Rt&Old).
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Entry.
pose proof(reached_trans _ _ _ _ _ _ LocalHit Path)as At.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Entry At))as Ma.
destruct(YgyF a stop y ev rec ca sender bs tx msg fence first o r Ma Return Exec Flow Fr Gap Stack Sender Ca New)as(sp&fp&m&en&fin&child&Back&Result&NextA&FlowA&RunA&Cm&Kind&Contract&Mark&Mem&Off&Size&Scalars&Low&Bound&Room&Parent&Gl&From&Cell&AtA&AtB&Outside&Kc&Sp&Fp).
pose proof(YggD a en _ _ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first m fp sp NextA Tables Gl Low Outside)as Te.
pose proof(reached_trans _ _ _ _ _ _ At NextA)as Reach.
pose proof(path_mapped _ _ _ _ Ma NextA)as Me.
destruct(YggX en fin m ca child(proj1 Me)Cm Kind Cell FlowA RunA)as(z&last&Loc&Trace&Guard&Rest&Exit).
assert(Gm:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(YguC input ctxt s0 k s kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo D Entry Reach U P(N.le_trans _ _ _ Time(YaP _ _ _ _ Site))Floor Layout Order Before After Me Te Kc Gm Trace)as(Tz&Kz&Keys&Pass&Keep).
destruct(YhIQ input ctxt s0 k sys s s a en z z ca lower kb m fp _ _ bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After NextA Gl Low(fun q I=>Outside q(or_introl I))Trace eq_refl Stored Step)as(Sz&Dz).
destruct(Yfo a ev rec Stack)as(ptr&Ptr&_&Top).
rewrite Sp in Ptr;injection Ptr as<-.
assert(Hi:forall q,w2n rec<=w2n q ->memory z q=memory a q).
{ intros q I;rewrite Keep by lia;apply Outside;right;lia. }
pose proof(Yggq a en z ev rec m fp Fr Gap Gl Keys Fp Bound ltac:(lia)Hi Stack)as Ready.
assert(Rel:YsK a z bs tx msg fence first).
{ refine(YqW a en z _ _ _ _ _ _(launch_trace input ctxt s0 k s kb en z ca lower m bs pl rows n bo arr tx log buf address msg fence first lo D Entry Reach U P(N.le_trans _ _ _ Time(YaP _ _ _ _ Site))Floor Layout Order Before After Me Te Kc Gm Trace)).
intros X R;split.
- refine(Yjg a en bs tx msg fence first X R(YbJ _ _ _ _ NextA) (reached_byte_order _ _ _ _ NextA)_ _).
+intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
+intros q Small;apply Outside;left;lia.
- intros ptr0 len I _ q C0.
destruct R as(hp&_&_&_&_&_&Lim&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
destruct(Fit ptr0 len I)as(_&_&Top0).
change(w2n hp<=scratchStart)in Lim;apply Outside;left;unfold YA in C0;lia. }
pose proof(Yhdy tab region input ctxt s0 k sys s s a en z z ca lower kb m fp _ _ bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site Reach U P Time Layout eq_refl Te Kc Floor Order KeyGap After NextA Gl Low(fun q I=>Outside q(or_introl I))Trace eq_refl Stored Step(YyG _ _ _ _ _ _ Outer Old)AboveBuf EndBuf Rt)as TraceBand.
assert(AtZ:band_state head bs tx msg fence first region tab log buf z)by exact(conj(proj1(Rel _ Rt))(YIg _ _ _ _ _ _ _ Old TraceBand)).
destruct(Ygfo en z last m child(proj1(path_mapped _ _ _ _ Me Guard))Loc Cm FlowA Rest)as[(fault&Fail&Same)|(v&depth&Done&_&_&Open&Eval)].
{ pose proof(eq_trans Back(eq_trans Exit Same))as E.
split;[exact(band_state_frame head z y bs tx msg fence first region tab log buf E AtZ)|].
intros;exists ev,rec;exact(conj Fr(conj Lo(conj Gap(proj1(Yey z y ev rec(f_equal(@Yx _)E)Ready))))). }
split;[|intros;destruct Result as[(rv&w&Value&Ret)|(ex0&Err&Same)];congruence].
refine(band_state_frame head last y bs tx msg fence first region tab log buf(eq_trans Back Exit)_).
rewrite Done in Eval.
pose proof(reached_trans _ _ _ _ _ _ Reach(reached_trans _ _ _ _ _ _ Guard Open))as Start.
pose proof Stack as((Ev&Cur& (empty&Em) &_) &_).
assert(Names:forall key val,List.In key YfT ->Ya en key val ->Ya z key val).
{ intros key val I Hv;unfold Ya;rewrite(proj2 Loc)by auto;exact Hv. }
refine(Next a z last ev rec ca sender sp m v _ AtZ).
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
split;[apply Names;[cbn[YfT List.map List.In];auto 8|exact Off]|].
split;[apply Names;[cbn[YfT List.map List.In];auto 8|exact Size]|].
split;[apply Names;[cbn[YfT List.map List.In];auto 8|exact Contract]|].
split;[unfold Yj;rewrite Keep by(rewrite Yo by(pose proof(w2n_lt sp);lia);lia);exact From|].
split;[unfold Yj;rewrite Keep by(rewrite Yo by(pose proof(w2n_lt sp);lia);lia);exact Cell|].
split;[exact Tz|].
split.
{ refine(YgU a z bs tx msg fence first sender _ Key).
intros owns R;apply Pass.
refine(Yjg a en bs tx msg fence first owns R(YbJ _ _ _ _ NextA) (reached_byte_order _ _ _ _ NextA)_ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
split;[exact Kz|].
split;[intros q I;rewrite Keep by lia;apply Outside;right;exact I|].
exact(conj Lo(conj Stack(conj Ready(conj Between(conj Zero(conj Chain(conj Sz Dz))))))).
Qed.
End QcBU.
Module QcBV.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjC Qlt QC9 QgW QA3 QTd QbcY Qfk Qbbt Qbf8 Qyx QGC Q7r QbcD QdU Qb3 QbcZ QbmZ QbgM QbmU QC8 QFh Qat QT QU QbZ Qan Qao Qah QaE Qgy QQ Qa9 QYh Qai QJ QaW Qab Qaj QY QaQ QN QkG QG Qae Qa6 QcA3 QcA2 Qc9y Qc9z Qc3h Qay Qaa.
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
Theorem Yhe1 head region tab input ctxt s0 k sys lower kb ev rec(x t:S)rv addr ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let a:=(ev+n2w 112)%w in let nonce:=Yh guestFn_increment_nonce in reached QG.entry_call start main sys ->reached main sys nonce x ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->mapped x ->Ya x(strlit "addr")addr ->Ycv bs tx msg fence first x addr ->Live ev rec a x ->(exists owns,YZ x bs tx msg fence first owns/\owns ca 24) ->evaluate(nonce,x)=(Some(panSem.Return rv),t) ->Yf7 head bs tab ->w2n(YD bs)+64<=w2n log ->w2n log<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf x ->exists u last v,reached nonce x(Yh guestFn_modify_state_commit)u/\Ya u(strlit "addr")addr/\ Ycv bs tx msg fence first u addr/\Live ev rec a u/\band_state head bs tx msg fence first region tab log buf u/\storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb/\(exists owns,YZ u bs tx msg fence first owns/\owns ca 24) /\ (forall q,w2n rec<=w2n q ->memory u q=memory x q) /\ evaluate(Yh guestFn_modify_state_commit,u)=(Some(panSem.Return v),last) /\Yl t=Yl last.
Proof.
intros D start main a nonce Sys Site U P Time Floor Order Before After Layout Stored Fr Gap Stack M Arg Mode L(owns&R&Own)Run Outer KeyGap LogBuf EndBuf Prior.
destruct(YkJ s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Clear:YeN ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa6.Ydy in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Read:forall g z val,reached nonce x(Yh guestFn_get_account)g ->Yl g=Yl x ->Ya g(strlit "addr")addr ->evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->Live ev rec a z/\Yfk g z bs tx msg fence first/\ forall q,w2n rec<=w2n q ->memory z q=memory g q).
{ intros g z val Visit E Addr Get.
pose proof(Ylz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g Fr Gap Clear Before After(f_equal(@Yx _)E) (f_equal(@memaddrs 64 _)E) (f_equal(@be 64 _)E)L)as Le.
destruct Mode as[Mode|Mode].
2:{ pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(Ycf x g bs tx msg fence first addr(Ya3 x g _ _ _ _ _ E)Mode)as Key.
destruct(YgYr input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr(proj1 Key) (proj2(proj2 Key))Le Get)as(_&Lz&High).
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
- exact(YgRS input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Get).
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
destruct(YgYq s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a Lev Fr Gap Floor Before After start kb Layout z u hp top Out Mid)as(Keep&Finish).
destruct(Preserve owns(YhI x g bs tx msg fence first owns E R))as(more&Rz&Ext).
assert(KeyU:Ycv bs tx msg fence first u addr).
{ apply(YgU z u _ _ _ _ _ addr Keep).
apply(Ymg bs tx msg fence first g z addr Preserve).
exact(YgU x g _ _ _ _ _ addr(Ya3 x g _ _ _ _ _ E)Mode). }
assert(HeldU:band_state head bs tx msg fence first region tab log buf u).
{ destruct(band_state_frame head x g bs tx msg fence first region tab log buf E Prior)as(Rg&Old).
pose proof(YyG _ _ _ _ _ _ Outer Old)as Seed.
enough(Ok:band_state g bs tx msg fence first region tab log buf z).
{ destruct Ok as(Rz0&Band);split;[exact(Keep _ Rz0)|].
destruct Rz0 as(h&_&_&_&H&_&_&BT&TF&FM&MF&FH&_).
pose proof(fresh_old _ _ _ _ Out)as Ptr0.
unfold Yn in H,Ptr0;rewrite H in Ptr0;injection Ptr0 as<-.
pose proof Outer as(_&_&G1&G2).
intros q Iq.
assert(Range:w2n bs<=w2n q/\w2n q+8<=w2n tx).
{ destruct Iq as[Range|[->| ->]];try rewrite Yo by(pose proof(w2n_lt tx);lia);lia. }
rewrite(fresh_low _ _ _ _ Out q ltac:(pose proof(proj1 Order);lia)ltac:(lia)),(Band q Iq);exact(Old q Iq). }
pose proof Stored as(ws&item&items&Work&PW&Placed&LL&Cx&_).
destruct(Ylq x ws bs item(proj1 Cx)Placed)as(Low&Top).
pose proof(Ylz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g Fr Gap Clear Before After(f_equal(@Yx _)E) (f_equal(@memaddrs 64 _)E) (f_equal(@be 64 _)E)L)as Le.
pose proof Le as((_&_& (Ix&_) &_) &_).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
pose proof(YaP _ _ _ _ Path)as T;rewrite Get in T;cbn[snd]in T.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct Mode as[Mode|Mode].
+assert(KeyArg:Yec g bs tx addr).
{ destruct Mode as[Lo|Hi];[exact(YpH g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Lo)|now left]. }
destruct(Ygl g bs tx addr(proj2(proj2(proj1 Ix)))KeyArg)as(Kp&Kb).
exact(Yhby input ctxt s0 k g z val lower tab buf log region bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Path)U P Get(N.le_trans _ _ _ Time T) (proj1(proj1 Ix))Floor addr Kp Kb Addr Rg Seed KeyGap LogBuf EndBuf).
+pose proof(Ycf x g bs tx msg fence first addr(Ya3 x g _ _ _ _ _ E)Mode)as Held.
destruct(YlT g bs tx msg fence first addr Held(proj2(proj2(proj1 Ix))))as(Kp&Kb).
exact(Yhc1 input ctxt s0 k g z val lower tab buf log region bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Path)U P Get(N.le_trans _ _ _ Time T) (proj1(proj1 Ix))Floor addr Kp Kb Addr Rg Seed KeyGap LogBuf EndBuf). }
assert(Ready:storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb).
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
refine(conj At(conj Key(conj KeyU(conj Finish(conj HeldU(conj Ready(conj(ex_intro _ more(conj(Keep more Rz)(Ext ca 24 Own))) (conj _(conj Edit End))))))))).
destruct(Yfo s ev rec Stack)as(sp&_&Low&Cap).
intros q Bound;rewrite(fresh_high _ _ _ _ Out q ltac:(lia)),(High q Bound).
exact(f_equal(fun st:S=>memory st q)E).
Qed.
End Loss.
End QcBV.
Module QcBW.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QgW Qbl1 Qbkl Qfk Q7r QdU QC8 Qr2 QFh Qat QT QU QaF Qao QyM QaE QQ Qa9 QJ QY QN QG Qay Qc2b QcAt Qc9y Qc9z Qc9w Qc3h.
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
Theorem Yhe2 head region tab input ctxt s0 k d kb ev rec(u t:S)v addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d(Yh guestFn_modify_state_commit)u ->mapped start ->w2n(YD bs)+64<=w2n log ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb ->YH ev ->w2n rec+104<=w2n ev ->mapped u ->Ya u(strlit "addr")addr ->Ycv bs tx msg fence first u addr ->Live ev rec(ev+n2w 112)%w u ->evaluate(Yh guestFn_modify_state_commit,u)=(Some(panSem.Return v),t) ->Yf7 head bs tab ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->band_state head bs tx msg fence first region tab log buf u ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros D start Site Path M0 High Order Before After Layout Stored Fr Gap M Arg Key LiveU Run Outer AboveBuf EndBuf(Rt&Old).
split.
{ exact(proj1(Qc2b.YhP2 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr D Site Path M0 High Order Before After Layout Stored Fr Gap M Arg Key LiveU Run _ Rt)). }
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
destruct(Ylq s ws bs item(proj1 Cx)Placed)as(Base&Span).
refine(YIg _ _ _ _ _ _ _ Old _).
exact(YhdH bs pl rows n bo arr tx log buf address msg fence first lo start u t v addr L ws item kb tab M0(reached_trans _ _ _ _ _ _ Site Path)Base Span Sep Order High After(conj RM(conj Index(conj Floor All)))K At(Cache ws item kb Cx)Arg Key Run(YyG _ _ _ _ _ _ Outer Old)ltac:(lia)AboveBuf EndBuf).
Qed.
End Loss.
End QcBW.
Module QcBX.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbf5 Qbyk QbcU QHE Qbyh Qbmx QLn QDI QY8 Qbyq Qbkl Qbkm QA3 QAB Qbys Qbyt QPE Q7r QbgO QdU Qb3 QC8 QbWV Qat QZ QT QU QbZ Qan QaF Qaa Qao QaE QQ Qa9 Qac Qai QJ Qab Qaj QY QaQ QN QkG Qdm QG Qay Qc2Z Qc1w Qc2a Qc2b QcBV QcBW Qc9y Qc3h.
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
Definition Yhe3(start:S)kb(post last:S)ev rec ca o:Prop:=exists hit en fin rv after stop addr,reached after_sender post(Yh guestFn_increment_nonce)en/\ Ya en(strlit "addr")addr/\Ycv bs tx msg fence first en addr/\ Live ev rec(ev+n2w 112)%w en/\band_state head bs tx msg fence first region tab log buf en/\storage_layout start en bs pl rows n bo arr tx log buf address msg fence first lo kb/\ (forall q,w2n rec<=w2n q<w2n ev ->memory en q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj en ev i=Yj post ev i) /\ (exists owns,YZ en bs tx msg fence first owns/\owns ca 24) /\ evaluate(Yh guestFn_increment_nonce,en)=(Some(panSem.Return rv),fin) /\ Yl after=Yl fin/\Ya after(strlit "contract_address")ca/\ Ya after(strlit "sender_address")addr/\ reached after_sender post(nonce_tail hit)after/\evaluate(nonce_tail hit,after)=(o,stop) /\ Yl last=Yl stop.
Definition Yhe4(start:S)kb(post last:S)ev rec ca o(hit:bool):Prop:=exists u after stop addr,Live ev rec(ev+n2w 112)%w u/\(forall q,w2n rec<=w2n q<w2n ev ->memory u q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj u ev i=Yj post ev i) /\ (exists owns,YZ after bs tx msg fence first owns/\owns ca 24) /\ Ybw after bs pl rows n bo arr tx log builder msg fence first/\ YaB after ev rec/\band_state head bs tx msg fence first region tab log buf after/\ storage_layout start after bs pl rows n bo arr tx log buf address msg fence first lo kb/\ Yn4 s after bs pl rows n bo arr tx log buf address msg fence first lo kb/\ (forall q,w2n rec<=w2n q ->memory after q=memory u q) /\ YnX u after bs tx msg fence first/\ Ya after(strlit "contract_address")ca/\Ya after(strlit "sender_address")addr/\ Ycv bs tx msg fence first after addr/\ reached after_sender post(nonce_tail hit)after/\evaluate(nonce_tail hit,after)=(o,stop) /\ Yl last=Yl stop.
Theorem Yhe5 input ctxt s0 k sys lower kb ev rec(post last d:S)ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Yz d ->reached Yz d after_sender post ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped start ->w2n(YD bs)+64<=w2n log ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->Yf7 head bs tab ->w2n log+YP+24<=w2n buf ->w2n buf<=w2n tx ->Yhe3 start kb post last ev rec ca o ->exists hit,Yhe4 start kb post last ev rec ca o hit.
Proof.
intros D start main Sys Dispatch Body U P Time Floor Order Before After Layout M0 KeyGap Mp Fr Gap Stack Outer AboveBuf EndBuf(hit&en&fin&rv&after&stop&addr&Site&Arg&Key&L&Res&Stored&Rec&Fields&R&Run&Out&CA&Sender&Next&Tail&End).
pose proof(path_mapped _ _ _ _ Mp Site)as M.
pose proof(reached_trans _ _ _ _ _ _ Body Site)as Path.
destruct(Yhe1 s bs pl rows n bo arr tx log buf address msg fence first lo head region tab input ctxt s0 k sys lower kb ev rec en fin rv addr ca D Sys(reached_trans _ _ _ _ _ _ Dispatch Path)U P Time Floor Order Before After Layout Stored Fr Gap Stack M Arg Key L R Run Outer KeyGap ltac:(lia)EndBuf Res)as(u&t&v&At&A&KeyU&Lu&Ry&StoredU& (owns&Ru&Own) &Hi&Edit&Finish).
pose proof(Yhe2 s bs pl rows n bo arr tx log buf address msg fence first lo head region tab input ctxt s0 k d kb ev rec u t v addr D(reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At)M0 KeyGap Order Before After Layout StoredU Fr Gap(path_mapped _ _ _ _ M At)A KeyU Lu Edit Outer AboveBuf EndBuf Ry)as Rel.
destruct(YhIm s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr D(reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At)M0 KeyGap Order Before After Layout StoredU Fr Gap(path_mapped _ _ _ _ M At)A KeyU Lu Edit)as(StoredT&Step).
destruct(YgiY s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr D(reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At)Order Before After Layout Fr Gap(path_mapped _ _ _ _ M At)A KeyU Lu Edit)as(Tables&St& (Keep&Msg&Marks) &High).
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
split.
{ exact(band_state_frame head t after bs tx msg fence first region tab log buf E Rel). }
split;[exact(YjF start t after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E StoredT)|].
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
End QcBX.
Module QcBY.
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
Import QbcG Qat QZ QT QU Qqa QQ QJ Qab QnN QaL QaQ QN Qar Qau QaT.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QaC Qc9x Qc3h Qc9w QeY Qat QZ QT Q70 QU Qaa QQ QbO QJ Qab Qg2 QaL QaQ QN Qar Qay Qbs QyJ.
Import QnN QcA3 Qc9y Qc9z.
Theorem Yhe6 {F}(x y:state 64 F)addr val bs pl rows n bo arr tx log builder msg fence first head region outer buf:mapped x ->Yam x bs pl rows n bo arr tx log builder msg fence first ->Yfr x bs 72 20 addr ->Ya x(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,x)=(Some(panSem.Return val),y) ->Yf7 head bs outer ->w2n(YD bs)+64<=w2n log ->128<=w2n buf ->band_state head bs tx msg fence first region outer log buf x ->band_state head bs tx msg fence first region outer log buf y.
Proof.
intros M RM Q A Mark Initial Gap L(Rt&Old).
pose proof(YyG _ _ _ _ _ _ Initial Old)as Seed.
set(owns:=band_owns region bs buf)in*.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:YZ x bs tx msg fence first O)by exact(Yrg x bs tx msg fence first owns _ Rt RM).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
pose proof RM as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&_).
assert(Post:YZ y bs tx msg fence first O/\Yf7 y bs outer/\frozen O bs x y).
{
pose proof Q as(hp&row&H&Slot&_).
destruct(YpK x y bs(Yq row)val(proj1 M)Bs Slot Mark)as(en&fin&rv&arg&Entry&Exit&Input&T&Key&V&Body).
unfold Ya in A,Input;rewrite A in Input;injection Input as<-.
refine(Yhbz outer bs tx msg fence first O BsR TxR MsgR x x y en fin bs 72 addr rv M Entry Exit Q _ Key V Body(conj RO(conj Seed(fun _ _=>eq_refl)))).
intros tab Other;pose proof(proj2 Other)as Cell;rewrite(proj2 Slot)in Cell;injection Cell as<-.
split;[left|exact T].
change(Yj(Yl en)bs 72=Word(Yq row));rewrite Entry;exact(proj2 Slot).
}
destruct Post as(ROz& (_&Final&_) &Fz).
split;[exact(Yet y bs tx msg fence first owns O ROz(fun b len Own=>or_introl Own))|].
refine(YIg _ _ _ _ _ _ _ Old _).
pose proof Seed as(Name&Root&Bt&Tk).
intros a[Inside|[-> | -> ]].
- apply Fz;split;[lia|].
exists(YD bs),(Ydk(YD bs)(YCH buf)).
split;[left;right;auto|unfold YA,Ydk;rewrite Yhbg by lia;lia].
- apply Fz;split;[rewrite Yo by(pose proof(w2n_lt outer);lia);lia|].
exists bs,80;split;[exact BsR|unfold YA;rewrite Yo by(pose proof(w2n_lt outer);lia);lia].
- exact(eq_trans Final(eq_sym Root)).
Qed.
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
Import QC9 QbcB QY8 QVL Qbbt Q7r QbcD QGb Qbwb QC8 QbWV Qat QT QU QkL QbZ Qao QaE QaY QQ Qac QJ Qab Qaj Qbv Qae0 QaQ QN Qa6 Qc24 Qbyf QcB6 Qc9y Qc3h Qay.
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
Theorem Yhe7(start x t:S)ev rec ca kb:let a:=(ev+n2w 112)%w in mapped x ->YH ev ->w2n rec+104<=w2n ev ->YeN ev rec a ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya x(strlit "contract_address")ca ->YxS x(Y8(memory x)ev 168)ca ->Live ev rec a x ->evaluate(Yuy,x)=(None,t) ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yf7 head bs tab ->w2n(YD bs)+64<=w2n log ->128<=w2n buf ->band_state head bs tx msg fence first region tab log buf x ->band_state head bs tx msg fence first region tab log buf t.
Proof.
intros a M Fr Gap Cls Before After Key Safe((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga)Write Layout Outer KeyGap B128 Held.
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
exact(band_state_frame head z(set_locals(locals x)z)bs tx msg fence first region tab log buf eq_refl(YhdY head region tab x z ev rec YoW p l sh _ bs pl rows n bo arr tx log buf msg fence first M Fr Ga(proj1(proj2 Wa))Lx Enter Body I(ex_intro _ ca(conj Arg Safe))Outer KeyGap B128 Held)).
Qed.
Definition Yhe8(start:S)kb(post last:S)ev rec ca o:Prop:=exists u w final,reached after_sender post Yhq u/\Yl u=Yl post/\ evaluate(Yuy,u)=(None,w) /\reached after_sender post YgXy w/\ Ya w(strlit "contract_address")ca/\Live ev rec(ev+n2w 112)%w w/\ (storage_layout start w bs pl rows n bo arr tx log buf address msg fence first lo kb/\band_state head bs tx msg fence first region tab log buf w) /\ record_words post w rec/\(forall q,scratchStart<=w2n q ->memory w q=memory post q) /\ (exists owns,YZ w bs tx msg fence first owns/\owns ca 24) /\ evaluate(YgXy,w)=(o,final) /\Yl last=Yl final.
Theorem Yhe9(start:S)kb(post last:S)ev rec ca o:mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya post(strlit "contract_address")ca ->YxS post(Y8(memory post)ev 168)ca ->Live ev rec(ev+n2w 112)%w post -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) -> (exists owns,YZ post bs tx msg fence first owns/\owns ca 24) ->storage_layout start post bs pl rows n bo arr tx log buf address msg fence first lo kb ->band_state head bs tx msg fence first region tab log buf post ->Yf7 head bs tab ->w2n(YD bs)+64<=w2n log ->128<=w2n buf ->YgXn post last o ->Yhe8 start kb post last ev rec ca o.
Proof.
intros M Fr Gap St Before After Key Safe L Flow Own Layout Held Outer KeyGap B128 Warm.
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
pose proof(YjF start post u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)as Lu0.
split.
- exact(YhIR s bs pl rows n bo arr tx log buf address msg fence first lo start u w ev rec ca kb Mu Fr Gap Cls Before After KeyU SafeU Lu Call Lu0).
- exact(Yhe7 start u w ev rec ca kb Mu Fr Gap Cls Before After KeyU SafeU Lu Call Lu0 Outer KeyGap B128(band_state_frame head post u bs tx msg fence first region tab log buf Eq Held)).
Qed.
End Loss.
End QcBZ.
