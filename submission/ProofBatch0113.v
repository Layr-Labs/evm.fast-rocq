From Candidate Require Import ProofBatch0054 ProofBatch0043 ProofBatch0002 ProofBatch0105 ProofBatch0112 ProofBatch0093 ProofBatch0079 ProofBatch0070 ProofBatch0057 ProofBatch0073 ProofBatch0063 ProofBatch0077 ProofBatch0011 ProofBatch0006 ProofBatch0047 ProofBatch0003 ProofBatch0007 ProofBatch0055 ProofBatch0000 ProofBatch0019 ProofBatch0078 ProofBatch0040 ProofBatch0104 ProofBatch0103 ProofBatch0072 ProofBatch0067 ProofBatch0074 ProofBatch0013 ProofBatch0024 ProofBatch0012 ProofBatch0020 ProofBatch0053 ProofBatch0068 ProofBatch0039 ProofBatch0001 ProofBatch0060 ProofBatch0059 ProofBatch0065 ProofBatch0069 ProofBatch0034 ProofBatch0052 ProofBatch0009 ProofBatch0023 ProofBatch0051 ProofBatch0046 ProofBatch0044 ProofBatch0080 ProofBatch0029 ProofBatch0049 ProofBatch0018 ProofBatch0036 ProofBatch0071 ProofBatch0076 ProofBatch0075 ProofBatch0014 ProofBatch0061 ProofBatch0037 ProofBatch0035 ProofBatch0010 ProofBatch0038 ProofBatch0032 ProofBatch0026 ProofBatch0062 ProofBatch0089 ProofBatch0021 ProofBatch0025 ProofBatch0056 ProofBatch0111 ProofBatch0022 ProofBatch0041 ProofBatch0081 ProofBatch0084 ProofBatch0082 ProofBatch0028 ProofBatch0004 ProofBatch0042 ProofBatch0050 ProofBatch0045 ProofBatch0058 ProofBatch0090 ProofBatch0066 ProofBatch0101 ProofBatch0095 ProofBatch0064 ProofBatch0008 ProofBatch0005 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0094 ProofBatch0085 ProofBatch0083 ProofBatch0091 ProofBatch0086 ProofBatch0106 ProofBatch0092 ProofBatch0097 ProofBatch0098 ProofBatch0096 ProofBatch0102 ProofBatch0100 ProofBatch0108 ProofBatch0109 ProofBatch0110 ProofBatch0099.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation.
From Galette.cakeml.pancake Require panLang.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Stdlib.Sorting Require Permutation.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
Module Qc60.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qb3 Qbv Qab QB0 Qbq3 Qc5u Qc5w Qbq9 Qc5z Qbq8 Qc5f Qtz Qr3 QuN Qb7v QBX QaR Qve QeR QH0 Qae QZ Qat QMz QaD Qas QJ.
Open Scope N_scope.
  Theorem YhUt {F}(live tailfin before b:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp old fresh warm hp0 outer sources:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let bytes:=w2n stop-w2n packet in Y7 tailfin bs tx msg fence first owns ->Yhe live bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm ->memory tailfin=memory live ->memaddrs tailfin=memaddrs live ->be tailfin=be live ->Yhu tailfin tx hp0 outer sources ->Yhf tailfin hp0 sources(Yc9 sources) ->Yn tailfin hp0 -> (forall r,List.In r sources ->w2n tx+72<=w2n(Yo r)) -> (forall r,List.In r sources ->Yaw r=32 ->w2n packet+96<=w2n(Yo r) /\ Yau(YIv(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)((old++fresh)++warm))r) ->96<=bytes ->w2n msg+176<=w2n packet ->w2n buf+64<=w2n tx ->memaddrs before=memaddrs tailfin ->be before=be tailfin -> (forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory tailfin a) -> (forall k,List.In k Ysi ->FLOOKUP(globals before)k=FLOOKUP(globals tailfin)k) ->YFP before bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->Yl before dir 24=Word(n2w 0) ->w2n msg+176<=w2n(load_table(memory before)msg 152) ->w2n(load_table(memory before)msg 152)+88<=w2n(load_table(memory before)msg 160) ->Yj b=Yj before ->Yhu b tx hp0 outer sources/\ Yhf b hp0 sources(YSQ before dir buf packet) /\ (forall p k,Yc9 sources p k ->w2n fence<=w2n p/\ w2n p+k<=w2n fence+(w2n hp0-w2n fence)) /\ Yjo b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence(w2n hp0-w2n fence) (Yc9 sources).
Proof.
intros owns bytes Tables Layout Mem Dom Byte Directory Rows H0 Floor Sep Len Msg Buf Db Bb Keep Keys Cat Zero AA AK Frame.
pose proof Tables as(h&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&_).
assert(Own:owns packet bytes)by(right;auto).
assert(Fit:w2n packet+96<=dimword 64)by(unfold bytes in Len;pose proof(w2n_lt stop);lia).
assert(Hb:Yn before hp0)by(unfold Yn in*;rewrite Keys by(cbn;tauto);exact H0).
set(ext:=fun p k=>owns p k \/Yc9 sources p k).
pose proof(YhUn live tailfin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm sources hp0 _ owns Tables Layout Mem Dom Byte(fun r I W=>proj2(Sep r I W))Rows H0)as Et.
pose proof(Yh31 tailfin before bs tx msg fence first ext packet bytes Et(or_introl Own)Len ltac:(lia)ltac:(lia)Msg Fit(Keys(strlit "heap_ptr")ltac:(cbn;tauto)) (Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))Db Bb Keep)as Eb.
pose proof(YhUs tailfin before hp0 sources _ dir buf packet tx Rows H0(fun r I W=>proj1(Sep r I W))Floor Buf Db Bb Keep Keys)as Rb.
pose proof(Yh30 tailfin before bs tx msg fence first owns packet bytes Tables Own Len ltac:(lia)ltac:(lia)Msg Fit Keep)as O.
assert(Tb:FLOOKUP(globals before)(strlit "ts")=Some(ValWord tx))by(rewrite Keys by(cbn;tauto);exact Ts).
pose proof(YME tailfin before tx hp0 outer sources Directory(conj Db(conj Bb O))Tb)as DirB.
assert(Above:forall p k,Yc9 sources p k ->w2n fence<=w2n p).
{ intros p k(r&I&W&S);pose proof(Ymk tailfin hp0 r p k(proj1(Rows r I W))S);pose proof(proj1(Sep r I W));lia. }
assert(Tbuild:FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx))by(change(FLOOKUP(globals(Yj b))(strlit "ts")=Some(ValWord tx));now rewrite Frame).
split;[exact(YME before b tx hp0 outer sources DirB(YER before before b tx Frame(YQ7 before tx))Tbuild)|].
split;[exact(YTC before b hp0 sources _ Frame Rb)|].
split.
- intros p k S;split;[exact(Above p k S)|].
pose proof(proj2(proj2(YhUm tailfin hp0 sources _ Rows H0 p k S))hp0 H0);lia.
- pose proof(YhUk before bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns hp0(YhUI before bs tx msg fence first owns _ Eb)Own ltac:(lia)Hb Cat Zero AA AK)as Slab.
assert(C:Yjo before before bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence(w2n hp0-w2n fence) (Yc9 sources)).
{ exact(conj Slab(conj Eb(conj(fun _ _ _ _ _=>eq_refl)(Yh2l before bs pl rows n bo arr tx log buf cell dir floor _ sources Cat Above)))). }
destruct(Yh2n before b before bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence _(Yc9 sources)Frame C)as(S&E&_&K).
exact(conj S(conj E(conj(fun _ _ _ _ _=>eq_refl)K))).
Qed.
End Qc60.
Module Qc61.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qb3 Qab QB0 Qtz Qr3 Qb7v QBX QaR Qae QZ Qat QMz Qaa QaD Qas QJ.
Open Scope N_scope.
Import QbqM Qc60 QzU QQ Qlx QnJ Qau.
  Theorem YhUu {F}(tailfin before b:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first livefloor kbuf address(Good:table_instance->Prop):let P:=fun t=>Yh3Q bs pl rows n bo arr tx livefloor log kbuf address(BuilderKeyBuffer buf)msg fence first Good t(w2n packet+96)in((exists h0 o,Yn tailfin h0/\Yhu tailfin tx h0 o nil) \/P tailfin \/exists ep fin,mapped ep/\P ep/\evaluate(YoO,ep)=(None,fin) /\Yj tailfin=Yj fin) ->let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let bytes:=w2n stop-w2n packet in Y7 tailfin bs tx msg fence first owns ->96<=bytes ->w2n msg+176<=w2n packet ->w2n buf+64<=w2n tx ->memaddrs before=memaddrs tailfin ->be before=be tailfin -> (forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory tailfin a) -> (forall k,List.In k Ysi ->FLOOKUP(globals before)k=FLOOKUP(globals tailfin)k) ->YFP before bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->Yl before dir 24=Word(n2w 0) ->YbF tailfin msg ->Yj b=Yj before ->exists hp0 outer sources,Yn b hp0/\YbF b msg/\w2n msg+176<=w2n fence+(w2n hp0-w2n fence) /\ ((exists h0 o,Yn tailfin h0/\Yhu tailfin tx h0 o nil) ->sources=nil) /\ (forall r,List.In r sources ->Yaw r=32 ->Good r/\w2n packet+96<=w2n(Yo r)) /\ (forall r,List.In r sources ->w2n tx+72<=w2n(Yo r)) /\ (forall r q,List.In r sources ->List.In q sources ->Yo r<>Yo q ->Yau(YV r)q) /\ Yhu b tx hp0 outer sources/\ Yhf b hp0 sources(YSQ before dir buf packet) /\ (forall p k,Yc9 sources p k ->w2n fence<=w2n p/\ w2n p+k<=w2n fence+(w2n hp0-w2n fence)) /\ Yjo b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence(w2n hp0-w2n fence) (Yc9 sources).
Proof.
intros P Ret owns bytes Tables Len Msg Buf Db Bb Keep Keys Cat Zero Order Frame.
pose proof Tables as(h&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&_).
assert(Fit:w2n packet+96<=dimword 64)by(unfold bytes in Len;pose proof(w2n_lt stop);lia).
assert(W:YbF before msg).
{ refine(Ysb tailfin before msg ltac:(lia)_ Order).
intros a Within;apply Keep;intros i I E;subst a.
unfold YD in Within;rewrite Yq in Within by lia;lia. }
assert(Wb:YbF b msg)by(change(YbF(Yj b)msg);rewrite Frame;exact W).
assert(HeapB:forall q,Yn tailfin q ->Yn b q).
{ intros q Ptr;change(Yn(Yj b)q);rewrite Frame;change(Yn before q).
unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr. }
assert(Space:forall top,Yn tailfin top ->w2n msg+176<=w2n fence+(w2n top-w2n fence)).
{ intros top Pt;unfold Yn in Pt,H;rewrite H in Pt;injection Pt as<-;lia. }
destruct(classic(exists h0 o,Yn tailfin h0/\Yhu tailfin tx h0 o nil))as[(h0&o&EmptyHp&EmptyDir)|Nonempty].
{ destruct(YpV tailfin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop Tables)as(hp&old&fresh&warm&Layout).
exists h0,o,nil;split;[exact(HeapB h0 EmptyHp)|]. split;[exact Wb|split;[exact(Space h0 EmptyHp)|]]. split;[reflexivity|]. split;[intros r[]|]. split;[intros r[]|split;[intros r q[]|]].
exact(YhUt tailfin tailfin before b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp old fresh warm h0 o nil Tables Layout eq_refl eq_refl eq_refl EmptyDir ltac:(intros r[])EmptyHp ltac:(intros r[])ltac:(intros r[])Len Msg Buf Db Bb Keep Keys Cat Zero(proj1 W)(proj2 W)Frame). }
destruct Ret as[FalseCase|Ret];[contradiction|].
destruct(Yh3S bs pl rows n bo arr tx livefloor log kbuf address(BuilderKeyBuffer buf)msg fence first Good tailfin _ Ret)as(live&Live&Mem&Dom&Byte&Heap).
destruct(Yh3R bs pl rows n bo arr tx livefloor log kbuf address(BuilderKeyBuffer buf)msg fence first Good tailfin live _ Live Mem Dom Byte Ts)as(hp0&outer&sources&hp&old&fresh&warm&Hlive&Directory&Rows&GoodRows&Floor&Pair&Layout&Sep).
assert(H0:Yn tailfin hp0)by(unfold Yn in*;now rewrite Heap).
exists hp0,outer,sources;split;[exact(HeapB hp0 H0)|]. split;[exact Wb|split;[exact(Space hp0 H0)|]]. split;[contradiction|]. split;[intros r I B;exact(conj(GoodRows r I B)(proj1(Sep r I B)))|]. split;[exact Floor|split;[exact Pair|]].
exact(YhUt live tailfin before b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp old fresh warm hp0 outer sources Tables Layout Mem Dom Byte Directory Rows H0 Floor(fun r I B=>conj(proj1(Sep r I B))(proj1(proj2(Sep r I B))))Len Msg Buf Db Bb Keep Keys Cat Zero(proj1 W)(proj2 W)Frame).
Qed.
Theorem YhUv {F}(tailfin before b:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first livefloor kbuf address:let P:=fun t=>Yks t bs pl rows n bo arr tx livefloor log kbuf address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)in((exists h0 o,Yn tailfin h0/\Yhu tailfin tx h0 o nil) \/P tailfin \/exists ep fin,mapped ep/\P ep/\evaluate(YoO,ep)=(None,fin) /\Yj tailfin=Yj fin) ->let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let bytes:=w2n stop-w2n packet in Y7 tailfin bs tx msg fence first owns ->96<=bytes ->w2n msg+176<=w2n packet ->w2n buf+64<=w2n tx ->memaddrs before=memaddrs tailfin ->be before=be tailfin -> (forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory tailfin a) -> (forall k,List.In k Ysi ->FLOOKUP(globals before)k=FLOOKUP(globals tailfin)k) ->YFP before bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->Yl before dir 24=Word(n2w 0) ->YbF tailfin msg ->Yj b=Yj before ->exists hp0 outer sources,Yn b hp0/\YbF b msg/\w2n msg+176<=w2n fence+(w2n hp0-w2n fence) /\ ((exists h0 o,Yn tailfin h0/\Yhu tailfin tx h0 o nil) ->sources=nil) /\ (forall r,List.In r sources ->w2n tx+72<=w2n(Yo r)) /\ (forall r q,List.In r sources ->List.In q sources ->Yo r<>Yo q ->Yau(YV r)q) /\ Yhu b tx hp0 outer sources/\ Yhf b hp0 sources(YSQ before dir buf packet) /\ (forall p k,Yc9 sources p k ->w2n fence<=w2n p/\ w2n p+k<=w2n fence+(w2n hp0-w2n fence)) /\ Yjo b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence(w2n hp0-w2n fence) (Yc9 sources).
Proof.
intros P Ret owns bytes Tables Len Msg Buf Db Bb Keep Keys Cat Zero Order Frame.
pose(Good:=fun _:table_instance=>True).
assert(Lift:forall x,P x ->Yh3Q bs pl rows n bo arr tx livefloor log kbuf address(BuilderKeyBuffer buf)msg fence first Good x(w2n packet+96)).
{ intros x(prior& (rn&L&R) &Fl);exists L;split;[exists prior;split;[exists rn;exact R|exact Fl]|intros;exact I]. }
destruct(YhUu tailfin before b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first livefloor kbuf address Good ltac:(destruct Ret as[Empty|[At|(ep&fin&M&V&Run&E)]];[now left|right;left;exact(Lift _ At)|right;right;exists ep,fin;exact(conj M(conj(Lift _ V)(conj Run E)))])Tables Len Msg Buf Db Bb Keep Keys Cat Zero Order Frame)as(h&outer&src&A&B&C&D&_&Rest).
exists h,outer,src;exact(conj A(conj B(conj C(conj D Rest)))).
Qed.
End Qc61.
Module QVt.
Import Qbq7 QeK Qbq6 Qaa QlC Qbpk Qb7s Qboq Qev QU QF5 QSi QnJ QvS QVC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q7I QaR QQ QG QY Qab Qac QT QJ Qr5 Qb9 Qaz Qef Qba Qah.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qc4W Qb7k QaD QZ Qas Qb3 QU QbU QeN Qcv QfA SiteTracker Qaa QJ.
Import alignment.
Import Qc4X QzC Qht Qboj QTG QauY Qev Qc1 Qan Qai.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import Qc4Y Qc4Z.
Import panLang.
Import Qc4a Qf0 QzC QaT QbE.
Local Abbreviation scan_loop:=(While outer_guard YbX).
Import QBZ QKV Qat Qau Qae.
Import Qc4s Qc4t Qyq QCP QvS QaR Qlq.
  Import Qboq QB8 Qc4w QuN Qt5 Qah Qev Qai Qya.
Import list.
Import pan_commonProps.
Import Qaz Qan Qe2 QcF Qat Qau QfS Qae QaD QaT Qa9 QU QY QQ QT QJ QZ QaQ QaR QiN QdO Qbm QbE Qas.
Import Base.
Import words alignment.
Import QT QU QiN QQ Qab QJ Qau Qae Qa9 Qayi QlC.
Import Qb3 QaD ProtectedGlobal Qac Qaa.
Import QaQ QG Qht QeN Qas QvS QbpG Qb7s Qyq QbpC QaR Qlq.
Import QH9 QuJ Qaz Qya QzC QuN Qtz Qr3.
Import QB0 Qc5o QB8 QMP Qbm QbE QcF Qat QZ.
  Lemma source_peers {F}(s:state 64 F)bs tx msg fence first bo buf dir(owns X:word 64->N->Prop):Y7 s bs tx msg fence first(fun b n=>owns b n \/X b n) ->YPR s dir buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx -> (forall p k,X p k ->w2n fence<=w2n p) ->Yll s bs bo buf X.
Proof.
intros(h&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Span Before Hi Above hp r ix Ptr(_& (_&Slot) &_&_&_&Ready&_)Name Width Live.
assert(h=hp)by(unfold Yn in H,Ptr;rewrite H in Ptr;now injection Ptr);subst h.
destruct(Ybv s bs _ os YaL Block ltac:(apply List.in_or_app;right;now left))as(xs&q&ys&Eq& (_&Field) &_).
assert(I:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;left;rewrite Eq;apply List.in_elt).
destruct(proj1 Gr q I)as(Rq&Apart).
change(Yl s bs 72=Word(Yo q))in Field.
assert(r=q)by(apply(Yba s hp hp r q Ready Rq);congruence);subst r.
split;[|split;[|split]].
- intros b m S;specialize(Above b m S);pose proof(Bounds b m(or_intror S));lia.
- intros b m S;specialize(Above b m S);unfold YU;lia.
- intros b m c k S P;exact(Apart b m c k(or_intror S)P).
- intros b m c k S P;specialize(Above b m S);pose proof(Span hp ix Ptr Name Live c k P);unfold YU;lia.
Qed.
  Import Qc5p Qc5r Qc40 Qyg Qb9j.
Theorem YhUw input ctxt s0 k out(sys:state 64 HostMemory.HostMemory)en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(wanted:word 64->Prop)(seed:word 64->N->Prop)hp0 outer sources(len0:N):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YNV u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Yc3 u bs tx buf arr msg owns X in let Inv:=fun u=>(Tables u/\YbA u msg) /\YnD b u tx/\forall a,wanted a ->memory u a=memory b a in let InvX:=fun(x u:state 64 HostMemory.HostMemory)=>(Tables u/\YbA u msg) /\YnD x u tx/\forall a,wanted a ->memory u a=memory x a in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out YaY en ->reached YaY en Ybb b ->w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 -> (forall a,wanted a ->104<=w2n a/\w2n a+8<=floor) -> (forall a,wanted a ->(88<=w2n a/\w2n a+8<=w2n bs) \/Yf6 pl bo a) ->sourceBase<=w2n msg ->Tables b ->FLOOKUP(globals b)Ybm=Some(ValWord buf) ->FLOOKUP(globals b)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA b msg -> (forall a,wanted a ->Yew owns lo bs arr buf a) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock final ->Yjp b bs tx buf arr ->Ye3 b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaY en ->FLOOKUP(globals sys)Ybm=Some(ValWord buf) ->w2n bs+80<=w2n(YE bs) ->w2n bo+72<=floor ->YvI b bs ->Yhu b tx hp0 outer sources ->Yhf b hp0 sources seed -> (forall p k,Yc9 sources p k ->w2n fence<=w2n p/\ w2n p+k<=w2n fence+len0) ->YbF b msg ->w2n msg+176<=w2n fence+len0 ->Yjo b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence len0(Yc9 sources) ->Yh2u b fence ->(forall hp,Yn b hp ->w2n hp<=w2n fence+len0) -> ((exists v,YgF sources v) ->wanted(pl+n2w 48)%w/\ Yh2t b bs pl tx msg fence first seed/\ forall mid,reached Ybb b Ybf mid ->let Loop:=fun X u=>Yj9 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Done:=fun u=>((exists X,Loop X u/\Yc3 u bs tx buf arr msg owns X/\Yhf u hp0 sources X/\Yll u bs bo buf(Yc9 sources) /\Yjp u bs tx buf arr) /\YbA u msg) /\Ymf b u tx wanted/\YjN mid u tx in(forall s X,reached Ybf mid(Yh guestFn_idx_start_storage)s ->Done s ->YlA s msg ->Loop X s ->Yc3 s bs tx buf arr msg owns X ->Yh2I mid s bs pl msg X ->FLOOKUP(globals s)Ybm=Some(ValWord buf) -> (forall addr,Ya s(strlit "addr")addr ->Ynr s tx addr) ->YP5 start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X(YuN s sources) /\ forall t v,evaluate(Yh guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->Yh2I mid t bs pl msg(Ygb s t X))) ->evaluate(Ybb,b)=(None,final) -> (exists Z,Yj9 final bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Z/\ Yhf final hp0 sources Z/\Yhu final tx hp0 outer sources/\ Yc3 final bs tx buf arr msg owns Z/\YX4 final bs tx sources/\ Yll final bs bo buf(Yc9 sources)) /\ YnK b bs bo arr tx buf lo final/\(forall a,YD tx 72 a ->memory final a=memory b a) /\Ymf b final tx wanted.
Proof.
intros owns Reg Tables Inv InvX D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init KB Nib lo L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor SysR SiteS BufKey BsKey BoFloor Emp Dir0 Rows0 Inside Warm Fit Seed Ceiling Limit0 Sites0 Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
set(Need:=fun a=>wanted a \/ (lo<=w2n a/\Yh2q pl bs a)).
assert(Sp:104<=lo)by(unfold lo;change(w2n YG)with 2701132496;lia).
assert(RangeN:forall a,Need a ->104<=w2n a/\w2n a+8<=floor).
{ intros a[W|(L0&_&E)];[exact(Range a W)|lia]. }
assert(SelN:forall a,Need a ->(88<=w2n a/\w2n a+8<=w2n bs) \/Yf6 pl bo a).
{ intros a[W|(L0&_&E)];[exact(Selected a W)|left;lia]. }
assert(WordsN:forall a,Need a ->Yew owns lo bs arr buf a).
{ intros a[W|(L0&E)];[exact(Words a W)|].
exact(Yh2r bs pl rows n bo arr tx log buf fence first packet stop lo a ltac:(lia)L0 ltac:(lia)E). }
destruct(Yh2v b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first len0 seed(Yc9 sources) (exists v,YgF sources v)Seed Ceiling Limit0(fun U0=>proj1(proj2(Sites0 U0))))as(Extra&Joined&InsideEx&Bind).
set(AllParts:=fun p k=>Yc9 sources p k \/Extra p k).
assert(AllInside:forall p k,AllParts p k ->w2n fence<=w2n p/\ w2n p+k<=w2n fence+len0).
{ intros p k0[J|J];[exact(Inside p k0 J)|exact(InsideEx p k0 J)]. }
destruct(YhUZ input ctxt s0 k out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib Need seed len0 AllParts D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend RangeN SelN Msg Init KB Nib L F I Before Hi Align Stable WordsN U P Cut Cb Rb BoArr88 ArrBuf ArrFloor AllInside Warm Fit Joined Run)as(mid&TailS& (((Facts&Sep) &Dsc&KeepN) &_&WarmMid&Src&SnapMid&Em&CarryMid&TxMid) &Empty&LastS).
pose proof(fun a(W:wanted a)=>KeepN a(or_introl W))as Keep.
destruct LastS as(endTail&returnTail&Eval&Exit&Clock).
destruct Facts as(Y&Ext& (RegisteredMid&NamedSpan&SepMid&ReadMid&CoverMid) &WorkMid).
assert(HeadFloor:YWv mid bs).
{ intros hp ix Pt Named Rd;pose proof(proj1(NamedSpan hp ix Pt Named Rd(Yo ix)88(or_introl(conj eq_refl eq_refl))));lia. }
destruct Src as(Slab&RtAll&KeepAll&Kai).
pose proof(YeA mid bs tx msg fence first(fun p k=>owns p k \/Yc9 sources p k)_ RtAll ltac:(intros p k0[J|J];[now left|right;now left]))as Rt.
assert(Kept:Ycf(Yc9 sources)b mid)by(intros p k0 a J;exact(KeepAll p k0 a(or_introl J))).
pose proof Rt as(_&_&_&_&_&_&_&_&_&_&_&_&_&TsMid&_).
pose proof(YME b mid tx hp0 outer sources Dir0 SnapMid TsMid)as Directory.
pose proof(YgI4 b mid hp0 sources seed Y Rows0(proj1 SnapMid) (proj1(proj2 SnapMid))Ext Kept)as InitialRows.
pose proof(source_peers mid bs tx msg fence first bo buf dir owns(Yc9 sources)Rt NamedSpan Before Hi(fun p l S=>proj1(Inside p l S)))as GeometryMid.
assert(K88:88<=w2n(YE bs))by(unfold lo in L;change(w2n YG)with 2701132496 in L;lia).
pose proof(reached_trans _ _ _ _ _ _ SiteS(reached_trans _ _ _ _ _ _ Build TailS))as ToMid.
pose proof(YhUf mid bs tx msg fence first owns sources Rt(Em Emp))as St.
assert(End:exists u Z,Yj final=Yj u/\ Yj9 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Z/\ Yc3 u bs tx buf arr msg owns Z/\Yhf u hp0 sources Z/\ Yll u bs bo buf(Yc9 sources) /\YX4 u bs tx sources/\ YnK b bs bo arr tx buf lo u/\(forall a,YD tx 72 a ->memory u a=memory b a) /\ Ymf b u tx wanted/\YjN mid u tx).
{ destruct(classic(exists v,YgF sources v))as[Used|NoneUsed].
2:{ destruct Directory as(Ts&Slot&Ready&Term).
destruct(Yf3o mid hp0 outer sources(proj1 Ready) (YeHZ mid hp0 outer sources Ready Term))as(count&order&nodes&Count&_&_&Items).
assert(Zero:count=n2w 0).
{ destruct(N.eq_dec(w2n count)0)as[Z|NZ];[rewrite<-(n2w_w2n count),Z;reflexivity|].
destruct(Items(n2w 0)ltac:(change(w2n(n2w 0:word 64))with 0;lia))as(i&v&_&_&V).
exfalso;apply NoneUsed;exists v;exact V. }
subst count.
assert(Short:Ypx mid).
{ exists tx,(Yo outer);exact(conj Ts(conj Slot(proj2 Count))). }
exists mid,Y;exact(conj(Empty Short)(conj(conj RegisteredMid(conj CoverMid(conj SepMid HeadFloor))) (conj WorkMid(conj InitialRows(conj GeometryMid(conj St(conj CarryMid(conj TxMid(conj(conj Dsc Keep)(YQ7 mid tx)))))))))). }
pose proof(Sites0 Used)as(WantedPl& (Lpl&_) &SiteMid).
pose proof(SiteMid mid TailS)as Sites.
destruct(Bind Used)as(ws0&item&W0&Data&EqExtra).
assert(CacheMid:Yh2I mid mid bs pl msg seed).
{ refine(Yh2y b mid bs pl tx msg seed ws0 item(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys Build)))TailS Lpl W0 Data(proj1 SnapMid)(proj1(proj2 SnapMid))(conj Dsc _)_).
2:{ intros p k0 a J;apply(KeepAll p k0 a);right;now rewrite EqExtra. }
pose proof(proj1(Words _ WantedPl))as Limit.
rewrite Yq in Limit by(pose proof(w2n_lt bs);lia).
intros a W;apply KeepN;right;split;[destruct W;lia|exact W]. }
assert(HdrMid:YbF mid msg ->YlA mid msg).
{ destruct Rt as(hM&oM&fM&wM&_&_&_&_&TX&FM&_).
exact(Yh4g mid msg dir buf NamedSpan ltac:(lia)). }
assert(AtEnd:=YhUh input ctxt s0 k sys mid endTail b b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo returnTail lower hp0 outer sources lo D SysR ToMid U P BufKey(conj(conj(ex_intro _ Y(conj(conj RegisteredMid(conj CoverMid(conj SepMid HeadFloor)))(conj WorkMid(conj InitialRows(conj GeometryMid(conj St(conj HdrMid(conj(Yh2J mid mid bs pl msg seed Y CacheMid Ext)(conj CarryMid TxMid)))))))))Sep)(conj(conj Dsc Keep)(YQ7 mid tx)))ltac:(lia)ArrFloor ltac:(unfold sourceBase;change(w2n YG)with 2701132496 in*;unfold lo in L;lia)ltac:(unfold lo in L;lia)ltac:(lia)BoFloor BOend Before Hi Align Words Directory K88 BO BoArr88 ArrBuf BsKey(fun s0' X0 Here Live Ts Work Payload=>Sites s0' X0 Here ltac:(destruct Live as(((X1&T1&W1&R1&G1&_&_&_& ((P1&_) &_)) &S1) &O1&N1);exact(conj(conj(ex_intro _ X1(conj T1(conj W1(conj R1(conj G1 P1)))))S1)(conj O1 N1)))ltac:(destruct Live as(((x1&_&_&_&_&_&HM&_) &_) &_);exact(HM WarmMid))Ts Work Payload)Eval ltac:(lia)).
destruct AtEnd as(((Z&Post&Work&RowsDone&GeoDone&StableDone&_&_& (CarryDone&TxDone)) &StableZ) &Obs&Snap).
exists endTail,Z;exact(conj Exit(conj Post(conj Work(conj RowsDone(conj GeoDone(conj StableDone(conj CarryDone(conj TxDone(conj Obs Snap))))))))). }
clear Exit Eval Clock endTail.
destruct End as(endTail&Z&Exit&Post&Work&RowsDone&GeoDone&StableDone&CarryDone&TxDone&Obs&Snap).
pose proof(YYZ endTail final _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Z Exit Post)as LF.
pose proof(proj1(YdV final _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 LF)))as(hN&osN&fsN&wsN&_&_&_&_&_&_&_&_&_&TsN&_).
pose proof(YER mid endTail final tx Exit Snap)as SnapN.
split;[exists Z;split;[exact LF|split;[exact(YTC endTail final hp0 sources Z Exit RowsDone)|split;[exact(YME mid final tx hp0 outer sources Directory SnapN TsN)|exact(conj(Yvh endTail final bs tx buf arr msg owns Z Exit Work)(conj(YhUe endTail final bs tx sources Exit StableDone)(YWN endTail final bs bo buf _ Exit GeoDone)))]]]|split].
- destruct CarryDone as(P1&R1&W1&B1);split;[exact(YKS endTail final bs tx buf arr Exit P1)|split;[exact(YqR endTail final bs _ Exit R1)|split]].
+intros y G Ly Ky;rewrite<-(W1 y G Ly Ky);exact(f_equal(fun z=>memory z y)Exit).
+intros off FitOff;rewrite<-(B1 off FitOff);exact(f_equal(fun z=>memory z(bo+n2w off)%w)Exit).
- split;[|exact(YtY b endTail final tx wanted Obs(YDd endTail final tx wanted Exit))].
intros a Ca;rewrite<-(TxDone a Ca);exact(f_equal(fun z=>memory z a)Exit).
Qed.
End QVt.
Module Qc62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import list.
Import Qat QaJ Qr3 Qyg Qb9f QSH Qau.
Open Scope N_scope.
  Lemma YhUx sources:exists xs:list table_instance,List.NoDup(map Yo xs) /\ (forall r,List.In r xs ->List.In r sources/\Yaw r=32) /\ forall v,YgF sources v ->Y5v xs v.
Proof.
induction sources as[|r rs(xs&ND&Sub&Cover)].
- exists nil;split;[constructor|split;[intros r I;contradiction|intros v(q&I&_);contradiction]].
- destruct(classic(Yaw r=32/\~List.In(Yo r)(map Yo xs)))as[(W&NotIn)|Skip].
+exists(r::xs);split;[constructor;assumption|split].
*intros q[<-|I];[split;[now left|exact W]|destruct(Sub q I);split;auto;now right].
*intros v(q& [<-|I] &E&B).
-- exists r;split;[now left|auto].
-- destruct(Cover v(ex_intro _ q(conj I(conj E B))))as(p&P&G).
exists p;split;[now right|exact G].
+exists xs;split;[exact ND|split].
*intros q I;destruct(Sub q I);split;auto;now right.
*intros v(q& [<-|I] &E&B).
-- assert(InX:List.In(Yo r)(map Yo xs))by(apply NNPP;auto).
apply in_map_iff in InX as(p&Ep&Ip).
exists p;split;[exact Ip|split;[now rewrite Ep|exact(proj2(Sub p Ip))]].
-- apply Cover;exists q;auto.
Qed.
Lemma YhUy {F}(s:state 64 F)hp owns rows sources:Ydn s hp(fun b n=>owns b n \/Yc9 sources b n)rows ->List.NoDup(map Yo rows) -> (forall r,List.In r sources ->Yaw r=32 ->Ybl s hp r/\Yau owns r) -> (forall r q,List.In r sources ->List.In q sources ->Yo r<>Yo q ->Yau(YV r)q) ->exists xs,Ydn s hp owns(rows++xs) /\List.NoDup(map Yo(rows++xs)) /\ (forall r,List.In r xs ->List.In r sources/\Yaw r=32) /\ forall v,YgF sources v ->Y5v xs v.
Proof.
intros(Ready&Peer)ND Good Pair.
destruct(YhUx sources)as(xs&NX&Sub&Cover).
assert(Cross:forall r q,List.In r rows ->List.In q xs ->Yau(YV q)r).
{ intros r q I J b n c k S T;refine(proj2(Ready r I)b n c k _ T).
right;exists q;exact(conj(proj1(Sub q J))(conj(proj2(Sub q J))S)). }
exists xs;split;[split|split;[|exact(conj Sub Cover)]].
- intros r I;apply in_app_or in I as[A|B].
+split;[exact(proj1(Ready r A))|intros b n c k S;apply(proj2(Ready r A)b n c k(or_introl S))].
+exact(Good r(proj1(Sub r B))(proj2(Sub r B))).
- intros r q I J E;apply in_app_or in I as[A|B];apply in_app_or in J as[C|D].
+exact(Peer r q A C E).
+exact(Cross r q A D).
+exact(apart_sym _ _(Cross q r C B)).
+exact(Pair q r(proj1(Sub q D))(proj1(Sub r B))(fun H=>E(eq_sym H))).
- rewrite map_app;apply NoDup_app;repeat split;try assumption.
intros addr I J;apply in_map_iff in I as(r&Er&Ir);apply in_map_iff in J as(q&Eq&Iq).
pose proof(Cross r q Ir Iq(Yo q)88(Yo r)88(or_introl(conj eq_refl eq_refl))(or_introl(conj eq_refl eq_refl)))as Dis.
unfold YU in Dis;rewrite Er,Eq in Dis;lia.
Qed.
End Qc62.
Module Qc63.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qat QJ QbY Qab Qh5 Qaz QhN QN QT QaX QvP.
Import finite_map.
Import string.
Import mlstring.
Import Qa9 Qkk Qbi Qbm Qaz QaT Qat QhN QJ Qef.
Import alignment.
Import Q2U QaJ.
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
Import QN QT QaQ QiF Qef QJ Qnj Qha QgV Qkb Qab.
Import alignment.
Import QiP QmI Qpi Qpj.
Import QrA QZ4 QZI QaNF Qok Qkb QNJ QpZ Qa0 Qa9 Qat Qbm QaT QaX QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import Qwm QdB QQf QVy QhN Qaz.
  Lemma YhUz {F}(t:state 64 F)bs tx arr hp fresh:Yb7 t tx ->List.Forall2(YaU t tx)tx_rows fresh -> (forall r,List.In r fresh ->Ybl t hp r) ->w2n(YE bs)<=w2n arr+128 ->w2n arr+128<=w2n tx ->forall q,List.In q fresh ->Yau(YEz bs arr)q.
Proof.
intros Floor Tr Rd KeyArr ArrTx q Iq b n c k(-> & ->)Seg.
destruct(YhSA _ _ _ q Tr Iq)as(spec&Ispec& ((_&Slot) &_)).
pose proof(Floor spec(Yo q)Ispec Slot)as Above.
pose proof(YtX t hp q c k(Rd q Iq)Seg)as Up.
left;unfold Yds;lia.
Qed.
End Qc63.
Module QJG.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qat Qae QJ QbY Qab Qad Qh5 Qaz QhN QN QT QaX QvP.
Import finite_map.
Import string.
Import mlstring.
Import Qa9 Qkk QuJ Qbi Qbm Qaz Qad QaT Qat QhN QJ Qef.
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
Import QN QT QaQ Qad QiF Qef QJ Qnj Qha QgV Qae Qkb Qab.
Import alignment.
Import QiP QmI Qpi Qpj.
Import QrA QZ4 QZI QaNF Qok Qkb QNJ QpZ Qa0 Qa9 Qat Qbm QaT QaX QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import Qwm QdB QQf QhN Qaz.
Import Qc62 Qb9f Qyg Qr3 Qc63 QuJ.
Lemma YA2 {A B}(R:A->B->Prop)xs ys:List.Forall2 R xs ys ->forall a,List.In a xs ->exists b,List.In b ys/\R a b.
Proof.
intros P;induction P;intros a I;[contradiction|].
destruct I as[<-|I];[exists y;split;[now left|assumption]|].
destruct(IHP a I)as(b&J&K);exists b;split;[now right|exact K].
Qed.
  Theorem YhV0 {F}(s:state 64 F)hp(owns:word 64->N->Prop)bs tx arr old fresh sources:Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh -> (forall r,List.In r old ->YaB s hp r) ->Ydn s hp(fun b n=>owns b n \/Yc9 sources b n)(old++fresh) ->List.NoDup(map Yo(old++fresh)) -> (forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->owns bs 80 ->owns tx 72 ->Ye3 s bs arr ->Yb7 s tx -> (forall r,List.In r sources ->Yaw r=32 ->Ybl s hp r/\w2n tx+72<=w2n(Yo r)) -> (forall r q,List.In r sources ->List.In q sources ->Yo r<>Yo q ->Yau(YV r)q) -> (forall r,List.In r sources ->Yaw r=32 ->Yau owns r) ->exists others,Yh7 s hp owns bs tx arr old others/\ forall v,YgF sources v ->Y5v others v.
Proof.
intros H A Max Bs Ts Old Fresh R Group ND Bounds K L T OB OT Rows Fields Src Pair Away.
assert(Good:forall r,List.In r sources ->Yaw r=32 ->Ybl s hp r/\Yau owns r).
{ intros r I W;exact(conj(proj1(Src r I W))(Away r I W)). }
destruct(YhUy s hp owns(old++fresh)sources Group ND Good Pair)as(xs&All&Unique&Sub&Cover).
exists(fresh++xs);split.
2:{ intros v V;destruct(Cover v V)as(q&J&Rest);exists q;split;[apply in_or_app;now right|exact Rest]. }
unfold Yh7;rewrite !app_assoc.
split;[exact H|split;[exact A|split;[exact Max|split;[exact Bs|split;[exact Ts|split;[exact Old|split]]]]]].
- intros spec I;destruct(YA2 _ _ _ Fresh spec I)as(q&J&Rq).
exists q;split;[apply in_or_app;now left|exact Rq].
- split;[exact R|split;[exact All|split;[exact Unique|split]]].
+intros q I;apply in_app_or in I as[J|X].
*apply in_app_or in J as[O|N].
-- intros b n c k(-> & ->)S;exact(Rows hp old Old R q O c k S).
-- exact(YhUz s bs tx arr hp fresh Fields Fresh(fun r I=>proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))ltac:(lia)T q N).
*destruct(Sub q X)as(I&W);destruct(Src q I W)as(Ready&Floor).
intros b n c k(-> & ->)S;pose proof(YtX s hp q c k Ready S).
left;unfold Yds;lia.
+destruct(Bounds tx 72 OT)as(_&_&End). split;[exact Bounds|split;[exact K|split;[exact L|split;[lia|exact(conj OB OT)]]]].
Qed.
Theorem YhV1 {F}(s:state 64 F)hp(owns:word 64->N->Prop)bs tx arr old fresh sources:Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh -> (forall r,List.In r old ->YaB s hp r) ->Ydn s hp(fun b n=>owns b n \/Yc9 sources b n)(old++fresh) ->List.NoDup(map Yo(old++fresh)) -> (forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->owns bs 80 ->owns tx 72 ->Ye3 s bs arr ->Yb7 s tx -> (forall r,List.In r sources ->Yaw r=32 ->Ybl s hp r/\w2n tx+72<=w2n(Yo r)) -> (forall r q,List.In r sources ->List.In q sources ->Yo r<>Yo q ->Yau(YV r)q) -> (forall b n,owns b n ->w2n b+n<=w2n tx+72) ->exists others,Yh7 s hp owns bs tx arr old others/\ forall v,YgF sources v ->Y5v others v.
Proof.
intros H A Max Bs Ts Old Fresh R Group ND Bounds K L T OB OT Rows Fields Src Pair Low.
refine(YhV0 s hp owns bs tx arr old fresh sources H A Max Bs Ts Old Fresh R Group ND Bounds K L T OB OT Rows Fields Src Pair _).
intros r I W b n c k Owned Seg;specialize(Low b n Owned).
destruct(Src r I W)as(Ready&Floor).
pose proof(YtX s hp r c k Ready Seg);left;lia.
Qed.
End QJG.
Module Qc64.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qat QZ QJ Qaf QQ QY QbY Qab Qh5 Qaz QhN QN QT QaX QvP QG.
Import finite_map.
Import string.
Import mlstring.
Import Qa9 Qkk Qbm Qaz QaT Qat QhN QJ Qef.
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
Import QN QT QQ QaQ QiF Qef QJ Qaf Qnj QG Qha QgV QY Qdr Qkb Qab.
Import alignment.
Import QiP QmI Qpi Qpj QZ.
Import QrA Qvg QZ4 QZI QaNF Qok Qkb QNJ QpZ Qa0 Qa9 Qat Qbm QaT QaX QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qwm Qb9b Qb9d Qb9f Qax5 QZU Qvg QbX QFU.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation YqM:=(Yh guestFn_htab_get).
Import Qb9g Qb9h Qpa Qsd Qbw.
Import Qb9i Qb9j QayT.
  Lemma YhV2 {F}(s:state 64 F)hp r bits(P:word 64->Prop):YaB s hp r ->YeB s(Yo r) ->Yhr s(Yo r)bits P/\YEv s r.
Proof.
intros(_&_&_&Cont)Empty;split;[|left;exact Empty].
destruct Cont as(_&_&_&_&_& [(Lay&Hd&_)|(pos&next&RR&Nx&_)]).
- destruct Lay as(_&_&_&_&_&_&_&_&Ns&_&_).
destruct(Hd 64(n2w 1)(or_intror(or_introl eq_refl)))as(D&G).
exists(array_nodes(table_arrays_at r)),(n2w 1);split;[exact Ns|split;[exact(conj D G)|]].
intros i v L;change(w2n(n2w 1:word 64))with 1 in L;lia.
- exfalso;destruct RR as(_&root&live&tag&Index&Live).
destruct Index as((_&_&_&_&_&_& (_&Root) &Tree&_) &_).
pose proof(Live root(proj1(proj2 Tree)))as(Pos&_).
unfold YeB in Empty;rewrite Root in Empty;injection Empty as E;subst root.
change(w2n(n2w 0:word 64))with 0 in Pos;lia.
Qed.
Theorem YhV3 {F}(initial x y z:state 64 F)h owns bs ts arr old others Src bw ow ret:mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)x ->reached(Yh guestFn_merge_tx_into_block)x Yuo y ->Yh7 y h owns bs ts arr old others ->YUV y h old others Src bs ts bw ow ->evaluate(Yuo,y)=(Some(panSem.Return ret),z) ->exists h' old' others' Src' bw' ow',Yh7 z h' owns bs ts arr old' others' /\Yl z bs 32=panSem.Word bw' /\ Yhr z bw'(n2w 20*n2w 8)%w(fun v=>YH6 z h' others' v/\~Src' v/\v<>ow') /\ (forall r,List.In r old' ->Yo r=bw' ->YEv z r).
Proof.
intros M At Ry Ty(Cb&Co&SrcP&Own&Iv&Lnk)Run.
pose proof(YN _ _(proj1 M)_ _ At)as Cx.
destruct storage_declarations as(_&Eo&Eb).
destruct(Yf3F _ x y z(YKV owns bs ts arr)ret Cx Ry)as(o&b&w&Fw&h' &o' &ot&Src' &bw' &ow' &Tw&_&Cbw&_&_&_&Ownw&_&Lnkw);[|exact Run|].
- intros o b Ro Rb.
destruct(load_word y _ o ltac:(rewrite<-Eo;exact Ro))as(ow2& ->).
destruct(load_word y _ b ltac:(rewrite<-Eb;exact Rb))as(bw2& ->).
pose proof Ty as(_&_&_&Gb&Gt&_).
pose proof(Yf3G y _ bs bw2 Gb ltac:(rewrite<-Eb;exact Rb))as Cb2.
pose proof(Yf3G y _ ts ow2 Gt ltac:(rewrite<-Eo;exact Ro))as Co2.
rewrite Cb in Cb2;injection Cb2 as<-;rewrite Co in Co2;injection Co2 as<-.
split.
+exists y;split;[reflexivity|].
exists h,old,others,Src,bw,ow;exact(conj Ty(conj eq_refl(conj Cb(conj eq_refl(conj Co(conj SrcP(conj Own(conj Iv Lnk)))))))).
+intros s t r Rs Lo Lb E N Inv.
refine(Yf3S _ x owns bs ts arr _ _ Cx _ s t r Rs Lo Lb E N Inv).
intros u v r' flag key src Ru.
exact(Yf3b initial owns bs ts arr _ _ M(miss_arm initial owns bs ts arr _ _ M)u v r' flag key src(reached_trans _ _ _ _ _ _ At Ru)).
- destruct(Yf3Q w z Fw)as(Dz&Mz).
assert(Bz:be z=be w)by exact(eq_sym(f_equal(@be 64 F)Fw)).
pose proof Tw as(_&_&_&_&_&_&_&ReadyW&_).
exists h',o',ot,Src',bw',ow';split;[exact(Yf3g w z h' owns bs ts arr o' ot Fw Tw)|split].
{ unfold Yl;rewrite Mz;exact Cbw. }
split.
{ apply(owned_mono z _ _(fun v=>YH6 w h' ot v/\~Src' v/\v<>ow'));[|exact(Yf3d w z _ _ _ Dz Mz Ownw)].
intros v((q&Iq&Aq&Bq&Rq) &NS&NO);split;[|split;[exact NS|exact NO]].
exists q;exact(conj Iq(conj Aq(conj Bq(ready_frame w z h' q(eq_sym Fw)Rq)))). }
intros r Ir Ar;apply(Y0i w z h' r(ReadyW r Ir)(Lnkw r Ir Ar)Dz Bz).
intros c n a _ _;exact(Mz a).
Qed.
Theorem YhV4 {F}(initial x y:state 64 F)hp owns bs ts arr old others Src bw ow:mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)x ->follows_route Yex6(Yh guestFn_merge_tx_into_block)x Yuo y ->Yh7 x hp owns bs ts arr old others ->YUV x hp old others Src bs ts bw ow ->forall z ret,evaluate(Yuo,y)=(Some(panSem.Return ret),z) ->exists h' old' others' Src' bw' ow',Yh7 z h' owns bs ts arr old' others' /\Yl z bs 32=panSem.Word bw' /\ Yhr z bw'(n2w 20*n2w 8)%w(fun v=>YH6 z h' others' v/\~Src' v/\v<>ow') /\ (forall r,List.In r old' ->Yo r=bw' ->YEv z r).
Proof.
intros M At Route T0 F0 z ret Run.
pose proof At as At0;pose proof(YdD _ _ _ _ _ Route)as Ry.
rewrite installed_union_order in At,Route;cbn[fold_right YT1]in At,Route.
destruct Route as(q1&u1&D1&E1&q2&u2&D2&E2&q3&u3&D3&E3&q4&u4&D4&E4&q5&u5&D5&E5&Q& <-).
cbn[descend]in D1;injection D1 as<-.
destruct(YOo initial x u1 24 _ _ At E1 eq_refl ltac:(vm_compute;discriminate))as(A1&R1).
destruct(Yf3n initial x u1 hp owns bs ts arr old others 24(Build_record_table 24 52 56 128)(Build_record_table 24 52 56 32)Src bw ow M A1 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T0 F0 R1)as(h1&o1&L1&T1&F1).
pose proof(reached_child _ _ _ _ _ _ At E1)as At1.
cbn[descend]in D2;injection D2 as<-.
destruct(YOo initial u1 u2 8 _ _ At1 E2 eq_refl ltac:(vm_compute;discriminate))as(A2&R2).
destruct(Yf3n initial u1 u2 h1 owns bs ts arr o1 others 8(Build_record_table 8 20 24 128)(Build_record_table 8 20 24 32)Src bw ow M A2 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T1 F1 R2)as(h2&o2&L2&T2&F2).
pose proof(reached_child _ _ _ _ _ _ At1 E2)as At2.
cbn[descend]in D3;injection D3 as<-.
destruct(YOo initial u2 u3 40 _ _ At2 E3 eq_refl ltac:(vm_compute;discriminate))as(A3&R3).
destruct(Yf3n initial u2 u3 h2 owns bs ts arr o2 others 40(Build_record_table 40 52 56 32)(Build_record_table 40 52 56 8)Src bw ow M A3 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T2 F2 R3)as(h3&o3&L3&T3&F3).
pose proof(reached_child _ _ _ _ _ _ At2 E3)as At3.
cbn[descend]in D4;injection D4 as<-.
destruct(YOo initial u3 u4 16 _ _ At3 E4 eq_refl ltac:(vm_compute;discriminate))as(A4&R4).
destruct(Yf3n initial u3 u4 h3 owns bs ts arr o3 others 16(Build_record_table 16 20 24 128)(Build_record_table 16 20 24 32)Src bw ow M A4 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T3 F3 R4)as(h4&o4&L4&T4&F4).
pose proof(reached_child _ _ _ _ _ _ At3 E4)as At4.
cbn[descend]in D5;injection D5 as<-.
destruct(YOo initial u4 u5 48 _ _ At4 E5 eq_refl ltac:(vm_compute;discriminate))as(A5&R5).
destruct(Yf3n initial u4 u5 h4 owns bs ts arr o4 others 48(Build_record_table 48 32 32 32)(Build_record_table 48 32 32 8)Src bw ow M A5 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T4 F4 R5)as(h5&o5&L5&T5&F5).
exact(YhV3 initial x u5 z h5 owns bs ts arr o5 others Src bw ow ret M At0 Ry T5 F5 Run).
Qed.
  End Qc64.
Module Qc65.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qat QZ QJ QbY Qab Qh5 Qaz QhN QN QT QaX QvP.
Import finite_map.
Import string.
Import mlstring.
Import Qa9 Qkk Qbm Qaz QaT Qat QhN QJ Qef.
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
Import QN QT QaQ QiF Qef QJ Qnj Qha QgV Qdr Qkb Qab.
Import alignment.
Import QiP QmI Qpi Qpj QZ.
Import QrA QZ4 QZI QaNF Qok Qkb QNJ QpZ Qa0 Qa9 Qat Qbm QaT QaX QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import Qwm QhN Qaz.
Import Qb9f Qyg Qc63.
Import QJG Qb9j Qc64 Qtz Qb8x Qdr.
  Theorem YhV5 {F}(s:state 64 F)hp owns bs tx arr old others hp0 outer sources:Yh7 s hp owns bs tx arr old others ->Yhu s tx hp0 outer sources -> (forall v,YgF sources v ->Y5v others v) -> (forall bw,Yl s bs 32=panSem.Word bw ->YeB s bw) ->exists bw,YUV s hp old others(YgF sources)bs tx bw(Yo outer).
Proof.
intros(_&_&_&_&_&Old&Fresh&Ready&_&ND&_) (_& (_&Slot) &R&Terminals)Members Empty.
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
- split.
+exact(proj1(YhV2 s hp br _ _(Ready br InB)(Empty _ B))).
+split.
*exact(Yf3o s hp0 outer sources(proj1 R) (YeHZ s hp0 outer sources R Terminals)).
*intros r I Eq;left;rewrite Eq;exact(Empty _ B).
Qed.
End Qc65.
Module Qc66.
Import Base Classical.
Import list.
Import extra.
Import string.
Import mlstring.
Import words alignment.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ QaQ.
Import Qab Qef Qwm QpZ QaX Qap QaA.
Lemma YhV6 {F}(x z:state 64 F)ret:evaluate(Yh guestFn_merge_tx_into_block,x)=(Some(panSem.Return ret),z) ->exists y,follows_route Yex6(Yh guestFn_merge_tx_into_block)x Yuo y/\ evaluate(Yuo,y)=(Some(panSem.Return ret),z).
Proof.
rewrite installed_union_order;cbn[fold_right YT1];intro Run.
destruct(YdO _ _ _ _ _(YnG(Yy3 24)eq_refl)Run)as(u1&U1&R1).
destruct(YdO _ _ _ _ _(YnG(Yy3 8)eq_refl)R1)as(u2&U2&R2).
destruct(YdO _ _ _ _ _(YnG(Yy3 40)eq_refl)R2)as(u3&U3&R3).
destruct(YdO _ _ _ _ _(YnG(Yy3 16)eq_refl)R3)as(u4&U4&R4).
destruct(YdO _ _ _ _ _(YnG(Yy3 48)eq_refl)R4)as(u5&U5&R5).
exists u5;split;[|exact R5].
cbn[Yex6 follows_route].
eexists;exists u1;split;[reflexivity|split;[apply seq_right_run;exact U1|]].
eexists;exists u2;split;[reflexivity|split;[apply seq_right_run;exact U2|]].
eexists;exists u3;split;[reflexivity|split;[apply seq_right_run;exact U3|]].
eexists;exists u4;split;[reflexivity|split;[apply seq_right_run;exact U4|]].
eexists;exists u5;split;[reflexivity|split;[apply seq_right_run;exact U5|split;reflexivity]].
Qed.
End Qc66.
Module Qc67.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qat QJ QQ QbY Qab Qh5 Qaz QhN QN QT QaX QvP QG.
Import finite_map.
Import string.
Import mlstring.
Import Qa9 Qkk Qbm Qaz QaT Qat QhN QJ Qef.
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
Import QN QT QQ QaQ QiF Qef QJ Qnj QG Qha QgV Qkb Qab.
Import alignment.
Import QiP QmI Qpi Qpj.
Import QaZ QrA QZ4 QZI QaNF Qok Qkb QpZ Qa0 Qa9 Qat Qbm QaT QaX QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import Qwm QlC.
  Lemma YhV7 {F}(s:state 64 F)hp owns bs tx arr old others:Yh7 s hp owns bs tx arr old others ->Yh7 s hp(fun b k=>owns b k \/YEz bs arr b k)bs tx arr old others.
Proof.
intros(H&A&Max&B&T&O&R&Strong& (G&Peer) &ND&Apart&Bounds&L&K&U&Bs&Tx).
split;[exact H|split;[exact A|split;[exact Max|split;[exact B|split;[exact T|split;[exact O|split;[exact R|split;[exact Strong|split]]]]]]]].
- split;[|exact Peer];intros r I;split;[exact(proj1(G r I))|].
intros b n c k[Owned|Gap];[exact(proj2(G r I)b n c k Owned)|exact(Apart r I b n c k Gap)].
- split;[exact ND|split;[exact Apart|split]].
+intros b n[Owned|(-> & ->)];[exact(Bounds b n Owned)|unfold Yds;lia].
+exact(conj L(conj K(conj U(conj(or_introl Bs)(or_introl Tx))))).
Qed.
Import Qb9j.
Theorem YhV8 {F}(initial s t:state 64 F)hp owns bs ts arr old others off bspec tspec:mapped initial ->reached QG.entry_call initial(Yy3 off)s ->List.In bspec(block_rows++[YaL]) ->record_offset bspec=off ->List.In tspec tx_rows ->record_offset tspec=off ->record_key_size tspec=record_key_size bspec ->Yh7 s hp owns bs ts arr old others ->evaluate(Yy3 off,s)=(None,t) ->Ycf owns s t.
Proof.
intros M At Ib Ob It Ot Wd Top Run.
destruct(Yf3j initial s t hp owns bs ts arr old others off bspec tspec M At Ib Ob It Ot Wd Top Run)as(h&pre&dst&post&a&_&_&_&_&Keep&_).
intros b n x O C;exact(Keep b n x(or_introl O)C).
Qed.
Theorem YhV9 {F}(initial x y:state 64 F)hp owns bs ts arr old others:mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)x ->follows_route Yex6(Yh guestFn_merge_tx_into_block)x Yuo y ->Yh7 x hp owns bs ts arr old others ->Ycf owns x y.
Proof.
intros M At Route T0.
rewrite installed_union_order in At,Route;cbn[fold_right YT1]in At,Route.
destruct Route as(q1&u1&D1&E1&q2&u2&D2&E2&q3&u3&D3&E3&q4&u4&D4&E4&q5&u5&D5&E5&Q& <-).
cbn[descend]in D1;injection D1 as<-.
destruct(YOo initial x u1 24 _ _ At E1 eq_refl ltac:(vm_compute;discriminate))as(A1&R1).
pose proof(YhV8 initial x u1 hp owns bs ts arr old others 24(Build_record_table 24 52 56 128)(Build_record_table 24 52 56 32)M A1 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl T0 R1)as K1.
destruct(Yex5 initial x u1 hp owns bs ts arr old others 24(Build_record_table 24 52 56 128)(Build_record_table 24 52 56 32)M A1 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl T0 R1)as(h1&o1&L1&T1).
pose proof(reached_child _ _ _ _ _ _ At E1)as At1.
cbn[descend]in D2;injection D2 as<-.
destruct(YOo initial u1 u2 8 _ _ At1 E2 eq_refl ltac:(vm_compute;discriminate))as(A2&R2).
pose proof(YhV8 initial u1 u2 h1 owns bs ts arr o1 others 8(Build_record_table 8 20 24 128)(Build_record_table 8 20 24 32)M A2 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl T1 R2)as K2.
destruct(Yex5 initial u1 u2 h1 owns bs ts arr o1 others 8(Build_record_table 8 20 24 128)(Build_record_table 8 20 24 32)M A2 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl T1 R2)as(h2&o2&L2&T2).
pose proof(reached_child _ _ _ _ _ _ At1 E2)as At2.
cbn[descend]in D3;injection D3 as<-.
destruct(YOo initial u2 u3 40 _ _ At2 E3 eq_refl ltac:(vm_compute;discriminate))as(A3&R3).
pose proof(YhV8 initial u2 u3 h2 owns bs ts arr o2 others 40(Build_record_table 40 52 56 32)(Build_record_table 40 52 56 8)M A3 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl T2 R3)as K3.
destruct(Yex5 initial u2 u3 h2 owns bs ts arr o2 others 40(Build_record_table 40 52 56 32)(Build_record_table 40 52 56 8)M A3 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl T2 R3)as(h3&o3&L3&T3).
pose proof(reached_child _ _ _ _ _ _ At2 E3)as At3.
cbn[descend]in D4;injection D4 as<-.
destruct(YOo initial u3 u4 16 _ _ At3 E4 eq_refl ltac:(vm_compute;discriminate))as(A4&R4).
pose proof(YhV8 initial u3 u4 h3 owns bs ts arr o3 others 16(Build_record_table 16 20 24 128)(Build_record_table 16 20 24 32)M A4 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl T3 R4)as K4.
destruct(Yex5 initial u3 u4 h3 owns bs ts arr o3 others 16(Build_record_table 16 20 24 128)(Build_record_table 16 20 24 32)M A4 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl T3 R4)as(h4&o4&L4&T4).
pose proof(reached_child _ _ _ _ _ _ At3 E4)as At4.
cbn[descend]in D5;injection D5 as<-.
destruct(YOo initial u4 u5 48 _ _ At4 E5 eq_refl ltac:(vm_compute;discriminate))as(A5&R5).
pose proof(YhV8 initial u4 u5 h4 owns bs ts arr o4 others 48(Build_record_table 48 32 32 32)(Build_record_table 48 32 32 8)M A5 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl T4 R5)as K5.
destruct(Yex5 initial u4 u5 h4 owns bs ts arr o4 others 48(Build_record_table 48 32 32 32)(Build_record_table 48 32 32 8)M A5 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl T4 R5)as(h5&o5&L5&T5).
intros b n a O Cw;rewrite(K5 b n a O Cw),(K4 b n a O Cw),(K3 b n a O Cw),(K2 b n a O Cw);exact(K1 b n a O Cw).
Qed.
End Qc67.
Module Qc68.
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
Theorem YhVA {F}(root:prog 64)(start:state 64 F)owns bs ts arr o b:code start=Yi -> (forall u v r flag key src,reached root start YHK u ->FLOOKUP(locals u)(strlit "outer")=Some o ->FLOOKUP(locals u)(strlit "bouter")=Some b ->FLOOKUP(locals u)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->flag<>n2w 0 ->evaluate(YHK,u)=(r,v) ->YXt r ->Yf3N owns bs ts arr o b key src(Yj u) ->YKV owns bs ts arr o b(Yj v) /\Ycf owns(Yj u)(Yj v)) ->forall s t r,reached root start storage_body s ->FLOOKUP(locals s)(strlit "outer")=Some o ->FLOOKUP(locals s)(strlit "bouter")=Some b ->evaluate(storage_body,s)=(r,t) ->YXt r ->YKV owns bs ts arr o b(Yj s) ->YKV owns bs ts arr o b(Yj t) /\Ycf owns(Yj s)(Yj t).
Proof.
intros C0 Arm s t r R Lo Lb E N Inv.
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
destruct(Yf3H u z r' Tail N)as[Fz|(w&r1&z1&G&Nz&Arm1&N1&Fz)]; [split;[exact(Back z Fz)|change(Ycf owns(Yj s)(Yj z));rewrite Fz,Fu;unfold Ycf;intros;reflexivity]|].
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
change(YKV owns bs ts arr o b(Yj z) /\Ycf owns(Yj s)(Yj z));rewrite Fz,<-Fu.
apply(Arm u z1 r1(n2w 1)key src Rg);[rewrite Lu;[exact Lo|discriminate]|rewrite Lu;[exact Lb|discriminate]| |exact Qb9e.one_nonzero|exact Arm1|exact N1|].
+cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+destruct(Yf3Q en x0(eq_sym(eq_trans Fx eq_refl)))as(Dx&Mx).
exists x0,h,old,others,Src,bw,ow;split;[rewrite Fu;exact Fx|].
do 9(split;[assumption|]);split;[exact Psrc|exact(Yf3R en x0 _ _ Dx Mx Krow)].
Qed.
End Qc68.
Module Qc69.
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
Import Qa9 Qkk QuJ Qbm Qaz QaT Qat QhN QJ Qef.
Import alignment.
Import Q2U QuJ.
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
Import Qwm Qb9b Qb9d Qb9f Qax5 QZU Qvg QbX QFU.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation YqM:=(Yh guestFn_htab_get).
Import Qb9g Qb9h Qbw.
Import Qb9i.
Import Qb9j Qc67 Qc68 QlC.
Definition YhVB {F}(z:state 64 F)owns bs ts arr:=exists w h old others,Yj w=Yj z/\Yh7 w h owns bs ts arr old others.
Theorem YhVC {F}(initial x y z:state 64 F)h owns bs ts arr old others Src bw ow ret:mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)x ->reached(Yh guestFn_merge_tx_into_block)x Yuo y ->Yh7 y h owns bs ts arr old others ->YUV y h old others Src bs ts bw ow ->evaluate(Yuo,y)=(Some(panSem.Return ret),z) ->Ye3 z bs arr/\Ycf owns y z/\YhVB z owns bs ts arr.
Proof.
intros M At Ry Ty(Cb&Co&SrcP&Own&Iv&Lnk)Run.
pose proof(YN _ _(proj1 M)_ _ At)as Cx.
destruct storage_declarations as(_&Eo&Eb).
destruct(Yf3F _ x y z(fun o b st=>YKV owns bs ts arr o b st/\Ycf owns y st)ret Cx Ry)as(o&b& (w&Fw&h' &o' &ot&Src' &bw' &ow' &Tw&_) &Kept);[|exact Run|].
- intros o b Ro Rb.
destruct(load_word y _ o ltac:(rewrite<-Eo;exact Ro))as(ow2& ->).
destruct(load_word y _ b ltac:(rewrite<-Eb;exact Rb))as(bw2& ->).
pose proof Ty as(_&_&_&Gb&Gt&_).
pose proof(Yf3G y _ bs bw2 Gb ltac:(rewrite<-Eb;exact Rb))as Cb2.
pose proof(Yf3G y _ ts ow2 Gt ltac:(rewrite<-Eo;exact Ro))as Co2.
rewrite Cb in Cb2;injection Cb2 as<-;rewrite Co in Co2;injection Co2 as<-.
split.
+split;[|unfold Ycf;intros;reflexivity]. exists y;split;[reflexivity|].
exists h,old,others,Src,bw,ow;exact(conj Ty(conj eq_refl(conj Cb(conj eq_refl(conj Co(conj SrcP(conj Own(conj Iv Lnk)))))))).
+intros s t r Rs Lo Lb E N(Inv&Prior).
destruct(YhVA _ x owns bs ts arr(ValWord ow) (ValWord bw)Cx(fun u v r' flag key src Ru=>Yf3a initial owns bs ts arr _ _ M(miss_arm initial owns bs ts arr _ _ M)u v r' flag key src(reached_trans _ _ _ _ _ _ At Ru))s t r Rs Lo Lb E N Inv)as(Next&Step).
split;[exact Next|intros p k a O C;exact(eq_trans(Step p k a O C)(Prior p k a O C))].
- split;[|split;[exact Kept|exists w,h',o',ot;exact(conj Fw Tw)]]. apply(YqR w z bs _(eq_sym Fw)).
exact(YexE w h' owns bs ts arr o' ot Tw).
Qed.
Import QKV.
Theorem YhVD {F}(initial x y:state 64 F)hp owns bs ts arr old others Src bw ow:mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)x ->follows_route Yex6(Yh guestFn_merge_tx_into_block)x Yuo y ->Yh7 x hp owns bs ts arr old others ->YUV x hp old others Src bs ts bw ow ->forall z ret,evaluate(Yuo,y)=(Some(panSem.Return ret),z) ->Ye3 z bs arr/\Ycf owns x z/\ YhVB z owns bs ts arr/\((forall v,~Src v) ->Ypx y).
Proof.
intros M At Route T0 F0 z ret Run.
pose proof(YhV9 initial x y hp owns bs ts arr old others M At Route T0)as Early.
pose proof At as At0;pose proof(YdD _ _ _ _ _ Route)as Ry.
rewrite installed_union_order in At,Route;cbn[fold_right YT1]in At,Route.
destruct Route as(q1&u1&D1&E1&q2&u2&D2&E2&q3&u3&D3&E3&q4&u4&D4&E4&q5&u5&D5&E5&Q& <-).
cbn[descend]in D1;injection D1 as<-.
destruct(YOo initial x u1 24 _ _ At E1 eq_refl ltac:(vm_compute;discriminate))as(A1&R1).
destruct(Yf3n initial x u1 hp owns bs ts arr old others 24(Build_record_table 24 52 56 128)(Build_record_table 24 52 56 32)Src bw ow M A1 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T0 F0 R1)as(h1&o1&L1&T1&F1).
pose proof(reached_child _ _ _ _ _ _ At E1)as At1.
cbn[descend]in D2;injection D2 as<-.
destruct(YOo initial u1 u2 8 _ _ At1 E2 eq_refl ltac:(vm_compute;discriminate))as(A2&R2).
destruct(Yf3n initial u1 u2 h1 owns bs ts arr o1 others 8(Build_record_table 8 20 24 128)(Build_record_table 8 20 24 32)Src bw ow M A2 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T1 F1 R2)as(h2&o2&L2&T2&F2).
pose proof(reached_child _ _ _ _ _ _ At1 E2)as At2.
cbn[descend]in D3;injection D3 as<-.
destruct(YOo initial u2 u3 40 _ _ At2 E3 eq_refl ltac:(vm_compute;discriminate))as(A3&R3).
destruct(Yf3n initial u2 u3 h2 owns bs ts arr o2 others 40(Build_record_table 40 52 56 32)(Build_record_table 40 52 56 8)Src bw ow M A3 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T2 F2 R3)as(h3&o3&L3&T3&F3).
pose proof(reached_child _ _ _ _ _ _ At2 E3)as At3.
cbn[descend]in D4;injection D4 as<-.
destruct(YOo initial u3 u4 16 _ _ At3 E4 eq_refl ltac:(vm_compute;discriminate))as(A4&R4).
destruct(Yf3n initial u3 u4 h3 owns bs ts arr o3 others 16(Build_record_table 16 20 24 128)(Build_record_table 16 20 24 32)Src bw ow M A4 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T3 F3 R4)as(h4&o4&L4&T4&F4).
pose proof(reached_child _ _ _ _ _ _ At3 E4)as At4.
cbn[descend]in D5;injection D5 as<-.
destruct(YOo initial u4 u5 48 _ _ At4 E5 eq_refl ltac:(vm_compute;discriminate))as(A5&R5).
destruct(Yf3n initial u4 u5 h4 owns bs ts arr o4 others 48(Build_record_table 48 32 32 32)(Build_record_table 48 32 32 8)Src bw ow M A5 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T4 F4 R5)as(h5&o5&L5&T5&F5).
destruct(YhVC initial x u5 z h5 owns bs ts arr o5 others Src bw ow ret M At0 Ry T5 F5 Run)as(Rows&Late&Last).
split;[exact Rows|split;[intros p k a O C;exact(eq_trans(Late p k a O C)(Early p k a O C))|]].
split;[exact Last|].
intros NoneUsed.
destruct T5 as(_&_&_&_&Ts&_&Fresh&_).
destruct(Fresh(Build_record_table 32 20 24 8)ltac:(cbn[tx_rows List.In];tauto))as(q&_& (Dom&Ptr) &_).
destruct F5 as(_&Slot&_&_& (count&order&nodes&Count&_&_&Items) &_).
assert(Zero:count=n2w 0).
{ destruct(N.eq_dec(w2n count)0)as[Z|NZ];[rewrite<-(n2w_w2n count),Z;reflexivity|].
destruct(Items(n2w 0)ltac:(change(w2n(n2w 0:word 64))with 0;lia))as(i&v&_&_&V).
exfalso;exact(NoneUsed v V). }
subst count;exists ts,ow;exact(conj Ts(conj(conj Dom Slot)(proj2 Count))).
Qed.
Theorem YhVE {F}(initial x y:state 64 F)hp owns bs ts arr old others Src bw ow:mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)x ->follows_route Yex6(Yh guestFn_merge_tx_into_block)x Yuo y ->Yh7 x hp owns bs ts arr old others ->YUV x hp old others Src bs ts bw ow ->forall z ret,evaluate(Yuo,y)=(Some(panSem.Return ret),z) ->Ye3 z bs arr/\Ycf owns x z/\ ((forall v,~Src v) ->Ypx y).
Proof.
intros M At Route T0 F0 z ret Run.
destruct(YhVD initial x y hp owns bs ts arr old others Src bw ow M At Route T0 F0 z ret Run)as(Rows&Kept&_&Empty).
exact(conj Rows(conj Kept Empty)).
Qed.
End Qc69.
Module Qc6A.
Import QKV.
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
Import Qwm QdB QhN Qaz.
Import Qr3 Qc63 QuJ.
Import QJG Qb9j Qc64 Qtz Qdr.
Import Qc65 Qc66 QJ2 Qyq Qlq Qpl Qae.
Definition merge_records(bs tx b:word 64)(n:N):=(b=bs/\n=80) \/ (b=tx/\n=72).
Import Qc5p QB8 QvS QB5 QbpE QcF Qa9 Qc67 Qc69 QlC.
Theorem YhVF {F}(initial s z:state 64 F)ret bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns hp0 outer sources X:mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)s ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YlV X s dir packet) ->Yc3 s bs tx buf arr msg owns X ->YX4 s bs tx sources ->Yll s bs bo buf(Yc9 sources) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->owns bs 80 ->owns tx 72 ->88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->Ye3 s bs arr ->Yb7 s tx ->Yhu s tx hp0 outer sources ->Yhf s hp0 sources X -> (forall r,List.In r sources ->w2n tx+72<=w2n(Yo r)) -> (forall r q,List.In r sources ->List.In q sources ->Yo r<>Yo q ->Yau(YV r)q) -> (forall bw,Yl s bs 32=panSem.Word bw ->YeB s bw) ->evaluate(Yh guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->Ye3 z bs arr/\Ycf(YEz bs arr)s z/\ exists y,follows_route Yex6(Yh guestFn_merge_tx_into_block)s Yuo y/\ evaluate(Yuo,y)=(Some(panSem.Return ret),z) /\(sources=nil ->Ypx y).
Proof.
intros M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run.
destruct(YVS s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X Reg Work Order Front Small Before Fit)as(origin&registry&reg&ks&ns&ord&half&parts1&records1&zones1&hpt&row&st&Name&Size& (Live&_) &Ht&_&_&_&_&_&SlotRow&ReadyRow&_&_&_&_&_&RetRow&_).
destruct(Peers hpt row st Ht RetRow Name Size Live)as(End&_&ReadApart&_).
destruct Reg as((hp&old&fresh&warm&H&A&Max&BL&_&_&_&_&Bs&Ts&Old&Fresh&_&Group&ND&Bounds) &top&parts&records&zones&os&fs&ix&Pt&_&Os&_&Gr&Strong&_).
assert(Eh:hpt=hp)by(unfold Yn in Ht,H;rewrite H in Ht;now injection Ht);subst hpt.
assert(Et:top=hp)by(unfold Yn in Pt,H;rewrite H in Pt;now injection Pt);subst top.
assert(Eo:os=old).
{ refine(YtW s hp hp bs _ os old Os Old _ _).
- intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))).
- intros r I;exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))). }
subst os.
assert(Rd:forall r,List.In r old ->YaB s hp r).
{ intros r I;exact(Strong r(in_or_app _ _ _(or_introl I))(or_introl I)). }
assert(Inc:forall b k,merge_records bs tx b k ->owns b k).
{ intros b k[(-> & ->)|(-> & ->)];assumption. }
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
assert(Sub:Ydn s hp(fun b k=>merge_records bs tx b k \/Yc9 sources b k)(old++fresh)).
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
assert(Low:forall b k,merge_records bs tx b k ->w2n b+k<=w2n tx+72).
{ intros b k[(-> & ->)|(-> & ->)];lia. }
destruct(YhV1 s hp(merge_records bs tx)bs tx arr old fresh sources H A Max Bs Ts Old Fresh Rd Sub U(fun b k O=>Bounds b k(Inc b k O))K L T(or_introl(conj eq_refl eq_refl))(or_intror(conj eq_refl eq_refl))Rows Fields Src Pair Low)as(others&Top&Cover).
destruct(YhV5 s hp _ bs tx arr old others hp0 outer sources Top D Cover Empty)as(bw&Seed).
destruct(YhV6 s z ret Run)as(y&Route&Tail).
destruct(YhVE initial s y hp _ bs tx arr old others _ bw _ M At Route(YhV7 s hp _ bs tx arr old others Top)Seed z ret Tail)as(EndRows&Words&Zero).
split;[exact EndRows|split;[intros b k a G C;exact(Words b k a(or_intror G)C)|]].
exists y;split;[exact Route|split;[exact Tail|]].
intros Nil;apply Zero;rewrite Nil;intros v(r&I&_);contradiction.
Qed.
End Qc6A.
Module Qc6B.
Import QKV.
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
Import Qa9 Qkk QuJ Qau Qbm Qaz Qaa QaT Qat QhN QJ Qef.
Import alignment.
Import Q2U QuJ.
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
Import QrA Qau QZ4 QZI QaNF Qok Qkb QNJ QpZ Qa0 Qa9 Qat Qbm QaT QaX QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import Qwm QdB QhN Qaz.
Import Qr3 Qc63 QuJ.
Import QJG Qb9j Qc64 Qtz Qdr.
Import Qc65 Qpl.
Import Qc5p QB8 QvS Qa9 Qc6A Qc4w Qya QuN Qb3 Qab QaD Qaa Qas QH9.
  Import QlC.
Theorem YhVG(initial b next en z t:state 64 HostMemory.HostMemory)ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources lo:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)en ->Yj en=Yj next ->evaluate(Yh guestFn_merge_tx_into_block,en)=(Some(panSem.Return ret),z) ->Yj t=Yj z -> (exists Z,Yj9 next bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Z/\ Yhf next hp0 sources Z/\Yhu next tx hp0 outer sources/\ Yc3 next bs tx buf arr msg owns Z/\YX4 next bs tx sources/\ Yll next bs bo buf(Yc9 sources)) ->YnK b bs bo arr tx buf lo next -> (forall a,YD tx 72 a ->memory next a=memory b a) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->Yb7 b tx -> (forall r,List.In r sources ->w2n tx+72<=w2n(Yo r)) -> (forall r q,List.In r sources ->List.In q sources ->Yo r<>Yo q ->Yau(YV r)q) -> (forall bw,Yl next bs 32=panSem.Word bw ->YeB next bw) ->Ye3 t bs arr/\Ycf(YEz bs arr)next t/\ exists y,follows_route Yex6(Yh guestFn_merge_tx_into_block)en Yuo y/\ evaluate(Yuo,y)=(Some(panSem.Return ret),z) /\(sources=nil ->Ypx y).
Proof.
intros owns M At E Run Exit(X&Loop&R&D&W&St&Peer) (_&Rows&_)Tx Order Front Low Before Fit K L T Fields Floor Pair Empty.
pose proof(YYZ next en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E Loop)as En.
pose proof(proj1(proj1 En))as(hp&os&fs&ws&_&_&_&_&TF&_&_&_&_&Ts&_).
assert(FieldsE:Yb7 en tx).
{ apply(Yic b en tx Fields).
intros spec I;pose proof(YDh spec I).
transitivity(Yl next tx(record_offset spec));[exact(f_equal(fun x=>Yl x tx(record_offset spec))E)|].
unfold Yl;apply Tx;unfold YD;rewrite Yq by(pose proof(w2n_lt fence);lia);lia. }
assert(OB:owns bs 80)by(left;left;left;left;split;reflexivity).
assert(OT:owns tx 72)by(left;left;right;split;reflexivity).
assert(EmptyEn:forall bw,Yl en bs 32=panSem.Word bw ->YeB en bw).
{ change(forall bw,Yl(Yj en)bs 32=panSem.Word bw ->YeB(Yj en)bw);now rewrite E. }
destruct(YhVF initial en z ret bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns hp0 outer sources X M At(proj1 En) (Yvh next en bs tx buf arr msg owns X E W) (YhUe next en bs tx sources E St)(YWN next en bs bo buf _ E Peer)Order Front Low Before Fit OB OT K L T(YqR next en bs _ E Rows)FieldsE(YME next en tx hp0 outer sources D(YER next next en tx E(YQ7 next tx))Ts) (YTC next en hp0 sources X E R)Floor Pair EmptyEn Run)as(Final&Words&Route).
split;[exact(YqR z t bs _ Exit Final)|split;[|exact Route]].
intros base len a G C.
exact(eq_trans(f_equal(fun x=>memory x a)Exit)(eq_trans(Words base len a G C)(f_equal(fun x=>memory x a)E))).
Qed.
End Qc6B.
Module Qc6C.
Import Qbq7 Qaa QlC Qbpk Qb7s Qboq Qev QU QF5 QnJ Qc4U Qlq Qc4T Qawn Qbw QvS QVC Qb7v.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QfO QaR QQ QG QY Qab QT Qaf QJ Qr5 Qb9 Qaz Qef Qba Qah.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qc4W Qb7k QaD QZ Qas Qb3 QU QbU QeN Qcv QfA Qaf SiteTracker Qaa QJ.
Import alignment.
Import Qc4X QzC Qht Qb6r Qboj QTG QauY Qev Qc1 Qan Qai QaU.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import Qc4Y Qc4Z.
Import panLang.
Import Qc4a Qf0 QzC QaT QbE.
Local Abbreviation scan_loop:=(While outer_guard YbX).
Import QBZ QKV Qat Qau Qae.
Import Qc4s Qc4t Qyq QCP QvS Qb6r QaR Qlq.
  Import Qboq QB8 QuN Qt5 Qah Qev Qai Qya.
Import list.
Import pan_commonProps.
Import Qaz Qan Qe2 QcF Qat Qau QfS Qae QBX QaD QaT Qa9 QU QY QQ QT Qaf QJ QZ QaQ QaR QiN QdO Qbm QbE Qas.
Import Base.
Import words alignment.
Import QT QU QiN QQ Qab QJ Qau Qae Qa9 Qayi QlC.
Import Qb3 QaD ProtectedGlobal Qaa.
Import QaQ QG Qb6r Qht QeN Qas QfO QvS QbpG QaU Qb7s Qyq QbpC QaR Qlq.
Import QH9 QuJ Qaz Qya QzC QuN Qtz Qr3.
Import Qc5o QB8 QMP Qbm QbE QcF Qat QZ.
  Lemma source_peers {F}(s:state 64 F)bs tx msg fence first bo buf dir(owns X:word 64->N->Prop):Y7 s bs tx msg fence first(fun b n=>owns b n \/X b n) ->YPR s dir buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx -> (forall p k,X p k ->w2n fence<=w2n p) ->Yll s bs bo buf X.
Proof.
intros(h&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Span Before Hi Above hp r ix Ptr(_& (_&Slot) &_&_&_&Ready&_)Name Width Live.
assert(h=hp)by(unfold Yn in H,Ptr;rewrite H in Ptr;now injection Ptr);subst h.
destruct(Ybv s bs _ os YaL Block ltac:(apply List.in_or_app;right;now left))as(xs&q&ys&Eq& (_&Field) &_).
assert(I:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;left;rewrite Eq;apply List.in_elt).
destruct(proj1 Gr q I)as(Rq&Apart).
change(Yl s bs 72=Word(Yo q))in Field.
assert(r=q)by(apply(Yba s hp hp r q Ready Rq);congruence);subst r.
split;[|split;[|split]].
- intros b m S;specialize(Above b m S);pose proof(Bounds b m(or_intror S));lia.
- intros b m S;specialize(Above b m S);unfold YU;lia.
- intros b m c k S P;exact(Apart b m c k(or_intror S)P).
- intros b m c k S P;specialize(Above b m S);pose proof(Span hp ix Ptr Name Live c k P);unfold YU;lia.
Qed.
  Import Qc5p Qc5s Qc40 Qc61 QVt Qc6B Qwv QzU Qlx QnJ QMz Qb7v QBX QdB Qyg Qwm QhN QlC Qaa.
Definition YhVH(en t:state 64 HostMemory.HostMemory)bs bo:= (forall off,16<=off/\off+8<=72 ->memory t(bo+n2w off)%w=memory en(bo+n2w off)%w) /\ forall a,w2n(YE bs)+52<=w2n a ->w2n a+8<=w2n bo ->memory t a=memory en a.
Lemma YhVI(en b final t:state 64 HostMemory.HostMemory)bs bo arr tx buf lo:Yj b=Yj en ->YnK b bs bo arr tx buf lo final ->Ycf(YEz bs arr)final t ->lo<=w2n bs ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bo+88<=w2n arr ->YhVH en t bs bo.
Proof.
intros Frame(_&_&Gap&Out)Merge Low Key BO Above.
assert(Keep:forall a,w2n(YE bs)<=w2n a ->w2n a+8<=w2n arr+128 ->memory t a=memory final a).
{ intros a L U;apply(Merge _ _ a(conj eq_refl eq_refl));unfold YD,Yds;lia. }
split.
- intros off FitOff;assert(Fit:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yq by(pose proof(w2n_lt arr);lia);lia).
rewrite Keep by lia;rewrite(Out off FitOff);exact(f_equal(fun x=>memory x(bo+n2w off)%w)Frame).
- intros a L U;rewrite Keep by lia;rewrite(Gap a ltac:(unfold YD;lia)ltac:(lia)L).
exact(f_equal(fun x=>memory x a)Frame).
Qed.
Theorem YhVJ input ctxt s0 k out(sys en t tailfin:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib livefloor kbuf address(wanted:word 64->Prop):let seed:=YSQ en dir buf packet in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YNV u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Yc3 u bs tx buf arr msg owns X in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out YaY en ->w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 -> (forall a,wanted a ->104<=w2n a/\w2n a+8<=floor) -> (forall a,wanted a ->(88<=w2n a/\w2n a+8<=w2n bs) \/Yf6 pl bo a) ->sourceBase<=w2n msg ->Tables en ->FLOOKUP(globals en)Ybm=Some(ValWord buf) ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA en msg -> (forall a,wanted a ->Yew owns lo bs arr buf a) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->Yjp en bs tx buf arr ->Ye3 en bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaY en ->FLOOKUP(globals sys)Ybm=Some(ValWord buf) ->w2n bs+80<=w2n(YE bs) ->w2n bo+72<=floor ->let P:=fun t=>Yks t bs pl rows n bo arr tx livefloor log kbuf address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)in((exists h0 o,Yn tailfin h0/\Yhu tailfin tx h0 o nil) \/P tailfin \/exists ep fin,mapped ep/\P ep/\evaluate(YoO,ep)=(None,fin) /\Yj tailfin=Yj fin) ->let bytes:=w2n stop-w2n packet in Y7 tailfin bs tx msg fence first owns ->96<=bytes ->w2n msg+176<=w2n packet ->memaddrs en=memaddrs tailfin ->be en=be tailfin -> (forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory en a=memory tailfin a) -> (forall k,List.In k Ysi ->FLOOKUP(globals en)k=FLOOKUP(globals tailfin)k) ->YFP en bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->Yl en dir 24=Word(n2w 0) ->YbF tailfin msg ->Yb7 tailfin tx ->YvI tailfin bs ->evaluate(YaY,en)=(None,t) ->exists b final hp0 outer sources,reached YaY en Ybb b/\ evaluate(Ybb,b)=(None,final) /\Yj b=Yj en/\ Yhu b tx hp0 outer sources/\ ((exists h0 o,Yn tailfin h0/\Yhu tailfin tx h0 o nil) ->sources=nil) /\ ( ((exists v,YgF sources v) ->wanted(pl+n2w 48)%w/\ Yh2t b bs pl tx msg fence first seed/\ forall mid,reached Ybb b Ybf mid ->let Loop:=fun X u=>Yj9 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Done:=fun u=>((exists X,Loop X u/\Yc3 u bs tx buf arr msg owns X/\Yhf u hp0 sources X/\Yll u bs bo buf(Yc9 sources) /\Yjp u bs tx buf arr) /\YbA u msg) /\Ymf b u tx wanted/\YjN mid u tx in(forall s X,reached Ybf mid(Yh guestFn_idx_start_storage)s ->Done s ->YlA s msg ->Loop X s ->Yc3 s bs tx buf arr msg owns X ->Yh2I mid s bs pl msg X ->FLOOKUP(globals s)Ybm=Some(ValWord buf) -> (forall addr,Ya s(strlit "addr")addr ->Ynr s tx addr) ->YP5 start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X(YuN s sources) /\ forall t v,evaluate(Yh guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->Yh2I mid t bs pl msg(Ygb s t X))) ->Ye3 t bs arr/\YhVH en t bs bo/\YnK b bs bo arr tx buf lo final/\Ymf b final tx wanted/\ ((forall a,Yf6 pl bo a ->wanted a) -> (forall y,sources<>nil ->reached YaY en YTb y ->YhSt y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop) ->YOQ bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)t/\ (forall a,Yf6 pl bo a ->memory t a=memory en a))).
Proof.
intros seed owns Reg Tables D start Base Root Sys KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg(X&Ext&RegE&Work)KB Nib lo L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor SysR SiteS BufKey BsKey BoFloor Live Ret bytes Rt Len Packet Dom Byte Keep Keys Cat Zero Warm Fields0 Em0 Run.
destruct(YhUi tailfin en bs tx msg fence first owns packet bytes Rt(or_intror(conj eq_refl eq_refl))Len Packet Keep Fields0 Em0)as(Fields&Em).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root Sys)as At.
destruct(YXM en t(YN _ _(proj1 M)_ _ At)Run)as(b&final&x&z&rv&Build&BRun&Frame&Merge&Ex&Eval&Exit&Time).
destruct(YhUv tailfin en b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first livefloor kbuf address Ret Rt Len Packet Hi Dom Byte Keep Keys Cat Zero Warm Frame)as(hp0&outer&sources&HeapB&WarmB&FitB&Nil&Floor&Pair&Dir&Rows&Inside&Seed).
exists b,final,hp0,outer,sources;split;[exact Build|split;[exact BRun|split;[exact Frame|split;[exact Dir|split;[exact Nil|]]]]].
intros Sites.
pose proof(YaP _ _ _ _ Build)as Ct;rewrite Run,BRun in Ct;cbn[snd]in Ct.
assert(Init:Tables b).
{ exists X;split;[exact Ext|split;[exact(Yf02 en b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Frame RegE)|exact(Yvh en b bs tx buf arr msg owns X Frame Work)]]. }
assert(G:globals b=globals en)by exact(f_equal(@globals 64 HostMemory.HostMemory)Frame).
destruct(YhUw input ctxt s0 k out sys en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed hp0 outer sources(w2n hp0-w2n fence)D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init ltac:(now rewrite G)ltac:(now rewrite G)L F I Before Hi Align(YmU en b msg Frame Stable)Words U P(N.le_trans _ _ _ Cut Ct) (YKS en b bs tx buf arr Frame Cb)(YqR en b bs _ Frame Rb)BoArr88 ArrBuf ArrFloor SysR SiteS BufKey BsKey BoFloor(YhSE en b bs Frame Em)Dir Rows Inside WarmB FitB Seed(Yh2x en b bs pl rows n bo arr tx log buf cell dir floor fence Frame Cat)ltac:(intros q Q;unfold Yn in Q,HeapB;rewrite HeapB in Q;injection Q as<-;lia)Sites BRun)as(Post&Carry&Tx&Obs).
assert(Empty:YvI final bs).
{ destruct Post as(Z&_&_&_&_&St&_);exact(YhUa final bs tx sources St). }
assert(FB:Yb7 b tx).
{ change(Yb7(Yj b)tx);now rewrite Frame. }
unfold lo in L;change(w2n YG)with 2701132496 in L.
destruct(YhVG start b final x z t rv bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources lo M(reached_trans _ _ _ _ _ _ At Merge)Ex Eval Exit Post Carry Tx ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)BOend ltac:(lia)ltac:(lia)ltac:(lia)FB Floor Pair Empty)as(Result&Gap&y&Route&Tail&ZeroTail).
split;[exact Result|split;[exact(YhVI en b final t bs bo arr tx buf lo Frame Carry Gap L BsKey BO BoArr88)|split;[exact Carry|split;[exact Obs|]]]].
intros All Pairs.
destruct Post as(Z&Loop&_).
pose proof(YZg final _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(YdV final _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Loop)))as CatalogEnd.
assert(Side:Ypx y \/YhSt y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop).
{ destruct(classic(sources=nil))as[NilS|Used];[left;exact(ZeroTail NilS)|right].
exact(Pairs y Used(reached_trans _ _ _ _ _ _ Merge(YdD _ _ _ _ _ Route))). }
destruct(YhSv start x y z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop rv M(reached_trans _ _ _ _ _ _ At Merge)Route Tail Packet(Y7J final x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ex CatalogEnd)Side)as(End&Rest).
split;[exact(Y7J z t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit End)|].
intros a W;change(memory(Yj t)a=memory(Yj en)a);rewrite Exit,<-Frame.
exact(eq_trans(Rest a W)(eq_trans(f_equal(fun st=>memory st a)Ex)(proj2 Obs a(All a W)))).
Qed.
End Qc6C.
Module Qc6D.
Import Qan QeR.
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
Import Qau Qae Qaa Qat QG QQ QJ QU.
Open Scope N_scope.
Import QaR QLc Qbi QbE Qbm.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Qan Qat Qbi Qau Qae Qa9 QU QQ QJ Qbh QaR Qbm QbE Qdq.
Import Base.
Import words alignment.
Import QU Qaa QQ QJ Qau Qae Qbh Qbi Qbm QbE Qdq Qa9 QaR.
Import QLc QeR Qbpq QuJ QqA Qc39 QaCw Qex Qai.
  Theorem YhVK {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first(owns:word 64->N->Prop):Y7 s bs tx msg fence first owns ->YAv s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->w2n msg+176<=w2n packet ->owns packet bytes ->memaddrs t=memaddrs s ->be t=be s -> (forall h,Yn s h ->forall a,w2n a+8<=w2n h ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->Ye3 s bs arr ->Ye3 t bs arr.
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
Import Parameters.
Import QG.
Theorem YhVL {F}(start s t:state 64 F)lower rv bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first(owns:word 64->N->Prop):w2n YG<=w2n bs ->mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yn5 s ->Ya s(strlit "out")packet ->evaluate(Yn5,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Y7 s bs tx msg fence first owns ->YAv s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->owns packet(w2n stop-w2n packet) ->Ye3 s bs arr ->Ye3 t bs arr.
Proof.
intros Sponge M Base U P Site Out Done Cut Tables Catalog Msg Ext Own R.
pose proof Tables as(hp&os&fs&ws&H&Al&Max&BH&TH&Fence&MH&First&_&_&_&_&_&_&_&Bounds).
pose proof(proj2(proj2(Bounds packet _ Own)))as RoomEnd.
assert(Valid:Yt2 hp).
{ unfold Yt2;change(w2n hp<=scratchStart)in Max;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Max Al)]. }
destruct(YhQO start s t lower packet hp rv M Base U P Site Out H Valid Done Cut)as(top&Top&AlTop&Span&Dom&Byte&Names&Write).
refine(YhVK s t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns Tables Catalog Msg Own Dom Byte _ R).
intros h Ptr a Small Away.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
apply Write;[exact Small|intros ->;rewrite Yq in Away by(pose proof(w2n_lt hp);lia);lia].
Qed.
End Qc6D.
Module QKn.
Import Qan Qaz.
Import finite_map.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QaD Qas Qb3 Qb8 QaH QU QbU Qab QaU Qai Qah QY QG QQ QN QT Qaf QJ Qt5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qcb Qaw.
Import finite_map.
Import QaCw QfA QaY Qc35 QawB Qc3D Qawk Q4Z QaG QZ Qc3E Qc6C QuJ Qc6D Qawn Q4c.
  Definition YNZ {F}(sys fin:state 64 F)rv bs pl rows n bo arr cell:Prop:=exists before mark last packet tx log buf directory floor msg fence tab(stop:word 64),reached body sys Yec before/\Ya before(strlit "out")packet/\ evaluate(YaY,before)=(None,mark) /\ evaluate(Yn5,mark)=(Some(panSem.Return rv),last) /\Yj fin=Yj last/\ system_builder_geometry sys bs tx arr buf floor/\ FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ w2n arr+128<=w2n packet/\w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop/\ Ye3 mark bs arr/\ ((forall off,16<=off/\off+8<=72 ->memory mark(bo+n2w off)%w=memory before(bo+n2w off)%w) /\ forall a,w2n(YE bs)+52<=w2n a ->w2n a+8<=w2n bo ->memory mark a=memory before a) /\ (forall a,Yf6 pl bo a ->memory mark a=memory before a) /\ let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence tab)packet stop in YOQ bs pl rows n bo arr tx log buf cell directory msg fence tab floor owns packet(w2n stop-w2n packet)mark.
Theorem YhVM input ctxt s0 k b sys fin rv lower bs pl rows n bo arr cell:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM b ->Ya b(strlit "pl")pl ->reached QG.entry_call start body sys ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n cell+8<=w2n bs -> (forall s t child,reached body sys prepared s ->YF s child ->evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->forall a,Yf6 pl bo a ->memory t a=memory s a) ->YNZ sys fin rv bs pl rows n bo arr cell ->YbR sys bo arr pl rows n bs cell ->YbR fin bo arr pl rows n bs cell/\Yl fin bo 64=Yl sys bo 64/\ Ye3 fin bs arr/\ forall u v,reached body sys Yec u ->evaluate(YaY,u)=(None,v) ->YhVH u v bs bo.
Proof.
intros D start Beacon Local Root Run Cut U P Cell Words Merge C.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YOn start sys body(proj1 M)eq_refl eq_refl Root)as(out&Out&Site).
destruct Merge as(before&mark&last&packet&tx&log&buf&directory&floor&msg&fence&tab&stop&At&Packet&Inc&Mark&RetFrame&Geo&J&Early&Room&Ext&Rows&Output&Keep&Gr&Safe).
assert(Visit:reached body sys Yn5 mark)by(eapply reached_child;[exact At|rewrite system_incorporate_shape;apply seq_right_run;exact Inc]).
assert(OutM:Ya mark(strlit "out")packet)by(unfold Ya;rewrite(Yil _ _ _ _ Inc);exact Packet).
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,Mark in Time;cbn[snd]in Time.
assert(Sponge:w2n YG<=w2n bs).
{ pose proof C as((BG&_) & (old0&h0&key0&j0&owner0&tab0&_&_&_&_&_&_&_&_&_&B0&_&Sp&_) &_).
rewrite BG in B0;injection B0 as<-;exact Sp. }
pose proof(YhVL start mark last lower rv bs pl rows n bo arr tx log buf cell directory floor packet stop msg fence tab _ Sponge M(Yaa _ _ _ D)U P(reached_trans _ _ _ _ _ _ Root Visit)OutM Mark ltac:(lia)Gr Safe Room Ext(or_intror(conj eq_refl eq_refl))Rows)as LastRows.
assert(Block:w2n bs<=w2n packet).
{ destruct Gr as(h&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&_);lia. }
pose proof(YeG6 input ctxt s0 k b out sys lower bs pl rows n bo arr cell D Beacon Local Out Site ltac:(rewrite Run;exact Cut)C Cell U P Words)as ProcessCells.
pose proof(YhQF input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv before D Beacon Local Out Site U P Cut Run C Cell At(YeFK input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv(Yf6 pl bo)D Out Site U P Cut Run C Cell ProcessCells))as Earlier.
pose proof C as(Payload& (old&Journal) &_);pose proof(proj1 Payload)as Bs.
destruct(YhQT sys mark bs pl rows n bo arr tx buf floor old msg fence tab _(YN _ _(proj1 M)_ _ Root)Visit Geo Gr Payload Journal(fun a F=>eq_trans(Keep a F)(Earlier a F)))as(Inputs&Fields).
pose proof(YhQS input ctxt s0 k sys fin mark last rv packet bs pl rows n bo arr tx log buf cell directory floor old old msg fence tab stop lower D U P Cut Root Run Visit Mark RetFrame Geo Journal Bs J OutM Early ltac:(lia)Inputs Fields Room Ext Gr Safe)as Fin.
destruct Fin as(Cf&Count);split;[exact Cf|split].
- destruct Journal as(h&key&j&hdr&t0&_&_&_&_&_&_&_&_& (_&_&_&Read) &_).
destruct(Read 64 old(or_intror(or_introl eq_refl)))as(_&_&V);rewrite Count;exact(eq_sym V).
- split;[exact(YqR last fin bs _ RetFrame LastRows)|].
intros u v Ru RunU.
assert(u=before)by exact(YCf sys u before(YN _ _(proj1 M)_ _ Root)Ru At).
subst u;rewrite Inc in RunU;injection RunU as<-;exact Output.
Qed.
End QKn.
Module Qc6E.
Import Qap Qaa QdX.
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
Open Scope N_scope.
Import QZ QU QJ QQ QbQ QbP.
Local Opaque evaluate.
Import QaH Qaf QG.
Import SourceSemantics.
Import Qah Qac.
Import asm.
Import panLang.
Import Parameters.
Import Qaw.
Import SourceSemantics Parameters.
Import QaG Qai QBz QzZ QS8 QaYl QfF Qqk Qco QjY Qlr QZV QfB QbER QwM QbCI QaS QOd.
Definition YhVN(ev rec a:word 64):= (exists i,List.In i[8;16;88;136;232] /\a=(ev+n2w i)%w) \/ (w2n rec+104<=w2n a/\w2n a<w2n ev).
Definition YhVO {F}(s:state 64 F)ev rec:=YcG s ev rec/\(exists l,Yl s ev 88=panSem.Word l/\YEY s ev rec l/\Yl s l 16=panSem.Word(n2w 4)) /\ (forall a,YeP s ev a ->YhVN ev rec a) /\ forall l data,Yl s ev 88=panSem.Word l ->Yl s l 0=panSem.Word data ->w2n rec+104<=w2n data.
Lemma YhVP {F}(s t:state 64 F)ev rec:YhVO s ev rec ->memaddrs t=memaddrs s -> (forall low,YaJ low(globals s) ->YaJ low(globals t)) -> (forall a,YhVN ev rec a ->memory t a=memory s a) ->YhVO t ev rec.
Proof.
intros(Pk& (l&Slot&Pl&Cap) &Loc&Data)Dom Heap Keep.
assert(W:forall a,YeP s ev a ->memory t a=memory s a)by(intros a A;exact(Keep a(Loc a A))).
assert(E:forall i,List.In i[8;16;88;136;232] ->Yl t ev i=Yl s ev i)by(intros i I;apply Keep;left;exists i;auto).
split;[exact(YoF s t ev rec Pk Dom Heap W)|split].
- exists l;rewrite E by(cbn;auto);split;[exact Slot|split].
2:{ unfold Yl;rewrite W;[exact Cap|right;exists l;split;[exact Slot|exists 16;cbn;auto]]. }
intros b c B C;rewrite E in B,C by(cbn;auto 7);exact(Pl b c B C).
- split;[intros a A;exact(Loc a(YfHB s t ev rec a Pk W A))|].
intros header data Name Start;rewrite E in Name by(cbn;auto).
apply(Data header data Name).
unfold Yl in Start;rewrite W in Start;[exact Start|].
right;exists header;split;[exact Name|exists 0;cbn;auto].
Qed.
Theorem YhVQ input ctxt s0 k lower s ev rec0:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start preparation s ->lower<=clock s ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec0) ->YhVO s ev rec0.
Proof.
intros D start U P Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as B.
destruct(Yd7y start s(proj1 M)Site)as(op&z&msg&ret&Open&Arg&K&Msg&Run&End&Clock).
destruct(Ycva start s lower M B U P Site Time)as(m&W&Ext);unfold Ya in W,Msg;rewrite Msg in W;injection W as<-.
pose proof(YY6 op z ret Run)as Tick;pose proof(Y8d start op(lower+1)M B U P Open ltac:(lia))as Arena.
pose proof(Ye8 input ctxt s0 k QG.entry_call Yf3 op(strlit "cur_cont")D Open ltac:(cbn;auto))as Cur.
destruct(Ye8 input ctxt s0 k QG.entry_call Yf3 op(strlit "ev")D Open ltac:(cbn;auto))as(parent&Ev).
pose proof Arena as(hp&fp&sp& (_&Fp&Sp) &_&_&Floor&Order&Top&_&Af&As_).
assert(A:YbQu op)by(exists fp,sp;auto 7).
destruct(YbQv op z ret(YN _ _(proj1 M)_ _ Open)A Run)as(c&Ret&Fr).
pose proof(path_mapped _ _ _ _ M Open)as Mo.
pose proof(Ye8 input ctxt s0 k _ _ op(strlit "evm_empty")D Open ltac:(cbn;auto))as Em.
pose proof(Ye8 input ctxt s0 k _ _ s(strlit "evm_empty")D Site ltac:(cbn;auto))as Es.
assert(Room:w2n msg+176<=dimword 64)by(change scratchStart with 2952790016 in Ext;change(dimword 64)with 18446744073709551616;lia).
assert(Sep:w2n msg+176<=w2n fp \/w2n sp<=w2n msg)by lia.
pose proof(YH7 op z parent msg fp sp _ ret Mo Ev Arg Fp Sp Order Sep Room(Ybx op msg 120)Run)as Len.
pose proof(YIz op z _ Mo Arena Run Logic.I)as Az.
destruct(YV4 op z parent(n2w 0)msg fp sp _ ret Mo Em Ev Cur K Arg Fp Sp Order Sep Room(Ybx op msg 120)Len Run Az)as(ch&rec&Ret' &Ac&C&Low&Gap&Stack&_);rewrite Ret in Ret';injection Ret' as<-.
intros E R.
unfold YF in E,Ac;rewrite(f_equal(@globals _ _)End:globals s=globals z),Ac in E;injection E as<-.
rewrite(f_equal(@globals _ _)End:globals s=globals z),C in R;injection R as<-.
assert(Ez:empty_word z)by(unfold empty_word in*;rewrite<-(f_equal(@globals _ _)End:globals s=globals z);exact Es).
destruct(Yf94 input ctxt s0 k op z(n2w 0)msg ret D Open K Arg Run Az Ez)as(child&r&Ret0&Cr&_&Full).
rewrite Ret in Ret0;injection Ret0 as<-;rewrite C in Cr;injection Cr as<-.
destruct(YfRp input ctxt s0 k op z(n2w 0)msg ret D Open K Arg Run Az Ez)as(child&r&Ret0&Cr&Where).
rewrite Ret in Ret0;injection Ret0 as<-;rewrite C in Cr;injection Cr as<-.
destruct(Yf9Q op z parent(n2w 0)msg ret Mo Em Ev Cur K Arg Run)as(child&r&l&Ret0&Cr&L88&Pl).
rewrite Ret in Ret0;injection Ret0 as<-;rewrite C in Cr;injection Cr as<-.
destruct(YcOC op z parent(n2w 0)msg ret Mo Ev Cur K Arg Run)as(c1&r1&Rc1&_&_&_&_& (l1&d1&_&_&_&Slot1&_&_&Cap1) &_).
rewrite Ret in Rc1;injection Rc1 as<-;rewrite L88 in Slot1;injection Slot1 as<-.
apply(YhVP z s c rec).
- split;[apply Full;destruct Fr as(_&Roof&_);lia|split;[exists l;auto|]].
split.
2:{ destruct(YcOC op z parent(n2w 0)msg ret Mo Ev Cur K Arg Run)as(c0&r0&Rc&_&Rr&_&_&_&Data).
rewrite Ret in Rc;injection Rc as<-;rewrite C in Rr;injection Rr as<-;exact Data. }
intros a A';destruct(Where a A')as[->|[->|W]];[left;exists 88;cbn;auto|left;exists 136;cbn;auto 7|now right].
- exact(f_equal(@memaddrs 64 _)End).
- rewrite(f_equal(@globals _ _)End:globals s=globals z);auto.
- intros;rewrite(f_equal(@memory _ _)End:memory s=memory z);reflexivity.
Qed.
Import Qme Qce QbH Qe3 Qfd Qav Qdg Qay Qao.
Local Example prepare_heap_checks:check_marks[]Ya4=true/\Yg8 Ya4=true/\ excludes_site Ynb Yno Ya4=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YhVR {F}(s t:state 64 F):mapped s ->evaluate(preparation,s)=(None,t) ->forall low,YaJ low(globals s) ->YaJ low(globals t).
Proof.
intros M Run low L.
destruct(Qay.Yaz YA preparation s)as(cost&Work).
destruct(YDx s t cost(proj1 M)Run Work)as[(Same&_)|(en&z&value&i&Ce&In&Call&W&Out&Cost&Dom&Visit)].
- now rewrite(f_equal snd Same:globals t=globals s).
- rewrite(f_equal snd Out:globals t=globals z).
destruct prepare_heap_checks as(Marks&Pure&No).
rewrite<-(f_equal snd In:globals en=globals s)in L.
exact(YGM Ya4 en z low _ Ce Marks Pure No L Call I).
Qed.
Lemma YhVS ev rec a:YH ev ->w2n rec+104<=w2n ev ->YhVN ev rec a ->Yfq ev rec a/\a<>(rec+n2w 24)%w/\scratchStart<=w2n ev.
Proof.
intros(Low&Roof&_)Gap W;change scratchEnd with 2965299200 in Roof.
assert(O:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(G:w2n rec+104<=w2n a).
{ destruct W as[(i&I& ->)|A];[rewrite O by(cbn in I;intuition lia)|];lia. }
split;[split|split;[|exact Low]].
- intros i I E;apply(f_equal w2n)in E;rewrite O in E by(cbn in I;intuition lia).
destruct W as[(j&J&Eq)|A];[rewrite Eq,O in E by(cbn in J;intuition lia);cbn in I,J;intuition lia|lia].
- intro E;rewrite E in G;rewrite Yq in G by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro E;rewrite E in G;rewrite Yq in G by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qc6E.
Module Qc6F.
Import QDF Qby QaD QaH QaU Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY QgW QaX QG Qae.
Import SourceSemantics.
Import Qac Qah QaT QaL Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ Qaa Qac QhI Qan QbY Qab Qat QfS Qa9.
Import alignment.
Import QbX QtT Qof QfF Qgk Qbr Qm6 QBU QyW Qch Qln Qba QFz Qij Qa4 Qac QaG.
Definition dispatch_startup_fields {F}(s t:state 64 F)child msg:=Yl t child 112=Word msg/\Yl t msg 136=Word(n2w 0) /\(Yl t msg 168=Word(n2w 1) \/Yl t msg 104=Yl s msg 24).
Import Qais Qait Qes QcS ProtectedGlobal.
Import QYM Qawe.
Theorem YhVT input ctxt s0 k sys s t post lower child msg te bs pl rows n bo arr tx log builder fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaA s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->opened_child_layout s child ->Yl s child 112=Word msg ->YhR s msg te ->YgJ s msg bs ->Ydg s bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->YdH s child msg ->evaluate(YaA,s)=(Some(panSem.Return(ValWord child)),t) ->Yhs s child ->reached(Yh guestFn_process_unchecked_system_transaction)sys prepared post ->YF post child/\Yhs post child.
Proof.
intros D start Sys Child U P Time Layout Link Empty Inputs Group Order Floor Handle Run Stack AtPost.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Child)as Root;pose proof(path_mapped _ _ _ _ M0 Root)as M.
assert(Success:evaluate(preparation,s)=(None,post)).
{ apply(YeG1 sys s post(YN _ _(proj1 M0)_ _ Sys));[eapply reached_child;[eapply reached_child;[exact Child|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]|exact AtPost]. }
assert(Placed:forall finish,YD1 false s finish t(ValWord child) ->YF finish child ->Yhs finish child ->YF post child/\Yhs post child).
{ intros finish(z&Site&Eq&Tail)Ac S. assert(z=post)by(exact(YdZw sys z post(YN _ _(proj1 M0)_ _ Sys)(reached_trans _ _ _ _ _ _ Child Site)AtPost));subst z.
split;[unfold YF;rewrite(f_equal snd Eq:globals post=globals finish);exact Ac|exact(Yd9E finish post child Eq S)]. }
destruct(Yd8G s t(ValWord child)(proj1 M)Run)as[Skip|(raised&depth&finish&rv&Prep&Visit&Eq&PrepRun&Exit&Cause)].
{ exact(Placed s Skip(proj1(proj2 Layout))Stack). }
assert(Normal:raised=false)by(destruct raised;[pose proof(Cause eq_refl);congruence|reflexivity]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Prep Visit))as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem;pose proof(f_equal snd Eq:globals depth=globals s)as Gl.
assert(L:opened_child_layout depth child)by(destruct Layout as(Fr&B&rec&G&E);split;[exact Fr|rewrite Gl;split;[exact B|exists rec;auto]]).
assert(K:Yl depth child 112=Word msg)by(unfold Yl;rewrite Mem;exact Link).
assert(Env:YhR depth msg te)by(unfold YhR,Yl in*;now rewrite Mem).
assert(Args:YgJ depth msg bs)by(unfold YgJ,Yl in*;now rewrite Mem).
pose proof Group as(hp&old&fresh&warm&H&Al&Hi&_).
assert(Fr:table_heap_frame s depth hp hp).
{ constructor;try assumption;try lia;try now rewrite Gl.
- unfold Yn;rewrite Gl;exact H.
- now rewrite(proj2 Md),(proj2 M).
- pose proof(reached_trans _ _ _ _ _ _ Prep Visit)as Route;clear -Route;induction Route;[reflexivity|];rewrite<-IHRoute;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
- intros;now rewrite Mem. }
pose proof(YEs s depth bs pl rows n bo arr tx log builder msg fence first hp hp Group Fr)as GD.
pose proof L as(Rec&Ev&_);pose proof Env as(Sized&_&Te&Zero).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(Ycr depth child 112 Md Rec);[lia|reflexivity]).
destruct(YSN raised depth finish child msg te rv(proj1 Md)Ev Dom K Te Zero PrepRun)as(dispatch&ended&val&At&Frame&Eval&End).
pose proof(path_mapped _ _ _ _ Md At)as Me.
assert(LinkE:Yan dispatch child 112 msg)by(change(Yan(Yj dispatch)child 112 msg);rewrite Frame;exact(conj Dom K)).
assert(InputsE:YgJ dispatch msg bs)by(change(YgJ(Yj dispatch)msg bs);now rewrite Frame).
assert(Ge:Ydg dispatch bs pl rows n bo arr tx log builder msg fence first)by(change(Ydg(Yj dispatch)bs pl rows n bo arr tx log builder msg fence first);now rewrite Frame).
assert(HandleE:YdH dispatch child msg).
{ change(YdH(Yj dispatch)child msg);rewrite Frame;change(YdH depth child msg);unfold YdH,Yl in*;now rewrite Mem,Gl. }
assert(Cells:Yer child)by(apply YlU;rewrite<-(proj2 Me);apply(Ycr dispatch child _ Me Rec);[lia|reflexivity|lia|reflexivity]).
assert(U':YC QG.entry_call start(lower+1))by(intros p a f args b ls sh Pair R Here Enter Cut Aren;exact(U p a f args b ls sh Pair R Here Enter ltac:(lia)Aren)).
assert(P':YB QG.entry_call start(lower+1))by(intros tag a sp fp R Cut;exact(P tag a sp fp R ltac:(lia))).
pose proof(YaP _ _ _ _ Child)as EndTime;rewrite Run in EndTime;cbn[snd]in EndTime;pose proof(evaluate_clock _ _ _ _ Run)as T.
assert(Ord:YgY dispatch(child+n2w 168)%w)by(apply(YvO start s depth dispatch lower child _ M0(Yaa _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At);rewrite Yq by(pose proof(proj1 Cells);lia);lia).
subst raised;apply(Placed finish Exit).
{ unfold YF;rewrite(YbU _ _(@Yoh _ _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)PrepRun);exact Ev. }
assert(Words:forall j,List.In j[8;16;232] ->Yl finish child j=Yl s child j).
{ intros j Member;assert(O:YgY dispatch(child+n2w j)%w).
{ apply(YvO start s depth dispatch lower child _ M0(Yaa _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At).
assert(j<=232)by(destruct Member as[<-|[<-|[<-|[]]]];lia);rewrite Yq by(pose proof(proj1 Cells);lia);lia. }
pose proof(Yda2 input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first j D Sys(reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At)))U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor Ord Member O Eval)as Held.
change(Yl(Yj finish)child j=Yl s child j);rewrite End;change(Yl ended child j=Yl s child j);rewrite Held.
change(Yl(Yj dispatch)child j=Yl s child j);rewrite Frame;change(Yl depth child j=Yl s child j);unfold Yl;now rewrite Mem. }
destruct Stack as(base&h&cap&fp&sp&Ptr&Ht&Cap&Size&Limit&Low&Fits&Sp&Fp&Floor0&Ordered&Upper).
assert(O:YeK(w2n child)(globals depth))by(exists fp,sp;rewrite Gl;auto).
destruct(Yda3 depth finish rv _(proj1 Md)O PrepRun)as(f&p&Fz&Sz&Both).
pose proof(YbU _ _(@Yoh _ _)_ depth_keeps_frame_floor depth finish _(proj1 Md)PrepRun)as Keep.
rewrite Gl,Fp in Keep;rewrite Keep in Fz;injection Fz as<-.
exists base,h,cap,fp,p;rewrite !Words by(cbn;auto);repeat first[assumption|split|lia].
Qed.
End Qc6F.
Module Qc6G.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qavg Qavk Qcb Qas Qgk QfF QaH Qb9 Qai Qab QaU Qah QN QT QJ QQ QG Qac QY Qaw2 QaG QaD Qb3 Q6W QpM Qt5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Import Qc6F QNY QboR Qes.
Theorem YhVU input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv post frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys prepared post ->YF post frame ->Yhs post frame.
Proof.
intros D start Out Site U P Cut Run S CellFit Post Ev.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
destruct(YeEa input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as(process&mid&child&msg&te&wrapper&returned&before&last&packet&tx&log&buf&directory&floor&fence&first&JournalName&WSite&Wrap&PSite&Process&Before&Remain&WrapperFrame&Exit&Cl&Time&Result&Name&Empty&Order&Front&Floor&ArrBuf&Align&BufFit&G&Warm&Inputs&C&First&Builder& (target&Target&TargetWord&TargetRead) &stop&Reservation&Results).
set(owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len H;now left).
pose proof(reached_trans _ _ _ _ _ _ WSite PSite)as Body.
assert(At:reached Yaq out Ycq process)by(exact(reached_trans _ _ _ _ _ _ Site Body)).
assert(Un:YC QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S0 A E B Arenas;exact(U p x f args b ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YB QG.entry_call start(lower+1))by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(YeEi input ctxt s0 k lower process mid child msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence)owns D Un Pn Cover(reached_trans _ _ _ _ _ _ Out At)Name Empty Reservation Inputs C Process Time)as(after&tailfin&TailAt&Tail&MidFrame&_&Child&Msg&Layout&_&Link&Env&Handle&Recipient&Ga&Wa&Ca&FirstChild&MessageFields&BeforeBlock).
pose proof(reached_trans _ _ _ _ _ _ At TailAt)as After.
pose proof(path_mapped _ _ _ _ Mo After)as Ma.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as System.
pose proof(reached_trans _ _ _ _ _ _ Body TailAt)as ChildSite.
assert(Prep:reached QG.entry_call start preparation after)by(exact(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Out After)(YrU after))).
assert(TimeA:lower<=clock after)by(pose proof(YaP _ _ _ _ TailAt)as Bt;rewrite Process,Tail in Bt;cbn[snd]in Bt;pose proof(evaluate_clock _ _ _ _ Tail);lia).
destruct(Ydfi input ctxt s0 k lower after D Un Pn Prep TimeA)as(c&rec&_&_&_&A&_&_&Stack).
pose proof(proj1(proj2 Layout))as Actual;unfold YF in A,Actual;rewrite Actual in A;injection A as<-.
assert(Active:Ydg after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by(exact(YC8 after bs tx msg fence first _ _ Cover Wa)).
destruct(YhVT input ctxt s0 k sys after tailfin post lower child msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first D System ChildSite U P ltac:(rewrite Run;exact Cut)Layout Link Env Recipient Active Order Front Handle Tail Stack Post)as(V&Placed).
unfold YF in Ev,V;rewrite Ev in V;injection V as<-;exact Placed.
Qed.
End Qc6G.
Module Qc6H.
Import QR2 QaD QaU Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf.
Open Scope N_scope.
Import Parameters.
Import QG QQ Qaj QY Qae Qad.
Import SourceSemantics.
Import Qac Qah QaL.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ Qan Qar Qab Qau.
Import alignment.
Import QW5 Qba Qb3 Qig Qbr Qm6 QacU QacX Qaca Qch Qap Q2D QMR Qacr Qln Qacw Qacx Q2i Qaiq.
Theorem YhVV input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN en ->reached YaN en Yf1 gate ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yer child ->YH child ->Yl en child 112=Word msg ->Ydg gate bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->List.In j[8;16;88;136;232] ->YgY en(child+n2w j)%w ->YdH gate child msg ->evaluate(Yf1,gate)=(Some(panSem.Return rv),ended) -> (Yl ended msg 136=Yl gate msg 136/\Yl ended child j=Yl gate child j).
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor J Ord Handle Run.
assert(Safe:Y0W j/\ j<>64/\ j<>184)by(destruct J as[<-|[<-|[<-|[<-|[<-|[]]]]]];unfold Y0W;cbn;intuition lia).
destruct Safe as(Safe&D64&D184);pose proof(proj1 Safe)as Max.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ Entry At))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached YaN en Ygq u ->evaluate(Ygq,u)=(Some(panSem.Return rv),ended) ->forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory u a).
{ intros u Visit End a Low X Y;exact(YVG start en u ended lower child msg rv a M(Yaa _ _ _ D)U P Root Ev Cells Fr Link Visit Low X Y End Tm). }
pose proof G as(hp&old&fresh&warm&Hptr&Alb&Hi&_&_&F0&F1&F2&_).
assert(Size:w2n msg+176<=scratchStart)by(change(w2n Yy)with scratchStart in Hi;lia).
set(x:=(msg+n2w 136)%w);set(y:=(child+n2w j)%w).
assert(X:w2n x=w2n msg+136)by(unfold x;rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Y:w2n y=w2n child+j)by(unfold y;rewrite Yq by(pose proof(proj1 Cells);lia);reflexivity).
assert(Old:YlO en msg x/\YlO en msg y).
{ split;[left;unfold YD;lia|right;split;[pose proof(proj1 Fr);lia|exact Ord]]. }
assert(Away:forall a,a=x \/a=y ->a<>(child+n2w 64)%w/\a<>(child+n2w 184)%w).
{ intros a[->| ->];split;intro Bad;apply(f_equal w2n)in Bad;rewrite Yq in Bad by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
assert(Fin:forall u,reached YaN en Ygq u ->evaluate(Ygq,u)=(Some(panSem.Return rv),ended) ->memory ended x=memory u x/\memory ended y=memory u y).
{ intros u AtF End;split.
- apply(Finish u AtF End x);[lia|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad].
- exact(YdZz en u ended child msg rv j Me Ev Cells Fr Link Size Safe Ord AtF End). }
destruct(YJM gate ended false rv bs tx msg fence first base Mg G Run)as[(_&Visit&End)|(end_arm&key&stop&copied&last&Where&Rest&Frame&K& (Al&Gap&Obs) &Gc&Exit)].
- exact(Fin gate(reached_trans _ _ _ _ _ _ At Visit)End).
- change(reached Yf1 gate Ygq end_arm/\evaluate(Ygq,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next&End).
destruct(Fin end_arm(reached_trans _ _ _ _ _ _ At Next)End)as(Fx&Fy).
set(owns:=Yai base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YNJ gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab&Ec&Wc&Field).
assert(Slot:Yan copied child 168 tab)by(split;[exact(Ycr copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
destruct(Yd8X copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (Ytv key stop base Al Gap)Rest)as(warmed&fin&Warm&Tail&Eq&Kw&Gw&Wwarm).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
destruct(Yd8Z input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Gw Order Floor Kw Al Gap Tail)as(post&z&Stores&Done&Back&Gz&Wcode).
pose proof(reached_trans _ _ _ _ _ _ Site Stores)as AtStores.
assert(Miss:forall i,List.In i[104;112;120;168] ->x<>(msg+n2w i)%w).
{ intros i I EqX;unfold x in EqX;apply WORD_EQ_ADD_LCANCEL in EqX;destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate EqX. }
assert(Upper:forall i,i<=192 ->x<>(child+n2w i)%w).
{ intros i I EqX;apply(f_equal w2n)in EqX;rewrite Yq in EqX by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
pose proof(delegated_result_away en child msg x(memory post x)Me Ev Cells Link Miss Upper post None z AtStores eq_refl Done Logic.I)as Dx.
pose proof(Yda0 en post z child msg j Me Ev Cells Fr Link Size Safe AtStores Done)as Dy.
destruct Obs as(Ptr&_&Wcopy);unfold Yn in Hptr,Ptr;rewrite Ptr in Hptr;injection Hptr as ->.
assert(Copy:forall a,a=x \/a=y ->memory copied a=memory gate a).
{ intros a[->| ->];apply Wcopy;[left;lia|right;change(w2n Yy)with scratchStart in Hi;pose proof(proj1 Fr);pose proof Gc as(hh&_o&_f&_w&_&_&Limit&_&_&_&_&_&_&_&_&_&_&_&Bounds);destruct(proj2 Bounds hp(w2n stop-w2n hp)(or_intror(conj eq_refl eq_refl)))as(_&_&EndKey);change(w2n Yy)with scratchStart in Limit;lia]. }
assert(Kept:forall a,a=x \/a=y ->memory end_arm a=memory gate a).
{ intros a Sel;assert(O:YlO en msg a)by(destruct Sel as[->| ->];apply Old).
assert(Observed:YJQ owns a)by(exact(proj1(message_external_region copied bs tx msg fence first owns a Gc(or_introl Reg)(YVH en msg a O)))).
change(memory(Yj end_arm)a=memory gate a);rewrite Frame,Eq,Back;change(memory z a=memory gate a).
assert(Dz:memory z a=memory post a)by(destruct Sel as[->| ->];assumption).
rewrite Dz,(Wcode a O),(Wwarm a Observed(proj1(Away a Sel))(proj2(Away a Sel)));exact(Copy a Sel). }
change(memory ended x=memory gate x/\memory ended y=memory gate y);rewrite Fx,Fy;split;apply Kept;auto.
Qed.
Import QzZ QaH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QS8 Qlr QaF2 QZC QaEz Qgk Qdg.
Theorem YhVW {F}(start x en entry:state 64 F)lower child rec a:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start preparation x ->lower<=clock x ->opened_child_layout x child ->reached preparation x Ya4 en ->Yx en=Yx x ->reached Ya4 en YaN entry ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->w2n rec<=w2n a ->YgY entry a.
Proof.
intros M B U P Rx T(Fr&Ev&r&Cur&Gap)Re Eq Visit Rc Above;pose proof(proj1 M)as C;rewrite Rc in Cur;injection Cur as<-.
destruct(Yd7y start x C Rx)as(op&z&msg&ret&Open&_&_&_&Run&End&Clock).
pose proof(YY6 op z ret Run)as Tick.
pose proof(Y8d start op(lower+1)M B U P Open ltac:(lia))as Arena.
destruct(YIz op z _(path_mapped _ _ _ _ M Open)Arena Run Logic.I)as(hp&fp&sp&Ptr&Ordered).
assert(G:globals en=globals x)by exact(f_equal snd Eq).
assert(A:YZ en).
{ exists hp,fp,sp;split;[unfold YaH;rewrite G,(f_equal(@globals _ _)End:globals x=globals z);exact Ptr|exact Ordered]. }
pose proof(reached_trans _ _ _ _ _ _ Rx Re)as Depth;pose proof(YN _ _ C _ _ Depth)as Ce.
destruct(YHk start en C Depth)as(_&other&R&Init);rewrite G,Rc in R;injection R as<-.
intros q u Seen Observer;pose proof(reached_trans _ _ _ _ _ _ Visit Seen)as Path.
split;[|exact(YbrG start en u q M B Depth A Path Observer)].
destruct(YbrA en u(w2n rec)q Ce Init Path Observer)as(lo&hi&Lo&Hi&Bound).
exists lo,hi;split;[exact Lo|split;[exact Hi|lia]].
Qed.
End Qc6H.
Module Qc6I.
Import QaD Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qag QU.
Open Scope N_scope.
Import Parameters.
Import QG QQ QY.
Import SourceSemantics.
Import Qac Qah QaL.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ Qan Qab QcH Qau.
Import alignment.
Import QbE Qc7.
Import alignment.
Import Qba Qig Qm6 Qch Qap Ql4 QMR Q77 Q2i Q7f QOm QDF Qcu QFM QoG Qln Qc6H.
Theorem YhVX input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->Yer child ->YH child ->Yan en child 112 msg ->YdH en child msg ->YgJ en msg bs ->Ydg en bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->YgY en(child+n2w 168)%w ->List.In j[8;16;88;136;232] ->YgY en(child+n2w j)%w ->evaluate(YaN,en)=(YdZ false rv,ended) ->Yl ended child j=Yl en child j.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs G Order Floor Ord J OrdLink Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Entry))as Me.
destruct(YGA false _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YGV en msg bs Inputs)Run)as(site&last&target&Visit&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_);rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YIF),site)=(YdZ false rv,last))in Eval.
destruct(YGW false YaN en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yip(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:Ydg ex bs pl rows n bo arr tx log builder msg fence first)by(change(Ydg(Yj ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,YcI ptr 20 a ->exists b len,base b len/\YD b len a).
{ intros a Owned;destruct(Yzg bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b&len&Cover&Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(Yd8E input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Word).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaN en Yf1 gate/\Yj gate=Yj post/\evaluate(Yf1,gate)=(YdZ false rv,z) /\Yj end_post=Yj z).
{ assert(Both:exists gate z,reached YaN en Yf1 gate/\Ya gate(strlit "msg")msg/\Yj gate=Yj post/\evaluate(Yf1,gate)=(YdZ false rv,z) /\Yj end_post=Yj z).
{ exact(YMx _ _ _ _ msg rv(YN _ _(proj1 Me)_ _ Post)Post Mp Tail). }
destruct Both as(gate&z&A&_&B&R&Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate&z&Site&Gp&R&Z).
assert(Gg:Ydg gate bs pl rows n bo arr tx log builder msg fence first)by(change(Ydg(Yj gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,YlO en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yj gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(Yj ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:YdH gate child msg).
{ exists tab;split;[rewrite(proj2(Yaf _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Site));exact Ev|split];unfold Yl;rewrite Obs;try assumption.
- right;split;[rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(YhVV input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first j D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor J OrdLink Handle R)as(_&Held).
change(Yl(Yj ended)child j=Yl en child j);rewrite Final,Exit,Z;change(Yl z child j=Yl en child j).
rewrite Held;unfold Yl;apply Obs;right;split;[assert(j<=232)by(destruct J as[<-|[<-|[<-|[<-|[<-|[]]]]]];lia);rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact OrdLink].
Qed.
End Qc6I.
Module Qc6J.
Import QazO QazS Qc6E Qc6H Qc6I Qakj Q4N QDF Qby QaD QaH QaU Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf.
Open Scope N_scope.
Import Parameters.
Import QG QQ QY Qae.
Import SourceSemantics.
Import Qac Qah QaL.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ Qan Qb9 Qab.
Import alignment.
Import Qof QfF Qgk QyW Qbr Qm6 QBU Qch Qln Qba QFz Qij Qa4 QaG.
Definition dispatch_startup_fields {F}(s t:state 64 F)child msg:=Yl t child 112=Word msg/\Yl t msg 136=Word(n2w 0) /\(Yl t msg 168=Word(n2w 1) \/Yl t msg 104=Yl s msg 24).
Import QYM Qawe QazP QdU QbD QNY.
Definition YhVY {F}(s:state 64 F)child(rec:word 64):=exists base cap,Yl s child 8=Word base/\Yl s child 232=Word cap/\ (w2n base+32*w2n cap<=w2n rec \/w2n rec+104<=w2n base).
Theorem YhVZ input ctxt s0 k sys s t post lower child msg te bs pl rows n bo arr tx log builder fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaA s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->opened_child_layout s child ->Yl s child 112=Word msg ->YhR s msg te ->YgJ s msg bs ->Ydg s bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->YdH s child msg ->evaluate(YaA,s)=(Some(panSem.Return(ValWord child)),t) ->Yad s child ->reached(Yh guestFn_process_unchecked_system_transaction)sys prepared post ->YF post child/\Yl post child 32=Yl s child 32/\Yad post child/\ (forall r,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord r) ->scratchStart<=w2n r ->forall a,YhVN child r a ->memory post a=memory s a).
Proof.
intros D start Sys Child U P Time Layout Link Empty Inputs Group Order Floor Handle Run Buf AtPost.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Child)as Root;pose proof(path_mapped _ _ _ _ M0 Root)as M.
assert(Success:evaluate(preparation,s)=(None,post)).
{ apply(YeG1 sys s post(YN _ _(proj1 M0)_ _ Sys));[eapply reached_child;[eapply reached_child;[exact Child|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]|exact AtPost]. }
assert(Placed:forall finish,YD1 false s finish t(ValWord child) ->YF finish child ->Yl finish child 32=Yl s child 32 ->Yad finish child -> (forall r,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord r) ->scratchStart<=w2n r ->forall a,YhVN child r a ->memory finish a=memory s a) ->YF post child/\Yl post child 32=Yl s child 32/\Yad post child/\ (forall r,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord r) ->scratchStart<=w2n r ->forall a,YhVN child r a ->memory post a=memory s a)).
{ intros finish(z&Site&Eq&Tail)Ac Len S W. assert(z=post)by(exact(YdZw sys z post(YN _ _(proj1 M0)_ _ Sys)(reached_trans _ _ _ _ _ _ Child Site)AtPost));subst z.
split;[unfold YF;rewrite(f_equal snd Eq:globals post=globals finish);exact Ac|split;[unfold Yl;rewrite(f_equal fst Eq:memory post=memory finish);exact Len|split;[exact(Yem finish post child Eq S)|]]].
intros r C L a A;rewrite(f_equal fst Eq:memory post=memory finish);exact(W r C L a A). }
destruct(Yd8G s t(ValWord child)(proj1 M)Run)as[Skip|(raised&depth&finish&rv&Prep&Visit&Eq&PrepRun&Exit&Cause)].
{ exact(Placed s Skip(proj1(proj2 Layout))eq_refl Buf(fun _ _ _ _ _=>eq_refl)). }
assert(Normal:raised=false)by(destruct raised;[pose proof(Cause eq_refl);congruence|reflexivity]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Prep Visit))as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem;pose proof(f_equal snd Eq:globals depth=globals s)as Gl.
assert(L:opened_child_layout depth child)by(destruct Layout as(Fr&B&rec&G&E);split;[exact Fr|rewrite Gl;split;[exact B|exists rec;auto]]).
assert(K:Yl depth child 112=Word msg)by(unfold Yl;rewrite Mem;exact Link).
assert(Env:YhR depth msg te)by(unfold YhR,Yl in*;now rewrite Mem).
assert(Args:YgJ depth msg bs)by(unfold YgJ,Yl in*;now rewrite Mem).
pose proof Group as(hp&old&fresh&warm&H&Al&Hi&_).
assert(Fr:table_heap_frame s depth hp hp).
{ constructor;try assumption;try lia;try now rewrite Gl.
- unfold Yn;rewrite Gl;exact H.
- now rewrite(proj2 Md),(proj2 M).
- pose proof(reached_trans _ _ _ _ _ _ Prep Visit)as Route;clear -Route;induction Route;[reflexivity|];rewrite<-IHRoute;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
- intros;now rewrite Mem. }
pose proof(YEs s depth bs pl rows n bo arr tx log builder msg fence first hp hp Group Fr)as GD.
pose proof L as(Rec&Ev&_);pose proof Env as(Sized&_&Te&Zero).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(Ycr depth child 112 Md Rec);[lia|reflexivity]).
destruct(YSN raised depth finish child msg te rv(proj1 Md)Ev Dom K Te Zero PrepRun)as(dispatch&ended&val&At&Frame&Eval&End).
pose proof(path_mapped _ _ _ _ Md At)as Me.
assert(LinkE:Yan dispatch child 112 msg)by(change(Yan(Yj dispatch)child 112 msg);rewrite Frame;exact(conj Dom K)).
assert(InputsE:YgJ dispatch msg bs)by(change(YgJ(Yj dispatch)msg bs);now rewrite Frame).
assert(Ge:Ydg dispatch bs pl rows n bo arr tx log builder msg fence first)by(change(Ydg(Yj dispatch)bs pl rows n bo arr tx log builder msg fence first);now rewrite Frame).
assert(HandleE:YdH dispatch child msg).
{ change(YdH(Yj dispatch)child msg);rewrite Frame;change(YdH depth child msg);unfold YdH,Yl in*;now rewrite Mem,Gl. }
assert(Cells:Yer child)by(apply YlU;rewrite<-(proj2 Me);apply(Ycr dispatch child _ Me Rec);[lia|reflexivity|lia|reflexivity]).
assert(U':YC QG.entry_call start(lower+1))by(intros p a f args b ls sh Pair R Here Enter Cut Aren;exact(U p a f args b ls sh Pair R Here Enter ltac:(lia)Aren)).
assert(P':YB QG.entry_call start(lower+1))by(intros tag a sp fp R Cut;exact(P tag a sp fp R ltac:(lia))).
pose proof(YaP _ _ _ _ Child)as EndTime;rewrite Run in EndTime;cbn[snd]in EndTime;pose proof(evaluate_clock _ _ _ _ Run)as T.
assert(Ord:YgY dispatch(child+n2w 168)%w)by(apply(YvO start s depth dispatch lower child _ M0(Yaa _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At);rewrite Yq by(pose proof(proj1 Cells);lia);lia).
subst raised;apply(Placed finish Exit).
{ unfold YF;rewrite(YbU _ _(@Yoh _ _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)PrepRun);exact Ev. }
{ assert(O:YgY dispatch(child+n2w 32)%w)by(apply(YvO start s depth dispatch lower child _ M0(Yaa _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At);rewrite Yq by(pose proof(proj1 Cells);lia);lia).
pose proof(YeYp input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first 32 D Sys(reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At)))U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor Ord(or_intror(or_introl eq_refl))O Eval)as Word.
change(Yl(Yj finish)child 32=Yl s child 32);rewrite End;change(Yl ended child 32=Yl s child 32);rewrite Word;change(Yl(Yj dispatch)child 32=Yl s child 32);rewrite Frame;change(Yl depth child 32=Yl s child 32);unfold Yl;now rewrite Mem. }
2:{ intros r C Low a W.
assert(O:YgY dispatch a).
{ apply(YhVW start s depth dispatch lower child r a M0(Yaa _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At C).
destruct Layout as(_&_&r0&Cr&Gap);rewrite C in Cr;injection Cr as<-.
destruct W as[(j&I& ->)|R];[assert(j<=232)by(cbn in I;intuition lia);rewrite Yq by(pose proof(proj1 Cells);lia)|];lia. }
assert(Held:memory ended a=memory dispatch a).
{ destruct W as[(j&I& ->)|R].
- exact(YhVX input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first j D Sys(reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At)))U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor Ord I O Eval).
- exact(YdeB input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first a D Sys(reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At)))U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor Ord ltac:(lia)O Eval). }
rewrite(f_equal(@memory _ _)End:memory finish=memory ended),Held,(f_equal(@memory _ _)Frame:memory dispatch=memory depth),Mem;reflexivity. }
assert(O:YgY dispatch(child+n2w 8)%w)by(apply(YvO start s depth dispatch lower child _ M0(Yaa _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At);rewrite Yq by(pose proof(proj1 Cells);lia);lia).
assert(B:Yad dispatch child).
{ change(Yad(Yj dispatch)child);rewrite Frame;exact(Yem s depth child Eq Buf). }
change(Yad(Yj finish)child);rewrite End.
exact(YeYq input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At)))U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor Ord O Eval B).
Qed.
Import Qavg Qavk Qcb Qas Qb3 Q6W.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Import QboR.
Theorem YhVa input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv post frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys prepared post ->YF post frame ->Yl post frame 32=Word(n2w 0) /\Yad post frame/\ (forall r,FLOOKUP(globals post)(strlit "cur_cont")=Some(ValWord r) ->YhVY post frame r/\YhVO post frame r).
Proof.
intros D start Out Site U P Cut Run S CellFit Post Ev.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
destruct(YeEa input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as(process&mid&child&msg&te&wrapper&returned&before&last&packet&tx&log&buf&directory&floor&fence&first&JournalName&WSite&Wrap&PSite&Process&Before&Remain&WrapperFrame&Exit&Cl&Time&Result&Name&Empty&Order&Front&Floor&ArrBuf&Align&BufFit&G&Warm&Inputs&C&First&Builder& (target&Target&TargetWord&TargetRead) &stop&Reservation&Results).
set(owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len H;now left).
pose proof(reached_trans _ _ _ _ _ _ WSite PSite)as Body.
assert(At:reached Yaq out Ycq process)by(exact(reached_trans _ _ _ _ _ _ Site Body)).
assert(Un:YC QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S0 A E B Arenas;exact(U p x f args b ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YB QG.entry_call start(lower+1))by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(YeEi input ctxt s0 k lower process mid child msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence)owns D Un Pn Cover(reached_trans _ _ _ _ _ _ Out At)Name Empty Reservation Inputs C Process Time)as(after&tailfin&TailAt&Tail&MidFrame&_&Child&Msg&Layout&_&Link&Env&Handle&Recipient&Ga&Wa&Ca&FirstChild&MessageFields&BeforeBlock).
pose proof(reached_trans _ _ _ _ _ _ At TailAt)as After.
pose proof(path_mapped _ _ _ _ Mo After)as Ma.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as System.
pose proof(reached_trans _ _ _ _ _ _ Body TailAt)as ChildSite.
assert(Prep:reached QG.entry_call start preparation after)by(exact(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Out After)(YrU after))).
assert(TimeA:lower<=clock after)by(pose proof(YaP _ _ _ _ TailAt)as Bt;rewrite Process,Tail in Bt;cbn[snd]in Bt;pose proof(evaluate_clock _ _ _ _ Tail);lia).
destruct(YeYs input ctxt s0 k lower after D Un Pn Prep TimeA)as(c&rec&_&_&_& ((A&_) &Stack) &Zero).
pose proof(proj1(proj2 Layout))as Actual;unfold YF in A,Actual;rewrite Actual in A;injection A as<-.
assert(Active:Ydg after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by(exact(YC8 after bs tx msg fence first _ _ Cover Wa)).
destruct(YhVZ input ctxt s0 k sys after tailfin post lower child msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first D System ChildSite U P ltac:(rewrite Run;exact Cut)Layout Link Env Recipient Active Order Front Handle Tail Stack Post)as(V&KeepLen&Placed&W).
unfold YF in Ev,V;rewrite Ev in V;injection V as<-;split;[now rewrite KeepLen|split;[exact Placed|]].
destruct(Ydfh input ctxt s0 k lower after D Un Pn Prep TimeA)as(c&r&_&Low&_& (Ac&Cur&_) &base&cap&top&B&L&_&_&Side).
unfold YF in Ac;rewrite Actual in Ac;injection Ac as<-.
assert(Success:evaluate(preparation,after)=(None,post)).
{ apply(YeG1 sys after post(YN _ _(proj1 M)_ _ System));[eapply reached_child;[eapply reached_child;[exact ChildSite|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]|exact Post]. }
intros r' Cr;rewrite(YMm after post(proj1 Ma)Success),Cur in Cr by auto;injection Cr as<-.
split.
- assert(H:forall i,List.In i[8;16;88;136;232] ->Yl post frame i=Yl after frame i).
{ intros i I;apply(W r Cur Low);left;exists i;auto. }
exists base,cap;rewrite !H by(cbn;auto 7);auto.
- apply(YhVP after post frame r(YhVQ input ctxt s0 k lower after frame r D Un Pn Prep TimeA Actual Cur) (YCh after post Ma(YI _ _ _ _ Success Ma)) (YhVR after post Ma Success) (W r Cur Low)).
Qed.
End Qc6J.
Module Qc6K.
Import QazV Qee QdX Qc6E Q8h Q4N QZ Qaa.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb9 Qd8 QaG Qai Qck QaM QY Qab QaH QaB QN QT Qaf QJ QQ QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QawY QawZ QbQ Qah Qac Qg4 QbP Qb4 Q1X Qc6G Qcb Qc6J QazU Qs6 QbD QfP Qkj Qrm QcA Qib Qj5 Qap.
Theorem YhVb input ctxt s0 k lower out sys fin rv bs pl rows n bo arr cell post launch0 launch launched child head:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_process_unchecked_system_transaction)sys ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached(Yh guestFn_process_unchecked_system_transaction)sys prepared post ->lower<=clock post ->caller_path(Ylo "frame_start")Ycj launch0 prepared post ->Yj launch=Yj launch0 ->reached(Yh guestFn_process_unchecked_system_transaction)sys Ycj launch ->lower<=clock launch ->YF launch child ->YkC launch child ->evaluate(Ycj,launch)=(Some(panSem.Return(ValWord child)),launched) ->reached Ycj launch driver head ->(forall ev,YF head ev ->Yl head ev 112=Yl post child 112) /\Ycs head/\(forall ev,YF head ev ->Yad head ev) /\Y4h head/\((forall ev,YF head ev ->YdU head ev) /\YJF head).
Proof.
intros D start U P Out OutSys System Cut Run Prior CellFit Scope PostTime Path Frame0 LaunchIn LTime Active Quiet Actual Head.
assert(Un:YC QG.entry_call start(lower+1))by(intros p x f args q ls sh Pair R Here E TimeAt Aren;exact(U p x f args q ls sh Pair R Here E ltac:(lia)Aren)).
assert(Pn:YB QG.entry_call start(lower+1))by(intros tag x sp fp R TimeAt;exact(P tag x sp fp R ltac:(lia))).
pose proof(reached_trans _ _ _ _ _ _ System Scope)as At.
pose proof(reached_trans _ _ _ _ _ _ System LaunchIn)as Launch.
destruct(YeFv input ctxt s0 k lower post launch0 D Un Pn At PostTime Path)as(Names&_).
assert(G0:globals launch=globals launch0)by(change(globals(Yj launch)=globals(Yj launch0));now rewrite Frame0).
assert(Ev:YF post child)by(unfold YF in*;rewrite<-Names,<-G0;exact Active).
destruct(Y0a input ctxt s0 k lower launch child D Un Pn Launch LTime Active)as(rec&Fr&Cur&Low&Gap).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Empty:empty_word post)by(exact(Ye8 input ctxt s0 k _ _ post(strlit "evm_empty")D At ltac:(cbn;auto))).
pose proof(YhVU input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv post child D Out OutSys U P Cut Run Prior CellFit Scope Ev)as Stack.
pose proof(YhVa input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv post child D Out OutSys U P Cut Run Prior CellFit Scope Ev)as(Zero&Buf&Side).
assert(Ss:YjK post child rec).
{ refine(conj(conj Ev(conj _(conj Empty Stack)))Buf);rewrite<-Names,<-G0;exact Cur. }
pose proof(YeYu post launch0 child rec(proj1 Ms)Fr Gap Ss Path)as Sl0.
assert(Sl:YjK launch child rec)by(change(YjK(Yj launch)child rec);rewrite Frame0;exact Sl0).
destruct(YeFw input ctxt s0 k lower launch launched child D Un Pn Launch LTime Active Actual)as(en&mid&v&h&last&ret&En&EnFrame&Body&H&HFrame&_).
assert(h=head).
{ exact(YYb sys h head(YN _ _(proj1 M)_ _ System)(reached_trans _ _ _ _ _ _ LaunchIn H)(reached_trans _ _ _ _ _ _ LaunchIn Head)). }
subst h.
assert(Me:mapped en)by(exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Launch En))).
assert(Se:YjK en child rec)by(change(YjK(Yj en)child rec);now rewrite EnFrame).
assert(Qe:YkC en child)by(change(YkC(Yj en)child);now rewrite EnFrame).
pose proof(YeYv en mid child rec v Me Fr Gap Se Qe Body)as Sm.
assert(Sh:YjK head child rec)by(change(YjK(Yj head)child rec);now rewrite HFrame).
split.
{ intros ev E;pose proof(proj1(proj1 Sh))as A;unfold YF in E,A;rewrite A in E;injection E as<-.
pose proof(proj1 Ss)as(_&Rp&_).
destruct(YfS _ _ _ _ _ Path)as(z&Snap&Same).
destruct(YXY post z rec(proj1 Ms)Rp Snap)as(_&Keep).
pose proof(proj1 Se)as(Ee&Ce&Em&_).
pose proof(proj2(Yd8z en mid child rec v Me Em Ee Ce Fr Gap Qe Body))as Protect.
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(O:forall i,i<=232 ->w2n(child+n2w i)%w=w2n child+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Away:forall i,i<=32 ->(child+n2w 112)%w<>(rec+n2w i)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq;rewrite O in Eq by lia.
rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Outside:Yfq child rec(child+n2w 112)%w).
{ split;[|apply Away;lia]. intros i I Eq;apply(f_equal w2n)in Eq.
rewrite !O in Eq by(cbn in I;intuition lia);cbn in I;intuition lia. }
unfold Yl;rewrite(f_equal(@memory 64 _)HFrame:memory head=memory mid),Protect by exact Outside.
rewrite(f_equal(@memory 64 _)EnFrame:memory en=memory launch),(f_equal(@memory 64 _)Frame0:memory launch=memory launch0).
rewrite<-(f_equal fst Same:memory z=memory launch0);apply Keep,Away;lia. }
split.
- exists child,rec;exact(conj Fr(conj Low(conj Gap(proj1 Sh)))).
- split.
+intros ev E;pose proof(proj1(proj1 Sh))as A;unfold YF in E,A;rewrite A in E;injection E as<-;exact(proj2 Sh).
+refine(conj _(conj _ _));swap 1 2.
{ intros ev E;pose proof(proj1(proj1 Sh))as A;unfold YF in E,A;rewrite A in E;injection E as<-.
exists(n2w 0);split;[|reflexivity].
pose proof(proj1 Se)as(Ee&Ce&Em&_).
assert(Snap:Yl launch0 child 32=Yl post child 32)by(exact(YeYw post launch0 child rec(proj1 Ms)Fr Gap(proj1(proj2(proj1 Ss)))Path)).
change(Yl(Yj head)child 32=panSem.Word(n2w 0));rewrite HFrame.
change(Yl mid child 32=panSem.Word(n2w 0)).
rewrite(YeYx en mid child rec v Me Em Ee Ce Fr Gap Qe Body).
change(Yl(Yj en)child 32=panSem.Word(n2w 0));rewrite EnFrame,Frame0.
exact(eq_trans Snap Zero). }
all:intros ev r E R;pose proof(proj1 Sh)as(A&C&_&StackH);unfold YF in E,A;rewrite A in E;injection E as<-;rewrite C in R;injection R as<-.
2:{ pose proof(proj1 Ss)as(_&Rp&_).
destruct(Side rec Rp)as(_&Packet).
destruct(YfS _ _ _ _ _ Path)as(z&Snap&Same).
destruct(YXY post z rec(proj1 Ms)Rp Snap)as(G&Keep).
pose proof(proj1 Se)as(Ee&Ce&Em&_).
destruct(Yd8z en mid child rec v Me Em Ee Ce Fr Gap Qe Body)as(Keys&Protect).
assert(Mh:mapped head)by exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Launch Head)).
assert(PH:YhVO head child rec).
{ apply(YhVP post head child rec Packet(YCh post head Ms Mh)).
- intros low(hp&Hp&Bounds);exists hp;split;[|exact Bounds].
rewrite(f_equal(@globals _ _)HFrame:globals head=globals mid),Keys by(unfold Yd8w;cbn;auto).
rewrite(f_equal(@globals _ _)EnFrame:globals en=globals launch),G0,<-(f_equal snd Same:globals z=globals launch0),G;exact Hp.
- intros a Where;destruct(YhVS child rec a Fr Gap Where)as(Outside&Avoid&_).
rewrite(f_equal(@memory _ _)HFrame:memory head=memory mid),Protect by exact Outside.
rewrite(f_equal(@memory _ _)EnFrame:memory en=memory launch),(f_equal(@memory 64 _)Frame0:memory launch=memory launch0).
rewrite<-(f_equal fst Same:memory z=memory launch0);exact(Keep a Avoid). }
destruct PH as(F& (l&Name&Pl&Cap4) &Loc&Data).
exists l;refine(conj F(conj Pl(conj Name _))).
split.
2:{ split;[exact Cap4|]. intros data Start;pose proof(Data l data Name Start);lia. }
intros a Own;destruct(Loc a Own)as[(i&I& ->)|Rng];[|lia].
assert(i<=232)by(cbn in I;intuition lia).
destruct Fr as(Floor&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact StackH|].
destruct(Ydyc start head(proj1 M)(reached_trans _ _ _ _ _ _ Launch Head))as(r0&R0&fp&top&Fp&Top&Order).
rewrite C in R0;injection R0 as<-.
pose proof(proj1 Ss)as(_&Rp&_).
destruct(Side rec Rp)as((base&cap&B&L&Apart) &_).
destruct(YfS _ _ _ _ _ Path)as(z&Snap&Same).
destruct(YXY post z rec(proj1 Ms)Rp Snap)as(_&Keep).
pose proof(proj1 Se)as(Ee&Ce&Em&_).
pose proof(proj2(Yd8z en mid child rec v Me Em Ee Ce Fr Gap Qe Body))as Protect.
assert(W:forall i,List.In i[8;16;232] ->Yl head child i=Yl post child i).
{ intros i I;destruct(YeuK child rec(child+n2w i)%w Fr Gap(ex_intro _ i(conj I eq_refl)))as(Outside&High).
unfold Yl;rewrite(f_equal(@memory 64 _)HFrame:memory head=memory mid),Protect by exact Outside.
rewrite(f_equal(@memory 64 _)EnFrame:memory en=memory launch),(f_equal(@memory 64 _)Frame0:memory launch=memory launch0).
rewrite<-(f_equal fst Same:memory z=memory launch0).
apply Keep;intro Eq;rewrite Eq in High;rewrite Yq in High by(pose proof(w2n_lt child);lia);lia. }
exists base,cap,top;rewrite !W by(cbn;auto);exact(conj B(conj L(conj Top(conj(proj2 Order)Apart)))).
Qed.
End Qc6K.
Module Qc6L.
Import Qby QaH Qaz Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QgW QaX QG.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QhI Qan QbY Qab Qaz Qat QfS Qa9.
Import alignment.
Import QbO QbX QtT QfF Qgk Qa2 QalE QiB QYM QboR.
Theorem YhVc input ctxt s0 k sys fin lower bs pl rows n bo arr ret en:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YHZ sys bs pl rows n bo arr ->w2n YG<=w2n bs ->w2n bs+80<=w2n(YE bs) ->reached(Yh guestFn_process_unchecked_system_transaction)sys preparation en ->exists mid,evaluate(preparation,en)=(None,mid).
Proof.
intros D start Sys U P Time Run Base Bs Init Floor Lo At.
destruct(Ydfn input ctxt s0 k sys fin lower bs pl rows n bo arr ret D Sys U P Time Run Base Bs Init Floor Lo)as(after&last&frame&msg&rec&gas&Visit&Exec&_&_&_&_&_&_&_&finish&fee&value& (post&Path&_) &_).
assert(C:code sys=Yi)by(exact(YN QG.entry_call start(evaluate_decls_functions _ guestAst s0 D)_ _ Sys)).
assert(after=en)by(exact(YQe sys after en C Visit At));subst after.
exact(Ygzp en post(YN _ _ C _ _ At)Path).
Qed.
End Qc6L.
Module Qc6M.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb8 QT QcM Qgg Qcd QaH Qai QbO QJ Qab QfF QY QN QG QkP.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import QgT QgC Qc6L QboR.
Theorem YhVd input ctxt s0 k b first lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM b ->reached YaM b(Yh guestFn_process_unchecked_system_transaction)first ->Yj first=Yj b ->lower<=clock first ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->forall fin ret after,evaluate(Yh guestFn_process_unchecked_system_transaction,first)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->reached(Yh guestFn_process_unchecked_system_transaction)first YaA after ->exists mid,evaluate(preparation,after)=(None,mid).
Proof.
intros D start At First Frame Cut U P.
pose proof(reached_trans _ _ _ _ _ _ At First)as Root.
destruct(Ycxw input ctxt s0 k first lower D Root Cut U P)as(b0&f0&hdr&bo&arr&pl&rows&n&bs&At0&_&Frame0&_&J0&Input&KeyEnd&Head&I0&B0).
assert(b0=b)by exact(YeT start b0 b(evaluate_decls_functions _ guestAst s0 D)At0 At);subst b0.
assert(F:Yj first=Yj f0)by congruence.
assert(Journal:YE9 first bo arr(n2w 0)).
{ change(YE9(Yj first)bo arr(n2w 0));rewrite F;exact J0. }
assert(Initial:YsL first bs).
{ change(YsL(Yj first)bs);rewrite F;exact I0. }
assert(Builder:YVT first(w2n arr+128)).
{ change(YVT(Yj first)(w2n arr+128));rewrite F;exact B0. }
pose proof(Ym5 input ctxt s0 k first _ first D(reached_trans _ _ _ _ _ _ At First)(reached_root _ _))as Key.
pose proof(Ycy5 b first hdr bs pl rows n bo arr Frame Input Initial KeyEnd Head Key Journal Builder)as Group.
pose proof(proj1(proj2 Initial))as KeyLo.
intros fin ret after Run Time Visit.
pose proof Input as(_&Bs&Lo&Fit&Rlo&Rhi&_).
assert(B:FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(Yj first))(strlit "bs")=Some(ValWord bs));rewrite Frame;exact Bs).
destruct Journal as(hp&key&journal&owner&tab&_&_&_&_&_&_&_&_&_&Owner&Slot&Floor&_).
rewrite B in Owner;injection Owner as<-.
exact(YhVc input ctxt s0 k first fin lower bs pl rows n bo arr ret after D Root U P Time Run ltac:(lia)B Group Floor KeyLo(reached_trans _ _ _ _ _ _ Visit(YrU after))).
Qed.
End Qc6M.
Module Qc6N.
Import QnJ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qavg Qavu Qcx Qas Qgk QfF Qig Ql4 QFz Qad0 QZ QbU QaH Qb9 Qai Qab QU QN QT QJ QG Qaw2 QaG QaD Qdw Qb3 QaL Qm6 QpM Qt5.
Open Scope N_scope.
Import Qbqw.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Import Qawc Qawd Qb5J Qb5Q Qb5R Qb5S Qb5X Qb6F QbqQ QbqX Qbqa Qbqf Qb6E.
  Import Qau.
  Import Qbr6 Qbr3 Q80 Q6E.
Theorem YhVe input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->Y8v sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists after tailfin child msg before last packet tx log buf directory floor fence first target stop address,YNN after tx log address/\fresh_keep_h sys after tx/\ Ya after(strlit "msg")msg/\YbF after msg/\ FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ reached body sys YaA after/\evaluate(YaA,after)=(Some(panSem.Return(ValWord child)),tailfin) /\ reached body sys Yec before/\Ya before(strlit "out")packet/\ evaluate(Yec,before)=(Some(panSem.Return rv),last) /\ Yj fin=Yj last/\clock fin=clock last/\ Ya sys(strlit "target")target/\sourceBase<=w2n target/\w2n target+24<=w2n bs/\ Yl after msg 24=Word target/\memory after target=memory sys target/\ system_builder_geometry sys bs tx arr buf floor/\ w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop/\ let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(YWP bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)tailfin ->YWP bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)before) /\ (forall a,YD tx 72 a ->memory before a=memory tailfin a) /\ (YD1 false after after tailfin(ValWord child) /\ Ya6 after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ Ypw after bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ (exists launch,reached YaA after prepared launch/\YHc launch tx log address/\fresh_keep_h sys launch tx/\ evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),tailfin) /\ YF launch child/\ YaV launch bs tx msg fence first owns/\ Ypw launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ dispatch_startup_fields after launch child msg/\ (Yl launch msg 168=Word(n2w 1) \/memory launch target=memory after target)) \/exists raised dispatch ended val finish post end_ YK7, (raised=true ->evaluate(preparation,after)=(Some(panSem.Return(ValWord child)),tailfin)) /\ reached YaA after YaN dispatch/\ Ypw dispatch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ Yan dispatch msg 152 first/\ reached YaN dispatch Yyd post/\ evaluate(Yyd,post)=(YdZ raised val,end_) /\ Yj ended=Yj end_/\Yj finish=Yj ended/\ YD1 raised after finish tailfin(ValWord child) /\ Ya post(strlit "msg")msg/\FLOOKUP(locals post)(strlit "rcode")=Some YK7/\ Ya6 post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ Ypw post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\Yan post msg 152 first/\ YdH post child msg/\ YaV post bs tx msg fence first owns/\ Yh3o post end_ raised val child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns/\ (raised=false ->YaV finish bs tx msg fence first owns/\ Ypw finish bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ exists launch,reached YaA after prepared launch/\YHc launch tx log address/\fresh_keep_h sys launch tx/\ evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),tailfin) /\ YF launch child/\ YaV launch bs tx msg fence first owns/\ Ypw launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ dispatch_startup_fields after launch child msg/\ (Yl launch msg 168=Word(n2w 1) \/memory launch target=memory after target)) /\ (raised=true ->YaV tailfin bs tx msg fence first owns/\ Ypw tailfin bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ YbF tailfin msg/\fresh_keep_h sys tailfin tx)).
Proof.
intros D start Out Site U U2 Cut Run S CellFit.
set(P:=fun(tx log buf directory msg fence first:word 64)(floor:N)(packet stop:word 64)(mid returned:state 64 HostMemory.HostMemory)=>let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(YaV mid bs tx msg fence first owns ->Ypw mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->YaV returned bs tx msg fence first owns/\ Ypw returned bs pl rows n bo arr tx log buf cell directory floor(w2n fence)) /\ (forall a,YD tx 72 a ->memory returned a=memory mid a) /\w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop).
destruct(Yh4R input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv P D Out Site U U2 Cut Run S CellFit(Yh4L input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U U2 Cut Run S CellFit))as(after&tailfin&child&msg&before&last&packet&tx&log&buf&dir&floor&fence&first&target&stop&address&AF&TA&MsgA&WarmA&Journal&A&T&B&OutWord&R&Ef&Cl&Target&Lo&Hi&Op&Saved&Geo& (mid&returned&Mid&Frame&Result&Keep&Fit&Span96) &Cases).
exists after,tailfin,child,msg,before,last,packet,tx,log,buf,dir,floor,fence,first,target,stop,address.
split;[exact AF|];split;[exact TA|];split;[exact MsgA|];split;[exact WarmA|].
refine(conj Journal(conj A(conj T(conj B(conj OutWord(conj R(conj Ef(conj Cl(conj Target(conj Lo(conj Hi(conj Op(conj Saved(conj Geo(conj Fit(conj Span96(conj _(conj _ Cases)))))))))))))))))).
2:{ intros a0 A0;change(memory(Yj before)a0=memory(Yj tailfin)a0);rewrite Frame,<-Mid;exact(Keep a0 A0). }
intro Layout.
destruct(Yeus bs pl rows n bo arr tx log buf cell dir msg fence first floor _(w2n fence)tailfin mid Mid Layout)as(Tables&Catalog).
exact(Yeus bs pl rows n bo arr tx log buf cell dir msg fence first floor _(w2n fence)returned before Frame(Result Tables Catalog)).
Qed.
End Qc6N.
Module Qc6O.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb8 QZ QT QU QaH Qai Qaf QJ Qab QfF QY QN Qat QG QYM.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import Q8C QbXH QYM QboR.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem YhVf input ctxt s0 k b sys fin lower rv after msg post:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM b ->reached YaM b body sys ->Yj sys=Yj b ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->reached body sys YaA after ->Ya after(strlit "msg")msg ->reached YaA after prepared post ->Yl post msg 152=Yl after msg 152/\Yl post msg 160=Yl after msg 160.
Proof.
intros D start At Entry Frame U P Ord SysRun After Msg Path.
pose proof(evaluate_clock _ _ _ _ SysRun)as Clock.
destruct(YgMn input ctxt s0 k b sys lower D At Entry Frame ltac:(lia)U P)as(bo&arr&pl&rows&n&bs&Input&Journal&Rows).
destruct(Rows fin rv SysRun Ord)as(en&last&child&m&te&before&returned&out&tx&log&builder&operand&InitialGas&Credit&Target&CodeAtOpen&Test&Site&Run& (Ch&Name) &Layout&Packet&Link&Empty& (Order&Floor) &Block& (fence&first&G&Ix&hp&other&Hp&Linked&Links& (a&z&Both&LA&LB) &Sa&Sb) & (Inputs&Handle) &Inc).
pose proof(reached_trans _ _ _ _ _ _ At Entry)as Sys.
pose proof(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Sys)as C.
assert(en=after)by(eapply YQe;[exact C|eapply reached_trans;[exact Site|apply YrU]|eapply reached_trans;[exact After|apply YrU]]).
subst en;unfold Ya in Name,Msg;rewrite Msg in Name;injection Name as<-.
destruct(Ygzp after post(YN _ _ C _ _ After)Path)as(mid&Prep).
assert(Mid:reached YaA after prepared mid).
{ change(reached(Seq Skip(Seq preparation prepared))after prepared mid). eapply reached_child;[|exact(seq_right_run _ _ _ _ Prep)].
eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(mid=post)by(exact(YdZw sys mid post C(reached_trans _ _ _ _ _ _ After Mid)(reached_trans _ _ _ _ _ _ After Path)));subst mid.
destruct Both as(A&B&Bytes&_&Ta&Tz&_).
destruct Links as(La&Lz);rewrite La in A;rewrite Lz in B.
destruct Linked as(x&y&RowsM&_).
inversion RowsM as[|? ? ? ? Ra Rest];subst;inversion Rest as[|? ? ? ? Rz End];subst.
destruct Ra as((_&Wa) &_),Rz as((_&Wz) &_).
change(Yl after msg 152=Word(Yo x))in Wa.
change(Yl after msg 160=Word(Yo y))in Wz.
assert(Wa':Yl after msg 152=Word(Yo a)).
{ rewrite A;change(Yl after msg 152=Word(theWord(Yl after msg 152)));rewrite Wa;reflexivity. }
assert(Wz':Yl after msg 160=Word(Yo z)).
{ rewrite B;change(Yl after msg 160=Word(theWord(Yl after msg 160)));rewrite Wz;reflexivity. }
assert(Time:lower<=clock(snd(evaluate(body,sys))))by(rewrite SysRun;exact Ord).
destruct(YedE 152(or_introl eq_refl)input ctxt s0 k sys after post lower child msg te bs pl rows n bo arr tx log builder fence first hp a D Sys After U P Time Layout Link Empty Inputs G Order Floor Handle Ta Wa' Hp ltac:(intros;lia)Prep)as(_&_&_&_&_&_&_&KeepA&_).
destruct(YedE 160(or_intror eq_refl)input ctxt s0 k sys after post lower child msg te bs pl rows n bo arr tx log builder fence first hp z D Sys After U P Time Layout Link Empty Inputs G Order Floor Handle Tz Wz' Hp ltac:(discriminate)Prep)as(_&_&_&_&_&_&_&KeepZ&_).
exact(conj(eq_trans KeepA(eq_sym Wa'))(eq_trans KeepZ(eq_sym Wz'))).
Qed.
End Qc6O.
Module Qc6P.
Import Base.
Import words.
Import panSem.
Import Parameters.
Import QZ Qdr QUe Qdw Qa9 QgR QbE Qkg Qa0 Qat QaT QeZ Qad.
Import ListNotations.
Open Scope N_scope.
Definition YhVg {F}(head:state 64 F)tx:Prop:=Ygp head tx(Build_record_table 24 52 56 32) /\ Ygp head tx(Build_record_table 56 20 24 8).
Lemma YhVh {F}(mid head:state 64 F)bs tx msg fence first owns lo hi:records_in_order mid tx lo hi tx_rows ->YaV head bs tx msg fence first owns -> (forall j,List.In j[24;56] ->Yl head tx j=Yl mid tx j) -> (forall j tab,List.In j[24;56] ->Yl mid tx j=panSem.Word tab ->w2n tab+88<=scratchStart ->Yl head tab 56=Yl mid tab 56) ->YhVg head tx.
Proof.
intros Init(hp&old&fresh&warm&Ptr&_&Limit&_&_&_&_&_&_&_&_&Tx&_&Group&_)Slot Header.
change(w2n Yy)with scratchStart in Limit.
assert(Find:forall r,List.In r tx_rows ->List.In(record_offset r)[24;56] ->Ygp head tx r).
{ intros r Mem Off.
destruct(YeYO mid tx _ _ _ Init r Mem)as(tab&Before&Empty).
destruct(Ybv head tx _ fresh r Tx Mem)as(xs&q&ys&Eq& ((_&Field) &_)).
assert(Member:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1(proj1 Group q Member))as(Base&Width&Stride&Contents).
assert(Seg:YV q(Yo q)88)by(left;split;reflexivity).
destruct(Yh1 head hp _ _ _ _ Contents Base Stride _ _ Seg)as(_&_&End).
exists hp,q;split;[exact Ptr|split;[exact Field|split]].
- exact(conj Base(conj Width(conj Stride(YL9 _ _ _ _ _ _ Contents)))).
- left;rewrite Slot,Before in Field by exact Off;injection Field as EqTab;subst tab.
unfold YeB;rewrite(Header _ _ Off Before ltac:(lia));exact Empty. }
split;apply Find;cbn[tx_rows List.In record_offset];tauto.
Qed.
End Qc6P.
Module Qc6Q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QJ Qaf Qag Qav Q1X QazA Qjy Qc4 QfF QaH Qbd.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Fixpoint mentions(f:funname)(p:prog 64):bool:=match p with|Seq a b|If _ a b=>mentions f a||mentions f b|While _ b|Dec _ _ _ b=>mentions f b|DecCall _ _ g _ b=>bool_decide(g=f) ||mentions f b|Call k g _=>bool_decide(g=f) ||match k with Some(_,Some(_,(_,b)))=>mentions f b|_=>false end|_=>false end.
Definition YhVi:=outside_names(map strlit["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"main";
"process_checked_system_transaction";"process_general_purpose_requests";"process_transaction";
"process_unchecked_system_transaction";"process_withdrawals";"run_attempt";"state_fresh_tx";"state_init";
"validate_transaction";"verify_stateless_new_payload"]).
Definition YhVj:=outside_names(map strlit["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"main";
"process_checked_system_transaction";"process_create_message";"process_general_purpose_requests";"process_message";
"process_message_call";"process_transaction";"process_unchecked_system_transaction";"run_attempt";"run_frames";
"verify_stateless_new_payload"]).
Example ts_checks:forallb(Qag.entry_ok(strlit "ts")YhVi)(functions guestAst)=true/\ keeps_key(strlit "ts")YhVi YeWh=true/\keeps_key(strlit "ts")YhVi YaA=true/\ excludes_site driver_mark outside_driver Qc4.fresh_tx_call=true/\ forallb(YaD(mentions(strlit "run_frames"))YhVj)(functions guestAst)=true/\ excludes_site(mentions(strlit "run_frames"))YhVj Qc4.fresh_tx_call=true/\ mentions(strlit "run_frames")YaA=true/\mentions(strlit "run_frames")body=false/\ driver_mark driver=true/\driver_mark body=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YhVk {F}(first mid u:state 64 F)q:code first=Yi ->evaluate(Qc4.fresh_tx_call,first)=(None,mid) ->reached body first q u -> (driver_mark q=true/\driver_mark body=false \/mentions(strlit "run_frames")q=true/\mentions(strlit "run_frames")body=false) ->reached YeWh mid q u/\FLOOKUP(globals u)(strlit "ts")=FLOOKUP(globals mid)(strlit "ts").
Proof.
intros C Fresh R Mark.
destruct ts_checks as(Closed&Rest&_&FreshD&ClosedF&FreshF&_).
assert(Cm:code mid=Yi).
{ refine(YN _ _ C _ _(_:reached(Seq Qc4.fresh_tx_call YeWh)first YeWh mid)).
eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]. }
rewrite YHw in R.
destruct(rs_seq _ _ _ _ _ R)as[(Eq&_)|[Inside|(m&Em&Rr)]].
- exfalso;rewrite Eq,<-YHw in Mark;destruct Mark as[(A&B)|(A&B)];congruence.
- exfalso;destruct Mark as[(A&_)|(A&_)].
+pose proof(YaR driver_mark outside_driver(proj1 driver_unique_tables)_ first q u C FreshD Inside);congruence.
+pose proof(YaR(mentions(strlit "run_frames"))YhVj ClosedF _ first q u C FreshF Inside);congruence.
- rewrite Fresh in Em;injection Em as<-.
split;[exact Rr|exact(proj2(Yaf(strlit "ts")YhVi Closed YeWh mid q u Cm Rest Rr))].
Qed.
Corollary YhVl {F}(first mid head:state 64 F):code first=Yi ->evaluate(Qc4.fresh_tx_call,first)=(None,mid) ->reached body first driver head ->FLOOKUP(globals head)(strlit "ts")=FLOOKUP(globals mid)(strlit "ts").
Proof.
intros C Fresh R;destruct ts_checks as(_&_&_&_&_&_&_&_&Dm&Db).
exact(proj2(YhVk first mid head driver C Fresh R(or_introl(conj Dm Db)))).
Qed.
End Qc6Q.
Module Qc6R.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import QZ Qc6P.
Import ListNotations.
Open Scope N_scope.
Import string.
Import mlstring.
Import Parameters.
Import Qad Qdw QdB Qaa Qwm Qau.
Import Ast.
Import QazA QaB QZm Qc4 Qc6Q Qbqw QQ Qaf QG QJ QN QT QaH QnJ.
Local Opaque Yi guestAst evaluate.
Theorem YhVm {F}(start sys fin after prepared_state head:state 64 F)rv bs tx msg fence first owns:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return rv),fin) ->reached(Yh guestFn_process_unchecked_system_transaction)sys driver head ->YaV head bs tx msg fence first owns ->fresh_keep_h sys prepared_state tx -> (forall a,w2n a+8<=scratchStart ->memory head a=memory prepared_state a) ->YbF after msg ->Yl prepared_state msg 152=Yl after msg 152/\Yl prepared_state msg 160=Yl after msg 160 -> (YbF head msg/\Yb7 head tx) /\YhVg head tx.
Proof.
intros M Base Sys Run Driver Tables K Low Warm(A&B).
pose proof(YN _ _(proj1 M)_ _ Sys)as C.
rewrite YHw in Run,Sys.
destruct(YaG Qc4.fresh_tx_call YeWh sys fin rv eq_refl Run)as(mid&Fresh&_).
assert(Visit:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|apply seq_left_run]. }
destruct(YeWg start sys mid M Base Visit Fresh)as(tx0&Ts&Fields).
pose proof Tables as(hp&_&_&_&_&_&High&_&Tx&Fence&Msg&Bound&_&T&_).
rewrite(YhVl sys mid head C Fresh Driver),Ts in T;injection T as<-.
change(w2n Yy)with scratchStart in High.
assert(Fit:scratchStart<dimword 64)by(vm_compute;reflexivity).
split.
2:{ destruct(YcQa start sys mid M Base Visit Fresh)as(base&stop&Slot&_&_&_&Init).
rewrite Ts in Slot;injection Slot as<-.
refine(YhVh mid head bs tx0 msg fence first owns _ _ Init Tables _ _).
- intros j I;assert(J:j<=56)by(cbn[List.In]in I;lia).
unfold Yl;rewrite Low by(rewrite Yq by lia;lia).
apply(K mid Fresh);left;unfold YD;rewrite Yq by lia;lia.
- intros j tab I Cell End.
unfold Yl;rewrite Low by(rewrite Yq by lia;lia).
apply(K mid Fresh);right;exists j,tab;split;[cbn[List.In]in I|-*;tauto|split;[exact Cell|]].
unfold YD;rewrite Yq by lia;lia. }
split.
- apply(Ysb prepared_state head msg ltac:(lia));[intros a[_ End];apply Low;lia|].
change(w2n msg+176<=w2n(theWord(Yl prepared_state msg 152)) /\w2n(theWord(Yl prepared_state msg 152))+88<=w2n(theWord(Yl prepared_state msg 160))).
rewrite A,B;exact Warm.
- apply(Yic mid head tx0 Fields);intros spec I;pose proof(YDh spec I).
unfold Yl;rewrite Low by(rewrite Yq by lia;lia).
apply(K mid Fresh);left;unfold YD;rewrite Yq by lia;lia.
Qed.
End Qc6R.
Module Qc6S.
Import Qbc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QcG QaF FrameIterationWork Qap QQ Qby QaD Qab.
Import QJ.
Open Scope N_scope.
Import RegisteredStackPhrase QaF.
Import Ast.
Import QN QT.
Local Opaque evaluate Yi dispatcher guestAst.
Import QaE Qas QyS QeG QU.
Import ProtectedGlobal.
Import Qb5r Qb5o Qgl Qdz Qbp Qa3 QaP QaH FrameIterationWork.
Import panLang.
Import QT QN QQ Qgk QaH QJ Qa3 QaP Qab QU QaD.
Import QaF Qap FrameIterationWork Qbc.
Import Qa2.
Import finite_map alist.
Import extra.
Import QN QT QJ QU.
Import asm.
Import QPP QQh Qow Quj Q8G QbX Qcs.
Import FrameIterationWork QeG Qa3.
Import Qab QaF Qgl Qkz Qdz Qm2 Qb63 Qb64 Qlx Qb62 QzU Qb51 Qk2 Qlc.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qbc QaQ Qap.
Import QeG QaH QaF FrameIterationWork QJ Qab QaD.
Import Qby QQ ProtectedGlobal.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY QaE Qa9 QMb Qr5 QLL.
Import panProps.
Import words alignment.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qef.
Import Classical.
Import QJ QU QbX Qkm Qe0 Qqb.
Import Qwr Qqf QD2 Qap QpM QME QN QaE Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import SiteTracker.
Import Qab Qat QQ.
Import QiN QTA QaQ QaT QjJ QCJ QRY Qdz Qby QyS Qb50 QzU Qb51 Qb66.
Import FlooredDriverReturn Qb68 Q80 QaD.
  Theorem YhVn {F}(head last tailfin:state 64 F)rv bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo lower:let P:=fun x:state 64 F=>Yks x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo in mapped head ->Ydg head bs pl rows n bo arr tx log builder msg fence first ->sourceBase<=w2n bs ->w2n floor<=w2n first ->w2n bs+80<=w2n log ->YHc head tx log address -> (forall a b,reached driver head Yz a ->evaluate(Yz,a)=(None,b) -> ~YeuU a ->P a ->P b) -> (forall a ep fin,reached driver head Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(epilogue_call,a)=(None,ep) ->reached Ybo a Ygx ep ->P ep ->evaluate(Ygx,ep)=(None,fin) ->P fin) ->evaluate(driver,head)=(Some(panSem.Return rv),last) ->lower<=clock last ->Yj tailfin=Yj last ->P tailfin \/exists ep fin,mapped ep/\P ep/\evaluate(YoO,ep)=(None,fin) /\Yj tailfin=Yj fin.
Proof.
intros P M Tables Low Fit Before Seed Other Child Run Time Exit.
destruct(Yeud head bs pl rows n bo arr tx floor log kbuf address builder msg fence first Tables Low Fit Seed)as(hp&os&fs&ws&J&Cap&Dir&Targets&Layout&Owners&Ext&Reg).
assert(Start:P head).
{ exists nil;split;[|apply Yerx].
exists(n2w 0),nil;split;[exact J|split;[exact Cap|split;[exact Dir|split;[exact Targets|split;[exists hp,os,fs,ws;exact Layout|exact(conj Owners(conj Ext Reg))]]]]]. }
destruct Seed as(_&Addr&After&_).
assert(Log:YS bs pl rows n bo arr tx log builder fence first log YP).
{ left;left;right;right;right;left;right;split;reflexivity. }
unfold sourceBase in Low.
destruct(YeuZ bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ltac:(lia)Addr ltac:(lia)Log Before After head last rv lower M Start Other Child Run Time)as[H|(ep&fin&Me&Pe&Eval&Fr)].
- left;exact(YYT last tailfin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit H).
- right;exists ep,fin;exact(conj Me(conj Pe(conj Eval(eq_trans Exit Fr)))).
Qed.
End Qc6S.
Module Qc6T.
Import QaD QaH QaU Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QU.
Open Scope N_scope.
Import Parameters.
Import Qak QQ QY QG.
Import SourceSemantics.
Import Qac Qah QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qac Qak QaB Qab.
Import alignment.
Import QbQ Qg4 Qd8 Qbj Qck QaH QbP QaG.
Import Qb68 Q80 Qc6S QzU Qb63 FrameIterationWork QaF Qgl Qlx Qbr Qch.
  Import Qb6F QbqT Q6W Qas QaD.
Theorem YhVo input ctxt s0 k lower s t child bs pl rows n bo arr tx log buf cell directory floor(owns:word 64->N->Prop)msg fence first address lo tailfin:let P:=fun x:state 64 HostMemory.HostMemory=>Yks x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start Ycj s ->lower<=clock s ->YF s child -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YWP bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)s ->evaluate(Ycj,s)=(Some(panSem.Return(ValWord child)),t) ->YkC s child ->YHc s tx log address ->sourceBase<=w2n bs ->w2n bs+80<=w2n log ->lower<=clock t ->Yj tailfin=Yj t ->exists head last out,reached Ycj s driver head/\evaluate(driver,head)=(Some(panSem.Return out),last) /\ Yj tailfin=Yj last/\YHc head tx log address/\ YWP bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)head/\ (forall a,w2n a+8<=scratchStart ->memory head a=memory s a) /\ ((forall a b,reached driver head Yz a ->evaluate(Yz,a)=(None,b) -> ~YeuU a ->P a ->P b) -> (forall a ep fin,reached driver head Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(epilogue_call,a)=(None,ep) ->reached Ybo a Ygx ep ->P ep ->evaluate(Ygx,ep)=(None,fin) ->P fin) ->P tailfin \/exists ep fin,mapped ep/\P ep/\evaluate(YoO,ep)=(None,fin) /\Yj tailfin=Yj fin).
Proof.
intros P D start U Saved Site Time Ev Cover Catalog Run Quiet Seed Low Before Cut Back.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Y0a input ctxt s0 k lower s child D U Saved Site Time Ev)as(rec&Fr&Cur&Floor&Gap).
destruct(YaG start_call Yqq s t _ eq_refl Run)as(next&Call&Tail).
destruct(Ydh s next None _ _ Call)as(p&ls&sh&rv&mid&Ent&Body&End&_).
assert(Fn:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
pose proof Ent as(vs&Args&Lookup&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lookup)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(Ren:reached Ycj s(Yh guestFn_frame_start)en)by(eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|eapply called_run;exact Ent]).
assert(Step:reached Ycj s Yqq next)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]).
pose proof(path_mapped _ _ _ _ Ms Step)as Mn.
destruct(YaG drive(panLang.Return(Var Local(strlit "child")))next t _ eq_refl Tail)as(back&Drive&Ret).
destruct(Ydh next back None _ _ Drive)as(q&ds&rt&out&last&Enter&Dr&Exit&_).
assert(Fd:FLOOKUP Yi(strlit "run_frames")=Some([],(driver,One)))by(vm_compute;reflexivity).
pose proof Enter as(ws&As&L&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mn)Fd L)as ->.
set(head:=set_locals ds(dec_clock next))in*.
assert(Rhead:reached Ycj s driver head)by(eapply reached_child;[eapply reached_child;[exact Step|apply seq_left_run]|eapply called_run;exact Enter]).
assert(Last:Yj t=Yj back)by(rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;destruct(FLOOKUP(locals back)(strlit "child"))in Ret;[|discriminate Ret];destruct(_<=?_)in Ret;[injection Ret as _<-;reflexivity|discriminate Ret]).
assert(EmptyE:empty_word en)by(exact(Ye8 input ctxt s0 k QG.entry_call(Yh guestFn_frame_start)en(strlit "evm_empty")D(reached_trans _ _ _ _ _ _ Site Ren)ltac:(cbn;auto))).
assert(In:Yj en=Yj s)by reflexivity.
pose proof(@Yeus _ bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)s en In Catalog)as Beg.
pose proof(Yh3a en mid child rec rv bs pl rows n bo arr tx log buf cell directory floor msg fence first owns Cover Ms EmptyE Ev Cur Fr Floor Gap Quiet(proj1 Beg)(proj2 Beg)Body)as Started.
assert(AtHead:Yj head=Yj mid)by exact End.
pose proof(@Yeus _ bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)mid head AtHead Started)as Joint.
pose proof(YC8 head bs tx msg fence first owns _ Cover(proj1 Joint))as Tables.
assert(Empty:empty_word s)by exact(Ye8 input ctxt s0 k _ _ s(strlit "evm_empty")D Site ltac:(cbn;auto)).
assert(Cells:Yer child)by(apply YlU;rewrite<-(proj2 Ms);apply(Ycr s child _ Ms Fr);[lia|reflexivity|lia|reflexivity]).
pose proof(Yeue s next head child rec tx log address Ms Ev Cur Floor Gap Cells Empty Quiet Call eq_refl Seed)as HeadSeed.
pose proof(YaP _ _ _ _ Rhead)as Bound;rewrite Run,Dr in Bound;cbn[snd]in Bound.
pose proof(eq_trans Back(eq_trans Last Exit))as Final.
exists head,last,out;split;[exact Rhead|split;[exact Dr|split;[exact Final|split;[exact HeadSeed|]]]].
split;[exact Joint|]. split.
- exact(proj1(Q9w.YedF s next child rec Ms Ev Cur Floor Gap Cells Empty(or_introl Quiet)Call)).
- intros Other Child;exact(YhVn head last tailfin out bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo lower(path_mapped _ _ _ _ Ms Rhead)Tables Low(N.le_refl _)Before HeadSeed Other Child Dr ltac:(lia)Final).
Qed.
End Qc6T.
Module Qc6U.
Import Qee Q8h Qj5 Qc6K QbD Qc6M Qc6N Qc6O Qc6R QdB Qah Qaw QnJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD Qb3 Qdw Qad0 Qas Qd8 Qck Qawb Qg4 Qai Qb9 QaU QbU QfF QZ QaH QU QpM QaG QY Qab QN QT Qaf QJ QQ QG Qt5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qb5J Qb6F.
  Import Qau.
  Import Qbqw Qawb QaH Qck Q80 Q6E Qb5X Qbb.
Import Qc30 Qc6T Q2o Qji QzU FrameIterationWork QaF Qlx Qgl Qb63 Qb8.
  Import QaM QbqU Qb4 Qc6P.
Theorem YhVp input ctxt s0 k out beacon sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM beacon ->reached YaM beacon body sys ->Yj sys=Yj beacon ->reached QG.entry_call start Yaq out ->reached Yaq out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->Y8v sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists after tailfin child msg before last packet tx log buf directory floor fence first target stop address,YNN after tx log address/\fresh_keep_h sys after tx/\ Ya after(strlit "msg")msg/\YbF after msg/\ FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ reached body sys YaA after/\evaluate(YaA,after)=(Some(panSem.Return(ValWord child)),tailfin) /\ reached body sys Yec before/\Ya before(strlit "out")packet/\ evaluate(Yec,before)=(Some(panSem.Return rv),last) /\ Yj fin=Yj last/\clock fin=clock last/\ Ya sys(strlit "target")target/\system_builder_geometry sys bs tx arr buf floor/\ w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop/\ let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(YWP bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)tailfin ->YWP bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)before) /\ (forall a,YD tx 72 a ->memory before a=memory tailfin a) /\ (exists launch launched head final ret,reached YaA after Ycj launch/\ evaluate(Ycj,launch)=(Some(panSem.Return(ValWord child)),launched) /\ YkC launch child/\YF launch child/\YaV launch bs tx msg fence first owns/\ reached Ycj launch driver head/\evaluate(driver,head)=(Some(panSem.Return ret),final) /\ Yj tailfin=Yj final/\YHc head tx log address/\ YWP bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)head/\(Ycs head/\(forall ev,YF head ev ->Yad head ev) /\Y4h head/\((forall ev,YF head ev ->YdU head ev) /\YJF head) /\(forall ev,YF head ev ->Yl head ev 112=panSem.Word msg)) /\ (YbF head msg/\Yb7 head tx) /\YhVg head tx/\ let Live:=fun x:state 64 HostMemory.HostMemory=>Yks x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)in((forall a b,reached driver head Yz a ->evaluate(Yz,a)=(None,b) -> ~YeuU a ->Live a ->Live b) -> (forall a ep fin,reached driver head Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(epilogue_call,a)=(None,ep) ->reached Ybo a Ygx ep ->Live ep ->evaluate(Ygx,ep)=(None,fin) ->Live fin) ->Live tailfin \/exists ep fin,mapped ep/\Live ep/\evaluate(YoO,ep)=(None,fin) /\Yj tailfin=Yj fin)).
Proof.
intros D start Beacon Enter BSFrame Out Site U P Time Run Catalog Cell.
destruct(YhVe input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Time Run Catalog Cell)as(after&tailfin&child&msg&before&last&packet&tx&log&buf&directory&floor&fence&first&target&stop&address&AF&TA&MsgA&WarmA&JournalName&After&Tail&Before&Packet&Incorporate&End&Clock&TargetName&TargetLow&TargetNear&TargetAtChild&TargetRead&Builder&Fit&Span96&PacketPublish&TxKeep&Prep).
set(owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len H;now left).
pose proof AF as(AFit&LF0&_).
assert(B80:w2n bs+80<=w2n log).
{ pose proof(evaluate_clock _ _ _ _ Run)as Tsys.
exact(YhQ8 input ctxt s0 k out sys lower bs pl rows n bo arr cell tx buf floor log D Out Site ltac:(lia)U P Catalog Builder JournalName). }
exists after,tailfin,child,msg,before,last,packet,tx,log,buf,directory,floor,fence,first,target,stop,address;split;[exact AF|];split;[exact TA|];split;[exact MsgA|];split;[exact WarmA|];split;[exact JournalName|].
split;[exact After|split;[exact Tail|split;[exact Before|split;[exact Packet|split;[exact Incorporate|split;[exact End|split;[exact Clock|]]]]]]].
split;[exact TargetName|split;[exact Builder|split;[exact Fit|split;[exact Span96|split;[exact PacketPublish|split;[exact TxKeep|]]]]]].
assert(Cut:lower<=clock tailfin).
{ pose proof(YaP _ _ _ _ After)as H;rewrite Run,Tail in H;cbn[snd]in H;lia. }
assert(Un:YC QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S0 A E B Arenas;exact(U p x f args b ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YB QG.entry_call start(lower+1))by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
assert(Ready: (exists s,reached YaA after prepared s/\YHc s tx log address/\fresh_keep_h sys s tx/\ evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),tailfin) /\ YF s child/\YaV s bs tx msg fence first owns/\ Ypw s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ dispatch_startup_fields after s child msg/\ (Yl s msg 168=Word(n2w 1) \/memory s target=memory after target)) -> (exists launch launched head final ret,reached YaA after Ycj launch/\ evaluate(Ycj,launch)=(Some(panSem.Return(ValWord child)),launched) /\ YkC launch child/\YF launch child/\YaV launch bs tx msg fence first owns/\ reached Ycj launch driver head/\evaluate(driver,head)=(Some(panSem.Return ret),final) /\ Yj tailfin=Yj final/\YHc head tx log address/\ YWP bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)head/\(Ycs head/\(forall ev,YF head ev ->Yad head ev) /\Y4h head/\((forall ev,YF head ev ->YdU head ev) /\YJF head) /\(forall ev,YF head ev ->Yl head ev 112=panSem.Word msg)) /\ (YbF head msg/\Yb7 head tx) /\YhVg head tx/\ let Live:=fun x:state 64 HostMemory.HostMemory=>Yks x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)in((forall a b,reached driver head Yz a ->evaluate(Yz,a)=(None,b) -> ~YeuU a ->Live a ->Live b) -> (forall a ep fin,reached driver head Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(epilogue_call,a)=(None,ep) ->reached Ybo a Ygx ep ->Live ep ->evaluate(Ygx,ep)=(None,fin) ->Live fin) ->Live tailfin \/exists ep fin,mapped ep/\Live ep/\evaluate(YoO,ep)=(None,fin) /\Yj tailfin=Yj fin))).
{ intros(s&At&Seed&TxS&Actual&Child&Group&Bound& (Link&Flag&Code) &Operand).
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ After At)))as Root.
destruct(Yhh _ _ _ _ root_frame_launch_path _ _ _ _ _(reached_root prepared s)Actual)as(launch&launched&Path&Visit&_&Call).
pose proof(evaluate_clock _ _ _ _ Actual)as STime.
pose proof(YaP _ _ _ _ Visit)as LTime;rewrite Actual,Call in LTime;cbn[snd]in LTime.
pose proof(evaluate_clock _ _ _ _ Call)as Earlier.
destruct(Yh3b input ctxt s0 k lower s launch bs pl rows n bo arr tx log buf cell directory floor msg fence first owns D Un Pn Root ltac:(lia)Path Cover Group Bound)as(Names&LaunchTables&LaunchCatalog).
assert(LaunchTime:lower<=clock launch)by lia.
assert(Active:YF launch child)by(unfold YF;now rewrite Names).
assert(SeedLow:YHc launch tx log address/\(forall a,w2n a+8<=scratchStart ->memory launch a=memory s a)).
{ destruct(Y0a input ctxt s0 k lower launch child D Un Pn(reached_trans _ _ _ _ _ _ Root Visit)LaunchTime Active)as(recL&FrL&CurL&FloorL&GapL).
assert(BoundRecL:FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord recL))by(now rewrite Names in CurL).
assert(RoomL:w2n child+280<=dimword 64).
{ destruct(Yuu child FrL)as(HL&_).
change scratchEnd with 2965299200 in HL;change(dimword 64)with 18446744073709551616;lia. }
assert(CL:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ CL _ _ Root)as CsL.
assert(LowMem:forall a,w2n a+8<=scratchStart ->memory launch a=memory s a)by(intros a La;exact(YhQ7 s launch recL CsL BoundRecL FloorL ltac:(lia)Path a ltac:(lia))).
split;[|exact LowMem]. exact(Yeti s launch tx log address Seed(fun k _=>f_equal(fun g=>FLOOKUP g k)Names)(YbH _ _ _ _ Visit)LowMem). }
destruct SeedLow as(SeedL&LowL).
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as ToLaunch.
pose proof(evaluate_clock _ _ _ _ Run)as SysTime.
pose proof(YdZe input ctxt s0 k sys lower target beacon D Beacon Enter BSFrame TargetName ltac:(lia)U P Ycj launch ToLaunch)as Miss.
assert(Quiet:YkC launch child).
{ destruct(Y0a input ctxt s0 k lower launch child D Un Pn(reached_trans _ _ _ _ _ _ Root Visit)LaunchTime Active)as(rec&Fr&Cur&Floor&Gap).
assert(BoundRec:FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Names in Cur).
assert(Room:w2n child+280<=dimword 64).
{ destruct(Yuu child Fr)as(H&_).
change scratchEnd with 2965299200 in H;change(dimword 64)with 18446744073709551616;lia. }
pose proof Group as(hp&old&fresh&warm&_&_&High&BsEnd&TxEnd&Fence&MsgEnd&WarmEnd&_).
change(w2n hp<=scratchStart)in High.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ C0 _ _ Root)as C.
apply(YeFy s launch child rec msg target C BoundRec Floor Gap Room ltac:(lia)ltac:(lia)Path Link Flag).
destruct Code as[Disable|To];[now left|].
destruct Operand as[Disable|Preserved];[now left|].
right;split;[now rewrite To|intro Held;exact(Miss(eq_trans Held(eq_trans Preserved TargetRead)))]. }
destruct(Ykq _ _ _ _ _ Path _ _ Call)as(z&Back&Framed).
rewrite Actual in Back;injection Back as<-.
pose proof(YaP _ _ _ _ Visit)as T;rewrite Actual,Call in T;cbn[snd]in T.
destruct(YhVo input ctxt s0 k lower launch launched child bs pl rows n bo arr tx log buf cell directory floor owns msg fence first address(w2n packet+96)tailfin D Un Pn ToLaunch LaunchTime Active Cover(conj LaunchTables LaunchCatalog)Call Quiet SeedL ltac:(lia)B80 ltac:(lia)Framed)as(head&final&ret&PathH&RunH&Fr&ReadyH&Joint&LowH&Cases).
pose proof(YhVb input ctxt s0 k lower out sys fin rv bs pl rows n bo arr cell s launch launch launched child head D U P Out Site(reached_trans _ _ _ _ _ _ Out Site)Time Run(YetH sys bo arr pl rows n bs cell Catalog)Cell(reached_trans _ _ _ _ _ _ After At)ltac:(lia)Path eq_refl(reached_trans _ _ _ _ _ _ After(reached_trans _ _ _ _ _ _ At Visit))LaunchTime Active Quiet Call PathH)as(Slot&P1&P2&P3&P4).
assert(SlotHead:forall ev,YF head ev ->Yl head ev 112=panSem.Word msg)by(intros ev E;rewrite Slot by exact E;exact Link).
pose proof(conj P1(conj P2(conj P3(conj P4 SlotHead))))as Placed.
pose proof(YhVf input ctxt s0 k beacon sys fin lower rv after msg s D Beacon Enter BSFrame U P Time Run After MsgA At)as Access.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(YhVm start sys fin after s head rv bs tx msg fence first owns M(Yaa _ _ _ D) (reached_trans _ _ _ _ _ _ Out Site)Run(reached_trans _ _ _ _ _ _ After(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit PathH))) (proj1 Joint)TxS(fun a K=>eq_trans(LowH a K)(LowL a K))WarmA Access)as(Orders&Marks).
exists launch,launched,head,final,ret;exact(conj(reached_trans _ _ _ _ _ _ At Visit)(conj Call(conj Quiet(conj Active(conj LaunchTables(conj PathH(conj RunH(conj Fr(conj ReadyH(conj Joint(conj Placed(conj Orders(conj Marks Cases))))))))))))). }
destruct Prep as[(_&_&_&Normal)|(raised&dispatch&ended&val&finish&post&end_&YK7&RaisedReturn&ToDispatch&_&_&ToPost&Raised&_&_&_&_&_&_&_&_&_&_&_&Normal&Exn)].
- exact(Ready Normal).
- destruct raised.
+pose proof(evaluate_clock _ _ _ _ Run)as Ct.
destruct(YhVd input ctxt s0 k beacon sys lower D Beacon Enter BSFrame ltac:(lia)U P fin rv after Run Time After)as(mid&Ok).
pose proof(eq_trans(eq_sym Ok)(RaisedReturn eq_refl))as Bad;discriminate Bad.
+exact(Ready(proj2(proj2(Normal eq_refl)))).
Qed.
End Qc6U.
Module Qc6V.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QN QT Qab QZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QfS QL5 QLX QLM.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qb8Y Qb8Z QHk Q5B Qaa.
Lemma YhVq {F}(s t:state 64 F)lo buf(hp:word 64):initialized_builder_tables s lo buf builder_rows ->w2n buf<=w2n hp ->slab_kept lo buf s t ->Yl t lo 24=Word(n2w 0).
Proof.
intros Built Bound Keep.
destruct(Ye8Y s lo buf hp Built Bound)as(last&Name&Ix&Size&End&ks&ns&ord&half&Layout&_).
destruct Layout as(_&_&_&_&_&_&_&_&_& (_&Pos) &_).
change(Yl s lo 24=Word(n2w 0))in Pos;unfold Yl in*.
rewrite Keep;[exact Pos| |];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Import QEj.
End Qc6V.
Module Qc6W.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qcb QG Qb8 QaiF QtV QJ QN QT Qab QY QU Qai Qan Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QkP QfS QbU QL5 QLX QLM.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qb8Y Qb8Z Qau QaQ Qc6V QdO Qt5 QbU QaD Qb3 Qas QfF.
Import QawH QawG QfA QzC Qaa Qan Qc1.
Theorem YhVr input ctxt s0 k b sys en lower bs pl rows n bo arr tx log buf cell floor fence head packet stop target:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence head)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM b ->Ya b(strlit "pl")pl ->reached YaM b sys_body sys ->Yj sys=Yj b ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya sys(strlit "target")target ->reached sys_body sys YaY en ->YbR sys bo arr pl rows n bs cell ->system_builder_geometry sys bs tx arr buf floor ->exists nib,let lo:=N.max(w2n nib+64)(w2n YG)in FLOOKUP(globals en)YaF=Some(ValWord nib) /\w2n pl+64<=w2n bs/\w2n(YE bs)+52<=w2n bo/\w2n bo+72<=dimword 64/\ forall a,Yf6 pl bo a ->(104<=w2n a/\w2n a+8<=floor) /\Yew owns lo bs arr buf a.
Proof.
intros owns D start Beacon Local At Frame Cut U P Target Here Prior Geometry.
pose proof(reached_trans _ _ _ _ _ _ Beacon At)as Root.
destruct(YeFS input ctxt s0 k b sys YaY en pl target lower D Beacon Local Root Target Cut U P Here)as(nib&Name&N0&N1&TP).
destruct(YeFR input ctxt s0 k sys lower target D Root Cut U P Target)as(b2&hdr&bo2&ar&pl2&r2&n2&bs2&Earlier&B2&First& (BO&Hb&_) &_&_& (_&BS&_) &Order&_).
assert(b2=b)by exact(YeT start b2 b(evaluate_decls_functions _ guestAst s0 D)B2 Beacon);subst b2.
destruct Prior as((Bs&PlLow&PlEnd&_) & (idx&hp&key&journal&bl&tab&_&_&_&_&_&_&_&Arr& (Bo&_) &_) &_).
assert(G:globals sys=globals b)by exact(f_equal(@globals 64 _)Frame).
rewrite<-G,Bs in BS;injection BS as<-. rewrite<-G,Bo in BO;injection BO as<-.
destruct Geometry as[Key[BL TL]Bound Buf Al End Floor].
assert(PL:w2n pl+64<=dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BE:w2n bo+72<=dimword 64)by(pose proof(w2n_lt arr);lia).
assert(Scratch:w2n(YE bs)+52<=w2n bo)by lia.
exists nib;cbn zeta;refine(conj Name(conj PlEnd(conj Scratch(conj BE _)))).
intros a Field;destruct(YvX bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a PL BE Field)as(p&len&R&W).
assert(Cover:exists p len,owns p len/\YD p len a)by(exists p,len;split;[left;left;left;exact R|exact W]).
destruct Field as[<-|[<-|[<-|[<-|[]]]]];unfold Yew;rewrite Yq by lia;repeat split;try lia;try(left;lia);try(right;lia);exact Cover.
Qed.
End Qc6W.
Module Qc6X.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import Qat.
Import ListNotations.
Open Scope N_scope.
Import string.
Import mlstring.
Import Parameters.
Import QaT Qa9 QaQ.
  Import Ast.
Import QfF QJ QT.
  End Qc6X.
Module Qc6Y.
Import Qbq7 Qaa Qbpk Qb7s Qboq Qev QU QF5 QnJ QN Qaf Qbr9 QbrA Qb5X Qaw9 QfF Qb8 Qc4T QvS Qb7v.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaR QQ QG QY Qab QT QJ Qb9.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import QaD QZ Qas Qb3 QU QbU QeN Qcv QfA Qaa QJ.
Import alignment.
Import QzC Qht Qev Qan Qai QaU.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import panLang.
Import QzC.
Local Abbreviation scan_loop:=(While outer_guard YbX).
Import QKV Qat Qau Qae.
Import Qyq QCP QvS QaR.
  Import QB8 QuN Qt5 Qev Qaw Qai Qya.
Import list.
Import pan_commonProps.
Import Qan Qat Qau Qae QBX QaD QU QY QQ QT QJ QZ QaR Qas.
Import Base.
Import words alignment.
Import QT QU QQ Qab QJ Qau Qae.
Import Qb3 QaD QG Qht QeN Qas QvS QbpG.
Import Qyq QaR QuJ Qya QzC QuN Qtz Qr3 QB8 Qat QZ Qc40 QzU Qlx QnJ Qb7v QBX QdB Qyg Qaa Qc6W Qc6C QKn QaCw QbU Qt5 QaU.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import Qbq9.
Theorem first_joined_incorporation input ctxt s0 k out beacon(sys en t tailfin last returned after:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower livefloor kbuf address target rv child:let wanted:=Yf6 pl bo in let seed:=YSQ en dir buf packet in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YNV u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Yc3 u bs tx buf arr msg owns X in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out sys_body sys ->reached QG.entry_call start YaM beacon ->Ya beacon(strlit "pl")pl ->reached YaM beacon sys_body sys ->Yj sys=Yj beacon ->Ya sys(strlit "target")target ->Y8v sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->system_builder_geometry sys bs tx arr buf floor ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->evaluate(sys_body,sys)=(Some(panSem.Return rv),returned) ->lower<=clock returned ->reached sys_body sys Yec en ->Ya en(strlit "out")packet ->evaluate(YaY,en)=(None,t) ->evaluate(Yn5,t)=(Some(panSem.Return rv),last) ->Yj returned=Yj last ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Tables en ->Yjp en bs tx buf arr ->Ye3 en bs arr ->reached sys_body sys YaA after ->evaluate(YaA,after)=(Some(panSem.Return(ValWord child)),tailfin) ->let P:=fun t=>Yks t bs pl rows n bo arr tx livefloor log kbuf address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)in((exists h0 o,Yn tailfin h0/\Yhu tailfin tx h0 o nil) \/P tailfin \/exists ep fin,mapped ep/\P ep/\evaluate(YoO,ep)=(None,fin) /\Yj tailfin=Yj fin) ->let bytes:=w2n stop-w2n packet in 96<=bytes ->w2n msg+176<=w2n packet ->YFP en bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->Yl en dir 24=Word(n2w 0) ->YbF tailfin msg ->Yb7 tailfin tx ->YvI tailfin bs ->exists b final hp0 outer sources,reached YaY en Ybb b/\ evaluate(Ybb,b)=(None,final) /\Yj b=Yj en/\ Yhu b tx hp0 outer sources/\ ((exists h0 o,Yn tailfin h0/\Yhu tailfin tx h0 o nil) ->sources=nil) /\ (((exists v,YgF sources v) ->wanted(pl+n2w 48)%w/\ Yh2t b bs pl tx msg fence first seed/\ forall mid,reached Ybb b Ybf mid ->let Loop:=fun X u=>Yj9 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Done:=fun u=>((exists X,Loop X u/\Yc3 u bs tx buf arr msg owns X/\Yhf u hp0 sources X/\Yll u bs bo buf(Yc9 sources) /\Yjp u bs tx buf arr) /\YbA u msg) /\Ymf b u tx wanted/\YjN mid u tx in(forall s X,reached Ybf mid(Yh guestFn_idx_start_storage)s ->Done s ->YlA s msg ->Loop X s ->Yc3 s bs tx buf arr msg owns X ->Yh2I mid s bs pl msg X ->FLOOKUP(globals s)Ybm=Some(ValWord buf) -> (forall addr,Ya s(strlit "addr")addr ->Ynr s tx addr) ->YP5 start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X(YuN s sources) /\ forall t v,evaluate(Yh guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->Yh2I mid t bs pl msg(Ygb s t X))) -> (forall y,sources<>nil ->reached YaY en YTb y ->YhSt y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop) ->YNZ sys returned rv bs pl rows n bo arr cell).
Proof.
intros wanted seed owns Reg Tables D start Out Site Beacon Local First Frame Target Pair Cell Geo Journal Run Cut Tail Name Inc Mark Last U P Init Cb Rb After Child Live Ret bytes Len Packet Cat Zero Warm Fields0 Em0.
pose proof(YetH sys bo arr pl rows n bs cell Pair)as Prior.
destruct(YeFG input ctxt s0 k out sys returned lower bs pl rows n bo arr cell rv en packet D Out Site U P Cut Run Prior Cell Tail Name)as(Early&_).
destruct(Yh4U input ctxt s0 k out sys returned lower bs pl rows n bo arr cell rv D Out Site U P Cut Run Pair Cell)as(a2&f2&c2&b2&p2&A2&T2&B2&O2&D2&E2&K2&G2).
destruct(Yh4X sys after tailfin en a2 f2 b2 child c2 packet p2(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(reached_trans _ _ _ _ _ _ Out Site))After Child Tail Name A2 T2 B2 O2 D2 E2 K2 G2)as(Dom&Byte&Keep&Keys).
  assert(Rt:Y7 tailfin bs tx msg fence first owns).
{ destruct Init as(X&_& ((TablesE&_) &_) &_).
pose proof TablesE as(_&_&_&_&_&_&_&BL0&TL0&MF0&_).
refine(Yh31 en tailfin bs tx msg fence first owns packet bytes TablesE(or_intror(conj eq_refl eq_refl))Len ltac:(lia)ltac:(lia)Packet ltac:(unfold bytes in Len;pose proof(w2n_lt stop);lia)_ _ _(eq_sym Dom) (eq_sym Byte) (fun a Outside=>eq_sym(Keep a Outside))).
all:symmetry;apply Keys;cbn;tauto. }
assert(Stable:YbA en msg/\w2n dir<=w2n buf).
{ destruct Init as(X&_& ((TablesE&Catalog) &Span&_) &_).
split.
- assert(Fit:w2n packet+96<=dimword 64)by(unfold bytes in Len;pose proof(w2n_lt stop);lia).
assert(W:YbF en msg).
{ refine(Ysb tailfin en msg ltac:(lia)_ Warm).
intros a Within;apply Keep;intros i I E;subst a.
unfold YD in Within;rewrite Yq in Within by lia;lia. }
exact(YenZ en bs pl rows n bo arr tx log buf cell dir floor msg fence first owns Cat TablesE(proj1 W)(proj2 W)).
- destruct Catalog as(h&parts&records&zones&old&fresh&index&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_&_&ix&Nix&_&Ready&_) &_).
pose proof(Span h ix H Nix Ready(Yo ix)88(or_introl(conj eq_refl eq_refl)));lia. }
destruct Stable as(Stable&DirBuf).
assert(Here:reached sys_body sys YaY en).
{ eapply reached_child;[exact Tail|rewrite system_incorporate_shape;apply seq_left_run]. }
pose proof(evaluate_clock _ _ _ _ Run)as FirstTime.
pose proof(YaP _ _ _ _ Here)as Time;rewrite Run,Inc in Time;cbn[snd]in Time.
destruct(YhVr input ctxt s0 k beacon sys en lower bs pl rows n bo arr tx log buf cell floor fence first packet stop target D Beacon Local First Frame ltac:(lia)U P Target Here Prior Geo)as(nib&Ni&PL&BO&BOend&Fields).
assert(KB:FLOOKUP(globals en)Ybm=Some(ValWord buf)).
{ rewrite(YNy sys en _(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(reached_trans _ _ _ _ _ _ Out Site))Here).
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
rewrite Yq in Low by(pose proof(w2n_lt bs);lia).
destruct(YhVJ input ctxt s0 k out sys en t tailfin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib livefloor kbuf address wanted D(Yaa _ _ _ D)Out(reached_trans _ _ _ _ _ _ Site Here)ltac:(lia)DirBuf Ord ltac:(lia)PL BO BOend(fun a W=>proj1(Fields a W)) (fun a W=>or_intror W)Ms Init KB Ni ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Bend Align Stable(fun a W=>proj2(Fields a W))U P ltac:(lia)Cb Rb Arr Buf Floor(reached_trans _ _ _ _ _ _ Out Site)Here BufKey O ltac:(lia)Ret Rt Len Packet Dom Byte Keep Keys Cat Zero Warm Fields0 Em0 Inc)as(b&final&hp0&outer&sources&Build&BRun&Fr&Dir&Nil&End).
exists b,final,hp0,outer,sources;split;[exact Build|split;[exact BRun|split;[exact Fr|split;[exact Dir|split;[exact Nil|]]]]].
intros Sites Inner;destruct(End Sites)as(Rows&Output&_&_&Post).
destruct(Post(fun _ W=>W)Inner)as(Catalog&Words).
exists en,t,last,packet,tx,log,buf,dir,floor,msg,fence,first,stop.
refine(conj Tail(conj Name(conj Inc(conj Mark(conj Last(conj _(conj Journal(conj Early(conj Packet(conj _(conj Rows(conj Output(conj Words Catalog))))))))))))).
- constructor;assumption.
- unfold bytes in Len;lia.
Qed.
Import QfF Qbqw Qa9.
  End Qc6Y.
Module Q5P.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qc4 QkI QAo QaY Qas QU QfF QaH Qab QN QT QJ QaB Qt5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation YyN:=(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of") [Var Local(strlit "target")]Yml).
Lemma YTr {F}(s t:state 64 F)rv:code s=Yi ->evaluate(body,s)=(Some(panSem.Return rv),t) ->exists target,Ya s(strlit "target")target.
Proof.
intros C Run.
change(evaluate(Seq Qc4.fresh_tx_call YyN,s)=(Some(panSem.Return rv),t))in Run.
destruct(YaG Qc4.fresh_tx_call YyN s t rv eq_refl Run)as(mid&Fresh&Rest).
assert(Cm:code mid=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Fresh);exact C).
destruct(returning_ext_target mid t rv Cm Rest)as(target&Target).
exists target;unfold Ya in*;now rewrite(Yil _ _ _ _ Fresh)in Target.
Qed.
End Q5P.
Module QUZ.
Import Base.
Import words.
Import panSem.
Import QMP Qb8U Qbv QaR QZ Qat QbE QaT Qa0 QdB QCP QB5 Qb8M Qb7v QEj Qlq.
Open Scope N_scope.
Lemma YhVs {F}(s:state 64 F)bs tx msg fence first owns(buf:word 64):Y7 s bs tx msg fence first owns ->Yb7 s tx ->w2n buf<=w2n tx ->w2n buf<=w2n(load_table(memory s)tx 40).
Proof.
intros(top&old&fresh&warm&_&_&_&_&_&_&_&_&_&_&Bl&Tr&_)Floor Before.
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybv s tx _ _ spec Tr Member)as(xs&q&ys&E& (_&Field) &_).
pose proof(Floor spec _ Member Field);change(Yl s tx 40=Word(Yo q))in Field.
change(w2n buf<=w2n(theWord(Yl s tx 40)));rewrite Field;cbn;lia.
Qed.
Theorem YhVt {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:let X:=YSQ s dir buf packet in Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YlV X s dir packet) ->YezQ s dir buf packet ->YzB s ->Yezh s(load_table(memory s)bs 72) ->w2n buf<=w2n(load_table(memory s)tx 40) ->YNV s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X.
Proof.
intros X R Phys Pair Block Bound;exact(conj R(conj(YezT s dir buf packet Phys)(conj(conj Pair Block)(conj Bound(Yf01 s dir buf packet Phys))))).
Qed.
End QUZ.
Module Qc6Z.
Import QqA.
Import Base Classical.
Import words.
Import panSem.
Import QfO QdO QaJ Qbh QaT Qae QaQ Qau Qa9 Qat QCz.
Open Scope N_scope.
Import Qb7v Qw6 Qmu QeX QMF.
Theorem YhVu {F}(s:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns:registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->owns packet bytes ->96<=bytes ->88<=w2n bs ->w2n msg+176<=w2n packet ->Yj7 s bs tx msg owns(YSQ s dir buf packet).
Proof.
intros(Runtime&h&parts&records&zones&os&fs&ix&H&Directory&B&T&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&SI&Floor&Limit&Regions& (Packet&Heat) &IX)P Wide BL Order hp old fresh warm Hp BB TT WW Group a Where.
unfold Yn in H,Hp;rewrite H in Hp;injection Hp as<-.
assert(Cover:forall b len,YcP parts records zones b len ->88<=w2n b ->24<=len ->w2n b+len<=w2n h ->YU b len packet 96 ->YSQ s dir buf packet b len).
{ intros b len(C&_)L W E A;right;refine(conj L(conj W(conj A _)));intros top At.
unfold Yn in At;rewrite H in At;injection At as<-;split;[exact E|].
destruct Directory as(_&_&_&_&Ac&_);exists parts,(Ye3k s parts(fun _ ad=>records ad));auto. }
destruct Runtime as(heap&old0&fresh0&warm0&Ptr&A&Max&BT&TF&FM&MF&Fst&_).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct Where as[Cell|[Cell|[Cell|(r&b&len&I&S&Cell)]]].
- exists bs,80;split;[apply Cover;try exact(proj1 Regions);unfold YU;lia|exact Cell].
- exists tx,72;split;[apply Cover;try exact(proj1(proj2 Regions));unfold YU;lia|exact Cell].
- exists msg,176;split;[apply Cover;try exact(proj1 Heat);unfold YU;lia|exact Cell].
- assert(R:forall r,List.In r((old++fresh)++warm) ->Ybl s h r)by(intros item J;exact(proj1(proj1 Group item J))).
assert(Old:os=old)by(eapply(Yif s h h bs _ _ _ B BB);[intros item J;apply(proj1(proj1 G item(in_or_app _ _ _(or_introl J))))|intros item J;apply R;apply in_or_app;left;apply in_or_app;auto]).
assert(Fresh:fs=fresh)by(eapply(Yif s h h tx _ _ _ T TT);[intros item J;apply(proj1(proj1 G item(in_or_app _ _ _(or_intror J))))|intros item J;apply R;apply in_or_app;left;apply in_or_app;auto]).
subst os fs;assert(C:YvK parts records zones r).
{ apply in_app_or in I as[Early|Warm];[exact(Sep r Early)|].
refine(YeZQ s h parts records zones msg Heat warm WW _ r Warm).
intros item J;apply R;apply in_or_app;auto. }
destruct(R r I)as(Base&Wr&Stride&Live).
destruct(YcE s h _ _ _ _ Live Base Stride b len S)as(L&Size&End).
pose proof(proj2(proj1 Group r I)packet bytes b len P S)as Safe.
exists b,len;split;[apply Cover;[exact(C b len S)|exact L|exact Size|exact End|unfold YU in*;lia]|exact Cell].
Qed.
End Qc6Z.
Module Qc6a.
Import Base.
Import words.
Import panSem.
Import Qb8U Qbv QZ Qat QbE QcF QcC QaT Qaz Qae Qbm QdB QCP QB5 Qb8M Qb7v QEj.
Open Scope N_scope.
Import list.
Import Qt5 QnJ QVC Qb7w Qas QaJ QaQ Qbv Qayo QUZ QdB QvS QB5 Qb8M Qb8O Qb7t Qb7v Qc6Z QEj Qb8k.
  Theorem YhVv {F}(sys en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence head(owns:word 64->N->Prop):let X:=YSQ en dir buf packet in YDm bs pl rows n bo arr tx log buf cell dir msg fence head floor owns en ->QEj.YzB en ->system_builder_geometry sys bs tx arr buf floor ->88<=w2n bs ->owns packet bytes ->96<=bytes ->w2n msg+176<=w2n packet ->Yb7 en tx ->YbF en msg ->Yl en dir 24=Word(n2w 0) ->YeNb(fun _ _=>False)buf dir buf en ->YNV en bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence head owns X/\ Yc3 en bs tx buf arr msg owns X.
Proof.
intros X(Group&Cat& (ProtEn&_))Pairs Geometry Bs Packet Len Room Fields(Warm0&Warm1)Zero Slab.
pose proof Group as(h&os&fs&ws&H&A&Max&BL&TL&MF&_&_&_&_&_&_&_&_&_&Bounds).
pose proof Cat as(hc&parts&records&zones&old&fresh&index&_&Dir&_&_&_&_&_&_&_&_&_&_&_&_&Floors&_).
destruct Geometry as[Key0[KeyLo KeyHi]ArrEnd BufLo Al BufHi Floor].
pose proof(proj1 Floors)as DirLow.
assert(StopBound:forall p,Yn en p ->w2n packet+96<=w2n p).
{ intros p P0;unfold Yn in H,P0;rewrite H in P0;injection P0 as<-;pose proof(Bounds packet _ Packet);lia. }
pose proof(YezR en(fun _ _=>False)dir buf packet Slab(proj1(proj2 Dir))ltac:(lia))as Phys.
pose proof(YezX en bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence head owns Group Packet ltac:(lia)Cat Zero Warm0 Warm1)as Tables0.
pose proof(Yeyi en(fun _ _=>False)buf dir packet bs pl rows n bo arr tx log cell floor msg fence head owns bytes Len Tables0 Slab ltac:(lia)ltac:(lia)StopBound)as Reg.
pose proof(Yeza en(fun _ _=>False)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence head owns X Reg Slab Zero)as Registered.
destruct(Yeyf en dir buf packet(w2n arr+128)(YE bs)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(intros hp Ptr;specialize(StopBound hp Ptr);lia))as(Prefix&Scratch&Buffer).
assert(Mk:Yeym en bs tx X).
{ split;[now left|intros hp r Ptr Ready Slot;exact(Yeyk en bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence head owns hp r(Build_record_table 40 52 56 8)Tables0 Packet Len ltac:(cbn;tauto)Ptr Ready Slot)]. }
assert(Cov:YBC en bs X).
{ intros hp row Ptr Ready[Slot|Named].
- exact(Yeyj en bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence head owns hp row YaL true Tables0 Packet ltac:(lia)ltac:(apply in_or_app;right;left;reflexivity)Ptr(YaQ en hp row Ready)Slot).
- exact(Yeyl en bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence head owns hp row Tables0 ltac:(lia)Ptr(YaQ en hp row Ready)Named). }
pose proof(YhVs en bs tx msg fence head owns buf Group Fields ltac:(lia))as ReadBound.
assert(BlockApart:Yezh en(load_table(memory en)bs 72)).
{ intros hp ix r Hp Nix Ri Rr Er.
pose proof(proj1 Registered)as(hq&osq&fsq&wsq&Hq&_&_&_&_&_&_&_&_&_&Blq&Tlq&_&Grq&_).
assert(hq=hp)by(unfold Yn in Hq,Hp;rewrite Hp in Hq;now injection Hq);subst hq.
assert(Rdq:forall q,List.In q(osq++fsq) ->Ybl en hp q)by(intros q Iq;exact(proj1(proj1 Grq q(List.in_or_app _ _ _(or_introl Iq))))).
destruct(ProtEn hp osq fsq ix Hp Blq Tlq Rdq Nix Ri)as(_&S2&_).
destruct(Ybv en bs _ osq YaL Blq ltac:(apply List.in_or_app;right;now left))as(xs&q&ys&Eq& ((_&Gq) &_&_)).
assert(Iq:List.In q(osq++fsq))by(apply List.in_or_app;left;rewrite Eq;apply List.in_elt).
assert(r=q).
{ apply(Yba en hp hp r q(YaQ en hp r Rr)(Rdq q Iq)).
rewrite Er;change(theWord(Yl en bs 72)=Yo q);change(Yl en bs 72=Word(Yo q))in Gq;rewrite Gq;reflexivity. }
subst r;intros b1 len c w Sr Si;exact(S2 b1 len c w(or_intror(or_intror(ex_intro _ q(conj Iq Sr))))Si). }
pose proof(YhVt en bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence head owns Registered Phys Pairs BlockApart ReadBound)as EnState.
split;[exact EnState|].
exact(conj Mk(conj(or_introl Buffer)(conj(or_introl Prefix)(conj Cov(YhVu en bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence head owns Tables0 Packet Len Bs Room))))).
Qed.
End Qc6a.
Module Qc6b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qd5 Qb8 QQ Qah QJ QN QT Qac QY Qaw Qai QZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QkP Qae QbU.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qb8Y Qb8Z Qayo QHk Qc4 QaU QbU QaS Qc6V QSa Qc42 Q4c Q6g Qbb.
  Import QEj.
Theorem YhVw input ctxt s0 k b first before fin rv lower lo buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM b ->Yvc Yk2 b first ->reached QG.entry_call start sys_body first ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(sys_body,first)=(Some(panSem.Return rv),fin) ->reached sys_body first Yec before ->FLOOKUP(globals first)(strlit "bal_key_buf")=Some(ValWord buf) ->FLOOKUP(globals before)(strlit "bal_accounts")=Some(ValWord lo) -> (slab_kept lo buf first before \/Yezo start first lower lo buf) ->Yl before lo 24=Word(n2w 0) /\YeNb(fun _ _=>False)buf lo buf before/\YzB before.
Proof.
intros D start At Entry Root U P Time Run Here Buf DirName Cond.
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D):mapped start)as M.
pose proof(Yaa _ _ _ D)as Base.
pose proof(path_mapped _ _ _ _ M Root)as Mf.
pose proof(evaluate_clock _ _ _ _ Run)as Tsys.
destruct(Qb8Y.Yezp input ctxt s0 k first lower D Root ltac:(lia)U P)as(b2&first2&lo2&buf2&At2&First&Same&Which&Builder&Buf2&Low& (hp&Ptr&Size) &Route).
pose proof(YeT start b2 b(proj1 M)At2 At)as ->.
destruct Which as[Eq|Later];[subst first2|exfalso;exact(YhSM b first2 first(path_mapped _ _ _ _ M At)Entry First Later)].
rewrite Buf in Buf2;injection Buf2 as Ebuf;subst buf2.
destruct(YeNf first before _(proj1 Mf)Here)as(Ix&Acc).
pose proof Builder as(last0&Name&_).
change(FLOOKUP(globals first)(strlit "bal_accounts")=Some(ValWord lo2))in Name.
rewrite Acc,Name in DirName;injection DirName as Elo;subst lo2.
assert(Kept:slab_kept lo buf first before).
{ destruct Cond as[Ok|Msg];[exact Ok|].
destruct(Route fin rv Time Run Msg)as(other&last&Seen&_&_&_&_&Fr&_).
pose proof(YCf first other before(proj1 Mf)Seen Here)as ->;exact Fr. }
split;[exact(YhVq first before lo buf hp Builder ltac:(lia)Kept)|].
assert(Fresh:reached QG.entry_call start fresh_tx_call first)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(fresh_tx_site_heap start first fresh_tx_call M Base eq_refl Fresh)as(h&PH&_&_&Al).
unfold Yn in Ptr;rewrite Ptr in PH;injection PH as<-.
assert(Cb:lower<=clock before).
{ pose proof(YaP _ _ _ _ Here)as T;rewrite Run in T;cbn[snd]in T;destruct(evaluate(Yec,before))as[r z]eqn:E;cbn in T;pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(Yezt start before lower M Base U P(reached_trans _ _ _ _ _ _ Root Here)Cb)as(stop&fp&sp& (Hstop&_) &_&_&_&_&_&Align&_).
assert(Floor:YaJ(w2n hp)(globals before)).
{ refine(Yezu first before _(proj1 Mf)_ Here);exists hp;split;[exact Ptr|lia]. }
destruct Floor as(g&Hg&Span);rewrite Hstop in Hg;injection Hg as<-.
split;[|exact(Yezv first before lo buf hp stop _(proj1 Mf)Here Low ltac:(lia)Builder Kept(YbH _ _ _ _ Here) (YID _ _ _ _ Here) (proj1 Span))].
refine(YeNd(fun _ _=>False)buf lo buf first before(YeNc first lo buf hp(fun _ _=>False)Builder Low Ptr Al ltac:(lia)(proj2 Size)(fun _ _ Bad=>False_rect _ Bad)) (YbH _ _ _ _ Here) (YID _ _ _ _ Here)Acc Ix _ Kept).
intros h H;unfold Yn in H;rewrite Ptr in H;injection H as<-;exists stop;exact(conj Hstop(conj Align Span)).
Qed.
End Qc6b.
Module Qc6c.
Import Qb8r Qb8q.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD Qb56 Qb9Y Qb8k Qb5 Qas QZ Qb3 QzU Qaa QaE QeR QQ Qwm QnJ QN Qae QdB Qat.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbW1 QbW2 Q1E QaF Qev Qag QHk Qb4 Qab QG QJ.
Local Example ancestor_storage_index:keeps_key(Yag true)Yht Yz=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YhVx {F}(start head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo:let Inv:=YDm bs pl rows n bo arr tx log buf cell dir msg fence first floor(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) (F:=F)in let Live:=fun x:state 64 F=>Yks x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo in mapped s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->mapped start ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 64)) ->evaluate(Yz,s)=(None,t) ->Inv s ->Ycs s ->driver_orders bs pl bo msg tx head s ->Live s -> (Inv t/\driver_orders bs pl bo msg tx head t) /\Ycs t/\Live t.
Proof.
intros Inv Live M PL Before After End BA Low M0 Site Fetch Call Pair(ev&rec&Fr&Lo&Gap&Stack) ((Warm&Fields) &Early)LiveS.
destruct LiveS as(prior& (rn&L&Facts) &Bound).
pose proof Facts as(_&_&_&_& (hp&old&fresh&warm&Lay) &_).
change(Yhe s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm)in Lay.
pose proof Lay as(H&A&Max&BT&TF&FM&MF&FH&Bs&_&_&_&_&Group&_).
change(w2n hp<=scratchStart)in Max.
destruct(YgKF start s t ev rec _ bs M0 Site ancestor_byte_checked Fetch Fr Lo Gap Stack Bs ltac:(lia)Call)as(St&G&Mem).
pose proof(YVB s t _ M Fetch YgKH Call)as J.
pose proof(Yao _ _(proj1 system_keeps_builder_globals)(Yz,s)(proj1 M)ancestor_storage_index _ _ Call)as Index.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
assert(W:forall a,YR2 bs a ->w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a B C;apply Mem;[exact B|lia]).
assert(Keep:forall a,w2n log<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a B C;apply W;[right;lia|exact C]).
assert(Pt:Yn t hp)by(unfold Yn;rewrite G by(cbn;tauto);exact H).
pose proof(YgKG s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp old fresh warm Lay Pt A(conj(N.le_refl _)Max)ltac:(apply G;cbn;tauto)ltac:(apply G;cbn;tauto)Dom Byte W)as Post.
split.
2:{ split;[exists ev,rec;exact(conj Fr(conj Lo(conj Gap St)))|].
destruct(YgKJ s t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L hp old fresh warm Before After G J Dom Byte W Lay Post(ex_intro _ prior(conj(ex_intro _ rn Facts)Bound)))as(next& (count&Result) &Floor).
exists next;split;[exists count,L;exact Result|exact Floor]. }
split.
- refine(Yf2x s t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ hp hp old fresh warm M Pair Lay Pt A(conj(N.le_refl _)Max)_ _ _ _ Dom Byte Low ltac:(lia)ltac:(lia)_ Post _).
+apply G;cbn;tauto.
+apply G;cbn;tauto.
+apply G;cbn;tauto.
+intros[];[exact Index|apply G;cbn;tauto].
+intros;apply Keep;lia.
+exact(YgKI s t bs pl rows n bo arr tx log _ fence first hp _ Group W).
- pose proof(w2n_lt hp);pose proof(w2n_lt arr);split.
+split.
*apply(Ysb s t msg ltac:(lia));[intros a[Start Limit];apply Keep;lia|exact Warm].
*apply(Yic s t tx Fields);intros spec I;pose proof(YDh spec I).
unfold Yl;apply Keep;rewrite Yq by lia;lia.
+intros a E;rewrite<-(Early a E);apply W.
*unfold YR2;destruct E as[[<-|[<-|[<-|[<-|[]]]]]|(_&Below&_)];try rewrite Yq by lia;lia.
*exact(Yf0m head s bs pl rows n bo arr tx log buf msg fence first packet stop hp(proj1 Pair)H a E).
Qed.
End Qc6c.
Module Qc6d.
Import Qb8r Qb8q Qb8p Qan.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD Qb56 QbW0 Qb9Y Qb8k Qb5 Qas QZ Qb3 QzU Qaa QaE Qlb QeR QQ Qwm QnJ QtD QN Qae QdB Qaz Qio Qau Qat.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YhVy {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo:let Inv:=YDm bs pl rows n bo arr tx log buf cell dir msg fence first floor(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) (F:=F)in let Live:=fun x:state 64 F=>Yks x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo in mapped s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall k,List.In k Yjt ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true) -> (forall k,List.In k Qb56.rollback_counter_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s -> (forall hp a,Yn s hp ->(w2n pl<=w2n a \/(w2n a+16<=w2n pl/\w2n YG<=w2n a/\Yf0g head a)) ->w2n a+8<=w2n hp ->YgKD bs log a ->memory t a=memory s a) ->Inv s ->driver_orders bs pl bo msg tx head s ->Live s -> (Inv t/\driver_orders bs pl bo msg tx head t) /\Live t.
Proof.
intros Inv Live M PL Before After End BA Low G Index J Dom Byte W Pair((Warm&Fields) &Early)LiveS.
destruct LiveS as(prior& (rn&L&Facts) &Bound).
pose proof Facts as(_&_&_&_& (hp&old&fresh&warm&Lay) &_).
change(Yhe s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm)in Lay.
pose proof Lay as(H&A&Max&BT&TF&FM&MF&FH&_).
assert(Keep:forall a,w2n log<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a B C;apply(W hp a H);[left;lia|exact C|unfold YgKD;lia]).
split.
2:{ destruct(YgKE s t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L Before After G J Dom Byte ltac:(intros top x Ptr Lx Ux Safe;exact(W top x Ptr ltac:(left;lia)Ux Safe)) (ex_intro _ prior(conj(ex_intro _ rn Facts)Bound)))as(next& (count&Post) &Floor).
exists next;split;[exists count,L;exact Post|exact Floor]. }
split.
- refine(Yf2y s t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ hp hp old fresh warm M Pair Lay _ A(conj(N.le_refl _)Max)_ _ _ _ Dom Byte Low ltac:(lia)ltac:(lia)_ _).
+unfold Yn;rewrite G by(cbn;tauto);exact H.
+apply G;cbn;tauto.
+apply G;cbn;tauto.
+apply G;cbn;tauto.
+intros[];[exact Index|apply G;cbn;tauto].
+intros;apply Keep;lia.
+intros a Cell;apply(W hp a H).
*left;pose proof(YKF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a Cell);lia.
*exact(YuH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a Cell).
*intros K1 K2.
destruct Cell as[C|[C|[C|(r&b&len&I&Seg&C)]]];unfold YD in C;try lia.
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&_&_&Group&_).
destruct(proj1 Group r I)as(_&Away).
assert(Key:YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first(YE bs)64)by(left;apply Qio.active_key_region).
specialize(Away _ _ b len Key Seg);unfold YU in Away;lia.
- pose proof(w2n_lt hp);pose proof(w2n_lt arr);split.
+split.
*apply(Ysb s t msg ltac:(lia));[intros a[Start Limit];apply Keep;lia|exact Warm].
*apply(Yic s t tx Fields);intros spec I;pose proof(YDh spec I).
unfold Yl;apply Keep;rewrite Yq by lia;lia.
+intros a E;rewrite<-(Early a E);apply(W hp a H).
*destruct E as[Old|(LowWord&_&FrontierWord&WorkspaceWord&_)].
-- left;destruct Old as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by lia;lia.
-- right;auto.
*exact(Yf0m head s bs pl rows n bo arr tx log buf msg fence first packet stop hp(proj1 Pair)H a E).
*intros K1 K2;destruct E as[[<-|[<-|[<-|[<-|[]]]]]|(_&Below&_)];try rewrite Yq by lia;lia.
Qed.
End Qc6d.
Module Qc6e.
Import Qb8r.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD BBCopy Qb56 QbW8 QbTG QbTF QbTL QbTI Qb94 Qb8k QES Qas QZ QT Qag Qb3 QzU Qco QaF Qaa QaG QaE QeR QQ Qwm QaH QnJ Qbc Qac Qai Qb4 QJ QY QN Qau QHk QG QEj QdB.
Import QbU8.
Open Scope N_scope.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Theorem YhVz start sys head s t lower op bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo:let main:=Yh guestFn_process_unchecked_system_transaction in let Inv:=YDm bs pl rows n bo arr tx log buf cell dir msg fence first floor(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) (F:=HostMemory.HostMemory)in let Live:=fun x:state 64 HostMemory.HostMemory=>Yks x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YvN start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->160<=op<=164 ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Inv s ->Ycs s ->driver_orders bs pl bo msg tx head s ->Live s ->YgDl s bs pl rows n bo arr tx log buf address msg fence first lo -> (Inv t/\driver_orders bs pl bo msg tx head t) /\Ycs t/\Live t.
Proof.
intros main Inv Live M Base U P Root Path At Time AtHead Range Fetch Call After PL BO Pair(child&r&Fr&Lo&Gap&E' &R' &_) ((Warm&Fields) &Early)LiveS Ready.
destruct(Y0g start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(proj1(proj1 X))as(E&R&_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Path At))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YgDo s ev rec tail l bs pl rows n bo arr tx log buf address msg fence first lo X After LiveS Ready)as(L&hp&old&fresh&warm&Rows&Lay&Storage).
destruct(Ywc s ev Buf Arena(Copy ev E))as(H32&H64&Gas&Align&_).
pose proof(YgDR start s t root stack ev rec tail l op _ _ hp _ Storage M Site Range Fetch Ms N X Buf Arena(Ybx _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call)as Foot.
pose proof Foot as(St&Bs&Ts&Keep&High&top&Pt&Al&Span).
pose proof(YVB s t _ Ms Fetch(YgDM op Range)Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
pose proof Lay as(H&A&Max&BT&TF&FM&MF&FH&_).
assert(LK:forall a,Yi1 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a Hit;apply Keep;left;left.
destruct Hit as[B|[T|[Msg|(item&b&len&I&Seg&Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists item,b,len;split;[apply in_or_app;now right|auto]. }
split.
2:{ split;[exists ev,rec;exact(conj Fr(conj Lo(conj Gap St)))|].
destruct(YgDe s t ev rec bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo hp old fresh warm L Rows Lay After Dom Byte J(conj St(conj Bs(conj Ts(conj(fun a K=>Keep a(or_introl K))(proj2(proj2(proj2(proj2 Foot)))))))))as(next& (count&Result) &Floor).
exists next;split;[exists count,L;exact Result|exact Floor]. }
split.
- destruct memory_route_keys as(KT&KF&KA).
refine(Yf1X s t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ hp top old fresh warm Ms Pair Lay Pt Al Span Bs Ts _ _ Dom Byte(fun a K=>Keep a(or_intror K))LK).
+exact(Yao _ _(proj1 accounts_key_preserved)(Yz,s)(proj1 Ms)KA _ _ Call).
+intros[].
*exact(Yao _ _(proj1 system_keeps_builder_globals)(Yz,s)(proj1 Ms)KT _ _ Call).
*exact(Yao _ _(proj1 system_account_index_name)(Yz,s)(proj1 Ms)KF _ _ Call).
- pose proof(w2n_lt hp);split.
+split.
*apply(Ysb s t msg ltac:(lia));[intros a K;apply LK;right;right;now left|exact Warm].
*apply(Yic s t tx Fields);intros spec I;pose proof(YDh spec I).
unfold Yl;apply LK;right;left;unfold YD;rewrite Yq by lia;lia.
+intros a Hit;rewrite<-(Early a Hit);apply Keep;right.
destruct Hit as[[<-|[<-|[<-|[<-|[]]]]]|(_&Below&_)];try rewrite Yq by lia;lia.
Qed.
End Qc6e.
Module Qc6f.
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
Import Qjr Qfa QiD QXh QbIR Qbjh QMm QA1 Qup QbrU QbIM Qas Qgu QT QU Qkq QoG Qaw Qan Qaa Qc0 Qah QrX QaE Qf8 QaV Qbo QtB QdE QQ QbF Qba Qbu Qfx Qac Qai Qb6K Qct QJ Qec Qab QY QN Qkc QG QMy QdZ Qar Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem YhW0 input ctxt s0 k fb T chg(ext:bool)sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)msg fence first a b head buf cell dir floor packet stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[] (panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")] (panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")] (panLang.Seq chg(panLang.Seq YxC(panLang.DecCall(if ext then strlit "code" else strlit "a")(YRe ext)(Yxh ext)[panLang.Var Local(strlit "addr")]T))))) ->Yeo(effect_function YcN 3)T=true -> (Yeo(effect_function YcN 2)chg=true/\ keeps_local(strlit "addr")chg=true/\keeps_local(strlit "c")chg=true) ->reached QG.entry_call start main sys ->reached main sys fb h ->lower<=clock(snd(evaluate(main,sys))) ->Yaj bs tx ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->let Rows:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in(ext=true ->forall en z v aa ak,reached main sys(YCV ext)en ->YZ en ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en ->Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(YCV ext,en)=(Some(panSem.Return v),z) ->Rows en ->Ya9 z ev rec/\Rows z) ->Rows h ->Rows t.
Proof.
intros D start main builder Shape Ct Ch Sys At Time Order Bh Sponge U P Run Good Low Before After SP Nib OriginHead PL O BA DirLow Rows Code Init.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaK _ _ _ N)as((Fr&_&_) &_).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
assert(Frame:forall x y,Yj y=Yj x ->Rows x ->Rows y)by exact(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(Operand:forall x y,mapped x ->YlR x y ->Rows x ->Rows y).
{ intros x y Mx(G&Dom&Byte&Words).
apply(YwU head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Dom Byte);[intros;now rewrite G|now rewrite G|exact Words]. }
assert(Stack:forall stmt x y fuel o,Yeo(effect_function YcN fuel)stmt=true ->mapped x ->Ya9 x ev rec ->evaluate(stmt,x)=(o,y) ->YaX o ->Rows x ->Rows y).
{ intros stmt x y fuel o Check Mx St Call Flow.
destruct(Yt0 stmt x y ev rec fuel o Check Mx Fr St Call Flow)as(_&Keys&Words).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
exact(YwU head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Dom Byte(fun k I=>Keys k(in_or_app _ _ _(or_intror I))) (Yev4 stmt x y fuel o Check Mx Call Flow)Words). }
destruct(Yff1 _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)as[(_& (_&Done) &_)|(u1&l1&_&S1&M1&B1& (_&Keep1) &_&_&R1&F1)];[exact(Operand h t Ms Done Init)|apply(Frame l1 t F1)].
pose proof(Operand h u1 Ms Keep1 Init)as Rows1.
destruct(Yff4 _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2& (_&Keep2) &_&A2&_&R2&F2);apply(Frame l2 l1 F2).
pose proof(Operand u1 u2 M1 Keep2 Rows1)as Rows2.
destruct(Yff2 _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)as[(_& (_&Done) &_)|(u3&l3&c&S3&M3&B3& (_&Keep3) &_&Loc3&R3&F3)];[exact(Operand u2 l2 M2 Done Rows2)|apply(Frame l3 l2 F3)].
pose proof(Operand u2 u3 M2 Keep3 Rows2)as Rows3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YlH _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(Stack chg u3 l3 2%nat _ Cc M3(proj1 LF3)E Lf Rows3). }
pose proof(Stack chg u3 u4 2%nat _ Cc M3(proj1 LF3)E Logic.I Rows3)as Rows4.
pose proof(YuY u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(Ysa chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(YtG chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeO _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeO _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlH _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YWK u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YxC u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya7 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YIX start u4 lower(strlit "c")M0(Yaa _ _ _ D)U P WarmSite ltac:(lia))as Arena.
destruct(YK0 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")Arena M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&_&Keep5&aa&ak&B5).
pose proof(Yh5D u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log msg fence first a b c(strlit "c")head buf cell dir floor packet stop M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 Before DirLow ltac:(lia)ltac:(lia)Rows4)as Rows5.
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yir _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(Yxh ext)=Some([(strlit "addr",One)],(YCV ext,YRe ext)))by(destruct ext;vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YpA(Yxh ext)=true)by(destruct ext;vm_compute;reflexivity).
exact(Yip(Yxh ext)Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(Frame last l3 Ft).
pose proof(Ykm u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(Yft en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Ygj h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
assert(Site:reached main sys(YCV ext)en).
{ eapply reached_trans;[exact At|rewrite Shape;exact In]. }
assert(RowsE:Rows en)by exact(Frame u5 en eq_refl Rows5).
assert(HZ:Ya9 z ev rec/\Rows z).
{ destruct ext.
- exact(Code eq_refl en z v aa ak Site Arena5 Ben Kaddr Body RowsE).
- assert(Key:Yet en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(Ygo en bs tx _(Yek u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
pose proof(YQF input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(QY.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(proj1(proj2(proj1(proj2(proj2 Ben)))))Sponge _ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
split;[exact(proj1(proj1(proj1 Iz)))|].
exact(Ygqc input ctxt s0 k lower sys head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ v D M0 Sys Site U P RowsE PL Before ltac:(lia)O BA DirLow SP Nib OriginHead Kp Kb Kaddr Body ltac:(lia)). }
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
exact(Stack T u6 last 3%nat r Ct(path_mapped _ _ _ _ Ms Next) (YiU z u6 ev rec eq_refl(proj1 HZ))Tail Lf(Frame z u6 eq_refl(proj2 HZ))).
Qed.
End Qc6f.
Module Qc6g.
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
Import Qjr Qx1 QiD QbNn QbIQ Qbjh QA1 Qup Qas QT QU QbIO QbIP Qan Qaa Qah QaE Qf8 Qul QQ QbF Qba Qbu Qac Qai Qct QJ QaU Qec QgY Qab QY QaJ QN QG Qaz Qak QdZ Qar Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem YhW1 input ctxt s0 k sys ex ef v lower head buf cell dir floor packet stop bs(pl rows n bo arr:word 64)tx(log:word 64)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->G ex ->Yak ex bs pl rows n bo arr tx log builder msg fence first ->Ygz ex tx(YE bs) ->Yb0 ex bs tx ->Yaj bs tx ->Ya ex(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->G ef.
Proof.
intros D start builder G Sys Visit U P Time Sponge Gap After SP Nib OriginHead PL O BA Low Prefix RM C Idx Order Addr High Fit Run.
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
destruct(Yir _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Idxen:Yb0 en bs tx)by exact(Yek ex en _ _ eq_refl Idx).
assert(Key:Yet en bs tx target)by(left;exact(conj High Fit)).
destruct(Ygo en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yak en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycu ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
assert(VisitEn:reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_account)en).
{ exact(QY.reached_trans _ _ _ _ _ _ Visit ltac:(rewrite Sh;exact In)). }
pose proof(Ygqc input ctxt s0 k lower sys head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first target v1 D M0 Sys VisitEn U P(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ex en eq_refl Prefix)PL Before ltac:(lia)O BA Low SP Nib OriginHead Kp Kb Kaddr Body ltac:(lia))as CacheZ.
destruct(YffF input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(Yj5 ex en _ _ eq_refl C)Idxen Order Kaddr High Fit Body)as(RMz&Cz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
assert(RM1:Yak u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycu z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:Ygz u1 tx(YE bs))by exact(Yj5 z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last1 ef Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yir _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(exists[(strlit "code_hash",One);(strlit "addr",One)];vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:Yak en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycu u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:Ygz en2 tx(YE bs))by exact(Yj5 u1 en2 _ _ eq_refl C1).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YON input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(YfwQ head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en2 z2 v2(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z en2 eq_refl CacheZ)C2 PL(proj1 Order)Gap ltac:(lia)O BA Low Me2 Sk Body2)as Cache2.
apply(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
assert(Final:Yj last2=Yj u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _<-;reflexivity. }
exact(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u2 last2 Final(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z2 u2 eq_refl Cache2)).
Qed.
Theorem YhW2 input ctxt s0 k sys en z v lower o root stack ev rec tail l bs pl rows n bo arr tx log msg fence first a b head buf cell dir floor packet stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_ext_code_of)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->YZ en ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b en ->Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(Yh guestFn_ext_code_of,en)=(Some(panSem.Return v),z) ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->G en ->Ya9 z ev rec/\G z.
Proof.
intros D start builder G main Sys Site U P Time Sponge Order Arena B Key Run Gap After SP Nib OriginHead PL O BA Low Rows.
pose proof B as(N&_&_& (R&Cache&Idx) &_).
destruct(YaK _ _ _ N)as((Fr&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
split.
- destruct(YffO input ctxt s0 k sys en z(ev+n2w 240)%w v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Sys Site U P Time Sponge Order Arena B Key Hi Fit Run)as(aa&ak&_&_& (Stack&_) &_);exact Stack.
- pose proof(YaP _ _ _ _ Site)as Ck;rewrite Run in Ck.
exact(YhW1 input ctxt s0 k sys en z v lower head buf cell dir floor packet stop bs pl rows n bo arr tx log msg fence first(ev+n2w 240)%w D Sys Site U P(N.le_trans _ _ _ Time Ck)Sponge Gap After SP Nib OriginHead PL O BA Low Rows R Cache Idx Order Key Hi Fit Run).
Qed.
End Qc6g.
Module Qc6h.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qfa QiD QA1 Qb5 Qgu Qag Qi9 QRd Qap QbD QAb QaE Qbo QQ Qbu Qfx Qhq Qb6K Qct QJ QtD QN QG QMy Qar.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Example expand_catalog_frame:List.Forall YdFo(Yag true::Yjt).
Proof. repeat(apply Forall_cons;[unfold YdFo;split;vm_compute;reflexivity|]);constructor. Qed.
Lemma YhW3 {F}(start x t o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args ls rt rv head buf cell dir floor packet stop:let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in panSem.code start=Yi ->reached QG.entry_call start site x ->mapped x ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yad x ev ->YZ x ->QJ.entry_call x(strlit "extend_memory")args Ydm ls rt ->evaluate(Ydm,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t.
Proof.
intros site Cs Root M(N& (Xx&Res&Ox) & (_&Links) &Handles)Bf Ba Enter Body.
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydm u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(Ys4 start u Cs Hit)as(amount&Arg&Small).
destruct(YqL u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&_&_&Keys&Hz&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
assert(Keep:forall key,List.In key(Yag true::Yjt) ->FLOOKUP(globals t)key=FLOOKUP(globals x)key).
{ intros key I;destruct(proj1(Forall_forall _ _)expand_catalog_frame key I)as(Closed&Ok).
exact(Yao key YdFi Closed(Ydm,u) (proj1 M)Ok _ t Body). }
intros _ _.
exact(YwU head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x t M Dom Be(fun key I=>Keep key(or_intror I))(Keep _(or_introl eq_refl))Low).
Qed.
Lemma YhW4 {F}(head:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop stmt x y ev rec fuel o:let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in Yeo(effect_function YcN fuel)stmt=true ->mapped x ->YH ev ->Ya9 x ev rec ->evaluate(stmt,x)=(o,y) ->YaX o ->G x ->G y.
Proof.
intros G Check Mx Fr St Call Flow.
destruct(Yt0 stmt x y ev rec fuel o Check Mx Fr St Call Flow)as(_&Keys&Words).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
exact(YwU head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Dom Byte(fun k I=>Keys k(in_or_app _ _ _(or_intror I))) (Yev4 stmt x y fuel o Check Mx Call Flow)Words).
Qed.
End Qc6h.
Module Qc6i.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qfa QiD QbIR QbNn Qc6h QXo QbIS Qtq QLt QA1 Qup QbrU QbIM Qs6 Qas Qgu QZ QU Qaw Qee Qc0 QbD Qah QrX QaE QaV Qbo QtB QdE QQ QbF Qbu Qfx Qac Qai QJ Qab Qaj Qbj QY QN QG Qar.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem YhW5 input ctxt s0 k q h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)msg fence first a b head buf cell dir floor packet stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start(copy_prefix q)h ->Yad h ev ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=floor ->w2n log<=w2n arr+128 ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h ->evaluate(copy_prefix q,h)=(r,t) ->Yah r ->lower<=clock t ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t/\(YdU h ev ->YiG h t ev rec) \/YA5(copy_prefix q)h ev(strlit "warm_after_charge") /\ (exists u last aa ak,reached(copy_prefix q)h q u/\mapped u/\Yad u ev/\YZ u/\ Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u/\(YdU h ev ->YiG h u ev rec) /\ Ya u(strlit "addr")(ev+n2w 240)%w/\evaluate(q,u)=(r,last) /\Yj t=Yj last).
Proof.
intros D start builder Root Buf Bh U P Before After DirLo ArrLo Rows Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
assert(Gh:YdU h ev ->YiG h h ev rec)by(intro Al;exact(conj(conj(proj1(proj1(proj1(proj2 Bh))))Al)(N.le_refl _))).
destruct(YffR h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)as[(Done& (K&H) &_)|(u3&l3&c&S3&M3&Buf3&B3& (K3&H3) &A3&C3&R3&F3)].
{ left;split;[exact Done|];split;[exact(YQs head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h t Ms H Rows)|intro Al;exact(Yrh h h t ev rec(Gh Al) (proj1(proj1(proj1(proj2 Done))))K)]. }
pose proof(YQs head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h u3 Ms H3 Rows)as Rows3.
assert(G3:YdU h ev ->YiG h u3 ev rec)by(intro Al;exact(Yrh h h u3 ev rec(Gh Al) (proj1(proj1(proj1(proj2 B3))))K3)).
assert(Fee:Yeo(effect_function Yux 2)Ye7=true)by(vm_compute;reflexivity).
assert(Ch:Yeo(effect_function YcN 2)Ye7=true/\ keeps_local(strlit "addr")Ye7=true/\keeps_local(strlit "acc")Ye7=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YlH _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ left;split.
2:{ split.
{ exact(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop l3 t F3(YhW4 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Ye7 u3 l3 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Lf Rows3)). }
intro Al;apply(Yoc h l3 t ev rec(f_equal(@Yx _)F3)).
exact(YIx h u3 l3 ev rec(G3 Al)(YFH Ye7 u3 l3 ev rec 2 _ Fee M3 Fr Gap(proj1(G3 Al))E Lf)). }
apply(Ygj h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(YOx h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ye7 2 _ Cc M3 B3 E Lf). }
pose proof(YhW4 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Ye7 u3 u4 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Logic.I Rows3)as Rows4.
pose proof(YuY u3 u4 h root stack ev rec tail l bs tx msg fence first Ye7 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(Ysa Ye7 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(YtG Ye7 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeO _(Ye7,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "acc")c)by(unfold Ya in*;rewrite(YeO _(Ye7,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlH _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(Yffo u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YGx u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya7 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YIX start u4 lower(strlit "acc")M0(Yaa _ _ _ D)U P WarmSite ltac:(lia))as Arena.
pose proof(Yh5D u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log msg fence first a b c(strlit "acc")head buf cell dir floor packet stop M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 Before DirLo ArrLo ltac:(lia)Rows4)as Rows5.
destruct(YK0 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")Arena M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&High5&Keep5&aa&ak&B5).
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
pose proof(proj2(Ytd Ye7 u3 u4 ev rec 2 None Cc M3 Fr(conj(proj1 LF3)Buf3)E Logic.I))as Buf4.
right;split.
{ destruct(Ydh u4 u5 None _ _ E5)as(p&ls&rt&rv&z&Entry&Body&Eq&_).
exists YGx,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yl;rewrite<-(f_equal(@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
exists u5,l3,aa,ak;split;[exact S5|split;[exact M5|split;[exact(Keep5 Buf4)|split;[exact Arena5|split;[exact B5|]]]]].
split;[exact Rows5|].
split;[|exact(conj A5(conj R5 F3))].
intro Al;refine(Yrh h u4 u5 ev rec _(proj1(proj1 I5))ltac:(intros i I;apply High5;lia)).
exact(YIx h u3 u4 ev rec(G3 Al)(YFH Ye7 u3 u4 ev rec 2 None Fee M3 Fr Gap(proj1(G3 Al))E Logic.I)).
Qed.
End Qc6i.
Module Qc6j.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qfa QiD QbIR QbNn Qc6h QXo Q7W QbWp QMm QA1 QrV QbDm Qgu QT Ql5 QbIY QbD QaE QaV Qbo Qj6 QQ Qbu Qfx Qac Qct Qaq QJ QbK Qaj QN Qkc QdU Qak.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Lemma YhW6 {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt r:panSem.code x=Yi ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yad x ev ->copy_span x ev args ->QJ.entry_call x(strlit "buffer_read")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b z/\Yad z ev/\YlR x z.
Proof.
intros Cy(N&J&LF&LH)Buf Span En Body Flow.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs&_&Found&_);pose proof(Yal _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(Ylq _(YkU 6)(Yh guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(YfO7 x z args p ls rt rv ev rec bs pl rows n bo arr tx log builder msg fence first a b Cy Fr En Span LF Buf Body)as(Lz&Bz).
destruct(YfOQ x z args p ls rt rv ev Cy En Span Buf Body)as(G&W).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
destruct(Buf)as(fp&Fp&Base&Len&Cap).
destruct(Yft x ev rec(proj1(proj1 J)))as(sp&Top&_&Bound).
destruct(proj1 LF)as(_&_&_&base&ht&cap&fp0&top&_&_&_&_&_&_&_&T&Fp0&_&Le&_).
rewrite T in Top;injection Top as<-;rewrite Fp0 in Fp;injection Fp as<-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
split.
2:{ split;[exact Bz|].
exact(conj G(conj D(conj B Low))). }
split;[exact N|split;[exact(Yffr x z h root stack ev rec tail l bs tx msg fence first N J G D B Low High)|split;[exact Lz|]]].
apply(YVZ x z bs pl rows n bo arr tx log builder msg fence first LH);[intros;rewrite G;reflexivity|exact D|exact B|exact Low].
Qed.
Local Lemma YhW7 {F}(x y z:state 64 F):YlR x y ->YlR y z ->YlR x z.
Proof.
intros(G&D&B&W) (G' &D' &B' &W').
exact(conj(eq_trans G' G)(conj(eq_trans D' D)(conj(eq_trans B' B)(fun a U=>eq_trans(W' a U)(W a U))))).
Qed.
Lemma YhW8 {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b r head buf cell dir floor packet stop:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->mapped x ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yad x ev -> (forall site args u,reached copy_guard x site u ->YJ site(strlit "buffer_read")args ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u ->Yad u ev ->copy_span u ev args) ->evaluate(YAi,x)=(r,z) ->Yah r ->Ya9 z ev rec/\YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros Before After Rows M B Buf Span Run Good.
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=fun u:state 64 F=>Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\Yad u ev/\YlR x u).
assert(Move:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t E D H(I&Fp&G).
split;[exact(Y61 h s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b E D H I)|].
split;[exact(Yem s t ev E Fp)|].
apply(YhW7 x s t G);exact(conj(f_equal snd E)(conj D(conj H(fun a _=>f_equal(fun m=>m a)(f_equal fst E:memory t=memory s))))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:Yeo Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->YJ site f args ->YcR copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I&Fp&K)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
destruct(YhW6 u y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt o(proj1(path_mapped _ _ _ _ M At))I Fp(Span site args u At Here I Fp)Entry Body Flow)as(By&Fy&Cells).
exact(conj By(conj Fy(YhW7 x u y K Cells))). }
pose proof(YvW copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
assert(Id:YlR x x)by(repeat split;reflexivity).
destruct(YlH _ x x z copy_guard copy_pc r(reached_root _ _)Run)as[(o&E& ->)|(y&E&S&R)].
- destruct(Guard _ _(reached_root _ _)(conj B(conj Buf Id))E Lf)as(I&_&K);exact(conj(proj1(proj1(proj2(proj2 I))))(YQs head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z M K Rows)).
- destruct(Guard _ _(reached_root _ _)(conj B(conj Buf Id))E Logic.I)as(I&_&K).
destruct(YaK _ _ _(proj1 B))as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ M S)as My.
pose proof(proj1(proj1(proj2(proj2 I))))as St.
assert(CheckPC:Yeo(effect_function YcN 3)copy_pc=true)by(vm_compute;reflexivity).
split.
+exact(proj1(proj1(proj2(proj2(YOx h y z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_pc 3 r CheckPC My I R Lf))))).
+exact(YhW4 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop copy_pc y z ev rec 3 r CheckPC My Fr St R Lf(YQs head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y M K Rows)).
Qed.
End Qc6j.
Module Qc6k.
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
Import BBCopy QiD Qc6i Qc6h QXo QbIX QbTO QbTT QbTU Q7W QbWp Qc6g QbIQ Qtq QLt QA1 Qup Qc6j Qas QT QU QoG Qi9 Qan Qee Qaa QbD Qah QAb QaE QaV QQ Qba Qbu Qac Qai Qct Qaq QJ QaU Qab Qaj Qbj QY QN QbHQ QG QdU Qaz Qak QdZ Qar Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem YhW9 input ctxt s0 k sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)msg fence first a b head buf cell dir floor packet stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let main:=Yh guestFn_process_unchecked_system_transaction in let fb:=Yh guestFn_op_extcodecopy in reached QG.entry_call start main sys ->reached main sys fb h ->lower<=clock(snd(evaluate(main,sys))) ->Yaj bs tx ->Yad h ev ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t/\(YdU h ev ->YiG h t ev rec) \/YA5 fb h ev(strlit "warm_after_charge") /\YA5 fb h ev(strlit "ext_code_of") /\ (exists u last aa ak,reached fb h YAi u/\mapped u/\Yad u ev/\YZ u/\ Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u/\(YdU h ev ->YiG h u ev rec) /\ evaluate(YAi,u)=(r,last) /\Yj t=Yj last).
Proof.
intros D start builder main fb Sys At Time Order Buf Bh Sponge U P Before KeyGap After SP Nib OriginHead PL O BA DirLow Rows Run Good Low.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof Bh as(N&_).
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
destruct(YhW5 input ctxt s0 k Ytf h t r lower root stack ev rec tail l bs pl rows n bo arr tx log msg fence first a b head buf cell dir floor packet stop D Root Buf Bh U P Before After DirLow ltac:(lia)Rows Run Good Low)as[Done|(Warm&x&last&a1&b1&S&M&Bf&Ba&Bx&RowsX&Gx&Addr&Rx&F)].
{ left;exact Done. }
unfold Ytf in S,Rx.
destruct(YlH _ h x last _ _ r S Rx)as[(o&E& ->)|(u5&E&S5&R5)].
{ exfalso;exact(YgDu x last o M E Good). }
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached QG.entry_call start YwY x).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(Ydh x u5 None _ _ E)as(p&ls0&rt0&rv&y&Ent&Eval&Frame&Names).
pose proof Ent as(vs0&_&L0&_).
assert(Fn0:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydm,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
pose proof(YhW3 start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv head buf cell dir floor packet stop C Hit M Bx Bf Ba Ent Eval Before After RowsX)as RowsY.
destruct(Y1m start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv C Hit M Bx Bf Ba Ent Eval)as(By&Bfy&Bay).
pose proof(Ygj h y u5 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:YZ u5)by(unfold YZ,YaH in*;rewrite(f_equal(@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(Yem y u5 ev(f_equal(@Yx _)Frame)Bfy)as Buf5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)S5)as M5.
destruct(Yir _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&fin&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YpA(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(Yip(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ygj h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_&_&_& (RM&CodeCache&Idx) &_).
pose proof(reached_trans _ _ _ _ _ _ At In)as CodeSite.
pose proof(YaP _ _ _ _ CodeSite)as Ct;rewrite Body in Ct.
pose proof(YhW1 input ctxt s0 k sys en z v lower head buf cell dir floor packet stop bs pl rows n bo arr tx log msg fence first(ev+n2w 240)%w D Sys CodeSite U P(N.le_trans _ _ _ Time Ct)Sponge KeyGap After SP Nib OriginHead PL O BA DirLow(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop y en Frame RowsY)RM CodeCache Idx Order Kaddr Hi Fit Body)as RowsZ.
destruct(YffN input ctxt s0 k sys en z(ev+n2w 240)%w v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 D Sys(reached_trans _ _ _ _ _ _ At In)U P Time Sponge Order Arena5 Ben Kaddr Hi Fit Body)as(Az&Keep&aa&ak&Bz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
pose proof Ben as(_&_& ((_&_&_&Stack) &_) &Ix&_).
destruct(YfdV input ctxt s0 k sys en en z(ev+n2w 240)%w v ev lower bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ At In) (reached_root _ _)U P Time Sponge Ix Order Kaddr(or_introl(conj Hi Fit))Stack Fr Body)as(Cells&_).
right;split;[exact Warm|split].
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(Yh guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;exact(Cells i ltac:(intuition lia)). }
assert(Gu:YdU h ev ->YiG h u ev rec).
{ intro Al.
set(dx:=set_locals ls0(dec_clock x))in*.
assert(Inside:reached QG.entry_call start Ydm dx).
{ eapply reached_child;[exact Hit|econstructor;exact Ent]. }
destruct(Ys4 start dx C Inside)as(amount&Arg&Small).
pose proof(Y3H start h ev rec Ms Fr Gap dx y amount rv Inside M(Gx Al) (proj1(proj1(proj1(proj2 Bx))))Bf Ba Arg Small Eval)as Gy.
pose proof(Yoc h y u5 ev rec(f_equal(@Yx _)Frame)Gy)as G5.
refine(Yrh h u5 u ev rec G5(proj1(proj1(proj1(proj2 Bz))))_).
intros i I;exact(Cells i ltac:(lia)). }
exists u,fin,aa,ak;split;[exact Next|split;[exact(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)Next)|]].
split;[exact(Keep Buf5)|split;[exact Az|split;[exact(Ygj h z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl Bz)|exact(conj(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z u eq_refl RowsZ)(conj Gu(conj Tail(eq_trans F Ft))))]]].
Qed.
Theorem YhWA input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log msg fence first a b head buf cell dir floor packet stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let main:=Yh guestFn_process_unchecked_system_transaction in YeD h ->Yad h ev ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_extcodecopy)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h ->evaluate(Yh guestFn_op_extcodecopy,h)=(r,y) ->Yah r ->Ya9 y ev rec/\YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop y.
Proof.
intros D start builder main Ready Bh Sys Site U V Time Floor Order Live Before KeyGap After SP Nib OriginHead PL O BA DirLow Rows Run Good.
pose proof Live as(N&J&_).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
assert(Ty:lower<=clock y).
{ pose proof(YaP _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
destruct(YhW9 input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log msg fence first a b head buf cell dir floor packet stop D Sys Site Time Order Bh Live Floor U V Before KeyGap After SP Nib OriginHead PL O BA DirLow Rows Run Good Ty)as[(Done&Saved&K)|(Warm&Code&u&last&aa&ak&Su&Mu&Bu&Au&Iu&Cu&G&Tail&Frame)].
- exact(conj(proj1(proj1(proj2(proj2 Done))))Saved).
- assert(Span:forall site args v,reached copy_guard u site v ->YJ site(strlit "buffer_read")args ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak v ->Yad v ev ->copy_span v ev args).
{ intros site args v Here AtCall _ Bv.
exact(Y9I h ev rec Ms Fr Gap(proj1(proj1 J))Bh Ready h eq_refl(YgEQ h ev(proj1 Ms)Warm Code)u Su site args v Here AtCall Bv). }
destruct(YhW8 u last h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak r head buf cell dir floor packet stop Before After Cu Mu Iu Bu Span Tail Good)as(St&Cl).
exact(conj(YiU last y ev rec(f_equal(@Yx _)Frame)St)(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last y Frame Cl)).
Qed.
End Qc6k.
Module Qc6l.
Import QnM Qab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD QbWP Qc6f QbIR QmW Qc6g QA1 Qup QbNd QbTN QbWN QFa Qas QT Qkq QV9 Qan QzU Qvo QaF QaG Qzs QaE QoL QQ QaH Qac Qai Qb4 Qct QJ QaU QY QN QG Qaz QdZ.
Import Qc6k QbWq BBCopy Qaj QdU.
Import QbU8.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Theorem YhWB input ctxt s0 k op lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 HostMemory=>Yks x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YvN start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->YfD bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybe start pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n(YE bs)+64<=w2n log ->(op=49 \/op=63 \/op=59 \/op=60) ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->G s ->Live s ->G t/\Ycs t/\Live t.
Proof.
intros D start G builder Live main M Base U P Sys Path At Time AtHead(Ix& (child&r&a&b&Fr&Lo&Gap&St&L) &_)Sponge Nib PL B After O BA Low KeyGap Kind Fetch Call Before(prior& (rn&items&State) &Floor).
pose proof(YjX input ctxt s0 k sys driver head D Sys Path)as OriginHead.
destruct(Y0g start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Sys Path At Time AtHead)as(_&Ready&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
pose proof(reached_trans _ _ _ _ _ _ Path At)as Hit.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1(proj1 Before))as(hp&os&fs&ws&H&A&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfT input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
assert(Keep:forall x y,YW3 x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->G x ->G y).
{ intros x y[Eq|(Mx&Dm&Byte&Keys&Idx)]Words Gx.
- exact(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(YwU head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Dm Byte Keys Idx Words Gx). }
assert(Result:YbN t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items/\G t/\Ya9 t ev rec).
2:{ destruct Result as((next& (count&End) &Bound) &Gt&StT).
split;[exact Gt|split;[exists ev,rec;auto|exists next;split;[exists count,items;exact End|exact Bound]]]. }
refine(Yfvr G Keep main sys s t ev rec op bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ltac:(destruct Kind as[->|[->|[->| ->]]];cbn;auto 8)Hit Fetch Ms Fr Gap Lo B After _ Call).
intros h y out Visit Eq Run Good.
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Before)as Gh.
pose proof(Yc2 s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items B After Eq(ex_intro _ prior(conj(ex_intro _ rn State)Floor)))as Rh.
pose proof(Ykm s h h root stack ev rec tail l bs tx msg fence first N Eq(conj X(conj C(fun addr _=>f_equal(fun st:state 64 HostMemory=>memory st addr)(eq_sym Eq)))))as J.
pose proof(Ygj s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq(conj N(conj(conj X(conj C(fun _ _=>eq_refl)))(conj(conj St L)Ix))))as(_&_&LF&Ih).
assert(Bh:Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h)by exact(conj N(conj J(conj LF Ih))).
assert(Ty:lower<=clock y).
{ pose proof(YaP _ _ _ _ Visit)as Ht;rewrite Run in Ht;exact(N.le_trans _ _ _ Time Ht). }
assert(BaseS:w2n YG<=w2n bs)by lia.
destruct Kind as[->|[->|[->| ->]]].
- destruct(YffQ input ctxt s0 k _ YBD Yka false sys h y out lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D op_balance_shape(proj1 account_tails_checked)YzL Sys Visit Time Order Bh BaseS U P Run Good Ty)as(aa&ak&_&_&Ly&_).
split.
+exact(YgKn input ctxt s0 k _ YBD Yka false sys h y out lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b first(n2w 0)address lo items D op_balance_shape(proj1 account_tails_checked)YzL Sys Visit Time Order Bh BaseS U P Run Good Ty B After ltac:(discriminate)Rh).
+split;[|exact(proj1 Ly)].
exact(YhW0 input ctxt s0 k _ YBD Yka false sys h y out lower root stack ev rec tail l bs pl rows n bo arr tx log msg fence first a b head buf cell dir floor packet stop D op_balance_shape(proj1 account_tails_checked)YzL Sys Visit Time Order Bh BaseS U P Run Good Ty B After Sponge Nib OriginHead PL O BA Low ltac:(discriminate)Gh).
- destruct(YffQ input ctxt s0 k _ hash_tail Yka false sys h y out lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D op_extcodehash_shape(proj2 account_tails_checked)YzL Sys Visit Time Order Bh BaseS U P Run Good Ty)as(aa&ak&_&_&Ly&_).
split.
+exact(YgKn input ctxt s0 k _ hash_tail Yka false sys h y out lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b first(n2w 0)address lo items D op_extcodehash_shape(proj2 account_tails_checked)YzL Sys Visit Time Order Bh BaseS U P Run Good Ty B After ltac:(discriminate)Rh).
+split;[|exact(proj1 Ly)].
exact(YhW0 input ctxt s0 k _ hash_tail Yka false sys h y out lower root stack ev rec tail l bs pl rows n bo arr tx log msg fence first a b head buf cell dir floor packet stop D op_extcodehash_shape(proj2 account_tails_checked)YzL Sys Visit Time Order Bh BaseS U P Run Good Ty B After Sponge Nib OriginHead PL O BA Low ltac:(discriminate)Gh).
- destruct(YffQ input ctxt s0 k _ size_tail YAy true sys h y out lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)Sys Visit Time Order Bh BaseS U P Run Good Ty)as(aa&ak&_&_&Ly&_).
split.
+refine(YgKn input ctxt s0 k _ size_tail YAy true sys h y out lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b first(n2w 0)address lo items D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)Sys Visit Time Order Bh BaseS U P Run Good Ty B After _ Rh).
intros _ en z v aa' ak' SiteE Arena Ben Addr Body Rows.
exact(YgKk input ctxt s0 k sys en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa' ak' first(n2w 0)address lo items D Sys SiteE U P Time BaseS Order Arena Ben Addr Body KeyGap After Rows).
+split;[|exact(proj1 Ly)].
refine(YhW0 input ctxt s0 k _ size_tail YAy true sys h y out lower root stack ev rec tail l bs pl rows n bo arr tx log msg fence first a b head buf cell dir floor packet stop D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)Sys Visit Time Order Bh BaseS U P Run Good Ty B After Sponge Nib OriginHead PL O BA Low _ Gh).
intros _ en z v aa' ak' SiteE Arena Ben Addr Body Cat.
exact(YhW2 input ctxt s0 k sys en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log msg fence first aa' ak' head buf cell dir floor packet stop D Sys SiteE U P Time BaseS Order Arena Ben Addr Body KeyGap After Sponge Nib OriginHead PL O BA Low Cat).
- change(reached main sys(Yh guestFn_op_extcodecopy)h)in Visit.
change(evaluate(Yh guestFn_op_extcodecopy,h)=(out,y))in Run.
pose proof(Yem s h ev(f_equal(@Yx _)Eq)Buf)as Buffer.
assert(Copy:YeD h).
{ intros active Aev;change(YzO(memory(Yj h))active=true);rewrite Eq.
apply Ready;change(YF(Yj s)active);rewrite<-Eq;exact Aev. }
destruct(YgLc input ctxt s0 k sys h y out lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b first(n2w 0)address lo items D Copy Buffer Sys Visit U P Time BaseS Order Bh B KeyGap After Rh Run Good)as(Stack&Rows).
split;[exact Rows|split;[|exact Stack]].
exact(proj2(YhWA input ctxt s0 k sys h y out lower root stack ev rec tail l bs pl rows n bo arr tx log msg fence first a b head buf cell dir floor packet stop D Copy Buffer Sys Visit U P Time BaseS Order Bh B KeyGap After Sponge Nib OriginHead PL O BA Low Gh Run Good)).
Qed.
End Qc6l.
Module Qc6m.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QboH QboE QaXC QG QJ QbR Qai QdK Qd5 QaD QDF Qm6 Qof QaH Qba Qcr Qez Qgk QZ QU QaS QT Qb8 QfF Qan QY Qab QboD QbO QGZ QxQ.
Import QaoR.
Open Scope N_scope.
Theorem YhWC input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists beacon first ws bs lo hi,reached QG.entry_call start YaM beacon/\ reached YaM beacon(Yh guestFn_process_unchecked_system_transaction)first/\Yj first=Yj beacon/\ (first=sys \/Y09 Yk2 beacon Yof first sys) /\ Ydt5 lo hi/\Ya1 start ws/\ forall selected,reached YaM beacon(Yh guestFn_process_unchecked_system_transaction)selected ->Yj selected=Yj beacon ->forall fin ret,lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,selected)=(Some(panSem.Return ret),fin) ->exists en after last frame msg te tx log builder pl rows n bo arr item fence head,reached(Yh guestFn_process_unchecked_system_transaction)selected Ycq en/\ reached Ycq en YaA after/\ evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) /\ Ya after(strlit "child")frame/\Ya after(strlit "msg")msg/\ opened_child_layout after frame/\Ynz after frame/\ Yl after frame 112=panSem.Word msg/\YhR after msg te/\ Ydg after bs pl rows n bo arr tx log builder msg fence head/\ YgJ after msg bs/\YdH after frame msg/\ Yaj bs tx/\w2n YG<=w2n bs/\ YbY after bs ws item/\YsU after ws bs lo hi/\ Yot start after ws lo hi.
Proof.
intros D start Site Cut Prior Saved.
destruct(YgzV input ctxt s0 k sys lower D Site Cut Prior Saved)as(beacon&first&bs&pl&rows&n&bo&arr&ws&item&Beacon&First&Frame&Choice&Base&Bs&Tables&KeyOrder&Workspace&Cache&Older&lo&hi&SourceLow&Forest&Registry).
exists beacon,first,ws,bs,lo,hi;split;[exact Beacon|split;[exact First|split;[exact Frame|split;[exact Choice|split;[exact SourceLow|split;[exact Workspace|]]]]]].
intros selected Selected Same fin ret Enough Run.
pose proof(reached_trans _ _ _ _ _ _ Beacon Selected)as Reach.
assert(SelectedFrame:Yj selected=Yj first)by(now rewrite Same,Frame).
assert(BsSelected:FLOOKUP(globals selected)(strlit "bs")=Some(ValWord bs))by(rewrite(f_equal(@globals _ _)SelectedFrame:globals selected=globals first);exact Bs).
assert(SelectedTables:YHZ selected bs pl rows n bo arr)by(change(YHZ(Yj selected)bs pl rows n bo arr);rewrite SelectedFrame;exact Tables).
pose proof(YgzR first selected bs ws item SelectedFrame Cache)as SelectedCache.
pose proof(YgzS first selected ws bs lo hi SelectedFrame(proj1(proj2(proj2 Forest))))as SelectedForest.
destruct(Ygzb input ctxt s0 k selected fin lower bs pl rows n bo arr ret ws item D Reach Prior Saved Enough Run Base BsSelected SelectedTables KeyOrder Workspace SelectedCache Older)as(en&after&last&frame&msg&te&tx&log&builder&Entry&At&Ret& (Child&Message) &Open&Packet&Link&Empty&Group&Cached& (Order&Floor) & (fence&head&Active&Inputs&Warm) &Preserve&OlderOpen).
destruct Group as(hp&old&new&Ptr&_&Limit&BsBefore&TxBefore&BsKeep&_).
assert(Alloc:YaJ(w2n bs)(globals after))by(exists hp;split;[exact Ptr|lia]).
assert(Protected:YsU after ws bs lo hi)by(exact(conj BsKeep(conj Alloc(conj(Preserve lo hi SelectedForest) (proj2(proj2(proj2 Forest))))))).
assert(RegistryAfter:Yot start after ws lo hi).
{ apply(Yd7p start first after bs ws lo hi).
- exact(Yd7m start first selected after bs(Yd7n start first selected bs SelectedFrame)OlderOpen).
- exact Registry.
- exact(YWz first bs ws item Cache).
- exact(proj2(proj2(proj2 Forest))).
- destruct(proj2(proj2(proj2 Workspace)))as(nib&Binding&_);now exists nib. }
exists en,after,last,frame,msg,te,tx,log,builder,pl,rows,n,bo,arr,item,fence,head.
repeat first[assumption|split].
Qed.
End Qc6m.
Module Qc6n.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import ffi.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qc6m QboN QboJ QaXB QG QJ QaU QY Qai QdK Qd5 Qb8 QbR QaH QfF QFz QaM Qck Qcr Qab QT QN Qaf QvW Qa6 Qag QGZ QxQ.
Import QaoR.
Open Scope N_scope.
Local Opaque evaluate.
Local Example child_tail_keeps_bs:keeps_key(strlit "bs")YdE YaA=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YhWD input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists beacon first ws bs lo hi,reached QG.entry_call start YaM beacon/\ reached YaM beacon(Yh guestFn_process_unchecked_system_transaction)first/\Yj first=Yj beacon/\ (first=sys \/Y09 Yk2 beacon Yof first sys) /\ Ydt5 lo hi/\Ya1 start ws/\ forall selected,reached YaM beacon(Yh guestFn_process_unchecked_system_transaction)selected ->Yj selected=Yj beacon ->forall fin ret,lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,selected)=(Some(panSem.Return ret),fin) ->exists after last child,reached(Yh guestFn_process_unchecked_system_transaction)selected YaA after/\ evaluate(YaA,after)=(Some(panSem.Return(ValWord child)),last) /\ ((evaluate(preparation,after)=(Some(panSem.Return(ValWord child)),last) /\ exists finish,YD1 true after finish last(ValWord child)) \/exists launch launched item,reached YaA after Ycj launch/\ evaluate(Ycj,launch)=(Some(panSem.Return(ValWord child)),launched) /\ hi<=w2n ws/\w2n bs<=scratchStart/\lower<=clock launch/\ FLOOKUP(globals launch)(strlit "bs")=Some(ValWord bs) /\ YbY launch bs ws item/\YHj launch ws bs lo hi/\ Yot start launch ws lo hi).
Proof.
intros D start Site Cut Prior Saved.
destruct(YhWC input ctxt s0 k sys lower D Site Cut Prior Saved)as(beacon&first&ws&bs&lo&hi&Beacon&First&Frame&Choice&SourceLow&Workspaces&Opens).
exists beacon,first,ws,bs,lo,hi;split;[exact Beacon|split;[exact First|split;[exact Frame|split;[exact Choice|split;[exact SourceLow|split;[exact Workspaces|]]]]]].
intros selected Selected Same fin ret Enough Run.
pose proof(reached_trans _ _ _ _ _ _ Beacon Selected)as Reach.
destruct(Opens selected Selected Same fin ret Enough Run)as(en&after&last&child&msg&te&tx&log&builder&pl&rows&n&bo&arr&item&fence&head&Entry&At&Ret&Child&Msg&Layout&Packet&Link&Empty&Group&Inputs&Warm&Order&Floor&Cache&Forest&Registry).
pose proof(reached_trans _ _ _ _ _ _ Entry At)as Tail.
pose proof(YaP _ _ _ _ Tail)as Time;rewrite Run,Ret in Time;cbn[snd]in Time.
assert(Last:lower<=clock last)by(lia).
assert(PriorPlus:YC QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S A E B;exact(Prior p x f args b ls sh C0 S A E ltac:(lia))).
assert(SavedPlus:YB QG.entry_call start(lower+1))by(intros tag x sp fp S B;exact(Saved tag x sp fp S ltac:(lia))).
exists after,last,child;split;[exact Tail|split;[exact Ret|]].
destruct(Ygzi input ctxt s0 k selected after last lower child bs pl rows n bo arr tx log builder msg te fence head ws item D Reach Tail Prior Saved ltac:(rewrite Run;exact Enough)Last Layout Link Empty Inputs Warm Group Order Floor Workspaces Cache Ret)as[Fail|(post&Prepared&Finishes&Cached&Protect&OlderPrep)].
- now left.
- right.
destruct(Yhh _ _ _ _ root_frame_launch_path _ _ _ _ _ Prepared Finishes)as(launch&launched&Path&Launch&_&RunLaunch).
assert(ReachPost:reached QG.entry_call start prepared post)by(exact(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Reach Tail)Prepared)).
assert(PostTime:lower<=clock post)by(pose proof(evaluate_clock _ _ _ _ Finishes);lia).
assert(Fence:w2n bs<=scratchStart).
{ destruct(proj1(proj2 Forest))as(hp&Heap&Fit&Limit).
change(w2n hp<=scratchStart)in Limit;lia. }
destruct(Ygze input ctxt s0 k lower post launch bs ws item D PriorPlus SavedPlus ReachPost PostTime Path Fence Cached)as(LaunchCache&Keeps&OlderLaunch).
assert(TimeLaunch:lower<=clock launch).
{ pose proof(YaP _ _ _ _ Launch)as AfterLaunch.
rewrite Ret,RunLaunch in AfterLaunch;cbn[snd]in AfterLaunch.
pose proof(evaluate_clock _ _ _ _ RunLaunch);lia. }
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _(YN _ _ C _ _(reached_trans _ _ _ _ _ _ Reach Tail))child_tail_keeps_bs Launch))as Bs.
exists launch,launched,item;split;[exact Launch|split;[exact RunLaunch|]].
split;[exact(proj2(proj2(proj2 Forest)))|split;[exact Fence|split;[exact TimeLaunch|split;[rewrite Bs;exact(proj1 Forest)|split;[exact LaunchCache|]]]]].
split;[exact(Keeps lo hi(Protect lo hi(proj1(proj2(proj2 Forest)))))|].
apply(Yd7p start after launch bs ws lo hi).
+exact(Yd7m start after post launch bs OlderPrep OlderLaunch).
+exact Registry.
+exact(YWz after bs ws item Cache).
+exact(proj2(proj2(proj2 Forest))).
+destruct(proj2(proj2(proj2 Workspaces)))as(nib&Binding&_);now exists nib.
Qed.
End Qc6n.
Module Qc6o.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qc6n QboQ QkP QYM Q1X QboR QaG QaD Qb3 Qdw Q6W QaXC Qcr QbR QaS Qb8 QfF Qck Qd8 QG Qaf QJ QY Qab QN QT Qai QaU QaH QGZ QxQ.
Import QaoR.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem YhWE input ctxt s0 k lower b first fin rv after post launch launched_child head last ret child bs pl rows n bo arr tx log builder msg fence tab packet stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaM b ->reached YaM b body first ->Yj first=Yj b ->lower<=clock fin ->evaluate(body,first)=(Some(panSem.Return rv),fin) ->reached body first YaA after ->reached YaA after prepared post ->reached YaA after Ycj launch ->evaluate(Ycj,launch)=(Some(panSem.Return(ValWord child)),launched_child) ->reached Ycj launch driver head ->evaluate(driver,head)=(Some(panSem.Return ret),last) ->YF launch child ->YkC launch child ->YaV launch bs tx msg fence tab(Yai(YS bs pl rows n bo arr tx log builder fence tab)packet stop) ->exists ws lo hi item,Ydt5 lo hi/\Ya1 start ws/\ lower<=clock head/\w2n bs<=scratchStart/\ YbY head bs ws item/\YsU head ws bs lo hi/\ Yot start head ws lo hi.
Proof.
intros D start Prior Saved Beacon Call Frame Time Run At Prepared Launch RunLaunch Head Drive Child Quiet Own.
pose proof(reached_trans _ _ _ _ _ _ Beacon Call)as Sys.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
pose proof(YN _ _ C _ _ Sys)as Cfirst.
assert(Early:lower<=clock first)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(YhWD input ctxt s0 k first lower D Sys Early Prior Saved)as(beacon&entry&ws&block&lo&hi&Visit&Site&InitFrame&Choice&Base&Workspace&FromEntry).
pose proof(YeT start beacon b C Visit Beacon)as Same;subst beacon.
destruct(FromEntry first Call Frame fin rv Time Run)as(other&tailfin&frame&Other&Tail&Cases).
assert(other=after).
{ apply(YQe first other after Cfirst).
- exact(reached_trans _ _ _ _ _ _ Other(YrU other)).
- exact(reached_trans _ _ _ _ _ _ At(YrU after)). }
subst other.
destruct Cases as[(Raised&finish&Exit)|(original&launched&item&Orig&Returns&End&Limit&Before&Bs&Cache&Forest&Registry)].
{ destruct(Ygzp after post(YN _ _ Cfirst _ _ At)Prepared)as(mid&Normal).
congruence. }
pose proof(reached_trans _ _ _ _ _ _ At Orig)as OrigAt.
pose proof(reached_trans _ _ _ _ _ _ At Launch)as LaunchAt.
pose proof(Ygzn first original launch Cfirst OrigAt LaunchAt)as Same;subst original.
pose proof Own as(hp&old&fresh&warm&Ptr&Align&Fit&BsBefore&TxBefore&Fence&Msg&Arr&Slot&_).
rewrite Bs in Slot;injection Slot as SameBlock;subst block.
assert(Active:Ydg launch bs pl rows n bo arr tx log builder msg fence tab).
{ exact(YC8 launch bs tx msg fence tab _(YS bs pl rows n bo arr tx log builder fence tab) (fun _ _ W=>or_introl W)Own). }
assert(PriorPlus:YC QG.entry_call start(lower+1))by(intros p x f args p0 ls sh C0 S A E B;exact(Prior p x f args p0 ls sh C0 S A E ltac:(lia))).
assert(SavedPlus:YB QG.entry_call start(lower+1))by(intros tag x sp fp S B;exact(Saved tag x sp fp S ltac:(lia))).
rewrite RunLaunch in Returns;injection Returns as FrameWord ExitState.
subst frame launched.
destruct(Ygzo input ctxt s0 k first launch launch launched_child lower child bs pl rows n bo arr tx log builder msg fence tab ws item lo hi D PriorPlus SavedPlus Sys LaunchAt LaunchAt Before RunLaunch Cache Forest Child Active Quiet Limit)as(driver_entry&final&value&DriverAt&Exec&Same&Tables&Cached&Protected&Older).
assert(driver_entry=head).
{ apply(YYb first driver_entry head Cfirst).
- exact(reached_trans _ _ _ _ _ _ LaunchAt DriverAt).
- exact(reached_trans _ _ _ _ _ _ LaunchAt Head). }
subst driver_entry.
assert(HeadTime:lower<=clock head).
{ pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ LaunchAt Head))as Order.
rewrite Run,Drive in Order;cbn[snd]in Order.
pose proof(evaluate_clock _ _ _ _ Drive);lia. }
pose proof Tables as(h&ls&fs&ws' &Heap&_&Max&Block&Tx&Gap&Message&Table&Key&_).
assert(Alloc:YaJ(w2n bs)(globals head))by(exists h;split;[exact Heap|lia]).
assert(RegistryAtHead:Yot start head ws lo hi).
{ apply(Yd7p start launch head bs ws lo hi).
- exact Older.
- exact Registry.
- exact(YWz launch bs ws item Cache).
- exact End.
- destruct(proj2(proj2(proj2 Workspace)))as(nib&Binding&_);now exists nib. }
exists ws,lo,hi,item;exact(conj Base(conj Workspace(conj HeadTime(conj Limit(conj Cached(conj(conj Key(conj Alloc(conj Protected End)))RegistryAtHead)))))).
Qed.
End Qc6o.
Module Qc6p.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD Qb8 QT Qav Qb3 Qc6o QaG Qbs QaH Qai Qd8 Qaf QJ QbR Qab Qdw QbG Qck QfF QY QN QG Q1X Qcr.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Example no_driver_in_preparation:excludes_site driver_mark outside_driver preparation=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhWF {F}(en head:state 64 F):code en=Yi ->reached YaA en driver head ->exists post,reached YaA en prepared post.
Proof.
intros C At;destruct(Ya3 _ _ _ _ At)as[(Bad&_)|(q&u&Step&Rest)];[discriminate Bad|].
change(child_run(Seq panLang.Skip(Seq preparation prepared))en q u)in Step;destruct(seq_child_cases _ _ _ _ _ Step)as[(-> & ->)|(-> &Skip)].
{ destruct(Ya3 _ _ _ _ Rest)as[(Bad&_)|(q&u&Bad&_)];[discriminate Bad|inversion Bad]. }
rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(Ya3 _ _ _ _ Rest)as[(Bad&_)|(q&u&Edge&Fin)];[discriminate Bad|].
destruct(seq_child_cases _ _ _ _ _ Edge)as[(-> & ->)|(-> &Run)].
- pose proof(YaR driver_mark outside_driver(proj1 driver_unique_tables)preparation en driver head C no_driver_in_preparation Fin)as Bad;discriminate Bad.
- exists u;change(reached(Seq panLang.Skip(Seq preparation prepared))en prepared u).
eapply reached_child;[|apply seq_right_run;exact Run].
eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity].
Qed.
Theorem YhWG input ctxt s0 k lower b first fin rv after launch launched_child head last ret child bs pl rows n bo arr tx log builder msg fence tab packet stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaM b ->reached YaM b body first ->Yj first=Yj b ->lower<=clock fin ->evaluate(body,first)=(Some(panSem.Return rv),fin) ->reached body first YaA after ->reached YaA after Ycj launch ->evaluate(Ycj,launch)=(Some(panSem.Return(ValWord child)),launched_child) ->reached Ycj launch driver head ->evaluate(driver,head)=(Some(panSem.Return ret),last) ->YF launch child ->YkC launch child ->YaV launch bs tx msg fence tab(Yai(YS bs pl rows n bo arr tx log builder fence tab)packet stop) ->exists ws item,YbY head bs ws item/\Ya1 start ws.
Proof.
intros D start U P Beacon Call Frame Time Run At Launch RunLaunch Head Drive Child Quiet Own.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YhWF after head(YN _ _ C _ _(reached_trans _ _ _ _ _ _ Beacon(reached_trans _ _ _ _ _ _ Call At))) (reached_trans _ _ _ _ _ _ Launch Head))as(post&Prepared).
destruct(YhWE input ctxt s0 k lower b first fin rv after post launch launched_child head last ret child bs pl rows n bo arr tx log builder msg fence tab packet stop D U P Beacon Call Frame Time Run At Prepared Launch RunLaunch Head Drive Child Quiet Own)as(ws&lo&hi&item&_&Work&_&_&Cache&_).
exists ws,item;exact(conj Cache Work).
Qed.
End Qc6p.
Module Qc6q.
Import QaP QbSK Qa3 QEj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qas QfF QaH Qab QN QT QJ Qt5 QbXY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaH.
Import QzU FrameIterationWork Qb63.
Import QN QfF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qab QT QJ.
Open Scope N_scope.
Import Qas QeN QJ.
Import alignment.
Import panLang.
  Import Qt5.
Import list.
Import pan_commonProps.
Import QT QJ Qas.
Import Base.
Import words alignment.
Import QT Qab QJ.
Import QeN Qas.
Import QzU Qt5.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qc6Y.
  Import Qab QaT Qc6b Qb8Y QbSF.
  Import QbU7 BBCopy.
Definition YhWH:list N:= [71;84;85;160;161;162;163;164;240;241;242;244;245;250;255].
Lemma YhWI v:List.In v YgHL ->~(v=49 \/v=63 \/v=59 \/v=60) ->List.In v YhWH.
Proof.
intros I No.
assert(Check:forallb(fun n=>existsb(N.eqb n)(49::63::59::60::YhWH))YgHL=true)by(vm_compute;reflexivity).
pose proof(proj1(forallb_forall _ _)Check v I)as In.
apply existsb_exists in In as(n&Member&E);apply N.eqb_eq in E;subst n.
destruct Member as[<-|[<-|[<-|[<-|Rest]]]];tauto.
Qed.
End Qc6q.
Module Qc6r.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD Qc6p Qc45 QzF QboS QE5 Qb8 Qas QT Qag QU Qaw QZl Qb3 QazB QazA QzU QaG Qah QaI QaE Qaxd QQ QaH Qai Qd8 Qaf Qc4 QJ Qab Qdw Qck QfF QY Qaxc QN QG.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem YhWJ input ctxt s0 k lower b first fin rv after launch launched_child head last ret child bs pl rows n bo arr tx log buf msg fence tab packet stop address:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaM b ->reached YaM b body first ->Yj first=Yj b ->lower<=clock fin ->evaluate(body,first)=(Some(panSem.Return rv),fin) ->reached body first YaA after ->reached YaA after Ycj launch ->evaluate(Ycj,launch)=(Some(panSem.Return(ValWord child)),launched_child) ->reached Ycj launch driver head ->evaluate(driver,head)=(Some(panSem.Return ret),last) ->YF launch child ->YkC launch child ->YaV launch bs tx msg fence tab(Yai(YS bs pl rows n bo arr tx log builder fence tab)packet stop) ->Ya b(strlit "pl")pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+72<=w2n fence ->Yks head bs pl rows n bo arr tx tab log(n2w 0)address builder msg fence tab(w2n packet+96) ->exists kb,w2n kb+128<=w2n pl/\ (forall p x,reached driver head p x ->FLOOKUP(globals x)YeE=Some(ValWord kb)) /\ storage_layout start head bs pl rows n bo arr tx log buf address msg fence tab(w2n packet+96)kb.
Proof.
intros D start builder U P Beacon Call Frame Time Run At Launch RunLaunch Head Drive Child Quiet Own Local PL BL LT LB BF Live.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YhWF after head(YN _ _ C _ _(reached_trans _ _ _ _ _ _ Beacon(reached_trans _ _ _ _ _ _ Call At))) (reached_trans _ _ _ _ _ _ Launch Head))as(post&Prepared).
destruct(Ygzq input ctxt s0 k lower b first fin rv after post launch launched_child head last ret child bs pl rows n bo arr tx log builder msg fence tab packet stop D U P Beacon Call Frame Time Run At Prepared Launch RunLaunch Head Drive Child Quiet Own)as(ws&lo&hi&item&_&Work&_&_&Cache&Forest&Placed).
pose proof(reached_trans _ _ _ _ _ _ Beacon Call)as Sys.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Launch Head))as Path.
assert(Cut:lower<=clock b)by(pose proof(Yas _ _ _ _ Call);pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(beacon_world_floor input ctxt s0 k b lower pl driver head D U P Beacon Cut Local(reached_trans _ _ _ _ _ _ Call Path))as(other&Slot&End).
rewrite(proj1 Cache)in Slot;injection Slot as<-.
pose proof(proj2(Y4W input ctxt s0 k b lower pl D U P Beacon Cut Local))as Early.
assert(M:mapped start)by exact(conj C(Qah.YQ guestAst _ s0 D)).
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call first).
{ eapply reached_child;[exact Sys|rewrite YHw;constructor]. }
destruct(YJc start first Qc4.fresh_tx_call M(Qaw.Yaa guestAst _ s0 D)ltac:(vm_compute;reflexivity)Fresh)as(kb&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:forall p x,reached driver head p x ->FLOOKUP(globals x)YeE=Some(ValWord kb)).
{ intros p x Visit;rewrite(proj2(Yaf _ _ Stable _ _ _ _(YN _ _ C _ _ Sys)Keep(reached_trans _ _ _ _ _ _ Path Visit)));exact Ksys. }
pose proof(Early kb Init)as Kpl.
exists kb;split;[exact Kpl|split;[exact Key|]].
pose proof Live as(prior& (rn&L&_&_&_&_&Tables&_) &_).
exact(Yfyt start head bs pl rows n bo arr tx log buf address msg fence tab(w2n packet+96)kb ws item Cache Work Placed ltac:(lia) (Key _ _(reached_root _ _))ltac:(lia)Tables Live PL BL LT LB BF).
Qed.
End Qc6r.
Module Qc6s.
Import Qb8r Qb3 Qb63.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import FrameIterationWork QaD Qas Qae Qag Qab QN QJ QQ.
Import QA1 Qb8m Qap Qct.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QHk Qag QaF FrameIterationWork QaH.
Import Qb4 Qb6i Qb8k Qb8l.
Lemma YhWK {F}(head x y:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ev rec(op:word 8):let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped x ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya9 x ev rec ->Ye6 x op ->eval x Yar=Some(ValWord(w2w op)) ->evaluate(Yz,x)=(None,y) ->G x ->G y.
Proof.
intros G Mx Fr Small Gap St Price Fetch E((Tables&Catalog&Storage) &Orders).
pose proof Tables as(hp&os&fs&ws&H&A&Max&_).
destruct(YH0 x y ev rec hp op Price Fetch Mx Fr Small Gap St H Max E)as(_&Keys&Words).
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
set(owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
destruct(Yf0O x y hp bs pl rows n bo arr tx log buf cell dir floor(w2n fence)msg fence first owns Mx Dom Byte Keys H Words(fun _ _ W=>or_introl W)Tables Catalog)as(T' &C').
split;[|exact(Yf0o head x y bs pl rows n bo arr tx log buf msg fence first packet stop hp H Words Tables Orders)].
split;[exact T'|split;[exact C'|]].
apply(Yf0M x y bs tx buf arr msg fence first owns Tables Storage Dom Byte).
- intros h P;unfold Yn;rewrite Keys by(cbn;tauto);exact P.
- exact(Yao _ _(proj1 system_keeps_builder_globals)(Yz,x)(proj1 Mx)ProofBatch0080.Qb8m.dispatch_keeps_storage_name _ _ E).
- intros h P a L _;pose proof(eq_trans(eq_sym H)P)as Ep;injection Ep as<-;exact(Words a L).
Qed.
End Qc6s.
Module Qc6t.
Import QbU8 Qeb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QmW Qiq Qas QT QsM Qdz QKF QU QZl QaF FrameIterationWork Qa3 Qap QbS Qt4 Qbp QaP QQ QAA QaH Qb7 Qac QaC Qb4 Qaf QJ Qab QoP Qb6C QY QN QG.
Import QbUB QbUA Qpg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import SourceSemantics.
Import BBCopy QmW QeD QA1 QzF Qas QT Qan QaF QaE QoL QQ QaH Qai Qb4 QJ QY QN QG Qaz QdZ.
Import QE5 QZl QbVr QbVs QbVt QmM.
Import HostMemory.
Import QbVz QdB QbW3 QbW9 QbU7 Qf3 QfY Qgn Qb6B QbWA QbWJ QbWZ QbWr QbWs.
Import ListNotations.
  Theorem YhWL input ctxt s0 k lower cut sys head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->lower<=cut ->YAK start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->Yrj head cut ->w2n YG<=w2n pl ->Ybe start pl ->Yis start pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->w2n(YE bs)+64<=w2n log ->YOT start pl ->w2n kb+128<=w2n pl -> (forall p x,reached driver head p x ->FLOOKUP(globals x)YeE=Some(ValWord kb)) ->let C:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in C head ->forall Aux:state 64 HostMemory.HostMemory->Prop,Aux head -> (forall x y,Yj y=Yj x ->Aux x ->Aux y) -> (forall a b,reached driver head Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->cut<clock b ->Y11 head a b ->Yeum head a b ->~Yev3 a -> ~Ya b(strlit "go")(n2w 0) ->YgLg head(fun x=>C x/\Aux x)a b ->C a ->Aux a ->C b/\Aux b) -> (forall a b(op:word 8),reached driver head Yz a ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) ->cut<clock b ->Y11 head a b ->YgLg head(fun x=>C x/\Aux x)a b ->C a ->Aux a ->Aux b) -> (forall a b(op:word 8),reached driver head Yz a ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) ->cut<clock b ->Y11 head a b ->YrB(w2n op)=false ->storage_pending a op -> (w2n op=71 ->~selfbalance_ready a bs tx) -> (160<=w2n op<=164 ->~YgDS a/\~YgHR a bs pl rows n bo arr tx log buf address msg fence first lo) ->YgLg head(fun x=>C x/\Aux x)a b ->C a ->Aux a ->Aux b -> (w2n op=84/\G a/\Yfys a bs tx pl) \/ (w2n op=85/\G a/\YgK1 a bs pl) \/ (w2n op=93/\Yb7 a tx) \/C b) ->forall x,Qbp.driver_prefix head x ->cut<clock x ->Yam Yap x=true ->(C x/\Aux x) /\layout_trace head(fun y=>C y/\Aux y)x.
Proof.
intros D start G builder main M Base U P Sys Path Time LeCut Prior Credit Sponge Nib Digits PL Before After O BA Low Older Above Packet KeyGap Early Kpl Stable C Seed Aux Initial Transport Finish Step Other.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Path))as Mh.
assert(Move:forall x y,Yj y=Yj x ->C x ->C y).
{ intros x y;exact(Yj6 start x y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After). }
assert(All:forall x,Qbp.driver_prefix head x ->cut<clock x ->reached driver head Yce x/\layout_trace head(fun y=>C y/\Aux y)x/\(Yam Yap x=true ->C x/\Aux x)).
2:{ intros x Pr Bound On;destruct(All x Pr Bound)as(_&Trace&Now);exact(conj(Now On)Trace). }
intros x Pr.
induction Pr as[|u v Past IH On Iter];intro Bound.
- split;[apply Yaxn|split;[constructor|];intro;split;[exact(Move head(Ydf head)eq_refl Seed)|exact(Transport head(Ydf head)eq_refl Initial)]].
- destruct(Yfo u On)as(w&Guard&NZ&Cl).
pose proof(evaluate_clock _ _ _ _ Iter)as Clock;change(clock v<=clock u-1)in Clock.
assert(Strict:clock v<clock u)by lia.
destruct(IH ltac:(lia))as(At&Trace&Live).
pose proof(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w Guard NZ Cl))as Inside.
split;[eapply reached_child;[exact At|apply(while_next_run _ _ _ w None v Guard NZ Cl Iter(or_introl eq_refl))]|].
split;[exact(layout_next head(fun y=>C y/\Aux y)u v Trace Past On(Live On)Iter)|].
intro Again.
assert(Origin:forall a b,Yj a=Yj(dec_clock u) ->Yj b=Yj v ->clock b=clock v ->Y11 head a b).
{ intros a b A B E;assert(Lt:clock b<clock u)by lia;exists u,v;exact(conj Past(conj On(conj Iter(conj Again(conj A(conj B(conj E Lt))))))). }
specialize(Live On);destruct Live as(Live&Companion).
destruct(YbN6 driver head _ v(YN _ _(proj1 Mh)_ _ Inside)Inside Iter)as[(mid&fin&Site&Select&Done&Frame&End& ->)|(pc&out&Site&Body& ->)].
+assert(Go:~Ya fin(strlit "go")(n2w 0)).
{ intro Stop;destruct(Yfo _ Again)as(ww&Test&Pos&_).
pose proof(YcJ(dec_clock u)fin(strlit "done")(strlit "go")(n2w 0)ltac:(discriminate)Stop)as Go.
cbn[Yap eval]in Test;rewrite Go in Test;injection Test as<-;contradiction Pos;reflexivity. }
assert(Continue:C fin/\Aux fin).
2:{ split;[eapply(Move fin);[reflexivity|exact(proj1 Continue)]|eapply(Transport fin);[reflexivity|exact(proj2 Continue)]]. }
assert(MidClock:clock mid<=clock u).
{ pose proof(evaluate_clock _ _ _ _ Select)as Ck;change(clock mid<=clock u-1)in Ck;lia. }
apply(Finish mid fin Site Done End Bound(Origin mid fin Frame eq_refl eq_refl) (ex_intro _ u(conj Past(conj On(conj Frame(conj(N.le_trans _ _ _ Clock(N.le_sub_l _ _))MidClock))))));[|exact Go|exact(ex_intro _ u(conj Trace(conj On(conj Frame Strict))))|exact(Move u mid Frame Live)|exact(Transport u mid Frame Companion)].
intros(Kind&Clean);apply Go.
assert(Epi:forall ep,evaluate(Qdz.epilogue_call,mid)=(None,ep) ->Yj ep=Yj mid).
{ destruct Clean as[Ok|(z&Snap&Count)];intro ep;[exact(YdCm mid ep(YN _ _(proj1 Mh)_ _ Site)Ok)|exact(YdD1 mid ep z(YN _ _(proj1 Mh)_ _ Site)Snap Count)]. }
destruct(Yeup mid fin Done Epi Kind End)as(ep&Same&Exit).
exact(YbMy ep fin Exit).
+set(a:=Ybp(YaZ(dec_clock u))pc)in*.
destruct(YVI a out Body)as(op&Fetch).
assert(Ca:C a)by exact(Move u a eq_refl Live).
pose proof(Origin a out eq_refl eq_refl eq_refl)as Orig.
pose proof(Transport u a eq_refl Companion)as Aa.
pose proof(Step a out op Site Fetch Body Bound Orig(ex_intro _ u(conj Trace(conj On(conj eq_refl Strict))))Ca Aa)as Ao.
split.
2:{ eapply(Transport out);[reflexivity|exact Ao]. }
eapply(Move out);[reflexivity|].
assert(Funding:YvN start head a lower bs pl rows n bo arr tx log buf address msg fence first lo).
{ exists cut,u;refine(conj _(conj Past(conj On(conj _(conj eq_refl(conj Prior Credit))))));lia. }
pose proof(YpY bs pl rows n bo arr tx log builder msg fence first(dec_clock u)a eq_refl(proj2(proj2(Prior u Past On ltac:(lia)))))as Joint.
destruct(YrB(w2n op))eqn:Test.
*destruct Joint as(_& (ev&rec&ca&cb&Fr&Lo&Gap&Stack&_) &_).
exact(YgK5 start a out bs pl rows n bo arr tx log buf address msg fence first lo kb ev rec op(path_mapped _ _ _ _ Mh Site)Fr Lo Gap Stack Test Fetch Body Before After Ca).
*destruct(classic((Ylf op \/w2n op=92) \/Ynd a(w2n op)))as[Read|Rest].
{ exact(YgKT input ctxt s0 k lower sys head a out bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb op D M Base U P Sys Path Site Time Funding Joint Sponge Digits PL Before After KeyGap Early Fetch Body Read Ca). }
destruct(N.eq_dec(w2n op)64)as[Hash|NoHash].
{ destruct Joint as(_& (ev&rec&ca&cb&Fr&Lo&Gap&Stack&_) &_).
unfold w2w in Fetch;rewrite Hash in Fetch.
exact(YgKK start a out bs pl rows n bo arr tx log buf address msg fence first lo kb ev rec M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Path Site))Fetch Fr Lo Gap Stack Body Before After Ca). }
destruct(classic(w2n op=49 \/w2n op=63 \/w2n op=59))as[Account|NoAccount].
{ exact(YgLE input ctxt s0 k sys head a out lower bs pl rows n bo arr tx log buf address msg fence first lo kb(w2n op)D M Base U P Sys Path Site Time Funding ltac:(lia)Fetch Body After Before Joint KeyGap Account Ca). }
destruct(N.eq_dec(w2n op)60)as[CopyCode|NoCopy].
{ unfold w2w in Fetch;rewrite CopyCode in Fetch.
exact(YgLe input ctxt s0 k sys head a out lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M Base U P Sys Path Site Time Funding ltac:(lia)Fetch Body After Before Joint KeyGap Ca). }
assert(Choice:C out \/storage_pending a op).
{ destruct(classic(Ye6 a op))as[Price|NoPrice].
- destruct Joint as(_& (ev&rec&ca&cb&Fr&Lo&Gap&Stack&_) &_).
pose proof(path_mapped _ _ _ _ Mh Site)as Ma.
left;exact(YgK4 start a out bs pl rows n bo arr tx log buf address msg fence first lo kb ev rec op Ma Fr Lo Gap Stack Price Fetch Body(YgKU a out ev rec op Ma Fr Stack Price Fetch Body)Before After Ca).
- right;split;[exact NoPrice|apply(YgLf _ NoAccount NoCopy)].
destruct(N.eq_dec(w2n op)93)as[Transient|NoTransient];[now left|right].
destruct(Ysc u a(Credit u Past On ltac:(lia))eq_refl)as(_&_&Safe).
refine(YgHM a _ NoTransient _ Safe).
apply(YgEY a _(fun Mem=>Rest(or_intror Mem))).
exact(YgBh a op(fun Ar=>Rest(or_introl(or_introl Ar)))NoHash(fun T=>Rest(or_introl(or_intror T)))NoPrice). }
destruct Choice as[Done|Pending];[exact Done|].
destruct(classic(160<=w2n op<=164/\YgHR a bs pl rows n bo arr tx log buf address msg fence first lo))as[(Range&Logs)|NoLog].
{ exact(YgHU start sys head a out lower(w2n op)bs pl rows n bo arr tx log buf address msg fence first lo kb M Base U P Sys Path Site Time Funding Range Fetch Body After Logs Ca). }
assert(Missing:160<=w2n op<=164 ->~YgDS a/\~YgHR a bs pl rows n bo arr tx log buf address msg fence first lo).
{ intros Range;split;intro ProofLog;apply NoLog;split;try exact Range;[apply YgHS;exact ProofLog|exact ProofLog]. }
destruct(classic(w2n op=71/\selfbalance_ready a bs tx))as[(SelfCode&SelfReady)|SelfMiss].
{ unfold w2w in Fetch;rewrite SelfCode in Fetch.
exact(YgKg input ctxt s0 k sys head a out lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M Base U P Sys Path Site Time Funding ltac:(lia)Fetch Body After Before Joint SelfReady Ca). }
pose proof(Stable _ _ Site)as Key.
destruct(Other a out op Site Fetch Body Bound Orig Test Pending(fun Eq Rdy=>SelfMiss(conj Eq Rdy))Missing(ex_intro _ u(conj Trace(conj On(conj eq_refl Strict))))Ca Aa Ao)as[(Code&Ga&Target)|[(Code&Ga&Target)|[(Code&Fields)|Else]]];[| | |exact Else].
3:{ unfold w2w in Fetch;rewrite Code in Fetch.
destruct Joint as(_& (ev&rec&ca&cb&Fr&Lo&Gap&Stack&_) &_).
assert(Cut:lower<=clock sys).
{ destruct(evaluate(main,sys))as[o fin]eqn:R;cbn in Time;pose proof(evaluate_clock _ _ _ _ R);lia. }
exact(YgKC input ctxt s0 k sys a out ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb D M Base Sys(reached_trans _ _ _ _ _ _ Path Site)Cut U P After Fr Gap Lo Stack Fields Key Kpl PL Ca Fetch Body). }
2:{ change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Code in Fetch.
exact(YgK2 input ctxt s0 k lower sys head a out bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb D M Base U P Sys Path Site Time Funding Joint Sponge Nib PL Before After O BA Low KeyGap Early Fetch Body Ga Key(proj2(proj2(proj1(proj1 Joint))))Older Above Packet Target Ca). }
change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Code in Fetch.
exact(YgK3 input ctxt s0 k lower sys head a out bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb D M Base U P Sys Path Site Time Funding Joint Sponge Nib PL Before After ltac:(lia)BA ltac:(lia)KeyGap Early Fetch Body Ga Key ltac:(lia)Target Ca).
Qed.
End Qc6t.
Module Qc6u.
Import QbsA Qov Qcj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD QmW QeD QA1 QzF Qiq QbXY QbVr QE5 QbWs Qc6r Qb8 Qas QZ QT QU Qaw QZl QmM Qb3 Qan QzU QaF FrameIterationWork Qa3 QaG Qah QaI QaE Qbp QaP QQ QaH Qai Qd8 QJ Qab Qdw QoP Qck QfF QY QN Qgn QG Qaz QdZ.
Import QfY QbUA Qpg Qup QbU7 Qc6s Qb4 Qac QoL Qb6B Qc6t QbqD QaU.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem YhWM input ctxt s0 k lower cut b first fin rv after launch launched_child head last ret child bs pl rows n bo arr tx log buf msg fence tab packet stop address cell dir floor dst(Extra:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaM b ->reached YaM b body first ->Yj first=Yj b ->lower<=clock fin ->evaluate(body,first)=(Some(panSem.Return rv),fin) ->reached body first YaA after ->reached YaA after Ycj launch ->evaluate(Ycj,launch)=(Some(panSem.Return(ValWord child)),launched_child) ->reached Ycj launch driver head ->evaluate(driver,head)=(Some(panSem.Return ret),last) ->YF launch child ->YkC launch child ->YaV launch bs tx msg fence tab(Yai(YS bs pl rows n bo arr tx log builder fence tab)packet stop) ->Ya b(strlit "pl")pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+72<=w2n fence ->Yks head bs pl rows n bo arr tx tab log(n2w 0)address builder msg fence tab(w2n packet+96) ->Yl head msg 32=panSem.Word dst ->w2n dst+20<=w2n bs ->w2n msg+40<=scratchStart ->let lo:=w2n packet+96 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence tab floor packet stop in lower<=cut ->YAK start head bs pl rows n bo arr tx log buf address msg fence tab lo cut ->Yrj head cut ->w2n YG<=w2n pl ->Ybe start pl ->Yis start pl ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->w2n(YE bs)+64<=w2n log ->G head -> (forall kb,w2n kb+128<=w2n pl -> (forall p x,reached driver head p x ->FLOOKUP(globals x)YeE=Some(ValWord kb)) ->let C:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence tab lo kb in let Active:=fun x=>Ycs x/\Yks x bs pl rows n bo arr tx tab log(n2w 0)address builder msg fence tab lo in C head -> (forall a b p,reached driver head p a ->cut<=clock b ->YgLg head(fun x=>C x/\G x)a b ->C a ->G a ->Extra a) /\ (forall a b,reached driver head Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->cut<clock b ->Y11 head a b ->Yeum head a b ->~Yev3 a -> ~Ya b(strlit "go")(n2w 0) ->YgLg head(fun x=>C x/\G x)a b ->C a ->G a ->Active a ->C b/\G b) /\ (forall a b(op:word 8),reached driver head Yz a ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) ->cut<clock b ->Y11 head a b ->~Ye6 a op ->Extra a ->C a ->G a ->Active a ->G b) /\ (forall a b(op:word 8),reached driver head Yz a ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) ->cut<clock b ->Y11 head a b ->YrB(w2n op)=false ->storage_pending a op -> (w2n op=71 ->YgNE head a msg/\~selfbalance_ready a bs tx) -> (160<=w2n op<=164 ->~YgDS a/\~YgHR a bs pl rows n bo arr tx log buf address msg fence tab lo) ->YgLg head(fun x=>C x/\G x)a b ->C a ->G a ->Active a ->G b ->w2n op<>93 -> (w2n op=84 ->YgNE head a msg/\~Yfys a bs tx pl) -> (w2n op=85 ->YgNE head a msg/\~YgK1 a bs pl) ->C b)) -> (forall z,Qbp.driver_prefix head z ->Yam Yap z=true ->cut<clock z ->G z/\Extra z/\YPa start(Yj z)bs pl rows n bo arr tx log builder msg fence tab) /\ (cut=lower -> ((forall x,reached driver head Yz x ->Extra x) /\ (forall z,Qbp.driver_prefix head z ->Yam Yap z=true ->G z/\Yks z bs pl rows n bo arr tx tab log(n2w 0)address builder msg fence tab lo)) /\ (forall x y,reached driver head Yz x ->evaluate(Yz,x)=(None,y) ->Ycs y/\Yks y bs pl rows n bo arr tx tab log(n2w 0)address builder msg fence tab lo)).
Proof.
intros D start builder U P Beacon Call Frame Time Run At Launch RunLaunch Head Drive Child Quiet Own Local PL BL LT LB BF Live To End Fit lo G LeCut Prior Credit Sponge Nib Digits O BA Low Older Above Packet KeyGap Initial Steps.
destruct(YhWJ input ctxt s0 k lower b first fin rv after launch launched_child head last ret child bs pl rows n bo arr tx log buf msg fence tab packet stop address D U P Beacon Call Frame Time Run At Launch RunLaunch Head Drive Child Quiet Own Local PL BL LT LB BF Live)as(kb&Kpl&Stable&Seed).
destruct(Steps kb Kpl Stable Seed)as(Recover&Finish&Advance&Other).
assert(Code0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by exact(conj Code0(Qah.YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Beacon Call)as Sys.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Launch Head))as Path.
assert(Cut:lower<=clock b)by(pose proof(Yas _ _ _ _ Call);pose proof(evaluate_clock _ _ _ _ Run);lia).
pose proof(proj2(Y4W input ctxt s0 k b lower pl D U P Beacon Cut Local))as Early.
assert(Bound:lower<=clock(snd(evaluate(body,first))))by(rewrite Run;exact Time).
assert(Msg:w2n pl<=w2n msg).
{ pose proof Live as(prior& (rn&L&_&_&_&_&Tables&_) &_).
destruct Tables as(hp&old&fresh&warm&_&_&_&BT&TF&FM&_);lia. }
assert(Operands:forall x,~YgNE head x msg ->Yfys x bs tx pl/\YgK1 x bs pl).
{ intros x Same;destruct(YgNF head x msg Same)as(Link&Eq).
split;intros ev Active;exists msg,dst;split;[exact Msg| |exact Msg|];split;[exact Fit| |exact Fit|];split;[exact(Link ev Active)| |exact(Link ev Active)|];split;[rewrite Eq;exact To|now left|rewrite Eq;exact To|exact End]. }
assert(Active:forall x y,cut<clock y ->Y11 head x y ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence tab lo kb ->Ycs x/\Yks x bs pl rows n bo arr tx tab log(n2w 0)address builder msg fence tab lo).
{ intros x y BoundY(pre&next&Pr&On&_&_&Eq&_&_&Lt) (ws&item&items&_&_&_&_&_&_&prior& (rn&State) &Floor).
split.
- destruct(YpY bs pl rows n bo arr tx log builder msg fence tab(dec_clock pre)x Eq(proj2(proj2(Prior pre Pr On ltac:(lia)))))as(_& (ev&rec&ca&cb&Fr&Small&Gap&St&_) &_).
exists ev,rec;exact(conj Fr(conj Small(conj Gap St))).
- exists prior;split;[exists rn,items;exact State|exact Floor]. }
assert(Prefix:forall x,Qbp.driver_prefix head x ->cut<clock x ->Yam Yap x=true -> (storage_layout start x bs pl rows n bo arr tx log buf address msg fence tab lo kb/\G x) /\ layout_trace head(fun z=>storage_layout start z bs pl rows n bo arr tx log buf address msg fence tab lo kb/\G z)x).
{ intros current Pr Cut0 On;refine(YhWL input ctxt s0 k lower cut first head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence tab address lo kb D M(Qaw.Yaa guestAst _ s0 D)U P Sys Path Bound LeCut Prior Credit Sponge Nib Digits PL BL LT O BA Low Older Above Packet KeyGap Early Kpl Stable Seed G Initial(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence tab floor packet stop)_ _ _ current Pr Cut0 On).
{ intros x y Site Done R T Orig FOrigin NS Go History Cx Gx.
exact(Finish x y Site Done R T Orig FOrigin NS Go History Cx Gx(Active x y T Orig Cx)). }
{ intros x y op Site Fetch Body T Orig Hx Cx Gx.
destruct(classic(Ye6 x op))as[Price|Nonpriced].
{ destruct(Active x y T Orig Cx)as((ev&rec&Fr&Small&Gap&St) &_).
exact(YhWK head x y bs pl rows n bo arr tx log buf cell dir msg fence tab floor packet stop ev rec op(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Path Site)))Fr Small Gap St Price Fetch Body Gx). }
exact(Advance x y op Site Fetch Body T Orig Nonpriced(Recover x y _ Site(N.lt_le_incl _ _ T)Hx Cx Gx)Cx Gx(Active x y T Orig Cx)). }
intros x y op Site Fetch Body T Orig Test Pending Self Missing History Cx Gx Gy.
assert(Changed:w2n op=71 ->YgNE head x msg/\~selfbalance_ready x bs tx).
{ intro Code;split;[|exact(Self Code)].
apply NNPP;intro Same;apply(Self Code).
exact(YgND head x bs msg dst To End Fit tx(YgNF head x msg Same)). }
destruct(N.eq_dec(w2n op)93)as[Code|Not93].
{ right;right;left;exact(conj Code(proj2(proj1(proj2 Gx)))). }
destruct(classic(w2n op=84/\Yfys x bs tx pl))as[(Code&Target)|Not84].
{ left;exact(conj Code(conj Gx Target)). }
destruct(classic(w2n op=85/\YgK1 x bs pl))as[(Code&Target)|Not85].
{ right;left;exact(conj Code(conj Gx Target)). }
right;right;right;apply(Other x y op Site Fetch Body T Orig Test Pending Changed Missing History Cx Gx(Active x y T Orig Cx)Gy Not93).
- intro Code;split;[apply NNPP;intro Same;exact(Not84(conj Code(proj1(Operands x Same))))|intro Target;exact(Not84(conj Code Target))].
- intro Code;split;[apply NNPP;intro Same;exact(Not85(conj Code(proj2(Operands x Same))))|intro Target;exact(Not85(conj Code Target))]. }
split.
{ intros z Trace On High.
destruct(Prefix z Trace High On)as((Cz&Gz) &History).
pose proof(Yck head z Trace)as Site.
refine(conj Gz(conj _(layout_head_cache start z bs pl rows n bo arr tx log buf address msg fence tab lo kb(Stable _ _ Site)Cz))).
exact(Recover z(set_clock cut z)_ Site(N.le_refl _) (ex_intro _ z(conj History(conj On(conj eq_refl High))))Cz Gz). }
intros ->.
split.
{ split.
2:{ intros z Trace On.
pose proof(Yh3D head z lower(N.le_trans _ _ _ Bound(YaP _ _ _ _ Path))Trace On)as High.
destruct(Prefix z Trace High On)as(((ws&item&items&_&_&_&_&_&_&prior& (rn&State) &Floor) &Gz) &_).
split;[exact Gz|exists prior;split;[exists rn,items;exact State|exact Floor]]. }
intros x Site;destruct(YgHK start first head x lower M Sys Path Site Bound)as(pre&Pr&On&CutPre&FramePre).
destruct(Prefix pre Pr CutPre On)as((Cp&Gp) &Trace).
refine(Recover x(set_clock lower x)_ Site(N.le_refl _) (ex_intro _ pre(conj Trace(conj On(conj FramePre CutPre))))_ _).
- exact(Yj6 start pre x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LT FramePre Cp).
- exact(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence tab floor packet stop pre x FramePre Gp). }
intros x y Site Eval.
destruct(Yh3C start first head x y last ret Code0 Sys Path Drive Site Eval)as(z&Trace&On&Eq&Clock).
assert(High:lower<clock z).
{ apply(Yh3D head z lower);[|exact Trace|exact On].
exact(N.le_trans _ _ _ Bound(YaP _ _ _ _ Path)). }
destruct(YpY bs pl rows n bo arr tx log builder msg fence tab(dec_clock z)y(eq_sym Eq) (proj2(proj2(Prior z Trace On High))))as(_& (ev&rec&ca&cb&Fr&Small&Gap&St&_) &_).
split;[exists ev,rec;exact(conj Fr(conj Small(conj Gap St)))|].
destruct(Yj6 start z y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LT(eq_sym Eq) (proj1(proj1(Prefix z Trace High On))))as(ws&item&items&_&_&_&_&_&_&prior& (rn&State) &Floor).
exists prior;split;[exists rn,items;exact State|exact Floor].
Qed.
End Qc6u.
Module Qc6v.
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
Import QbbV Qbdz QbWQ QbWY QmW Qbe1 QbZ9 Qe5 QbWw QbSh QbYz QE5 Qas QT Qan QbRL Qmj QaF QaG Qzs QaE QoL QQ QaH Qbc Qai QJ QY QaR QN QG Qaz QbOw QwM QbU8.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Theorem YhWN input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb op:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YvN start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->YfD bs pl rows n bo arr tx log builder msg fence first s ->w2n(YE bs)+64<=w2n log ->(op=49 \/op=63 \/op=59) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->Yge t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint KeyGap Kind(ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&Live) ((Res&Pack) &Clear&Capacity).
destruct(Y0g start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(proj1(proj1 X))as(E&R&_).
destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(YfT input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
destruct(YgLD input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak ws item kb D Kind Root Site U P Time Floor Order N Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Fetch Call Work(conj Placed Prefix))as(Pt&Ct).
destruct(Ygcc input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak D Kind Root Site U P Time Floor Order N Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Buf Fetch Call)as(((Xt&_) &_) &_).
pose proof(proj1(proj1 Xt))as(Et&_).
assert(Id:forall e,YF t e ->e=ev).
{ intros e Ae;unfold YF in Ae,Et;rewrite Et in Ae;now injection Ae. }
pose proof(proj1(proj1(proj2 X)))as Full.
assert(KeepCap:forall x,YeP s ev x ->scratchStart<=w2n x ->memory t x=memory s x).
{
intros x Own High.
destruct(YGF s root stack ev rec tail l hp N X Hp Hi x Own High)as(Cls&Hand&Unt&Rx&Cell).
exact(YgVy input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak x D Kind Root Site U P Time Floor Order N Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Cls Hand Unt Rx Cell Fetch Call). }
pose proof(YgRk s t ev rec Fr Full KeepCap)as Stable.
assert(Transfer:forall b len,YcF t ev b len -> (exists owns,Y7 s bs tx msg fence first owns/\owns b len) ->exists owns,Y7 t bs tx msg fence first owns/\owns b len).
{ intros b len Alloc Owned.
destruct Owned as(owns&Rt&O).
destruct(Ygcf input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak first(n2w 0)address lo L0 D Kind Root Site U P Time Floor Order N Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Before After KeyGap Live Fetch Call owns Rt)as(more&T&Add).
exists more;exact(conj T(Add b len O)). }
split;[split|split].
4:{ exact(YfzY s t ev rec E Id Capacity Fr Full KeepCap). }
- intros e Ae header data cap Slot Data Size Small Heap;rewrite(Id e Ae)in Slot.
assert(Alloc:YcF t ev data(8*cap)).
{ right;exists header,cap;auto 8. }
pose proof(Stable _ _ Alloc)as Old.
refine(conj _(Transfer _ _ Alloc _));destruct Old as[Del|(q&c&S&D0&Z&Low&High&Eq)].
+destruct C as(owns&Rt&O);exact(proj2(O ev rec(or_introl eq_refl)_ _ Del)).
+exact(proj1(Res ev E q data c S D0 Z Low High)).
+destruct C as(owns&Rt&O);exists owns;exact(conj Rt(proj1(O ev rec(or_introl eq_refl)_ _ Del))).
+rewrite Eq;exact(proj2(Res ev E q data c S D0 Z Low High)).
- intros e Ae;rewrite(Id e Ae).
destruct(YN6 s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(Pack ev E))as(items&Rows&Apart).
refine(Y8k t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items _ _).
+exact(YgKo input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak first(n2w 0)address lo items D Kind Root Site U P Time Floor Order N Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Before After KeyGap Rows Fetch Call).
+intros r I b len c z Alloc Seg;exact(Apart r I b len c z(Stable b len Alloc)Seg).
- intros e Ae(w&q&b&len&c&z&Cache&Alloc&Seg&Rest);rewrite(Id e Ae)in Alloc.
destruct(live_cache_unique t ws item w q(proj1 Ct)Cache)as(Ew&Eq);subst w q.
apply(Clear ev E);exists ws,item,b,len,c,z;exact(conj(proj1 Prefix)(conj(Stable b len Alloc)(conj Seg Rest))).
Qed.
End Qc6v.
Module Qc6w.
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
Import Qlu Q3i Qbb2 QbWq QmW QbZ9 Qe5 QbWw QbSh QbYz QbWm QE5 Qas QVS QT Qan QbRL Qmj QaF Qaa QfB QaG Qzs QaE QoL QQ QaH Qbc QwM Qai QJ QY QaR QN QG Qaz QbOw QbU8.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Theorem YhWO input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YvN start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->eval s Yar=Some(ValWord(n2w 60)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->YfD bs pl rows n bo arr tx log builder msg fence first s ->w2n(YE bs)+64<=w2n log ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->Yge t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint KeyGap(ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&Live) ((Res&Pack) &Clear&Capacity).
destruct(Y0g start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(proj1(proj1 X))as(E&R&_).
destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(YfT input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
destruct(YgLW input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak ws item kb D Copy Buf Root Site U P Time Floor Order N Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Fetch Call Work(conj Placed Prefix))as(Pt&Ct).
destruct(YgEU input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak D Copy Buf Root Site U P Time Floor Order N Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Fetch Call)as(((Xt&_) &_) &_).
pose proof(proj1(proj1 Xt))as(Et&_).
assert(Id:forall e,YF t e ->e=ev).
{ intros e Ae;unfold YF in Ae,Et;rewrite Et in Ae;now injection Ae. }
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1(proj1(proj2 X)))as Full.
assert(Keep:forall x,YeP s ev x ->scratchStart<=w2n x ->Yfz s t bs tx msg fence first/\memory t x=memory s x).
{ intros x Own High.
destruct(YGF s root stack ev rec tail l hp N X Hp Hi x Own High)as(Cls&Hand&Unt&Rx&Cell).
assert(Skip:x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct(YAd s ev rec hp x(YfC s ev rec Full)Fr Hp Own)as[H|H];[change(w2n hp<=scratchStart)in Hi;lia|].
destruct H as[H|[->| ->]];split;intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia. }
exact(YgVD input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak x D Copy Buf Root Site U P Time Floor Order N Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Fetch Call Before KeyGap After(conj Cls(conj Unt(conj Rx Skip)))Hand Cell). }
pose proof(YgRk s t ev rec Fr Full(fun x A H=>proj2(Keep x A H)))as Stable.
assert(Transfer:Yfz s t bs tx msg fence first).
{ destruct Full as(tab&keys&nodes&ord&max&size&stride&Name&_).
refine(proj1(Keep(ev+n2w 88)%w _ _)).
- left;exists tab;split;[exact Name|now left].
- rewrite Off by lia;lia. }
split;[split|split].
4:{ exact(YfzY s t ev rec E Id Capacity Fr Full(fun x A H=>proj2(Keep x A H))). }
- intros e Ae header data cap Slot Data Size Small Heap;rewrite(Id e Ae)in Slot.
assert(Alloc:YcF t ev data(8*cap)).
{ right;exists header,cap;auto 8. }
pose proof(Stable _ _ Alloc)as Old.
assert(Owned:exists owns,Y7 s bs tx msg fence first owns/\owns data(8*cap)).
{ destruct Old as[Del|(q&c&S&D0&Z&Low&High&Eq)].
- destruct C as(owns&Rt&O);exists owns;exact(conj Rt(proj1(O ev rec(or_introl eq_refl)_ _ Del))).
- rewrite Eq;exact(proj2(Res ev E q data c S D0 Z Low High)). }
destruct Owned as(owns&Rt&Own).
destruct(Transfer owns Rt)as(more&T&Add).
split;[|exists more;exact(conj T(Add _ _ Own))].
destruct Old as[Del|(q&c&S&D0&Z&Low&High&Eq)].
+destruct C as(other&Ro&O);exact(proj2(O ev rec(or_introl eq_refl)_ _ Del)).
+exact(proj1(Res ev E q data c S D0 Z Low High)).
- intros e Ae;rewrite(Id e Ae).
destruct(YN6 s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(Pack ev E))as(items&Rows&Apart).
refine(Y8k t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items _ _).
+exact(YgLd input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak first(n2w 0)address lo items D Copy Buf Root Site U P Time Floor Order N Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Fetch Call Before KeyGap After Rows).
+intros r I b len c z Alloc Seg;exact(Apart r I b len c z(Stable b len Alloc)Seg).
- intros e Ae(w&q&b&len&c&z&Cache&Alloc&Seg&Rest);rewrite(Id e Ae)in Alloc.
destruct(live_cache_unique t ws item w q(proj1 Ct)Cache)as(Ew&Eq);subst w q.
apply(Clear ev E);exists ws,item,b,len,c,z;exact(conj(proj1 Prefix)(conj(Stable b len Alloc)(conj Seg Rest))).
Qed.
End Qc6w.
Module Qc6x.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr QbFs Qlu QbZD QCm QZ QT Qkq Qan Qah QrX Qf8 QaV QtB QdJ QdE QyM QQ Qba Qbu QeU Qac Qai QJ QaU QY QN Qkc QbFu QG Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Theorem YhWP input ctxt s0 k sys h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let body:=Yh guestFn_op_selfbalance in reached QG.entry_call start main sys ->reached main sys body h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->Ye0 ev rec addr ->nested_frames root stack((ev,rec)::tail) ->w2n cm+40<=scratchStart ->Yl h ev 112=Word cm ->Yl h cm 32=Word target -> (w2n target+20<=w2n bs \/(w2n Yy<=w2n target/\w2n target+20<=dimword 64) \/forall en,reached body h(Yh guestFn_get_account)en ->Yet en bs tx target) ->let P:=fun s=>Ylt h s bs tx msg fence first ev rec addr/\rj_inv h ev rec tail l bs tx msg fence first s/\ Yff s bs pl rows n bo arr tx log builder msg fence first/\ Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b in P h ->evaluate(body,h)=(r,t) ->Yah r ->P t.
Proof.
intros D start main body Sys At U V Time Floor Order Clear N Lim C Target TK P Live Run End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
refine(YfZj body h h t ev cm target r P(reached_root _ _) (path_mapped _ _ _ _ M Root)Fr Lim C Target _ _ _ _ Live Run End).
- intros x(_&J&_);exact(proj1(proj1(proj1(proj1 J)))).
- intros x y F(Rows&J&Ix&L).
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(watch_frame h x y _ _ _ _ _ _ _ _ F Rows)|].
exact(conj(Ykm x y h root stack ev rec tail l bs tx msg fence first N F J) (conj(proj2(YkO x y ev rec bs pl rows n bo arr tx log builder msg fence first F(conj St Ix))) (proj2(YgQ x y ev rec bs pl rows n bo arr tx log builder msg fence first a b F(conj St L))))).
- intros stmt x y o fuel Check Mx(Rows&J&Ix&L)Call Flow.
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(watch_stack stmt h x y ev rec fuel o _ _ _ _ _ addr Check Mx Fr Gap Clear Call Flow Rows)|].
exact(conj(YuY x y h root stack ev rec tail l bs tx msg fence first stmt fuel o Check Mx N J Call Flow) (conj(proj2(Ysa stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first Check Mx Fr(conj St Ix)Call Flow)) (proj2(YtG stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first a b Check Mx Fr(conj St L)Call Flow)))).
- intros en z v Site Key(Rows&J&Ix&L)Get.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(YaP _ _ _ _ Visit)as T;rewrite Get in T;cbn[snd]in T.
destruct(Yft en ev rec(proj1(proj1 J)))as(sp&Sp&Low&Cap).
assert(Mode:Yet en bs tx target).
{ destruct TK as[Lo|[Hi|Gen]];[exact(Yddw en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left|exact(Gen en Site)]. }
destruct(Ygo en bs tx target(proj2(proj2(proj1 Ix)))Mode)as(Kp&Kb).
pose proof(YQF input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(reached_trans _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T)N J(proj1 L)Floor target Kp Kb Key Sp Low Cap)as Jz.
destruct(YgMW input ctxt s0 k en z v lower ev rec bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T) (proj1(proj1 J)) (proj1 L)Floor target Kp Kb Key)as(Reg&High).
split.
{ destruct Rows as(R&Cell).
exact(conj(Yrd h en z _ _ _ _ _ R Reg) (YOS en z ev rec addr _ Fr Gap(proj1(proj2(proj2 Clear)))Cell(proj1(proj1 Jz))High)). }
split;[exact Jz|].
exact(YfZf input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D Sys Visit U V Time Floor Order Ix Key Mode Fr L Sp ltac:(lia)Get).
Qed.
End Qc6x.
Module Qc6y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlu Q7y QCm Qc6x QZ QT QU Qkq QgH QdX Qan QaF Qah QrX Qf8 QaV Qfp QtB QdJ QdE QQ Qba Qbu Qbc QeU Qx7 Qac Qai Qay QJ Qab Qaj QtD Qgz QY QN QJ8 QG Qao QfP Qae Qad.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Theorem YhWQ input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let body:=Yh guestFn_op_selfbalance in reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->nested_frames root stack((ev,rec)::tail) ->w2n cm+40<=scratchStart ->Yl s ev 112=Word cm ->Yl s cm 32=Word target -> (forall h,reached main sys body h ->Yj h=Yj s ->w2n target+20<=w2n bs \/(w2n Yy<=w2n target/\w2n target+20<=dimword 64) \/forall en,reached body h(Yh guestFn_get_account)en ->Yet en bs tx target) ->scratchStart<=w2n rec ->rj_inv s ev rec tail l bs tx msg fence first s ->Yff s bs pl rows n bo arr tx log builder msg fence first ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->eval s Yar=Some(ValWord(n2w 71)) ->evaluate(Yz,s)=(None,t) ->Ye0 ev rec addr ->Yfq ev rec addr ->cellP s ev rec addr(memory s addr) ->Yfz s t bs tx msg fence first/\memory t addr=memory s addr.
Proof.
intros D start main body Sys At U V Time Floor Order N Lim C Target TK Lo J Ix L Fetch Call Clear Hand Cell.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
set(op:=71).
assert(Byte:List.In op YDf)by(now left).
set(en:=Ya2 s(n2w op)).
pose proof(Yjn _ sys s t _(proj1 Ms)At Fetch Call)as Dispatch.
assert(BodyCell:forall h y r,reached main sys(Yh(YuP op))h ->Yj h=Yj s ->evaluate(Yh(YuP op),h)=(r,y) ->Yah r ->Ylt s y bs tx msg fence first ev rec addr).
{
intros h y r Site Eq Run Good.
pose proof(YkO s h ev rec bs pl rows n bo arr tx log builder msg fence first Eq(conj St Ix))as(_&Ih).
pose proof(YgQ s h ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq(conj St L))as LF.
change(reached main sys(Yh guestFn_op_selfbalance)h)in Site.
change(evaluate(Yh guestFn_op_selfbalance,h)=(r,y))in Run.
destruct(Ykm s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X&R&_).
assert(Mem:memory h=memory s)by exact(f_equal(@memory 64 _)Eq).
assert(Ch:Yl h ev 112=Word cm)by(unfold Yl;rewrite Mem;exact C).
assert(Th:Yl h cm 32=Word target)by(unfold Yl;rewrite Mem;exact Target).
assert(Bh:Ylt h h bs tx msg fence first ev rec addr).
{ split;[intros owns Q;exists owns;auto|rewrite Mem;exact(cellP_data s h ev rec addr _(f_equal(@Yx _)Eq)Cell)]. }
destruct(YhWP input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b addr D Sys Site U V Time Floor Order Clear N Lim Ch Th(TK h Site Eq) (conj Bh(conj(conj X(conj R(fun a _=>eq_refl)))(conj Ih(proj2 LF))))Run Good)as((Reg&Cy) &Jy&_).
split;[|now rewrite Mem in Cy].
refine(Yrd s h y _ _ _ _ _(YvD s s h _ _ _ _ _ Eq _)Reg).
intros owns Q;exists owns;auto. }
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->Ylt s z bs tx msg fence first ev rec addr).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YBO main sys en z op _ _ ret(YIc op Byte)(YIb op Byte)(proj1 Ms)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(watch_frame s y z _ _ _ _ _ _ _ _ Fin(BodyCell h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YBN main sys en z op _ _ exn(YIc op Byte)(YIb op Byte)(proj1 Ms)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exact(watch_frame s y z _ _ _ _ _ _ _ _ Fin(BodyCell h y _ Visit Eq Eval eq_refl)). }
destruct(Yaz YA Yz s)as(kk&W).
destruct(YhL s t(n2w op)kk(proj1 Ms)Fetch Call W)as(z&j&Work& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Action z _ Run Logic.I)as(Reg&_&_&Keep).
split;[exact(YvD s z(set_locals(locals s)z)_ _ _ _ _ eq_refl Reg)|exact Keep].
- destruct(Action z _ Run eq_refl)as(Reg&Lz&_&Az);pose proof(YI _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(Ypr entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
split.
+refine(YvD s u t _ _ _ _ _ End _).
refine(Yrd s z u _ _ _ _ _ Reg _).
destruct(Yvn entry u ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Body)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
intros owns O;exists owns;split;[|auto].
pose proof O as(hp&_&_&_&Hp&Al&Max&_).
refine(YuI z u _ _ _ _ _ owns hp hp O _).
constructor;[exact Hp|unfold Yn;rewrite Keys by(apply in_or_app;left;cbn;tauto);exact Hp|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;apply in_or_app;left;cbn;tauto|apply Keys;apply in_or_app;left;cbn;tauto|exact Dom|exact Be|].
intros loc EndA;apply Words;change(w2n hp<=scratchStart)in Max;lia.
+rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 addr Hand);exact Az.
Qed.
End Qc6y.
Module Qc6z.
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
Import Qlu QmW QbZ9 Qe5 QbWw QfY QbSh QbYz Qc6y Qbs1 QbWD QbWI QE5 Qas QVS QT Qan QbRL Qmj QaF Qaa QfB QaG Qzs QaE QoL QQ QaH Qbc QwM Qai QJ QY QaR QN QG QbOw QbU8.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Theorem YhWR input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YvN start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->eval s Yar=Some(ValWord(n2w 71)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->YfD bs pl rows n bo arr tx log builder msg fence first s ->selfbalance_ready s bs tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->Yge t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint Ready(ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&Live) ((Res&Pack) &Clear&Capacity).
destruct(Y0g start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(proj1(proj1 X))as(E&R&_).
destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(YfT input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
destruct(Ready ev E)as(cm&target&Lim&Msg&Tgt&TK).
destruct(YgKY input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak ws item kb D Root Site U P Time Floor Order N Lim Msg Tgt ltac:(intros h _ F;destruct TK as[KeyLow|[KeyHigh|AtKey]];[now left|right;now left|right;right;intros;apply(AtKey h);assumption])Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Fetch Call Work Placed Prefix)as(Pt&Ct).
destruct(Yh5y input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak D Root Site U P Time Floor Order N Lim Msg Tgt ltac:(intros h _ F;destruct TK as[KeyLow|[KeyHigh|AtKey]];[now left|right;now left|right;right;intros;apply(AtKey h);assumption])Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Buf Fetch Call)as(((Xt&_) &_) &_).
pose proof(proj1(proj1 Xt))as(Et&_).
assert(Id:forall e,YF t e ->e=ev).
{ intros e Ae;unfold YF in Ae,Et;rewrite Et in Ae;now injection Ae. }
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1(proj1(proj2 X)))as Full.
assert(Keep:forall x,YeP s ev x ->scratchStart<=w2n x ->Yfz s t bs tx msg fence first/\memory t x=memory s x).
{ intros x Own High.
destruct(YGF s root stack ev rec tail l hp N X Hp Hi x Own High)as(Cls&Hand&Unt&Rx&Cell).
assert(Skip:x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct(YAd s ev rec hp x(YfC s ev rec Full)Fr Hp Own)as[H|H];[change(w2n hp<=scratchStart)in Hi;lia|].
destruct H as[H|[->| ->]];split;intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia. }
exact(YhWQ input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak x D Root Site U P Time Floor Order N Lim Msg Tgt ltac:(intros h _ F;destruct TK as[KeyLow|[KeyHigh|AtKey]];[now left|right;now left|right;right;intros;apply(AtKey h);assumption])Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Fetch Call(conj Cls(conj Unt(conj Rx Skip)))Hand Cell). }
pose proof(YgRk s t ev rec Fr Full(fun x A H=>proj2(Keep x A H)))as Stable.
assert(Transfer:Yfz s t bs tx msg fence first).
{ destruct Full as(tab&keys&nodes&ord&max&size&stride&Name&_).
refine(proj1(Keep(ev+n2w 88)%w _ _)).
- left;exists tab;split;[exact Name|now left].
- rewrite Off by lia;lia. }
split;[split|split].
4:{ exact(YfzY s t ev rec E Id Capacity Fr Full(fun x A H=>proj2(Keep x A H))). }
- intros e Ae header data cap Slot Data Size Small Heap;rewrite(Id e Ae)in Slot.
assert(Alloc:YcF t ev data(8*cap)).
{ right;exists header,cap;auto 8. }
pose proof(Stable _ _ Alloc)as Old.
assert(Owned:exists owns,Y7 s bs tx msg fence first owns/\owns data(8*cap)).
{ destruct Old as[Del|(q&c&S&D0&Z&Low&High&Eq)].
- destruct C as(owns&Rt&O);exists owns;exact(conj Rt(proj1(O ev rec(or_introl eq_refl)_ _ Del))).
- rewrite Eq;exact(proj2(Res ev E q data c S D0 Z Low High)). }
destruct Owned as(owns&Rt&Own).
destruct(Transfer owns Rt)as(more&T&Add).
split;[|exists more;exact(conj T(Add _ _ Own))].
destruct Old as[Del|(q&c&S&D0&Z&Low&High&Eq)].
+destruct C as(other&Ro&O);exact(proj2(O ev rec(or_introl eq_refl)_ _ Del)).
+exact(proj1(Res ev E q data c S D0 Z Low High)).
- intros e Ae;rewrite(Id e Ae).
destruct(YN6 s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(Pack ev E))as(items&Rows&Apart).
refine(Y8k t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items _ _).
+exact(YgKf input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak first(n2w 0)address lo items D Root Site U P Time Floor Order Before After N Lim Msg Tgt ltac:(intros h _ F;destruct TK as[KeyLow|[KeyHigh|AtKey]];[now left|right;now left|right;right;intros;apply(AtKey h);assumption])Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Rows Fetch Call).
+intros r I b len c z Alloc Seg;exact(Apart r I b len c z(Stable b len Alloc)Seg).
- intros e Ae(w&q&b&len&c&z&Cache&Alloc&Seg&Rest);rewrite(Id e Ae)in Alloc.
destruct(live_cache_unique t ws item w q(proj1 Ct)Cache)as(Ew&Eq);subst w q.
apply(Clear ev E);exists ws,item,b,len,c,z;exact(conj(proj1 Prefix)(conj(Stable b len Alloc)(conj Seg Rest))).
Qed.
End Qc6z.
Module Qc70.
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
Import Qlu QcD QmW QbZ9 Qe5 QbWw QbSh QbYz QE5 QbmW QbYO Qas QVS QZ QT QZl Qan QbRL Qmj QaF Qaa QfB QaG QaE QoL QQ QaH Qbu Qbc QwM Qai QJ QY QaR QN QG QaT QdB QbOw QbU8.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Theorem YhWS input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YvN start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->eval s Yar=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->YfD bs pl rows n bo arr tx log builder msg fence first s ->Yb7 s tx ->FLOOKUP(globals s)YeE=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->Yge t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint Fields Key Kpl PL Layout((Res&Pack) &Clear&Capacity).
destruct(Y0g start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(proj1(proj1 X))as(E&R&_).
destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
assert(Cut:lower<=clock sys).
{ destruct(evaluate(main,sys))as[o fin]eqn:R0;cbn in Time;pose proof(evaluate_clock _ _ _ _ R0);lia. }
destruct(YaK _ _ _ N)as((_&Gap&_) &_).
assert(FloorT:forall tab,Yl s tx 64=Word tab ->w2n log+YP<=w2n tab).
{ intros tab Slot;pose proof(Fields(Build_record_table 64 52 56 8)tab ltac:(cbn;auto 10)Slot);lia. }
destruct(YN6 s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(Pack ev E))as(items&Rows&Apart).
destruct(YgPi input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first lower first(n2w 0)address lo items D M Base Root Site Cut U P After Fr Gap Lo(proj1(proj1 X))FloorT Rows Fetch Call)as(RowsT&_&_&_&Et&_).
assert(Id:forall e,YF t e ->e=ev).
{ intros e Ae;unfold YF in Ae,Et;rewrite Et in Ae;now injection Ae. }
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1(proj1(proj2 X)))as Full.
assert(Keep:forall x,YeP s ev x ->scratchStart<=w2n x -> (exists w q,Yay s w q/\Yay t w q) /\Yfz s t bs tx msg fence first/\memory t x=memory s x).
{ intros x Own High.
destruct(YGF s root stack ev rec tail l hp N X Hp Hi x Own High)as(Cls&Hand&Unt&Rx&Cell).
assert(Skip:x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct(YAd s ev rec hp x(YfC s ev rec Full)Fr Hp Own)as[H|H];[change(w2n hp<=scratchStart)in Hi;lia|].
destruct H as[H|[->| ->]];split;intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia. }
exact(Ygvp input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb x D M Base Root Site Cut U P After Fr Gap Lo(proj1(proj1 X))Fields Key Kpl PL Layout Fetch Call(conj Cls(conj Unt(conj Rx Skip)))Hand Cell). }
pose proof(YgRk s t ev rec Fr Full(fun x A H=>proj2(proj2(Keep x A H))))as Stable.
assert(Shared:(exists w q,Yay s w q/\Yay t w q) /\Yfz s t bs tx msg fence first).
{ destruct Full as(tab&keys&nodes&ord&max&size&stride&Name&_).
assert(O:YeP s ev(ev+n2w 88)%w).
2:{ destruct(Keep _ O ltac:(rewrite Off by lia;lia))as(W&Reg&_);auto. }
- left;exists tab;split;[exact Name|now left].
}
destruct Shared as((ws&item&Prefix&Ct) &Transfer).
split;[split|split].
4:{ exact(YfzY s t ev rec E Id Capacity Fr Full(fun x A H=>proj2(proj2(Keep x A H)))). }
- intros e Ae header data cap Slot Data Size Small Heap;rewrite(Id e Ae)in Slot.
assert(Alloc:YcF t ev data(8*cap)).
{ right;exists header,cap;auto 8. }
pose proof(Stable _ _ Alloc)as Old.
assert(Owned:exists owns,Y7 s bs tx msg fence first owns/\owns data(8*cap)).
{ destruct Old as[Del|(q&c&S&D0&Z&Low&High&Eq)].
- destruct C as(owns&Rt&O);exists owns;exact(conj Rt(proj1(O ev rec(or_introl eq_refl)_ _ Del))).
- rewrite Eq;exact(proj2(Res ev E q data c S D0 Z Low High)). }
destruct Owned as(owns&Rt&Own).
destruct(Transfer owns Rt)as(more&T&Add).
split;[|exists more;exact(conj T(Add _ _ Own))].
destruct Old as[Del|(q&c&S&D0&Z&Low&High&Eq)].
+destruct C as(other&Ro&O);exact(proj2(O ev rec(or_introl eq_refl)_ _ Del)).
+exact(proj1(Res ev E q data c S D0 Z Low High)).
- intros e Ae;rewrite(Id e Ae).
refine(Y8k t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items _ _).
+exact RowsT.
+intros r I b len c z Alloc Seg;exact(Apart r I b len c z(Stable b len Alloc)Seg).
- intros e Ae(w&q&b&len&c&z&Cache&Alloc&Seg&Rest);rewrite(Id e Ae)in Alloc.
destruct(live_cache_unique t ws item w q Ct Cache)as(Ew&Eq);subst w q.
apply(Clear ev E);exists ws,item,b,len,c,z;exact(conj Prefix(conj(Stable b len Alloc)(conj Seg Rest))).
Qed.
End Qc70.
Module Qc71.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qhr QcD Qb56 QmW QbTG QbUA QbTF QbTI QE5 Qas QT Qag Qco QaF QaE QeR QQ QaH Qbc Qac Qai QJ QY QN QG Qae.
Import Qbdl Qbdk QbWv QbWw Qe5 QbOx QbSh QbRL QbZ QaG Qnc QZ QbU8.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Theorem YhWT start sys head s t lower op bs pl rows n bo arr tx log buf address msg fence first lo kb:let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YvN start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->160<=op<=164 ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yge t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros main builder M Base U P Root Path At Time AtHead Range Fetch Call After Head Layout.
assert(Ready:YgHR s bs pl rows n bo arr tx log buf address msg fence first lo).
{ destruct(classic(YgHR s bs pl rows n bo arr tx log buf address msg fence first lo))as[Yes|No];[exact Yes|].
exfalso;apply(YgLw s bs pl rows n bo arr tx log buf address msg fence first lo(proj1 Head)(proj1(proj2 Head))).
refine(YgLs start s bs pl rows n bo arr tx log buf address msg fence first lo kb Layout _ No).
intro Scr;apply No;exact(YgHS s bs pl rows n bo arr tx log buf address msg fence first lo Scr). }
destruct Head as((Res&Pack) &Clear&Capacity).
destruct Layout as(ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&Live).
pose proof Prefix as(Cache&Apart&KeyBuf&hp&old&fresh&warm&Lay&Sep).
destruct(Y0g start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(proj1(proj1(proj1 X)))as E.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Path At))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YN6 s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(Pack ev E))as(R&ReadyR&Safe).
destruct(YgHT s ev rec tail l bs pl rows n bo arr tx log buf address msg fence first lo L0 ws item kb hp old fresh warm X After Prefix Lay Gap0 Live Ready)as(L&Gap&Rows&Storage).
destruct(Ywc s ev Buf Arena(Copy ev E))as(H32&H64&Gas&Align&_).
pose proof(YgDR start s t root stack ev rec tail l op _ _ hp _ Storage M Site Range Fetch Ms N X Buf Arena(Ybx _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call)as Foot.
pose proof Foot as(St&Bs&Ts&Keep&High&top&Pt&Al&Span).
pose proof(YVB s t _ Ms Fetch(YgDM op Range)Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
pose proof Lay as(H&_&Max&BT&TF&FM&MF&FH&_).
assert(LK:forall a,Yi1 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a Hit;apply Keep;left;left.
destruct Hit as[B|[T|[Msg|(row0&b&len&I&Seg&Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists row0,b,len;split;[apply in_or_app;now right|auto]. }
pose proof X as(_&_&_&Slot).
pose proof(Ygc8 start s t root stack ev rec tail l op _ _ bs tx msg fence first hp C H Max(Res ev E)M Site Range Fetch Ms N X Buf Arena(Ybx _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call)as Origin.
pose proof(Ysg s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Lay Pt Al Span Bs Ts Dom Byte LK)as Post.
pose proof(Y3x s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Lay Pt Al Span Bs Ts Dom Byte LK)as Saved.
assert(Unique:forall e,YF t e ->e=ev).
{ intros e A;assert(B:YF t ev)by exact(proj1(proj1(proj1(proj1 Origin))));unfold YF in A,B;rewrite B in A;now injection A. }
assert(Big:Yl s l 16<>panSem.Word(n2w 1)).
{ destruct Storage as(d&n0&c&_&_& (Data&_) &_).
exact(Capacity ev E l d Slot Data). }
split.
- split.
+intros e A;rewrite(Unique e A).
exact(YgcA s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm ev rec l Lay Post Saved Slot(Res ev E)Origin Big).
+intros e A;rewrite(Unique e A).
destruct(Yfzu s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L R Rows ReadyR)as(Q&Common&Sub).
apply(Y8k t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo Q).
*apply(YgDe s t ev rec bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo hp old fresh warm Q Common Lay After Dom Byte J).
refine(conj St(conj Bs(conj Ts(conj _(proj2(proj2(proj2(proj2 Foot)))))))).
intros a Hit;apply Keep;left.
destruct Hit as[[B|[T|[Msg|(r&b&len&I&Seg&Cell)]]]|D];[left;now left|left;right;now left|left;right;right;now left| |now right].
left;right;right;right;exists r,b,len;split;[|auto].
apply in_or_app;apply in_app_or in I as[I|I];[left;exact(proj1(Sub r I))|now right].
*intros r I;refine(YgcC s t ev rec l hp r Slot Origin _(Safe r(proj2(Sub r I)))).
destruct Common as(prior& (rn&_&_&_&_&_&_&Ext&_) &_).
intros c k;exact(YSc s hp r c k(proj1(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl I))))).
- split.
2:{ intros e A v d S D Tiny;rewrite(Unique e A)in S.
destruct Origin as((_&_&_&Name) &_&stop&_&O).
rewrite Name in S;injection S as<-.
destruct(O d 1 D Tiny ltac:(change(dimword 64)with 18446744073709551616;lia))as[(_&Old)|(_&_&Size&_)];[contradiction|lia]. }
intros e A;rewrite(Unique e A).
assert(Ct:Yay t ws item).
{ pose proof Cache as(h&H0&_&_&Low&C0).
unfold Yn in H,H0;rewrite H in H0;injection H0 as<-.
exists top;split;[exact Pt|split;[exact Al|split;[exact(proj2 Span)|split;[exact Low|]]]].
refine(Yjd s t hp top ws item C0(proj1 Span)_ Dom Byte _).
- exact(Yao _ _(proj1 ws_pointer_after_init) (Yz,s)(proj1 Ms)eq_refl _ _ Call).
- intros base len a W Fit;apply Keep;right;right;exists base,len;auto. }
intros(w&q&b&len&c&k&Cq&Alloc&Seg&Low&Above&Bad).
destruct(live_cache_unique t ws item w q Ct Cq)as(-> & ->).
destruct(YgcB s t ev rec l hp Slot Origin b len Alloc)as[Prev|Fresh].
+apply(Clear ev E);exists ws,item,b,len,c,k;auto 8.
+destruct Cache as(h&H0&_&_&Ws&C0).
unfold Yn in H,H0;rewrite H in H0;injection H0 as<-.
destruct(Yl7 s hp ws item Ws C0 c k(or_intror Seg))as(_&_&End).
apply Bad;right;lia.
Qed.
End Qc71.
Module Qc72.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr BBCopy Qlu QbkT QmW QbOw QbZ9 QbWw QbSh QbYz QA1 QzF QbOx Qov Qbaq Qbhe Qbar QbUI QbOK QE5 Qas QT QZl Qan QzU QbRL Qmj QaF QaG QaE Qf8 QoL QyM QQ QaH QwM Qai QJ QY QaR QN QG Qaz QdZ.
Import QbU8.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Theorem YhWU input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 HostMemory=>Yks x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YvN start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->YfD bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybe start pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n(YE bs)+64<=w2n log ->YOT start pl ->eval s Yar=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->G s ->FLOOKUP(globals s)YeE=Some(ValWord kb) ->w2n kb+32<=w2n pl ->Yfys s bs tx pl ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yge t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start G builder Live main M Base U P Sys Path At Time AtHead(Ix& (child&r&a&b&Fr&Lo&Gap&St&L) &_)Sponge Nib PL B After O BA Low KeyGap Early Fetch Call Before Key Kpl Target((Res&Pack) &Clear&Capacity)Layout.
pose proof Layout as(ws&cache&initial&Work&PW&Placed&Loc&Prefix&Sep0&Rows0).
destruct(Y0g start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Sys Path At Time AtHead)as(Arena&Ready&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
destruct(Ywc s ev Buf Arena(Ready ev E))as(H32&_&_&Al&_).
destruct(Target ev E)as(cm&target&PC&Fit&Ptr&Cell&Where).
assert(K:Yet s bs tx target).
{ destruct Where as[LowT|Known];[exact(Yddw s bs pl rows n bo arr tx log _ msg fence first target(proj1 Ix)LowT)|exact Known]. }
pose proof(proj2(Ygo s bs tx target(proj2(proj2(proj1 Ix)))K))as Account.
destruct(YN6 s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(Pack ev E))as(L0&Live0&Safe).
destruct(Yfzu s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial L0 Rows0 Live0)as(items&Rows&Both).
assert(Sep:Yhz bs pl bo tx log msg fence items cache).
{ intros base len c width J Seg;apply(Sep0 base len c width);[|exact Seg].
destruct J as[J|[J|[J|[J|[J|[J|[J|(row&Hit&S)]]]]]]];try tauto.
do 7 right;exists row;exact(conj(proj1(Both row Hit))S). }
pose proof(YgmJ input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b ws kb cache items cm target D M Base Sys(reached_trans _ _ _ _ _ _ Path At)Time U P Sponge Nib(or_introl Early)PL KeyGap After O BA Low Fr Gap(conj(proj1 X)(ex_intro _ _(conj H32 Al)))L Key ltac:(right;split;[exact Fit|right;lia])Ptr Cell Account Work Prefix Sep Loc Rows Before Fetch Call)as KeptRegions.
assert(Transfer:Yfz s t bs tx msg fence first).
{ intros X0 R0;exists X0;split;[exact(KeptRegions X0 R0)|auto]. }
destruct(YgHd input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b ws kb cache items cm target D M Base Sys(reached_trans _ _ _ _ _ _ Path At) (ex_intro _ driver Path)Time U P Sponge Nib Early PL KeyGap After O BA Low Fr Gap(conj(proj1 X)(ex_intro _ _(conj H32 Al)))L Key Fit ltac:(right;lia)Ptr Cell Account Work PW Placed Loc Prefix Sep Rows Before Fetch Call)as(RowsT&Pt&next&Ct&GapT&LocT&Carry).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&_).
pose proof(layout_head_cache start s bs pl rows n bo arr tx log buf address msg fence first lo kb Key Layout)as CacheHead.
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
destruct(YgEh input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower D M Base Sys Site Fr Gap(conj(proj1 X)(ex_intro _ _(conj H32 Al)))L Time U P CacheHead Fetch Call)as((((Et&_) &_) &_) &_).
assert(Id:forall e,YF t e ->e=ev).
{ intros e Ae;unfold YF in Ae,Et;rewrite Et in Ae;now injection Ae. }
pose proof(proj1(proj1(proj2 X)))as Full.
assert(Keep:forall x,YeP s ev x ->scratchStart<=w2n x ->memory t x=memory s x).
{ intros x Own High.
destruct(YGF s root stack ev rec tail l hp N X Hp Hi x Own High)as(Cls&Hand&Unt&Rx&Watch).
exact(YgUx input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower x D M Base Sys Site Fr Gap(conj(proj1 X)(ex_intro _ _(conj H32 Al)))L Time U P CacheHead Fetch Call Cls Rx Hand Watch). }
pose proof(YgRk s t ev rec Fr Full Keep)as Stable.
split;[split|split].
4:{ exact(YfzY s t ev rec E Id Capacity Fr Full Keep). }
- intros e Ae header data cap Slot Data Size Small Heap;rewrite(Id e Ae)in Slot.
assert(Alloc:YcF t ev data(8*cap)).
{ right;exists header,cap;auto 8. }
pose proof(Stable _ _ Alloc)as Old.
assert(Owned:exists owns,Y7 s bs tx msg fence first owns/\owns data(8*cap)).
{ destruct Old as[Del|(q&c&S&D0&Z&SmallC&High&Eq)].
- destruct C as(owns&Rt&DelOwned);exists owns;exact(conj Rt(proj1(DelOwned ev rec(or_introl eq_refl)_ _ Del))).
- rewrite Eq;exact(proj2(Res ev E q data c S D0 Z SmallC High)). }
destruct Owned as(owns&Rt&Own).
destruct(Transfer owns Rt)as(more&T&Add).
split;[|exists more;exact(conj T(Add _ _ Own))].
destruct Old as[Del|(q&c&S&D0&Z&SmallC&High&Eq)].
+destruct C as(other&Ro&DelOwned);exact(proj2(DelOwned ev rec(or_introl eq_refl)_ _ Del)).
+exact(proj1(Res ev E q data c S D0 Z SmallC High)).
- intros e Ae;rewrite(Id e Ae).
refine(Y8k t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items _ _).
+exact RowsT.
+intros r I region len c z Alloc Seg;exact(Safe r(proj2(Both r I))region len c z(Stable region len Alloc)Seg).
- intros e Ae;rewrite(Id e Ae).
exact(Ygri s t bs pl tx msg fence first ev rec tail hp ws cache next Hp C(Res ev E) (proj1 Prefix)Loc(Clear ev E) (Carry hp Hp) (proj1 Ct)Stable).
Qed.
End Qc72.
Module Qc73.
Import Qc1 Qd4 QbA0.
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
Import QD4 Qju Qhe QbUu QyT QA1 QbZ Qup QbOf QbUv QbUw QbV6 QbV2 QbV3 QFa QbOK QbhZ Qh0 Qas QZ QT QU Qan Qvo Qap QaE QdJ QQ Qba QtJ QbA4 Qac Qai Qaq QJ QbR Qec Qab QY QN SiteTracker QG Qaz Qbz QdZ Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).
Theorem YhWV input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbN s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybe start pl ->Ya1 start ws ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yfv h bs target ->YbV h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhz bs pl bo tx log msg fence items cache ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->w2n pl+64<=w2n ws ->Ycm h ws bs ->YlC pl bs msg cache -> (w2n target+20<=w2n bs \/ (w2n Yy<=w2n target/\ w2n target+20<=dimword 64)) ->G h ->R h ->lreach(Yh guestFn_op_sstore)h site x ->YJ site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->Yb0 x bs tx ->Ycb x t bs tx msg fence first.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib PW Placed Loc Position Gh Rh At Here En Run Time Ix.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(YOl h x site args At Here)as(-> &u&op&ol&ort&value&z&Visit&Called&Enter&Read&Resume).
assert(Close:Yj x=Yj z)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock t<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock z)by(rewrite Resume;reflexivity);lia. }
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
pose proof(YCX pl bs msg cache ltac:(lia)ltac:(lia)Loc)as InputGap.
destruct(YgIx input ctxt s0 k lower sys head h u z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target Yqv read_args op ol ort value D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh Visit Called Enter Read Tz)as((Gz&Rz) &_).
destruct(YgIt head h u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b Yqv read_args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache Visit Called)as(Slab&Gu&Ru&Cu&Keys&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(YgIu h u ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell Visit)as Tu.
destruct(YPc u target read_args op ol ort(Ydb _ _ _ _(proj1 M)Visit)Tu Called Enter)as(-> &Addr).
set(e:=set_locals ol(dec_clock u))in*.
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ Visit)Called Enter)as Original.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(Yhg h e ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed(fun a L H=>Slab a ltac:(lia)H))as Pe.
destruct(YgHJ input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target value ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Original)U P Sponge Nib Work Addr Order PL Gap After O BA Low(Yi7 u e bs target eq_refl(Keys target Key)) (YcV u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Sep K88 ltac:(lia)PW Pe Loc(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu) (Yc2 u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)Read Tz)as(Pz&next&Cz&GapZ&LocZ&_).
pose proof Rz as(_& (_&_&_&_&_&RMz&_) &_).
pose proof(YgIb z bs pl rows n bo arr tx log builder msg fence first target RMz(proj2(Yek x z bs tx(eq_sym Close)Ix))Position)as Kz.
assert(Tx:Ya x(strlit "target")target)by(rewrite Resume;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tu).
destruct(YgIj x target args p ls rt(Ydb _ _ _ _(proj1 M)At)Tx Here En)as(-> &Ax).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ At)Here En)as Body.
apply(Yfr x c t bs tx msg fence first(Ya0 x c bs tx msg fence first eq_refl)).
exact(YgmE input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws next kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Ax(All _ _ At)Order PL Gap After O BA Low(Yi7 z c bs target Close Kz) (YcV z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)GapZ(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz) (Yc2 z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)Run Time).
Qed.
End Qc73.
Module Qc74.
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
Import QD4 Qju QbiD QA1 QbZ Qup QbV2 QbV3 QFa QbOK Qh0 Qas QZ QT Qan Qvo Qap QaE QdJ QQ Qba QtJ QbA4 Qac Qai Qaq QJ QbR QY QN SiteTracker QG Qaz Qbz QdZ Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YhWW input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbN s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybe start pl ->Ya1 start ws ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yfv h bs target ->YbV h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhz bs pl bo tx log msg fence items cache ->G h ->R h ->lreach(Yh guestFn_op_sstore)h site x ->YJ site(strlit "get_storage_original")args ->QJ.entry_call x(strlit "get_storage_original")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->Ycb x t bs tx msg fence first.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(YgIt head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache At Here)as(_&Gx&Rx&Cx&Keys&Shape).
subst site.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(YgIu h x ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell At)as T.
destruct(YPc x target args p ls rt(Ydb _ _ _ _(proj1 M)At)T Here En)as(-> &Addr).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ At)Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
apply(Yfr x c t bs tx msg fence first(Ya0 x c bs tx msg fence first eq_refl)).
exact(Ygnw input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low(Yi7 x c bs target eq_refl(Keys target Key)) (YcV x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx) (Yc2 x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run Time).
Qed.
End Qc74.
Module Qc75.
Import Qat Qb9z Qc1 Qd4.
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
Import QbVK QbhV QD4 Qju QbNn QbOg Qhe QMm QyT QA1 QbZ Qup QbVb QbiB QbOB QbOf QbUv Qc73 QbUw QbUy QbVJ QbUz QbV6 Qc74 QbVF QbV2 QbVf QbVh QFa QbOK QbOH Qbhb QbVk Qh0 QaXC Qas QZ QT Qx5 Qcu QwW Qan Qvo Qap QgJ QaE QaV Qzp QdJ QQ Qba QtJ Qac Qai QJ QbR Qec Qab QY Qnc QaR QN Qat SiteTracker QG Qaz Qbz QdZ Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).
Theorem YhWX input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior address lo items ev kb a b ws cache cm target r X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s L=>YbN s bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo L in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->Ya1 start ws ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yfv h bs target ->YbV h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhz bs pl bo tx log msg fence items cache ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->Yau(YLF pl)cache ->w2n target+20<=w2n bs ->w2n log+YP<=w2n bo ->w2n log+YP<=floor ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->w2n pl+64<=w2n ws ->Ycm h ws bs ->YlC pl bs msg cache ->G h ->R h items ->Yb0 h bs tx ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->Y7 h bs tx msg fence first X ->(forall q,List.In q items ->Yau X q) ->G t/\Y7 t bs tx msg fence first X/\exists L,R t L/\(forall q,List.In q L ->Yau X q).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib InputGap Target LB LF Older Above Packet PW Ph Loc Gh Rh Ih Run Good Time RH Away0.
assert(Position:w2n target+20<=w2n bs \/ (w2n Yy<=w2n target/\ w2n target+20<=dimword 64))by now left.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Forest:exists beg last,88<=beg/\YsU h ws bs beg last).
{ pose proof(proj1 Links)as(hp&_&_&_&Hp&_&Limit&BT&TF&FM&MF&FH&Bs&_).
pose proof(proj1 Cache)as(_&_&_&_&_&W&_).
destruct Ph as(beg&last&Min&tab&bound&kinds&live&child&_&_&_&Graph).
exists beg,last;split;[exact Min|].
refine(Yfyk h h ws bs beg last bound kinds live child Graph Bs _ W(fun _ _=>eq_refl)).
exists hp;split;[exact Hp|lia]. }
set(RO:=fun u:state 64 HostMemory.HostMemory=>Y7 u bs tx msg fence first X).
set(Inv:=fun u=>G u/\RO u/\exists L,R u L/\(forall q,List.In q L ->Yau X q)).
refine(YgJD h t ev Inv r lower M Ev Fr _ _(conj Gh(conj RH(ex_intro _ items(conj Rh Away0))))Run Good Time).
- intros x y Mx Op(Gx&RX&L&Rx&Ax).
split;[exact(YQs head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)|].
split;[|exists L;exact(conj(YzW x y bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo L Before After Op Rx)Ax)].
destruct Op as(Gl&Dm&B&W).
refine(Yji x y bs tx msg fence first X RX Dm B _ W);intros;now rewrite Gl.
- intros site f args x p ls rt v z In At Here(Gx&RX&L&Rx&Ax)En Body Bound.
assert(Keep:(G z/\ R z items) /\(Yb0 x bs tx ->Yb0 z bs tx) ->Ycb x z bs tx msg fence first ->Inv z)by(intros((A&B) &_)Cz;exact(conj A(conj(Cz X RX)(ex_intro _ items(conj B Away0))))).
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
destruct(Yfx4 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z prior(n2w 0)address lo L kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte)as(Gz&Rz&_&CacheZ).
- destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(Yul ev ptr Fr Bad);lia.
- split;[exact Gz|split;[|exists L;exact(conj Rz Ax)]].
pose proof Rx as(_& (_&_&_&_&_&RM&_) &_).
refine(YKm x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 ltac:(lia)Order Gl Dom Byte _ X RX).
intros ptr H Buf Block;destruct Eff as[S|[W|W]];[apply S;intro Bad;pose proof(Yul ev ptr Fr Bad);lia|exact(W ptr Buf)|exact(W ptr Block)]. }
+destruct(proj2(YgIs head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior(n2w 0)address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache)x site args p ls rt v z At Here En Body)as(Post&Iwarm&c&d&_& (fl&Car) &ML).
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Mx.
pose proof(eq_trans(proj2(Yo2 _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YBu At))Ev)as Ex.
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yxg)as ->.
set(e:=set_locals ls(dec_clock x))in*.
destruct(YfxJ head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ev fl c d prior(n2w 0)address lo L v Mx Fr Ex(All site x At) (Yi5 x e fl ev c d eq_refl Car)ML Order PL Gap After O BA Low(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx) (Yc2 x e bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo L Before After eq_refl Rx)Body)as(Wz&Gz&Rz&_&Cz).
split;[exact Gz|split;[|exists L;exact(conj Rz Ax)]].
exact(YgmG head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ev fl c d prior(n2w 0)address lo L v ltac:(lia)Mx Fr Ex(All site x At) (Yi5 x e fl ev c d eq_refl Car)ML Order PL Gap After O BA Low(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx) (Yc2 x e bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo L Before After eq_refl Rx)Body X(Ya0 x e bs tx msg fence first eq_refl X RX)).
+apply Keep.
*exact(YgIx input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh At Here En Body Bound).
*exact(YhWW input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep Gh Rh At Here En Body Bound).
+assert(Ix:Yb0 x bs tx).
{ destruct(YOl h x site args At Here)as(_&u&op&ol&ort&value&end0&Visit&Called&Enter&Read&Resume).
assert(Close:Yj x=Yj end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Body)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(YgJE head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior(n2w 0)address lo items ev kb a b ws cache Yqv u read_args M Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Cache Gh Rh Ih Visit Called)as(_&_&Iu).
apply(Yek end0 x bs tx Close).
exact(proj2(YgIx input ctxt s0 k lower sys head h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior(n2w 0)address lo items ev kb a b ws cache cm target Yqv read_args op ol ort value D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh Visit Called Enter Read Tz)Iu). }
apply Keep.
2:{ exact(YhWV input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib PW Ph Loc Position Gh Rh At Here En Body Bound Ix). }
destruct(YgJ7 input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Position ltac:(lia)Forest Gh Rh At Here En Body Bound)as(Post&CurIx&_);exact(conj Post CurIx).
+pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
destruct(YgJk h x ev cm target kb site args p ls rt M Fr Ev Kb Fit Top Away Ptr Cell At Here En)as(-> &Addr&KeyArg).
set(y:=set_locals ls(dec_clock x))in*.
destruct(YgJq input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior(n2w 0)address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib InputGap Position PW Ph Loc Gh Rh Ih Run Time At Here)as(_&R0&Ix&P0&q&C0&S0&Loc0).
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ At)Here En)as Site.
pose proof(Yc2 x y bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo items Before After eq_refl R0)as Ry.
destruct(YgJa input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v ws q D Map Sys(reached_trans _ _ _ _ _ _ Hit Site)U P(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx) (YCQ y bs pl rows n bo arr tx prior log(n2w 0)kb address builder msg fence first lo items ltac:(lia)Ry)PL Before After LB BA LF Sponge Nib OriginHead(Yek x y bs tx eq_refl Ix)Target Addr KeyArg Work(Ypg x y ws bs eq_refl P0) (YcV x y ws q kb bs pl rows n bo arr tx log builder msg fence first eq_refl C0)S0 Kpl Older Above Packet Body Bound)as(Gz&_).
destruct(Ygnt input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v X D Map Sys(reached_trans _ _ _ _ _ _ Hit Site)U P(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx) (YCQ y bs pl rows n bo arr tx prior log(n2w 0)kb address builder msg fence first lo items ltac:(lia)Ry)PL Before After LB BA LF Sponge Nib OriginHead(Yek x y bs tx eq_refl Ix)Target Addr KeyArg(Ya0 x y bs tx msg fence first eq_refl X RX)Away0 Kpl Older Above Packet Body Bound)as(RZ&next&Wz&SepZ).
split;[exact Gz|split;[exact RZ|exists next;split;[|exact SepZ]]].
refine(YCQ z bs pl rows n bo arr tx prior log kb(n2w 0)address builder msg fence first lo next _ Wz).
change(w2n(n2w 0:word 64))with 0;lia.
Qed.
End Qc75.
Module Qc76.
Import QbA0 QnM.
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
Import QD4 Qju QbOg Qhe QbUJ Qzk QbNm QyT QbUN QA1 QzF QbZ Qup QbNd QbUl QbOf QbUm Qc75 QbUt QbVF QbV2 QbVf QbUf QbVo QbV3 QbOO QbVh QFa QbOK QbVp QbUO Qh0 QaXC Qas QZ QT Qag QZl QeY QRA QazB QazA Qan Qvo QaF Qap Qzs QaE Qaxd QdJ QQ Qx7 QbA4 Qac Qai Qct Qaf Qc4 QJ QaU QbR Qec Qab Qaj QY Qaxc QaR QN Qat SiteTracker Qdu QG Qaz Qbz Qae QdZ Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem YhWY input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target X items ws cache:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybe start pl ->(exists p,reached main sys p head) ->YOT start pl ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->Yb0 s bs tx ->YH ev ->w2n rec+104<=w2n ev ->Yiq s ev rec ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals s)YeE=Some(ValWord kb) ->w2n pl<=w2n cm ->w2n cm+40<=scratchStart ->Yl s ev 112=Word cm ->Yl s cm 32=Word target ->w2n target+20<=w2n bs ->Ya1 start ws ->w2n pl+64<=w2n ws ->Ycm s ws bs ->YlC pl bs msg cache ->YbV s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhz bs pl bo tx log msg fence items cache ->YbN s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->G s ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->Y7 s bs tx msg fence first X ->(forall q,List.In q items ->Yau X q) ->Ya9 t ev rec/\Y7 t bs tx msg fence first X/\ exists L,YbN t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L/\ (forall q,List.In q L ->Yau X q).
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib HeadPath Early PL KeyGap After O BA LowFloor Older Above Packet Reads Fr Gap Live R K0 PC Room Ptr Cell Position Work PW Placed Loc Prefix Sep Rows Gs Fetch Run RX Away0.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&Hp&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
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
rewrite K0 in Key;injection Key as<-.
rename K0 into Key.
destruct HeadPath as(phead&AtHead).
pose proof(YjX input ctxt s0 k sys phead head D Sys AtHead)as OriginHead.
assert(KeyHead:FLOOKUP(globals head)YeE=Some(ValWord kb)).
{ rewrite(proj2(Yaf _ _ Stable _ _ _ _(YN _ _(proj1 M)_ _ Sys)Keep AtHead));exact Ksys. }
pose proof(YCX pl bs msg cache ltac:(change(2701132496<=w2n pl)in Sponge;lia)ltac:(lia)Loc)as InputGap.
pose proof(Early kb Init)as Kpl.
assert(Away:w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32)by(right;lia).
assert(Below:w2n pl<=w2n ws)by lia.
assert(Forest0:exists beg last,88<=beg/\YsU s ws bs beg last).
{ pose proof(proj1 Prefix)as(_&_&_&_&_&W&_).
destruct Placed as(beg&last&Min&tab&bound&kinds&live&child&_&_&_&Graph).
exists beg,last;split;[exact Min|].
refine(Yfyk s s ws bs beg last bound kinds live child Graph Bs _ W(fun _ _=>eq_refl)).
exists hp;split;[exact Hp|lia]. }
destruct Forest0 as(beg&last&Lbeg&Forest).
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Post:=fun items=>Y7 t bs tx msg fence first X/\(forall q,List.In q items ->Yau X q)).
set(Q:=fun items(x:state 64 HostMemory.HostMemory)=>memaddrs t=memaddrs x ->be t=be x -> (forall name,List.In name Ynv ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) -> (forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->Post items).
assert(KeepQ:forall items x y,YW3 x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q items x ->Q items y).
{ intros L0 x y Frame W H Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];destruct Frame as[Eq|(_&D' &B' &K' &_)];try assumption.
- exact(f_equal(@memaddrs 64 _)Eq).
- exact(f_equal(@be 64 _)Eq).
- now rewrite(f_equal(@globals 64 _)Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:(exists L,YbN t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L/\Q L t) /\Ya9 t ev rec).
2:{ destruct Result as((L&Rt&Qt) &St).
destruct(Qt eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))as(RtX&AtL).
exact(conj St(conj RtX(ex_intro _ L(conj Rt AtL)))). }
refine(YgIN Q KeepQ main sys s t ev rec bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo Path Fetch Ms Fr Gap(YcS s ev rec(proj1 Live))Before After _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yh guestFn_op_sstore)h)in Body.
change(evaluate(Yh guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal(@Yx _)Eq:Yx h=Yx s)as Data.
pose proof(Ynt s h bs pl rows n bo arr tx log builder msg fence first ev a b Data(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(YrJ s h ev rec Data Live)as Stack.
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Gh.
pose proof(Yc2 s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(YcV s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)YeE=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Key).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yh guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Body))as End;rewrite Eval in End.
unfold Yl in Ptr,Cell;rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
assert(Fh:YsU h ws bs beg last).
{ change(YsU(Yj h)ws bs beg last);rewrite Eq;exact Forest. }
pose proof(proj2(YgHe h bs pl rows n bo arr tx log builder msg fence first target(proj1 Ready) (proj2(proj1(proj2 Gh))) (Yek s h bs tx Eq Reads)Position))as BK.
destruct(YhWX input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first address lo items ev kb a b ws cache cm target r X D M Sys Body U P Sponge Nib OriginHead Work Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Y8 _ _ _ _ L))Room Away Ptr Cell BK Ch Sep OriginHead InputGap Position O LowFloor Older Above Packet PW(Ypg s h ws bs Eq Placed)Loc Gh Rh(Yek s h bs tx Eq Reads)Eval Good End(Ya0 s h bs tx msg fence first Eq X RX)Away0)as(Gy&RY&L0&Ry&Ay).
split.
{ exists L0;split;[exact Ry|].
intros Dm Byte Keys Words;split;[|exact Ay].
pose proof RY as(top&_&_&_&H&A&Lim&_).
refine(YuI y t bs tx msg fence first X top top RY _).
constructor;[exact H|unfold Yn;rewrite Keys by(cbn;tauto);exact H|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dm|exact Byte|].
intros addr Bound;apply Words;exact(N.le_trans _ _ _ Bound Lim). }
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Top;lia).
assert(RoomSk:w2n(YE bs)+52<=scratchStart)by(change(w2n Yy)with scratchStart in Top;lia).
refine(YgJx h y ev rec r lower kb bs Mh Fr Kh Fit RoomSk(fun q u L=>Sk q u(Y8 _ _ _ _ L))_(proj1(proj1 Stack))Eval Good End).
intros site f args x p ls rt v z[<-|[<-|[<-|[<-|[]]]]]At Here Px En Call Bound.
- destruct(proj2(YgIs head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl(Sk _ _(reached_root _ _))Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Y8 _ _ _ _ L))Gh Rh Ch)x site args p ls rt v z At Here En Call)as(_&_&c&d&Tables).
exact(YfxY x z bs pl rows n bo arr tx log builder msg fence first ev rec c d args p ls rt v(path_mapped _ _ _ _ Mh(Y8 _ _ _ _ At))Fr Px Tables(Sk _ _(Y8 _ _ _ _ At))Order En Call).
- destruct(YgIt head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b site args ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl(Sk _ _(reached_root _ _))Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Y8 _ _ _ _ L))Gh Rh Ch At Here)as(_&Gx&_&Cx&Keys&Shape).
subst site.
pose proof(YgIu h x ev cm target kb Mh Fr(proj1(proj1(proj1 Stack)))Kh Fit Room Away Ptr Cell At)as T.
destruct(YPc x target args p ls rt(Ydb _ _ _ _(proj1 Mh)At)T Here En)as(-> &Addr).
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ At)Here En)as Visit.
pose proof(proj2(YgHe h bs pl rows n bo arr tx log builder msg fence first target(proj1 Ready) (proj2(proj1(proj2 Gh))) (Yek s h bs tx Eq Reads)Position))as BlockKey.
set(c:=set_locals ls(dec_clock x))in*.
exact(YgHm input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb ev rec D M Base Sys(reached_trans _ _ _ _ _ _ Body Visit)U P Work Bs0 ltac:(lia)Fr(YrO x c ev rec eq_refl Px) (Yk5 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)) (YcV x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) (Yi7 x c bs target eq_refl(Keys target BlockKey))Addr Call Bound).
- pose proof(proj2(YgHe h bs pl rows n bo arr tx log builder msg fence first target(proj1 Ready) (proj2(proj1(proj2 Gh))) (Yek s h bs tx Eq Reads)Position))as BlockKey.
destruct(YgJ7 input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Y8 _ _ _ _ L))Room Away Ptr Cell BlockKey Ch Sep OriginHead KeyHead InputGap(or_introl Position)Below(ex_intro _ beg(ex_intro _ last(conj Lbeg Fh)))Gh Rh At Here En Call Bound)as(_&_&Stay).
exact(Stay rec Base Bs0 Px).
- pose proof(proj2(YgHe h bs pl rows n bo arr tx log builder msg fence first target(proj1 Ready) (proj2(proj1(proj2 Gh))) (Yek s h bs tx Eq Reads)Position))as BlockKey.
destruct(YgJy input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target r site x args D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Y8 _ _ _ _ L))Room Away Ptr Cell BlockKey Ch Sep OriginHead InputGap(or_introl Position)Below(ex_intro _ beg(ex_intro _ last(conj Lbeg Fh)))Gh Rh(Yek s h bs tx Eq Reads)Eval End At Here)as(Gx&Rx&Ix).
destruct(YgJk h x ev cm target kb site args p ls rt Mh Fr(proj1(proj1(proj1 Stack)))Kh Fit Room Away Ptr Cell At Here En)as(-> &Addr&KeyArg).
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ At)Here En)as Visit.
set(c:=set_locals ls(dec_clock x))in*.
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)as Gc.
pose proof(Yc2 x c bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After eq_refl Rx)as Rc.
destruct(YgHe c bs pl rows n bo arr tx log builder msg fence first target(Yk5 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc) (proj2(proj1(proj2 Gc))) (Yek x c bs tx eq_refl Ix)Position)as(Phase&Block).
destruct(YgIa input ctxt s0 k lower sys head c z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v D M Sys(reached_trans _ _ _ _ _ _ Body Visit)U P Gc(YCQ c bs pl rows n bo arr tx first log(n2w 0)kb address builder msg fence first lo items ltac:(lia)Rc)PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Phase Block Addr KeyArg Call Bound)as(mid&lastWrite&WidthQuery&KeepQuery&Mm&Gm&Rm&Target&KeyM&Outer&Tail&Exit).
destruct(YgIF head mid lastWrite bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v Mm Gm Rm Before After Target KeyM Outer Tail)as(en&fin&hp0&outer&registry&count&WidthLookup&Frame&Me&Ge&Re&A&K&T&Selected&Update&Finish).
apply(YrO fin z ev rec(eq_trans Exit Finish)).
exact(YgIM en fin bs pl rows n bo arr tx log buf msg fence first first kb address lo items hp0 outer registry count target v ev rec Me Re Selected After ltac:(lia)A K T(WidthLookup(WidthQuery(YgHn x args ls rt(Ydb _ _ _ _(proj1 Mh)At)En)))Fr(YrO mid en ev rec Frame(KeepQuery ev rec Fr(YrO x c ev rec eq_refl Px)))Update).
Qed.
End Qc76.
Module Qc77.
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
Import QaD QaB QbaS QbaU QbUU QbUk QbUj QbUf QbUO QeA Qas Qag QU QPU QQ9 Qvo Qap Qa6 QaE QQ QbC QaJ QN Qat QH6 QHq Qae QcU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import panProps.
Import Parameters.
Theorem YhWZ {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first prior kb address lo items hp outer registry count target ret:let builder:=BuilderKeyBuffer buf in mapped s ->YbN s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->YHr s tx prior log kb address lo items hp outer registry count ->w2n log+YP<=w2n tx ->w2n target<=w2n log ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->YHa s ->evaluate(YrQ,s)=(Some(panSem.Return ret),t) ->forall watch,scratchStart<=w2n watch ->memory t watch=memory s watch.
Proof.
intros builder M(prev& (rn&_&_&_&_& (top&old&fresh&warm&Lay) &Owners&Ext&_) &_) (Count&_&Id&Live&Targets&Ptr&Keys&Inner&PF&Cover&Choice)After Low Addr K Table Four Run watch High.
subst address.
pose proof Live as(_&Slot&Base&Al&H&Fit&J&Cap& (Ro&_&Each&_) &_).
pose proof Lay as(P&_).
unfold Yn in H,P;rewrite H in P;injection P as<-.
destruct(Ext hp old fresh warm Lay)as(Gr&Ne).
set(owns:=YS bs pl rows n bo arr tx log builder fence first).
set(active:=(old++fresh)++warm)in*.
assert(Log:owns log YP)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof Lay as(_&_&_&_&TxEnd&FM&MF&FH&_).
assert(Room:w2n log+YP<=w2n hp)by lia.
destruct Choice as[Miss|(r&I&W&Pair)].
- destruct(YeXi s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO&Apart).
pose proof(YgIK s tx hp log kb outer registry target Live Low)as Q.
set(rest:=YTp outer active).
assert(Group:Ydn s hp owns(outer::(items++rest))).
{ apply(YxY s hp owns(items++active));[|exact Gr].
intros q[<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(YrZ _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->Yo outer<>Yo q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(YrZ _ _ _)I0)))]. }
destruct(YaG YCp _ s t ret eq_refl Run)as(u&Sel&Tail).
unfold YCp in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Miss in Sel;change(evaluate(Yq6,s)=(None,u))in Sel.
destruct(YgHx s u hp log outer target owns(items++rest)M H Base Al Fit J Cap Ro Q Table Addr Group Diff Bounds Log Sel)as(h&row&src&PtrU&A&Grow&Id&Width&New&Size&Ready&Empty&Name&Loc&Gu&Nu&Keep&Rest).
assert(Stable:forall k,Y90 k ->keeps_key k YdE Yq6=true ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k(_&Closed)Checked;exact(Yao _ _ Closed(_,s)(proj1 M)Checked _ _ Sel). }
destruct journal_globals_fixed as(Jf&Cf).
rewrite<-(YgUN s u tx hp log kb outer registry target M Live Room Table Addr Sel watch High).
refine(YgUM u t h log src kb ret(YI _ _ _ _ Sel M)PtrU(proj2 Grow)Ready ltac:(rewrite New;lia)ltac:(lia)_ ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf eq_refl);exact Cap)Name ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Tail watch High).
intros value Read;eapply Four;rewrite Loc in Read by discriminate;exact Read.
- destruct(Each r I)as(Tr&Earlier&Far&_).
destruct(YaG YCp _ s t ret eq_refl Run)as(u&Sel&Tail).
unfold YCp in Sel;rewrite evaluate_eqn in Sel;cbn[YFV evaluate_body eval]in Sel;rewrite Pair in Sel.
change(evaluate(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m"))),s)=(None,u))in Sel.
destruct(Yc5 _ _ _ _ Sel)as(value&E& ->);cbn[eval]in E;rewrite Pair in E.
change(Some(ValWord(Yo r))=Some value)in E;injection E as<-.
set(u:=set_var(strlit "inner")(ValWord(Yo r))s)in*.
assert(T:Ya u(strlit "inner")(Yo r))by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ku:Ya u(strlit "key")kb)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
refine(YgUM u t hp log r kb ret M H Fit(YiZ s u hp r eq_refl Tr)Far Room _ J Cap T Ku Tail watch High).
intros val Read;eapply Four;unfold u in Read;cbn[set_var set_locals locals]in Read;rewrite FLOOKUP_UPDATE in Read;exact Read.
Qed.
End Qc77.
Module Qc78.
Import Qc1 Qd4 QbA0.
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
Import QD4 Qju Qba9 Qhe QbUu QyT QA1 Qup QbOf QbUv QbUw QbV6 QbV2 QbV3 QFa QbOK Qh0 Qas QZ QT QU Qan Qvo Qap QaE QdJ QQ Qba QtJ QbA4 Qac Qai Qaq QJ QbR Qec Qab QD5 QY QN SiteTracker QG Qaz Qbz QdZ Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).
Theorem YhWa input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v sp watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbN s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybe start pl ->Ya1 start ws ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yaj bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yfv h bs target ->YbV h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhz bs pl bo tx log msg fence items cache ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->w2n pl+64<=w2n ws ->Ycm h ws bs ->YlC pl bs msg cache -> (w2n target+20<=w2n bs \/ (w2n Yy<=w2n target/\ w2n target+20<=dimword 64)) ->G h ->R h ->lreach(Yh guestFn_op_sstore)h site x ->YJ site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->Yb0 x bs tx ->base_addr start=n2w sourceBase ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->Ym8 sp(globals x) ->scratchStart<=w2n watch ->w2n sp<=w2n watch ->memory t watch=memory x watch.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib PW Placed Loc Position Gh Rh At Here En Run Time Ix Base Bs HighPtr High Below.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(YOl h x site args At Here)as(-> &u&op&ol&ort&value&z&Visit&Called&Enter&Read&Resume).
assert(Close:Yj x=Yj z)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock t<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock z)by(rewrite Resume;reflexivity);lia. }
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
pose proof(YCX pl bs msg cache ltac:(lia)ltac:(lia)Loc)as InputGap.
destruct(YgIx input ctxt s0 k lower sys head h u z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target Yqv read_args op ol ort value D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh Visit Called Enter Read Tz)as((Gz&Rz) &_).
destruct(YgIt head h u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b Yqv read_args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache Visit Called)as(Slab&Gu&Ru&Cu&Keys&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(YgIu h u ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell Visit)as Tu.
destruct(YPc u target read_args op ol ort(Ydb _ _ _ _(proj1 M)Visit)Tu Called Enter)as(-> &Addr).
set(e:=set_locals ol(dec_clock u))in*.
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ Visit)Called Enter)as Original.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(Yhg h e ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed(fun a L H=>Slab a ltac:(lia)H))as Pe.
destruct(YgHJ input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target value ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Original)U P Sponge Nib Work Addr Order PL Gap After O BA Low(Yi7 u e bs target eq_refl(Keys target Key)) (YcV u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Sep K88 ltac:(lia)PW Pe Loc(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu) (Yc2 u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)Read Tz)as(Pz&next&Cz&GapZ&LocZ&_).
pose proof Rz as(_& (_&_&_&_&_&RMz&_) &_).
pose proof(YgIb z bs pl rows n bo arr tx log builder msg fence first target RMz(proj2(Yek x z bs tx(eq_sym Close)Ix))Position)as Kz.
assert(Tx:Ya x(strlit "target")target)by(rewrite Resume;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tu).
destruct(YgIj x target args p ls rt(Ydb _ _ _ _(proj1 M)At)Tx Here En)as(-> &Ax).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ At)Here En)as Body.
exact(YgTz input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws next kb sp watch D Map Base Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Work Bs ltac:(lia)HighPtr High Below Ax(All _ _ At)Order PL Gap After O BA Low(YcV z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz) (Yi7 z c bs target Close Kz) (Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz) (Yc2 z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)Run Time).
Qed.
End Qc78.
Module Qc79.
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
Import Q6z QT QU QaF Qap QaV QQ Qbc Qay Qct QJ Qab Qaj Qgz QN QJ8 Qao Qat QgH QdX Qfp QfP.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Local Lemma sstore_route:exists n,Ygr(n2w 85)dispatcher=Some(n,Some(handler_leaf(strlit "op_sstore"))).
Proof. eexists;reflexivity. Qed.
Local Lemma sstore_fn:FLOOKUP Yi(strlit "op_sstore")=Some([], (Yh guestFn_op_sstore,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YhWb {F} main(start a out:state 64 F)ev rec watch:reached main start Yz a ->eval a Yar=Some(ValWord(n2w 85)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->Yfq ev rec watch -> (forall h y r,reached main start(Yh guestFn_op_sstore)h ->Yj h=Yj a ->evaluate(Yh guestFn_op_sstore,h)=(r,y) ->Yah r ->Ya9 y ev rec/\memory y watch=memory h watch) ->evaluate(Yz,a)=(None,out) ->memory out watch=memory a watch.
Proof.
intros Site Fetch M Fe Gap Hand Body Call.
set(en_d:=Ya2 a(n2w 85)).
pose proof(Yjn main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y:state 64 F,Yj y=Yj x ->Ya9 x ev rec/\memory x watch=memory a watch ->Ya9 y ev rec/\memory y watch=memory a watch).
{ intros x y SF(St&Mem);split;[exact(YiU x y ev rec(f_equal(@Yx _)SF)St)|].
now rewrite(f_equal(@memory 64 _)SF:memory y=memory x). }
assert(Transfer:forall z r,evaluate(dispatcher,en_d)=(r,z) ->Yah r ->Ya9 z ev rec/\memory z watch=memory a watch).
2:{ destruct(Yaz YA Yz a)as(k&W).
destruct(YhL a out _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h0&Run&Handler&H&_)]).
- exact(proj2(Transfer z _ Run Logic.I)).
- destruct(Transfer z _ Run eq_refl)as((Ev&Cur&Empty&_) &Az).
pose proof(YI _ en_d _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Act&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(Ypr entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fe Gap Arg Act)as(_&Keep2).
rewrite(f_equal(@memory 64 _)End:memory out=memory u),(Keep2 watch Hand);exact Az. }
intros z r Run Good.
assert(Hop:Ya en_d(strlit "op")(n2w 85)).
{ unfold Ya,en_d,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YBO main start en_d z 85 _ _ ret sstore_route sstore_fn(proj1 M)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
apply(Pcl y z Fin);rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory a);exact(Body h y _ Visit Eq Eval Logic.I).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YBN main start en_d z 85 _ _ exn sstore_route sstore_fn(proj1 M)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
apply(Pcl y z Fin);rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory a);exact(Body h y _ Visit Eq Eval eq_refl).
Qed.
End Qc79.
Module Qc7A.
Import QbA0 Qc1 Qd4.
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
Import QbVK QD4 Qju QbOg Qhe QbaR QbUJ Qzk QbNm QyT QbUN Qba7 QA1 QzF Qup QbUl Qc77 QbOf QbUv QbUw Qc78 Qba2 QbV6 QbVF QbV2 QbVf QbUf QbV3 QbOO Qc79 Qbak QbVh QFa QbOK QbFj QbVp QbUO Qh0 QaXC Qas QZ QT Qag QZl QdX FirstDirectRows QRA QwW QazB QazA Qan Qvo QaF Qap Qzs QgJ QaE Qaxd QdJ QQ QbA4 Qac Qai Qaf Qc4 QJ QaU QbR Qec Qab Qaj QY Qaxc QN SiteTracker QG Qaz Qbz QdZ Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem sstore_dispatch_word input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target items ws cache watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->(exists p,reached main sys p head) ->YOT start pl ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->Yb0 s bs tx ->YH ev ->w2n rec+104<=w2n ev ->Yiq s ev rec ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals s)YeE=Some(ValWord kb) ->w2n pl<=w2n cm ->w2n cm+40<=scratchStart ->Yl s ev 112=Word cm ->Yl s cm 32=Word target ->w2n target+20<=w2n bs ->Ya1 start ws ->w2n pl+64<=w2n ws ->Ycm s ws bs ->YlC pl bs msg cache ->YbV s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhz bs pl bo tx log msg fence items cache ->YbN s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->G s ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->YNw ev watch ->scratchStart<=w2n watch ->w2n rec<=w2n watch ->Yfq ev rec watch ->memory t watch=memory s watch.
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib OriginHead(phead&AtHead)Early PL KeyGap After O BA LowFloor Older Above Packet Reads Fr Gap Live R K0 PC Room Ptr Cell Position Work PW Placed Loc Prefix Sep Rows Gs Fetch Run Off High Level Hand.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&Hp&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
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
rewrite K0 in Key;injection Key as<-.
rename K0 into Key.
assert(KeyHead:FLOOKUP(globals head)YeE=Some(ValWord kb)).
{ rewrite(proj2(Yaf _ _ Stable _ _ _ _(YN _ _(proj1 M)_ _ Sys)Keep AtHead));exact Ksys. }
pose proof(YCX pl bs msg cache ltac:(change(2701132496<=w2n pl)in Sponge;lia)ltac:(lia)Loc)as InputGap.
pose proof(Early kb Init)as Kpl.
assert(Away:w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32)by(right;lia).
assert(Below:w2n pl<=w2n ws)by lia.
assert(Forest0:exists beg last,88<=beg/\YsU s ws bs beg last).
{ pose proof(proj1 Prefix)as(_&_&_&_&_&W&_).
destruct Placed as(beg&last&Min&tab&bound&kinds&live&child&_&_&_&Graph).
exists beg,last;split;[exact Min|].
refine(Yfyk s s ws bs beg last bound kinds live child Graph Bs _ W(fun _ _=>eq_refl)).
exists hp;split;[exact Hp|lia]. }
destruct Forest0 as(beg&last&Lbeg&Forest).
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
refine(YhWb main sys s t ev rec watch Path Fetch Ms Fr Gap Hand _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yh guestFn_op_sstore)h)in Body.
change(evaluate(Yh guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal(@Yx _)Eq:Yx h=Yx s)as Data.
pose proof(Ynt s h bs pl rows n bo arr tx log builder msg fence first ev a b Data(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(YrJ s h ev rec Data Live)as Stack.
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Gh.
pose proof(Yc2 s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(YcV s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)YeE=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Key).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yh guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Body))as End;rewrite Eval in End.
unfold Yl in Ptr,Cell;rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
assert(Fh:YsU h ws bs beg last).
{ change(YsU(Yj h)ws bs beg last);rewrite Eq;exact Forest. }
pose proof(proj2(YgHe h bs pl rows n bo arr tx log builder msg fence first target(proj1 Ready) (proj2(proj1(proj2 Gh))) (Yek s h bs tx Eq Reads)Position))as BK.
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Top;lia).
assert(RoomSk:w2n(YE bs)+52<=scratchStart)by(change(w2n Yy)with scratchStart in Top;lia).
pose proof(proj1(proj2(proj1 Stack)))as(base&cap&sp&_&_&Sp&LeSp&_).
assert(BelowSp:w2n sp<=w2n watch)by lia.
refine(YgUq h y ev rec r lower kb bs watch sp Sp Off High Mh Fr Kh Fit RoomSk(fun q u L=>Sk q u(Y8 _ _ _ _ L))_(proj1(proj1 Stack))Eval Good End).
intros site f args x p ls rt v z[<-|[<-|[<-|[<-|[]]]]]At Here Px Sx En Call Bound.
- destruct(proj2(YgIs head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl(Sk _ _(reached_root _ _))Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Y8 _ _ _ _ L))Gh Rh Ch)x site args p ls rt v z At Here En Call)as(_&_&c&d&Tables).
split;[exact(YfxY x z bs pl rows n bo arr tx log builder msg fence first ev rec c d args p ls rt v(path_mapped _ _ _ _ Mh(Y8 _ _ _ _ At))Fr Px Tables(Sk _ _(Y8 _ _ _ _ At))Order En Call)|].
pose proof(path_mapped _ _ _ _ Mh(Y8 _ _ _ _ At))as Mx.
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yxg)as ->.
destruct Tables as(Rx&_&Links).
pose proof(YgW x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rx'.
exact(YfZA(set_locals ls(dec_clock x))z ev bs pl rows n bo arr tx log builder msg fence first v Mx Rx' (proj1 Px)Fr Links(Sk _ _(Y8 _ _ _ _ At))Order Call watch High).
- destruct(YgIt head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b site args ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl(Sk _ _(reached_root _ _))Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Y8 _ _ _ _ L))Gh Rh Ch At Here)as(_&Gx&_&Cx&Keys&Shape).
subst site.
pose proof(YgIu h x ev cm target kb Mh Fr(proj1(proj1(proj1 Stack)))Kh Fit Room Away Ptr Cell At)as T.
destruct(YPc x target args p ls rt(Ydb _ _ _ _(proj1 Mh)At)T Here En)as(-> &Addr).
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ At)Here En)as Visit.
pose proof(proj2(YgHe h bs pl rows n bo arr tx log builder msg fence first target(proj1 Ready) (proj2(proj1(proj2 Gh))) (Yek s h bs tx Eq Reads)Position))as BlockKey.
set(c:=set_locals ls(dec_clock x))in*.
split.
+exact(YgHm input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb ev rec D M Base Sys(reached_trans _ _ _ _ _ _ Body Visit)U P Work Bs0 ltac:(lia)Fr(YrO x c ev rec eq_refl Px) (Yk5 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)) (YcV x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) (Yi7 x c bs target eq_refl(Keys target BlockKey))Addr Call Bound).
+exact(YgTx input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb sp watch D M Base Sys(reached_trans _ _ _ _ _ _ Body Visit)U P Work Bs0 ltac:(lia)Sx High BelowSp(Yk5 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)) (YcV x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) (Yi7 x c bs target eq_refl(Keys target BlockKey))Addr Call Bound).
- pose proof(proj2(YgHe h bs pl rows n bo arr tx log builder msg fence first target(proj1 Ready) (proj2(proj1(proj2 Gh))) (Yek s h bs tx Eq Reads)Position))as BlockKey.
destruct(YgJ7 input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Y8 _ _ _ _ L))Room Away Ptr Cell BlockKey Ch Sep OriginHead KeyHead InputGap(or_introl Position)Below(ex_intro _ beg(ex_intro _ last(conj Lbeg Fh)))Gh Rh At Here En Call Bound)as(_&_&Stay).
split;[exact(Stay rec Base Bs0 Px)|].
assert(Ix:Yb0 x bs tx).
{ destruct(YOl h x site args At Here)as(_&u&op&ol&ort&value&end0&Visit&Called&Enter&Read&Resume).
assert(Close:Yj x=Yj end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Call)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eclk:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(YgJE head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache Yqv u read_args Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Y8 _ _ _ _ L))Ch Gh Rh(Yek s h bs tx Eq Reads)Visit Called)as(_&_&Iu).
apply(Yek end0 x bs tx Close).
exact(proj2(YgIx input ctxt s0 k lower sys head h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target Yqv read_args op ol ort value D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Y8 _ _ _ _ L))Room Away Ptr Cell BlockKey Ch Sep OriginHead KeyHead InputGap Gh Rh Visit Called Enter Read Tz)Iu). }
exact(YhWa input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v sp watch D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Y8 _ _ _ _ L))Room Away Ptr Cell BlockKey Ch Sep OriginHead PW(Ypg s h ws bs Eq Placed)Loc(or_introl Position)Gh Rh At Here En Call Bound Ix Base Bs0 Sx High BelowSp).
- pose proof(proj2(YgHe h bs pl rows n bo arr tx log builder msg fence first target(proj1 Ready) (proj2(proj1(proj2 Gh))) (Yek s h bs tx Eq Reads)Position))as BlockKey.
destruct(YgJy input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target r site x args D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Y8 _ _ _ _ L))Room Away Ptr Cell BlockKey Ch Sep OriginHead InputGap(or_introl Position)Below(ex_intro _ beg(ex_intro _ last(conj Lbeg Fh)))Gh Rh(Yek s h bs tx Eq Reads)Eval End At Here)as(Gx&Rx&Ix).
destruct(YgJk h x ev cm target kb site args p ls rt Mh Fr(proj1(proj1(proj1 Stack)))Kh Fit Room Away Ptr Cell At Here En)as(-> &Addr&KeyArg).
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ At)Here En)as Visit.
set(c:=set_locals ls(dec_clock x))in*.
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)as Gc.
pose proof(Yc2 x c bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After eq_refl Rx)as Rc.
destruct(YgHe c bs pl rows n bo arr tx log builder msg fence first target(Yk5 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc) (proj2(proj1(proj2 Gc))) (Yek x c bs tx eq_refl Ix)Position)as(Phase&Block).
destruct(YgUL input ctxt s0 k lower sys head c z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v D M Sys(reached_trans _ _ _ _ _ _ Body Visit)U P Gc(YCQ c bs pl rows n bo arr tx first log(n2w 0)kb address builder msg fence first lo items ltac:(lia)Rc)PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Phase Block Addr KeyArg Call Bound)as(mid&lastWrite&WidthQuery&KeepQuery&KeepWord&Mm&Gm&Rm&Target&KeyM&Outer&Tail&Exit).
destruct(YgIF head mid lastWrite bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v Mm Gm Rm Before After Target KeyM Outer Tail)as(en&fin&hp0&outer&registry&count&WidthLookup&Frame&Me&Ge&Re&A&K&T&Selected&Update&Finish).
split.
2:{ rewrite(f_equal(@memory 64 _) (eq_trans Exit Finish):memory z=memory fin).
rewrite(YhWZ en fin bs pl rows n bo arr tx log buf msg fence first first kb address lo items hp0 outer registry count target v Me Re Selected After ltac:(lia)A K T(WidthLookup(WidthQuery(YgHn x args ls rt(Ydb _ _ _ _(proj1 Mh)At)En)))Update watch High).
rewrite(f_equal(@memory 64 _)Frame:memory en=memory mid).
exact(KeepWord sp watch Sx BelowSp High). }
apply(YrO fin z ev rec(eq_trans Exit Finish)).
exact(YgIM en fin bs pl rows n bo arr tx log buf msg fence first first kb address lo items hp0 outer registry count target v ev rec Me Re Selected After ltac:(lia)A K T(WidthLookup(WidthQuery(YgHn x args ls rt(Ydb _ _ _ _(proj1 Mh)At)En)))Fr(YrO mid en ev rec Frame(KeepQuery ev rec Fr(YrO x c ev rec eq_refl Px)))Update).
Qed.
End Qc7A.
Module Qc7B.
Import QnM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QbkT QmW QbOw QbZ9 QbWw QbSh QbYz QA1 QzF Qbkg QbOx Qc76 Qc7A QbVr QbVq QbOK QE5 Qas QVS QT QZl Qan QzU QbRL Qmj QaF Qaa QfB QaG QaE QoL QQ QaH QwM Qai QJ Qec QY QN QG Qaz QdZ.
Import QbU8.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Theorem YhWc input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 HostMemory=>Yks x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YvN start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->YfD bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybe start pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n(YE bs)+64<=w2n log ->YOT start pl ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->G s ->FLOOKUP(globals s)YeE=Some(ValWord kb) ->Yb0 s bs tx ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->YgK1 s bs pl ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->Yge t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start G builder Live main M Base U P Sys Path At Time AtHead(Ix& (child&r&a&b&Fr&Lo&Gap&St&L) &_)Sponge Nib PL B After O BA Low KeyGap Early Fetch Call Before Key Reads Older Above Packet Target Layout((Res&Pack) &Clear&Capacity).
pose proof(YjX input ctxt s0 k sys driver head D Sys Path)as OriginHead.
pose proof Layout as(ws&cache&initial&Work&PW&Placed&Loc&Prefix&Sep0&Rows0).
destruct(Y0g start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Sys Path At Time AtHead)as(Arena&Ready&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
destruct(Ywc s ev Buf Arena(Ready ev E))as(H32&_&_&Al&_).
destruct(Target ev E)as(cm&target&PC&Fit&Ptr&Cell&Where).
destruct(YN6 s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(Pack ev E))as(L0&Live0&Safe).
destruct(Yfzu s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial L0 Rows0 Live0)as(items&Rows&Both).
assert(Sep:Yhz bs pl bo tx log msg fence items cache).
{ intros base len c width J Seg;apply(Sep0 base len c width);[|exact Seg].
destruct J as[J|[J|[J|[J|[J|[J|[J|(row&Hit&S)]]]]]]];try tauto.
do 7 right;exists row;exact(conj(proj1(Both row Hit))S). }
pose proof(Ygs7 s bs tx msg fence first ev rec tail C(Res ev E))as RX.
destruct(YhWY input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target(YcF s ev)items ws cache D M Base Sys(reached_trans _ _ _ _ _ _ Path At)Time U P Sponge Nib(ex_intro _ driver Path)Early PL KeyGap After O BA Low Older Above Packet Reads Fr Gap(conj(proj1 X)(ex_intro _ _(conj H32 Al)))L Key PC Fit Ptr Cell Where Work PW Placed Loc Prefix Sep Rows Before Fetch Call RX(fun q I=>Safe q(proj2(Both q I))))as((Et&_) &RT&advanced&RowsT&Apart).
assert(Id:forall e,YF t e ->e=ev).
{ intros e Ae;unfold YF in Ae,Et;rewrite Et in Ae;now injection Ae. }
pose proof(proj1(proj1(proj2 X)))as Full.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Limit&_).
change(w2n hp<=scratchStart)in Limit.
assert(Keep:forall x,YeP s ev x ->scratchStart<=w2n x ->memory t x=memory s x).
{ intros watch Owned High.
destruct(YGF s root stack ev rec tail l hp N X Hp Limit watch Owned High)as(_&Hand&_&Level&_).
refine(sstore_dispatch_word input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target initial ws cache watch D M Base Sys(reached_trans _ _ _ _ _ _ Path At)Time U P Sponge Nib OriginHead(ex_intro _ driver Path)Early PL KeyGap After O BA Low Older Above Packet Reads Fr Gap(conj(proj1 X)(ex_intro _ _(conj H32 Al)))L Key PC Fit Ptr Cell Where Work PW Placed Loc Prefix Sep0 Rows0 Before Fetch Call _ High Level Hand).
intros i I Eq;subst watch.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
destruct(YAd s ev rec hp _(YfC s ev rec Full)Fr Hp Owned)as[H|[H|[H|H]]];try apply(f_equal w2n)in H;cbn[List.In]in I;rewrite !Off in H by lia;lia. }
pose proof(YgRk s t ev rec Fr Full Keep)as Stable.
split;[split|split].
4:{ exact(YfzY s t ev rec E Id Capacity Fr Full Keep). }
- intros e Ae header data cap Slot Data Size Small Heap;rewrite(Id e Ae)in Slot.
assert(Alloc:YcF t ev data(8*cap)).
{ right;exists header,cap;auto 8. }
pose proof(Stable _ _ Alloc)as Old.
split;[exact(proj1(Ygrh s bs tx msg fence first ev rec tail hp Hp C(Res ev E)_ _ Old))|].
exists(YcF s ev);exact(conj RT Old).
- intros e Ae;rewrite(Id e Ae).
refine(Y8k t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo advanced RowsT _).
intros q I region len c z Alloc Seg;exact(Apart q I region len c z(Stable region len Alloc)Seg).
- intros e Ae;rewrite(Id e Ae);destruct(YgJz input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target ws cache initial D M Base Sys(reached_trans _ _ _ _ _ _ Path At)Time U P Sponge Nib(ex_intro _ driver Path)Early PL KeyGap After O BA Low Older Above Packet Reads Fr Gap(conj(proj1 X)(ex_intro _ _(conj H32 Al)))L Key PC Fit Ptr Cell Where Work PW Placed Loc Prefix Sep0 Rows0 Before Fetch Call)as(_&_&_&next&Ct&_&_&Carry).
exact(Ygri s t bs pl tx msg fence first ev rec tail hp ws cache next Hp C(Res ev E) (proj1 Prefix)Loc(Clear ev E) (Carry hp Hp) (proj1 Ct)Stable).
Qed.
End Qc7B.
Module Qc7C.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QmW Qc6v Qc6w Qc6z QfY Qbin Qbis QbWw QeD QE5 Qas QT Qaw Qan Qah Qcj QaE QoL QQ QaH Qb7 Qbc Qac Qai QlP QJ QY QN QG Qaz Qc70 QZl Qbp Qc71 Qc72 QDV QbXY Qup QA1 QzF QdZ QZ QbVr Qc7B Qec QbU8.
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
Definition YhWd(head a:S)(b:word 8):Prop:=YgpI a b/\ (~(w2n b=49 \/w2n b=63 \/w2n b=59)) /\ w2n b<>60/\ w2n b<>93/\ (w2n b=71 ->YgNE head a msg/\ ~selfbalance_ready a bs tx) /\ (w2n b=84 ->YgNE head a msg/\ ~Yfys a bs tx pl) /\ (w2n b=85 ->YgNE head a msg/\ ~YgK1 a bs pl) /\ ~(160<=w2n b<=164).
Lemma YhWe input ctxt s0 k sys head lower bound cut kb cell dir floor packet stop dst:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->lower<=bound ->bound<cut ->YAK start head bs pl rows n bo arr tx log buf address msg fence first lo bound ->Yrj head bound ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs -> (forall p x,reached driver head p x ->FLOOKUP(globals x)YeE=Some(ValWord kb)) ->w2n YG<=w2n pl ->Ybe start pl ->YOT start pl ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->Yl head msg 32=panSem.Word dst ->w2n dst+20<=w2n bs ->w2n msg+40<=scratchStart -> (forall x,Qbp.driver_prefix head x ->cut<clock x ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x) ->Ygp4 bs pl rows n bo arr tx log buf address msg fence first lo head cut(Layout start kb)YgpI ->Ygp4 bs pl rows n bo arr tx log buf address msg fence first lo head cut(Layout start kb) (YhWd head).
Proof.
intros D start main U P Root Path Time Floor Key Before After BoundLe Lt Past Credit Kpl PL Stable SP Nib Early O BA Low Older Above Packet To DstEnd Fit Prior Loss.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root Path)as At.
refine(Ygp6 bs pl rows n bo arr tx log buf address msg fence first lo start head bound cut kb YgpI(YhWd head)M At Before After Lt(fun x Pr On L=>proj1(Past x Pr On L))_ Loss).
intros x y j pc b u root stack ev rec tail l en Pr On Step Next Bound W NC Pc Other Site Men Fetch Call Nest Xen Cen Prefix LayoutEn Hen Bad.
split;[exact Other|].
pose proof(evaluate_clock _ _ _ _ Step)as Cl;change(clock y<=clock x-1)in Cl.
pose proof(Past x Pr On ltac:(lia))as(_&_&Joint).
pose proof(Yck head x Pr)as Loop.
destruct(Yfo x On)as(w&G&Pos&Eq).
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Eq))as Iter.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ At Iter))as Mx.
pose proof(Yk6 _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Dispatch.
assert(AtHead:YvN start head en lower bs pl rows n bo arr tx log buf address msg fence first lo).
{ exists bound,x;refine(conj BoundLe(conj Pr(conj On(conj _(conj eq_refl(conj Past Credit))))));lia. }
pose proof(Prior x Pr ltac:(lia))as Gx.
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl Gx)as Ge.
split;[|split;[|split;[|split;[|split;[|split]]]]];intro Kind.
- apply Bad;refine(YhWN input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb(w2n b)D M(Yaa guestAst _ s0 D)U P Root Path Dispatch Time AtHead Floor Fetch Call After Before(YpY bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl Joint)Key Kind LayoutEn Hen).
- apply Bad;unfold w2w in Fetch;rewrite Kind in Fetch.
refine(YhWO input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M(Yaa guestAst _ s0 D)U P Root Path Dispatch Time AtHead Floor Fetch Call After Before(YpY bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl Joint)Key LayoutEn Hen).
- apply Bad;unfold w2w in Fetch;rewrite Kind in Fetch.
refine(YhWS input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M(Yaa guestAst _ s0 D)U P Root Path Dispatch Time AtHead Floor Fetch Call After Before(YpY bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl Joint) (proj2(proj1(proj2 Gx))) (Stable _ _ Dispatch)Kpl PL LayoutEn Hen).
- assert(No:~selfbalance_ready(dec_clock x)bs tx).
2:{ split;[|exact No]. apply NNPP;intro Same;apply No.
exact(YgND head(dec_clock x)bs msg dst To DstEnd Fit tx(YgNF head(dec_clock x)msg Same)). }
intro Ready;apply Bad;unfold w2w in Fetch;rewrite Kind in Fetch.
refine(YhWR input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M(Yaa guestAst _ s0 D)U P Root Path Dispatch Time AtHead Floor Fetch Call After Before(YpY bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl Joint)Ready LayoutEn Hen).
- assert(No:~Yfys(dec_clock x)bs tx pl).
2:{ split;[|exact No]. apply NNPP;intro Same;apply No.
destruct(YgNF head(dec_clock x)msg Same)as(Link&Eq32).
pose proof(proj1(proj1 Gx))as(hp&_&_&_&_&_&_&BT&TF&FM&_).
intros child Active;exists msg,dst;split;[lia|split;[exact Fit|split;[exact(Link child Active)|]]].
split;[rewrite Eq32;exact To|now left]. }
intro Target;apply Bad;unfold w2w in Fetch;rewrite Kind in Fetch.
refine(YhWU input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb D M(Yaa guestAst _ s0 D)U P Root Path Dispatch Time AtHead(YpY bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl Joint)SP Nib PL Before After ltac:(lia)BA ltac:(lia)Key Early Fetch Call Ge(Stable _ _ Dispatch)ltac:(lia)_ Hen LayoutEn).
intros child Active.
destruct(Target child Active)as(cm&target&LowCm&TopCm&C1&C2&Where).
exists cm,target;refine(conj LowCm(conj TopCm(conj C1(conj C2 _)))).
destruct Where as[Small|Known];[now left|right].
exact(YC6(dec_clock x)en bs tx target Known eq_refl eq_refl eq_refl).
- assert(No:~YgK1(dec_clock x)bs pl).
2:{ split;[|exact No]. apply NNPP;intro Same;apply No.
destruct(YgNF head(dec_clock x)msg Same)as(Link&Eq32).
pose proof(proj1(proj1 Gx))as(hp&_&_&_&_&_&_&BT&TF&FM&_).
intros child Active;exists msg,dst;split;[lia|split;[exact Fit|split;[exact(Link child Active)|]]].
split;[rewrite Eq32;exact To|exact DstEnd]. }
intro Target;apply Bad;unfold w2w in Fetch;rewrite Kind in Fetch.
exact(YhWc input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb D M(Yaa guestAst _ s0 D)U P Root Path Dispatch Time AtHead(YpY bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl Joint)SP Nib PL Before After O BA Low Key Early Fetch Call Ge(Stable _ _ Dispatch) (Yek(dec_clock x)en bs tx eq_refl(proj2(proj2(proj1(proj1 Joint)))))Older Above Packet Target LayoutEn Hen).
- apply Bad.
refine(YhWT start sys head en u lower(w2n b)bs pl rows n bo arr tx log buf address msg fence first lo kb M(Yaa guestAst _ s0 D)U P Root Path Dispatch Time AtHead Kind Fetch Call After Hen LayoutEn).
Qed.
End LogCases.
End Qc7C.
Module Qc7D.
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
Import QbWx QbWw QbWy QbWs Qas FrameIterationWork Qbp Qb7 Qab QN.
Import QbWz.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section Trace.
Context {F:Type}.
Local Abbreviation S:=(state 64 F).
Lemma YhWf head(C:S->Prop)pre x:layout_trace head C pre ->Qbp.driver_prefix head x ->clock pre<clock x ->C x.
Proof.
intros T P.
assert(Tail:clock pre<=clock x ->layout_path C x pre).
{ pose proof(YgM1 _ _ _ T)as Path.
induction P as[|u v Pr IH On Step];intro Bound;[exact Path|].
destruct(Yfo u On)as(w&G&Pos&Eq).
pose proof(evaluate_clock _ _ _ _ Step)as Le;change(clock v<=clock u-1)in Le.
specialize(IH ltac:(lia)).
inversion IH;subst;[lia|].
match goal with H:evaluate(YR,dec_clock u)=(None,?y) |- _=>first[exact H|congruence]end. }
intro Lt;specialize(Tail ltac:(lia));inversion Tail;subst;[lia|assumption].
Qed.
End Trace.
Section Head.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 F=>Yge x bs pl rows n bo arr tx log buf address msg fence first lo).
End Head.
End Qc7D.
Module Qc7E.
Import Base Classical.
Import words.
Import panSem.
Import HostMemory.
Import QbmQ Qc7C QeJ.
Open Scope N_scope.
  Lemma YhWg bs pl rows n bo arr tx log buf address msg fence first lo head cut C G:Ygve bs pl rows n bo arr tx log buf address msg fence first lo head cut C G(YhWd bs pl tx msg head) ->Ygvd bs pl rows n bo arr tx log buf address msg fence first lo head cut C G.
Proof.
intros(x&y&j&Trace&On&Iter&Next&Bound&Cx&Gx&Cy&Gy&Shape&Old&Lost&Work&Cases).
exists x,y,j;do 13(split;[assumption|]).
destruct Cases as[Done|(NC&pc&b&Pc&Fetch&Filter&Ready&Rest)];[exact Done|].
exfalso.
destruct Filter as((_&In) &Small&Copy&Transient&_&_&_&Logs).
destruct Rest as(Destruct&Create&Store&Read&Self& (Delegate&Static) &Calls).
cbn[Yf2 List.In]in In.
repeat destruct In as[Eq|In];try lia;contradiction.
Qed.
End Qc7E.
Module Qc7F.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QZ QdX Qmj Qaa Qap QfB Qbc QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem YhWh {F}(x y:state 64 F)ev rec:YH ev ->YcG y ev rec -> (forall p,Yfq ev rec p ->memory y p=memory x p) -> (forall b len,YcF y ev b len ->YcF x ev b len) /\ forall v d cap,Yl y ev 88=panSem.Word v ->Yl y v 0=panSem.Word d ->Yl y v 16=panSem.Word(n2w cap) ->Yl x ev 88=panSem.Word v/\Yl x v 0=panSem.Word d/\Yl x v 16=panSem.Word(n2w cap).
Proof.
intros(_&Roof&_) (tab&keys&nodes&ord&cap&size&stride&Init&_& (Lo&ON&NK&KT&TE) & (l&data&n0&count&Read&_&High&Gap&_) &Rec&Head&_)Keep.
specialize(Head l Read).
change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Kp:forall p, (w2n rec+104<=w2n p/\ w2n p+8<=w2n ev \/w2n p=w2n ev+88 \/w2n p=w2n ev+136) ->memory y p=memory x p).
{ intros p H;apply Keep;split;[|intro E;apply(f_equal w2n)in E;lia];intros i I E;apply(f_equal w2n)in E;cbn in I;rewrite Off in E by lia;lia. }
assert(Pub:Yl y ev 136=Yl x ev 136)by(apply Kp;rewrite Off by lia;lia).
assert(Log:forall v d c,Yl y ev 88=panSem.Word v ->Yl y v 0=panSem.Word d ->Yl y v 16=panSem.Word(n2w c) ->Yl x ev 88=panSem.Word v/\Yl x v 0=panSem.Word d/\Yl x v 16=panSem.Word(n2w c)).
{ intros v d c S0 Data Size;rewrite Read in S0;injection S0 as<-.
assert(Slot:Yl y ev 88=Yl x ev 88)by(apply Kp;rewrite Off by lia;lia).
assert(Copy:forall i,i<=16 ->Yl y l i=Yl x l i).
{ intros i I;apply Kp;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite<-Slot,<-!Copy by lia;auto. }
split;[|exact Log].
intros b len[(d&k&n&o&c&S0&K&N&O&C&Rest)|(v&c&S0&D&Size&More)].
- rewrite Init in S0;injection S0 as<-.
assert(Copy:forall i,i<=80 ->Yl y tab i=Yl x tab i).
{ intros i Small;apply Kp;rewrite Yq by(pose proof(w2n_lt ev);lia);lia. }
rewrite Copy in K,N,O,C by lia.
left;exists tab,k,n,o,c;rewrite<-Pub;auto 8.
- destruct(Log v b c S0 D Size)as(A&B&C);right;exists v,c;auto 8.
Qed.
End Qc7F.
Module Qc7G.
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
Import QcD Qc7F Qb56 QbWx QbWw QbSh QbNd Qb5 Qas Qgl Qag QgH Qh6 QbRL QbQ Qap QfB QaG QaE QQ Qct QtD Qnc QN Qau QfP Qae QaA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section CatchPacket.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 F=>Yge x bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhWi(s t:state 64 F):w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->(exists ev rec,YH ev/\scratchStart<=w2n rec/\w2n rec+104<=w2n ev/\ Ya9 t ev rec/\YcG t ev rec) ->evaluate(Yyh,s)=(None,t) ->Good s ->Good t.
Proof.
intros Before After Ms Stack Run Old.
destruct(YbP _ _ s t None Run Logic.I)as(vs&b&ls&sh&rv&u&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(YnY,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(Yayr _ _ Shape)as(err& ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
destruct Stack as(ev&rec&Fr&Lo&Gap& (Ev&Cur& (ew&Empty) &_) &Packet).
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty";Yag true] ->FLOOKUP(globals u)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yao k allow _(YnY,en)(proj1 Ms)_ _ _ Body);destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
assert(A:YF en ev)by(unfold YF;rewrite<-K by(now left);exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite<-K by(right;now left);exact Cur).
assert(E:empty_word en)by(exists ew;rewrite<-K by(do 2 right;now left);exact Empty).
destruct(Yvn en u ev rec err rv Ms E A Fr C Lo Gap eq_refl Body)as(Keys&Words).
assert(J:forall key,List.In key Qb56.rollback_counter_keys ->FLOOKUP(globals u)key=FLOOKUP(globals en)key).
{ intros key I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yao key allow _(YnY,en)(proj1 Ms)_ _ _ Body);destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. }
destruct(Ypr en u ev rec err rv[strlit "ev"]ltac:(vm_compute;reflexivity)Ms E A C Fr Gap eq_refl Body)as(_&Keep).
destruct(YhWh en u ev rec Fr Packet Keep)as(Alloc&Header).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(Yw3 bs pl rows n bo arr tx log buf address msg fence first lo u(set_locals(locals s)u)eq_refl).
destruct(Yw3 bs pl rows n bo arr tx log buf address msg fence first lo s en eq_refl Old)as((Logs&Active) &Clear&Capacity).
assert(Id:forall e,YF u e ->e=ev).
{ intros e Ae;change(YF u ev)in Ev;unfold YF in Ae,Ev;rewrite Ev in Ae;now injection Ae. }
split;[split|split].
- intros e Ae;rewrite(Id e Ae);intros v d c S0 Data Size Small Heap.
destruct(Header v d c S0 Data Size)as(H1&H2&H3).
destruct(Logs ev A v d c H1 H2 H3 Small Heap)as(Floor&owns&R&Has).
split;[exact Floor|exists owns;split;[|exact Has]].
refine(Yji en u bs tx msg fence first owns R D B0 Keys _).
intros;apply Words;lia.
- intros e Ae;rewrite(Id e Ae).
destruct(YN6 en en ev bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo(Active ev A))as(L&Rows&Sep).
refine(Y8k u ev bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L _ _).
+refine(Yfvp bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L Before After en u YnY _ Rows Body _ J _).
*intros key I;apply Keys;apply in_or_app;now left.
*intros;apply Words;lia.
+intros r I b len c k Hit;exact(Sep r I b len c k(Alloc b len Hit)).
- intros e Ae;rewrite(Id e Ae);intros(ws&item&b&len&c&k& (hp&H&Al&Max&Low&R) &Hit&Rest).
apply(Clear ev A);exists ws,item,b,len,c,k;refine(conj _(conj(Alloc b len Hit)Rest)).
exists hp;split;[unfold Yn in H;rewrite Keys in H by(apply in_or_app;left;cbn;tauto);exact H|].
refine(conj Al(conj Max(conj Low(Yjd u en hp hp ws item R(N.le_refl _)_(eq_sym D) (eq_sym B0)_)))).
+symmetry;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yao(strlit "ws")allow _(YnY,en)(proj1 Ms)_ _ _ Body);vm_compute;reflexivity.
+intros b0 n0 p Seg Fit;symmetry;apply Words.
pose proof(Yl7 u hp ws item Low R b0 n0 Seg)as(_&_&End).
unfold YD in Fit;change(w2n hp<=scratchStart)in Max;lia.
- intros e Ae;rewrite(Id e Ae);intros v d S0 Data Size.
destruct(Header v d 1 S0 Data Size)as(H1&H2&H3);exact(Capacity ev A v d H1 H2 H3).
Qed.
End CatchPacket.
End Qc7G.
Module Qc7H.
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
Import QaD Qb55 Qb9S Qno QbSK QmB QbRN QA1 QbS0 QbgI Qup QXj Qb91 QcE Qas QZ QfD QbRL Qlx QbJ QaE QoL QQ QwM Qhb Qab Qey QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section Entry.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Theorem YhWj(pre x ep en:S)child rec parent prev kind message rest:mapped x ->G x ->G en ->Yh2 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->Yj x=Yj pre ->clock x<=clock pre ->Ygn start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre ->Yb4 start pre ->YfD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock pre) ->Yfn bs tx msg fence first pre ->evaluate(epilogue_call,x)=(None,ep) ->eval ep Yl5=Some(ValWord(n2w 0)) ->Yj en=Yj ep ->Ytb pre en child rec parent prev kind message rest ->packet_live en en parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96).
Proof.
intros M Gx Gen Lx Fit Before After Low Addr X Cut Sep Buffer Joint Ready Epi Test Same Target.
destruct(Yf23 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x ep M Gx Lx Fit Before After Low Addr Epi)as((Ge&Pres) &High&Replay&Words&Pass).
pose proof(YpL x ep en High(Ynq ep en Same))as Hentry.
destruct(Yox bs tx msg fence first pre x X Ready)as(_&_&Fields&_).
pose proof(YtZ start pre x X Cut Buffer)as Bank.
destruct(YB0 start start pre x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)X Bank Sep)as(Head&_&All).
pose proof(Yf1H x ep en bs tx msg fence first log Same Words)as ReservedWords.
assert(Seed:Yg8p bs tx log msg fence first x).
{ intros owns RT b len O S.
exact(Yf2c x bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)owns b len Lx RT O S). }
destruct Target as((Act&Cur&Chain) &_&_&_&Floor&Gap&Above&Fp&_).
assert(Ch:YaC x child rec((parent,prev)::rest)).
{ unfold YaC;rewrite(f_equal globals X:globals x=globals pre).
exact(conj Act(conj Cur(Yhj pre x _ _ _(f_equal memory X)Chain))). }
destruct(Fields rec parent(ex_intro _ child(ex_intro _ rec(ex_intro _((parent,prev)::rest) (conj Ch(or_introl eq_refl))))))as((_&_&Logx) &_).
pose proof(All child rec _ Ch parent prev(or_introl eq_refl))as Live.
pose proof(YesH x ep en log Same Pass)as PassEnd.
destruct(Yg8t bs tx log msg fence first start x en child rec parent prev rest Head ReservedWords PassEnd Seed Ch Fp ltac:(lia) (fun b len Seg=>or_introl(packet_journal x parent bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)b len Live(or_introl Seg))))as(Cx&Fullx&LowKeep).
assert(Reg:YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first log YP).
{ left;left;right;right;right;left;right;split;reflexivity. }
refine(Yg6N x ep en parent bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)M ltac:(lia)Addr Low Reg Before After Epi Same PassEnd _ Live).
destruct Hentry as(Hi&_).
intros b len Alloc.
assert(K:forall a,YeP x parent a ->memory en a=memory x a).
{ intros a A;destruct(N.lt_ge_cases(w2n a)scratchStart)as[L|H];[exact(LowKeep a A L)|exact(Hi a H)]. }
destruct Alloc as[T|(l&cap&Slot&Data&Cap&Small&Heap& ->)].
- pose proof(YfHP x en parent prev b len Fullx K T)as Old.
destruct Cx as(O&Rt&Seg);split;[now left|exists O;exact(conj Rt(proj1(Seg parent prev(or_introl eq_refl)b len Old)))].
- destruct Fullx as(tab&keys&nodes&ord&max&size&stride&Tab&_).
assert(P:Yl x parent 88=panSem.Word l).
{ rewrite<-Slot;unfold Yl;symmetry;apply K;left;exists tab;split;[exact Tab|now left]. }
assert(Hd:forall i,List.In i[0;8;16] ->Yl en l i=Yl x l i).
{ intros i I;unfold Yl;apply K;right;exists l;split;[exact P|exists i;auto]. }
rewrite Hd in Data,Cap by(cbn;auto).
split;[right;exists l,cap;auto 8|exact(proj2(Logx l b cap P Data Cap Small Heap))].
Qed.
End Entry.
End Qc7H.
Module Qc7I.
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
Import Qc7G QbmR QbmZ QbWx QbTJ QbWw QA1 QbZ Qup QE5 QZ QeY Qcs Qc8 FrameIterationWork Qa3 QfB QbJ Qcj QaE Qbp QaP QQ QbF Qbu Qac Qct QJ Qab QY QN.
Import QbgI QbgH QXj Qbc7 Qbmb QbS0 Qno QaI Qbma QbRL Qas Qbxn QaG QcD Qbmc Qbh0 QbkG QI5 Qa2 Qc7H.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Local Abbreviation G:=(YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Layout:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation Good:=(fun x:S=>Yge x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Boundary:=(YCK bs pl rows n bo arr tx log buf address msg fence first lo start).
Local Abbreviation body:=(Qcs.finish_body).
Definition YhWk cut:Prop:=exists x y en z result,Qbp.driver_prefix head x/\Yam Yap x=true/\ evaluate(YR,dec_clock x)=(None,y) /\Yam Yap y=true/\cut<=clock y/\ Layout y/\G y/\Boundary y/\~Good y/\ Layout x/\G x/\Good(dec_clock x) /\Boundary x/\ reached YR(dec_clock x)body en/\mapped en/\G en/\Layout en/\ Yk4 x en/\Ycb x en bs tx msg fence first/\ evaluate(body,en)=(Some result,z) /\cut<=clock z/\~Good z/\ ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) /\ (forall rv,result=panSem.Return rv ->Yj y=Yj z) /\ (forall e r,YF z e ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord r) ->return_view z e r) /\ (exists ws item,Yay x ws item/\Yay en ws item) /\ exists child rec parent prev kind message rest,YaC x child rec((parent,prev)::rest) /\Yju x rec parent prev kind message/\ kind<>n2w 0/\w2n child+280<=w2n prev/\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\ Yl en rec 16=panSem.Word kind/\ YEE bs pl rows n bo arr tx log buf msg fence first en/\ Ygc x en tx msg/\Ytb x en child rec parent prev kind message rest/\ packet_live en en parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo/\ (kind<>n2w 2 ->Yg8o bs pl rows n bo arr tx log buf msg fence first en) /\ YgWp x bs tx msg fence first parent rec/\ YgDf x child parent bs pl rows n bo arr tx log buf address msg fence first lo.
Theorem YhWl cut:mapped head ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->Ygvg bs pl rows n bo arr tx log buf address msg fence first lo start head cut Layout G ->YhWk cut.
Proof.
intros M Fit Before After Low Addr(x&y&Trace&On&Iter&Next&Bound&Cx&Gx&Cy&Gy&Shape&Old&Bad&Bx&By&Ready&mid&fin&ep&en&z&At&X&Done&End&Go&Y&Epi&Test&Arm&Eval&Same&Visit&Exit).
pose proof(path_mapped _ _ _ _ M(Yck head x Trace))as Mx.
destruct(Ygw0 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb x mid ep en Mx Gx Cx Bx Old Fit Before After Low Addr X Epi Test Same)as(Me&Ge&Ce&H&R&Cache&Rows).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Arm Visit))as Hit.
assert(Fy:Yj y=Yj fin)by(rewrite Y;reflexivity).
assert(Out:exists result,evaluate(body,en)=(Some result,z) /\~Good z/\ ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn)).
{ destruct Exit as[(rv&Return&Frame)|(exn&Throw&h&u&Hz&Catch&U)].
- exists(panSem.Return rv);split;[exact Return|split;[|left;now exists rv]].
intro Ok;apply Bad;exact(Yw3 bs pl rows n bo arr tx log buf address msg fence first lo z y(eq_trans Fy Frame)Ok).
- exists(Exception(strlit "EvmErr")exn);split;[exact Throw|split;[|right;now exists exn]].
intro Ok;apply Bad.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite Hz;exact(YI _ _ _ _ Throw Me)).
pose proof(eq_trans Fy U)as Yu.
apply(Yw3 bs pl rows n bo arr tx log buf address msg fence first lo u y Yu).
refine(YhWi bs pl rows n bo arr tx log buf address msg fence first lo h u Before After Mh _ Catch(Yw3 bs pl rows n bo arr tx log buf address msg fence first lo z h Hz Ok)).
destruct By as(((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &Inv) &_) &_) &_).
pose proof(proj1 Live)as St;pose proof St as(Ev&Cur&_).
destruct(Inv ev rec tail(conj Ev(conj Cur Spill)))as((l&_& (Full&_) &_) &_).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
exists ev,rec;refine(conj Fr(conj(YcS y ev rec Live)(conj Gap _))).
change(Ya9(Yj u)ev rec/\YcG(Yj u)ev rec);rewrite<-Yu;exact(conj St Full). }
destruct Out as(result&Run&Lost&Flow).
assert(ReturnFrame:forall rv,result=panSem.Return rv ->Yj y=Yj z).
{ intros rv Eq;rewrite Eq in Run;destruct Exit as[(v&E&Fz)|(ex&E&_)].
- exact(eq_trans Fy Fz).
- rewrite Run in E;discriminate. }
pose proof(Ya7 _ _ _ _ _ _ _ _ Hit Iter Run)as Le.
exists x,y,en,z,result;do 20(split;[assumption|]);split;[lia|];refine(conj Lost(conj Flow(conj ReturnFrame _))).
split.
{ refine(YhHX start y z bs pl rows n bo arr tx log buf address msg fence first lo By _).
destruct Exit as[(rv&Return&Frame)|(exn&Throw&h&u&Hz&Catch&U)].
- left;exact(eq_trans Fy Frame).
- right;exists h,u;split;[|exact(conj Hz(conj Catch(eq_trans Fy U)))].
change(mapped(Yj h));rewrite Hz;exact(YI _ _ _ _ Throw Me). }
split;[exact Cache|].
destruct Rows as(child&rec&parent&prev&kind&message&rest&Chain&Link&Nk&Ahead&Cur&Tag&JointRows).
exists child,rec,parent,prev,kind,message,rest;do 6(split;[assumption|]).
assert(L:Yh2 bs pl rows n bo arr tx log buf address msg fence first lo mid).
{ apply(YzM bs pl rows n bo arr tx log buf address msg fence first lo(dec_clock x)mid X).
destruct Old as((_&Active) &_).
destruct(Active child(proj1 Chain))as(prior&Reg&Fl&_);exists prior;exact(conj Reg Fl). }
pose proof(Yas _ _ _ _ At)as Cut;change(clock mid<=clock x-1)in Cut.
destruct Bx as(Sep&Bank&Joint).
split.
{ exact(Ygw3 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x mid ep en(path_mapped _(dec_clock x)_ _ Mx At) (Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid X Gx)Ge L Fit Before After Low Addr X ltac:(lia)Sep Bank Joint Ready Epi Test Same). }
split.
{ pose proof(YgrO bs pl rows n bo arr tx log buf msg fence first address lo mid ep(path_mapped _(dec_clock x)_ _ Mx At)L Before After Low Addr Epi)as Restore.
exact(YhC x mid en tx msg(YgX x mid tx msg X) (YhC mid ep en tx msg Restore(YgX ep en tx msg Same))). }
assert(Selected:Ytb x en child rec parent prev kind message rest).
{ destruct(Y0N start x ep en Bank Test Same H)as(c&r&p&v&tag&m&tail&Target).
pose proof Target as((A&B&Sp) & (_&_&T0&M0) &_).
pose proof Chain as(Ev&Rc&Sc).
rewrite Ev in A;injection A as<-;rewrite Rc in B;injection B as<-.
pose proof(YmQ x child rec _ Sc _ Sp)as Eq;injection Eq as<- <- <-.
destruct Link as(_&_&T1&M1).
rewrite T1 in T0;injection T0 as<-;rewrite M1 in M0;injection M0 as<-;exact Target. }
split;[exact Selected|].
split.
{ exact(YhWj start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x mid ep en child rec parent prev kind message rest(path_mapped _(dec_clock x)_ _ Mx At) (Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid X Gx)Ge L Fit Before After Low Addr X ltac:(lia)Sep Bank Joint Ready Epi Test Same Selected). }
split.
{ intro Kind.
destruct(Ygw2 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x mid ep en(path_mapped _(dec_clock x)_ _ Mx At) (Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid X Gx)Ge L Fit Before After Low Addr X ltac:(lia)Sep Bank Joint Ready Epi Test Same)as[(Entry&Live)|(r&Rc&Two)].
{ exact Entry. }
rewrite Cur in Rc;injection Rc as<-;rewrite Tag in Two;exfalso;apply Kind;now injection Two. }
destruct Ready as(_&_&Saved&_).
split;[|exact JointRows].
apply(proj1(Saved rec parent(ex_intro _ child(ex_intro _ rec(ex_intro _((parent,prev)::rest) (conj Chain(or_introl eq_refl))))))).
Qed.
End Cleanup.
End Qc7I.
Module Qc7J.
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
Import QuV QI5 Qdl QbZ Qup QXj QcE QZ Qaa QaG QN Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YhWm(before s:state 64 HostMemory.HostMemory)start bs tx msg fence first child rec parent prev message rest:Yb4 start before ->Yk4 before s ->Ygc before s tx msg ->Ycb before s bs tx msg fence first ->YcA bs tx msg fence first before child ->Yl before child 112=panSem.Word message ->Ytb before s child rec parent prev(n2w 2)message rest ->YcA bs tx msg fence first s child/\Yl s child 112=panSem.Word message/\ Yv8 s child rec.
Proof.
intros Bank Protection Calls Pass Loc Msg Return.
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
assert(ExS:Yv8 s child rec).
{ destruct Ex as(b&cap&top&B&K&T&H).
exists b,cap,top;rewrite !WordKeep by lia;rewrite Keys by(cbn;tauto);auto. }
exact(conj LocS(conj(eq_trans(WordKeep 112 ltac:(lia))Msg)ExS)).
Qed.
End Qc7J.
Module Qc7K.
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
Import QI5 Qbh5 Q2k Qno QbkC QA1 Qbh0 Qdl QbZ Qup Qbgz QXj QbjR Qbgh QcE QZ QT QU Qcs QtL Qan QaE QQ QPW Qba Qai QJ Qab Qbv QN QG QdZ QjO Qbh4 Qc7J.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YhWn(head s z:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result:Prop:=let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@Yh2 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in exists sn mid u last,reached finish_body s YcH sn/\Yj sn=Yj s/\ Ya sn(strlit "kind")(n2w 2) /\Ya sn(strlit "child")child/\Ya sn(strlit "msg")message/\ evaluate(YcH,sn)=(None,mid) /\ G mid/\mapped mid/\Ygc s mid tx msg/\Yr0 s mid bs tx msg/\ (forall a,w2n rec<=w2n a ->Ygkk child a ->memory mid a=memory s a) /\ (forall name,List.In name[strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->FLOOKUP(globals mid)name=FLOOKUP(globals s)name) /\ (Yl mid child 160<>panSem.Word(n2w 0) \/ (Yl mid child 160=panSem.Word(n2w 0) /\returned_deposit s sn mid child message/\Live mid/\YDC mid child rec bs tx msg/\ YFR s mid bs tx msg fence first)) /\ reached finish_body s YeJ u/\ Ya u(strlit "child")child/\Ya u(strlit "kind")(n2w 2) /\Ya u(strlit "msg")message/\ Yj u=Yj(YfY mid parent prev) /\ evaluate(YeJ,u)=(Some result,last) /\Yj last=Yj z/\ Ya u(strlit "child_mark")(load_table(memory s)rec 48) /\ Ya u(strlit "child_mem_mark")(load_table(memory s)rec 56) /\ YKO s u parent prev bs tx msg fence first.
Theorem YhWo input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@Yh2 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->Yaj bs tx ->Yb4 start before ->Yk4 before s ->Ygc before s tx msg ->Ycb before s bs tx msg fence first ->YcA bs tx msg fence first before child ->Yl before child 112=panSem.Word message ->YEE bs pl rows n bo arr tx log buf msg fence first s ->Ytb before s child rec parent prev(n2w 2)message rest ->mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address -> ((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->evaluate(finish_body,s)=(Some result,z) ->YhWn head s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass Loc Msg Parked Return M Gs Ls Fit Low Addr Flow Run.
destruct(classic(YS8 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result))as[Normal|Failed].
2:{ destruct(Ygl9 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address before s z child rec parent prev message result rest M Gs Ls Fit Before After Low Addr Parked Return Flow Run)as(en&mid&Site&Frame&Kind&Ch&Ms&Pre&_&_&Next).
destruct(Next Failed)as(Gm& (High&Keys) &Records&Flag&Pres&Replay&u&last&Rest).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Frame;exact M).
exists en,mid,u,last;do 6(split;[assumption|]).
refine(conj Gm(conj(YI _ _ _ _ Pre Me) (conj(YhC s en mid tx msg(YgX s en tx msg Frame)Records) (conj(YBX s en mid bs tx msg(YAX s en bs tx msg Frame)Replay) (conj _(conj _(conj(or_introl Flag)Rest))))))).
- intros q I Away;rewrite<- (f_equal memory Frame:memory en=memory s).
destruct Return as(_&_&_&_&Bottom&_);exact(High q ltac:(lia)Away).
- intros key I;rewrite(Keys key I),(f_equal globals Frame:globals en=globals s);reflexivity. }
destruct(YhWm before s start bs tx msg fence first child rec parent prev message rest Bank Protection Calls Pass Loc Msg Return)as(LocS&MatchS&ExS).
destruct(YgrL input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order LocS MatchS ExS Parked Return Normal)as(mid&u&last& (sn&Site&Frame&Kind&Ch&Ms&Pre&Ret) &Kept&Dom&Grow&Gm&Lm&Cm&Zero&Mm&Records&Replay&Upper&Globals&Rest).
exists sn,mid,u,last;do 6(split;[assumption|]).
exact(conj Gm(conj Mm(conj Records(conj Replay(conj Upper(conj Globals(conj(or_intror(conj Zero(conj Ret(conj Lm(conj Cm Kept)))))Rest))))))).
Qed.
End Qc7K.
Module Qc7L.
Import alignment.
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
Import QcD Qb56 QbWw Qbxj QbSh QFa QbWt Qas QbRL Qap QfB QaG QaE Qx7 QN Qau Qdu Qae Qby Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section CatchPacket.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 F=>Yge x bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhWp(en u:state 64 F)ev rec:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YH ev ->YF en ev ->YF u ev ->YcG u ev rec ->memaddrs u=memaddrs en ->be u=be en -> (forall k,List.In k storage_keys ->FLOOKUP(globals u)k=FLOOKUP(globals en)k) -> (forall p,w2n p+8<=scratchStart ->memory u p=memory en p) -> (forall p,YR4 ev rec p ->memory u p=memory en p) ->Good en ->Good u.
Proof.
intros Before After Fr A Ev Packet D B0 Keep Words Band((Logs&Active) &Clear&Capacity).
destruct(YhHO en u ev rec Fr Packet Band)as(Alloc&Header).
assert(J:forall k,List.In k rollback_counter_keys ->FLOOKUP(globals u)k=FLOOKUP(globals en)k)by(intros k I;apply Keep;right;apply in_or_app;now right).
assert(Keys:forall k,List.In k Ynv ->FLOOKUP(globals u)k=FLOOKUP(globals en)k)by(intros k I;apply Keep;right;apply in_or_app;now left).
assert(HeapStep:forall hp,Yn en hp ->aligned 3 hp ->w2n hp<=w2n Yy ->table_heap_frame en u hp hp).
{ intros hp H Al Max;constructor;[exact H|unfold Yn;rewrite Keys by(cbn;tauto);exact H|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B0|].
intros;apply Words;change(w2n hp<=scratchStart)in Max;lia. }
assert(Id:forall e,YF u e ->e=ev).
{ intros e Ae;change(YF u ev)in Ev;unfold YF in Ae,Ev;rewrite Ev in Ae;now injection Ae. }
split;[split|split].
- intros e Ae;rewrite(Id e Ae);intros v d c S0 Data Size Small Heap.
destruct(Header v d c S0 Data Size)as(H1&H2&H3).
destruct(Logs ev A v d c H1 H2 H3 Small Heap)as(Floor&owns&R&Has).
split;[exact Floor|exists owns;split;[|exact Has]].
pose proof R as(hp&_&_&_&H&Al&Max&_).
exact(YuI en u bs tx msg fence first owns hp hp R(HeapStep hp H Al Max)).
- intros e Ae;rewrite(Id e Ae).
destruct(YN6 en en ev bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo(Active ev A))as(L&Rows&Sep).
refine(Y8k u ev bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L _ _).
+pose proof Rows as(prior& (rn&_&_&_&_& (hp&old&fresh&warm&H&Al&Max&_) &_) &_).
exact(YxN en u hp hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rows(HeapStep hp H Al Max)J Before After).
+intros r I b len c k Hit;exact(Sep r I b len c k(Alloc b len Hit)).
- intros e Ae;rewrite(Id e Ae);intros(ws&item&b&len&c&k& (hp&H&Al&Max&Low&R) &Hit&Rest).
apply(Clear ev A);exists ws,item,b,len,c,k;refine(conj _(conj(Alloc b len Hit)Rest)).
exists hp;split;[unfold Yn in H;rewrite Keys in H by(cbn;tauto);exact H|].
refine(conj Al(conj Max(conj Low(Yjd u en hp hp ws item R(N.le_refl _)_(eq_sym D) (eq_sym B0)_)))).
+symmetry;apply Keep;now left.
+intros b0 n0 p Seg Fit;symmetry;apply Words.
pose proof(Yl7 u hp ws item Low R b0 n0 Seg)as(_&_&End).
unfold YD in Fit;change(w2n hp<=scratchStart)in Max;lia.
- intros e Ae;rewrite(Id e Ae);intros v d S0 Data Size.
destruct(Header v d 1 S0 Data Size)as(H1&H2&H3);exact(Capacity ev A v d H1 H2 H3).
Qed.
End CatchPacket.
End Qc7L.
Module Qc7M.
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
Import QbWw Qbxj Qc7L QbWt Qa4 QzB Qaa Qap Qcf QfB QbI QaG QaE QQ QJ QN QcI.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section CatchPacket.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 F=>Yge x bs pl rows n bo arr tx log buf address msg fence first lo).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Local Example copy_registered:forallb(fun k=>call_global_check k(preserves_key k 8)YtP)storage_keys=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_registered:forallb(fun k=>call_global_check k(preserves_key k 8)Yj3)storage_keys=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_writes_checked:YqZ Yj3=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhWq(s t:state 64 F) (ev rec:word 64)r:mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YF t ev ->YcG t ev rec ->evaluate(Yj3,s)=(r,t) ->Good s ->Good t.
Proof.
intros M Fe Ev Et Packet Run Gi.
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
refine(YhWp bs pl rows n bo arr tx log buf address msg fence first lo s t ev rec Before After Fe Ev Et Packet Dom Be Keys _ _ Gi).
- intros;apply HK;lia.
- intros p H;apply HK;unfold YR4 in H;lia.
Qed.
End CatchPacket.
End Qc7M.
Module Qc7N.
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
Import QbmR Qc7M QbWw QA1 QE5 QCd Qag Qcu Qcs QtL QzB QfB QaG QaE QL2 QQ Qbu Qab QN QcL.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Local Abbreviation G:=(YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Layout:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation Good:=(fun x:S=>Yge x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Boundary:=(YCK bs pl rows n bo arr tx log buf address msg fence first lo start).
Local Abbreviation body:=(Qcs.finish_body).
Lemma YhWr u last result parent prev:mapped u ->YF u parent ->FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord prev) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(YeJ,u)=(Some result,last) ->~Good last -> (forall rv,result=panSem.Return rv ->exists y,Boundary y/\Yj y=Yj last) ->exists v o,evaluate(Yj4,u)=(o,v) /\~Good v/\ ((o=None/\evaluate(Yj3,v)=(Some result,last) /\exists rv,result=panSem.Return rv) \/ (o=Some result/\v=last/\exists exn,result=Exception(strlit "EvmErr")exn)).
Proof.
intros M A Cur Before After Flow Run Bad Packet.
destruct(Yb6j u last _(proj1 M)Run)as(Evr&Cvr).
change(evaluate(Seq Yj4 Yj3,u)=(Some result,last))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Yj4,u))as[[q|]v]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv& ->)|(exn& ->)].
+exfalso;exact(YiM Yj4 eq_refl _ _ _ Prefix).
+exists last,(Some(Exception(strlit "EvmErr")exn));split;[exact Prefix|split;[exact Bad|]].
right;split;[reflexivity|split;[reflexivity|now exists exn]].
- pose proof(YI _ _ _ _ Prefix M)as Mv.
destruct Flow as[(rv& ->)|(exn& ->)].
2:{ exfalso;exact(YnA Yj3 ltac:(unfold Ynh;cbn[List.In];tauto)v last exn(proj1 Mv)Run). }
destruct(Packet rv eq_refl)as(y& (((((e&r&tail&root&stack&Live&Nest&Spill&_) &Inv) &_) &_) &_) &Y).
pose proof(proj1 Live)as(Act&Rc&_);unfold YF in Act.
rewrite(f_equal(@globals 64 _)Y:globals y=globals last),Evr in Act.
rewrite(f_equal(@globals 64 _)Y:globals y=globals last),Cvr,Cur in Rc;injection Rc as<-.
unfold YF in A;rewrite A in Act;injection Act as<-.
destruct(YaK _ _ _ Nest)as((Fr&_) &_).
pose proof(proj1 Live)as(Ay&Cy&_).
destruct(Inv parent prev tail(conj Ay(conj Cy Spill)))as((l&_& (Fy&_) &_) &_).
assert(Full:YcG last parent prev)by(change(YcG(Yj last)parent prev);rewrite<-Y;exact Fy).
assert(Ev:YF v parent).
{ unfold YF;rewrite(Yao _ _(proj1 active_writer_table)(Yj4,u)(proj1 M)dispatch_before_release_check None v Prefix);exact A. }
assert(Et:YF last parent)by(unfold YF;rewrite Evr;exact A).
exists v,None;split;[exact Prefix|split].
+intro Ok;apply Bad;exact(YhWq bs pl rows n bo arr tx log buf address msg fence first lo Before After v last parent prev _ Mv Fr Ev Et Full Run Ok).
+left;split;[reflexivity|split;[exact Run|now exists rv]].
Qed.
End Cleanup.
End Qc7N.
Module Qc7O.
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
Import Qc7N QbmR QbxT QbWx QbWw Qbxj QA1 Qbxk Qbxn QE5 QZ Qag QU QXI Qcu Qcs QtL QzB Qcf QbI QaG QaE QL2 QQ Qbu QvD QJ Qab QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Local Abbreviation G:=(YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Layout:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation Good:=(fun x:S=>Yge x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Boundary:=(YCK bs pl rows n bo arr tx log buf address msg fence first lo start).
Local Abbreviation body:=(Qcs.finish_body).
Local Example release_writes_checked:YqZ Yj3=true.
Proof. vm_compute;reflexivity. Qed.
Definition YhWs en s child parent prev:Prop:=exists p x v o,Yj x=Yj s/\Ya x(strlit "child")child/\ ((Yl s child 160<>panSem.Word(n2w 0) /\p=YjW) \/ (Yl s child 160=panSem.Word(n2w 0) /\p=YxR)) /\ reached body en p x/\evaluate(p,x)=(o,v) /\ (o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) /\ ~Good v/\return_view v parent prev.
Lemma YhWt en s last result parent prev child empty:mapped s ->YF s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->reached body en YeJ s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(YeJ,s)=(Some result,last) ->~Good last -> (forall rv,result=panSem.Return rv ->exists y,Boundary y/\Yj y=Yj last) ->return_view last parent prev ->YhWs en s child parent prev.
Proof.
intros M A Cur K Child Empty At Before After Result Dispatch Bad Packet View.
destruct(YhWr start bs pl rows n bo arr tx log buf msg fence first packet address s last result parent prev M A Cur Before After Result Dispatch Bad Packet)as(t&r&Run&Lost&Cases).
pose proof Run as Prefix.
assert(Flow:r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)).
{ destruct Cases as[(H&_)|(-> &_&exn& ->)];[now left|right;now exists exn]. }
destruct(YhGu body en s t child empty r At K Child Empty Run Flow)as(p&v&C&CasesP&Site&Arm&Frame).
exists p,(set_var(strlit "empty")(ValWord empty)s),v,r.
refine(conj eq_refl(conj C(conj CasesP(conj Site(conj Arm(conj Flow(conj _ _))))))).
- intro Ok;apply Lost;exact(Yw3 bs pl rows n bo arr tx log buf address msg fence first lo v t Frame Ok).
- refine(YhHW v last parent prev _ View).
intros q Obs;rewrite<-(f_equal(@memory 64 _)Frame:memory t=memory v).
destruct Cases as[(-> &Release&rv&Return)|(_& -> &_)];[|reflexivity].
destruct(Packet rv Return)as(y& (((((e&rec&tail&root&stack&Live&Nest&_) &_) &_) &_) &_) &Y).
pose proof(proj1 Live)as(Act&_);unfold YF in Act,A.
destruct(Yb6j s last _(proj1 M)Dispatch)as(Evr&_).
rewrite(f_equal(@globals 64 _)Y:globals y=globals last),Evr,A in Act;injection Act as<-.
destruct(YaK _ _ _ Nest)as(((_&Roof&_) &_) &_).
change scratchEnd with 2965299200 in Roof.
assert(Ev:YF t parent).
{ unfold YF;rewrite(Yao _ _(proj1 active_writer_table)(Yj4,s)(proj1 M)dispatch_before_release_check None t Run);exact A. }
pose proof(YI _ _ _ _ Run M)as Mt.
refine(Yh0 Yj3 t q(proj1 Mt)_(Yj3,t)(reached_root _ _)release_writes_checked _ last Release).
destruct Yaxb as(Calls&Glob&Checked).
apply(YDT _ _ _ _ _ _(proj1 Mt)Ev(YA1 _ _ Glob)(Yx9 _ _ Calls)Checked).
intros i[<-|[]]Eq.
unfold YhHP,YR4 in Obs;rewrite Eq,(proj1 WORD_ADD_0)in Obs;lia.
Qed.
End Cleanup.
End Qc7O.
Module Qc7P.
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
Import QbWw Qbxj Qc7L QbWt Qa4 QzB Qaa Qap Qcf QfB QbI QaG QaE QQ QJ QN QSh QcI.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section CatchPacket.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 F=>Yge x bs pl rows n bo arr tx log buf address msg fence first lo).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Local Example copy_registered:forallb(fun k=>call_global_check k(preserves_key k 8)YtP)storage_keys=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_registered:forallb(fun k=>call_global_check k(preserves_key k 8)Yj3)storage_keys=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_writes_checked:YqZ Yj3=true.
Proof. vm_compute;reflexivity. Qed.
  Lemma YhWu(x s t:state 64 F) (ev rec:word 64)r:mapped x ->YH ev ->YF x ev ->YF s ev ->YF t ev ->YcG t ev rec ->w2n rec+104<=w2n ev ->Yyr x scratchStart(w2n rec) ->evaluate(YtP,x)=(None,s) ->evaluate(Yj3,s)=(r,t) ->Good x ->Good t.
Proof.
intros Mx Fe Ex Ev Et Packet Gap Range Copy Run Gi.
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
assert(Keys:forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(YbU _ _(YbM _ 8)_((proj1(forallb_forall _ _))release_registered _ Kk)s t _(proj1 M)Run). }
refine(YhWp bs pl rows n bo arr tx log buf address msg fence first lo x t ev rec Before After Fe Ex Et Packet(eq_trans Dom Dx) (eq_trans Be Bx)_ _ _ Gi).
- intros k I;rewrite Keys by exact I.
exact(YbU _ _(YbM _ 8)_((proj1(forallb_forall _ _))copy_registered _ I)x s _(proj1 Mx)Copy).
- intros;rewrite HK by lia;apply K;now left.
- intros p H;unfold YR4 in H;rewrite HK by lia;apply K;right;lia.
Qed.
End CatchPacket.
End Qc7P.
Module Qc7Q.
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
Import Qc7N QbmR Qc7P QbWw QA1 QE5 QCd Qag QU Qcs QtL QzB Qmt QfB QaE QL2 QQ QAJ Qbu QvD QJ Qab QN QCo QSh Qbxn QbyF Qcu QaG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Local Abbreviation G:=(YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Layout:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation Good:=(fun x:S=>Yge x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Boundary:=(YCK bs pl rows n bo arr tx log buf address msg fence first lo start).
Local Abbreviation body:=(Qcs.finish_body).
Definition YhWv en s parent(prev:word 64):Prop:=exists p u o,(p=YjW \/p=YlG) /\reached body en p s/\ evaluate(p,s)=(o,u) /\(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) /\ ((~Good u/\return_view u parent prev) \/ (o=None/\~Yyr u scratchStart(w2n prev))).
Lemma YhWw en s last result parent prev kind:mapped s ->YF s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached body en YeJ s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(YeJ,s)=(Some result,last) ->~Good last -> (forall rv,result=panSem.Return rv ->exists y,Boundary y/\Yj y=Yj last) ->return_view last parent prev ->YhWv en s parent prev.
Proof.
intros M A Cur K NC At Before After Result Dispatch Bad Packet View.
destruct(YhWr start bs pl rows n bo arr tx log buf msg fence first packet address s last result parent prev M A Cur Before After Result Dispatch Bad Packet)as(t&r&Run&Lost&Cases).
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
assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) -> ((~Good u/\return_view u parent prev) \/ (o=None/\~Yyr u scratchStart(w2n prev))) ->YhWv en s parent prev).
{ intros u o Pick OK Fail;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn& ->)];discriminate Pick];pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm.
- exists YjW,u,o;exact(conj(or_introl eq_refl)(conj Arm(conj Pick(conj OK Fail)))).
- exists YlG,u,o;exact(conj(or_intror eq_refl)(conj Arm(conj Pick(conj OK Fail)))). }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
- injection Run as<- <-.
destruct Cases as[(E&_)|(_&Eq&_)];[discriminate E|subst last].
exact(Transfer u(Some q)Pick Flow(or_introl(conj Lost View))).
- refine(Transfer u None Pick(or_introl eq_refl)_).
destruct Flow as[->|(exn& ->)].
2:{ exfalso;exact(YnA YtP ltac:(unfold Ynh;cbn[List.In];tauto)u t exn(eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M))Run). }
destruct Cases as[(_&Release&rv& ->)|(E&_)];[|discriminate E].
destruct(classic(Yyr u scratchStart(w2n prev)))as[Range|No];[|right;auto].
destruct(Yb6j s last _(proj1 M)Dispatch)as(Evr&Cvr).
destruct(Packet rv eq_refl)as(y& (((((e&r&tail&root&stack&Live&Nest&Spill&_) &Inv) &_) &_) &_) &Y).
pose proof(proj1 Live)as(Act&Rc&_);unfold YF in Act.
rewrite(f_equal(@globals 64 _)Y:globals y=globals last),Evr in Act.
rewrite(f_equal(@globals 64 _)Y:globals y=globals last),Cvr,Cur in Rc;injection Rc as<-.
unfold YF in A;rewrite A in Act;injection Act as<-.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 Live)as(Ay&Cy&_).
destruct(Inv parent prev tail(conj Ay(conj Cy Spill)))as((l&_& (Fy&_) &_) &_).
assert(Full:YcG last parent prev)by(change(YcG(Yj last)parent prev);rewrite<-Y;exact Fy).
assert(Ev:YF t parent).
{ unfold YF;rewrite(Yao _ _(proj1 active_writer_table)(Yj4,s)(proj1 M)dispatch_before_release_check None t Prefix);exact A. }
assert(Et:YF last parent)by(unfold YF;rewrite Evr;exact A).
assert(Eu:YF u parent).
{ unfold YF;rewrite(Yao _ _(proj1 active_writer_table)(choice,s)(proj1 M)ltac:(vm_compute;reflexivity)None u Pick);exact A. }
left;split.
2:{ refine(YhHW u last parent prev _ View).
exact(YhII u t last parent prev _(YI _ _ _ _ Pick M)Fr Ev Gap Range Run Release). }
intro Ok;apply Bad.
exact(YhWu bs pl rows n bo arr tx log buf address msg fence first lo Before After u t last parent prev _(YI _ _ _ _ Pick M)Fr Eu Ev Et Full Gap Range Run Release Ok).
Qed.
End Cleanup.
End Qc7Q.
Module Qc7R.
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
Import QbWv QbS0 Qas QZ QbRL Qc8 QaG QPW Qab Qnc QN Qdu.
Open Scope N_scope.
Local Opaque Yi evaluate.
Lemma YhWx {F}(s u:state 64 F)child rec parent previous kind message bs pl rows n bo arr tx log buf address msg fence first lo:Yg8o bs pl rows n bo arr tx log buf msg fence first s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Yju s rec parent previous kind message ->YF s child ->YF u parent ->Yj u=Yj(YfY s parent previous) ->packet_live u u parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo ->active_log_packet u bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros(Joint&c&r&par&prev&kind0&m&Stack&Link&Kind&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&C&Pk&Logs&Floor&Old)Cur(Pa&Pr&Ki&Ms)Act New Frame Safe.
pose proof Stack as(Ev&Rc&_);unfold YF in Ev,Act;rewrite Act in Ev;injection Ev as<-.
rewrite Cur in Rc;injection Rc as<-.
pose proof Link as(P0&P8&_);rewrite Pa in P0;injection P0 as<-;rewrite Pr in P8;injection P8 as<-.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs _ _)Frame).
assert(Mem:memory u=memory s)by exact(f_equal(@memory _ _)Frame).
assert(Unique:forall e,YF u e ->e=parent).
{ intros e H;unfold YF in H,New;rewrite New in H;now injection H. }
split;intros e E;rewrite(Unique e E);[|exact Safe].
intros l data cap Slot Data Cap Small Cold.
unfold Yl in Slot,Data,Cap;rewrite Mem in Slot,Data,Cap.
destruct(Old l data cap Slot Data Cap Small Cold)as(Fit&owns&Rt&O).
split;[exact Fit|exists owns;split;[|exact O]].
apply(Yji s u bs tx msg fence first owns Rt Dom(f_equal(@be 64 F)Frame)).
- intros k InK;rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfY s parent previous)).
unfold YfY;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Ynv in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity.
- intros;now rewrite Mem.
Qed.
End Qc7R.
Module Qc7S.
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
Import QbmR QbWw QA1 QbS0 Qup Qby1 Qbmf Qbxn Q9a QbOt Qb5 Qas QZ QU QzB Qc8 QfB QbJ QaG QbD QrX QaE QQ QL9 QPW QAJ QvD QY5 Qab QtD Qey QN Qdu QdU Qby2 QE5 QbWt QbWv QbWu Qby5 QbOw Qby7 Qbxl Qbxu Qae QbmS QcD.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:S=>Yge x bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YhWy(start:S)kb(u:S)parent previous:Prop:=storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb/\ YcG u parent previous/\ (YgLp u parent msg \/ ~YfzX u).
Theorem YhWz(start head x s u v:S)child rec parent previous kind message rest p o cell dir floor packet stop kb:let builder:=BuilderKeyBuffer buf in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in YCK bs pl rows n bo arr tx log buf address msg fence first lo start x ->YaC x child rec((parent,previous)::rest) ->Yk4 x s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->G s ->Yg8o bs pl rows n bo arr tx log buf msg fence first s ->YF s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Yju s rec parent previous kind message ->w2n child+280<=w2n previous ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yj u=Yj(YfY s parent previous) ->Ya u(strlit "child")child -> (p=YjW \/p=YlG) ->evaluate(p,u)=(o,v) -> (o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->return_view v parent previous ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->active_log_packet u bs pl rows n bo arr tx log buf address msg fence first lo -> ~Good v ->(exists ws item,Yay x ws item/\Yay s ws item) ->YLG x parent msg/\YhWy start kb u parent previous.
Proof.
intros builder G Bx Chain Prot Before After M Gs(Joint&c&r&par&prev&kind0&m&Stack&Link&Kind&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&C&Pk&Logs&Floor&_)Act Cur(Pa&Pr&Ki&Ms)Ahead Pl Bo Frame Ch Which Arm Flow ViewEnd Layout Active Lost Caches.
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
pose proof(YgLi start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After s u parent previous Frame Layout)as Lu.
enough(BadStart:YgLp u parent msg \/ ~YfzX u).
{ exact(conj(Ygvi x s u parent previous msg Prot Frame Caches(proj1(proj1 Iu))Fr Pu BadStart) (conj Lu(conj Pu BadStart))). }
destruct(classic(YgLp u parent msg))as[Conflict|Clear];[now left|right].
destruct(classic(YfzX u))as[Capacity|Small];[exfalso|exact Small].
assert(Gu0:Good u).
{ refine(conj Active(conj _ Capacity)).
intros ev E;pose proof(proj1(proj1 Iu))as A;unfold YF in E,A.
rewrite A in E;injection E as<-;exact Clear. }
destruct Which as[->| ->].
- destruct(Ygw8 s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow)as(a&c&Roll&Account&Tail&Mc&Bc&Ic&FC).
destruct(YhHw start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After s u a c child parent Joint Act Mu Ch Fr(proj1(proj1 Ic))View Lu Roll Account)as(La&Lc).
exfalso;apply Lost.
pose proof(YhI1 start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After s u a c child parent previous Joint Act Mu Ch Fr Low Gap Parent Iu Bu Zero Pu View Lu La Roll Account Gu0)as Ok.
destruct Lc as(ws&item&L&_&_&_&_& (Cache&_) &_).
exact(YhHv c v YAM parent previous o bs pl rows n bo arr tx log buf address msg fence first lo Before After(or_introl eq_refl)Mc Fr Low Gap Bc Ic FC Tail Flow ViewEnd(ex_intro _ ws(ex_intro _ item Cache))Ok).
- destruct(Ygw9 head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu(YXy s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Arm Flow)as(c&Succ&Tail&Mc&Bc&Ic&FC).
destruct(YhHx start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After u c child parent previous Mu Fr Above Ch Iu Cu Pu(YXy s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Active Lu Succ)as[Lc|Conflict];[|contradiction].
assert(Bad:~Good c).
{ intro Ok;apply Lost.
destruct Lc as(ws&item&L&_&_&_&_& (Cache&_) &_).
exact(YhHv c v YuE parent previous o bs pl rows n bo arr tx log buf address msg fence first lo Before After(or_intror eq_refl)Mc Fr Low Gap Bc Ic FC Tail Flow ViewEnd(ex_intro _ ws(ex_intro _ item Cache))Ok). }
destruct(YhI4 start u c child parent previous bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Mu Fr Above Ch Iu Cu Pu(YXy s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Lu Succ(proj1(proj1 Ic))Gu0 Bad)as(hp&Hhp&Missing).
apply Missing.
refine(YhHS u c hp child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu(YXy s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Succ Capacity Hhp _).
destruct(proj1(proj1(proj2 Iu)))as(h&_&_&_&Ptr&Al&Max&_).
unfold Yn in Hhp,Ptr;rewrite Hhp in Ptr;injection Ptr as<-.
exact(YhHh u c parent previous hp child Mu Fr Above(proj1(proj1 Iu))Ch Hhp Max Al Pu Succ).
Qed.
End Return.
End Qc7S.
Module Qc7T.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbSz Qbin QM7 Qbc7 QbcC QE5 QbmU Qbn2 QOs QmM QeY QaF Qcm FrameIterationWork QbS QaG QVL Qx8 QQ Qbu Qbc Qay Qb4 QDv QlP QJ Qab Qaj Q6B QY QN Q8y QG Qao.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem YhX0 input ctxt s0 clock0(x t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb r p k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock clock0 s0 in let s:=dec_clock x in reached QG.entry_call start YR s ->mapped x ->Yw9 start x bs tx msg fence first ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->evaluate(YR,s)=(None,t) ->source_work YA YR s=Some k ->Yzf t r p ->Y0S x t pl bs msg r p ->YsD s t k Ygp5.
Proof.
intros D start s At M(((ev&rec&tail&root&stack&Live&Nest&Spill&_) &_) &_) (ws&item&_&_&_&_&Loc& (Cache&_) &_)Run Work Edge Bad.
pose proof(proj1 Live)as(Ev&Cur&_).
pose proof Cache as(hp&H&A&Max&_).
destruct(classic(YbS s t k))as[Finish|Go];[now left|right].
destruct(Ym9 s t k(proj1 M)Run Work)as[Finish|(pc&u&op&j&Pc&Fetch&Call&Grade&End&Cost)];[contradiction|].
set(en:=Ybp(YaZ s)pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj(Yk6 YR s s t k pc(proj1 M)(reached_root _ _)Run Work Go Pc) (conj Call(conj End _))))).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcS x ev rec Live)as Low.
assert(Fail:Ye6 en op ->YdX en u ev rec ->False).
{ intros Price Bank.
assert(Bt:YdX x t ev rec).
{ refine(YsT x u t ev rec _ Bank).
change(Qaj.Yx(Yj t)=Qaj.Yx(Yj u));now rewrite End. }
refine(Ygwl x t ev rec tail root stack r p pl bs msg(conj Ev(conj Cur Spill))Nest(proj1(proj1 Bt))(proj2 Bt)_ Edge Bad).
change(cache_step x(Yj t)pl bs msg);rewrite End.
exact(Ygwm en u ev rec hp ws item pl bs msg op Cache Loc H Price Fetch M Fr Low Gap(proj1 Live)Call). }
assert(No:~(w2n op=53 \/exists c,w2n op=YHN c)).
{ intro Test.
assert(Price:Ye6 en op)by(left;right;right;right;destruct Test as[Hit|Hit];[now left|right;now left]).
apply(Fail Price).
change(eval en Yar=Some(ValWord(n2w(w2n op))))in Fetch.
destruct Test as[Data|(c&Jump)].
- rewrite Data in Fetch.
exact(YfLC input ctxt s0 clock0 en u ev rec D(reached_trans _ _ _ _ _ _ At(Yk6 YR s s t k pc(proj1 M)(reached_root _ _)Run Work Go Pc))Fetch M Fr Gap Live Call).
- rewrite Jump in Fetch;exact(YfKC c en u ev rec Fetch M Fr Gap Live Call). }
split.
- destruct(YrB(w2n op))eqn:C;[|exact(YgCB op C)].
exfalso;apply(Fail(or_introl(YfLF op C))).
exact(Ye2F en u ev rec hp(w2n op)C Fetch M Fr Low Gap H Max Live Call).
- split.
+intro E;exact(Fail(or_intror(or_introl E))(Yfet en u ev rec op E Fetch M Fr Gap Live Call)).
+split.
2:{ exact(conj(fun E=>No(or_introl E))(conj(fun E=>No(or_intror(ex_intro _ false E)))(fun E=>No(or_intror(ex_intro _ true E))))). }
intro Short;apply(Fail(or_intror(or_intror Short))).
destruct Short as(other&Active&Test);unfold YF in Active;change(YF x other)in Active.
unfold YF in Active,Ev;rewrite Ev in Active;injection Active as<-.
exact(Yg2l en u ev rec op M Fr Gap Live Test Fetch Call).
Qed.
End Qc7T.
Module Qc7U.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QAx Qhr Qbin Qbio Qbir Qe5 QmB QbSG Qbc7 QbcC QE5 QbWs Qbn7 QbmU Qbn2 QcE Qag QZl QmM QeY QaF FrameIterationWork QbS QaG QaE QQ QWY Qmb Qbu Qbc Qhq QJ Qab Qaj QY QN QG Qae QVr Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem YhX1 input ctxt s0 k(x t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb r p j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped x ->reached QG.entry_call start YR(dec_clock x) ->FLOOKUP(globals x)YeE=Some(ValWord kb) ->YZ x ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n pl+64<=w2n bs ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo x ->Yb4 start x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yzf t r p ->Y0S x t pl bs msg r p ->YsD(dec_clock x)t j Ygp7 ->YsD(dec_clock x)t j YgpG.
Proof.
intros D start M At Key Arena Before After PL((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &_) &_) &Pre&_)BufHead Layout Edge Bad[Finish|(pc&op&u&Pc&Fetch&Site&Call&End&Other)];[now left|right].
set(en:=Ybp(YaZ(dec_clock x))pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj(conj Other _)_)))))).
all:pose proof(proj1 Live)as(Ev&Cur&_);destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_);pose proof(YcS x ev rec Live)as Low;pose proof(reached_trans _ _ _ _ _ _ At Site)as Hit;change(eval en Yar=Some(ValWord(n2w(w2n op))))in Fetch;intro Test.
all:assert(Fail:YdX en u ev rec ->cache_step en u pl bs msg ->False)by(intros Bank Keep;assert(Bt:YdX x t ev rec)by(refine(YsT x u t ev rec _ Bank);change(Yx(Yj t)=Yx(Yj u));now rewrite End);refine(Ygwl x t ev rec tail root stack r p pl bs msg(conj Ev(conj Cur Spill))Nest(proj1(proj1 Bt))(proj2 Bt)_ Edge Bad);change(cache_step x(Yj t)pl bs msg);rewrite End;exact Keep).
- destruct(Ygp9 input ctxt s0 k en u ev rec(w2n op)bs pl rows n bo arr tx log buf address msg fence first lo kb D Hit Test Fetch M Fr Gap Live(owned_packet_frame x en _ _ _ _ _ eq_refl Pre) (Yj6 start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)Key Call)as(ws&item&Cache&Late).
apply Fail.
+destruct Test as[E|E];rewrite E in Fetch.
*exact(YWI input ctxt s0 k en u ev rec(n2w 64)D Hit ltac:(vm_compute;reflexivity)Fetch M Fr Gap Live Call).
*exact(YfSw input ctxt s0 k en u ev rec D Hit Fetch M Fr Gap Live Call).
+destruct Layout as(w&q&_&_&_&_&Loc& (Old&_) &_).
destruct(live_cache_unique en ws item w q Cache Old)as(-> & ->).
pose proof Cache as(h&H&_).
exists h,ws,item,item;split;[exact H|split;[exact Cache|split;[exact Loc|split;[intros X Away _;exact Away|exact Late]]]].
- destruct BufHead as(e&a0&tl&rt&st&L&_&_&_&_&Buf&_).
pose proof(proj1(proj1 L))as E;unfold YF in E,Ev;rewrite Ev in E;injection E as Eq;subst e.
destruct Pre as(_& (_&_&_&_&_&_&_&BT&TF&FM&_) &_).
destruct Layout as(ws&item&_&_&PW&_&Loc& (Cache&_) &_).
pose proof Cache as(hp&H&_).
pose proof Hit as HitSite;clear Hit.
assert(Facts:YdX en u ev rec/\ (forall key,List.In key[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals u)key=FLOOKUP(globals en)key) /\ forall a,w2n a+8<=scratchStart ->memory u a=memory en a).
{ destruct Test as[Hit|(rev&Hit)];rewrite Hit in Fetch.
- exact(conj(YfM2 en u ev rec Fetch M Fr Gap Live Buf Arena Call) (proj2(YfMS en u ev rec Fetch M Fr Low Gap(proj1 Live)Buf Arena Call))).
- exact(conj(YfO0 input ctxt s0 k en u rev ev rec D HitSite Fetch M Fr Gap Live Buf Arena Call) (proj2(YfNy input ctxt s0 k en u rev ev rec D HitSite Fetch M Fr Low Gap Live Buf Arena Call))). }
destruct Facts as(Bank&Keys&Keep).
apply(Fail Bank).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
refine(Ygx4 en u hp ws item pl bs msg ltac:(lia)ltac:(lia)Cache Loc H _ _ Dom Be _).
+unfold Yn;rewrite Keys by(cbn;tauto);exact H.
+exact(Yao _ _(proj1 ws_pointer_after_init) (Yz,en) (proj1 M)eq_refl _ _ Call).
+intros a _;apply Keep.
Qed.
End Qc7U.
Module Qc7V.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qhr Qbir Qbis QfY Qeb QmB Qbc7 QbhB QbcC QE5 Qbn7 QbmU Qbn2 QcE Qag Qaw QmM QeY Qan QaF FrameIterationWork QbS QaG Qmq QQ Qbu Qbc QJ Qab Qaj QY QN QG Qae Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem YhX2 input ctxt s0 k(x t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb r p j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->mapped x ->reached QG.entry_call start YR(dec_clock x) ->YZ x ->YlF x ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo x ->Yb4 start x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yzf t r p ->Y0S x t pl bs msg r p ->YsD(dec_clock x)t j YgpG ->YsD(dec_clock x)t j YgpI.
Proof.
intros D start M Mx At Arena Meter Sponge PL((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &_) &_) &Pre&_)BufHead(ws&item&_&_&PW&_&Loc& (Cache&_) &_)Edge Bad[Finish|(pc&op&u&Pc&Fetch&Site&Call&End&Other)];[now left|right].
set(en:=Ybp(YaZ(dec_clock x))pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
destruct(classic(Ynd en(w2n op)))as[Test|No].
2:{ destruct(YgEY en(w2n op)No(YgpJ _ _ Other))as[In|(_&Fail)];[exact In|].
exfalso;exact(proj2(proj2(Ysc x en Meter eq_refl))_ Fail). }
exfalso.
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcS x ev rec Live)as Low.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Hit.
destruct BufHead as(e&r0&tl&rt&st&L&_&_&_&_&Buf&_).
pose proof(proj1(proj1 L))as E;unfold YF in E,Ev;rewrite Ev in E;injection E as Eq;subst e.
change(eval en Yar=Some(ValWord(n2w(w2n op))))in Fetch.
destruct Pre as(_& (_&_&_&_&_&_&_&BT&TF&FM&_) &_).
pose proof Cache as(hp&H&_&Max&_).
pose proof(YVU start en M(Yaa guestAst _ s0 D)Hit)as KR.
destruct(YgEV input ctxt s0 k en u(w2n op)ev rec hp D Hit Test KR Mx Arena Live Buf Fetch Fr Low Gap H Max Call)as(_&Keys&Keep).
destruct(YglZ input ctxt s0 k en u(w2n op)ev rec D Hit Test(proj2 Other)KR Mx Arena Live Buf Fetch Fr Low Gap Call)as(Bank&_).
assert(Bt:YdX x t ev rec).
{ refine(YsT x u t ev rec _ Bank).
change(Yx(Yj t)=Yx(Yj u));now rewrite End. }
refine(Ygwl x t ev rec tail root stack r p pl bs msg(conj Ev(conj Cur Spill))Nest(proj1(proj1 Bt))(proj2 Bt)_ Edge Bad).
change(cache_step x(Yj t)pl bs msg);rewrite End.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
refine(Ygx3 en u hp ws item pl bs msg ltac:(lia)ltac:(lia)Cache Loc H _ _ Dom Be _).
- unfold Yn;rewrite Keys by(cbn;tauto);exact H.
- exact(Yao _ _(proj1 ws_pointer_after_init) (Yz,en) (proj1 Mx)eq_refl _ _ Call).
- intros a A Bound;apply Keep;lia.
Qed.
End Qc7V.
Module Qc7W.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qlu Qe5 Qeb Qzk QbSK QmB QbYz Qbc7 Qbgs Qbj0 Qbe4 QbcC Qbj2 QbhN QE5 QbWs Qbn3 QbmU Qbn2 QbmW QcE Qas QZ QT Qaw QZl QmM Qco QaF Qaa FrameIterationWork QaG Qah QaE QoL QQ Qbc QwM Qai QJ Qab QY QN QG QdB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem YhX3 input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in YeD s ->reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock sys ->w2n log+YP<=w2n tx ->Yb7 s tx ->FLOOKUP(globals s)YeE=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo s ->YfD bs pl rows n bo arr tx log builder msg fence first s ->eval s Yar=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) ->Ygwn s t pl bs msg.
Proof.
intros D start main builder Copy Root Site U P Cut After Fields Key Kpl PL Layout(((B&Xs) &Chain) &_) (Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf)Fetch Call.
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
pose proof(proj1 Se)as Ee.
unfold YF in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Qaw.Yaa guestAst _ s0 D)as Base.
assert(Align:Yiq s ev rec).
{ split;[exact Live|].
specialize(Copy ev Ev);unfold YzO in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybx s ev 32)A). }
assert(Watch:forall i,i=72 \/i=80 ->YdX s t ev rec/\Yfz s t bs tx msg fence first/\Yl t rec i=Yl s rec i).
{ intros i Choice;destruct(Yz5 ev rec i Fr Gap Choice)as(Unt&Hand).
set(a:=(rec+n2w i)%w).
assert(OffR:w2n a=w2n rec+i)by(apply Yq;pose proof(w2n_lt ev);lia).
assert(Slot:saved_slot ev rec a)by(split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]).
assert(Clear:YWn ev rec a).
{ refine(conj Slot(conj Unt(conj(proj1 Slot)_))).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
split;intro Q;apply(f_equal w2n)in Q;rewrite Yq in Q by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(Ygly input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb a D M Base Root Site Cut U P After Fr Gap Lo Align Fields Key Kpl PL Layout Fetch Call Clear Hand(YJ7 s ev rec a _ Slot(conj Live eq_refl))). }
destruct(Watch 72(or_introl eq_refl))as((Xt&Obs) &_).
intros q v Edge.
refine(Ygwl s t ev rec tail root stack q v pl bs msg(conj Ev(conj Cur Spill))N(proj1 Xt)Obs _ Edge).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&_).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
destruct(proj1(proj1(proj2 X)))as(tab&keys&nodes&ord&max&size&stride&Name&_).
assert(O:YeP s ev(ev+n2w 88)%w)by(left;exists tab;split;[exact Name|now left]).
destruct(YGF s root stack ev rec tail l hp N X Hp Hi _ O ltac:(rewrite Off by lia;lia))as(Cls&Hand&Unt&Rx&Cell).
assert(Skip:(ev+n2w 88)%w<>(ev+n2w 32)%w/\(ev+n2w 88)%w<>(ev+n2w 40)%w).
{ split;intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia. }
destruct(Ygvp input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb _ D M Base Root Site Cut U P After Fr Gap Lo(proj1 Live)Fields Key Kpl PL Layout Fetch Call(conj Cls(conj Unt(conj Rx Skip)))Hand Cell)as((ws&item&Old&Late) &_).
destruct Layout as(w&z&_&_&_&_&Loc& (Cache&_) &_).
destruct(live_cache_unique s ws item w z Old Cache)as(-> & ->).
exists hp,ws,item,item;split;[exact Hp|split;[exact Old|split;[exact Loc|split;[intros Z Away _;exact Away|exact Late]]]].
Qed.
Theorem YhX4 input ctxt s0 k sys lower(x t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb r p j:let s:=dec_clock x in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yb7 s tx ->FLOOKUP(globals s)YeE=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo x ->Yb4 start x ->YfD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->YlF x ->Yzf t r p ->Y0S x t pl bs msg r p ->YsD s t j YgpY ->YsD s t j Ygpb.
Proof.
intros s D start main Sys At U P Time Before After Fields Key Kpl PL Layout Sep Bank Live Fuel Edge Bad Pending.
refine(Ygwp x t j pl bs msg r p YgpY(fun v=>v=93)Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Cut:lower<=clock sys).
{ destruct(evaluate(main,sys))as[o fin]eqn:R0;cbn in Time;pose proof(evaluate_clock _ _ _ _ R0);lia. }
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(YhX3 input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D(proj1(Ysc x en Fuel Eq))Sys(reached_trans _ _ _ _ _ _ At Site)U P Cut After _ _ Kpl PL(Yj6 start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout) (YB0 start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq(YtZ start x en Eq Le Bank)Sep) (YpY bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live)Fetch Call).
- change(Yb7(Yj en)tx);rewrite Eq;exact Fields.
- rewrite(f_equal globals Eq:globals en=globals s);exact Key.
Qed.
End Qc7W.
Module Qc7X.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qlu QI5 QCm QbcG QbSK QmB QbgI QbkR Qbc7 Qbgs Qbj4 QbhP QbcC Qbj2 Qbbc QbhS QE5 QbWs Qbn3 QbmU Qbn2 QcE Qas QT QdX QmM Qan QaF Qaa FrameIterationWork QaG Qzs QaE QoL Qfp QtB Qai QJ Qab QY QN QG QdB.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Theorem YhX5 input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yb7 s tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo s ->YfD bs pl rows n bo arr tx log builder msg fence first s ->eval s Yar=Some(ValWord(n2w 71)) ->evaluate(Yz,s)=(None,t) ->Yfn bs tx msg fence first s ->Ygwn s t pl bs msg.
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
pose proof(YfT input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(proj1 Saved ev Ev)as PlaceEv.
destruct PlaceEv as(cm&target&Ptr&Tgt&TK&Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right].
change(w2n hp<=scratchStart)in Hi;lia. }
assert(W:forall a,(YWn ev rec a \/Ye0 ev rec a) ->Yfq ev rec a ->cellP s ev rec a(memory s a) ->Ygc s t tx msg/\YdX s t ev rec/\Yfz s t bs tx msg fence first/\memory t a=memory s a).
{ intros a Clear Hand Cell;destruct TK as[Sep|Resident].
- split.
+refine(proj2(proj1(YgW9 input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak D Root Site U P Time Floor Order N _ Lo J Ix L Fetch Call _(or_introl eq_refl)))).
exists cm,target;exact(conj Ptr(conj Tgt(conj Sep Place))).
+exact(Ygm1 input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak a D Root Site U P Time Floor Order N Lim Ptr Tgt Sep Lo J Ix L Fetch Call Clear Hand Cell).
- exact(Ygm5 input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak a D Root Site U P Time Floor Order N Lim Ptr Tgt Resident Fields Lo J Ix L Fetch Call Clear Hand Cell). }
destruct(YkK s ev rec 112 Fr Gap(proj1 X)eq_refl)as(Cls0&Hand0&Unt0&Rx0&Cell0).
assert(Clear0:Ye0 ev rec(ev+n2w 112)%w).
{ refine(conj Cls0(conj Unt0(conj Rx0 _))).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
split;intro Q;apply(f_equal w2n)in Q;rewrite !Yq in Q by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(W _(or_intror Clear0)Hand0 Cell0)as(_& ((Xt&_) &Obs) &_).
pose proof(proj1(Ygrf input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak first(n2w 0)address lo L0 ws item kb D Root Site U P Time Floor Order Before After N Lim Ptr Tgt TK Fields Lo J Ix L Work Prefix LiveRows Fetch Call))as Ct.
intros q v Edge.
refine(Ygwl s t ev rec tail root stack q v pl bs msg(conj Ev(conj Cur Spill))N Xt Obs _ Edge).
exists hp,ws,item,item;split;[exact Hp|split;[exact(proj1 Prefix)|split;[exact Loc|split;[intros Z Away _;exact Away|exact(proj1 Ct)]]]].
Qed.
Theorem YhX6 input ctxt s0 k sys lower(x t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo kb r p j:let s:=dec_clock x in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yb7 x tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo x ->Yb4 start x ->YfD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->Yfn bs tx msg fence first x ->Yzf t r p ->Y0S x t pl bs msg r p ->YsD s t j Ygpb ->YsD s t j saved_self_left.
Proof.
intros s D start main Sys At U P Time Floor Fields Before After Layout Sep Bank Live Read Edge Bad Pending.
refine(Ygwp x t j pl bs msg r p Ygpb(fun v=>v=71)Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(YhX5 input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D Sys(reached_trans _ _ _ _ _ _ At Site)U P Time Floor _ Before After(Yj6 start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout) (YB0 start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq(YtZ start x en Eq Le Bank)Sep) (YpY bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live)Fetch Call(Yox bs tx msg fence first x en Eq Read)).
change(Yb7(Yj en)tx);rewrite Eq;exact Fields.
Qed.
End Qc7X.
Module Qc7Y.
Import QA1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qeb Qzk QbSK QmB QA1 Q8D QbgI QbkV Qup Qbc7 Qbj4 QbcC Qbj6 Qov Qbar QE5 QbWs Qbn3 QbmU Qbn2 QcE Qas QT QZl Qan QzU Qco QaF FrameIterationWork QaG QaE QoL QQ Qai QJ QY QN QG Qaz QdZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Theorem YhX7 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 HostMemory=>Yks x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo s ->YeD s ->YfD bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybe start pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n(YE bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yar=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->G s ->FLOOKUP(globals s)YeE=Some(ValWord kb) ->Yfn bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ygwn s t pl bs msg.
Proof.
intros D start G builder Live main M Base U P Sys Site Time(((Bank&Xs) &Chain) &_)Copy(Ix& (child&r&a&b&Fr&Lo&Gap&St&L) &_)Sponge Nib PL B After O BA Low KeyGap Early Fetch Call Before Key Target Layout.
destruct Bank as(ev&rec&tail&root&stack&Exec&N&Spill&_).
pose proof(proj1 Exec)as(Ev&Cur&_).
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
pose proof Layout as(ws&cache&items&Work&PW&Placed&Loc&Prefix&Sep&Rows).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
assert(Align:Yiq s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold YzO in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybx s ev 32)A). }
destruct(YES s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Target ev E))as(cm&target&Ptr&Cell&SlotSafe&Account).
assert(LocalG:YbG s bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s).
{ exact(conj(proj1 Before)(conj(proj1(proj2 Before))(fun _ _=>eq_refl))). }
destruct(Ygrn input ctxt s0 k lower sys s s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b ws kb cache items cm target D M Base Sys Site Time U P Sponge Nib(ex_intro _ _ Site) (or_intror Early)PL KeyGap After O BA Low Fr Gap Align L Key(or_introl SlotSafe)Ptr Cell Account Work PW Placed Loc Prefix Sep Rows LocalG Fetch Call)as(_&_&RowsT&Pt&next&Ct&GapT&LocT&Carry).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&_).
pose proof(layout_head_cache start s bs pl rows n bo arr tx log buf address msg fence first lo kb Key Layout)as CacheHead.
destruct(YgEh input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower D M Base Sys Site Fr Gap Align L Time U P CacheHead Fetch Call)as((Xt&Obs) &_).
intros q v Edge.
refine(Ygwl s t ev rec tail root stack q v pl bs msg(conj Ev(conj Cur Spill))N(proj1 Xt)Obs _ Edge).
exists hp,ws,cache,next;exact(conj Hp(conj(proj1 Prefix)(conj Loc(conj(Carry hp Hp)(proj1 Ct))))).
Qed.
Theorem YhX8 input ctxt s0 k lower sys head x t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb r p j:let s:=dec_clock x in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 HostMemory=>Yks x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YR s ->lower<=clock(snd(evaluate(main,sys))) ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo x ->Yb4 start x ->YlF x ->YfD bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybe start pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n(YE bs)+64<=w2n log ->w2n kb+128<=w2n pl ->G x ->FLOOKUP(globals s)YeE=Some(ValWord kb) ->Yfn bs tx msg fence first x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yzf t r p ->Y0S x t pl bs msg r p ->YsD s t j saved_self_left ->YsD s t j Ygpg.
Proof.
intros s D start G builder Live main M Base U P Sys At Time Sep Bank Fuel Joint SP Nib PL B After O BA Low KeyGap Early Before Key Ready Layout Edge Bad Pending.
refine(Ygwp x t j pl bs msg r p saved_self_left(fun v=>v=84)Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(YhX7 input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb D M Base U P Sys(reached_trans _ _ _ _ _ _ At Site)Time(YB0 start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq(YtZ start x en Eq Le Bank)Sep) (proj1(Ysc x en Fuel Eq)) (YpY bs pl rows n bo arr tx log builder msg fence first s en Eq Joint)SP Nib PL B After O BA Low KeyGap Early Fetch Call(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en Eq Before)_(Yox bs tx msg fence first x en Eq Ready) (Yj6 start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After Eq Layout)).
rewrite(f_equal globals Eq:globals en=globals s);exact Key.
Qed.
End Qc7Y.
Module Qc7Z.
Import Qc1 Qd4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qbi2 Qbkd Qbkf Qbi7 Qbkx Qbkz Qbam QbaA QbWx QbWw QbcG Qeb Qzk QbSK QmB QbX9 QA1 Q8D QbgI Qbkg Qup QbOx Qbc7 QbcC Qbj6 Qbj8 Qba2 QbOK QE5 QbWs Qbn3 QbmU Qbn2 QqS QcE Qas QT QZl QdM Qan QzU QbRL Qmj Qco QaF Qaa FrameIterationWork QbJ QaG QaE QoL QQ Qbu Qai QJ Qec Qey QY QN QG Qaz QdZ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Theorem YhX9 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 HostMemory=>Yks x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YaC s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->YeD s ->YfD bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->(exists p,reached main sys p head) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n(YE bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->G s ->FLOOKUP(globals s)YeE=Some(ValWord kb) ->YgC s tx ->Yb0 s bs tx ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->Yz8 s ev msg bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->Ygwn s t pl bs msg.
Proof.
intros D start G builder Live main M Base U P Sys Site Time Chain N X C Copy(Ix& (child&r&a&b&Fr&Lo&Gap&St&L) &_)Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout((Res&Pack) &Clear&Capacity).
pose proof Layout as(ws&cache&initial&Work&PW&Placed&Loc&Prefix&Sep0&Rows0).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
assert(Align:Yiq s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold YzO in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybx s ev 32)A). }
destruct(YgU0 s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix)Target)as(cm&target&Ptr&Cell&SlotSafe&Lookup).
destruct Target as(pm&addr&Ep&Ec&K0&_).
rewrite Ptr in Ep;injection Ep as<-;rewrite Cell in Ec;injection Ec as<-.
destruct(YkK s ev rec 112 Fr Gap(proj1 X)eq_refl)as(_&_&_&Lev&_).
assert(Off112:YNw ev(ev+n2w 112)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
cbn[List.In]in I;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YN6 s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(Pack ev E))as(L0&Live0&Safe).
destruct(Yfzu s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial L0 Rows0 Live0)as(items&Rows&Both).
assert(Sep:Yhz bs pl bo tx log msg fence items cache).
{ intros base len c width J Seg;apply(Sep0 base len c width);[|exact Seg].
destruct J as[J|[J|[J|[J|[J|[J|[J|(row&Hit&S)]]]]]]];try tauto.
do 7 right;exists row;exact(conj(proj1(Both row Hit))S). }
pose proof(Ygs7 s bs tx msg fence first ev rec tail C(Res ev E))as RX.
destruct(Ygsf input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target(YcF s ev)items ws cache(ev+n2w 112)%w D M Base Sys Site Time U P Sponge Nib OriginHead Early PL KeyGap After O BA Low Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0 Work PW Placed Loc Prefix Sep Rows Before Fetch Call RX(fun q I=>Safe q(proj2(Both q I)))Off112 ltac:(lia)Lev)as(Stt&_).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Limit&_).
destruct(Ygsh input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target ws cache initial(ev+n2w 112)%w D M Base Sys Site Time U P Sponge Nib OriginHead HeadPath Early PL KeyGap After O BA Low Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0 Work PW Placed Loc Prefix Sep0 Rows0 Before Fetch Call Off112 ltac:(lia)Lev)as(_&_&_&_&_&next&Ct&_&_&Carry).
intros q v Edge.
refine(Ygwl s t ev rec tail root stack q v pl bs msg Chain N Stt _ _ Edge).
2: { exists hp,ws,cache,next;exact(conj Hp(conj(proj1 Prefix)(conj Loc(conj(Carry hp Hp)(proj1 Ct))))). }
intros watch(Obs&Diff).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Bound:w2n rec<=w2n watch/\(w2n watch<w2n ev \/w2n ev+280<=w2n watch)).
{ destruct Obs as[(i&I& ->)|Hi];[rewrite Yq by(pose proof(w2n_lt ev);lia)|];lia. }
refine(proj2(YgUt input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target initial ws cache watch D M Base Sys Site Time U P Sponge Nib OriginHead Early PL KeyGap After ltac:(lia)BA ltac:(lia)Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0 Work PW Placed Loc Prefix Sep0 Rows0 Before Fetch Call _ ltac:(lia) (proj1 Bound) (conj _ Diff))).
all:intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite Off in Eq by lia;lia.
Qed.
Theorem YhXA input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 HostMemory=>Yks x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YaC s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->YeD s ->YfD bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->(exists p,reached main sys p head) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n(YE bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->G s ->FLOOKUP(globals s)YeE=Some(ValWord kb) ->YgC s tx ->Yb0 s bs tx ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->YgnZ s ev bs tx msg fence first ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->Ygwn s t pl bs msg.
Proof.
intros D start G builder Live main M Base U P Sys Site Time Chain N X C Copy(Ix& (child&r&a&b&Fr&Lo&Gap&St&L) &_)Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout((Res&Pack) &Clear&Capacity).
pose proof Layout as(ws&cache&initial&Work&PW&Placed&Loc&Prefix&Sep0&Rows0).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
assert(Align:Yiq s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold YzO in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybx s ev 32)A). }
pose proof Target as(pm0&addr0&P0&C0&K0&Linit).
destruct(YES s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (ex_intro _ pm0(ex_intro _ addr0(conj P0(conj C0(conj(or_intror K0)Linit))))))as(cm&target&Ptr&Cell&SlotSafe&Account).
rewrite Ptr in P0;injection P0 as<-;rewrite Cell in C0;injection C0 as<-.
destruct(YkK s ev rec 112 Fr Gap(proj1 X)eq_refl)as(_&_&_&Lev&_).
assert(Off112:YNw ev(ev+n2w 112)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
cbn[List.In]in I;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YN6 s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(Pack ev E))as(L0&Live0&Safe).
destruct(Yfzu s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial L0 Rows0 Live0)as(items&Rows&Both).
assert(Sep:Yhz bs pl bo tx log msg fence items cache).
{ intros base len c width J Seg;apply(Sep0 base len c width);[|exact Seg].
destruct J as[J|[J|[J|[J|[J|[J|[J|(row&Hit&S)]]]]]]];try tauto.
do 7 right;exists row;exact(conj(proj1(Both row Hit))S). }
pose proof(Ygs7 s bs tx msg fence first ev rec tail C(Res ev E))as RX.
destruct(Ygs3 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target(YcF s ev)items ws cache(ev+n2w 112)%w D M Base Sys Site Time U P Sponge Nib OriginHead Early PL KeyGap After O BA Low Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0 Work PW Placed Loc Prefix Sep Rows Before Fetch Call RX(fun q I=>Safe q(proj2(Both q I)))Off112 ltac:(lia)Lev)as(Stt&_).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Limit&_).
destruct(Ygs5 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target ws cache initial(ev+n2w 112)%w D M Base Sys Site Time U P Sponge Nib HeadPath Early PL KeyGap After O BA Low Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0 Work PW Placed Loc Prefix Sep0 Rows0 Before Fetch Call Off112 ltac:(lia)Lev)as(_&_&_&_&_&next&Ct&_&_&Carry).
intros q v Edge.
refine(Ygwl s t ev rec tail root stack q v pl bs msg Chain N Stt _ _ Edge).
2: { exists hp,ws,cache,next;exact(conj Hp(conj(proj1 Prefix)(conj Loc(conj(Carry hp Hp)(proj1 Ct))))). }
intros watch(Obs&Diff).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Bound:w2n rec<=w2n watch/\(w2n watch<w2n ev \/w2n ev+280<=w2n watch)).
{ destruct Obs as[(i&I& ->)|Hi];[rewrite Yq by(pose proof(w2n_lt ev);lia)|];lia. }
refine(proj2(Ygno input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target initial ws cache watch D M Base Sys Site Time U P Sponge Nib Early PL KeyGap After ltac:(lia)BA ltac:(lia)Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0 Work PW Placed Loc Prefix Sep0 Rows0 Before Fetch Call _ ltac:(lia) (proj1 Bound) (conj _ Diff))).
all:intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite Off in Eq by lia;lia.
Qed.
Theorem YhXB input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 HostMemory=>Yks x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YaC s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->YeD s ->YfD bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->(exists p,reached main sys p head) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n(YE bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->G s ->FLOOKUP(globals s)YeE=Some(ValWord kb) ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->Yfn bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->Ygwn s t pl bs msg.
Proof.
intros D start G builder Live main M Base U P Sys Site Time Chain N X C Copy Joint Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Older Above Packet Saved.
pose proof(proj1(proj1 X))as(E&_).
pose proof(proj2(proj2(proj1(proj1 Joint))))as Reads.
destruct(proj1 Saved ev E)as(pm&addr&Ptr&Cell& [K|K] &Place).
- refine(YhX9 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l D M Base U P Sys Site Time Chain N X C Copy Joint Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key(proj1(proj2 Saved))Reads Older Above Packet _).
exists pm,addr;auto.
- refine(YhXA input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l D M Base U P Sys Site Time Chain N X C Copy Joint Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key(proj1(proj2 Saved))Reads Older Above Packet _).
exists pm,addr;auto.
Qed.
Theorem YhXC input ctxt s0 k lower sys head x t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb r p j:let s:=dec_clock x in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 HostMemory=>Yks x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YR s ->lower<=clock(snd(evaluate(main,sys))) ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo x ->Yb4 start x ->YlF x ->YfD bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->(exists p,reached main sys p head) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n(YE bs)+64<=w2n log ->w2n kb+128<=w2n pl ->G x ->FLOOKUP(globals s)YeE=Some(ValWord kb) ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->Yge x bs pl rows n bo arr tx log buf address msg fence first lo ->Yfn bs tx msg fence first x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yzf t r p ->Y0S x t pl bs msg r p ->YsD s t j Ygpg ->YsD s t j Ygpj.
Proof.
intros s D start G builder Live main M Base U P Sys At Time Sep Bank Fuel Joint SP Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Before Key Older Above Stop Good Ready Layout Edge Bad Pending.
refine(Ygwp x t j pl bs msg r p Ygpg(fun v=>v=85)Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
destruct(YB0 start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq(YtZ start x en Eq Le Bank)Sep)as(((H&Xs) &C) &_).
destruct H as(ev&rec&tail&root&stack&Exec&N&Spill&_).
pose proof(proj1 Exec)as(Ev&Cur&_).
pose proof(conj Ev(conj Cur Spill))as Chain.
destruct(Xs ev rec tail Chain)as((l&X) &_).
refine(YhXB input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l D M Base U P Sys(reached_trans _ _ _ _ _ _ At Site)Time Chain N X(C ev rec tail Chain) (proj1(Ysc x en Fuel Eq)) (YpY bs pl rows n bo arr tx log builder msg fence first s en Eq Joint)SP Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en Eq Before)_ Older Above Stop(Yox bs tx msg fence first x en Eq Ready) (Yj6 start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After Eq Layout) (Yw3 bs pl rows n bo arr tx log buf address msg fence first lo x en Eq Good)).
rewrite(f_equal globals Eq:globals en=globals s);exact Key.
Qed.
End Qc7Z.
Module Qc7a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qhr QbU9 QcD QbTD QbTG QbWx QbUA QbWv Qe5 QbWw Qeb QbSK QmB Qbc7 Qbj9 QbcC Qbj8 QE5 QbWs Qbn3 QbmU Qbn2 QcE Qas Qag Qee Qco QaF FrameIterationWork QaG QbD QaE QQ Qbu Qbc Qac QJ Qab QY QN QG Qae Qar.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem YhXD(start x t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb r p j:let s:=dec_clock x in mapped start ->reached QG.entry_call start YR s ->YZ x ->Yge x bs pl rows n bo arr tx log buf address msg fence first lo ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo x ->Yb4 start x ->YlF x ->Yzf t r p ->Y0S x t pl bs msg r p ->YsD s t j Ygpj ->YsD s t j saved_log_left.
Proof.
intros s M At Ax Good La Before After Sep Bank Fuel Edge Bad Pending.
refine(Ygwp x t j pl bs msg r p Ygpj(fun v=>160<=v<=164)Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
pose proof(Yw3 bs pl rows n bo arr tx log buf address msg fence first lo x en Eq Good)as Head.
pose proof(Yj6 start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq La)as Layout.
assert(Arena:YZ en)by(change(YZ(Yj en));rewrite Eq;exact Ax).
pose proof(proj1(Ysc x en Fuel Eq))as Copy.
assert(Ready:YgHR en bs pl rows n bo arr tx log buf address msg fence first lo).
{ destruct(classic(YgHR en bs pl rows n bo arr tx log buf address msg fence first lo))as[Yes|No];[exact Yes|].
exfalso;apply(YgLw en bs pl rows n bo arr tx log buf address msg fence first lo(proj1 Head)(proj1(proj2 Head))).
refine(YgLs start en bs pl rows n bo arr tx log buf address msg fence first lo kb Layout _ No).
intro Scr;apply No;exact(YgHS en bs pl rows n bo arr tx log buf address msg fence first lo Scr). }
pose proof(reached_trans _ _ _ _ _ _ At Site)as R.
pose proof(path_mapped _ _ _ _ M R)as Men.
pose proof(YtZ start x en Eq Le Bank)as Bn.
destruct(YB0 start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq Bn Sep)as(((B&Xs) &_) & (P&Rt&_) &_).
destruct B as(ev&rec&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
destruct(YaK _ _ _ N)as((Fe&Gap&_) &_).
assert(Buf:Yad en ev).
{ destruct Bn as(e&rr&tl&rt&st&L' &_&_&_&_&Buf&_).
pose proof(proj1(proj1 L'))as E;unfold YF in E,Ev.
rewrite Ev in E;injection E as<-;exact Buf. }
destruct(Ywc en ev Buf Arena(Copy ev Ev))as(H32&H64&Gas&Align&_).
pose proof(Ybx en ev 16)as H16.
pose proof(ex_intro _ _(conj H32 Align):YdU en ev)as Al.
destruct(YgDJ start en u root stack ev rec tail l(w2n op)_ _ M R Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as((St&Obs) &_).
intros q v Park.
refine(Ygwl en u ev rec tail root stack q v pl bs msg(conj Ev(conj Cur Spill))N(proj1 St)Obs _ Park).
destruct Layout as(ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&Rows).
destruct Prefix as(Cache&Apart&KeyBuf&hp&old&fresh&warm&Lay&Sep0).
pose proof X as(_& (Act&_) &_&L88).
pose proof(YgHO en ev rec l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm ws item Act L88 Ev(proj1 Ready)Cache Lay)as Storage.
destruct(YgDR start en u root stack ev rec tail l(w2n op)_ _ hp _ Storage M R Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as(_&Bs&Ts&Keep&_&stop&Ptr&A&Bounds).
destruct(evaluate_invariants _ _ _ _ Call)as(D&_&Be&_).
exists hp,ws,item,item;split;[exact(proj1 Lay)|split;[exact Cache|split;[exact Loc|split;[intros F Away _;exact Away|]]]].
destruct Cache as(h&H&_&_&Low&C).
pose proof(proj1 Lay)as H0;unfold Yn in H,H0;rewrite H0 in H;injection H as<-.
exists stop;split;[exact Ptr|split;[exact A|split;[exact(proj2 Bounds)|split;[exact Low|]]]].
refine(Yjd en u hp stop ws item C(proj1 Bounds)_ D Be _).
- exact(Yao _ _(proj1 ws_pointer_after_init) (Yz,en)(proj1 Men)eq_refl _ _ Call).
- intros base len a Region Fit;apply Keep;right;exists base,len;auto.
Qed.
End Qc7a.
Module Qc7b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbl5 Qblb Qb8m QbWx Qe5 QbWw QbSK QmB QbiZ Qbif QbgI Qbc7 QbjC Qbj9 QbcC QE5 QbWs Qbn3 QbmU Qbn2 QcE Qas QT Qan QaF FrameIterationWork QbS QaG Qah Qzs QaE QoL QtB QQ Qbc Qac Qai QJ Qab QY QN QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem YhXE input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ysm msg tx s ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfD bs pl rows n bo arr tx log builder msg fence first t ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo s ->YfD bs pl rows n bo arr tx log builder msg fence first s ->eval s Yar=Some(ValWord(n2w 255)) ->evaluate(Yz,s)=(None,t) ->Yfn bs tx msg fence first s ->Ygwn s t pl bs msg.
Proof.
intros D start main builder Root Site U P Time Floor Before After Orders Good Layout Post(((B&Xs) &Chain) &_) (Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf)Fetch Call Saved.
pose proof(proj1(proj1 Good))as Res.
pose proof Saved as(Loc&Marks&_).
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
pose proof(proj1 Se)as Ee.
unfold YF in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfT input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(Ygop input ctxt s0 k main sys s t start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower D Root U P Ms Site Fetch(conj N(conj J(conj(conj St L)Ix))) (Loc ev Ev)Order Floor Time Layout Orders Marks(Res ev Ev)Call)as(Pres&Et&Ct&Keep).
destruct(Ygob input ctxt s0 k main sys s t start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower D Root U P Ms Site Fetch(conj N(conj J(conj(conj St L)Ix))) (Loc ev Ev)Order Floor Time Layout Orders Marks(Res ev Ev)Call)as((Msg&Mark) &_&Slot&High).
destruct Post as(_& (et&rt&atab&ktab&_&_&_&Stt&Tables&_&Links) &_).
pose proof Stt as(Epost&Cpost&_).
unfold YF in Et,Epost;rewrite Et in Epost;injection Epost as Eq;subst et.
rewrite Ct in Cpost;injection Cpost as Eq;subst rt.
intros q v Edge.
refine(Ygwl s t ev rec tail root stack q v pl bs msg(conj Ev(conj Cur Spill))N Stt _ _ Edge).
- intros a([(i&I& ->)|HiA] &Diff);[|exact(High _ HiA)].
apply Keep;split;[left;exists i;split;[lia|reflexivity]|exact Diff].
- pose proof(Ygtp s bs pl rows n bo arr tx log buf address msg fence first lo kb input ctxt s0 k sys t lower root stack ev rec tail l aa ak D Root Site U P Time Floor Before After Orders Marks Good Layout(conj N(conj J(conj(conj St L)Ix))) (Loc ev Ev)Order Fetch Call)as Step.
destruct(Ygsr s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Good Ev)as(ws&item&items&Placed&Gap0&Common&Prefix).
pose proof(proj2(Step ws item items Placed Gap0 Common Prefix))as PostCache.
destruct Layout as(w&row&_&_&_&_&Position&Original&_).
destruct(live_cache_unique s ws item w row(proj1 Prefix)(proj1 Original))as(-> & ->).
exists hp,ws,item,item;refine(conj Hp(conj(proj1 Original)(conj Position(conj _(proj1 PostCache))))).
intros F Away _;exact Away.
Qed.
Theorem YhXF input ctxt s0 k sys lower(x t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb r p j:let s:=dec_clock x in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yfn bs tx msg fence first s ->Ysm msg tx s ->Yge s bs pl rows n bo arr tx log buf address msg fence first lo ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock t) ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yb4 start s ->YfD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->Yzf t r p ->Y0S x t pl bs msg r p ->YsD s t j saved_log_left ->YsD s t j Ygpp.
Proof.
intros s D start main Sys At U P Time Floor Ready Orders Good Before After Layout Post Sep Bank Live Edge Bad[Finish|(pc&op&u&Pc&Fetch&Site&Call&End&Other)];[now left|right].
set(en:=Ybp(YaZ s)pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Hit.
unfold w2w in Fetch;rewrite Hit in Fetch.
refine(YhXE input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D Sys(reached_trans _ _ _ _ _ _ At Site)U P Time Floor Before After(Y8f msg tx s en eq_refl Orders) (Yw3 bs pl rows n bo arr tx log buf address msg fence first lo s en eq_refl Good) (Yj6 start s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout) (YpY bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock t)u(eq_sym End)Post) (YB0 start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(YtZ start s en eq_refl(N.le_refl _)Bank)Sep) (YpY bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en eq_refl Live)Fetch Call(Yox bs tx msg fence first s en eq_refl Ready)r p(Ygwo t u r p(eq_sym End)Edge)_).
destruct Bad as[No|[(ev&Act&Fail)|Fail]].
- left;intro E;exact(No(Ygwo en x r p eq_refl E)).
- right;left;exists ev;split;[exact Act|].
intro Hi;apply Fail;intros q Above;rewrite(f_equal memory End:memory t=memory u);exact(Hi q Above).
- right;right;intro Keep;apply Fail;change(cache_step x(Yj t)pl bs msg);rewrite End;exact Keep.
Qed.
End Qc7b.
Module Qc7c.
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
Import QbmR QbmZ Qbmb Qbmj Qbma Qno QbWx QbWw QA1 QbgI Qup QE5 QbmU Qbn5 Qbmi QZ Qcs FrameIterationWork QaI QaE QQ Qac QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Local Abbreviation G:=(YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Layout:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation Good:=(fun x:S=>Yge x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Boundary:=(YCK bs pl rows n bo arr tx log buf address msg fence first lo start).
Local Abbreviation body:=(Qcs.finish_body).
Theorem YhXG x y r p:mapped x ->G x ->Layout x ->Layout y ->Good x ->Boundary x ->Yfn bs tx msg fence first x ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->w2n bs<=w2n fence ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->evaluate(YR,dec_clock x)=(None,y) ->~cache_step x y pl bs msg ->Ygwv(dec_clock x)y r p msg(fun _ _=>True) ->Ygwv(dec_clock x)y r p msg(fun en z=>YgwG en z pl bs/\ exists ptr,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord ptr) /\Yl en ptr 16=panSem.Word(n2w 2)).
Proof.
intros Mx Gx Cx Cy GoodX Bx Ready Fit Before After Low Addr Fence Pl Bo Iter NoCache(mid&ep&en&z&result&At&X&Epi&Test&Same&Hit&Run&Exit&Tail&_&Park&Damage).
exists mid,ep,en,z,result;do 9(split;[assumption|]);split;[|exact(conj Park Damage)].
pose proof(Yw3 bs pl rows n bo arr tx log buf address msg fence first lo x(dec_clock x)eq_refl GoodX)as Old.
destruct(Ygw0 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb x mid ep en Mx Gx Cx Bx Old Fit Before After Low Addr X Epi Test Same)as(Me&Ge&Ce&H&R&Cache&Rows).
assert(Write:YgwG en z pl bs).
{ refine(YgwH start x y en z bs pl rows n bo arr tx log buf address msg fence first lo kb Mx Iter Cx Cy Cache _ NoCache).
intros q End;apply Tail.
destruct(proj1(proj1(proj1(proj2(proj2 Bx)))))as(hp&_&_&_&_&_&Cap&BT&TF&FM&MF&FH&_).
change(w2n hp<=scratchStart)in Cap;lia. }
split;[exact Write|].
destruct Rows as(child&rec&parent&prev&kind&message&rest&Chain&Link&Nk&Ahead&Cur&Tag&JointRows).
destruct(classic(kind=n2w 2))as[->|Kind];[exists rec;auto|].
destruct(Ygw1 start bs pl rows n bo arr tx log buf msg fence first packet address x en child rec _ parent prev kind message Bx H Chain Link)as(Act&LinkEn).
exfalso;refine(YgwI bs pl rows n bo arr tx log buf address msg fence first lo start head x en z child rec parent prev kind message rest result cell dir floor packet stop kb Bx Chain H Before After Me Ge _ Act Cur LinkEn Ahead Fence Pl Bo Ce Kind _ Run Write).
2:{ destruct Exit as[(rv&T&_)|E];[left;now exists rv|now right]. }
assert(L:Yh2 bs pl rows n bo arr tx log buf address msg fence first lo mid).
{ apply(YzM bs pl rows n bo arr tx log buf address msg fence first lo(dec_clock x)mid X).
destruct Old as((_&Active) &_).
destruct(Active child(proj1 Chain))as(prior&Reg&Fl&_);exists prior;exact(conj Reg Fl). }
pose proof(Yas _ _ _ _ At)as Cut;change(clock mid<=clock x-1)in Cut.
destruct Bx as(Sep&Bank&Joint).
destruct(Ygw2 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x mid ep en(path_mapped _(dec_clock x)_ _ Mx At) (Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid X Gx)Ge L Fit Before After Low Addr X ltac:(lia)Sep Bank Joint Ready Epi Test Same)as[(Entry&Live)|(ptr&Rc&Two)].
- exact Entry.
- rewrite Cur in Rc;injection Rc as<-;rewrite Tag in Two;exfalso;apply Kind;now injection Two.
Qed.
End Cleanup.
End Qc7c.
Module Qc7d.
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
Import QbmR QbmZ Qbmc Qbh5 Qbmn Qno QbWx QbWw QA1 Qbh0 QbgI Qup Qbmf QXj QE5 QbmU Qbn5 Qbmi Qc7c QZ Qcs Qaa FrameIterationWork QaI QaE QQ Qac QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Local Abbreviation G:=(YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Layout:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation Good:=(fun x:S=>Yge x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Boundary:=(YCK bs pl rows n bo arr tx log buf address msg fence first lo start).
Local Abbreviation body:=(Qcs.finish_body).
Definition YhXH x en z:Prop:=YgwG en z pl bs/\ exists child rec parent prev message result rest,Ytb x en child rec parent prev(n2w 2)message rest/\ YEE bs pl rows n bo arr tx log buf msg fence first en/\ evaluate(body,en)=(Some result,z) /\ YS8 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address en z child rec parent prev message result.
Theorem YhXI x y r p:mapped x ->G x ->Layout x ->Layout y ->Good x ->Boundary x ->Yfn bs tx msg fence first x ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->w2n bs<=w2n fence ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->evaluate(YR,dec_clock x)=(None,y) ->~cache_step x y pl bs msg ->Ygwv(dec_clock x)y r p msg(fun _ _=>True) ->Ygwv(dec_clock x)y r p msg(YhXH x).
Proof.
intros Mx Gx Cx Cy GoodX Bx Ready Fit Before After Low Addr Fence Pl Bo Iter NoCache Lost.
destruct(YhXG start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb x y r p Mx Gx Cx Cy GoodX Bx Ready Fit Before After Low Addr Fence Pl Bo Iter NoCache Lost)as(mid&ep&en&z&result&At&X&Epi&Test&Same&Hit&Run&Exit&Tail& (Write&ptr&Rc&Two) &Park&Damage).
exists mid,ep,en,z,result;do 9(split;[assumption|]);split;[|exact(conj Park Damage)].
pose proof(Yw3 bs pl rows n bo arr tx log buf address msg fence first lo x(dec_clock x)eq_refl GoodX)as Old.
destruct(Ygw0 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb x mid ep en Mx Gx Cx Bx Old Fit Before After Low Addr X Epi Test Same)as(Me&Ge&Ce&H&R&Cache&Rows).
split;[exact Write|].
destruct(Y0N start x ep en(proj1(proj2 Bx))Test Same H)as(child&rec&parent&prev&kind&message&rest&Target).
pose proof Target as(Chain&Link&Nk&Fc&Rlo&Rhi&Ahead&Fr&Gap&Act&Cur&Lk).
rewrite Cur in Rc;injection Rc as<-;rewrite(proj1(proj2(proj2 Lk)))in Two;injection Two as ->.
assert(Flow:(exists rv,result=panSem.Return rv) \/exists ex,result=Exception(strlit "EvmErr")ex).
{ destruct Exit as[(rv&T&_)|E];[left;now exists rv|now right]. }
pose proof(Ygw7 start x en en child rec parent prev rest bs pl rows n bo arr tx log buf address msg fence first lo Bx Chain H eq_refl Fr)as Bank0.
assert(L:Yh2 bs pl rows n bo arr tx log buf address msg fence first lo mid).
{ apply(YzM bs pl rows n bo arr tx log buf address msg fence first lo(dec_clock x)mid X).
destruct Old as((_&Active) &_).
destruct(Active child(proj1 Chain))as(prior&Reg&Fl&_);exists prior;exact(conj Reg Fl). }
pose proof(Yas _ _ _ _ At)as Cut;change(clock mid<=clock x-1)in Cut.
destruct Bx as(Sep&Bank&Joint).
pose proof(Ygw3 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x mid ep en(path_mapped _(dec_clock x)_ _ Mx At) (Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid X Gx)Ge L Fit Before After Low Addr X ltac:(lia)Sep Bank Joint Ready Epi Test Same)as Entry.
exists child,rec,parent,prev,message,result,rest;refine(conj Target(conj Entry(conj Run _))).
apply NNPP;intro Fail.
assert(Le:Yh2 bs pl rows n bo arr tx log buf address msg fence first lo en).
{ destruct Ce as(w&t&ls&_&_&_&_&_&_&prior& (rn&State) &Floor).
exists prior;split;[now exists rn,ls|exact Floor]. }
pose proof(YgwP x en z head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address child rec parent prev message result rest Me Ge Le Fit Before After Low Addr Bank0 Entry Target Flow Run Fail)as Keep.
destruct Write as(ws&item& (hp&_&_&_&Base&_) &Early&Tab&EndTab&Bad).
unfold sourceBase in Base.
destruct Bad as[Change|(i&I&Change)];apply Change;unfold Yl;apply Keep;try(cbn in I);rewrite Yq by(pose proof(w2n_lt bs);lia);lia.
Qed.
End Cleanup.
End Qc7d.
Module Qc7e.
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
Import QI5 QbmR QbmZ QbcD QbkG Qno QbWx Qe5 QbWw Qbn1 QA1 QbgI Qbmf QE5 Qbn5 Qc7d QZ QT Qan Qaa FrameIterationWork QaE QQ Qba Qbc Qac Qai QJ QY QN QG QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhXJ input ctxt s0 k lower sys head pre t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let lo:=w2n packet+96 in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YR(dec_clock pre) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->Yaj bs tx ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre ->storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb ->YCK bs pl rows n bo arr tx log buf address msg fence first lo start pre ->Yfn bs tx msg fence first pre ->Yge pre bs pl rows n bo arr tx log buf address msg fence first lo ->forall r p,~Ygwv(dec_clock pre)t r p msg(YhXH head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address pre).
Proof.
intros D start main lo M0 Base Sys SysIter U P Time PL Before After Output Array Height SP Nib OriginHead StorageOrder Fit Low Addr Pl Bo G Layout Bx Ready GoodX r p(mid&ep&en&z&result&At&X&Epi&Test&Same&Hit&Run&Exit&Tail&Q&Park&Damage).
destruct Q as(Write&child&rec&parent&prev&message&ret&rest&Target&Entry&Finish&Normal).
rewrite Run in Finish;injection Finish as<-.
pose proof Target as(Chain&Link&Nk&Fc&Rlo&Rhi&Ahead&Fr&Gap&Act&Cur&Lk).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Sys)SysIter)as Mp.
pose proof(Yw3 bs pl rows n bo arr tx log buf address msg fence first lo pre(dec_clock pre)eq_refl GoodX)as Old.
destruct(Ygw0 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb pre mid ep en Mp G Layout Bx Old Fit Before After Low Addr X Epi Test Same)as(Me&Ge&Ce&H&R&Cache&Rows).
pose proof(Ygw7 start pre en en child rec parent prev rest bs pl rows n bo arr tx log buf address msg fence first lo Bx Chain H eq_refl Fr)as Bank0.
assert(Flow:(exists rv,result=panSem.Return rv) \/exists ex,result=Exception(strlit "EvmErr")ex).
{ destruct Exit as[(rv&T&_)|E];[left;now exists rv|now right]. }
destruct Layout as(w&t0&items&Work0&_&_&_&_&_&prior& (rn&Data) &Base0).
assert(L:Yh2 bs pl rows n bo arr tx log buf address msg fence first lo pre).
{ exists prior;split;[now exists rn,items|exact Base0]. }
pose proof(YgrO bs pl rows n bo arr tx log buf msg fence first address lo mid ep(path_mapped _ _ _ _ Mp At) (YzM bs pl rows n bo arr tx log buf address msg fence first lo pre mid X L)Before After Low Addr Epi)as Restore.
pose proof(YhC pre mid en tx msg(YgX pre mid tx msg X) (YhC mid ep en tx msg Restore(YgX ep en tx msg Same)))as Calls.
assert(Matched:Yl pre child 112=panSem.Word message).
{ apply NNPP;intro Bad;apply(YgXW pre(proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto. }
destruct Write as(ws&item&C&Early&Tab&EndTab&Bad).
destruct Ce as(w1&t1&ls&Work&_&_&_&Pref&_).
destruct(live_cache_unique en ws item w1 t1 C(proj1 Pref))as(-> & ->).
assert(BaseWs:88<=w2n ws).
{ destruct C as(_&_&_&_&Bound&_);unfold sourceBase in Bound;lia. }
pose proof(Ygwk ws input ctxt s0 k lower sys head pre en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest D Work BaseWs ltac:(lia)ltac:(lia)M0 Base Sys(reached_trans _ _ _ _ _ _ SysIter Hit)U P Time PL Before After Output Array Height SP Nib OriginHead StorageOrder(proj1(proj2 Bx))H Calls R(proj1 Ready child(proj1 Chain))Matched Entry Target Normal Bank0 Pl Bo Flow)as Keep.
destruct Bad as[Change|(i&I&Change)];apply Change;unfold Yl;apply Keep;try(cbn in I);rewrite Yq by(pose proof(w2n_lt bs);lia);lia.
Qed.
End Qc7e.
Module Qc7f.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import Qoa QuE QbkT QbSI QbgH Qbc7 Qbc8 QbmU QbmT QZ Qgp Qhh Qaa QfB QbJ QaG Qbu Q6B Qey Qa2 Qih Qs7.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Theorem suspended_pop(start s t:S)child top ev rec tail bs pl tx msg fence first:Yw9 start s bs tx msg fence first ->YaC s child top((ev,rec)::tail) ->YXG bs tx msg fence first s ->Yya s msg ->YF t ev ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->Yeu s t ev rec ->cache_step s t pl bs msg ->Yya t msg.
Proof.
intros(((e&cr&fs&root&stack0&Ex&Nested&Spill&_) &All) &Reservations)Chain Old Clear Et Ct Obs(hp&ws&item&next&Ptr&Live&Loc&Carry&New)r p(e0&rt&tl& (E0&R0&Sp) &Edge).
pose proof(proj1 Ex)as(E0' &Rc&_).
pose proof Chain as(Act&Cur&Ch).
unfold YF in E0';rewrite Act in E0';injection E0' as<-.
rewrite Cur in Rc;injection Rc as<-.
pose proof(YmQ _ _ _ _ Spill _ Ch)as Eq0;injection Eq0 as ->.
destruct(All _ _ _ Chain)as((label&_& (_&Full0&_) &_) &_).
pose proof(Reservations _ _ _ Chain)as C.
inversion Nested as[|? stack ? ? ? ? ? N Fc Above0 Gap0];subst.
assert(Full:YzI s tail)by(intros q v I;exact(Full0 q v(or_intror I))).
assert(Prev:spill_chain s ev rec((ev,rec)::tail)).
{ inversion Ch as[|? ? a b k m fs Kind Link Sub];subst.
destruct(spill_head _ _ _ _ Sub)as(rest&Eq);injection Eq as<- <- <-;exact Sub. }
pose proof(YqU s t ev rec _ _ Prev(proj1(Yra _ _ _ _ _ N))Obs)as Post.
unfold YF in Et;rewrite Et in E0;injection E0 as<-;rewrite Ct in R0;injection R0 as<-.
pose proof(YmQ _ _ _ _ Post _ Sp)as Eq1;injection Eq1 as<-.
assert(Park:Yzf s r p).
{ exists child,top,((ev,rec)::tail);split;[exact Chain|now right]. }
assert(Hi:Yp3 s t ev).
{ destruct(YaK _ _ _ N)as(((_&Roof&_) &Gap1&_) &_).
change scratchEnd with 2965299200 in Roof.
intros q H;apply Obs;split;[now right|].
intro Eq;rewrite Eq,Yq in H by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(Old r p Park)as((_&_&Log) &_).
destruct(YgXG root stack ev rec tail r p N Edge)as(prev&I&Fit&Bound&Pos).
destruct(Ymh _ _ _ _ _ N p prev I)as(Gap&Fr).
pose proof(Full p prev I)as Pk.
assert(Single:Ycx s bs tx msg fence first[(p,prev)]).
{ destruct C as(owns&T&R);exists owns;split;[exact T|].
intros q v[Eq|[]];injection Eq as<- <-;apply R with(r:=prev);right;now right. }
intros[Bad|(l&L&Tiny)].
- refine(Ygri s t bs pl tx msg fence first p prev[]hp ws item next Ptr Single Log Live Loc _ Carry New(Y54 s t ev p prev Hi Fr Gap Pk)Bad).
intro Fail;exact(Clear r p Park(or_introl Fail)).
- destruct Pk as(tab&k&n&o&cap&size&stride&Tab&_& (A&B&D&E&F) & (v&data&count&max&V&_&_&Room&_) &Lower&Above&_).
specialize(Above v V).
pose proof Fr as(_&Roof&_);change(w2n p+280<=2965299200)in Roof.
assert(High:forall q i,w2n prev<=w2n q ->w2n q+i<=w2n p+280 ->Yl t q i=Yl s q i).
{ intros q i H End;unfold Yl;apply Hi;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite High in L by lia;rewrite V in L;injection L as<-.
rewrite High in Tiny by lia;apply(Clear r p Park);right;exists v;auto.
Qed.
End Qc7f.
Module Qc7g.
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
Import QI5 QbYT QbmR QbYQ QbcD QbkG Qno QbSK QA1 QbgI Qup QbkF Q9a QE5 QbmU QbmT Qc7f QbYS QT Qan FrameIterationWork QaE QQ Qba Qbc Qac Qhb Qai Qb4 QJ Qab QN QG Qae QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhXK input ctxt s0 k lower sys head pre t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let lo:=w2n packet+96 in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YR(dec_clock pre) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->Yaj bs tx ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre ->storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb ->YCK bs pl rows n bo arr tx log buf address msg fence first lo start pre ->YCK bs pl rows n bo arr tx log buf address msg fence first lo start t ->Yfn bs tx msg fence first pre ->Yya pre msg ->YgPl(dec_clock pre)t ->cache_step pre t pl bs msg ->Yya t msg.
Proof.
intros D start main lo M0 Base Sys SysIter U P Time PL LogStart JournalEnd Output Array Height SP Nib OriginHead StorageOrder Fit Low Addr PlFence BoFence G Layout(Sep&Bank&J) (_&_&Jt)Ready Clear Clean Cache.
pose proof(Yox bs tx msg fence first pre(dec_clock pre)eq_refl Ready)as(Located&Links&Saved&Matched).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Sys)SysIter)as Mp.
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre(dec_clock pre)eq_refl G)as Gpre.
destruct Layout as(ws&item&items&_&_&_&_&_&_&prior& (rn&Data) &Base0).
assert(LiveZ:Yh2 bs pl rows n bo arr tx log buf address msg fence first lo pre).
{ exists prior;split;[exists rn,items;exact Data|exact Base0]. }
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 J)))as(hp&old&fresh&warm&Hp&_&Cap&_&T&F&A&B0&_);change(w2n hp<=scratchStart)in Cap;lia. }
assert(Stack:Ycs t).
{ destruct Jt as(_& (ev&rec&aa&ak&Fr&Lo&Gap&St&_) &_).
exists ev,rec;exact(conj Fr(conj Lo(conj Gap St))). }
assert(Heap:exists hp,Yn t hp/\w2n hp<=scratchStart/\w2n msg+176<=w2n hp/\w2n tx+72<=w2n hp).
{ destruct(proj1(proj1(proj1 Jt)))as(hp&old&fresh&warm&Hp&_&Cap&_&T&F&A&B0&_).
exists hp;split;[exact Hp|split;[exact Cap|split;lia]]. }
intros r p Edge Loss.
apply(YgXW _ Matched).
refine(YgrN input ctxt s0 k lower sys head(dec_clock pre)t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address D M0 Base Sys SysIter U P Time PL LogStart JournalEnd Output Array Height SP Nib OriginHead StorageOrder(YtZ start pre(dec_clock pre)eq_refl ltac:(change(clock pre-1<=clock pre);lia)Bank)Located _).
refine(YglI bs pl rows n bo arr tx log buf address msg fence first start head pre t cell dir floor packet stop Mp Gpre LiveZ Fit LogStart JournalEnd Low Addr PlFence BoFence Sep Bank J Links Limit Stack(fun q v Park=>proj1(Saved q v Park))_ _).
- intros child rec parent prev tail Chain((A&C&_) &Obs&_)_ _ _.
refine(suspended_pop start pre t child rec parent prev tail bs pl tx msg fence first(proj1 Sep)_(proj1(proj2(proj2 Ready)))Clear A C Obs Cache r p Edge Loss).
destruct Chain as(Ev&Cur&Spill);exact(conj Ev(conj Cur(Yhj(dec_clock pre)pre _ _ _ eq_refl Spill))).
- destruct Clean as(mid&fin&ep&en&z&Site&Frame&Done&Finish&_&Final&Epi&Test&At&Arm&Same&Visit&Exit).
assert(End:Yj t=Yj fin)by(rewrite Final;reflexivity).
pose proof(path_mapped _ _ _ _ Mp Site)as Mid.
pose proof(YI _ _ _ _ Epi Mid)as Me.
pose proof(YgrO bs pl rows n bo arr tx log buf msg fence first address lo mid ep Mid(YzM bs pl rows n bo arr tx log buf address msg fence first lo pre mid Frame LiveZ)LogStart JournalEnd Low Addr Epi)as Restore.
pose proof(YhC(dec_clock pre)mid en tx msg(YgX(dec_clock pre)mid tx msg Frame) (YhC mid ep en tx msg Restore(YgX ep en tx msg Same)))as Keep.
assert(Men:mapped en)by exact(path_mapped _ _ _ _ Me Visit).
assert(Suffix:Ygc z t tx msg/\ (Yxn z msg bs ->Yxn t msg bs)).
{ destruct Exit as[(v&R&Eq)|(ex&R&h&u&H&Catch&Ut)].
- apply(YgPr z t tx msg bs(YI _ _ _ _ R Men)Stack Heap).
left;exact(eq_trans End Eq).
- apply(YgPr z t tx msg bs(YI _ _ _ _ R Men)Stack Heap).
right;exists h,u;exact(conj H(conj Catch(eq_trans End Ut))). }
exists mid,fin,ep,en,z;exact(conj Site(conj Frame(conj Done(conj Finish(conj End(conj(f_equal(@clock 64 _)Final) (conj Epi(conj Test(conj At(conj Arm(conj Same(conj Visit(conj Keep(conj(proj1 Suffix)(conj(proj2 Suffix)Exit))))))))))))))).
Qed.
End Qc7g.
Module Qc7h.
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
Import Qbh3 QbXg Qc0S Qbh4 Qno QA1 QE5 QbWt Qas QT Qcs Qap QaE QJ Qab QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section Handler.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@Yh2 F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Variable start:state 64 F.
Variable kb:word 64.
Let Layout:=fun s=>storage_layout start s bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb.
Lemma YhXL(x y:state 64 F)child:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YH child ->YNo x y child ->Layout x ->Layout y.
Proof.
intros Before After Fr R.
pose proof R as(G0&D&B&_).
exact(YgLh start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb Before After x y D B ltac:(intros;now rewrite G0) (Ygkq x y child Fr R)).
Qed.
End Handler.
End Qc7h.
Module Qc7i.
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
Import QZV QcD QbcW QbWw Qbxp Qbxk Qbxo Qby0 Qbxn Q9a QbjE QbWt Qas QZ Qa4 Qaa Qap QaG QrX QaE Qbo QQ Qct Qab QN QMy QbcV Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhXM(s t:S)ev rec r bs pl rows n bo arr tx log buf address msg fence first lo:let builder:=BuilderKeyBuffer buf in let Good:=fun x:S=>Yge x bs pl rows n bo arr tx log buf address msg fence first lo in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YmA s ev rec ->YeN s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(YJJ,s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->return_view t ev rec -> (exists ws item,Yay s ws item) ->Good s ->Good t.
Proof.
intros builder Good Before After M Fr Low Gap Bank Ix Run Flow(v&l&Pz&Slot&Place&Post)Old Ok.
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
assert(PlaceT:YEY t ev rec l).
{ intros base cap;assert(K:forall i,i=8 \/i=232 ->Yl v ev i=Yl t ev i).
{ intros i I;unfold Yl;apply Post;unfold YhHP;right.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite<-!K by auto;apply Place. }
assert(High:forall a,YhHa ev rec l a ->memory t a=memory s a).
{ intros a Small;rewrite(f_equal(@memory _ _)End:memory t=memory z).
transitivity(memory x a).
- refine(YhHu x z[Var Local(strlit "av")]ev rec l r Mx Fr Sx Gap Bk _ Push Flow a Small).
unfold YEY in*;unfold Yl in*;rewrite<-(f_equal(@memory _ _)End:memory t=memory z);exact PlaceT.
- apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;unfold YhHa in Small;rewrite Yq in Eq by lia;lia. }
assert(K:forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;rewrite(f_equal(@globals _ _)End:globals t=globals z),<-G.
refine(YbU k _(YbM k 8)push_address _ x z _(proj1 Mx)Push).
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity. }
pose proof Old as(ws&item&hp&H&A&Cap&_).
assert(Et:YF t ev)by(change(YF(Yj t)ev);rewrite End;exact Ez).
refine(YhHZ bs pl rows n bo arr tx log buf address msg fence first lo s t ev hp hp Before After Act Et _ _ Old(YhHb s t v ev rec l Fr Pz Slot(fun a Q=>Post a(or_introl Q))High)Ok).
- constructor;[exact H|unfold Yn;rewrite K by(cbn;tauto);exact H|exact A|exact(conj(N.le_refl _)Cap)|apply K;cbn;tauto|apply K;cbn;tauto|exact(eq_trans(f_equal(@memaddrs _ _)End)(eq_trans D Dx))|exact(eq_trans(f_equal(@be _ _)End)(eq_trans B Bx))|].
intros a Fit;rewrite(f_equal(@memory _ _)End:memory t=memory z);apply W;change(w2n hp<=scratchStart)in Cap;lia.
- intros k I;apply K;destruct I as[<-|I];[now left|right;apply in_or_app;now right].
Qed.
End Qc7i.
Module Qc7j.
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
Import Qc7i QbyA QbWv QbWw Qbxu Qbxl Qby2 Qby7 Qbxn Q9a QbjE QE5 QbOs QbOt Qas QCd QU QDD QXI Qmt Qap QaG QaE QQ QN Q74 QbcV Qae.
Open Scope N_scope.
Local Opaque Yi evaluate guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhXN(start head u v:S)child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb:let builder:=BuilderKeyBuffer buf in let lo:=w2n packet+96 in let Good:=fun s:S=>Yge s bs pl rows n bo arr tx log buf address msg fence first lo in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped u ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YhIB head u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first parent previous ->evaluate(YxR,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->return_view v parent previous ->~Good v -> ~(storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb/\ active_log_packet u bs pl rows n bo arr tx log buf address msg fence first lo).
Proof.
intros builder lo Good Before After Mu Fr Low Gap Above Ch Pl Bo(Gu&Iu&Bank&Cu&Pu&Logs&Fu&ReservedLog&Clear&Capacity)Arm Ok ViewEnd Lost(Lu&Active).
assert(Gu0:Good u).
{ refine(conj Active(conj _ Capacity)).
intros ev E;pose proof(proj1(proj1 Iu))as A;unfold YF in E,A.
rewrite A in E;injection E as<-;exact Clear. }
pose proof(YfzS u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu)as Sites.
rewrite create_success_structure in Arm.
destruct(Yqn Ydt YJJ _ _ _ ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (proj1 Mu)Arm Ok)as(c&Succ&Tail).
destruct(YfzP head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(_&Ic&Fields).
assert(Bc:YmA c parent previous).
{ apply(YBq u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold YB3;cbn in Hit|- *;tauto. }
pose proof(YI _ _ _ _ Succ Mu)as Mc.
destruct(YhHx start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After u c child parent previous Mu Fr Above Ch Iu Cu Pu Logs Fu Active Lu Succ)as[Lc|Conflict];[|contradiction].
assert(Bad:~Good c).
{ intro GC;apply Lost.
destruct Lc as(ws&item&L&_&_&_&_& (Cache&_) &_).
exact(YhXM c v parent previous o bs pl rows n bo arr tx log buf address msg fence first lo Before After Mc Fr Low Gap Bc Ic Tail Ok ViewEnd(ex_intro _ ws(ex_intro _ item Cache))GC). }
destruct(YhI4 start u c child parent previous bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Mu Fr Above Ch Iu Cu Pu Logs Fu Lu Succ(proj1(proj1 Ic))Gu0 Bad)as(hp&Hhp&Missing).
apply Missing.
refine(YhHS u c hp child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu Succ Capacity Hhp _).
destruct(proj1(proj1(proj2 Iu)))as(h&_&_&_&Ptr&Al&Max&_).
unfold Yn in Hhp,Ptr;rewrite Hhp in Ptr;injection Ptr as<-.
exact(YhHh u c parent previous hp child Mu Fr Above(proj1(proj1 Iu))Ch Hhp Max Al Pu Succ).
Qed.
Import Qbbv QbRL QPW QbWt Qab.
Lemma YhXO(start head mid u v:S)child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb:let lo:=w2n packet+96 in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped u ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yj u=Yj(YfY mid parent previous) ->YhIB head u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first parent previous ->evaluate(YxR,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->return_view v parent previous ->~Yge v bs pl rows n bo arr tx log buf address msg fence first lo -> ~(storage_layout start mid bs pl rows n bo arr tx log buf address msg fence first lo kb/\ packet_live mid mid parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo).
Proof.
intros lo Before After Mu Fr Low Gap Above Ch Pl Bo Frame Ready Arm Ok View Lost(Layout&Live).
apply(YhXN start head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb Before After Mu Fr Low Gap Above Ch Pl Bo Ready Arm Ok View Lost).
split;[exact(YgLi start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After mid u parent previous Frame Layout)|].
destruct Ready as(_&Ix&_&_&_&_&_&Res&_).
assert(Unique:forall e,YF u e ->e=parent).
{ intros e E;pose proof(proj1(proj1 Ix))as A;unfold YF in E,A;rewrite A in E;now injection E. }
split;intros ev E;rewrite(Unique ev E);[exact Res|].
exact(switch_packet_live mid u parent previous bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo Frame Before After Live).
Qed.
End Qc7j.
Module Qc7k.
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
Import QaD QcD Qbh3 Qc0T Qb55 Qe5 QbZ Qas QbRL Qmj Qap QaE QnT QQ Qab QjJ Qnc QaR QN Qau Qae.
Open Scope N_scope.
Import alignment.
Local Opaque evaluate Yi.
  Section Rollback.
Context {F:Type}(p:state 64 F)(parent bs pl rows n bo arr tx log address:word 64)(builder:builder_region)(msg fence first:word 64)(lo:N).
Let Alloc:=YcF p parent.
Definition YhXP(x:state 64 F):Prop:=packet_live p x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo/\ (forall b len,Alloc b len ->exists owns,Y7 x bs tx msg fence first owns/\owns b len) /\ (forall b len,Alloc b len ->forall a,YD b len a ->memory x a=memory p a) /\ exists ws item,Yay p ws item/\Yay x ws item.
Lemma YhXQ(x y:state 64 F)child:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YH child ->YNo x y child ->YhXP x ->YhXP y.
Proof.
intros Before After Fr R(Live&Own&Keep&ws&item&Seed&hp&H&A&Cap&Low&Ready).
pose proof R as(G&D&B&_).
pose proof(Ygkq _ _ _ Fr R)as W.
split;[exact(YhLr p x y parent child bs pl rows n bo arr tx log address builder msg fence first lo Before After Fr R Live)|].
split.
- intros b len Seg;destruct(Own b len Seg)as(o&Rt&O).
exists o;split;[|exact O].
exact(Yji x y bs tx msg fence first o Rt D B ltac:(intros;now rewrite G)W).
- split.
+intros b len Seg a C;rewrite<- (Keep b len Seg a C).
destruct(Own b len Seg)as(o& (h&os&fs&warm&_&_&Lim&_&_&_&_&_&_&_&_&_&_&_&_&Bounds) &O).
destruct(Bounds b len O)as(_&_&Fit).
change(w2n h<=scratchStart)in Lim;apply W;unfold YD in C;lia.
+exists ws,item;split;[exact Seed|exists hp;split;[unfold Yn;now rewrite G|]].
refine(conj A(conj Cap(conj Low _))).
refine(Yjd x y hp hp ws item Ready(N.le_refl _)ltac:(now rewrite G)D B _).
intros b len a Seg C;apply W.
pose proof(Yl7 x hp ws item Low Ready b len Seg)as(_&_&Fit).
change(w2n hp<=scratchStart)in Cap;unfold YD in C;lia.
Qed.
Lemma YhXR(x y e w:state 64 F):mapped x ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yj e=Yj x ->witer QnT.journal_guard QnT.journal_body e w ->Yj y=Yj w ->YLa x y log ->Ycb x y bs tx msg fence first -> (exists ws item,Yay x ws item/\Yay y ws item) ->YhXP x ->YhXP y.
Proof.
intros M Tx Ord Low Before After E W T Pass Pres(z&q&Old&New) (Live&Own&Keep&ws&item&Seed&At).
assert(Reg:YS bs pl rows n bo arr tx log builder fence first log YP)by(left;left;right;right;right;left;right;split;reflexivity).
destruct(YhLq p x y e w parent bs pl rows n bo arr tx log address builder msg fence first lo M Tx Ord Low Reg Before After E W T Pass Own Live)as(Post&Same).
split;[exact Post|split].
- intros b len Seg;destruct(Own b len Seg)as(o&Rt&O).
exists o;exact(conj(Pres o Rt)O).
- split;[intros b len Seg a C;exact(eq_trans(Same b len Seg a C)(Keep b len Seg a C))|].
destruct(live_cache_unique x ws item z q At Old)as(-> & ->).
exists ws,item;exact(conj Seed New).
Qed.
End Rollback.
End Qc7k.
Module Qc7l.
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
Import Q2k Qc12 Qbh0 Q5D Qc7k QXj QE5 Qas QbRL QaG QaE Qab QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section Parent.
Context {F:Type}(start before s:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb child rec parent prev message:word 64)(rest:list(word 64*word 64)).
Let builder:=BuilderKeyBuffer buf.
Let Packet:=fun y:state 64 F=>packet_live y y parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo.
Let Saved:=YhXP s parent bs pl rows n bo arr tx log address builder msg fence first lo.
Hypothesis Parked:YEE bs pl rows n bo arr tx log buf msg fence first s.
Hypothesis Target:Ytb before s child rec parent prev(n2w 2)message rest.
Lemma YhXS(en:state 64 F):w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Packet s ->Yj en=Yj s ->Saved en.
Proof.
intros Before After(ws&item&L&_&_&_&_& (Cache&_) &_)Live Frame.
pose proof Parked as(Joint&ev&r&p&pr&tag&m&Stack&Link&Above&StackSaved&Fr&Low&Gap&Parent&Buf&SO&Chain&Pk&Logs&FloorL&Rlog).
pose proof Target as(_&_&_&Fc&Rlo&Rhi&Ahead&Fp&Top&A&R&EnLink).
pose proof Stack as(Ev0&Cur0& (ew&Empty) &Stack0);unfold YF in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&_).
pose proof EnLink as(L0&L8&_).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
refine(YhXQ s parent bs pl rows n bo arr tx log address builder msg fence first lo s en child Before After Fc _ _).
- refine(conj(f_equal(@globals _ _)Frame)(conj(f_equal(@memaddrs _ _)Frame)(conj(f_equal(@be _ _)Frame)_))).
intros a _;now rewrite(f_equal(@memory _ _)Frame:memory en=memory s).
- split;[exact Live|split].
+intros b len[Rel|(l&cap&Slot&Data&Cap&Small&Heap& ->)].
*destruct Chain as(owns&Rt&Seg);exists owns;exact(conj Rt(proj1(Seg parent prev(or_introl eq_refl)b len Rel))).
*exact(proj2(Rlog l b cap Slot Data Cap Small Heap)).
+split;[intros;reflexivity|exists ws,item;auto].
Qed.
Lemma YhXT(mid:state 64 F): (forall a,w2n rec<=w2n a ->Ygkk child a ->memory mid a=memory s a) ->Saved mid ->Packet mid.
Proof.
intros High((prior&Rm&Fl&Apart) &_).
pose proof Parked as(Joint&ev&r&p&pr&tag&m&Stack&Link&Above&StackSaved&Fr&Low&Gap&Parent&Buf&SO&Chain&Pk&Logs&FloorL&Rlog).
pose proof Target as(_&_&_&Fc&Rlo&Rhi&Ahead&Fp&Top&A&R&EnLink).
pose proof Stack as(Ev0&Cur0& (ew&Empty) &Stack0);unfold YF in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&_).
pose proof EnLink as(L0&L8&_).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
exists prior;split;[exact Rm|split;[exact Fl|]].
intros hp r0 H Ready Reg b len c k Alloc Seg.
refine(Apart hp r0 H Ready Reg b len c k _ Seg).
refine(YhMo s mid parent prev Fr Pk _ b len Alloc).
intros a Hi;apply High;[lia|apply YOe;[exact Fc|right;lia]].
Qed.
End Parent.
End Qc7l.
Module Qc7m.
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
Import Qbh3 Qc7h QbXh QbXg Qc0S Q8L Qbh4 Q2k Qno QA1 Qc7k QE5 Qas QZ QT QU QPO Q5Z QD7 QWF QjO Qcs Qap QaG Qtb QaE QQ QJ Qab QaS QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section Handler.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@Yh2 F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Variable start:state 64 F.
Variable kb:word 64.
Let Layout:=fun s=>storage_layout start s bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb.
Variable p:state 64 F.
Variable parent:word 64.
Let Saved:=YhXP p parent bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96).
Let Grow:=fun(x y:state 64 F)=>forall low,YaJ low(globals x) ->YaJ low(globals y).
Theorem YhXU(s en z h last t:state 64 F)child err empty:mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YH child ->YF s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->Yj en=Yj s ->evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->Yj h=Yj z ->Ya h(strlit "err")err ->evaluate(Yf27,h)=(None,last) ->Yj t=Yj last ->Layout s ->Saved s ->Layout t/\Saved t/\Grow s t.
Proof.
intros M Gs Ls Fit Before After Low Ord Fr Act Empty Pre Run Caught Err Handler End LayoutS SavedS.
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
pose proof(YhXL bs pl rows n bo arr tx log buf msg fence first packet address start kb s h child Before After Fr Fee LayoutS)as LayoutH.
destruct(YhLn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start h u kb Y1u Mh Gh Lh Fit Before After Low Ord(or_introl eq_refl)Restore LayoutH)as(LayoutU&ws&item&Old&New&_).
split;[exact(YhXL bs pl rows n bo arr tx log buf msg fence first packet address start kb u t child Before After Fr Change LayoutU)|].
split.
- refine(YhXQ p parent bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96)u t child Before After Fr Change _).
refine(YhXR p parent bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96)h u e w Mh ltac:(lia)Ord Low Before After E W T Pass Pres(ex_intro _ ws(ex_intro _ item(conj Old New)))_).
exact(YhXQ p parent bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96)s h child Before After Fr Fee SavedS).
- unfold Grow;rewrite(proj1 Change),<-Keys;exact(proj2(proj2(proj2 High))).
Qed.
Theorem YhXV(s en mid:state 64 F)child message empty:code s=Yi ->mapped en ->G en ->Live en ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YH child ->YF en child ->FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->reached finish_body s YcH en ->Ya en(strlit "kind")(n2w 2) ->Ya en(strlit "child")child ->Ya en(strlit "msg")message ->evaluate(YcH,en)=(None,mid) ->Layout en ->Saved en ->returned_deposit s en mid child message \/ (Layout mid/\Saved mid/\Grow en mid).
Proof.
intros Code Me Ge Le Fit Before After Low Ord Fr A E Path K Ch Ms Pre La Initial.
destruct(classic(Yl en child 160=panSem.Word(n2w 0)))as[Zero|Fail].
2:{ right.
destruct(YhLn head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start en mid kb YcH Me Ge Le Fit Before After Low Ord(or_intror(conj eq_refl(ex_intro _ child(conj K(conj Ch Fail)))))Pre La)as(Post&ws&item&Old&New&_).
destruct(YgNY en mid child Me K Ch Fail Pre)as(e&w&E0&W&T).
destruct(YgNW head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address en mid e w Me Ge Le Fit Before After Low Ord E0 W T)as((_&Pres) &High&_&_&Pass).
split;[exact Post|split;[|exact(proj2(proj2(proj2 High)))]].
exact(YhXR p parent bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96)en mid e w Me ltac:(lia)Ord Low Before After E0 W T Pass Pres(ex_intro _ ws(ex_intro _ item(conj Old New)))Initial). }
destruct(Ygl0 _ _ _ _ _ _ Path Code K Ch Ms Zero Pre)as(d&done&Site&C&M&Same& [(rv&Run&End)|(err&h&last&Run&_&Err&H&Handler&End)]).
- left;split;[exact Zero|exists d,done,rv;exact(conj Site(conj C(conj M(conj Same(conj Run End))))) ].
- right;exact(YhXU en d done h last mid child err empty Me Ge Le Fit Before After Low Ord Fr A E Same Run H Err Handler End La Initial).
Qed.
End Handler.
End Qc7m.
Module Qc7n.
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
Import QcD QbmR QbjO QbyA Q2k Qe5 QbWw QA1 Qbh0 QbRJ Q3q Q5D Qup Qby1 Qbmf Qby5 Qby2 Qbxn Qc7k Qbgz Q9a QbjE QXj QE5 QbWt QbmT Qbbv Qb5 Qas QZ QU QbRL Qaa QaG QbD QrX QaE QoL QQ QL9 QPW QvD Qct Qab QaS QtD QaR QN Qdu QdU Qbbp QbOq.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhXW(start before s mid x v:S)o kb head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest:let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in YCK bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start before ->Yk4 before s ->Yya before msg -> (exists ws item,Yay before ws item/\Yay s ws item) ->mapped s ->mapped mid ->G mid ->Yr0 s mid bs tx msg ->Ygkw s mid child ->YEE bs pl rows n bo arr tx log buf msg fence first s ->Ytb before s child rec parent prev(n2w 2)message rest -> (forall a,w2n rec<=w2n a ->Ygkk child a ->memory mid a=memory s a) ->YhXP s parent bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96)mid -> (forall low,YaJ low(globals s) ->YaJ low(globals mid)) ->Yj x=Yj(YfY mid parent prev) ->YKO s x parent prev bs tx msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start mid bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb ->packet_live mid mid parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96) ->mapped x ->Ya x(strlit "child")child ->evaluate(YjW,x)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) -> (w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->storage_layout start v bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb/\G v) /\ (return_view v parent prev ->Yge v bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Proof.
intros G builder Bx Prot Suspend(ws&item&Old&New)M Mid Gm Replay Safe Parked Return High(_&_&LowCells&w&q&Now&Post)Grow X Ix0 Before After Layout Live Mx Name Arm Flow.
destruct(live_cache_unique s ws item w q New Now)as(-> & ->).
pose proof Return as Target.
pose proof(Ygw7 start before s s child rec parent prev rest bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Bx(proj1 Return)Prot eq_refl(proj1(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Return)))))))))as Bank.
assert(Domain:memaddrs mid=memaddrs s)by now rewrite(proj2 M),(proj2 Mid).
destruct Parked as(Joint&ev&r&p&pr&tag&m&Stack&Link&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&Chain&Pk&Logs&FloorL&Rlog).
destruct Return as(_&_&_&Fc&Rlo&Rhi&Ahead&Fp&Top&A&R&EnLink).
pose proof Stack as(Ev0&Cur0& (ew&Empty) &Pl);unfold YF in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&_).
pose proof EnLink as(L0&L8&_).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)by(intros a H L;exact(High a ltac:(lia)(YOe child a Fc(or_intror L)))).
pose proof Safe as(Keep&Keys).
assert(St:Ya9 mid child rec).
{ split;[unfold YF;rewrite Keys by(cbn;tauto);exact A|split;[rewrite Keys by(cbn;tauto);exact R|split]].
- exists ew;rewrite Keys by(cbn;tauto);exact Empty.
- exact(Ygl5 s mid child child Safe Fc(or_introl eq_refl)Pl). }
destruct(Replay(YRL s bs pl rows n bo arr tx log builder msg fence first Joint))as(Reads&Cells).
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
assert(Slot:forall i,i<=232 ->Yl mid parent i=Yl s parent i).
{ intros i L;unfold Yl;apply Hi;destruct Fr as(H&EndP&_);rewrite Yq by(assert(DimBound:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:YX7 mid parent).
{ apply(YdfF s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(YTf mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first St ltac:(lia)Placed(proj1 Jm))as Idx.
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
assert(GrowX:forall low,YaJ low(globals s) ->YaJ low(globals x)).
{ intros low Bound;destruct(Grow low Bound)as(h&H&B);exists h;rewrite Names by(right;now left);auto. }
destruct(YgqA s x bs tx msg fence first parent prev Fr(eq_trans Dom Domain)GrowX(proj1(proj2(proj2(proj2 Ix0))))Chain Pk Rlog ltac:(intros a H;rewrite MemX;apply Hi;lia)ltac:(intros b len Rel a C W;rewrite MemX;exact(LowCells b len(or_introl Rel)a C)))as(Cx&Px&Lx).
destruct(YhIA before s mid x child rec parent prev message rest msg Target Suspend Prot High X(ex_intro _ ws(ex_intro _ item(conj Old Post))) (proj1 Ix0)Px)as(Clear&Capacity).
assert(BufferX:Yad x parent).
{ apply(YjP mid x parent);[rewrite(f_equal(@globals _ _)X:globals x=globals(YfY mid parent prev));unfold YfY;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yl;rewrite MemX;reflexivity|].
exact(recovery_buffer s mid child parent Safe Fr(or_intror Above)Buf). }
assert(Zero:Yl x parent 216=panSem.Word(n2w 0)).
{ unfold Yl;rewrite MemX;exact(eq_trans(Slot 216 ltac:(lia))(proj1 SO)). }
assert(View:(memory x,memaddrs x,be x)=(memory mid,memaddrs mid,be mid)).
{ rewrite MemX,(f_equal(@memaddrs _ _)X:memaddrs x=memaddrs mid),(f_equal(@be _ _)X:be x=be mid);reflexivity. }
destruct(Ygw8 mid x v child parent prev o bs pl rows n bo arr tx log buf msg fence first Jm(proj1 St)Fr Low Gap Pm Mx Name Ix BufferX Rx Zero View Arm Flow)as(a&c&Roll&Account&Tail&Mc&Bc&Ic&FC).
pose proof(YgLi start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb Before After mid x parent prev X Layout)as Lu.
assert(Gu0:Yge x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
{ assert(Unique:forall e,YF x e ->e=parent).
{ intros e E;pose proof(proj1(proj1 Ix))as Active;unfold YF in E,Active;rewrite Active in E;now injection E. }
split;[|split;[intros ev E;rewrite(Unique ev E);exact Clear|exact Capacity]].
split;intros ev E;rewrite(Unique ev E);[exact Lx|].
exact(switch_packet_live mid x parent prev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)X Before After Live). }
destruct(YhHw start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb Before After mid x a c child parent Jm(proj1 St)Mx Name Fr(proj1(proj1 Ic))View Lu Roll Account)as(La&Lc).
split.
- intros PlF BoF;split.
2:{ assert(Gx:G x).
{ eapply YwU;[exact Mid|exact Dom|exact Byte|intros;apply Names;now right|apply Names;now left|intros;now rewrite MemX|exact Gm]. }
exact(YfzH head mid x v child parent prev o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Jm(proj1 St)Fr Low Gap Pm Mx Name Ix BufferX(or_introl Zero)View PlF BoF(or_introl Zero)Gx Arm Flow). }
exact(YgWZ start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb Before After c v YAM parent prev o(or_introl eq_refl)Mc Fr Ic FC Lc Tail Flow).
- intro ViewEnd.
pose proof(YhI1 start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb Before After mid x a c child parent prev Jm(proj1 St)Mx Name Fr Low Gap Pm Ix BufferX Zero Px View Lu La Roll Account Gu0)as Ok.
destruct Lc as(ws1&item1&L&_&_&_&_& (Cache&_) &_).
exact(YhHv c v YAM parent prev o bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Before After(or_introl eq_refl)Mc Fr Low Gap Bc Ic FC Tail Flow ViewEnd(ex_intro _ ws1(ex_intro _ item1 Cache))Ok).
Qed.
End Qc7n.
Module Qc7o.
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
Import Qno QA1 Qbh0 Qdl Qup Qbgz QXj QZ QT QU Qcs QtL QaG QaE QQ QPW QJ Qab QN QjO Qc7O Qc7K Qac QcD Qhe QbOf Qju Qas Qc7h QE5 QbWs Qbh5 QbyA QbmR QbmT QaS Qc7j QbRL Qc12 Qvo Qc7l Qc7m Qc7n Q5D Qbh4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YhXX start before rest kb head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result:w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YCK bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start before ->Yk4 before en ->Yya before msg -> (exists ws item,Yay before ws item/\Yay en ws item) ->YEE bs pl rows n bo arr tx log buf msg fence first en ->Ytb before en child rec parent prev(n2w 2)message rest ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en ->Yh2 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)en ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->storage_layout start en bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb ->packet_live en en parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96) ->mapped en ->(forall u last,reached finish_body en YeJ u ->Ya u(strlit "child")child ->Ya u(strlit "kind")(n2w 2) ->evaluate(YeJ,u)=(Some result,last) ->Yj last=Yj z ->YKO en u parent prev bs tx msg fence first ->YhWs bs pl rows n bo arr tx log buf msg fence first packet address en u child parent prev) -> (forall sn mid,Yj sn=Yj en ->evaluate(YcH,sn)=(None,mid) ->returned_deposit en sn mid child message ->Yl mid child 160=panSem.Word(n2w 0) /\ (forall low,YaJ low(globals en) ->YaJ low(globals mid)) /\ ((exists L,YbN en bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L/\ ~YbN mid bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L) ->False) /\ (exists ws item,Yay en ws item/\Ycm mid ws bs/\YlC pl bs msg item/\ YbV mid ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)) ->YhWn head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result ->False.
Proof.
intros Pl Bo Bx Prot Safe Caches Parked Target Ge Le Fit Before After Low Ord Layout ParentLive M Arm Cache(sn&mid&u&last&Site&Frame&K&Ch&Ms&Pre&Gm&Mm&Records&Replay&High&Keys&Choice&At&Child&Kind&Msg&Shift&Dispatch&End&Mark&Mem&Saved).
destruct(Arm u last At Child Kind Dispatch End Saved)as(p&x&v&o&Eq&Name&Which&Seen&Run&Flow&Lost&View).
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
destruct(YhXV head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start kb en parent en sn mid child message empty(proj1 M)Me(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en sn Frame Ge) (YzM bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)en sn Frame Le)Fit Before After Low Ord Fr Ae Ee Site K Ch Ms Pre(Yj6 start en sn bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb Before After Frame Layout)Seed)as[Returned|(Post&State&Grow)];[exact(F(proj1(Cache sn mid Frame Pre Returned)))|].
destruct(Ygl2 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address en sn mid child message empty(proj1 M)Me(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en sn Frame Ge) (YzM bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)en sn Frame Le)Fit Before After Low Ord Fr Ae Ee Site K Ch Ms Pre)as[Returned|(_&Protect&_)];[exact(F(proj1(Cache sn mid Frame Pre Returned)))|].
apply Lost.
refine(proj2(YhXW start before en mid x v o kb head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest Bx Prot Safe Caches M Mm Gm Replay(Ygl3 en sn mid child Frame Protect)Parked Target High State _(eq_trans Eq Shift)(YgkS en u x parent prev bs tx msg fence first Eq Saved)Before After Post _(path_mapped _ _ _ _ M Seen)Name Run Flow)View).
+intros low Al;apply Grow;rewrite(f_equal globals Frame:globals sn=globals en);exact Al.
+exact(YhXT before en bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)child rec parent prev message rest Parked Target mid High State).
- exfalso;destruct(Cache sn mid Frame Pre Ret)as(_&Grow&Reduce&Prefix).
destruct Rest as(Live&Setter&Words).
pose proof Prefix as(ws&item&Old&_&_&New).
pose proof(YhIC start before en mid x head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest Bx Prot Safe Caches(ex_intro _ ws(ex_intro _ item(conj Old(proj1 New))))M Mm Gm Setter Parked Target High Words Grow(eq_trans Eq Shift)(YgkS en u x parent prev bs tx msg fence first Eq Saved))as Ready.
pose proof Target as(_&_&_&_&Bottom&Room&Ahead&Fr&Gap&_).
subst p.
pose proof(YhXO start head mid x v child parent prev o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb Before After(path_mapped _ _ _ _ M Seen)Fr ltac:(lia)Gap ltac:(lia)Name Pl Bo(eq_trans Eq Shift)Ready Run Flow View Lost)as Damage.
apply Reduce.
exact(YhMq start before en mid bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb child rec parent prev message rest Parked Target High Layout ParentLive Prefix Damage). }
Qed.
End Qc7o.
Module Qc7p.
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
Import QuV QcD QD4 Qju Qbmy Qc0p QbkB Qbh4 Qhe Qno QyT QA1 Qbh0 QbRJ Qdl Qup QXj QbjR Qbgg QbOf QE5 Qas QZ QT Qag QjO Qcs Qan QaG QaE QQ Qba Qac Qai QJ Qab QY QN QG Qo3 QdZ QaS Qc0r Qvo Qc0z.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YhXY kb input ctxt s0 k lower sys head before s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@Yh2 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybe start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcC start))YaF ->Yaj bs tx ->YcA bs tx msg fence first s child ->Yl s child 112=panSem.Word message ->Yv8 s child rec ->YEE bs pl rows n bo arr tx log buf msg fence first s ->Ytb before s child rec parent prev(n2w 2)message rest ->Yj en=Yj s ->evaluate(YcH,en)=(None,mid) ->G s ->Live s ->returned_deposit s en mid child message ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb ->Yl mid child 160=panSem.Word(n2w 0) /\ (forall low,YaJ low(globals s) ->YaJ low(globals mid)) /\ ((exists L,YbN s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L/\ ~YbN mid bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L) ->False) /\ exists ws item,Yay s ws item/\Ycm mid ws bs/\YlC pl bs msg item/\ YbV mid ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg(_&_&sp&_&_&Sp&Low&_) (J&ev&r&p&pr&kind&m&Stack&_) (_&_&_&Fc&Rlo&Rhi&Above&Fp&Top&A&Cur&Link)Frame Pre Gs Ls Ret Layout.
pose proof(YzM bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)s en Frame Ls)as Le.
pose proof(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Frame Gs)as Ge.
destruct Layout as(ws&item&L&Work&PW&Placed&Location&Prefix&_).
pose proof(proj1 Prefix)as(hp&_&_&_&LowWs&_& (_&Slot) &_&Earlier&_).
pose proof Placed as(l&h&_&tab&_&_&_&_&Id&TabEnd&_).
unfold Yl in Slot;rewrite Id in Slot;injection Slot as Eq;subst tab.
assert(BaseWs:88<=w2n ws)by(unfold sourceBase in LowWs;lia).
assert(Prior:w2n pl<=w2n ws)by lia.
assert(FitWs:w2n ws+40<=w2n bs)by lia.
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
destruct(YgrK input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message sp D Map Base Sys Path Unp P Time Me Ge Le Ce PL Before After Output Array Floor Sponge Nibble OriginHead Order Loce ltac:(unfold Yl;rewrite Mem;exact Msg)Fc Rlo Rhi ltac:(rewrite Gl;exact Sp)Low Ret)as(Kept&Dm&Grow&Gm&Lm&Cm&Zero&Pres&Records&Replay&High&Keys).
pose proof(Ygwd ws input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message D Work BaseWs Prior FitWs Map Base Sys Path Unp P Time Me Ge Le Ce PL Before After Output Array Floor Sponge Nibble OriginHead Order Loce ltac:(unfold Yl;rewrite Mem;exact Msg)Fc Rlo Rhi Ret)as Band.
pose proof(YcV s en ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Frame Prefix)as Pe.
destruct(evaluate_invariants _ _ _ _ Pre)as(_&_&Byte&_).
destruct(YhMV en mid ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Pe(Ypg s en ws bs Frame Placed)Location Band Kept Pres Grow(Yao _ _(proj1 decoder_keeps_ws) (YcH,en)(proj1 Me)ltac:(vm_compute;reflexivity)_ _ Pre)Dm Byte)as(New&C).
split;[exact Zero|].
split;[intros low Bound;apply Grow;rewrite Gl;exact Bound|].
split.
{ intro Loss.
apply(YhMk input ctxt s0 k lower sys head s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec D Map Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order).
exact(YhMY input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message sp D Map Base Sys Path Unp P Time Me Ge Le Ce PL Before After Output Array Floor Sponge Nibble Order Loce ltac:(unfold Yl;rewrite Mem;exact Msg)Fc Rlo Rhi ltac:(rewrite Gl;exact Sp)Low Ret Frame Loss). }
exists ws,item;exact(conj(proj1 Prefix)(conj New(conj Location C))).
Qed.
End Qc7p.
Module Qc7q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qoa QcD QbeA Qbe9 Qbdv Qbwi QoZ QbdW Q18 QmB Q9A QbZJ QbdY Qbwj QbnZ Qbdw Qbdx Qbwk QbgI QbgP QEF QWb QbZA Q7X Qbc7 Qbwl QSf QE5 QbWs Qbn3 QbmT Qbwm Qbdr Qbe6 QcE Qas QZ QT Qb1 Qan QaF FrameIterationWork Qbk QbJ QaG Qft Qah Qzs QaE QoL Qbo QmL QQ Qbu Qac Qhb Qai Qq8 QJ Qab Qaj QlI Q6B QY QN QG Qaz Qlk QdB Qar.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Setup.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Definition YhXZ(s:S):Prop:=forall d op h pre r,reached YR s Yz d ->Yj d=Yj s -> (op=244 \/op=250) ->reached Yz d(Yh(Yax op))h ->Yj h=Yj s ->evaluate(Ydu(Yh(Yax op)),h)=(r,pre) ->YaX r ->YgiZ bs tx msg fence first pre/\ (forall t,Yx pre=Yx t ->memaddrs t=memaddrs pre ->be t=be pre ->Yya t msg) /\ forall en mid rp p,Yx pre=Yx en ->reached(Yh(Yax op))h Ybn en ->YZ en ->Ymc en ->evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Yzf mid rp p ->YhFW s mid pl bs p ->False.
Lemma YhXa input ctxt s0 k sys lower x kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YR(dec_clock x) ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YZ x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo x ->Yb4 start x ->YfD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->Yb7 x tx ->Yfn bs tx msg fence first(dec_clock x) ->log_ready x bs tx msg fence first ->Yya x msg ->YhXZ(dec_clock x).
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0(e0&bankrec&t0&b0&st0&Bank&_&_&_&_&Buf&_)Joint TxOrder Old Logs Clear d op h pre r LocalSite Frame Op LocalHit H Exec Flow.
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
assert(Ok:YFi(dec_clock x)pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(YgbM input ctxt s0 k sys(dec_clock x)d op lower bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch U P Time Sponge Order Arena Joint0).
apply(YgbJ(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys d op lower kb D Sys Dispatch U P Time Sponge KeyGap After Order LayoutTick).
apply(YgSJ(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo start d op Mx Before After).
refine(YgS3(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo start d op ev root stack rec tail l kb Before After M Buf Arena Mx Frame Nest Xs LayoutTick(ex_intro _ aa(ex_intro _ ak Linked))h(Yax op)pre r _ eq_refl(reached_trans _ _ _ _ _ _ Site LocalHit)LocalHit H Exec Flow Missing).
destruct Op as[->| ->];[right|left];reflexivity. }
assert(Kind:Yax op=guestFn_op_staticcall \/Yax op=guestFn_op_delegatecall)by(destruct Op as[->| ->];[right|left];reflexivity).
pose proof(reached_trans _ _ _ _ _ _ Dispatch LocalHit)as Hit.
pose proof(YQO(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutTick)as Safe.
pose proof(ex_intro _ aa(ex_intro _ ak Linked):QmL.Ykw(dec_clock x)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(YgcY(dec_clock x)bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h(Yax op)ev rec lower D Sys Hit U P Time Sponge Order Kind H Arena Fr(proj1 Xs)Init Ix)as Pricing.
pose proof(fun site args st p ls rt v z=>YgYw input ctxt s0 k sys lower h(Yax op)site args st p ls rt v z ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Sys Hit U P Time Sponge Order Gap)as Lookup.
destruct(Ygca(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo start h pre(Yax op)r ev rec kb Kind(reached_trans _ _ _ _ _ _ Sys Hit)H Exec Flow Before After M Buf Arena Mx Fr Gap(proj1 Xs)LayoutTick Init Safe Pricing Lookup(conj Ix(conj TxOrder(proj1(proj2 Old)))))as((((Pres&Stack&_&Slot) & (_&a&b&New) & (IxPre&OrderPre&Marks) &Msg&High) &_) &Keep).
pose proof(Ygcw(dec_clock x)pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo Nest Xs Hp Hi Ok High Keep Slot)as Up.
assert(Handles:forall i,List.In i[32;152;160] ->Yl pre msg i=Yl(dec_clock x)msg i).
{ intros i[<-|I];[exact Msg|].
refine(YZp(dec_clock x)pre ev msg(proj2(proj2 Linked)) (proj2(proj2 New))_ i ltac:(cbn in I;lia)).
intros j J;exact(proj2(proj2(proj2 Up))j ltac:(cbn;lia)). }
split.
- split;[|exists ev,rec;auto].
refine(Ygi9(dec_clock x)pre ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj1 Stack)_(Y6o _ _ _ _ _ _ _ Pres)Handles(fun i I=>Keep i ltac:(lia))Slot(fun _=>Marks)Old).
intros q([(i&Small& ->)|Above] &Ne);[|exact(High q Above)].
apply Keep;lia.
- split.
+intros t Eq Dom Byte.
refine(YhFf start(dec_clock x)pre t ev rec bs pl rows n bo arr tx log buf address msg fence first lo kb(YfX3 start x _ _ _ _ _(proj1 Sep0)) (proj1(proj2(proj2 Old)))_ LayoutTick(proj1 Xs)Stack Up Ok Eq Dom Byte).
intros rp par E Bad;exact(Clear rp par(Ygwo(dec_clock x)x rp par eq_refl E)Bad).
+intros en mid rp p Data R Aen Args Call Edge Damage.
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit R))as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.
pose proof(YeG pre en ev rec(eq_sym Data)Stack)as St.
assert(L:Yqc en ev rec).
{ unfold Yqc,Yl;rewrite<-(f_equal fst Data:memory pre=memory en).
exact(YVY _ _ _ _ Up(YRT _ _ _(proj1(proj1(proj2 Xs))))). }
pose proof(YgcW en mid ev rec(proj1 Men)Aen Fr Gap St L Args Call)as Push.
assert(Cs:YaC(dec_clock x)ev rec tail)by exact(conj Ev(conj Cur Spill)).
assert(C:YaC en ev rec tail).
{ exact(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St))) (Yhj pre en ev rec _(eq_sym(f_equal fst Data)) (Ygd7(dec_clock x)pre ev rec tail root stack Cs Nest Up)))). }
pose proof(YgdC en mid ev rec tail root stack C Nest Men Aen Fr Gap St L Push)as Entry.
destruct(YgdF input ctxt s0 k en mid ev rec tail root stack D Here Fr Gap L Entry)as(child&next&cm&Now&_&Step&_).
assert(Lift:YCU(dec_clock x)en ev rec).
{ unfold YCU,Yp3,record_words,Yl.
rewrite<-(f_equal fst Data:memory pre=memory en);exact Up. }
destruct(YhFb(dec_clock x)mid ev rec tail root stack child next rp p pl bs Cs Nest(proj1(proj2(proj1(proj2 Xs))))Now(Ygcx _ _ _ _ _ Lift Step)Edge Damage)as[Cache|(_& -> &Del)].
2:{ exact(YhFe(dec_clock x)pre en mid ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo Nest Xs Hp Hi Ok Data(YhFd input ctxt s0 k en mid ev rec D Here Men Aen Fr Gap St Args Call)Del). }
destruct LayoutTick as(ws&item&labels& (Front&_) &_&_&_&Prefix&_).
pose proof(proj1(proj2(proj2 Ok)ws item kb Prefix))as PreCache.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Hit))as Mh.
pose proof(Ypm pre en ws item PreCache(eq_sym Data) (eq_trans(proj2 Men)(eq_trans(eq_sym(proj2 Mh))(eq_sym Dom))) (eq_trans(Qbk.reached_byte_order _ _ _ _ R)(eq_sym Byte)))as EnCache.
exact(YgyB input ctxt s0 k op h en mid ev rec tail root stack ws item(dec_clock x)pl bs D(reached_trans _ _ _ _ _ _ Sys Hit)Op R Entry Front(proj1 Prefix)EnCache Cache).
Qed.
End Setup.
End Qc7q.
Module Qc7r.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qhr QbcJ QbcI QbcN QmB QbcM QbgP QbZ0 QbmS Qbc7 Qbn3 Qbn4 QT Qag QaF Qbk QaG Qft QGj QbEJ QaM QQ QjM Qbc Qac Qq8 QJ Qab Qaj QlI QN Qlk Qar.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhXb(s:S)r p msg:=Yzf s r p/\ YLG s p msg.
Lemma YhXc(start h t y:S)op value bs pl rows n bo arr tx log buf address msg fence first lo r p:mapped h ->(op=244 \/op=250) ->evaluate(Yh(Yax op),h)=(Some(panSem.Return value),t) ->Yj y=Yj t ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo y ->YhXb y r p msg -> (forall pre,evaluate(Ydu(Yh(Yax op)),h)=(None,pre) ->YgiZ bs tx msg fence first pre) ->exists pre en mid flag,evaluate(Ydu(Yh(Yax op)),h)=(None,pre) /\ Yx pre=Yx en/\reached(Yh(Yax op))h Ybn en/\ evaluate(Ybn,en)=(Some(panSem.Return flag),mid) /\ Ymc en/\ (YhXb en r p msg \/ (flag=ValWord(n2w 1) /\Yj t=Yj mid/\ YhXb mid r p msg)).
Proof.
intros M Op Run Exit Post(Edge&Loss)Setup.
set(body:=Yh(Yax op))in*.
assert(Args:fst(Yls body)=fst(Yls(YpE op)))by(unfold body;destruct Op as[->| ->];reflexivity).
assert(Cut:prefix_target YgI[]body=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yls body))QGj.after_started))by(unfold body;destruct Op as[->| ->];reflexivity).
destruct(YgY4 op body h t value eq_refl Op Args Cut M Run)as(pre&en&mid&flag&post&fin&Pre&Data&R&Call&Recipient&Qg&One&Fp&Mp&Tail&End).
exists pre,en,mid,flag;refine(conj Pre(conj Data(conj R(conj Call(conj Qg _))))).
pose proof(Setup _ Pre)as Ready.
pose proof(path_mapped _ _ _ _ M R)as Me.
destruct(evaluate_invariants _ _ _ _ Pre)as(D&_&B&_).
pose proof(Ygia bs tx msg fence first pre en Data(eq_trans(proj2 Me)(eq_trans(eq_sym(proj2 M))(eq_sym D))) (eq_trans(Qbk.reached_byte_order _ _ _ _ R)(eq_sym B))Ready)as New.
destruct(classic(flag=ValWord(n2w 1)))as[H|Reject].
- right;refine(conj H(conj(One H)_)).
pose proof(eq_trans Exit(One H))as F.
split;[exact(Ygwo y mid r p(eq_sym F)Edge)|].
change(YLG(Yj mid)p msg);rewrite<-F;exact Loss.
- left;destruct New as(Old&ev&rec&Fr&Gap&Live).
pose proof(proj1 Live)as(A&C& (empty&Empty) &_).
pose proof(YgRL en mid ev empty flag(proj1 Me)A Empty Call Reject)as Depth.
refine(Ygws start en y ev rec bs pl rows n bo arr tx log buf address msg fence first lo r p Post A C(YgXs ev rec Fr Gap en mid post fin y flag value Me Live Depth Fp Mp Tail(eq_trans Exit End))_ Edge Loss).
rewrite(f_equal globals Exit:globals y=globals t),(f_equal globals End:globals t=globals fin).
transitivity(FLOOKUP(globals post)(strlit "ws")).
+exact(Yao _ _(proj1 ws_pointer_after_init) (QGj.after_started,post)(proj1 Mp)eq_refl _ _ Tail).
+rewrite(f_equal globals Fp:globals post=globals mid).
exact(Yao _ _(proj1 ws_pointer_after_init) (Ybn,en)(proj1 Me)eq_refl _ _ Call).
Qed.
Lemma YhXd(start h t y z u:S)op exn bs pl rows n bo arr tx log buf address msg fence first lo r p:mapped h ->(op=244 \/op=250) ->evaluate(Yh(Yax op),h)=(Some(Exception(strlit "EvmErr")exn),t) -> (forall en,reached(Yh(Yax op))h Ybn en ->YZ en) ->Yj z=Yj t ->FLOOKUP(locals z)(strlit "err")=Some exn ->evaluate(Yxl,z)=(None,u) ->Yj y=Yj u ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo y ->YhXb y r p msg -> (forall pre,evaluate(Ydu(Yh(Yax op)),h)=(None,pre) ->YgiZ bs tx msg fence first pre) -> (evaluate(Ydu(Yh(Yax op)),h)=(Some(Exception(strlit "EvmErr")exn),t) /\ YhXb t r p msg) \/exists pre en mid,evaluate(Ydu(Yh(Yax op)),h)=(None,pre) /\ Yx pre=Yx en/\reached(Yh(Yax op))h Ybn en/\ Ymc en/\evaluate(Ybn,en)=(Some(Exception(strlit "EvmErr")exn),mid) /\ Yj t=Yj mid/\ YhXb en r p msg.
Proof.
intros M Op Run Arena Z Err Catch Fin Post(Edge&Loss)Setup.
pose proof(YI _ _ _ _ Run M)as Mt.
set(body:=Yh(Yax op))in*.
assert(Args:fst(Yls body)=fst(Yls(YpE op)))by(unfold body;destruct Op as[->| ->];reflexivity).
assert(Cut:prefix_target YgI[]body=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yls body))QGj.after_started))by(unfold body;destruct Op as[->| ->];reflexivity).
destruct(YfRU op body h t exn Op Args Cut M Run)as[Early|(pre&en&mid&Pre&Data&R&Qg&Call&End)].
- left;split;[exact Early|].
destruct(YgXu start t y z u exn bs pl rows n bo arr tx log buf address msg fence first lo Mt Z Err Catch Fin Post)as(ev&rec&A&C&W).
refine(Ygws start t y ev rec bs pl rows n bo arr tx log buf address msg fence first lo r p Post A C W _ Edge Loss).
rewrite(f_equal globals Fin:globals y=globals u),<-(f_equal globals Z:globals z=globals t).
assert(Mz:mapped z)by(change(mapped(Yj z));rewrite Z;exact Mt).
exact(Yao _ _(proj1 ws_pointer_after_init) (Yxl,z)(proj1 Mz)eq_refl _ _ Catch).
- right;exists pre,en,mid;refine(conj Pre(conj Data(conj R(conj Qg(conj Call(conj End _)))))).
pose proof(Setup _ Pre)as Ready.
pose proof(path_mapped _ _ _ _ M R)as Me.
destruct(evaluate_invariants _ _ _ _ Pre)as(D&_&B&_).
pose proof(Ygia bs tx msg fence first pre en Data(eq_trans(proj2 Me)(eq_trans(eq_sym(proj2 M))(eq_sym D))) (eq_trans(Qbk.reached_byte_order _ _ _ _ R)(eq_sym B))Ready)as New.
destruct New as(Old&ev&rec&Fr&Gap&Live).
pose proof(proj1 Live)as(A&C&_).
pose proof(YgY6 ev rec Fr Gap en mid exn Me(Arena en R)Live Call)as W.
pose proof(YHl ev rec mid t End(proj1(proj1 W)))as Wt.
destruct(YgXu start t y z u exn bs pl rows n bo arr tx log buf address msg fence first lo Mt Z Err Catch Fin Post)as(e&rt&Et&Ct&Wy).
pose proof(proj1(proj1(proj1 Wt)))as(Ev&Cur&_).
unfold YF in Et,Ev;rewrite Ev in Et;injection Et as<-;rewrite Cur in Ct;injection Ct as<-.
refine(Ygws start en y ev rec bs pl rows n bo arr tx log buf address msg fence first lo r p Post A C(YvR ev rec _ _ _ W(YvR ev rec _ _ _ Wt Wy))_ Edge Loss).
rewrite(f_equal globals Fin:globals y=globals u).
assert(Mz:mapped z)by(change(mapped(Yj z));rewrite Z;exact Mt).
transitivity(FLOOKUP(globals z)(strlit "ws")).
+exact(Yao _ _(proj1 ws_pointer_after_init) (Yxl,z)(proj1 Mz)eq_refl _ _ Catch).
+rewrite(f_equal globals Z:globals z=globals t),(f_equal globals End:globals t=globals mid).
exact(Yao _ _(proj1 ws_pointer_after_init) (Ybn,en)(proj1 Me)eq_refl _ _ Call).
Qed.
End Qc7r.
Module Qc7s.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbwi QbcP QmB Qc7r Qc7q QbgP QbmS Qbc7 Qbn3 QbmU QbmT QT FrameIterationWork Qbk Qft QQ Qbc Qac QJ Qab Qaj QlI QY QN Qlk Qar.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhXe(start s y:S)bs pl rows n bo arr tx log buf address msg fence first lo rp p:mapped(dec_clock s) ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo y -> (forall en,reached YR(dec_clock s)Ybn en ->YZ en) ->YhXZ bs pl tx msg fence first(dec_clock s) ->YhXb y rp p msg ->YzT(dec_clock s)y(fun op h t r=>Yzf t rp p/\YLG t p msg/\Y0S h t pl bs msg rp p/\ FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\YhFW s t pl bs p) ->YzT(dec_clock s)y(fun op h t r=>(Yzf t rp p/\YLG t p msg/\Y0S h t pl bs msg rp p/\ FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\YhFW s t pl bs p) /\(op=240 \/op=241 \/op=242 \/op=245)).
Proof.
intros M Post Arena Setup Damage(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run& (Park&Lost0&W&Ws&Changes) &End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj(conj(conj Park(conj Lost0(conj W(conj Ws Changes))))_)End))))))))).
enough(Exclude:~(w2n b=244 \/w2n b=250))by(clear - Kind Exclude;lia).
intro Op.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite E;exact M).
pose proof(fun pre r=>Setup _(w2n b)h pre r Site eq_refl Op Path E)as Step.
assert(Ready:forall pre,evaluate(Ydu(Yh(Yax(w2n b))),h)=(None,pre) ->YgiZ bs tx msg fence first pre).
{ intros pre Pre;exact(proj1(Step pre None Pre Logic.I)). }
assert(Clear:forall pre en,evaluate(Ydu(Yh(Yax(w2n b))),h)=(None,pre) ->Yx pre=Yx en ->reached(Yh(Yax(w2n b)))h Ybn en ->Yya en msg).
{ intros pre en Pre Data R.
pose proof(path_mapped _ _ _ _ Mh R)as Me.
destruct(evaluate_invariants _ _ _ _ Pre)as(D&_&B&_).
exact(proj1(proj2(Step pre None Pre Logic.I))en Data(eq_trans(proj2 Me)(eq_trans(eq_sym(proj2 Mh))(eq_sym D))) (eq_trans(Qbk.reached_byte_order _ _ _ _ R)(eq_sym B))). }
destruct End as[(v&Ret&Fin)|(exn&z&u&Ret&Z&Err&Catch&Fin)].
- destruct(YhXc start h t y(w2n b)v bs pl rows n bo arr tx log buf address msg fence first lo rp p Mh Op(eq_trans Run(f_equal(fun a=>(a,t))Ret))Fin Post Damage Ready)as(pre&en&mid&flag&Pre&Data&R&Call&Args&Loss).
pose proof(Clear pre en Pre Data R)as Good.
destruct Loss as[(Edge&Lost)|(-> &Exit&Bad)];[exact(False_rect _(Good rp p Edge Lost))|].
refine(proj2(proj2(Step pre None Pre Logic.I))en mid rp p Data R(Arena en(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Path R)))Args Call(proj1 Bad)_).
change(YhFW(dec_clock s) (Yj mid)pl bs p);rewrite<-Exit.
destruct Changes as[Cache|[Pkt|(No&Old)]].
+left;exact Cache.
+right;left;exact Pkt.
+right;right;split;[exact No|].
intros rp1 Parked;exact(Old rp1(Ygwo(dec_clock s)s rp1 p eq_refl Parked)).
- destruct(YhXd start h t y z u(w2n b)exn bs pl rows n bo arr tx log buf address msg fence first lo rp p Mh Op(eq_trans Run(f_equal(fun a=>(a,t))Ret)) (fun en R=>Arena en(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Path R)))Z Err Catch Fin Post Damage Ready)as[(Early&Edge&Lost)|(pre&en&mid&Pre&Data&R&_&_&_&Edge&Lost)].
+exact(proj1(proj2(Step t _ Early eq_refl))t eq_refl eq_refl eq_refl rp p Edge Lost).
+exact(Clear pre en Pre Data R rp p Edge Lost).
Qed.
End Qc7s.
Module Qc7t.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbeJ QmB QbeH Q9A Qbca QO0 QbeG QbgI QbgY QbgP QbgW QbZA Q7X QE5 QbWs Qbn3 QbmT Qbwm Qbe6 QcE Qas QzG QZ QT Qan QaF FrameIterationWork Qbl QaG Qft Qah Qzs QaE QoL Qbo QmL QQ Qbu Qac Qai QJ Qab Qaj Q6B QY QN QG Qaz QdB Qar.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.
Section Setup.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhXf(s:S):Prop:=forall d op h pre r,reached YR s Yz d ->Yj d=Yj s -> (op=241 \/op=242) ->reached Yz d(Yh(Yax op))h ->Yj h=Yj s ->evaluate(before_mark Yb8(Yh(Yax op)),h)=(r,pre) ->YaX r ->YgiZ bs tx msg fence first pre/\ forall t,Yx pre=Yx t ->memaddrs t=memaddrs pre ->be t=be pre ->Yya t msg.
Lemma YhXg input ctxt s0 k sys lower x kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YR(dec_clock x) ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YZ x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo x ->Yb4 start x ->YfD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->Yb7 x tx ->Yfn bs tx msg fence first(dec_clock x) ->Yya x msg ->YhXf(dec_clock x).
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0(e0&bankrec&t0&b0&st0&Bank&_&_&_&_&Buf&_)Joint TxOrder Old Clear d op h pre r LocalSite Frame Op LocalHit H Exec Flow.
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
assert(Ok:YFi(dec_clock x)pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(YgdW(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Sys Hit U P Time Sponge Order Before After LayoutTick).
apply(Ygiw(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb h op ev D Sys Hit U P Time Sponge Order Before After LayoutTick Op Mh Eh H Arena Init Seed Target).
apply(YgdT(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Sys Hit U P Time Sponge Order Before After LayoutTick).
apply(YgdR(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev lower D Sys Hit U P Time Sponge Order Op Mh H Arena Init Ix).
apply(YgYv(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo h op ev Op H Arena Init Mh Before After Safe).
refine(YgSR(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo start h pre _ r ev root stack rec tail l kb Kind Origin H Exec Flow Before After M Buf Arena Mx Nest Xs LayoutTick Init Safe Seed _).
intros(_&_&GoodPre);exact(Missing GoodPre). }
destruct(Ygiy(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h pre op r ev rec kb D Sys Hit U P Time Sponge Order Op H Exec Flow Before After Buf Arena Fr Gap(proj1 Xs)LayoutTick Init Safe Seed Target)as(((((Pres&Stack&_&Slot) & (_&a&b&New) & (IxPre&OrderPre&Marks) &Msg&High) &_) &Keep) &Sender&Watch).
pose proof(Ygcw(dec_clock x)pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo Nest Xs Hp Hi Ok High Keep Slot)as Up.
assert(Handles:forall i,List.In i[32;152;160] ->Yl pre msg i=Yl(dec_clock x)msg i).
{ intros i[<-|I];[exact Msg|].
refine(YZp(dec_clock x)pre ev msg(proj2(proj2 Linked)) (proj2(proj2 New))_ i ltac:(cbn in I;lia)).
intros j J;exact(proj2(proj2(proj2 Up))j ltac:(cbn;lia)). }
split.
- split;[|exists ev,rec;auto].
refine(Ygi9(dec_clock x)pre ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj1 Stack)_(Y6o _ _ _ _ _ _ _ Pres)Handles(fun i I=>Keep i ltac:(lia))Slot(fun _=>Marks)Old).
intros q([(i&Small& ->)|Above] &Ne);[|exact(High q Above)].
apply Keep;lia.
- intros t Eq Dom Byte.
refine(YhFf start(dec_clock x)pre t ev rec bs pl rows n bo arr tx log buf address msg fence first lo kb(YfX3 start x _ _ _ _ _(proj1 Sep0)) (proj1(proj2(proj2 Old)))_ LayoutTick(proj1 Xs)Stack Up Ok Eq Dom Byte).
intros rp par E Bad;exact(Clear rp par(Ygwo(dec_clock x)x rp par eq_refl E)Bad).
Qed.
End Setup.
End Qc7t.
Module Qc7u.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qhr Qbeq QbcJ Qbwi QbcP QbcI QmB Qc7t Qbev Qc7r QbgP QbmS Qbc7 QbmU QbmT Qbn4 QzG QT Qag QaF FrameIterationWork Qbk Qbl QaG Qft QFJ QCM QRF Qbo QaM QQ Qbc Qac QJ Qab Qaj QY QN Qlk Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhXh(f:decl 64) (h t:S) (r:option(result 64))msg:Prop:=exists pre u target ev,evaluate(before_mark Yb8(Yh f),h)=(None,pre) /\ caller_path Yb8 target u(Yh f)h/\Yx pre=Yx u/\ Yya u msg/\YgfA f h u t ev r.
Lemma YhXi(start h t y:S)f r bs pl rows n bo arr tx log buf address msg fence first lo rp p: (f=guestFn_op_call \/f=guestFn_op_callcode) ->mapped h ->evaluate(Yh f,h)=(r,t) -> ((exists val,r=Some(panSem.Return val) /\Yj y=Yj t) \/ (exists ex z v,r=Some(Exception(strlit "EvmErr")ex) /\Yj z=Yj t/\ FLOOKUP(locals z)(strlit "err")=Some ex/\evaluate(Yxl,z)=(None,v) /\Yj y=Yj v)) ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo y -> (forall en,reached(Yh f)h Ybn en ->YZ en) -> (forall pre rr,evaluate(before_mark Yb8(Yh f),h)=(rr,pre) ->YaX rr ->YgiZ bs tx msg fence first pre/\ forall u,Yx pre=Yx u ->memaddrs u=memaddrs pre ->be u=be pre ->Yya u msg) ->YhXb t rp p msg ->YhXb y rp p msg ->YhXh f h t r msg.
Proof.
intros Kind M Run End Post Arena Setup(Et&Lt) (Ey&Ly).
assert(Flow:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct End as[(v&Eq&_)|(ex&z&q&Eq&_)];[left;now exists v|right;now exists ex]. }
destruct(Ygeq h t f r bs(fun _=>True)Kind Flow Run(fun _ _=>Logic.I))as[(ex&Early&_)|(target&pre&u&last&Cut&Exec&Data&Path&At&Bind&Exit&_)].
{ destruct(Setup t _ Early eq_refl)as(_&Clear).
exact(False_rect _(Clear t eq_refl eq_refl eq_refl rp p Et Lt)). }
destruct(Setup pre None Exec Logic.I)as(Ok&Clear).
pose proof(evaluate_invariants _ _ _ _ Exec)as(D&_&B&_).
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(Ygia bs tx msg fence first pre u Data(eq_trans(proj2 Mu)(eq_trans(eq_sym(proj2 M))(eq_sym D))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym B))Ok)as New.
destruct New as(Old&ev&rec&Fr&Gap&Stack).
pose proof(Clear u Data(eq_trans(proj2 Mu)(eq_trans(eq_sym(proj2 M))(eq_sym D))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym B)))as Good.
exists pre,u,target,ev;refine(conj Exec(conj Path(conj Data(conj Good _)))).
assert(No:~Yuw ev rec u last).
{ intro W.
assert(Same:FLOOKUP(globals last)(strlit "ws")=FLOOKUP(globals u)(strlit "ws")).
{ exact(Yao _ _(proj1 ws_pointer_after_init) (_,u) (proj1 Mu) (proj1(Yaf _ _(proj1 ws_pointer_after_init) (Yh f)h _ u(proj1 M)ltac:(destruct Kind as[->| ->];reflexivity)At))_ _ Bind). }
assert(Fail:Yuw ev rec u y ->FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") ->False).
{ intros Ref Key.
destruct(Ygws start u y ev rec bs pl rows n bo arr tx log buf address msg fence first lo rp p Post(proj1(proj1 Stack))(proj1(proj2(proj1 Stack)))Ref Key Ey Ly)as(E&L).
exact(Good rp p E L). }
destruct End as[(v&_&Eq)|(ex&z&v&_&Z&Err&Catch&Fin)].
- apply(Fail(YvR ev rec u last y W(YHl ev rec last y(eq_trans Eq Exit)(proj1(proj1 W))))).
rewrite(f_equal globals(eq_trans Eq Exit):globals y=globals last);exact Same.
- pose proof(YI _ _ _ _ Bind Mu)as Ml.
destruct(YgXu start last y z v ex bs pl rows n bo arr tx log buf address msg fence first lo Ml(eq_trans Z Exit)Err Catch Fin Post)as(e&rc&E&C&W2).
pose proof(proj1(proj1(proj1 W)))as(A&Cur&_).
unfold YF in E;rewrite A in E;injection E as<-;rewrite Cur in C;injection C as<-.
apply(Fail(YvR ev rec u last y W W2)).
assert(Mz:mapped z)by(change(mapped(Yj z));rewrite Z,Exit;exact Ml).
rewrite(f_equal globals Fin:globals y=globals v).
transitivity(FLOOKUP(globals z)(strlit "ws")).
+exact(Yao _ _(proj1 ws_pointer_after_init) (Yxl,z)(proj1 Mz)eq_refl _ _ Catch).
+rewrite(f_equal globals(eq_trans Z Exit):globals z=globals last);exact Same. }
enough(YgfA f h u last ev r)as(en&mid&val&Eq&Reach&A&G&Gen&E&Addr).
{ exists en,mid,val;exact(conj Eq(conj Reach(conj A(conj G(conj Gen(conj(eq_trans Exit E)Addr)))))). }
destruct Kind as[->| ->].
- destruct Y41 as(C&Sh&Ft);rewrite C in Cut;injection Cut as<-.
rewrite Sh,call_tail_shape in At,Bind.
exact(YgfD _ h u last ev rec M Fr Gap Stack No YCZ Yvi r(or_intror eq_refl)(or_intror eq_refl)Ft At Bind Flow Arena).
- destruct cc_cut as(C&Sh&Ft);rewrite C in Cut;injection Cut as<-.
rewrite Sh,cc_tail_shape in At,Bind.
exact(YgfD _ h u last ev rec M Fr Gap Stack No YAh cc_pay r(or_introl eq_refl)(or_introl eq_refl)Ft At Bind Flow Arena).
Qed.
Lemma YhXj(start s y:S)bs pl rows n bo arr tx log buf address msg fence first lo rp p:mapped(dec_clock s) ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo y -> (forall en,reached YR(dec_clock s)Ybn en ->YZ en) ->YhXf bs tx msg fence first(dec_clock s) ->YhXb y rp p msg ->YzT(dec_clock s)y(fun op h t r=>(Yzf t rp p/\YLG t p msg/\Y0S h t pl bs msg rp p/\ FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\YhFW s t pl bs p) /\(op=240 \/op=241 \/op=242 \/op=245)) ->YzT(dec_clock s)y(fun op h t r=>(Yzf t rp p/\YLG t p msg/\Y0S h t pl bs msg rp p/\ FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\YhFW s t pl bs p) /\((op=240 \/op=245) \/ ((op=241 \/op=242) /\YhXh(Yax op)h t r msg))).
Proof.
intros M Post Arena Setup Damage(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run& (Old&Ops) &End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj(conj Old _)End))))))))).
destruct(classic(w2n b=240 \/w2n b=245))as[Yes|No];[now left|right].
assert(Op:w2n b=241 \/w2n b=242)by lia.
split;[exact Op|].
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite E;exact M).
refine(YhXi start h t y(Yax(w2n b))r bs pl rows n bo arr tx log buf address msg fence first lo rp p _ Mh Run End Post(fun en R=>Arena en(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Path R))) (fun pre rr Exec=>Setup _(w2n b)h pre rr Site eq_refl Op Path E Exec) (conj(proj1 Old)(proj1(proj2 Old)))Damage).
destruct Op as[->| ->];[now left|now right].
Qed.
End Qc7u.
Module Qc7v.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qoa QcD Qbe9 Qbwi QbcP Qe5 Q18 QbeJ QmB QbeH Q9A Qbca Qc7u QO0 Qbx3 QbeG Qbwj QbgK QbgS QbgI Qbno QbgY QDQ QbgV QbgU QbgW QEF QbZA QbmS Qbc7 Qbwl QE5 QbWs Qbn3 QbmU Qbmi Qbdr Qbe6 QqS QcE Qas QZ QT Qb1 Qan QaF FrameIterationWork Qbk QbJ QaG Qft Qah Qzs QaE QoL Qbo QmL QQ Qbu Qac Qai QJ QaU Qab Qaj QY QN QG Qaz Qlk QdB Qar.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.
Section Setup.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhXk input ctxt s0 k sys lower x kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YR(dec_clock x) ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YZ x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo x ->Yb4 start x ->YfD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->Yb7 x tx ->Yfn bs tx msg fence first(dec_clock x) ->forall d op h t rv rp p,reached YR(dec_clock x)Yz d ->Yj d=Yj(dec_clock x) -> (op=241 \/op=242) ->reached Yz d(Yh(Yax op))h ->Yj h=Yj(dec_clock x) -> (forall site,reached YR(dec_clock x)Ybn site ->YZ site) ->YhXh(Yax op)h t rv msg ->Yzf t rp p ->YhFW x t pl bs p ->False.
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0(e0&bankrec&t0&b0&st0&Bank&_&_&_&_&Buf&_)Joint TxOrder Old d op h t rv rp p LocalSite Frame Op LocalHit H Arenas(pre&u&target&e&Exec&Path&Eq&_&en&mid&value&Ret&Reach&Act&Data&Gen&Out&Addresses&_)Edge Damage.
assert(Flow:YaX(@None(result 64)))by exact Logic.I.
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
assert(Ok:YFi(dec_clock x)pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(YgdW(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Sys Hit U P Time Sponge Order Before After LayoutTick).
apply(Ygiw(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb h op ev D Sys Hit U P Time Sponge Order Before After LayoutTick Op Mh Eh H Arena Init Seed Target).
apply(YgdT(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Sys Hit U P Time Sponge Order Before After LayoutTick).
apply(YgdR(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev lower D Sys Hit U P Time Sponge Order Op Mh H Arena Init Ix).
apply(YgYv(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo h op ev Op H Arena Init Mh Before After Safe).
refine(YgSR(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo start h pre _ None ev root stack rec tail l kb Kind Origin H Exec Flow Before After M Buf Arena Mx Nest Xs LayoutTick Init Safe Seed _).
intros(_&_&GoodPre);exact(Missing GoodPre). }
destruct(Ygiy(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h pre op None ev rec kb D Sys Hit U P Time Sponge Order Op H Exec Flow Before After Buf Arena Fr Gap(proj1 Xs)LayoutTick Init Safe Seed Target)as(((((Pres&Stack&_&Slot) & (_&a&b&New) & (IxPre&OrderPre&Marks) &Msg&High) &_) &Keep) &Sender&Watch).
pose proof(Ygcw(dec_clock x)pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo Nest Xs Hp Hi Ok High Keep Slot)as Up.
pose proof(reached_trans _ _ _ _ _ _ Hit Reach)as At.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.
pose proof(Arenas en(reached_trans _ _ _ _ _ _ LocalSite(reached_trans _ _ _ _ _ _ LocalHit Reach)))as Aen.
assert(Same:Yx en=Yx pre)by exact(eq_trans Data(eq_sym Eq)).
pose proof(YeG pre en ev rec Same Stack)as St.
pose proof(YVY _ _ _ _ Up(YRT _ _ _(proj1(proj1(proj2 Xs)))))as Log.
assert(L:Yqc en ev rec)by(unfold Yqc,Yl;rewrite(f_equal fst Same:memory en=memory pre);exact Log).
assert(Cs:YaC(dec_clock x)ev rec tail)by exact(conj Ev(conj Cur Spill)).
assert(Chain:YaC pre ev rec tail).
{ exact(conj(proj1(proj1 Stack))(conj(proj1(proj2(proj1 Stack))) (Ygd7(dec_clock x)pre ev rec tail root stack Cs Nest Up))). }
destruct LayoutTick as(ws&item&labels&Work&_&_&_&Prefix&_&Regions).
destruct(Y8J pre bs pl rows n bo arr tx log buf address msg fence first lo labels(proj1(proj2 Ok)labels Regions) (proj1 IxPre)OrderPre Marks)as(Tables&Journal).
pose proof(Y3D(dec_clock x)h pre ev bs pl rows n bo arr tx log buf msg fence first Fr H Seed Target(conj Msg High)Pres)as Input.
assert(Rows:YBm en).
{ refine(Y3o _ _ _ _ _ _ Exec Reach Eq Same Addresses _).
exact(Y0B h pre u ev(Yax op)target bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Kind Mh Fr Eh Path Tables Journal Input). }
pose proof(Ygis pre en mid ev rec tail root stack Men Aen Same Fr Gap Stack Chain Nest Log Rows Gen)as Entry.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ At))as Clock.
pose proof Clock as Low;rewrite Gen in Low;cbn[snd]in Low.
destruct(Ygiu input ctxt s0 k lower en mid ev rec tail root stack D U P Low Gen Here Fr Gap L Entry)as(child&next&cm&Now&_&Step&_).
assert(Lift:YCU(dec_clock x)en ev rec).
{ unfold YCU,Yp3,record_words,Yl.
rewrite(f_equal fst Same:memory en=memory pre);exact Up. }
assert(Dmg:YhFW(dec_clock x)mid pl bs p).
{ unfold YhFW,YgwG,YgwF,YhFU,Yl in Damage.
rewrite(f_equal memory Out:memory t=memory mid)in Damage.
destruct Damage as[(w&q&Live0&Rest)|[Bad|[Inactive NoneParked]]].
- left;exists w,q;split;[exact(Ypm x(dec_clock x)w q Live0 eq_refl eq_refl eq_refl)|exact Rest].
- right;left;exact Bad.
- right;right;split;[exact Inactive|].
intros j E;exact(NoneParked j(Ygwo(dec_clock x)x j p eq_refl E)). }
destruct(YhFb(dec_clock x)mid ev rec tail root stack child next rp p pl bs Cs Nest(proj1(proj2(proj1(proj2 Xs))))Now(Ygcx _ _ _ _ _ Lift Step) (Ygwo t mid rp p(eq_sym Out)Edge)Dmg)as[Cache|(_& -> &Del)].
2:{ exact(YhFe(dec_clock x)pre en mid ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo Nest Xs Hp Hi Ok(eq_sym Same) (YhG8 input ctxt s0 k lower en mid ev rec D Here Men Aen Fr Gap St Rows U P Low Gen)Del). }
pose proof(proj1(proj2(proj2 Ok)ws item kb Prefix))as PreCache.
pose proof Cache as(w&q&Other&_&Base&Fit&_).
destruct(live_cache_unique(dec_clock x)ws item w q(proj1 Prefix)Other)as(-> & ->).
pose proof(evaluate_invariants _ _ _ _ Exec)as(Dp&_&Bp&_).
pose proof(evaluate_invariants _ _ _ _ Gen)as(Dt&_&Bt&_).
assert(De:memaddrs en=memaddrs pre)by(now rewrite Dp,(proj2 Men),(proj2 Mh)).
assert(Be:be en=be pre)by(rewrite Bp;exact(reached_byte_order _ _ _ _ Reach)).
pose proof(YTe h pre u en ev(Yax op)target bs tx msg fence first Kind Mh Fr Eh Path Eq Addresses Input)as Keys.
pose proof(Ypm pre en ws item PreCache Same De Be)as(hp1&_&_&_&Floor&Name&_).
assert(BaseLow:sourceBase<=w2n bs)by(change(2701132496<=w2n bs)in Sponge;unfold sourceBase;lia).
destruct(YgyZ pre bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws sys input ctxt s0 k lower en mid ev rec tail root stack D U P Sys At ltac:(unfold sourceBase in Floor;lia)ltac:(lia)Work(proj1 Work)Name Same De Be Clock BaseLow Tables Journal Keys Entry Dt Bt)as(_&Band).
exact(Ygya(dec_clock x)pre mid ws item pl bs(proj1 Prefix)PreCache Band Cache).
Qed.
Lemma YhXl y rp p input ctxt s0 k sys lower x kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YR(dec_clock x) ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YZ x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo x ->Yb4 start x ->YfD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->Yb7 x tx ->Yfn bs tx msg fence first(dec_clock x) -> (forall site,reached YR(dec_clock x)Ybn site ->YZ site) ->YzT(dec_clock x)y(fun op h t r=>(Yzf t rp p/\YLG t p msg/\Y0S h t pl bs msg rp p/\ FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\YhFW x t pl bs p) /\((op=240 \/op=245) \/ ((op=241 \/op=242) /\YhXh(Yax op)h t r msg))) ->YzT(dec_clock x)y(fun op h t r=>(Yzf t rp p/\YLG t p msg/\Y0S h t pl bs msg rp p/\ FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\YhFW x t pl bs p) /\(op=240 \/op=245)).
Proof.
intros D start main U P Sys Iter Time Sponge KeyGap Before After Arena Layout Sep Bank Joint Fields Old Arenas(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run& (Facts&Ops) &End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj(conj Facts _)End))))))))).
destruct Ops as[Yes|(Op&Push)];[exact Yes|exfalso].
destruct Facts as(Edge&_&_&_&Damage).
exact(YhXk input ctxt s0 k sys lower x kb D U P Sys Iter Time Sponge KeyGap Before After Arena Layout Sep Bank Joint Fields Old _(w2n b)h t r rp p Site eq_refl Op Path E Arenas Push Edge Damage).
Qed.
End Setup.
End Qc7v.
Module Qc7w.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import Q9A QbgH QEF QE5 QbmU QbmT Qbdr Qhh Qb1 QbJ QaG Q6B Qa2 Qih.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhXm(start s pre t:S)ev rec bs pl rows n bo arr tx log buf address msg fence first lo kb:Yw9 start s bs tx msg fence first ->YXG bs tx msg fence first s ->Yya s msg ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YaE s ev rec ->YCU s pre ev rec ->YfN s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w t ->record_words pre t rec ->Yya t msg.
Proof.
intros(((e&top&tail&root&stack& ((Act&Cur&_) &_) &N&Spill&_) &Full) &Chain)Read Clear(ws&item&L&_&_&_&Loc&Prefix&_) ((A&C&_) &_)Up(((_& ((Et&Ct&_) &_) &_) & ((_&Cache) &_) &_&_&Hi) &_)Keep r p(e1&rec1&tail1& (A1&C1&Sp) &Edge)Loss.
unfold YF in Act,A,Et;rewrite A in Act;injection Act as<-.
rewrite C in Cur;injection Cur as<-.
rewrite Et in A1;injection A1 as<-;rewrite Ct in C1;injection C1 as<-.
assert(Cs:YaC s ev rec tail)by exact(conj A(conj C Spill)).
pose proof(YqU s t ev rec _ _ Spill(proj1(Yra _ _ _ _ _ N)))as Trans.
assert(V:spill_chain t ev rec((ev,rec)::tail)).
{ apply Trans;intros q([(i&Small& ->)|Above] &_).
- exact(eq_trans(Keep i ltac:(lia))(proj1(proj2 Up)i ltac:(lia))).
- exact(Hi q Above). }
pose proof(YmQ t ev rec _ V _ Sp)as Same;injection Same as<-.
destruct(Full ev rec tail Cs)as((_&_& (_&Tf&_) &_) &_).
pose proof(proj1 Prefix)as Live.
pose proof Live as(hp&Ptr&_).
refine(Ygvm s t ev rec tail root stack r p bs pl tx msg fence first hp ws item item Cs N Tf Edge Hi(Chain ev rec tail Cs)Read Clear Ptr Live Loc _(proj1(Cache ws item kb Prefix))Loss).
intros X Away _;exact Away.
Qed.
End Qc7w.
Module Qc7x.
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
Import Qhr QbdH QXZ QbcJ QbcI QmB QbmS Qbc7 QbmT Qbn4 Qag Qb1 QaF Qap QaG Qbo QQ Qab QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhXn(start h t y u en mid a last:S)second ev rec r bs pl rows n bo arr tx log buf address msg fence first lo rp p:Ygn start bs pl rows n bo arr tx log buf address msg fence first lo y ->Yzf y rp p ->YLG y p msg ->mapped h ->evaluate(creation_body second,h)=(r,t) -> ((exists v,r=Some(panSem.Return v) /\Yj y=Yj t) \/ (exists ex z q,r=Some(Exception(strlit "EvmErr")ex) /\Yj z=Yj t/\ FLOOKUP(locals z)(strlit "err")=Some ex/\evaluate(Yxl,z)=(None,q) /\Yj y=Yj q)) ->mapped en ->YH ev ->w2n rec+104<=w2n ev ->Y47 u en mid t r ->Yj mid=Yj last ->YaE a ev rec ->Yya a msg ->FLOOKUP(globals a)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") ->Yuw ev rec a last ->False.
Proof.
intros Head Edge Damage M Run End Me Fr Gap Out Exit St Clear World Reject.
assert(Fl:YaX r)by(destruct End as[(v& -> &_)|(ex&w&q& -> &_)];[exact I|reflexivity]).
pose proof(Ygag u en mid t a last ev rec r Me Fr Gap Fl Out Exit Reject)as Back.
assert(W:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals a)(strlit "ws")).
{ rewrite World;exact(Yao _ _(proj1 ws_pointer_after_init)(creation_body second,h) (proj1 M)ltac:(destruct second;reflexivity)_ _ Run). }
enough(R:Yuw ev rec t y/\FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals t)(strlit "ws")).
{ destruct(Ygws start a y ev rec bs pl rows n bo arr tx log buf address msg fence first lo rp p Head(proj1(proj1 St)) (proj1(proj2(proj1 St))) (YvR ev rec a t y Back(proj1 R)) (eq_trans(proj2 R)W)Edge Damage)as(E&Bad).
exact(Clear rp p E Bad). }
destruct End as[(v&_&Fin)|(exn&z&q&_&Z&Err&Catch&Fin)].
- split;[exact(YHl ev rec t y Fin(proj1(proj1 Back)))|now rewrite(f_equal globals Fin:globals y=globals t)].
- pose proof(YI _ _ _ _ Run M)as Mt.
destruct(YgXu start t y z q exn bs pl rows n bo arr tx log buf address msg fence first lo Mt Z Err Catch Fin Head)as(e&cr&A&C&R).
pose proof(proj1(proj1(proj1 Back)))as(E&Cur&_).
unfold YF in E,A;rewrite E in A;injection A as<-.
rewrite Cur in C;injection C as<-.
split;[exact R|].
rewrite(f_equal globals Fin:globals y=globals q),<-(f_equal globals Z:globals z=globals t).
assert(Mz:mapped z)by(change(mapped(Yj z));rewrite Z;exact Mt).
exact(Yao _ _(proj1 ws_pointer_after_init) (Yxl,z)(proj1 Mz)eq_refl _ _ Catch).
Qed.
End Qc7x.
Module Qc7y.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QWa QfZ Qbm1 Q9A Qdl QE5 Q06 QqS Qas QT QDz QU QaF Qap Qyf QaE QQ Qba Qac QJ QY QN QG.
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
Theorem YhXo input ctxt s0 k d kb ev rec(u t:S)v addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d(Yh guestFn_modify_state_commit)u ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YH ev ->w2n rec+104<=w2n ev ->mapped u ->Ya u(strlit "addr")addr ->Ycp bs tx msg fence first u addr ->Live ev rec(ev+n2w 112)%w u ->evaluate(Yh guestFn_modify_state_commit,u)=(Some(panSem.Return v),t) ->forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory u a.
Proof.
intros D start Site Path Order Before After Layout Fr Gap M Arg Key LiveU Run.
destruct Layout as(ws&item&L&_&_&_&_&_&_&Seed).
destruct LiveU as(((_&Stack&_) & ((Rows&_) &_) & ((Ix&_) &Fields&Links) &_) &_).
pose proof(Rows L Seed)as At.
destruct(Y8J u bs pl rows n bo arr tx log buf address msg fence first lo L At Ix Fields Links)as((RM&Index&Floor&All) &J).
destruct At as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
destruct Dir as(_&_&_&_&_&_&_&Cap&_).
pose proof RM as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(Ykt input ctxt s0 k d _ u D Site Path)as(base&BG&K).
rewrite B in BG;injection BG as<-.
assert(Range:Ynu tx addr \/Yci u bs tx msg fence first addr).
{ destruct Key as[[Low|High]|Own];[left;left;lia|left;now right|now right]. }
destruct(YgyJ u t bs pl rows n bo arr tx log builder msg fence first v addr M RM Index Floor All Order K Before After J Cap Arg Range Run)as(_&_&_&_&_&_&Early).
intros a Low Upper;exact(Early a(conj Low Upper)).
Qed.
Lemma YhXp input ctxt s0 k d kb ev rec(post u after:S)addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d after_sender post ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YH ev ->w2n rec+104<=w2n ev ->mapped post ->Live ev rec(ev+n2w 112)%w u ->Ygue s bs pl rows n bo arr tx log buf address msg fence first lo post u after ev rec addr ->forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory after a=memory u a.
Proof.
intros D start Site Path Order Before After Layout Fr Gap Mp Lu(_&At&A&Key&v&t&Edit&E)q Low Upper.
rewrite(f_equal memory E:memory after=memory t).
exact(YhXo input ctxt s0 k d kb ev rec u t v addr D Site(reached_trans _ _ _ _ _ _ Path At)Order Before After Layout Fr Gap(path_mapped _ _ _ _ Mp At)A Key Lu Edit q Low Upper).
Qed.
End Loss.
End Qc7y.
