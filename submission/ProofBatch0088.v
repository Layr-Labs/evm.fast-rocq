From Candidate Require Import ProofBatch0055 ProofBatch0006 ProofBatch0002 ProofBatch0076 ProofBatch0054 ProofBatch0047 ProofBatch0040 ProofBatch0011 ProofBatch0003 ProofBatch0000 ProofBatch0012 ProofBatch0007 ProofBatch0013 ProofBatch0036 ProofBatch0021 ProofBatch0070 ProofBatch0077 ProofBatch0057 ProofBatch0074 ProofBatch0075 ProofBatch0024 ProofBatch0039 ProofBatch0087 ProofBatch0001 ProofBatch0067 ProofBatch0056 ProofBatch0023 ProofBatch0034 ProofBatch0078 ProofBatch0028 ProofBatch0025 ProofBatch0014 ProofBatch0018 ProofBatch0020 ProofBatch0053 ProofBatch0068 ProofBatch0046 ProofBatch0044 ProofBatch0051 ProofBatch0029 ProofBatch0071 ProofBatch0049 ProofBatch0038 ProofBatch0032 ProofBatch0035 ProofBatch0037 ProofBatch0042 ProofBatch0050 ProofBatch0043 ProofBatch0052 ProofBatch0022 ProofBatch0069 ProofBatch0063 ProofBatch0045 ProofBatch0065 ProofBatch0079 ProofBatch0010 ProofBatch0026 ProofBatch0059 ProofBatch0062 ProofBatch0041 ProofBatch0064 ProofBatch0058 ProofBatch0005 ProofBatch0009 ProofBatch0004 ProofBatch0086 ProofBatch0080 ProofBatch0081 ProofBatch0073 ProofBatch0072 ProofBatch0008 ProofBatch0060 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0066 ProofBatch0061 ProofBatch0019 ProofBatch0084 ProofBatch0083.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.cakeml.pancake Require panLang.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
From Stdlib.Sorting Require Permutation.
Module QLH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qby QZ Qaa.
Open Scope N_scope.
Import QJS Qat QgR Qa9 Qae.
Definition YAt {F}(en:state 64 F)msg tab:=Yl en msg 152=Word tab/\Yl en tab 72=Word(n2w 0).
Definition YQp {F}(s:state 64 F)msg(hp:word 64):=exists tab,YAt s msg tab/\w2n msg+176<=w2n tab/\w2n msg+176<=w2n hp/\w2n tab+88<=w2n hp.
Theorem Yfo7 {F}(s:state 64 F)msg fence first hp:YPl s msg fence first ->Yn s hp ->YQp s msg hp.
Proof.
intros(top&rows&Ptr&A&Max&Floor&Msg&Bound&Bind&Group&Unique&Older)H.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
inversion Bind as[|spec item tail rest Fields Rest];subst.
destruct Fields as((_&Slot) &_);change(Yl s msg 152=Word(Yo item))in Slot.
destruct(proj1(proj1 Group item(or_introl eq_refl)))as(L&Width&Wide&Live).
pose proof(Yh1 _ _ _ _ _ _ Live L Wide(Yo item)88(or_introl(conj eq_refl eq_refl)))as Size.
pose proof(Older item(or_introl eq_refl))as FloorTab.
exists(Yo item);split;[exact(conj Slot(YcUX _ _ _ _ _ _ Live))|lia].
Qed.
Theorem Yfo8 {F}(s t:state 64 F)msg hp stop:YQp s msg hp ->table_heap_frame s t hp stop ->YQp t msg stop.
Proof.
intros(tab& (Slot&Head) &FloorTab&Msg&Tab)Frame;pose proof(table_heap_span _ _ _ _ Frame)as Range.
exists tab;split;[|lia];unfold YAt,Yl in*;split;rewrite(table_older_words _ _ _ _ Frame);try assumption;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QLH.
Module QRa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ Qab QfF Qez Qgk QaH QkY QaR Qk3 QaD Qb3 Qas QhN Qae QZ Qby Qai QT QU QTr QfO Qht QJS QbKo Qb5 QaT Qat Qm6 QcG QEs QLH.
Open Scope N_scope.
Section RegisteredTail.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Local Abbreviation regions tx log buf fence first:= (fun b len=>YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/ (b=bo/\ len=Yds bo arr)).
Definition Yfo9 msg tx log buf dir floor fence first(base:word 64->N->Prop)(watch:word 64->Prop):=forall after last frame packet stop,let owns:=Yai base packet stop in let registered:=fun s=>Y7 s bs tx msg fence first owns/\ YnC s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last -> (exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) ->Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->opened_child_layout after frame ->Ynz after frame ->Yl after frame 112=panSem.Word msg ->YdH after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop -> (registered_scan_tables after bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA after msg) ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->(w2n arr+128<=w2n buf/\w2n buf+64<=w2n tx/\w2n arr+128<=floor) ->Ytl after msg bs ->YQp after msg stop ->registered after ->registered last/\forall a,watch a ->memory last a=memory after a.
End RegisteredTail.
Theorem YfoA input ctxt s0 k lower bo arr pl rows n bs ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->forall site ls msg tx log buf dir floor fence first(base:word 64->N->Prop)(watch:word 64->Prop),Yfo9 start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch -> (forall a,w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->watch a ->w2n a+8<=w2n msg) -> (w2n arr+128<=w2n buf/\w2n buf+64<=w2n tx/\w2n arr+128<=floor) ->Yfo4 site bs pl rows n bo arr tx log buf ws dir floor fence ->YPl site msg fence first ->Ytl site msg bs ->Yenp start lower bo arr pl rows n bs ws(set_locals ls(dec_clock site))msg tx log buf dir floor fence first base watch.
Proof.
intros D start U P site ls msg tx log buf dir floor fence first base watch Tail Earlier ArrTx Seed Warm Recipient en mid frame packet stop owns registered Origin Root Run Cut Named Room Span Prefix Keys Init.
assert(SiteFrame:table_heap_frame site en packet stop).
{ destruct Prefix as[Ptr Top Al End BG TG Dom Byte Older];constructor;assumption. }
assert(Owned:owns packet(w2n stop-w2n packet))by(right;auto).
refine(Yfnn input ctxt s0 k lower bo arr pl rows n bs ws D U P en mid frame msg tx log buf dir floor fence first packet stop base watch Origin Root Run Cut Named Room Span _ Init _).
{ intros hp Ptr a A;destruct(Seed en packet stop msg first owns Warm SiteFrame(fun key I=>Keys key(or_intror(or_intror I))) (proj1 Init)Owned)as(_&_&_&Pl&Bo).
pose proof(table_heap_after _ _ _ _ SiteFrame)as End;unfold Yn in Ptr,End;rewrite Ptr in End;injection End as<-.
pose proof(Earlier a Pl Bo A);lia. }
intros after last hp Frame Names After Visit Exec Time Cur Child Msg Layout Saved Link Handle Low Fit Reg.
assert(Names2:forall key,List.In key[strlit "bal_accounts";Yag false] ->FLOOKUP(globals after)key=FLOOKUP(globals en)key).
{ intros key[<-|[<-|[]]];apply Names;cbn;tauto. }
destruct(Yfo6 site en after bs pl rows n bo arr tx log buf ws dir floor fence msg first packet stop hp owns Seed Warm SiteFrame Frame(fun key I=>Keys key(or_intror(or_intror I)))Names2(proj1 Reg)Owned)as(Scan&Pl&Bo).
pose proof(YeoK site en msg bs packet stop Recipient SiteFrame Room)as InEn.
pose proof(table_heap_after _ _ _ _ SiteFrame)as Stop;pose proof(table_heap_before _ _ _ _ Frame)as Before.
unfold Yn in Stop,Before;rewrite Stop in Before;injection Before as<-.
pose proof(YeoK en after msg bs stop stop InEn Frame ltac:(pose proof(table_heap_span _ _ _ _ SiteFrame);lia))as InAfter.
pose proof(Yfo7 site msg fence first packet Warm(table_heap_before _ _ _ _ SiteFrame))as SeedHead.
pose proof(Yfo8 site en msg packet stop SeedHead SiteFrame)as EntryHead.
pose proof(Yfo8 en after msg stop stop EntryHead Frame)as AfterHead.
exact(Tail after last frame packet stop After Visit Exec Time Cur Child Msg Layout Saved Link Handle Low Fit Scan Pl Bo ArrTx InAfter AfterHead Reg).
Qed.
End QRa.
Module QAi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQt QRa QxH Qch Qbr Qaw QpW QtS QfO Qht QH4 Qk3 QcG QaR QbKo QkY QaD Qb3 Qas QhN Qau Qgk Qez Qm6 Qby QZ Qij Ql4 QaG QaM Qdg QY Qab QaU QJ QG QQ QN QT Qac QaH QfF QU Qah Qai Qbk Qbb QbL ProtectedGlobal Qa4.
Import QEs QLH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section RegisteredTail.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Local Abbreviation regions tx log buf fence first:= (fun b len=>YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/ (b=bo/\ len=Yds bo arr)).
Definition YfoB msg tx log buf dir floor fence first(base:word 64->N->Prop)(watch:word 64->Prop) (after last:state 64 F)(frame packet stop:word 64):=let owns:=Yai base packet stop in let registered:=fun s=>Y7 s bs tx msg fence first owns/\ YnC s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA s msg in wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last -> (exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) ->Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->opened_child_layout after frame ->Ynz after frame ->Yl after frame 112=panSem.Word msg ->YdH after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->scan after ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->(w2n arr+128<=w2n buf/\w2n buf+64<=w2n tx/\w2n arr+128<=floor) ->Ytl after msg bs ->YQp after msg stop ->registered after ->forall p en r z, (Y8s after p en frame r \/p=Yle/\~YCo en/\YF en frame/\Ya en(strlit "msg")msg/\scan en/\ ~(exists te,Yl after msg 8=Word te/\Yl after te 152=Word(n2w 0)) /\r=Some(panSem.Return(ValWord frame))) ->reached YaA after p en ->evaluate(p,en)=(r,z) ->lower<=clock z ->registered en -> (registered z/\forall a,watch a ->memory z a=memory en a) /\ (p=Ya4 ->(exists v,r=YdZ true v) ->scan en ->scan z).
Definition YfoC msg tx log buf dir floor fence first base watch:=forall after last frame packet stop,YfoB msg tx log buf dir floor fence first base watch after last frame packet stop.
End RegisteredTail.
Theorem YfoD input ctxt s0 k lower bo arr pl rows n bs ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->forall msg tx log buf dir floor fence first(base:word 64->N->Prop)(watch:word 64->Prop),base fence(w2n first-w2n fence) -> (forall a,w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->watch a ->w2n a+8<=w2n msg/\exists b len,base b len/\YD b len a) ->YfoC start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch ->Yfo9 start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch.
Proof.
intros D start U P msg tx log buf dir floor fence first base watch SlabBase Watch Writers after last frame packet stop owns registered Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Scan Pl Bo ArrTx Recipient FreeHead Init.
pose proof(Writers after last frame packet stop Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Scan Pl Bo ArrTx Recipient FreeHead Init)as Sites.
refine(Yfnw input ctxt s0 k lower bo arr pl rows n bs ws D U P after last frame msg tx log buf dir floor fence first packet stop base watch Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init _ _ _).
- intros a A;destruct(proj2(Watch a Pl Bo A))as(b&len&R&Within);exists b,len;split;[left;exact R|exact Within].
- intros p en r z Kind To Ev Time Reg;exact(proj1(Sites p en r z(or_introl Kind)To Ev Time Reg)).
- intros depth finish v handler done Depth Eq Body Entry Same Msg Snap Handler RegH.
pose proof(YaP _ _ _ _ Entry)as T;rewrite Run,Handler in T;cbn[snd]in T.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ma.
assert(Slab:owns fence(w2n first-w2n fence))by(left;exact SlabBase).
pose proof(Yz2 after depth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ma(f_equal fst Eq)(f_equal snd Eq)(YbH _ _ _ _ Depth)(Qbk.reached_byte_order _ _ _ _ Depth)Slab Scan)as Sd.
assert(ToHeap:forall s,registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns ->registered s).
{ intros s(Gr&hp&parts&records&zones&old&fresh&index&H&Dir&B&Tr&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Packet&Heat) &IX).
split;[exact Gr|exists hp,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX]. }
pose proof(YaP _ _ _ _ Depth)as A;rewrite Run,Body in A;cbn[snd]in A.
assert(Kind:Y8s after Ya4 depth frame(YdZ true v))by(left;split;[reflexivity|split;[exact Eq|exists true,v;reflexivity]]).
pose proof(proj2(Sites Ya4 depth _ finish(or_introl Kind)Depth Body ltac:(lia)(ToHeap depth(proj1 Sd)))eq_refl(ex_intro _ v eq_refl)Sd)as Sf.
pose proof(path_mapped _ _ _ _ Ma Depth)as Md.
assert(Sh:registered_scan_tables handler bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA handler msg).
{ refine(Yz2 finish handler _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(YI _ _ _ _ Body Md)_ _ _ _ Slab Sf); [exact(f_equal(@memory _ _)Same)|exact(f_equal(@globals _ _)Same)|exact(f_equal(@memaddrs _ _)Same)|exact(f_equal(@be _ _)Same)]. }
assert(Active:YF handler frame).
{ unfold YF;rewrite(f_equal(@globals _ _)Same:globals handler=globals finish).
rewrite(YbU _ _(@Yoh _ _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)Body).
rewrite(f_equal snd Eq:globals depth=globals after);exact(proj1(proj2 Layout)). }
assert(Hmsg:Ya handler(strlit "msg")msg)by(unfold Ya;now rewrite Msg).
destruct(classic(YCo handler))as[Match|No].
2:{ assert(Auth:~(exists te,Yl after msg 8=Word te/\Yl after te 152=Word(n2w 0))).
{ intros(te&Env&Zero);apply No,Snap.
pose proof(f_equal fst Eq:memory depth=memory after)as Mem.
pose proof(f_equal snd Eq:globals depth=globals after)as Gl.
pose proof(proj1 Layout)as Rec.
assert(Cells:Yer frame)by(apply YlU;rewrite<-(proj2 Md);apply(Ycr depth frame _ Md Rec);[lia|reflexivity|lia|reflexivity]).
pose proof(proj1 Init)as(h&os&fs&ws0&Ptr&Al&Max&_&_&_&Fit&End&_).
change(w2n h<=scratchStart)in Max.
rewrite<-Gl;refine(Yd8I depth finish frame msg te _ Md _ Rec Cells _ ltac:(lia)_ _ Body _); [rewrite Gl;exact(proj1(proj2 Layout))|unfold Yl;now rewrite Mem|unfold Yl;now rewrite Mem|unfold Yl;now rewrite Mem|reflexivity]. }
exact(proj1(Sites Yle handler _ done(or_intror(conj eq_refl(conj No(conj Active(conj Hmsg(conj Sh(conj Auth eq_refl)))))))Entry Handler ltac:(lia)RegH)). }
destruct(Ycd _ _ _ U P)as(U' &P').
destruct(Yeto start handler done lower frame msg(ValWord frame)bs pl rows n bo arr tx log buf ws dir floor packet _ fence first owns M(Yaa _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root Entry)ltac:(pose proof(evaluate_clock _ _ _ _ Handler);lia) (proj1 Layout)Active Hmsg Match Handler Slab(proj1 Sh)(proj2 Sh))as((Result&_) &Words).
split;[exact(ToHeap done Result)|].
intros a Seen;apply Words;exact(proj1(Watch a Pl Bo Seen)).
Qed.
End QAi.
Module QbKs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaR QQ Qab QT QJ Qr5 Qef.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qas QaD QaJ Qbh QhA Qs2 Qau Qat Qa0 Qbi QZ Qa9 QaT QU QbE QaQ.
Import lemmas.
Import QqA Qbh Qs2 QhP.
Theorem YfoE {F}(s t:state 64 F)bs tx msg fence first owns spec dst key value ret:Y7 s bs tx msg fence first owns ->List.In spec tx_rows ->Yl s tx(record_offset spec)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall h ws,List.Forall2(YaU s msg)message_access_rows ws ->(forall r,List.In r ws ->Ybl s h r) ->forall r,List.In r ws ->forall b len a,YV r b len ->YD b len a ->memory t a=memory s a.
Proof.
intros(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Member Slot M T K V Run h ws Binding Live r InR b len a Seg Cell.
destruct(Ybv s tx _ _ spec Tx Member)as(pre&target&post&Fresh& ((_&Dptr) &_)).
rewrite Slot in Dptr;injection Dptr as Addr;subst dst.
set(front:=old++pre);set(tail:=post++warm).
assert(Eq:(old++fresh)++warm=front++target::tail)by(unfold front,tail;rewrite Fresh;repeat rewrite<-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
assert(Inside:forall q,List.In q warm ->List.In q(front++tail)).
{ intros q I;unfold tail;repeat rewrite in_app_iff;tauto. }
assert(Placed:forall q,List.In q warm ->List.In q(front++target::tail)).
{ intros q I;exact(proj2(middle_members front tail target q)(or_intror(Inside q I))). }
assert(Same:ws=warm)by(exact(Yif s h hp msg _ _ _ Binding Warm Live(fun q I=>proj1(proj1 Gr q(Placed q I))))).
subst ws;pose proof(Placed r InR)as R;assert(U:List.In target(front++target::tail))by apply in_elt.
assert(Ne:Yo target<>Yo r).
{ intro E;rewrite map_app in ND;cbn[map]in ND;apply(List.NoDup_remove_2(map Yo front)(map Yo tail)(Yo target)ND);rewrite<-map_app,E;apply in_map;exact(Inside r InR). }
destruct(proj1(proj1 Gr r R))as(Base&Width&Wide&Contents).
destruct(YcE s hp _ _ _ _ Contents Base Wide b len Seg)as(L&Size&Hi).
exact(Ylk s t hp target key value ret(proj1(proj1 Gr target U))Ptr Max M T K V Run b len a L Size Hi(proj1(YfV _ _)(proj2 Gr target r U R Ne)b len Seg)Cell).
Qed.
End QbKs.
Module QbKt.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX Qae.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU QhI QbY Qab Qat QfS Qa0 Qa9 Qau.
Import alignment.
Import QbE.
Import alignment.
Import Qb5 QfO QaD QaJ Qas Qb3 QbE QzS Qab QqA Qht.
Local Abbreviation allocation:=(YhT false).
Import Qb44 QbKs Q0I Qs2.
Theorem YfoF {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec dst key value ret:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->YbA s msg ->List.In spec tx_rows ->Yl s tx(record_offset spec)=Word dst ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YbA t msg.
Proof.
intros owns(Rt&hp&parts&records&zones&old&fresh&index&H&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&Rest)Stable Member Slot M T K V Run.
pose proof Rt as(h&os&fs&ws&Ph&Al&Max&BTx&Tx&Fence&After&Top&Bg&Tg&Br&Trow&Warm&Gr&Unique&Bounds).
unfold Yn in Ph,H;rewrite H in Ph;injection Ph as<-.
destruct(Ybv s tx _ _ spec Tr Member)as(xs&q&ys&Eq& (_&Field) &Fmt&Str).
rewrite Slot in Field;injection Field as ->.
assert(Q:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_elt).
assert(Qr:Ybl s hp q)by(exact(proj1(proj1 G q Q))).
pose proof(Ylk s t hp q key value ret Qr H Max M T K V Run)as Keep.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Yeoi s t msg hp hp index ws Stable H ltac:(lia)(N.le_refl _)Name(YEl s t ret M Run(Yag false)ltac:(cbn;tauto))Ready Warm(fun r I=>proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))Dom Byte _ _ _).
- intros a Cell;assert(Interval:owns fence(w2n first-w2n fence))by(left;right;auto).
destruct(Bounds _ _ Interval)as(L&Size&End).
assert(BoundQ:List.In q((os++fs)++ws)).
{ assert(O:fresh=fs)by(apply(Yif s hp hp tx _ _ _ Tr Trow);intros r I;[exact(proj1(proj1 G r(in_or_app _ _ _(or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]).
apply in_or_app;left;apply in_or_app;right;rewrite<-O,Eq;apply in_elt. }
apply(Keep _ _ a L Size End(proj1(YfV owns q)(proj2(proj1 Gr q BoundQ))_ _ Interval));unfold YD in*;lia.
- intros b k a Seg Cell;destruct Ready as(L&W&Wide&Live).
destruct(Yh1 s hp _ _ _ _ Live L Wide b k Seg)as(Lb&Min&End).
apply(Keep b k a Lb Min End);[|exact Cell].
apply(proj1(YfV(YV index)q));[|exact Seg].
intros p len c m Is Qs;destruct(Apart c m p len(or_intror(or_intror(ex_intro _ q(conj Q Qs))))Is);[right|left];assumption.
- exact(YfoE s t bs tx msg fence first owns spec _ key value ret Rt Member Slot M T K V Run hp ws Warm(fun r I=>proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))).
Qed.
End QbKt.
Module QbKu.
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
Import QDG Qat Qa9 Qau Qc2 QbO Qa0 Qdq QaT Qbm QZ QQ QJ Qab QU QT QpZ.
Open Scope N_scope.
Import Qkv QdO QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QaD Qb3 QJq QlO Qe2 QKz Q0I.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QcH Q8w QfO Q5u QbKt QkM QkY QfA Qht.
Theorem YfoG {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)spec dst key value ret(owns:word 64->N->Prop):let regular:=YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(forall b len,base b len ->owns b len) ->mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->YbA s msg ->List.In spec tx_rows ->List.In(record_offset spec)[8;24;40;56] ->Yl s tx(record_offset spec)=Word dst ->w2n key+record_key_size spec<=dimword 64 -> (forall x,YcI key(record_key_size spec)x ->exists b len,owns b len/\YD b len x) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) -> (registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA t msg) /\ forall a,Yjq pl bo a ->memory t a=memory s a.
Proof.
intros regular base Sub M Inv Ix Tin Mark Slot Fit Q D K V Run.
assert(Init:registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first base)by(exact(conj(Yen s bs tx msg fence first owns base Sub(proj1 Inv))(proj2 Inv))).
assert(Regular:forall b len,regular b len ->owns b len)by(intros;apply Sub;left;now left).
destruct(Yepn s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop spec dst key value ret owns Sub M Inv Tin Mark Slot Fit Q D K V Run)as(Full&Keep).
split;[split;[exact Full|]|].
- exact(YfoF s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec dst key value ret Init Ix Tin Slot M D K V Run).
- assert(Pl:owns pl 64)by(apply Regular;left;right;left;auto).
assert(Bo:owns bo 72)by(apply Regular;left;right;right;right;left;left;right;left;auto).
pose proof(proj1 Inv)as(h&os&fs&ws&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
intros a[Early|Span];[|exact(Keep bo 72 a Bo Span)].
destruct(YvX bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a ltac:(pose proof(Bounds pl 64 Pl);pose proof(w2n_lt h);lia)ltac:(pose proof(Bounds bo 72 Bo);pose proof(w2n_lt h);lia)Early)as(b&len&O&C).
exact(Keep b len a(Regular b len(or_introl O))C).
Qed.
End QbKu.
Module QbKv.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ QQ QU QT QN QkY QkM QfO Qht QaD Qau Qb3 Qas QhN QdF QcK QaV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import Qdt QaT Qat QbKu QhA QcH Qbm Qb4W Qb8A Qek QbO QfA.
Definition YfoH {F}(x:state 64 F)(bs:word 64):=exists key,Ya x(strlit "addr")key/\88<=w2n key/\w2n key+20<=w2n bs.
Lemma YfoI(bs key:word 64)(owns:word 64->N->Prop):owns(n2w 88)(w2n bs+80-88) ->88<=w2n key ->w2n key+20<=w2n bs ->Ycg 20 owns key.
Proof.
intros O L U;split;[pose proof(w2n_lt bs);lia|].
intros a(j&J& ->);exists(n2w 88),(w2n bs+80-88);split;[exact O|].
unfold YD;rewrite(YoW key 20 j ltac:(pose proof(w2n_lt bs);lia)J).
change(w2n(n2w 88:word 64))with 88;pose proof(N.div_mod(w2n key+j)8 ltac:(discriminate));pose proof(N.mod_lt(w2n key+j)8 ltac:(discriminate));lia.
Qed.
Theorem YfoJ {F}(x z:state 64 F)field body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(owns:word 64->N->Prop):let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in let call:=set_locals ls(dec_clock x)in let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA s msg in(forall b len,Yai base packet stop b len ->owns b len) ->mapped x ->(field=Yt1 \/field=block_reads) ->(exists key,Ya x(strlit "addr")key/\Ycg 20 owns key) ->QJ.entry_call x(strlit "htab_set")(table_arguments field)body ls rt ->evaluate(body,call)=(r,z) ->Yah r ->scan call ->scan z/\forall a,Yjq pl bo a ->memory z a=memory call a.
Proof.
intros base call scan Sub M Cases(key&Named&Query)En Eval Flow(Gr&Ix).
destruct(YcD x z(strlit "htab_set") (table_arguments field)body ls rt r(proj1 M)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
destruct(YCt x field body ls rt(proj1 M)En)as(-> &holder&dst&actual&Fields&Actual).
pose proof(proj1 Gr)as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&Fence&Fit&End&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds).
destruct Cases as[->| ->];destruct Fields as(Hg&Dom&Slot&D&K&V);change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Named;rewrite Named in Actual;injection Actual as<-.
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
exact(YfoG call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(Build_record_table 8 20 24 32)dst key(n2w 1)v owns Sub M Gr Ix ltac:(left;reflexivity)ltac:(left;reflexivity)Slot(proj1 Query)(proj2 Query)D K V Eval).
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as<-.
assert(Member:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;now left).
destruct(Yepr call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop YaL dst key(n2w 1)v owns Sub M Gr Member Slot(or_introl Query)D K V Eval)as(Full&Keep).
split;[split;[exact Full|]|].
+refine(Yez9 call z bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first YaL dst key(n2w 1)v _ Ix Member Slot M D K V Eval).
exact(conj(Yen call bs tx msg fence first owns _ Sub(proj1 Gr))(proj2 Gr)).
+assert(Pl:owns pl 64)by(apply Sub;left;left;left;right;left;auto).
assert(Bo:owns bo 72)by(apply Sub;left;left;left;right;right;right;left;left;right;left;auto).
intros a[Early|Span];[|exact(Keep bo 72 a Bo Span)].
destruct(YvX bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a ltac:(pose proof(Bounds pl 64 Pl);pose proof(w2n_lt h);lia)ltac:(pose proof(Bounds bo 72 Bo);pose proof(w2n_lt h);lia)Early)as(b&len&O&C).
exact(Keep b len a(Sub b len(or_introl(or_introl(or_introl O))))C).
Qed.
Theorem YfoK {F}(x z:state 64 F)field body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first:let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in let owns:=Yai(fun b len=>base b len \/(b=bo/\len=Yds bo arr))packet stop in let call:=set_locals ls(dec_clock x)in let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA s msg in mapped x ->(field=Yt1 \/field=block_reads) ->YfoH x bs ->QJ.entry_call x(strlit "htab_set")(table_arguments field)body ls rt ->evaluate(body,call)=(r,z) ->Yah r ->scan call ->scan z/\forall a,Yjq pl bo a ->memory z a=memory call a.
Proof.
intros base owns call scan M Cases(key&Named&Lo&Hi)En Eval Flow Gr.
refine(YfoJ x z field body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns _ M Cases _ En Eval Flow Gr).
- intros b len[I|I];[left;now left|now right].
- exists key;split;[exact Named|apply(YfoI bs key owns);try assumption].
left;left;left;left;unfold YbE;right;right;right;right;right;auto.
Qed.
End QbKv.
Module QbKw.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import QG QJ Qaf Qaq QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QhA QDI Qak ProtectedGlobal.
Import QbX QEs Qig QZ Qb40 Qb41 QbKv.
Lemma YfoL q f args:Y19 q=true ->YJ q f args ->YeoN f=true/\args=[Var Local(strlit "recipient")].
Proof.
destruct q;cbn[Y19];try discriminate;intros Test Here.
destruct Here as[<- <-];repeat match type of Test with context[match ?v with _=>_ end]=>destruct v;try discriminate Test end.
apply andb_true_iff in Test as[K F];apply bool_decide_spec in K;subst.
apply orb_true_iff in F as[A|A];apply bool_decide_spec in A;subst;vm_compute;split;reflexivity.
Qed.
Theorem YfoM {F}(en u a:state 64 F)ev msg bs q f args body ls rt tab:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yl en ev 112=panSem.Word msg ->Ytl en msg bs ->reached YaN en q u ->YJ q f args ->Y19 q=true ->QJ.entry_call u f args body ls rt ->reached body(set_locals ls(dec_clock u))(YlP tab)a -> (tab=QhA.Yt1 \/tab=block_reads) ->YfoH a bs.
Proof.
intros C Ev D Link Cells Visit Here Primary En It Cases.
destruct(YeoM en u ev msg bs q f args C Ev D Link Cells Visit Here Primary)as(ptr&Named&Lo&Hi).
destruct(YfoL q f args Primary Here)as(Name& ->).
pose proof(YN _ _ C _ _ Visit)as Cu.
destruct(YeoT u f body ls rt ptr(strlit "recipient")Cu Named Name En)as(Check&Bind).
exists ptr;split;[|unfold sourceBase in Lo;lia].
apply(YeoW body(set_locals ls(dec_clock u))ptr Cu Check Bind _ a It);destruct Cases as[->| ->];reflexivity.
Qed.
End QbKw.
Module QbKx.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import QG QJ Qaf QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QhA QDI Q7M QQJ QbW QbG QaNn Qac6 QU Qak ProtectedGlobal Qa4 Qbg.
Definition YfoN p:=match p with Seq a _=>YeoH transaction_code a|_=>false end.
Local Abbreviation mark:=(YlP transaction_code).
Local Abbreviation seqmark:=(Seq mark YJD).
Example code_mark_parents:Yq5(YeoH transaction_code)seqmark/\Yq5 YfoN Ycul.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example make_preserves_buffer:call_global_check(strlit "sk_buf")(preserves_key(strlit "sk_buf")4)(Yh guestFn_sk_make)=true.
Proof. vm_compute;reflexivity. Qed.
Example code_tail_distinct:mark<>YJD/\seqmark<>Yh guestFn_sk_make.
Proof. vm_compute;split;discriminate. Qed.
Lemma YfoO {F}(start s:state 64 F)buf:code start=Yi ->reached QG.entry_call start mark s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=dimword 64 ->Ya s(strlit "k")buf.
Proof.
intros C At Buf Fit.
destruct(YkM _ _ _ _ _(proj1 code_mark_parents)C At eq_refl)as(mid&Seen&Edge).
destruct(seq_child_cases _ _ _ _ _ Edge)as[[_ ->]|[Bad _]];[|exfalso;exact(proj1 code_tail_distinct Bad)].
destruct(YkM _ _ _ _ _(proj2 code_mark_parents)C Seen eq_refl)as(x&Root&Bind).
rewrite(proj1 code_insert_suffix)in Bind.
assert(Cx:code x=Yi)by exact(YN _ _ C _ _ Root).
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct(YcTd _ _ _ _ _ _ _ _ Bind)as[(ls&sh& (vs&A&L&T) &_)| (b&ls&sh&v&fin& (vs&A&L&T) &Make&_& ->)].
- pose proof(Yal _ _ _ _ _ _ _ _ _ Cx Fn L)as Bad;exfalso;apply(proj2 code_tail_distinct);congruence.
- pose proof(Yal _ _ _ _ _ _ _ _ _ Cx Fn L)as ->.
change(FLOOKUP(globals fin)(strlit "sk_buf")=Some(ValWord buf))in Buf.
pose proof(YbU(strlit "sk_buf")_(YbM _ 4)_ make_preserves_buffer(set_locals ls(dec_clock x))fin _ Cx Make)as Stable.
rewrite Stable in Buf;rewrite(YQ6(set_locals ls(dec_clock x))fin buf v Cx Buf Fit Make);apply YaS.
Qed.
End QbKx.
Module QbKy.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QU QQ QJ Qr5 Qcd Qio QaH QfF QkY QcK QkM QdF QfO Qht QaD Qau QfA Qb3 Qas Qac Qaz QhN QcG QaV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import Qdt QaT Qat QbKu QbKx QhA QDI QcH Qa0.
Local Abbreviation row:=(Build_record_table 40 52 56 8).
Theorem YfoP {F}(start x z:state 64 F)body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(owns:word 64->N->Prop):let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in let call:=set_locals ls(dec_clock x)in let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA s msg in(forall b len,Yai base packet stop b len ->owns b len) ->mapped start ->reached QG.entry_call start(YlP transaction_code)x ->installed_key_address x ->QJ.entry_call x(strlit "htab_set")(table_arguments transaction_code)body ls rt ->evaluate(body,call)=(r,z) ->Yah r ->scan call ->scan z/\forall a,Yjq pl bo a ->memory z a=memory call a.
Proof.
intros base call scan Sub M At(bs0&Bs0&Sk)En Eval Flow(Gr&Ix).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcD x z(strlit "htab_set") (table_arguments transaction_code)body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
set(key:=YE bs).
pose proof(proj1 Gr)as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&FenceStart&Fit&End&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Bs0;injection Bs0 as<-.
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(YfoO start x key(proj1 M)At Sk ltac:(lia))as K.
assert(Tin:List.In row tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(YCt x transaction_code body ls rt(proj1 Mx)En)as(-> &holder&dst&actual& (Hg&Dom&Slot&Dst&Key&Val) &Actual).
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
change(Ya x(strlit "k")actual)in Actual;unfold Ya in Actual,K;rewrite K in Actual;injection Actual as<-.
refine(YfoG call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop row dst key(n2w 1)v owns Sub Mx Gr Ix Tin ltac:(cbn;tauto)Slot ltac:(change(w2n key+52<=dimword 64);lia)_ Dst Key Val Eval).
- intros a(j&J& ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold YD;rewrite(YoW key 52 j ltac:(lia)J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
Qed.
Theorem YfoQ {F}(start x z:state 64 F)body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first:let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in let owns:=Yai(fun b len=>base b len \/(b=bo/\len=Yds bo arr))packet stop in let call:=set_locals ls(dec_clock x)in let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA s msg in mapped start ->reached QG.entry_call start(YlP transaction_code)x ->installed_key_address x ->QJ.entry_call x(strlit "htab_set")(table_arguments transaction_code)body ls rt ->evaluate(body,call)=(r,z) ->Yah r ->scan call ->scan z/\forall a,Yjq pl bo a ->memory z a=memory call a.
Proof.
intros base owns call scan.
apply(YfoP start x z body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns).
intros b len[I|I];[left;now left|now right].
Qed.
End QbKy.
Module QKM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QQ QJ QY Qr5 Qcd QgG Qbd QaW QbB Qio QaH QfF QkY QcK Qazf Qb45 QkM QfK Qba Qeu Qak QdF QfO Qht QaD QfA Qb3 Qas Qaa Qaz QhN QcG QaV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma wrapper_path_key input ctxt s0 k lower root after msg packet p en:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in wrapper_packet_origin start lower root after msg packet ->reached root after p en ->installed_key_address en.
Proof.
intros D start(site&ls&ret&At&Enter&Run&Time&Named&Heap&Path)To.
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=Yi)as C.
assert(Wrapper:reached QG.entry_call start Ybk(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct block_output_dominates_messages as(Closed&Base&Bad&Only&_).
destruct(Yfu _ _ _ Closed _ _ _ _ C Base Bad Wrapper)as(q&out&Mark&R&Sub).
pose proof(Yc7 _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
exact(Yo3 input ctxt s0 k out p en D R(reached_trans _ _ _ _ _ _ Sub(reached_trans _ _ _ _ _ _ Path To))).
Qed.
Theorem YfoR {F}(x z:state 64 F)args body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first(owns:word 64->N->Prop):let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA s msg in(forall b len,Yai base packet stop b len ->owns b len) ->mapped x ->installed_key_address x ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->QJ.entry_call x(strlit "sk_make")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->scan call ->scan z/\forall a,Yjq pl bo a ->memory z a=memory call a.
Proof.
intros base scan Sub M(bs0&Name&Key)Pl Bound Early Tx Enter call Eval Flow(Gr&Ix).
pose proof(proj1 Gr)as(h&old&fresh&warm&Ptr&A&Max&BsEnd&TxEnd&Fence&After&Fit&Bs&_).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Name;injection Name as<-.
set(key:=YE bs)in*;assert(Low:w2n bs+80<=w2n key)by(apply Yk3;lia).
destruct(YcD x z(strlit "sk_make")args body ls rt r(proj1 M)ltac:(vm_compute;reflexivity)Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(YjU call z key v(proj1 M)Key ltac:(pose proof(w2n_lt tx);lia)Eval)as(G&W).
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_).
assert(Own:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Bo72:owns bo 72)by(apply Sub;left;left;left;right;right;right;left;left;right;left;auto).
pose proof(proj1 Gr)as(h0&os&fs&ws0&Ptr0&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(Fits bo 72 Bo72)as(_&_&BoRoom).
assert(Size:w2n key+52<=w2n arr+128)by lia.
assert(Before:w2n key+52<=w2n tx)by lia.
assert(Order:Yaj bs tx)by(split;[exact Low|change(w2n key+64<=w2n tx);lia]).
split;[split|].
- exact(YeZX call z bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns key 52 M Gr(or_intror(conj eq_refl(conj eq_refl Size)))Low Before Own G D B W).
- refine(Yeoj call z bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first _ Ix Order Size G D B W).
exact(conj(Yen call bs tx msg fence first owns _ Sub(proj1 Gr))(proj2 Gr)).
- intros a[L|[Lo Hi]];apply W;[|right;lia].
destruct L as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt tx);pose proof(w2n_lt h0);lia);[left|left|right|right];lia.
Qed.
Theorem YfoS {F}(x z:state 64 F)args body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first:let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in let owns:=Yai(fun b len=>base b len \/(b=bo/\len=Yds bo arr))packet stop in let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA s msg in mapped x ->installed_key_address x ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->QJ.entry_call x(strlit "sk_make")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->scan call ->scan z/\forall a,Yjq pl bo a ->memory z a=memory call a.
Proof.
intros base owns scan.
apply(YfoR x z args body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns).
intros b len[I|I];[left;now left|now right].
Qed.
End QKM.
Module QbKz.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QRj QaV Qar Qa5r QaAM QaEt Qmx QJ QQ Qdx QkY QfA QtS QfO Qht Qae Qaa QN QT QZJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YfoT {F}(x z:state 64 F)args body ls rt r:mapped x ->YZ x ->QJ.entry_call x(strlit "compute_jumpdests")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r -> (forall k,List.In k(strlit "heap_ptr"::dispatch_names) ->FLOOKUP(globals z)k=FLOOKUP(globals call)k) /\ forall a,w2n a+8<=scratchStart ->memory z a=memory call a.
Proof.
intros M(h&fp&sp& (_&Fp&Sp) &_&_&Floor&Range&_)Enter call Eval Flow.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
destruct Enter as(vs&Args&Look&Tick);rewrite(proj1 M)in Look.
exfalso;exact(Yn9 6 _ bitmap_no_error _ _ _ _ Look call z ex(proj1 M)Eval). }
destruct(YbVY x z args body ls rt v M Enter Eval)as(len& -> &N&Fit).
destruct(Y44 call z len fp sp v(proj1 M)N Fit Fp Sp Range Eval)as(bm&_&Base&End&G&Keep).
split;[|intros a Bound;apply Keep;left;lia].
intros k[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem YfoU {F}(x z:state 64 F)args body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:mapped x ->YZ x ->QJ.entry_call x(strlit "compute_jumpdests")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yah r ->let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\YbA s msg in scan call ->owns fence(w2n first-w2n fence) ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->scan z/\forall a,Yjq pl bo a ->memory z a=memory call a.
Proof.
intros M A Enter call Eval Flow scan(Gr&Ix)Region Pl Bo.
destruct(YfoT x z args body ls rt r M A Enter Eval Flow)as(Keys&Words).
pose proof(proj1 Gr)as(h&old&fresh&warm&Ptr&Al&Max&_&_&_&Fit&End&_).
assert(Top:Yn z h)by(unfold Yn;rewrite Keys by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom&_&Byte&_).
split.
- refine(Yene call z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns h h 48 ltac:(lia)ltac:(lia)ltac:(lia)M Gr Ix Region Ptr Top Al(conj(N.le_refl _)Max) (fun k I=>Keys k(or_intror I))Dom Byte _).
change(w2n h<=scratchStart)in Max;intros;apply Words;lia.
- intros a[L|[_ Bound]];apply Words;change(w2n h<=scratchStart)in Max;[|lia].
destruct L as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt h);lia);lia.
Qed.
End QbKz.
Module QS7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QAi QcK QQt QRa QcG QbKo QkY QaD Qas QhN Qgk Qby QaM Qab QJ QN QT QaH QfF ProtectedGlobal.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section RegisteredTail.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Local Abbreviation regions tx log buf fence first:= (fun b len=>YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/ (b=bo/\ len=Yds bo arr)).
End RegisteredTail.
End QS7.
Module QbL0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaq Qgk Qdg QaM QJ Qaf QN QT QfF Qaj Qab QaH Q0u.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QCX Qaci QaEp Qf5 Qbf Qdb.
Example delegation_prefix_check:reached_prefix_check Yd2K YbpN YmL(fun _=>false)Ya4=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfoV {F}(en u:state 64 F)q args:code en=Yi ->reached Ya4 en q u ->YJ q(strlit "set_delegation")args ->Yx u=Yx en.
Proof.
intros C At Here.
refine(reached_prefix_sound Yd2K YbpN YmL(fun _=>false)Ya4 en(fun s=>Yx s=Yx en)_ _ _ nested_delegation_excluded _ delegation_prefix_check en q u C(reached_root _ _)eq_refl At _).
- intros s t E H;exact(eq_trans E H).
- intros p Pure x o y Visit E Run _;exact(eq_trans(YdJ _(@Yh3 _)p Pure x y o(YN _ _ C _ _ Visit)Run)E).
- discriminate.
- destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity.
Qed.
End QbL0.
Module QbL1.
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
Import lemmas.
Import QN QT QQ Qab QJ Qat Qr8 QaB Qjy QZ QU.
Local Opaque Yi guestAst evaluate.
Import QRj Qav QyU Qig QRD QaV Qf2 Qaf.
Open Scope N_scope.
Import QaN QbN Qbs.
Import alist.
Fixpoint scoped_discard key(mark:prog 64->bool)allow(p:prog 64):bool:=match p with|Seq a b=>framed key a&&scoped_discard key mark allow a&&scoped_discard key mark allow b|If _ a b=>scoped_discard key mark allow a&&scoped_discard key mark allow b|Dec k _ _ b=>negb(bool_decide(key=k)) &&scoped_discard key mark allow b|DecCall k _ f _ b=>allow f&&negb(bool_decide(key=k)) &&scoped_discard key mark allow b|Call(Some(None,None))f _=>allow f|Store _ _=>true|_=>excludes_site mark allow p end.
Lemma YfoW {F} key mark allow(closed:forallb(YaD mark allow)(functions guestAst)=true)p:scoped_discard key mark allow p=true ->forall(s t:state 64 F)q,code s=Yi ->reached p s q t ->mark q=true ->FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
induction p;intro Check;intros st t q C At Q;try solve[exfalso;pose proof(YaR mark allow closed _ _ _ _ C Check At);congruence];destruct(Ya3 _ _ _ _ At)as[(_& ->)|(a&u&Step&More)];try reflexivity;pose proof(YfE _ _ _ _ C Step)as Cu;cbn[scoped_discard]in Check;repeat rewrite andb_true_iff in Check.
- destruct Check as(D&Ok);inversion Step;subst;rewrite(IHp Ok _ _ _ Cu More Q);apply Y4u,D.
- inversion Step.
- destruct Check as((Fr&L) &R);inversion Step;subst.
+exact(IHp1 L _ _ _ Cu More Q).
+rewrite(IHp2 R _ _ _ Cu More Q);eapply Ybg;[exact Fr|eassumption|exact Logic.I].
- destruct Check as(L&R);inversion Step;subst.
match type of More with reached(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct o as[[dst handler]|];try destruct dst;try destruct handler;try solve[exfalso;pose proof(YaR mark allow closed _ _ _ _ C Check At);congruence].
inversion Step;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeI mark allow closed _ _ _ _ _ _ C H Check)as Safe end.
exfalso;pose proof(YaR mark allow closed _ _ _ _ Cu Safe More);congruence.
- destruct Check as((Allowed&D) &Ok);inversion Step;subst.
+match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeI mark allow closed _ _ _ _ _ _ C H Allowed)as Safe end.
exfalso;pose proof(YaR mark allow closed _ _ _ _ Cu Safe More);congruence.
+rewrite(IHp Ok _ _ _ Cu More Q);apply Y4u,D.
Qed.
Example copied_warm_key_scope:forallb(YaD Yeof YpK)(functions guestAst)=true/\ scoped_discard(strlit "daddr")Yeof YpK YlD=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YfoX {F}(mid u y:state 64 F)q key frame p ls rt o:code mid=Yi ->Ya mid(strlit "daddr")key ->reached YlD mid q u ->Yeof q=true ->QJ.entry_call u(strlit "warm_address")[Var Local(strlit "daddr")]p ls rt ->let call:=set_locals ls(dec_clock u)in FLOOKUP(globals call)(strlit "ev")=Some(ValWord frame) ->evaluate(p,call)=(o,y) ->Yah o ->exists en fin tab ret,Yl call frame 168=Word tab/\ reached p call(Yh guestFn_htab_set)en/\Yj en=Yj call/\Ya en(strlit "t")tab/\Ya en(strlit "key")key/\ Ya en(strlit "value")(n2w 1) /\evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return ret),fin) /\ Yj y=Yj fin/\clock y=clock fin.
Proof.
intros C Word At Mark Enter call Ev Run Flow.
pose proof(YN _ _ C _ _ At)as Cu.
assert(K:Ya u(strlit "daddr")key).
{ unfold Ya;rewrite(YfoW(strlit "daddr")Yeof YpK(proj1 copied_warm_key_scope)YlD(proj2 copied_warm_key_scope)mid u q C At Mark);exact Word. }
destruct(YdG u _ _ p ls rt _ _ _ 0%nat(strlit "addr")(Var Local(strlit "daddr"))Cu Enter warm_address_lookup eq_refl eq_refl)as(w& -> &Arg&Bound).
change(Ya u(strlit "daddr")w)in Arg;unfold Ya in Arg,K;rewrite K in Arg;injection Arg as<-.
destruct o as[[| | | |v|tag v|]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YjH(Yh guestFn_warm_address,call)Cu ltac:(vm_compute;reflexivity)_ _ Run v eq_refl). }
destruct warm_address_facts as[Bd Lookup];rewrite Bd in Run.
pose proof(fun Fall=>YaG _ _ call y v Fall Run)as Steps;destruct(Steps eq_refl)as(st&Ins&Exit).
destruct(call_none _ _ call st Ins)as(b&ll&sh&ret&fin&En&Body& ->).
destruct(YdG call _ _ b ll sh _ _ _ 0%nat(strlit "t") (panLang.Load One(Op asm.Add[Var Global(strlit "ev");Const(n2w 168)]))Cu En Lookup eq_refl eq_refl)as(tab& -> &ReadSlot&T).
destruct(YdG call _ _ _ ll sh _ _ _ 1%nat(strlit "key")(Var Local(strlit "addr"))Cu En Lookup eq_refl eq_refl)as(kw&_&Kw&Key).
change(Ya call(strlit "addr")kw)in Kw;unfold Ya in Kw,Bound;change(FLOOKUP(locals call)(strlit "addr")=Some(ValWord key))in Bound;rewrite Bound in Kw;injection Kw as<-.
destruct(YdG call _ _ _ ll sh _ _ _ 2%nat(strlit "value")(Const(n2w 1))Cu En Lookup eq_refl eq_refl)as(vw&_&Val&V);cbn[eval]in Val;injection Val as<-.
assert(EndFrame:Yj y=Yj fin/\clock y=clock fin).
{ rewrite evaluate_eqn in Exit;cbn[evaluate_body eval]in Exit;destruct(_<=?_)in Exit;injection Exit as _<-;split;reflexivity. }
assert(Reached:reached(Yh guestFn_warm_address)call(Yh guestFn_htab_set)(set_locals ll(dec_clock call))).
{ rewrite Bd;eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|eapply called_run;exact En]. }
exists(set_locals ll(dec_clock call)),fin,tab,ret.
exact(conj(Yecr call _ frame 168 tab Ev ReadSlot)(conj Reached(conj eq_refl(conj T(conj Key(conj V(conj Body EndFrame))))))).
Qed.
Import Qac.
Theorem YfoY {F}(mid u y:state 64 F)q key frame p ls rt o lower(P:state 64 F->Prop)(saved:word 64->Prop):code mid=Yi ->Ya mid(strlit "daddr")key ->reached YlD mid q u ->Yeof q=true ->QJ.entry_call u(strlit "warm_address")[Var Local(strlit "daddr")]p ls rt ->let call:=set_locals ls(dec_clock u)in FLOOKUP(globals call)(strlit "ev")=Some(ValWord frame) ->evaluate(p,call)=(o,y) ->Yah o ->lower<=clock y ->P call -> (forall s t,mapped s ->Yj t=Yj s ->P s ->P t) ->mapped call -> (forall en fin tab ret,reached p call(Yh guestFn_htab_set)en ->Yj en=Yj call ->Yl en frame 168=Word tab ->Ya en(strlit "t")tab ->Ya en(strlit "key")key ->Ya en(strlit "value")(n2w 1) ->evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->P en ->P fin/\forall a,saved a ->memory fin a=memory en a) ->P y/\forall a,saved a ->memory y a=memory call a.
Proof.
intros C Key At Mark Enter call Ev Run Good Cut Init Move Mc Insert.
destruct(YfoX mid u y q key frame p ls rt o C Key At Mark Enter Ev Run Good)as(en&fin&tab&ret&Slot&Reach&Before&T&K&V&Exec&After&Time).
assert(SlotE:Yl en frame 168=Word tab).
{ unfold Yl in*;rewrite(f_equal(@memory _ _)Before:memory en=memory call);exact Slot. }
destruct(Insert en fin tab ret Reach Before SlotE T K V Exec ltac:(lia)(Move call en Mc Before Init))as(Post&Keep).
split;[apply(Move fin y(YI _ _ _ _ Exec(path_mapped _ _ _ _ Mc Reach))After Post)|].
intros a S;rewrite(f_equal(@memory _ _)After:memory y=memory fin), (Keep a S),(f_equal(@memory _ _)Before:memory en=memory call);reflexivity.
Qed.
End QbL1.
Module QbL2.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ Qow QOD QZ QaQ Qha Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import QhA Qkb Qaa.
Import SourceSemantics.
Import QzZ QaH Qab Qap QfF.
Local Opaque guestAst.
Import FrameIterationWork Qgk Qab Qig.
Import QaT Qaa.
Import alignment.
Import QUk Qig QgM.
Import lemmas.
Import asm.
Import panLang.
Import QbX Qak Qbs Qav.
Local Opaque guestAst Yi evaluate.
Import QaM Qab QyU Qbj QaZ Qr7 Qbe QacG Qkr.
Import QRj QbL1 Qig Qbs Qav QbN Qak QacG Qkr Qab Q0d.
Local Opaque Yi evaluate.
Example warm_prefix_plan:excludes_site Yeof YpK(Yd73 100)=true/\ excludes_site Yeof YpK(Yd73 3000)=true/\ excludes_site Yeof YpK Yki=true/\ YpK(strlit "warm_address")=true/\YpK(strlit "is_warm_address")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YfoZ {F}(copied paid:state 64 F)q frame:code copied=Yi ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord frame) ->reached YlD copied q paid ->Yeof q=true ->globals paid=globals copied/\forall a,a<>(frame+n2w 64)%w ->a<>(frame+n2w 184)%w ->memory paid a=memory copied a.
Proof.
intros C Ev At Mark.
destruct warm_prefix_plan as(Hot&Cold&Later&WarmFn&TestFn).
pose proof(proj1 copied_warm_key_scope)as Closed.
assert(Avoid:forall p(s:state 64 F),code s=Yi ->excludes_site Yeof YpK p=true ->reached p s q paid ->False).
{ intros p s Cs Check R;pose proof(YaR _ _ Closed _ _ _ _ Cs Check R);congruence. }
rewrite(proj1 cold_access_shape)in At.
destruct(Ya3 _ _ _ _ At)as[(<- &_)|(p&st&Step&R)];[discriminate Mark|].
inversion Step;subst.
- exfalso;eapply Avoid;[| |exact R];[exact C|eapply YeI;[exact Closed|exact C|eassumption|exact TestFn]].
- match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>destruct En as(vs&Args&Look&_)end.
assert(Fn:FLOOKUP Yi(strlit "is_warm_address")=Some([(strlit "addr",One)],(Yh guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Look)as BodyEq;rewrite BodyEq in*.
match goal with E:evaluate(Yh guestFn_is_warm_address,?x)=(_,?z) |- _=>pose proof(Yd71 x z _ C E)as Data end.
lazymatch type of R with reached _ ?x _ _=>set(mid:=x)in*end.
assert(Mem:memory mid=memory copied)by exact(f_equal fst Data).
assert(Glob:globals mid=globals copied)by exact(f_equal snd Data).
assert(Cm:code mid=Yi)by exact(YfE _ _ _ _ C Step).
rewrite(proj2 cold_access_shape)in R.
destruct(Ya3 _ _ _ _ R)as[(<- &_)|(p1&s1&SeqEdge&R1)];[discriminate Mark|].
inversion SeqEdge;subst.
2:{ exfalso;eapply Avoid;[exact(YfE _ _ _ _ Cm SeqEdge)|exact Later|exact R1]. }
destruct(Ya3 _ _ _ _ R1)as[(<- &_)|(p2&s2&Choice&R2)];[discriminate Mark|].
inversion Choice;subst;match type of R2 with reached(if ?b then _ else _)_ _ _=>destruct b end.
{ exfalso;exact(Avoid _ _ Cm Hot R2). }
destruct(Ya3 _ _ _ _ R2)as[(<- &_)|(p3&s3&Pay&R3)];[discriminate Mark|].
inversion Pay;subst.
{ exfalso;exact(Avoid _ _ Cm Cold R3). }
destruct(Ya3 _ _ _ _ R3)as[(_& <-)|(p4&s4&Warm&R4)].
2:{ inversion Warm;subst;exfalso;eapply Avoid;[exact(YfE _ _ _ _(YfE _ _ _ _ Cm Pay)Warm)|eapply YeI;[exact Closed|exact(YfE _ _ _ _ Cm Pay)|eassumption|exact WarmFn]|exact R4]. }
match goal with E:evaluate(Yd73 3000,_)=(None,?z) |- _=>destruct(Ydh mid z None _ _ E)as(pc&l&sh&rv&done_& (vals&_&L&_) &Call&Fr&Names)end.
assert(Fee:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ Cm Fee L)as BodyEq2;rewrite BodyEq2 in Call.
assert(Evm:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord frame))by(now rewrite Glob).
destruct(YKq(set_locals l(dec_clock mid))done_ frame rv Evm Call)as(G&Word).
split;[change(globals(Yj s3)=globals copied);rewrite Fr;exact(eq_trans G Glob)|].
intros a A B;change(memory(Yj s3)a=memory copied a);rewrite Fr;exact(eq_trans(Word a A B)(f_equal(fun m=>m a)Mem)).
Qed.
Import QLH Qap Qaa QZ.
Import Parameters.
Definition Yfoa {F}(s:state 64 F)frame msg:=exists tab,Yl s frame 168=Word tab/\YAt s msg tab/\ w2n msg+176<=scratchStart/\w2n tab+88<=scratchStart.
Theorem Yfob {F}(mid u en:state 64 F)q frame msg tab:code mid=Yi ->FLOOKUP(globals mid)(strlit "ev")=Some(ValWord frame) ->YH frame ->reached YlD mid q u ->Yeof q=true ->Yj en=Yj u ->Yfoa mid frame msg ->Yl en frame 168=Word tab ->YAt en msg tab.
Proof.
intros C Ev(Lo&Hi&Al)At Mark Same(w&Handle& (Slot&Head) &Msg&Tab)Seen.
pose proof(proj2(YfoZ mid u q frame C Ev At Mark))as Keep.
assert(Dim:w2n frame+280<=dimword 64)by(unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(WordFrame:forall base off,w2n base+off+8<=dimword 64 ->w2n base+off<>w2n frame+64 ->w2n base+off<>w2n frame+184 ->Yl en base off=Yl mid base off).
{ intros base off Limit A B;unfold Yl;rewrite(f_equal(@memory _ _)Same:memory en=memory u);apply Keep;intro E;apply(f_equal w2n)in E;rewrite !Yq in E by lia;lia. }
rewrite(WordFrame frame 168 ltac:(lia)ltac:(lia)ltac:(lia)),Handle in Seen;injection Seen as<-.
split;[rewrite(WordFrame msg 152 ltac:(lia)ltac:(lia)ltac:(lia));exact Slot|rewrite(WordFrame w 72 ltac:(lia)ltac:(lia)ltac:(lia));exact Head].
Qed.
End QbL2.
Module QRU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qby QZ Qaa.
Open Scope N_scope.
Import Qat Qa9 Qae QaR Qbh QLH QbL2 Qbe Qap.
Definition Yfoc {F}(s:state 64 F)frame msg:=exists tab,Yl s frame 168=Word tab/\YAt s msg tab.
Theorem Yfod {F}(gate mid:state 64 F)frame msg bs tx fence first key owns:Y7 gate bs tx msg fence first owns ->Yn gate key ->YH frame ->Yeh gate mid(w2n key)20 ->w2n key+24<=scratchStart ->Yfoc gate frame msg ->Yfoa mid frame msg.
Proof.
intros(h&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Ptr(Lo&Hi&Al)Keep Room(tab&Slot& (Field&Head)).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
inversion Warm as[|spec item tail rest Fields Rest];subst.
destruct Fields as((_&S) &Bytes&_);change(Yl gate msg 152=Word(Yo item))in S.
rewrite Field in S;injection S as ->.
destruct(proj1(proj1 Gr item(in_or_app(os++fs) (item::rest)item(or_intror(or_introl eq_refl)))))as(L&Width&Wide&Live).
pose proof(YcE _ _ _ _ _ _ Live L Wide(Yo item)88(or_introl(conj eq_refl eq_refl)))as Size.
assert(FrameEnd:w2n frame+280<=dimword 64)by(unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia).
exists(Yo item);unfold YAt,Yl in*;split.
- rewrite Keep;[exact Slot|right;rewrite Yq by lia;lia].
- split;[split|lia];rewrite Keep;try assumption;left;rewrite Yq by(pose proof(w2n_lt key);lia);lia.
Qed.
End QRU.
Module QbL3.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QJ Qaf Qav Qbs QbN Qd0 QbK Qach Qdx Qaj Qaq Qa5 Qb3z.
Section Prefix.
Variables(mark:prog 64->bool)(allow:funname->bool)(leaf:prog 64->bool)(callee:prog 64->funname->bool).
Fixpoint site_prefix_check(p:prog 64):bool:=if excludes_site mark allow p then true else match p with|Dec _ _ _ b=>site_prefix_check b|Seq a b=>site_prefix_check a&&site_prefix_check b&&(excludes_site mark allow b||site_invariant_check leaf callee a) |If _ a b=>site_prefix_check a&&site_prefix_check b|While _ b=>site_prefix_check b&&ordinary_with_bytes b&&site_invariant_check leaf callee b|DecCall _ _ f _ b=>allow f&&(excludes_site mark allow b||callee p f) &&site_prefix_check b|Call(Some(_,None))f _=>allow f|_=>false end.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall s t,Yx t=Yx s ->P s ->P t.
Hypothesis leaves:forall p,leaf p=true ->Yez root start P p.
Hypothesis calls:forall p f args,callee p f=true ->YJ p f args ->YcR root start P p f args.
Hypothesis closed:forallb(YaD mark allow)(functions guestAst)=true.
Theorem Yfoe p:site_prefix_check p=true ->forall s q t,code s=Yi ->reached root start p s ->P s ->reached p s q t ->mark q=true ->P t.
Proof.
induction p;intros Check st site fin C Root Init At Mark;cbn[site_prefix_check]in Check;match type of Check with context[if ?test then _ else _]=>destruct test eqn:Safe end;try solve[pose proof(YaR mark allow closed _ _ _ _ C Safe At);congruence];try discriminate Check;destruct(Ya3 _ _ _ _ At)as[(_& ->)|(x&u&Edge&Tail)];try exact Init;pose proof(YfE _ _ _ _ C Edge)as Cu;pose proof(reached_child _ _ _ _ _ _ Root Edge)as Next;repeat rewrite andb_true_iff in Check.
- inversion Edge;subst;eapply IHp;[exact Check|exact Cu|exact Next|exact(same st(set_var m val st)eq_refl Init)|exact Tail|exact Mark].
- destruct Check as((L&R) &Prefix);inversion Edge;subst.
+eapply IHp1;eassumption.
+eapply IHp2;[exact R|exact Cu|exact Next| |exact Tail|exact Mark].
apply orb_true_iff in Prefix as[Bad|Good];[pose proof(YaR mark allow closed _ _ _ _ Cu Bad Tail);congruence|].
eapply(YeoF root start P same leaf callee leaves calls _ Good);[eapply reached_child;[exact Root|apply seq_left_run]|exact Init|eassumption|exact Logic.I].
- destruct Check as(L&R);inversion Edge;subst;match type of Tail with reached(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct Check as((Prefix&Ordinary) &Body).
destruct(Yd83 root start P e p same Ordinary(YeoF root start P same leaf callee leaves calls _ Body)st site fin Root Init At)as(head&AtHead&Live& [(_& ->)|(BodyAt&BodyLive&InBody)]).
+exact Live.
+assert(StartCode:code start=Yi)by(rewrite<-(YlT _ _ _ _ Root);exact C).
exact(IHp Prefix _ _ _(YN _ _ StartCode _ _ BodyAt)BodyAt BodyLive InBody Mark).
- destruct o as[[dst[handler|]]|];try discriminate Check;inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeI mark allow closed _ _ _ _ _ _ C E Check)as Off end.
pose proof(YaR mark allow closed _ _ _ _ Cu Off Tail);congruence.
- destruct Check as((Allowed&Effect) &Rest);inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeI mark allow closed _ _ _ _ _ _ C E Allowed)as Off end.
pose proof(YaR mark allow closed _ _ _ _ Cu Off Tail);congruence.
+apply orb_true_iff in Effect as[Excluded|Paid].
{ pose proof(YaR mark allow closed _ _ _ _ Cu Excluded Tail);congruence. }
eapply IHp;[exact Rest|exact Cu|exact Next| |exact Tail|exact Mark].
lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),?z) |- _=>lazymatch goal with|-P ?endp=>apply(same z endp eq_refl)end;eapply(calls(DecCall m(shape_of val)m0 l x)m0 l Paid(conj eq_refl eq_refl));[exact Root|exact Init|exact E|exact B|exact Logic.I]end.
Qed.
End Prefix.
End QbL3.
Module QbL4.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import QJ Qaq QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QhA QU ProtectedGlobal Qbg.
Import Qbs QlD QbX QBI QbB Qc9 QEs Qig QOm Qav QZ Qb40.
Definition Yfof(q:prog 64):=match q with|DecCall _ _ name _ _=>bool_decide(name=strlit "get_pre_state_account") |_=>false end.
Definition Yfog:=Dec(strlit "recipient")One Yd2p YeoL.
Example noncreation_read_exclusion:forallb(YaD Yfof YpK)(functions guestAst)=true/\ excludes_site Yfof YpK Yfog=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yfoh {F}(en u:state 64 F)ev msg bs q f args:code en=Yi ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->memaddrs en(ev+n2w 112)%w ->Yl en ev 112=panSem.Word msg ->Ytl en msg bs ->reached YaN en q u ->YJ q f args ->Yfof q=false.
Proof.
intros C Ev D Link(ptr&Low&High&Target&Dest)Visit Here.
rewrite dispatch_reads_message in Visit;destruct(Ya3 _ _ _ _ Visit)as[(<- &_)|(p&t&First&Tail)];[contradiction|].
inversion First;subst;pose proof(Yfl en ev 112 msg Ev D Link)as Read.
match goal with E:eval en _=Some _|- _=>rewrite Read in E;injection E as<- end.
set(s:=set_var(strlit "msg")(ValWord msg)en)in*.
assert(M:Ya s(strlit "msg")msg)by(unfold s;apply YaS).
assert(Zero:forall w,eval s YOi=Some(ValWord w) ->w=n2w 0).
{ intros w G;change(eval s(Cmp Equal Y3G(panLang.Const(n2w 0)))=Some(ValWord w))in G;cbn[eval]in G.
destruct(eval s Y3G)as[[[v]| |]|]eqn:V;try discriminate G.
destruct(YKx s _ 24 v V)as(m&Ptr&T);unfold Ya in Ptr,M;rewrite M in Ptr;injection Ptr as<-.
change(Yl en msg 24=Word v)in T;rewrite Target in T;injection T as<-.
change(Some(ValWord(if bool_decide(ptr=n2w 0)then n2w 1 else n2w 0))=Some(ValWord w))in G.
destruct(bool_decide(ptr=n2w 0))eqn:Z;[apply bool_decide_spec in Z;subst ptr;change(sourceBase<=0)in Low;unfold sourceBase in Low;lia|now injection G]. }
rewrite recipient_prefix in Tail.
destruct(ProofBatch0055.QOm.Yd2s _ _ _ _ _ _ _ _ Zero Here Tail)as(R1&_).
exact(YaR Yfof YpK(proj1 noncreation_read_exclusion)Yfog s q u C(proj2 noncreation_read_exclusion)R1).
Qed.
End QbL4.
Module QbL5.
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
Import QyU QFM Qw3 Qig Qaci Qdx QJ Qav QZJ Qf5.
Open Scope N_scope.
Import QN Qap.
Import Parameters.
Local Opaque evaluate Yi guestAst.
Import QbL3 Qb40 QbL4.
Definition Yfoi q:=Yfof q||Y19 q.
Definition Yfoj q f:=YbRw f||YqE f||Yfoi q.
Example allocation_prefix_check:forallb(YaD YYL YpK)(functions guestAst)=true/\ site_prefix_check YYL YpK YmL Yfoj YaN=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition Yfok(frame msg tab addr:word 64):=addr=(frame+n2w 168)%w \/addr=(msg+n2w 152)%w \/addr=(tab+n2w 72)%w.
End QbL5.
Module QbL6.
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
Import QAw.
Open Scope N_scope.
Import Qam QZ QN QT QU.
Import FrameIterationWork QeG.
Import Qww Qc9 Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ Qaa Qaj Qab.
Local Opaque evaluate.
Import QaH Qaf QG.
Import SourceSemantics.
Import Qak Qag Qcu QbK Qaq QaV QiB Qac QdV Qdx Qbf Qdb Qap QaK Qdg Qch QZa Qaa.
Import asm.
Import panLang.
Import Qig.
Import Parameters.
Import SourceSemantics Parameters.
Import QPj QaEp Qv7 QIA QcT Qab.
Lemma Yfol {F}(en:state 64 F)ev msg addr:mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yer ev ->Yl en ev 112=panSem.Word msg ->w2n addr+8<=w2n ev+192 ->addr<>(msg+n2w 48)%w -> (forall p s args b ls rt r t,reached Ya4 en p s ->YJ p(strlit "set_delegation")args ->QJ.entry_call s(strlit "set_delegation")args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(r,t) ->Yah r ->memory t addr=memory s addr) ->YbpT en addr depth_authorizations.
Proof.
intros M Ev Cells Value Below Apart Delegate initial final At Run.
set(P:=fun s:state 64 F=>memory s addr=memory initial addr).
assert(Same:forall s t:state 64 F,Yx t=Yx s ->P s ->P t).
{ intros s t Eq;unfold P;rewrite(f_equal fst Eq:memory t=memory s);auto. }
assert(Dom:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 M);apply(proj2 Cells);try lia;reflexivity).
assert(Act:Yez Ya4 en P depth_authorizations).
{ refine(YAr Ya4 en P Same Y21 YbpY _ _ _ authorization_plan).
- intros p Q s r t Visit Prior E Flow;unfold Y21 in Q;apply orb_true_iff in Q as[Pure|Q].
+exact(Same _ _(YdJ _(@Yh3 F)p Pure s t r(YN _ _(proj1 M)_ _ Visit)E)Prior).
+pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _(proj1 M)depth_keeps_active Visit))as Global.
assert(Active:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev))by exact(eq_trans Global Ev).
destruct(YbRD p Q)as[Eq|[Eq|Eq]];subst p;pose proof(YNe _ _ _ _ _ E Flow)as ->;unfold P in*.
*rewrite(YtE _ _ _ _ _(w2n ev+200)Ms(YdQ s _ ev 200 Active)ltac:(rewrite Yq by(pose proof(proj1 Cells);lia);lia)E); [exact Prior|lia].
*rewrite(YtE _ _ _ _ _(w2n ev+192)Ms(YdQ s _ ev 192 Active)ltac:(rewrite Yq by(pose proof(proj1 Cells);lia);lia)E); [exact Prior|lia].
*pose proof(YbpQ en s ev msg(proj1 M)Ev Dom Value Visit)as Local.
destruct(Yl s ev 72)as[w]eqn:W.
assert(D:memaddrs s(ev+n2w 72)%w)by(rewrite(proj2 Ms);apply(proj2 Cells);try lia;reflexivity).
destruct(YbT s t _ _ _ _(Ybj s _ msg(n2w 48)Local) (Yfl s ev 72 w Active D W)E)as(_&_&Keep).
rewrite Keep;[exact Prior|exact Apart].
- intros p f args Q Here s b ls rt r t Visit Prior Enter E Flow;unfold YbpY in Q;apply orb_true_iff in Q as[H|H];apply bool_decide_spec in H;subst f;pose proof(YN _ _(proj1 M)_ _ Visit)as C;pose proof Enter as(vs&_&L&_).
+unfold P in*;rewrite(Delegate p s args b ls rt r t Visit Here Enter E Flow);exact Prior.
+assert(Fn:FLOOKUP Yi(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(Yh guestFn_frame_state_gas_used,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn L)as ->.
exact(Same _ _(YdJ _(@Yh3 F) (Yh guestFn_frame_state_gas_used)eq_refl(set_locals ls(dec_clock s))t r C E)Prior). }
exact(Act initial None final At eq_refl Run Logic.I).
Qed.
Theorem Yfom {F}(en call:state 64 F)ev msg addr:mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yer ev ->Yl en ev 112=panSem.Word msg ->w2n addr+8<=w2n ev+192 ->addr<>(msg+n2w 48)%w -> (forall p s args b ls rt r t,reached Ya4 en p s ->YJ p(strlit "set_delegation")args ->QJ.entry_call s(strlit "set_delegation")args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(r,t) ->Yah r ->memory t addr=memory s addr) ->reached Ya4 en YaN call ->memory call addr=memory en addr.
Proof.
intros M Ev Cells Link Lo Apart Del At.
destruct dispatch_call_origin as(D&Parents).
destruct(Ygm _ _ _ D Parents Ya4 en call YaN(proj1 M)eq_refl eq_refl At dispatch_body_marked)as(site&s&R&_& [Bad|(f&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
unfold Yd2j in Name;apply bool_decide_spec in Name;subst f.
apply(YbpV en addr Ya4(YbpW en addr(Yfol en ev msg addr M Ev Cells Link Lo Apart Del))en site s(proj1 M)(reached_root _ _)R).
destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity.
Qed.
End QbL6.
Module Q7D.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaV Qaq Qch Qgk Qaa QZ Qdg QaM QJ QG QQ QN QT QfF Qab QaH Q0u.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaG Qig QEs QbL6 QLH QbL5 Qap.
Definition Yi4 ev msg tab a:=Yfok ev msg tab a \/a=(msg+n2w 24)%w \/a=(msg+n2w 32)%w.
Theorem Yfon {F}(en call:state 64 F)ev msg bs tab:mapped en ->YF en ev ->Yer ev ->YH ev ->Yl en ev 112=Word msg ->Ytl en msg bs ->Yl en ev 168=Word tab ->YAt en msg tab ->w2n msg+176<=w2n tab ->w2n tab+88<=scratchStart -> (forall p s args b ls rt r t,reached Ya4 en p s ->YJ p(strlit "set_delegation")args ->QJ.entry_call s(strlit "set_delegation")args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(r,t) ->Yah r ->forall a,Yi4 ev msg tab a ->memory t a=memory s a) ->reached Ya4 en YaN call ->Ytl call msg bs/\Yl call ev 168=Word tab/\YAt call msg tab.
Proof.
intros M Ev Cells(Lo&Hi&Al)Link(ptr&Low&High&Src&Dest)Handle(Slot&Head)Floor Bound Del To.
assert(Dim:w2n ev+280<=dimword 64)by exact(proj1 Cells).
assert(Frame:forall a,Yi4 ev msg tab a ->memory call a=memory en a).
{ intros a Member;refine(Yfom en call ev msg a M Ev Cells Link _ _ _ To).
- destruct Member as[[Eq|[Eq|Eq]]|[Eq|Eq]];subst a;rewrite Yq by lia;lia.
- intros E;apply(f_equal w2n)in E;destruct Member as[[Eq|[Eq|Eq]]|[Eq|Eq]];subst a;rewrite !Yq in E by lia;lia.
- intros p s args b ls rt r t At H Enter Run Flow;exact(Del p s args b ls rt r t At H Enter Run Flow a Member). }
unfold YAt,Ytl,Yl in*.
split;[exists ptr;split;[exact Low|split;[exact High|split]]|split;[|split]];rewrite Frame by(unfold Yi4,Yfok;tauto);assumption.
Qed.
End Q7D.
Module QbL7.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import QJ Qaq QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QhA ProtectedGlobal.
Import QbX Qb40 QRj Qw3.
Lemma Yfoo q f args:Y19 q=true ->YJ q f args ->Yzw f=true/\f<>strlit "memcpy" /\Y5c q f=true.
Proof.
intros Primary Here.
assert(Outer:Y5c q f=true).
{ unfold Y5c;rewrite Primary;destruct(negb _),(bool_decide _);reflexivity. }
split;[|split;[|exact Outer]];clear Outer;destruct q;cbn[Y19]in Primary;try discriminate;destruct Here as[<- <-];repeat match type of Primary with context[match ?v with _=>_ end]=>destruct v;try discriminate Primary end;apply andb_true_iff in Primary as[_ FQ];apply orb_true_iff in FQ as[FQ|FQ];apply bool_decide_spec in FQ;subst;first[reflexivity|discriminate].
Qed.
End QbL7.
Module QbL8.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbK Qaj QJ Qaq QN QT QQ QY Qab Qac QUd QbL3 Qav.
Theorem Yfop {F} root(start:state 64 F)(P:state 64 F->Prop)mark allowed leaf allow p:mapped start -> (forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) -> (forall q,leaf q=true ->Yez root start P q) -> (forall site f args,allow site f=true ->YJ site f args ->YcR root start P site f args) ->forallb(YaD mark allowed)(functions guestAst)=true ->site_prefix_check mark allowed leaf allow p=true ->forall st site fin,reached root start p st ->P st ->reached p st site fin ->mark site=true ->P fin.
Proof.
intros M Move Leaves Calls Closed Check.
set(Live:=fun x:state 64 F=>exists u,mapped u/\P u/\memaddrs u=memaddrs start/\be u=be start/\Yx x=Yx u).
assert(Same:forall x y:state 64 F,Yx y=Yx x ->Live x ->Live y).
{ intros x y G(u&Mu&Pu&Du&Bu&Gu);exists u;exact(conj Mu(conj Pu(conj Du(conj Bu(eq_trans G Gu))))). }
assert(Get:forall q x,reached root start q x ->Live x ->P x).
{ intros q x At(u&Mu&Pu&Du&Bu&Eq).
refine(Move u x Mu Eq _ _ Pu);[rewrite Du,(proj2 M),(proj2(path_mapped _ _ _ _ M At));reflexivity|rewrite Bu;exact(reached_byte_order _ _ _ _ At)]. }
assert(Pack:forall x,mapped x ->be x=be start ->P x ->Live x).
{ intros x Mx B Px;exists x;split;[exact Mx|split;[exact Px|split;[rewrite(proj2 Mx),(proj2 M);reflexivity|auto]]]. }
assert(Run:forall st site fin,code st=Yi ->reached root start p st ->Live st ->reached p st site fin ->mark site=true ->Live fin).
{ refine(Yfoe mark allowed leaf allow root start Live Same _ _ Closed p Check).
- intros q Leaf x r t At Prior E Flow;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Pack t(YI _ _ _ _ E Mx)).
+exact(eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))(reached_byte_order _ _ _ _ At)).
+exact(Leaves q Leaf x r t At(Get q x At Prior)E Flow).
- intros q f args Test Here x b ls rt r t At Prior Enter E Flow;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Pack t(YI _ _ _ _ E(Mx:mapped(set_locals ls(dec_clock x))))).
+exact(eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))(reached_byte_order _ _ _ _ At)).
+exact(Calls q f args Test Here x b ls rt r t At(Get q x At Prior)Enter E Flow). }
intros st site fin At Prior To Mark.
pose proof(path_mapped _ _ _ _ M At)as Ms.
apply(Get site fin(reached_trans _ _ _ _ _ _ At To)).
exact(Run st site fin(proj1 Ms)At(Pack st Ms(reached_byte_order _ _ _ _ At)Prior)To Mark).
Qed.
End QbL8.
Module QbL9.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaa QaG Qab Qf5 Qbf Qaj Qdb Qdx QbK QZJ Qch Qap Qcu Qag QJ Qaq Qac QQ QbI QT.
Open Scope N_scope.
Local Opaque evaluate.
Import QtS QfO Qht QkY Qig QFM Qw3 QcK Qb12 Qmv Qae QyU QRj QbL8 QbL3 QbL5 Qacm.
Definition Yfoq q f:=if Yfoi q then true else if YqE f then true else arithmetic_reader 8 f.
Example allocation_scan_checked:site_prefix_check YYL YpK YmL Yfoq YaN=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yfor {F}(en gate:state 64 F)ev msg tab bs pl rows n bo arr tx log buf ws dir floor packet bytes fence first owns:let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\YbA s msg in let words:=fun s:state 64 F=>forall a,Yfok ev msg tab a ->memory s a=memory en a in mapped en ->YF en ev ->YH ev ->Yer ev ->w2n msg+176<=scratchStart ->w2n tab+88<=scratchStart ->owns fence(w2n first-w2n fence) ->scan en -> (forall q f args,Yfoi q=true ->YJ q f args ->YcR YaN en(fun s=>scan s/\ words s)q f args) ->reached YaN en YBa gate ->scan gate/\words gate.
Proof.
intros scan words M Ev Rec Cells Msg Tab Region Seed Data AtGate.
assert(Same:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->scan s/\words s ->scan t/\words t).
{ intros s t Ms Eq D B(Gr&Keep);split.
- exact(Yz2 s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ms(f_equal fst Eq)(f_equal snd Eq)D B Region Gr).
- intros a Member;rewrite(f_equal fst Eq:memory t=memory s);now apply Keep. }
refine(Yfop YaN en(fun s=>scan s/\words s)YYL YpK YmL Yfoq YaN M Same _ _(proj1 allocation_prefix_check)allocation_scan_checked en YBa gate(reached_root _ _) (conj Seed(fun a _=>eq_refl))AtGate eq_refl).
- intros q Pure x o y At Prior Run Flow;destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
pose proof(path_mapped _ _ _ _ M At)as Mx.
exact(Same x y Mx(YdJ no_reads Yh3 q Pure x y o(proj1 Mx)Run)D B Prior).
- intros q f args Test Here;unfold Yfoq in Test.
destruct(Yfoi q)eqn:Query;[exact(Data q f args Query Here)|].
destruct(YqE f)eqn:Fee.
+intros x p ls rt o y At(Gr&Keep)Enter Run Good;pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1 Gr))as(hp&os&fs&warm&Ptr&Al&Max&_).
pose proof(Yeod x y _ _ _ _ _ _(proj1 Mx)Fee Enter Run)as G.
assert(Top:Yn y hp)by(unfold Yn;rewrite G by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Cur:YF x ev)by(unfold YF;rewrite(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _(proj1 M)dispatch_keeps_ev At));exact Ev).
assert(Outside:forall a,(forall i,List.In i[64;72;184;192] ->a<>(ev+n2w i)%w) ->memory y a=memory x a).
{ intros a Sep;exact(Yh0 p(set_locals ls(dec_clock x))a(proj1 Mx) (Yd89 x f args p ls rt ev a(proj1 Mx)Cur Cells Sep Fee Enter) (_,_) (reached_root _ _)(QbI.checked_callee _ _ _ _ _ _(proj1 Mx)Enter)o y Run). }
pose proof(proj1 Rec)as Lo;pose proof(proj1 Cells)as Hi;change(w2n hp<=scratchStart)in Max.
split.
*refine(Yene x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns hp hp 48 ltac:(lia)ltac:(lia)ltac:(lia)Mx(proj1 Gr)(proj2 Gr)Region Ptr Top Al(conj(N.le_refl _)Max) (fun k I=>G k(or_intror I))D B _).
intros a Fit _;apply Outside;intros i I E;apply(f_equal w2n)in E;destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in E by lia;lia.
*intros a Member;rewrite Outside;[now apply Keep|].
intros i I E;apply(f_equal w2n)in E;destruct Member as[Eq|[Eq|Eq]];subst a;destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite !Yq in E by lia;lia.
+intros x p ls rt o y At Prior(vs&Args&Look&Tick)Run Good;pose proof(path_mapped _ _ _ _ M At)as Mx.
rewrite(proj1 Mx)in Look;destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(Same x y Mx(Yb3 8 f Test vs p ls rt Look(set_locals ls(dec_clock x))y o(proj1 Mx)Run)D B Prior).
Qed.
End QbL9.
Module QRx.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QU Qak QyU Qb41 QJ Qaf QDI QhA Qav QN QT Qb3 Qek Qig.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaq Qb40 QRj Qw3 Qb42.
Definition Yfos f:=YpK f&&negb(bool_decide(f=strlit "warm_address")).
Example warm_set_exclusion:forallb(YaD(YeoH warm_addresses)Yfos)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yfot {F}(x a:state 64 F)f args body ls rt:code x=Yi ->Yzw f=true ->QJ.entry_call x f args body ls rt ->reached body(set_locals ls(dec_clock x))(YlP warm_addresses)a ->f=strlit "warm_address".
Proof.
intros C W En At;destruct(decide(f=strlit "warm_address"))as[E|N];[exact E|].
assert(Out:Yfos f=true).
{ unfold Yzw in W;apply existsb_exists in W as(g&In&Eq);apply bool_decide_spec in Eq;subst g.
cbn[map List.In]in In;repeat destruct In as[<-|In];try contradiction;reflexivity. }
pose proof(YeI _ _ warm_set_exclusion _ _ _ _ _ _ C En Out)as Safe.
pose proof(YaR _ _ warm_set_exclusion body(set_locals ls(dec_clock x))_ _ C Safe At)as Bad;discriminate Bad.
Qed.
Lemma Yfou q f args:Yeof q=true ->YJ q f args ->f=strlit "warm_address" /\ args=[Var Local(strlit "daddr")].
Proof.
destruct q;cbn[Yeof];try discriminate;intros Test[<- <-].
repeat match type of Test with context[match ?v with _=>_ end]=>destruct v;try discriminate Test end.
apply andb_true_iff in Test as[A B];apply bool_decide_spec in A,B;subst;auto.
Qed.
Lemma Yfov q f args:YeoX q=true ->YJ q f args ->f=strlit "ext_code_of" /\ args=[Var Local(strlit "daddr")].
Proof.
destruct q;cbn[YeoX];try discriminate;intros Test[<- <-].
repeat match type of Test with context[match ?v with _=>_ end]=>destruct v;try discriminate Test end.
apply andb_true_iff in Test as[A B];apply bool_decide_spec in A,B;subst;auto.
Qed.
Theorem Yfow {F}(mid u a:state 64 F)q f args p ls rt key top owns tab:code mid=Yi ->aligned 3 key ->w2n key+24<=w2n top ->Ya mid(strlit "daddr")key ->reached YlD mid q u ->Yzw f=true ->YPE q f=true ->YJ q f args ->QJ.entry_call u f args p ls rt ->reached p(set_locals ls(dec_clock u))(YlP tab)a -> (tab=Yt1 \/tab=block_reads) ->Ya a(strlit "addr")key/\Ycg 20(Yai owns key top)key.
Proof.
intros C Al Size Word At W Mark Here En Inside Read.
unfold YPE in Mark;rewrite W in Mark;cbn in Mark.
apply orb_true_iff in Mark as[Delegated|Warm].
- destruct(Yfov q f args Delegated Here)as[-> ->].
exact(YeoZ mid u a q p ls rt tab key top owns C Word Al Size At Delegated En Inside Read).
- destruct(Yfou q f args Warm Here)as[-> ->].
pose proof(YN _ _ C _ _ At)as Cu.
pose proof(YeI _ _ read_helpers_closed _ _ _ _ _ _ Cu En eq_refl)as Safe.
pose proof(YaR _ _ read_helpers_closed p(set_locals ls(dec_clock u))_ _ Cu Safe Inside)as Bad.
destruct Read as[->| ->];discriminate Bad.
Qed.
Lemma Yfox q f args:Yzw f=true ->Y5c q f=true ->YJ q f args ->f<>strlit "warm_address".
Proof.
intros W Test H ->.
unfold Y5c in Test;rewrite W in Test.
change((Y19 q||Yeoe q)=true)in Test.
apply orb_true_iff in Test as[T|T].
- destruct q;cbn[Y19]in T;try discriminate T.
destruct H as[->_];repeat match type of T with context[match ?v with _=>_ end]=>destruct v;try discriminate T end.
apply andb_true_iff in T as[_ Bad];discriminate Bad.
- destruct q;cbn[Yeoe]in T;try discriminate T;destruct H as[->_];discriminate T.
Qed.
End QRx.
Module QbLA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaR Qab QT QJ Qr5 Qef.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qas Qbh QhA Qat Qae QZ Qa9 Qaa QaT QaQ.
Import lemmas.
Import Qbh QbL5 Qap Qad.
Lemma Yfoy {F}(s:state 64 F)bs tx msg fence first owns frame tab:Y7 s bs tx msg fence first owns ->Yl s msg 152=Word tab ->YH frame ->w2n msg<=w2n tab ->exists hp,Yn s hp/\w2n hp<=w2n Yy/\forall a,Yfok frame msg tab a -> (a=(frame+n2w 168)%w/\w2n a=w2n frame+168/\scratchStart<=w2n a) \/ (w2n msg<=w2n a/\w2n a+8<=w2n hp).
Proof.
intros(hp&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Slot(Lo&Hi&Al)Floor.
inversion Warm as[|spec item tail rest Fields Rest];subst.
destruct Fields as((_&S) &Bytes&Stride);change(Yl s msg 152=Word(Yo item))in S.
rewrite Slot in S;injection S as ->.
destruct(proj1(proj1 Gr item(in_or_app(os++fs) (item::rest)item(or_intror(or_introl eq_refl)))))as(L&Width&Wide&Live).
pose proof(YcE _ _ _ _ _ _ Live L Wide(Yo item)88(or_introl(conj eq_refl eq_refl)))as Size.
exists hp;split;[exact H|split;[exact Max|]].
intros a[E|[E|E]];subst a.
- left;split;[reflexivity|];rewrite Yq by(unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia);lia.
- right;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QbLA.
Module QbLB.
Import Base.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QDH QbP Qaw Qfc Qic Qfv QbI QQ Qah Qaf QJ Qaq QG QY Qab Qer QN QT.
Open Scope N_scope.
Local Opaque evaluate.
Local Example optional_decl:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example empty_decl:FLOOKUP Yi(strlit "acct_empty")=Some([],(Yh guestFn_acct_empty,One)).
Proof. vm_compute;reflexivity. Qed.
Local Definition Yfoz f:=bool_decide(f=strlit "get_account_optional")||bool_decide(f=strlit "acct_empty").
Local Example read_account_checked:checked_frame_control(fun _=>false)Yfoz(Yh guestFn_get_account)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yfp0 input ctxt initial k s t ret a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)(Yh guestFn_acct_empty)s ->scratchStart<=w2n a ->evaluate(Yh guestFn_acct_empty,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Decls Visit Above Run.
set(start:=set_clock k initial)in*.
assert(Map:mapped start).
{ split.
- change(code initial=Yi);exact(evaluate_decls_functions _ guestAst initial Decls).
- change(memaddrs initial=ordinaryDomain);exact(YQ guestAst _ initial Decls). }
pose proof(YN _ _(proj1 Map)_ _ Visit)as Code.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Visit Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&Read&Make&Rest&Tail&Frame&Tick).
lazymatch type of Args with extra.OPT_MMAP _ ?es=_=>set(operands:=es)in*end.
assert(Here:YJ(Yh guestFn_acct_empty)(strlit "acct_new")operands)by(split;reflexivity).
assert(Entry:QJ.entry_call s(strlit "acct_new")operands body ls rt).
{ exists vs;split;[exact Args|split;[exact Lookup|eapply YaoZ;exact Run]]. }
assert(Root:YiN start(strlit "empty_trie_root")).
{ change(YiN initial(strlit "empty_trie_root")).
eapply(Y5x _ guestAst _ initial false);[discriminate|exact Decls|vm_compute;reflexivity]. }
pose proof(Ybp1 start s _ _ body ls rt a Map(Qaw.Yaa _ _ _ Decls)Root Visit Here Entry Above)as Writes.
pose proof(Yh0 body(set_locals ls(dec_clock s))a Code Writes(body,set_locals ls(dec_clock s))(reached_root _ _) (QbI.checked_callee _ _ _ _ _ _ Code Entry)_ _ Make)as Keep.
change(memory(Yj t)a=memory s a).
rewrite Frame,(Ykz _ _ _ _ Tail);exact Keep.
Qed.
Definition Yfp1 {F} root(start:state 64 F)a:Prop:=forall s t value,reached root start(Yh guestFn_get_account_optional)s ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return value),t) ->memory t a=memory s a.
Theorem Yfp2 input ctxt initial k root scope s t ret a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start root scope ->Yfp1 root scope a ->reached root scope(Yh guestFn_get_account)s ->scratchStart<=w2n a ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Decls start Root Optional Visit Above Run.
assert(Code:code start=Yi).
{ change(code initial=Yi);exact(evaluate_decls_functions _ guestAst initial Decls). }
pose proof(YN QG.entry_call start Code _ _ Root)as ScopeCode.
set(P:=fun u:state 64 HostMemory.HostMemory=>memory u a=memory s a).
assert(Calls:Yyp root scope P Yfoz).
{ intros f vs body ls rt Allowed Lookup u v value At Eval Before.
unfold Yfoz in Allowed;apply orb_true_iff in Allowed as[Name|Name];apply bool_decide_spec in Name;subst f.
- unfold lookup_code in Lookup;rewrite optional_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
unfold P in*;change(memory v a=memory s a).
rewrite(Optional u v value At Eval);exact Before.
- unfold lookup_code in Lookup;rewrite empty_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
unfold P in*;change(memory v a=memory s a).
rewrite(Yfp0 input ctxt initial k u v value a Decls(reached_trans _ _ _ _ _ _ Root At)Above Eval);exact Before. }
exact(YNH root scope P ScopeCode(fun _=>false)Yfoz Calls ltac:(intros p No;discriminate No)_ read_account_checked s t _ Visit Run Logic.I eq_refl).
Qed.
End QbLB.
Module QbLC.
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
Import Qc7 QaMx QaQ QQ QZJ Qc1 Qai QarB Qaf QgV QJ QN QG QhW Qh9.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate.
Import QT QbL5 QbLA QaR Qap QZ QCa QbLB Qeu Q7q Qan.
Theorem Yfp3 input ctxt s0 k en last rv nib frame msg tab bs tx fence first owns sp lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->Y7 en bs tx msg fence first owns ->Yl en msg 152=Word tab ->YH frame ->w2n msg<=w2n tab ->w2n msg+176<=scratchStart ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n frame+168 ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n msg ->w2n YG<=w2n msg ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->forall a,Yfok frame msg tab a ->memory last a=memory en a.
Proof.
intros D start At Gr Slot Rec Order Room Sp Cap Nib NBound Sponge U P Run Time a Member.
destruct(Yfoy en bs tx msg fence first owns frame tab Gr Slot Rec Order)as(hp&H&Max&Bounds).
destruct(Bounds a Member)as[(_&Off&High)|(Lo&End)].
- exact(Ydyt input ctxt s0 k en last rv nib a hp sp lower D At High H Max Sp ltac:(lia)U P Time Nib ltac:(lia)Run).
- refine(YkW en last a rv(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ At)_ Run).
exact(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At H Max End Nib ltac:(lia)ltac:(lia)U P Run Time).
Qed.
Theorem Yfp4 input ctxt s0 k en last rv frame msg tab bs tx fence first owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_acct_empty)en ->mapped en ->Y7 en bs tx msg fence first owns ->Yl en msg 152=Word tab ->YH frame ->w2n msg<=w2n tab ->evaluate(Yh guestFn_acct_empty,en)=(Some(panSem.Return rv),last) ->forall a,Yfok frame msg tab a ->memory last a=memory en a.
Proof.
intros D start At M Gr Slot Rec Order Run a Member.
destruct(Yfoy en bs tx msg fence first owns frame tab Gr Slot Rec Order)as(hp&H&Max&Bounds).
destruct(Bounds a Member)as[(_&_&High)|(Lo&End)].
- exact(Yfp0 input ctxt s0 k en last rv a D At High Run).
- exact(YZZ en last hp rv M H Max Run a ltac:(lia)).
Qed.
Theorem Yfp5 {F}(en last:state 64 F)rv buf frame msg tab bs tx fence first owns:code en=Yi ->Y7 en bs tx msg fence first owns ->Yl en msg 152=Word tab ->YH frame ->w2n msg<=w2n tab ->w2n msg+176<=scratchStart ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n msg ->evaluate(Yh guestFn_sk_make,en)=(Some(panSem.Return rv),last) ->forall a,Yfok frame msg tab a ->memory last a=memory en a.
Proof.
intros C Gr Slot Rec Order Room Buf Before Run a Member.
destruct(Yfoy en bs tx msg fence first owns frame tab Gr Slot Rec Order)as(hp&H&Max&Bounds).
apply(proj2(YjU en last buf rv C Buf ltac:(pose proof(w2n_lt msg);lia)Run));right.
destruct(Bounds a Member)as[(_&_&High)|(Lo&End)];lia.
Qed.
End QbLC.
Module QbLD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaR QQ Qab QT QJ Qr5 Qef.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qas QaD QaJ Qbh QhA Qau Qat Qa0 Qbi QZ Qa9 Qaa QaT QU QbE QaQ.
Import lemmas.
Import Qbh Qbm.
Definition warm_peer_frame {F}(s t:state 64 F)msg:=forall h ws,List.Forall2(YaU s msg)message_access_rows ws -> (forall r,List.In r ws ->Ybl s h r) ->forall r,List.In r ws ->forall b len a,YV r b len ->YD b len a ->memory t a=memory s a.
Theorem Yfp6 {F}(s t:state 64 F)bs tx msg fence first owns tab:Y7 s bs tx msg fence first owns ->Yl s msg 152=Word tab -> (forall a,YD fence(w2n first-w2n fence)a ->memory t a=memory s a) ->warm_peer_frame s t msg ->Yl t msg 152=Yl s msg 152/\Yl t tab 72=Yl s tab 72.
Proof.
intros(hp&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Slot Words Peers.
inversion Warm as[|spec item tail rest Fields Rest];subst.
destruct Fields as((_&S) &Bytes&Stride);change(Yl s msg 152=Word(Yo item))in S.
rewrite Slot in S;injection S as ->.
assert(Ready:forall r,List.In r(item::rest) ->Ybl s hp r).
{ intros r InR;exact(proj1(proj1 Gr r(in_or_app(os++fs) (item::rest)r(or_intror InR)))). }
destruct(Ready item(or_introl eq_refl))as(L&Width&Wide&Live).
pose proof(YcE _ _ _ _ _ _ Live L Wide(Yo item)88(or_introl(conj eq_refl eq_refl)))as Size.
unfold Yl;split.
- apply Words;unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- refine(Peers hp(item::rest)Warm Ready item(or_introl eq_refl) (Yo item)88 _(or_introl(conj eq_refl eq_refl))_).
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Import QDU Qap Qad.
Theorem Yfp7 {F}(s t:state 64 F)bs tx msg fence first owns spec dst key value ret:Y7 s bs tx msg fence first owns -> ((List.In spec(block_rows++[YaL]) /\Yl s bs(record_offset spec)=Word dst) \/ (List.In spec tx_rows/\Yl s tx(record_offset spec)=Word dst)) ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros(hp&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Choice M D K V Run a Hi.
assert(Bound:exists r,List.In r((os++fs)++ws) /\Yo r=dst).
{ destruct Choice as[(InS&Slot)|(InS&Slot)].
- destruct(Ybv s bs _ _ spec Block InS)as(pre&r&post& -> & ((_&S) &_)).
exists r;split;[apply in_or_app;left;apply in_or_app;left;apply in_or_app;right;now left|rewrite Slot in S;congruence].
- destruct(Ybv s tx _ _ spec Tx InS)as(pre&r&post& -> & ((_&S) &_)).
exists r;split;[apply in_or_app;left;apply in_or_app;right;apply in_or_app;right;now left|rewrite Slot in S;congruence]. }
destruct Bound as(r&InR& <-).
exact(YOh s t hp r key value ret(proj1(proj1 Gr r InR))H Max M D K V Run a Hi).
Qed.
End QbLD.
Module QbLE.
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
Import QDG Qat Qa9 Qau Qaa Qa0 Qdq QaT Qbm QZ QQ QJ Qab QU Qad QT QpZ.
Open Scope N_scope.
Import Qkv QdO QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QJq QlO Qe2 QKz Q0I.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QfO Qb4V QcH QbLD Q8w Q0I QbL5 Qap.
Import Parameters.
Theorem Yfp8 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(stop:word 64)owns frame tab spec dst key value ret:owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->mapped s ->YH frame ->Yl s msg 152=Word tab ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns -> ((List.In spec(block_rows++[YaL]) /\Yl s bs(record_offset spec)=Word dst/\YenE s tx spec owns key) \/ (List.In spec tx_rows/\Yl s tx(record_offset spec)=Word dst/\List.In(record_offset spec)[8;24;40;56] /\ w2n key+record_key_size spec<=dimword 64/\ (forall x,YcI key(record_key_size spec)x ->exists b len,owns b len/\YD b len x))) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->forall a,Yfok frame msg tab a ->memory t a=memory s a.
Proof.
intros Bs Tx Fence M Rec Tab Scan Choice D K V Run a Member.
destruct(YZg s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Scan)as(Runtime&Cat).
destruct Member as[->|Low].
- refine(Yfp7 s t bs tx msg fence first owns spec dst key value ret Runtime _ M D K V Run _ _).
+tauto.
+destruct Rec as(Lo&Hi&_);change(w2n Yy)with scratchStart;rewrite Yq by(unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia);lia.
- assert(Frame:(forall x,YD fence(w2n first-w2n fence)x ->memory t x=memory s x) /\warm_peer_frame s t msg).
{ destruct Choice as[(Bin&BSlot&Query)|(Tin&TSlot&Mark&Fit&Query)].
- destruct(YenG s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop spec dst key value ret owns Bs Tx Fence M Runtime Cat Bin BSlot Query D K V Run)as(_&Words).
split;[exact(fun x=>Words fence _ x Fence)|exact(Yepp s t bs tx msg fence first owns spec dst key value ret Runtime Bin BSlot M D K V Run)].
- destruct(YenM s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop spec dst key value ret owns Bs Tx Fence M Runtime Cat Tin Mark TSlot Fit Query D K V Run)as(_&Words&Peers).
exact(conj(fun x=>Words fence _ x Fence)Peers). }
destruct(Yfp6 s t bs tx msg fence first owns tab Runtime Tab(proj1 Frame)(proj2 Frame))as(MsgWord&TabWord).
destruct Low as[->| ->];assumption.
Qed.
End QbLE.
Module QbLF.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QT QN QU QQ QJ Qr5 Qcd Qio QaH QfF QkY QcK QkM Qak QdF QfO Qht QaD Qau QfA Qb3 Qas QZ Qac Qaz QcG QaV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import extra.
Import Qdt QaT Qat QbKx QhA QDI QcH Qa0 Qbm.
Local Abbreviation row:=(Build_record_table 40 52 56 8).
Import Qek QbKy QbLD QbLE QbL5 Qap.
Theorem Yfp9 {F}(start x z:state 64 F)body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first frame tab(owns:word 64->N->Prop):let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in let call:=set_locals ls(dec_clock x)in let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA s msg in(forall b len,Yai base packet stop b len ->owns b len) ->mapped start ->reached QG.entry_call start(YlP transaction_code)x ->installed_key_address x ->QJ.entry_call x(strlit "htab_set")(table_arguments transaction_code)body ls rt ->evaluate(body,call)=(r,z) ->Yah r ->scan call ->YH frame ->Yl call msg 152=Word tab ->forall a,Yfok frame msg tab a ->memory z a=memory call a.
Proof.
intros base call scan Sub M At(bs0&Bs0&Sk)En Eval Flow(Gr&Ix)Rec Handle.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcD x z(strlit "htab_set") (table_arguments transaction_code)body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
set(key:=YE bs).
pose proof(proj1 Gr)as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&FenceStart&Fit&End&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds).
change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Bs0;injection Bs0 as<-.
assert(OwnKey:owns key 64)by(apply Sub;left;left;apply active_key_region).
assert(Size:w2n key+64<=dimword 64)by(pose proof(Bounds key 64 OwnKey);pose proof(w2n_lt h);lia).
pose proof(YfoO start x key(proj1 M)At Sk ltac:(lia))as K.
assert(Tin:List.In row tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(YCt x transaction_code body ls rt(proj1 Mx)En)as(-> &holder&dst&actual& (Hg&Dom&Slot&Dst&Key&Val) &Actual).
change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
change(Ya x(strlit "k")actual)in Actual;unfold Ya in Actual,K;rewrite K in Actual;injection Actual as<-.
assert(BsO:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Sub;left;left;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
refine(Yfp8 call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns frame tab row dst key(n2w 1)v BsO TxO FenceO Mx Rec Handle Gr _ Dst Key Val Eval).
right;split;[exact Tin|split;[exact Slot|split;[cbn;tauto|split;[change(w2n key+52<=dimword 64);lia|]]]].
intros a(j&J& ->);exists key,64;split;[exact OwnKey|].
change(j<52)in J;unfold YD;rewrite(YoW key 52 j ltac:(lia)J).
assert(A:aligned 3 key)by(apply aligned_align);apply aligned_w2n in A;change(w2n key mod 8=0)in A.
pose proof(N.div_mod(w2n key)8 ltac:(discriminate));lia.
Qed.
Theorem YfpA {F}(x z:state 64 F)field body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first frame tab(owns:word 64->N->Prop):let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in let call:=set_locals ls(dec_clock x)in let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA s msg in(forall b len,Yai base packet stop b len ->owns b len) ->mapped x ->(field=Yt1 \/field=block_reads) ->(exists key,Ya x(strlit "addr")key/\Ycg 20 owns key) ->QJ.entry_call x(strlit "htab_set")(table_arguments field)body ls rt ->evaluate(body,call)=(r,z) ->Yah r ->scan call ->YH frame ->Yl call msg 152=Word tab ->forall a,Yfok frame msg tab a ->memory z a=memory call a.
Proof.
intros base call scan Sub M Cases(key&Named&Query)En Eval Flow(Gr&Ix)Rec Handle.
destruct(YcD x z(strlit "htab_set") (table_arguments field)body ls rt r(proj1 M)ltac:(vm_compute;reflexivity)En Eval Flow)as[v ->].
destruct(YCt x field body ls rt(proj1 M)En)as(-> &holder&dst&actual&Fields&Actual).
pose proof(proj1 Gr)as(h&os&fs&ws0&Ptr&Al&Max&Bl&Tr&Fence&Fit&End&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds).
assert(BsO:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Sub;left;left;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
destruct Cases as[->| ->];destruct Fields as(Hg&Dom&Slot&D&K&V);change(Ya x(strlit "addr")actual)in Actual;unfold Ya in Actual,Named;rewrite Named in Actual;injection Actual as<-.
- change(FLOOKUP(globals call)(strlit "ts")=Some(ValWord holder))in Hg;rewrite Ts in Hg;injection Hg as<-.
refine(Yfp8 call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns frame tab(Build_record_table 8 20 24 32)dst key(n2w 1)v BsO TxO FenceO M Rec Handle Gr _ D K V Eval).
right;split;[left;reflexivity|split;[exact Slot|split;[left;reflexivity|exact Query]]].
- change(FLOOKUP(globals call)(strlit "bs")=Some(ValWord holder))in Hg;rewrite Bs in Hg;injection Hg as<-.
refine(Yfp8 call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns frame tab YaL dst key(n2w 1)v BsO TxO FenceO M Rec Handle Gr _ D K V Eval).
left;split;[apply in_or_app;right;now left|exact(conj Slot(or_introl Query))].
Qed.
End QbLF.
Module QbLG.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaV QAi Qaq QcK QQt QRa QtS QfO Qht QcG QbKo QkY QaD Qb3 Qas QhN QfA Qgk Qby QZ QaM QY Qab Qaj QJ QG QQ QN QT Qac QaH QfF QU Qai ProtectedGlobal.
Import Qb40 QbKw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbKv QbKy QhA QDI Qb4A Qan Qc7 QKM Qaz QS7 Qak QbL7 QbL5 QZJ QRx Qb41 Qb3 QdF QbO Qbo Qc1 Qcd Qap QbLC QbLF Qb4S Q2H.
Theorem YfpB input ctxt s0 k x z lower site fn argv body ls rt r frame tab bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first key:let start:=set_clock k s0 in let en:=set_locals ls(dec_clock x)in let base:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in let owns:=Yai(fun b len=>base b len \/(b=bo/\len=Yds bo arr))packet stop in let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA s msg in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->mapped start ->reached QG.entry_call start body en ->mapped x ->Y19 site=true ->YJ site fn argv ->QJ.entry_call x fn argv body ls rt ->Ya en(strlit "addr")key ->sourceBase<=w2n key ->w2n key+20<=w2n bs ->YH frame ->Yl en msg 152=Word tab ->w2n msg<=w2n tab ->w2n msg+176<=scratchStart ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->w2n(YE bs)+52<=w2n bo ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall q u,reached body en q u ->installed_key_address u) -> (forall u,reached body en after_block_read u ->exists nib,FLOOKUP(globals u)YaF=Some(ValWord nib) /\w2n nib+64<=w2n pl) -> (forall u o t,reached body en after_block_read u ->evaluate(after_block_read,u)=(o,t) ->YaX o ->lower<=clock t ->exists sp,FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n frame+168) ->evaluate(body,en)=(r,z) ->Yah r ->lower<=clock z ->scan en ->forall a,Yfok frame msg tab a ->memory z a=memory en a.
Proof.
intros start en base owns scan D M Global Mx Primary Here Enter Key Low High Rec Slot Order Room Sponge PlBs BsBo BoArr Floor Before Buf Pl Bo KeyBo KeyArr ArrTx U P KeyAt NibAt SpAt Eval Flow Cut Init.
pose proof(Yfoo site fn argv Primary Here)as(Writer&NC&_).
assert(Names:fn=strlit "is_account_alive" \/fn=strlit "ext_code_of").
{ destruct site;cbn[Y19]in Primary;try discriminate;destruct Here as[<- <-].
repeat match type of Primary with context[match ?v with _=>_ end]=>destruct v;try discriminate Primary end.
apply andb_true_iff in Primary as[_ Pass];apply orb_true_iff in Pass as[Eq|Eq];apply bool_decide_spec in Eq;auto. }
assert(Non:account_leaf fn=false)by(destruct Names as[->| ->];reflexivity).
assert(NB:fn<>strlit "compute_jumpdests")by(destruct Names as[->| ->];discriminate).
assert(Reg:owns fence(w2n first-w2n fence))by(left;left;right;auto).
assert(Sub:forall b len,Yai base packet stop b len ->owns b len)by(intros b len[I|I];[left;now left|now right]).
set(W:=fun u:state 64 HostMemory.HostMemory=>forall a,Yfok frame msg tab a ->memory u a=memory en a).
assert(HSlot:forall u,W u ->Yl u msg 152=Word tab).
{ intros u Keep;unfold Yl;rewrite Keep;[exact Slot|right;now left]. }
assert(Move:forall u t,mapped u ->Yx t=Yx u ->memaddrs t=memaddrs u ->be t=be u ->scan u/\W u ->scan t/\W t).
{ intros u t Mu E Dom B(Gr&Old);split.
- exact(Yz2 u t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mu(f_equal fst E)(f_equal snd E)Dom B Reg Gr).
- intros a Member;rewrite(f_equal fst E:memory t=memory u);exact(Old a Member). }
assert(Tree:scan z/\W z).
{ refine(YepW x z fn argv body ls rt r(fun s=>scan s/\W s)lower YuS account_leaf 5 Mx Move _ _ Non(YepY fn Writer NC NB)Enter Eval Flow Cut(conj Init(fun a _=>eq_refl))).
- intros q u o t Mark At Run Out Time(Gr&Old).
pose proof(path_mapped _ _ _ _(Mx:mapped en)At)as Mu.
apply orb_true_iff in Mark as[Witness|SetterMark].
+apply Y4P in Witness;subst q.
destruct(NibAt u At)as(nib&Nw&Below).
destruct(SpAt u o t At Run Out Time)as(sp&SPtr&Cap).
pose proof(reached_trans _ _ _ _ _ _ Global At)as All.
split;[exact(proj1(Yep5 input ctxt s0 k u t lower bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first nib o D All Nw Below Sponge PlBs BsBo BoArr Floor Before Buf Pl Bo U P Run Out Time Gr))|].
destruct(Y6O u t o(proj1 Mu)Run Out)as[v ->].
intros a InA;rewrite(Yfp3 input ctxt s0 k u t v nib frame msg tab bs tx fence first owns sp lower D All(proj1(proj1 Gr)) (HSlot u Old)Rec Order Room SPtr Cap Nw ltac:(lia)ltac:(lia)U P Run Time a InA);exact(Old a InA).
+destruct(YeoJ q SetterMark)as[field ->].
destruct(YT3 field u t o(proj1 Mu)Run Out)as(pc&l&sh&v&fin&En&SetRun& ->).
set(sub:=set_locals l(dec_clock u))in*.
destruct(Move u sub Mu eq_refl eq_refl eq_refl(conj Gr Old))as(SG&WO).
assert(Post:scan fin/\W fin).
{ assert(Keep: (scan fin/\forall a,Yjq pl bo a ->memory fin a=memory sub a) /\ (forall a,Yfok frame msg tab a ->memory fin a=memory sub a)).
{ destruct(decide(field=transaction_code))as[->|Other].
- pose proof(reached_trans _ _ _ _ _ _ Global At)as All;pose proof(KeyAt _ _ At)as Addr.
split;[exact(YfoQ start u fin pc l sh _ bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first M All Addr En SetRun I SG)|].
exact(Yfp9 start u fin pc l sh _ bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first frame tab owns Sub M All Addr En SetRun I SG Rec(HSlot sub WO)).
- assert(Cases:field=QhA.Yt1 \/field=block_reads).
{ destruct field;try tauto;exfalso;pose proof(Yfot x u fn argv body ls rt(proj1 Mx)Writer Enter At);destruct Names as[->| ->];congruence. }
destruct(YfoL site fn argv Primary Here)as(Read&Args).
destruct(YeoS fn Read)as(p0&sh0&Look&Check).
pose proof Enter as(vs&_&Found&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Look Found)as ->.
assert(Local:Ya u(strlit "addr")key).
{ apply(YeoW p0 en key(proj1 Mx)Check Key _ u At);destruct Cases as[->| ->];reflexivity. }
assert(Lo:88<=w2n key)by(unfold sourceBase in Low;lia).
split;[exact(YfoK u fin field pc l sh _ bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first Mu Cases(ex_intro _ key(conj Local(conj Lo High)))En SetRun I SG)|].
refine(YfpA u fin field pc l sh _ bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first frame tab owns Sub Mu Cases _ En SetRun I SG Rec(HSlot sub WO)).
exists key;split;[exact Local|apply(YfoI bs key owns);try assumption].
left;left;left;left;unfold YbE;right;right;right;right;right;auto. }
split;[exact(proj1(proj1 Keep))|intros a InA;exact(eq_trans(proj2 Keep a InA)(WO a InA))]. }
exact(Move fin(set_locals(locals u)fin) (YI _ _ _ _ SetRun Mu)eq_refl eq_refl eq_refl Post).
- intros q g xs u pc l sh o t Leaf At H En sub Run Out Time(Gr&Old).
pose proof(path_mapped _ _ _ _(Mx:mapped en)At)as Mu.
pose proof(Ybz body en q u g xs pc l sh At H En)as Into;fold sub in Into.
unfold account_leaf in Leaf;apply existsb_exists in Leaf as(g0&Member&Eq);apply bool_decide_spec in Eq;subst g0.
cbn[List.map List.In]in Member;destruct Member as[<-|[<-|[]]].
+pose proof(KeyAt _ _ At)as Addr.
split;[exact(proj1(YfoS u t xs pc l sh o bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first Mu Addr PlBs KeyBo KeyArr ArrTx En Run Out Gr))|].
destruct(YcD u t(strlit "sk_make")xs pc l sh o(proj1 Mu)ltac:(vm_compute;reflexivity)En Run Out)as[v ->].
destruct En as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look)as ->;destruct Addr as(bs0&Bs0&Sk).
pose proof(proj1(proj1 Gr))as(hp&os&fs&ws0&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&_).
change(FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in Bs0;injection Bs0 as<-.
intros a InA;rewrite(Yfp5 sub t v(YE bs)frame msg tab bs tx fence first owns(proj1 Mu)(proj1(proj1 Gr))(HSlot sub Old)Rec Order Room Sk ltac:(lia)Run a InA);exact(Old a InA).
+split;[exact(proj1(YepZ u t xs pc l sh o _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns Mu En Run Out Gr Reg Pl Bo))|].
destruct(YcD u t(strlit "acct_empty")xs pc l sh o(proj1 Mu)ltac:(vm_compute;reflexivity)En Run Out)as[v ->].
destruct En as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "acct_empty")=Some([],(Yh guestFn_acct_empty,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mu)Fn Look)as ->.
intros a InA;rewrite(Yfp4 input ctxt s0 k sub t v frame msg tab bs tx fence first owns D(reached_trans _ _ _ _ _ _ Global Into)Mu(proj1(proj1 Gr))(HSlot sub Old)Rec Order Run a InA);exact(Old a InA). }
exact(proj2 Tree).
Qed.
End QbLG.
Module QQZ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QAi QcK QQt QRa QcG QbKo QkY Qas Qgk Qby Qaa Qad QaM Qab QJ QN QT QaH QfF ProtectedGlobal.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QhA QS7 Q7D QZJ Qap QyN Qmv.
Lemma Y60(frame msg tab written pl bo a:word 64):YH frame ->w2n msg+176<=w2n written ->w2n tab+88<=w2n written ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->Yjq pl bo a \/Yi4 frame msg tab a ->w2n a+8<=w2n written \/w2n Yy<=w2n a.
Proof.
intros(Lo&Hi&Al)Msg Tab Pl Bo WordAt;pose proof(w2n_lt written)as Wd;change(w2n Yy)with scratchStart.
destruct WordAt as[[Early|Inside]|[[Eq|[Eq|Eq]]|[Eq|Eq]]].
- destruct Early as[<-|[<-|[<-|[<-|[]]]]];left;rewrite Yq by lia;lia.
- destruct Inside;left;lia.
- subst a;right;rewrite Yq by(pose proof(w2n_lt frame);unfold scratchEnd,scratchStart in Hi;change(dimword 64)with 18446744073709551616;lia);lia.
- subst a;left;rewrite Yq by lia;lia.
- subst a;left;rewrite Yq by lia;lia.
- subst a;left;rewrite Yq by lia;lia.
- subst a;left;rewrite Yq by lia;lia.
Qed.
End QQZ.
Module QbLH.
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
Import QcC QcF Qat Qau QfS Qae QaT Qa9 QQ QT QJ QaQ Qb5 QiN QdO Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT QiN QeR QQ Qab QJ Qau Qae Qad.
Open Scope N_scope.
Import Qa9 QlO QCf QWs QeR QMF Qb5w QTp Qht Qb44.
Definition YfpC {F}(s:state 64 F)hp(X:word 64->N->Prop):=forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ix)) ->YaB s hp ix ->forall b len,YV ix b len ->X b len.
Theorem YfpD {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first hp top(owns X:word 64->N->Prop):mapped s ->YwK s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->YbA s msg ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->Yj7 s bs tx msg owns X -> (forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ix)) ->YaB s hp ix ->forall b n,YV ix b n ->X b n) -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->(forall b n a,X b n ->YD b n a ->memory t a=memory s a) ->YwK t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\YbA t msg/\ Yj7 t bs tx msg owns X/\YfpC t top X.
Proof.
intros M Scan IxSep H Stop Al Span Cover IxCover G Dom Byte Keep.
split;[exact(YexK s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top owns X M Scan H Stop Al Span Cover IxCover G Dom Byte Keep)|].
destruct Scan as(Tables&h&parts&records&zones&old&fresh&index&H0&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Rest).
unfold Yn in H0,H;rewrite H in H0;injection H0 as<-.
pose proof Tables as(h&os&fs&ws&Ptr&_&Max&Bl&Tr&Fence&Msg&Bound&_).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(YBr s bs tx msg fence first hp owns Tables H)as(os0&fs0&ws0&Block&Tx&Warm&Gr&Recover).
assert(Read:forall a,Yi1 bs tx msg((os0++fs0)++ws0)a ->memory t a=memory s a).
{ intros a C;destruct(Cover hp os0 fs0 ws0 H Block Tx Warm Gr a C)as(b&k&Owned&Inside);exact(Keep b k a Owned Inside). }
assert(NewName:FLOOKUP(globals t)(Yag false)=Some(ValWord(Yo index)))by(rewrite G by(cbn;tauto);exact Name).
assert(NewReady:YaB t top index).
{ destruct Ready as(L&W&S0&Ct);split;[exact L|split;[exact W|split;[exact S0|]]].
apply(Ygu s t hp top _ _ _(table_lanes index)_ Ct(proj1 Span)W eq_refl Dom Byte).
intros b k a Seg C;exact(Keep b k a(IxCover index Name(conj L(conj W(conj S0 Ct)))b k Seg)C). }
assert(NewIndex:YfpC t top X).
{ intros ix Ni Ri;rewrite NewName in Ni;injection Ni as Addr.
pose proof(Yba t top top index ix(YaQ _ _ _ NewReady) (YaQ _ _ _ Ri)Addr)as ->;exact(IxCover ix Name Ready). }
split;[|split;[|exact NewIndex]].
2:{ apply(YeuO s t bs tx msg fence first hp top owns X Tables H(proj1 Span)Dom Byte Cover).
intros os1 fs1 ws1 B0 T0 W0 G0 a C;destruct(Cover hp os1 fs1 ws1 H B0 T0 W0 G0 a C)as(b&k&Owned&Inside);exact(Keep b k a Owned Inside). }
refine(Yeoi s t msg hp top index ws0 IxSep H ltac:(lia) (proj1 Span)Name(G(Yag false)ltac:(cbn;tauto))Ready Warm _ Dom Byte _ _ _).
- intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_intror I)))).
- intros a C;apply Read;right;right;left;exact C.
- intros b k a Seg C;exact(Keep b k a(IxCover index Name Ready b k Seg)C).
- intros r I b k a Seg C;apply Read;right;right;right;exists r,b,k;split;[apply in_or_app;right;exact I|auto].
Qed.
End QbLH.
Module QbLI.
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
Import Qat Qau QfS Qae QaT Qa9 QQ QT QJ QaQ Qb5 QeB Qbh QaR QiN QdO Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT QiN QQ Qab QJ Qau Qae Qad.
Open Scope N_scope.
Import Qbh Qa9 QaR QlO QCf QfO QMF QTp Qht QbLH QKD QQs Qmv QbJ6.
Definition YfpE(written base:word 64)(len:N):=88<=w2n base/\24<=len/\w2n base+len<=w2n written.
Lemma YfpF {F}(s:state 64 F)bs tx msg fence first written owns:Y7 s bs tx msg fence first owns ->Yn s written ->88<=w2n bs ->Yj7 s bs tx msg owns(YfpE written).
Proof.
intros(h&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Rest)H Bs.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
intros hp os fs ws Ptr B T W Gr a Cell.
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct Cell as[C|[C|[C|(r&b&len&I&Seg&C)]]].
- exists bs,80;split;[unfold YfpE;lia|exact C].
- exists tx,72;split;[unfold YfpE;lia|exact C].
- exists msg,176;split;[unfold YfpE;lia|exact C].
- destruct(proj1(proj1 Gr r I))as(Base&Width&Stride&Live).
exists b,len;split;[exact(YcE s written _ _ _ _ Live Base Stride b len Seg)|exact C].
Qed.
Lemma YfpG {F}(s:state 64 F)written second:Yjf s written second ->exists hp a b,Yn s hp/\aligned 3 hp/\w2n hp<=w2n Yy/\ Yeq s hp(YfpE written)[auth_row written a;auth_row second b].
Proof.
intros(hp&a&b&H&A&Cap&Rows&Peers);exists hp,a,b;split;[exact H|split;[exact A|split;[exact Cap|]]].
split;[|exact Peers];intros row I;destruct(Rows row I)as(Ready&Sep);split;[exact Ready|].
intros base len ptr k(Low&Size&End)Seg.
pose proof(Sep YnM(w2n written-w2n YnM)ptr k(conj eq_refl eq_refl)Seg)as Apart.
unfold YU in*;change(w2n YnM)with 88 in Apart;lia.
Qed.
Theorem YfpH {F}(s head:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first written top owns:mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->YbA s msg ->88<=w2n bs ->Yn s written ->YU7 s head written ->Yn head top ->aligned 3 top ->w2n top<=w2n Yy ->let X:=YfpE written in YwK head bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\ YbA head msg/\Yj7 head bs tx msg owns X/\YfpC head top X.
Proof.
intros M Scan Sep Bs H(Names&Dom&Byte& (old&new&Old&New&Span) &Frame)Top Al Cap X.
unfold Yn in Old,New,H,Top;rewrite H in Old;injection Old as<-;rewrite Top in New;injection New as<-.
pose proof(YfpF s bs tx msg fence first written owns(proj1 Scan)H Bs)as Cover.
assert(Keep:forall b len a,X b len ->YD b len a ->memory head a=memory s a).
{ intros b k a(_&_&Bound)In;apply Frame;left;unfold YD in In;lia. }
assert(IndexCover:forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ix)) ->YaB s written ix ->forall b k,YV ix b k ->X b k).
{ intros ix Name(Base&Width&Stride&Live)b k Seg.
exact(Yh1 s written _ _ _ _ Live Base Stride b k Seg). }
exact(YfpD s head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first written top owns X M(YexJ s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X written Scan H(fun p r z D=>Yon s written dir p r z D))Sep H Top Al(conj Span Cap)Cover IndexCover Names Dom Byte Keep).
Qed.
End QbLI.
Module QVk.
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
Import Qat Qau QfS Qae QaT Qa9 QU QQ QN QT QJ QaQ Qb5 QiN QdO QdY Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT QU QiN QQ Qab QJ QN Qau Qae Qad.
Open Scope N_scope.
Import QdY QlO QCf QfO QMF QTp Qht.
Import QbLI QbIj QKD QQs SiteTracker Qa4 Qv1 Qqd ProtectedGlobal Qmv Q9T QJ Qa9 Qat QbLH.
Import panLang.
Local Opaque evaluate Yi guestAst.
Definition YfpI:=[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false].
Example setter_scan_names_checked:forallb(fun k=>call_global_check k(preserves_key k 8)(Yh guestFn_htab_set))YfpI=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfpJ {F}(s t:state 64 F)hp tab ar key rv:YaB s hp(auth_row tab ar) ->Yn s hp ->w2n hp<=w2n Yy ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")(n2w 1) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros(_&Width&_&Ct)H Cap M T K V Body a High.
change(Y2z s hp tab 20 24 ar)in Ct.
destruct Ct as(Min&Ak&An&Ao&End& [(Lay&Head&Empty)|(pos&next&Ready&Range&Count)]).
- apply(YbdC s t tab(n2w 1)20 24(array_keys ar) (array_nodes ar) (array_order ar) (n2w 0) (Yde ar) (Word(n2w 1))rv M T V Empty Head ltac:(change(1<=2*array_half ar);lia)ltac:(change(0<2*array_half ar);lia)Lay Body);unfold Y5Y;lia.
- pose proof Ready as(((Ranges&_) &_) &_);destruct Ranges as(Lo&Mid&Hi).
exact(YcQM s t tab hp _ _ _ pos 20 24 _ next(Word(n2w 1))key rv Ready(proj1 Range)(proj2 Range)ltac:(lia)ltac:(change(2<=2*array_half ar);lia)H ltac:(lia)Cap M T V K Width Body a High).
Qed.
Section Insert.
Context {F:Type}(head u t:state 64 F) (ls:fmap mlstring(panSem.v 64)) (written second:word 64).
Context(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)(packet stop msg fence first:word 64) (owns:word 64->N->Prop).
Local Definition scan(s:state 64 F):=registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA s msg.
Local Definition entry:=set_locals ls(dec_clock u).
Definition Ymn(s:state 64 F)(extra:word 64->N->Prop):=exists hp a b(X:word 64->N->Prop),Yn s hp/\aligned 3 hp/\w2n hp<=w2n Yy/\ Yeq s hp(fun b len=>X b len \/extra b len)[auth_row written a;auth_row second b] /\ (forall base len,X base len ->88<=w2n base/\24<=len/\w2n base+len<=w2n hp) /\ X YnM(w2n written-w2n YnM) /\ Yj7 s bs tx msg owns X/\ YwK s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\ (forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ix)) ->YaB s hp ix ->forall b k,YV ix b k ->X b k).
Definition YfpK(s:state 64 F)key:=Ymn s(fun b len=>b=key/\ len=24).
Lemma YfpL(s:state 64 F)extra:Ymn s extra ->Ymn s(fun _ _=>False).
Proof.
intros(hp&a&b&X&H&A&Cap&Group&Rest);exists hp,a,b,X.
split;[exact H|split;[exact A|split;[exact Cap|split;[|exact Rest]]]].
split;[|exact(proj2 Group)];intros row I;destruct(proj1 Group row I)as(R&Sep);split;[exact R|].
intros p k c m[O|[]]S;exact(Sep p k c m(or_introl O)S).
Qed.
Lemma YfpM(s:state 64 F)top:sourceBase<=w2n written ->Yjf s written second ->Yn s top ->let X:=YfpE written in YwK s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->Yj7 s bs tx msg owns X ->YfpC s top X ->Ymn s(fun _ _=>False).
Proof.
intros Low Pair H X Dir Lookup Index.
destruct(YfpG s written second Pair)as(hp&a&b&Ptr&A&Cap&Group&Peers).
unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
exists top,a,b,X;split;[exact H|split;[exact A|split;[exact Cap|]]].
split.
- split;[|exact Peers];intros row I;destruct(Group row I)as(R&Apart);split;[exact R|].
intros q k p m[O|[]]S;exact(Apart q k p m O S).
- pose proof(Yv7 s written second top Pair H)as Floor.
split;[intros q k(L&Size&End);split;[exact L|split;[exact Size|lia]]|].
assert(P:X YnM(w2n written-w2n YnM))by(unfold X,YfpE;change(w2n YnM)with 88;unfold sourceBase in Low;lia).
exact(conj P(conj Lookup(conj Dir Index))).
Qed.
Lemma YSw(s z:state 64 F)hp top extra:Ymn s extra ->YbA s msg ->mapped s ->Yn s hp ->Yn z top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->Yfgz s z ->memaddrs z=memaddrs s ->be z=be s -> (forall c,w2n c+8<=w2n hp ->memory z c=memory s c) ->Ymn z extra.
Proof.
intros(h&a&b&X&H&A&Cap&Gr&Bound&Prefix&Cover&Dir&Index)Sep M Ptr Top Al Span Names Dom Byte Mem.
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
assert(Keep:forall p k c,X p k ->YD p k c ->memory z c=memory s c)by(intros p k c O C;apply Mem;destruct(Bound p k O)as(_&_&End);unfold YD in C;lia).
destruct(YfpD s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top owns X M Dir Sep Ptr Top Al Span Cover Index Names Dom Byte Keep)as(Dz&_&Cz&Iz).
exists top,a,b,X;split;[exact Top|split;[exact Al|split;[exact(proj2 Span)|]]].
split.
- refine(Ycy0 s z hp top _ _ Gr(proj1 Span)Dom Byte _);intros c Fit _;exact(Mem c Fit).
- split;[intros p k O;destruct(Bound p k O)as(L&Size&End);split;[exact L|split;[exact Size|lia]]|].
exact(conj Prefix(conj Cz(conj Dz Iz))).
Qed.
Definition YfpN(s:state 64 F)key:=forall hp row,Yn s hp ->YaB s hp row -> (Yo row=written \/Yo row=second) ->forall b len,YV row b len ->YU key 24 b len.
Lemma YfpO(s:state 64 F)key:Ymn s(fun _ _=>False) ->YfpN s key ->YfpK s key.
Proof.
intros(hp&a&b&X&H&A&Cap&Group&Rest)Query.
exists hp,a,b,X;split;[exact H|split;[exact A|split;[exact Cap|split;[|exact Rest]]]].
split;[|exact(proj2 Group)];intros row I;destruct(proj1 Group row I)as(R&Sep);split;[exact R|].
intros p k c m[O|(-> & ->)]S;[exact(Sep p k c m(or_introl O)S)|].
apply(Query hp row H R);[destruct I as[<-|[<-|[]]];cbn;auto|exact S].
Qed.
End Insert.
End QVk.
Module QbLJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdx Qaj QQ QJ.
Open Scope N_scope.
Import QN QT QcK.
Local Opaque evaluate Yi guestAst.
Import QyN.
Import SourceSemantics Parameters.
Import QKD QfO QtS Qht Qmv Qae Qad.
Import QpI SiteTracker QVk.
Section loop.
Context {F:Type}(start head:state 64 F) (lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(packet packet_end:word 64)(msg fence first:word 64)(owns:word 64->N->Prop) (written second:word 64)(watch:word 64->Prop).
Local Abbreviation bytes:=(w2n packet_end-w2n packet).
Local Definition layout(s:state 64 F):=Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s(fun _ _=>False).
Local Definition scan(u:state 64 F):=registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\YbA u msg.
Definition authorization_invariant u:=layout u/\scan u/\Yjf u written second/\forall a,watch a ->memory u a=memory head a.
Hypothesis owned:owns fence(w2n first-w2n fence).
Hypothesis ordered:w2n written+88<=w2n second.
Hypothesis outside:forall a,watch a ->w2n a+8<=w2n written \/w2n Yy<=w2n a.
Lemma authorization_same_data s t:mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->authorization_invariant s ->authorization_invariant t.
Proof.
intros M E D B(Layout&Gr&Pair&Words);pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
pose proof Pair as(h0&a0&b0&Ptr&Al&Max&_).
assert(Top:Yn t h0)by(unfold Yn;rewrite Gl;exact Ptr).
split;[|split;[exact(Yz2 s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns M Mem Gl D B owned Gr)|split]].
- refine(YSw written second bs pl rows n bo arr tx log buf ws dir floor packet packet_end msg fence first owns s t h0 h0 _ Layout(proj2 Gr)M Ptr Top Al(conj(N.le_refl _)Max)_ D B _);[intros k _;rewrite Gl;reflexivity|intros c _;rewrite Mem;reflexivity].
- pose proof Pair as(hp&a&b&H&A&Cap&_);assert(T:Yn t hp)by(unfold Yn;rewrite Gl;exact H).
exact(Ywj s t written second hp hp Pair H T A ltac:(lia)D B(fun c _ _=>f_equal(fun m=>m c)Mem)ltac:(lia)).
- intros;rewrite Mem;auto.
Qed.
End loop.
End QbLJ.
Module QbLK.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QKD QRD Qat Qa9 Qau Qmv QU Qad Qae QQs QZ QQ QJ QcU Q8O QN QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QN QT Qae Qad QQ Qab QJ QcU Qat Qau Qjy QZ QU.
Import alignment.
Import words.
Import QN QT QJ QaM Qdc QU ProtectedGlobal.
Import Parameters.
Import QQ QaX Qae Qad.
Import SourceSemantics.
Import QaT QZ QU QhI QbY Qab Qat QfS Qa9 QcU Qae Qau Qap QcF QbK8 QRD.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Theorem YfpP {F}(s t:state 64 F)child warm hp key written second a b ret:let pair:=[auth_row written a;auth_row second b]in mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yl s child 168=Word(Yo warm) ->Ya s(strlit "addr")key ->YaT s hp warm ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Yaw warm<=24 ->aligned 3 key ->w2n key+24<=w2n hp ->Yau(fun c k=>c=key/\k=24)warm ->Yeq s hp(Yur YnM written)pair -> (forall row,List.In row pair ->Yau(YV row)warm) ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->exists stop moved,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ Yo moved=Yo warm/\Yaw moved=Yaw warm/\table_stride moved=table_stride warm/\ YaT t stop moved/\Yeq t stop(Yur YnM written)pair/\ (forall row,List.In row pair ->Yau(YV row)moved) /\ (forall X,Yau X warm ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->Yau X moved) /\ (forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->Yau(fun c k=>c=base/\k=bytes)warm ->YD base bytes cell ->memory t cell=memory s cell) /\ memaddrs t=memaddrs s/\be t=be s.
Proof.
intros pair M Ev Slot Key T H Al Lim W Ak Kh Ap G Apart Run.
destruct(Yfld s t child warm hp key written second a b(Some(panSem.Return ret))M Ev Slot Key T H Al Lim W Ak Kh Ap G Apart Run Logic.I)as(stop1&m1&H1&A1&S1&Ad1&T1&G1&P1).
destruct(Yecs s t child warm hp key ret M Ev Slot Key T H Al Lim W Ak Kh Ap Run)as(stop2&m2&H2&A2&S2&Ad2&By2&St2&T2&Tr2&Keep2&D2&B2).
assert(E:stop1=stop2)by(unfold Yn in H1,H2;rewrite H1 in H2;injection H2 as ->;reflexivity);subst stop2.
assert(Em:m1=m2)by exact(Yba t stop1 stop1 m1 m2(proj1 T1)(proj1 T2)(eq_trans Ad1(eq_sym Ad2))).
subst m2.
exists stop1,m1;split;[exact H1|split;[exact A1|split;[exact S1|split;[exact Ad1|split;[exact By2|split;[exact St2|split;[exact T1|split;[exact G1|split;[exact P1|split;[exact Tr2|split;[exact Keep2|split;[exact D2|exact B2]]]]]]]]]]]].
Qed.
End QbLK.
Module Q7E.
Import Qdq Qbm.
Import alignment.
Import Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ QaM Qdc ProtectedGlobal.
Import Parameters.
Import QaX Qae Qad.
Import SourceSemantics.
Import Qbm QaT Qaa.
Import lemmas.
Import QhI QbY Qab Qat QfS Qa0 Qa9 Qbi.
Import Qau QaJ Qby Qbh QbE QaD QZ Qaa.
Open Scope N_scope.
Lemma YfpQ(m:word 64)o:w2n m+o<dimword 64 ->w2n(m+n2w o)%w=w2n m+o.
Proof. intro B;exact(Yq m o B). Qed.
  Lemma YfpR {F}(s t:state 64 F)msg items:List.Forall2(YaU s msg)message_access_rows items ->memaddrs t=memaddrs s ->memory t(msg+n2w 152)%w=memory s(msg+n2w 152)%w ->memory t(msg+n2w 160)%w=memory s(msg+n2w 160)%w ->List.Forall2(YaU t msg)message_access_rows items.
Proof.
intros W D G1 G2.
inversion W as[|? a ? tl RA Rest];subst;inversion Rest as[|? b ? e RB End];subst;inversion End;subst.
destruct RA as((Da&Sa) &Wa&Ta),RB as((Db&Sb) &Wb&Tb).
change(Yl s msg 152=Word(Yo a))in Sa;change(Yl s msg 160=Word(Yo b))in Sb.
constructor;[|constructor;[|constructor]].
- split;[split;[rewrite D;exact Da|change(Yl t msg 152=Word(Yo a));unfold Yl in*;rewrite G1;exact Sa]|exact(conj Wa Ta)].
- split;[split;[rewrite D;exact Db|change(Yl t msg 160=Word(Yo b));unfold Yl in*;rewrite G2;exact Sb]|exact(conj Wb Tb)].
Qed.
  Lemma YfpS {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory t a=memory s a) ->Yak t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Ptr Stop Al Span BG TG Dom Byte Keep.
unfold Yn in H;rewrite Ptr in H;injection H as<-.
assert(M48:w2n(msg+n2w 48)%w=w2n msg+48)by(rewrite YfpQ by(pose proof(w2n_lt hp);lia);reflexivity).
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;[lia|intros Ex;subst x;lia]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;[lia|intros Ex;subst x;lia]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(YfpR s t msg warm Warm Dom);unfold Yl;apply Keep; (rewrite YfpQ by(pose proof(w2n_lt hp);lia);lia)||(intros Ex;apply(f_equal(@w2n 64))in Ex;rewrite !YfpQ in Ex by(pose proof(w2n_lt hp);lia);lia).
*split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(YlZ s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg[Low End].
destruct(proj1(proj1 Gr r I))as(Base&Width&Wide&Rep).
destruct(YcE s hp _ _ _ _ Rep Base Wide b len Seg)as(_&_&Limit);apply Keep;[lia|].
pose proof(proj2(proj1 Gr r I)(fence)(w2n first-w2n fence)b len(or_intror(conj eq_refl eq_refl))Seg)as Ap.
intros Ex;subst a;unfold YU in Ap;lia.
Qed.
Import Qg7 Qfu Qks Qb2 Qbv Qap.
  Lemma YfpT {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->YbO s msg 152 ->YbO s msg 160 ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory t a=memory s a) ->YbO t msg 152/\YbO t msg 160.
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&W&G&Unique&Bounds)Ptr L1 L2 Dom Byte Keep.
unfold Yn in H;rewrite Ptr in H;injection H as<-.
assert(M48:w2n(msg+n2w 48)%w=w2n msg+48)by(apply Yq;pose proof(w2n_lt hp);lia).
inversion W as[|? a ? tl RA Rest];subst;inversion Rest as[|? b ? e RB End];subst;inversion End;subst.
destruct RA as((Da&Sa) &Wa&Ta),RB as((Db&Sb) &Wb&Tb).
change(Yl s msg 152=Word(Yo a))in Sa;change(Yl s msg 160=Word(Yo b))in Sb.
assert(Ia:List.In a((old++fresh)++[a;b]))by(apply in_or_app;right;cbn;tauto).
assert(Ib:List.In b((old++fresh)++[a;b]))by(apply in_or_app;right;cbn;tauto).
assert(Move:forall r,List.In r((old++fresh)++[a;b]) ->forall off,Yl s msg off=Word(Yo r) ->(off=152 \/off=160) ->YbO s msg off ->YbO t msg off).
{ intros r I off Sr Off Lr.
destruct(proj1 G r I)as(Ready&Ap).
pose proof(conj Ready(Yf6r s msg off hp r Lr Sr Ready))as T.
exists hp,r;split.
- unfold Yl in*;rewrite Keep;[exact Sr|rewrite Yq by(pose proof(w2n_lt hp);lia);destruct Off as[-> | ->];lia|].
intros Ex;apply(f_equal(@w2n 64))in Ex;rewrite Yq in Ex by(pose proof(w2n_lt hp);destruct Off as[-> | ->];lia);rewrite M48 in Ex;destruct Off as[-> | ->];lia.
- apply(Yfc s t hp r T Dom Byte).
intros b0 len cell Seg(C1&C2);pose proof(Yjz s hp r b0 len T Seg)as Hb.
pose proof(Ap fence(w2n first-w2n fence)b0 len(or_intror(conj eq_refl eq_refl))Seg)as Sep.
apply Keep;[lia|intros Ex;subst cell;unfold YU in Sep;lia]. }
exact(conj(Move a Ia 152 Sa(or_introl eq_refl)L1)(Move b Ib 160 Sb(or_intror eq_refl)L2)).
Qed.
  Definition Yv3 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev:=Yak s bs pl rows n bo arr tx log builder msg fence first/\Ybi s ev msg/\ YbO s msg 152/\YbO s msg 160.
Lemma YfpU {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev:YH ev ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,a<>(msg+n2w 48)%w ->w2n a<w2n ev+192 ->memory t a=memory s a) ->Yv3 s bs pl rows n bo arr tx log builder msg fence first ev ->Yv3 t bs pl rows n bo arr tx log builder msg fence first ev.
Proof.
intros Fr Gl Dom Byte Keep(G& (C1&C2) &L1&L2).
pose proof G as(hp&old&fresh&warm&H&Al&Lim&_&_&_&Msg&Top&_).
pose proof(proj1 Fr)as Low;change(w2n Yy<=w2n ev)in Low.
pose proof(proj1(proj2 Fr))as Upr;change(w2n ev+280<=2965299200)in Upr.
assert(M48:w2n(msg+n2w 48)%w=w2n msg+48)by(apply Yq;pose proof(w2n_lt hp);lia).
assert(Kh:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory t a=memory s a)by(intros a A N;apply Keep;[exact N|change(w2n Yy)with 2952790016 in Lim,Low;lia]).
assert(Ht:Yn t hp)by(unfold Yn;rewrite Gl;exact H).
split;[apply(YfpS s t bs pl rows n bo arr tx log builder msg fence first hp hp G H Ht Al(conj(N.le_refl _)Lim)); [rewrite Gl;reflexivity|rewrite Gl;reflexivity|exact Dom|exact Byte|exact Kh]|].
assert(Cell:forall off,(off=168 \/off=176) ->memory t(ev+n2w off)%w=memory s(ev+n2w off)%w).
{ intros off Off;apply Keep.
- intros Ex;apply(f_equal(@w2n 64))in Ex;rewrite M48,Yq in Ex by(destruct Off as[-> | ->];change(dimword 64)with 18446744073709551616;lia);change(w2n Yy)with 2952790016 in Lim,Low;lia.
- rewrite Yq by(destruct Off as[-> | ->];change(dimword 64)with 18446744073709551616;lia);destruct Off as[-> | ->];lia. }
assert(MsgCell:forall off,(off=152 \/off=160) ->memory t(msg+n2w off)%w=memory s(msg+n2w off)%w).
{ intros off Off;apply Kh.
- rewrite Yq by(pose proof(w2n_lt hp);destruct Off as[-> | ->];lia);destruct Off as[-> | ->];lia.
- intros Ex;apply(f_equal(@w2n 64))in Ex;rewrite M48,Yq in Ex by(pose proof(w2n_lt hp);destruct Off as[-> | ->];lia);destruct Off as[-> | ->];lia. }
split;[unfold Ybi,load_table in*;split;[rewrite(Cell 168),(MsgCell 152)by auto;exact C1|rewrite(Cell 176),(MsgCell 160)by auto;exact C2]|].
exact(YfpT s t bs pl rows n bo arr tx log builder msg fence first hp G H L1 L2 Dom Byte Kh).
Qed.
End Q7E.
Module QbLL.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import lemmas.
Import option.
Import asm.
Import list.
Import alist.
Import ffi.
Import QbV QcH QkC QCB QZ QT Qag QU Qbg Qb1K Qb1M Qb1c Qb1Z Qan Qaa Qc0 Qdc QaI Qd0 QcB QaL QaM QQ QAG QbC QJ Qcq Qa5 QY QN Qae Qak Qh5 Qwe Qb2T QJS Qad Qmv Qb3e QcU Qfu QaA QaJ Qat Qab QgR Qa9 Qkk Qdr Qau Qeg Qpl Qbh QasB Qg7.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Definition linked_companion {F}(s:state 64 F)(lo tab:word 64)size lanes:=exists hp r,Yn s hp/\Yo r=tab/\Yaw r=size/\table_lanes r=lanes/\ YaT s hp r/\Yau(Yur lo tab)r.
Section InsertLinked.
Context {F:Type}(u t:state 64 F)(x:varname)(key:exp 64)(lo tab kv:word 64)(size stride lanes:N).
Hypothesis Mu:mapped u.
Hypothesis Run:evaluate(panLang.Call(Some(None,None))(strlit "htab_set")[Var Local x;key;panLang.Const(n2w 1)],u)=(None,t).
Hypothesis Lx:FLOOKUP(locals u)x=Some(ValWord tab).
Hypothesis Ek:eval u key=Some(ValWord kv).
Hypothesis Base:sourceBase<=w2n tab.
Hypothesis Str8:8<=stride.
Hypothesis Lo88:88<=w2n lo.
Hypothesis Gap:w2n lo+24<=w2n tab.
Hypothesis Fit:w2n kv+size<=dimword 64.
Hypothesis Cover:forall a,YcI kv size a ->YD lo(w2n tab-w2n lo)a.
Hypothesis State:YQ9 u lo tab size stride.
Hypothesis Comp:linked_companion u lo tab size lanes.
Theorem table_insert_linked:linked_companion t lo tab size lanes.
Proof.
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&p&ls&rt&v&z&Args&L&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lx,Ek in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mu),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>set(e:=en)in Body end.
assert(Me:mapped e)by exact Mu.
assert(Ht:Ya e(strlit "t")tab)by(unfold Ya,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hk:Ya e(strlit "key")kv)by(unfold Ya,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hv:Ya e(strlit "value")(n2w 1))by(unfold Ya,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct Comp as(hp&r&H&At&Bt&Lt&Tr&Ap).
destruct State as(hp' &a&H' &Al&Lim&Contents&_).
assert(Eh:hp'=hp)by(unfold Yn in H,H';rewrite H in H';injection H' as ->;reflexivity);subst hp'.
assert(Owns:forall b len,Yur lo tab b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len(-> & ->).
pose proof(Yh1 u hp tab size stride a Contents Base Str8)as Segs.
pose proof(Segs tab 88 ltac:(left;split;reflexivity));lia. }
assert(Te:YaT e hp r)by(apply(YiZ u e hp r);[reflexivity|exact Tr]).
assert(He:Yn e hp)by exact H.
assert(G:Ydn e hp(Yur lo tab)[r]).
{ split;[intros r0[<-|[]];exact(conj(proj1 Te)Ap)|intros r0 q[<-|[]][<-|[]]N;contradiction]. }
assert(Cv:forall cell,YcI kv(Yaw r)cell ->exists b n,Yop(Yur lo tab)[]b n/\YD b n cell).
{ intros cell Q;rewrite Bt in Q;exists lo,(w2n tab-w2n lo);split;[left;split;reflexivity|exact(Cover cell Q)]. }
assert(Ft:w2n kv+Yaw r<=dimword 64)by(rewrite Bt;exact Fit).
assert(Tt:Ya e(strlit "t")(Yo r))by(rewrite At;exact Ht).
destruct(Yemw e z hp(Yur lo tab)r[]kv(n2w 1)v Te G(fun q I=>match I with end)Owns Cv Ft He Al Lim Me Tt Hk Hv Body)as(stop&new&Hz&Alz&Span&_&Tz&Gz&_).
exists stop,(Yd7 r new);split;[exact Hz|split;[exact At|split;[exact Bt|split;[exact Lt|split]]]].
- apply(YiZ z _ stop _);[reflexivity|exact Tz].
- exact(proj2(proj1 Gz _(or_introl eq_refl))).
Qed.
End InsertLinked.
Lemma companion_frame {F}(s t:state 64 F)lo tab size lanes:Yj t=Yj s ->linked_companion s lo tab size lanes ->linked_companion t lo tab size lanes.
Proof.
intros E(hp&r&H&A&B&L&T&Ap);exists hp,r.
assert(G:globals t=globals s)by exact(f_equal(@globals 64 F)E).
split;[unfold Yn;rewrite G;exact H|split;[exact A|split;[exact B|split;[exact L|split;[exact(YiZ s t hp r E T)|exact Ap]]]]].
Qed.
  Section PrecompilesL.
Context {F:Type}(lo tab base:word 64).
Hypothesis Base:sourceBase<=w2n tab.
Hypothesis Lo88:88<=w2n lo.
Hypothesis Gap:w2n lo+24<=w2n tab.
Hypothesis Cover:forall j a,j<18 ->YcI(base+n2w(j*20))%w 20 a ->YD lo(w2n tab-w2n lo)a.
Hypothesis Room:w2n base+360<=w2n tab.
End PrecompilesL.
Section WarmLoopL.
Context {F:Type}(x i:varname)(key g:exp 64)(lo tab:word 64)(size stride lanes bound:N)(s0:state 64 F).
Hypothesis Xi:x<>i.
Hypothesis Base:sourceBase<=w2n tab.
Hypothesis Width:YlI size.
Hypothesis Str:stride=8*lanes.
Hypothesis Str8:8<=stride.
Hypothesis Lo88:88<=w2n lo.
Hypothesis Gap:w2n lo+24<=w2n tab.
Hypothesis Bytes:ordinary_with_bytes(warm_body x i key)=true.
Hypothesis Bound:bound<dimword 64.
  Definition warm_frameL(s:state 64 F):= (forall y,y<>i ->FLOOKUP(locals s)y=FLOOKUP(locals s0)y) /\ (forall a,YD lo(w2n tab-w2n lo)a ->memory s a=memory s0 a) /\memaddrs s=memaddrs s0/\ FLOOKUP(globals s)YFI=FLOOKUP(globals s0)YFI.
Hypothesis Guard:forall(s:state 64 F)j w,warm_frameL s ->Ya s i(n2w j) ->j<=bound ->eval s g=Some(ValWord w) ->w<>n2w 0 ->j<bound.
Hypothesis Key:forall(s:state 64 F)j,warm_frameL s ->Ya s i(n2w j) ->j<bound ->exists kv,eval s key=Some(ValWord kv) /\w2n kv+size<=dimword 64/\ forall a,YcI kv size a ->YD lo(w2n tab-w2n lo)a.
Lemma warm_body_stepL(s t:state 64 F)j:mapped s ->Ya s x tab ->j<bound ->warm_frameL s ->YQ9 s lo tab size stride ->linked_companion s lo tab size lanes ->Ya s i(n2w j) ->evaluate(warm_body x i key,s)=(None,t) ->Ya t i(n2w(j+1)) /\warm_frameL t/\YQ9 t lo tab size stride/\linked_companion t lo tab size lanes/\YejB lo tab s t.
Proof.
intros M Ax J Fr Ts Lc I Run;rewrite evaluate_eqn in Run;cbn[warm_body evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(panLang.Call(Some(None,None))(strlit "htab_set")[Var Local x;key;panLang.Const(n2w 1)],s))as[[r|]u]eqn:Insert in Run;[discriminate|].
destruct(Key s j Fr I J)as(kv&Ek&Fit&Cov).
destruct(YejA s u x key lo tab kv size stride lanes M Insert Ax Ek Base Width Str Str8 Lo88 Gap Fit Cov Ts)as(Tu&Keep&Grow&Loc&Dom&Byte&Code&Keys).
pose proof(table_insert_linked s u x key lo tab kv size stride lanes M Insert Ax Ek Base Str8 Lo88 Gap Fit Cov Ts Lc)as Lu.
assert(Iu:Ya u i(n2w j))by(unfold Ya;rewrite Loc;exact I).
pose proof(Yao _ _ protected_precompiles(panLang.Call(Some(None,None))(strlit "htab_set")[Var Local x;key;panLang.Const(n2w 1)],s)(proj1 M)eq_refl _ _ Insert)as Pk.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(Ybj u i _(n2w 1)Iu)in Run;destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate Run].
rewrite word_add_n2w;split;[apply YaS|split;[split;[|split;[|split]]|split;[exact Tu|split;[(apply(companion_frame u);[reflexivity|exact Lu])|]]]].
- intros y Ny;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[congruence|rewrite Loc;exact(proj1 Fr y Ny)].
- intros a C;cbn[set_var set_locals memory];rewrite(Keep a C);exact(proj1(proj2 Fr)a C).
- cbn[set_var set_locals memaddrs];rewrite Dom;exact(proj1(proj2(proj2 Fr))).
- cbn[set_var set_locals globals];rewrite Pk;exact(proj2(proj2(proj2 Fr))).
- split;[exact Keep|split;[exact Grow|split;[exact Dom|split;[exact Byte|split;[exact Code|exact Keys]]]]].
Qed.
Theorem warm_loop_stateL(s t:state 64 F)j:mapped s ->Ya s x tab ->j<=bound ->warm_frameL s ->YQ9 s lo tab size stride ->linked_companion s lo tab size lanes ->Ya s i(n2w j) ->evaluate(While g(warm_body x i key),s)=(None,t) ->Ya t x tab/\warm_frameL t/\YQ9 t lo tab size stride/\linked_companion t lo tab size lanes/\YejB lo tab s t.
Proof.
remember(bound-j)as left;revert j s Heqleft;induction left as[left IH]using(well_founded_induction N.lt_wf_0).
intros j s ->M Ax Range Fr Ts Lc I Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s g)as[[[w]| | ]|]eqn:Gd in Run;try discriminate.
destruct(negb _)eqn:On in Run.
2:{ injection Run as<-;split;[exact Ax|split;[exact Fr|split;[exact Ts|split;[exact Lc|]]]].
split;[intros;reflexivity|split;[pose proof Ts as(hp&_&H&_);exists hp,hp;split;[exact H|split;[exact H|lia]]|split;[reflexivity|split;[reflexivity|split;[reflexivity|intros;reflexivity]]]]]. }
assert(J:j<bound).
{ apply(Guard s j w Fr I Range Gd);intros ->;rewrite(proj2(bool_decide_spec _)eq_refl)in On;discriminate On. }
destruct(clock s=?0)eqn:Tick in Run;[discriminate|].
destruct(evaluate(warm_body x i key,dec_clock s))as[[r|]u]eqn:Step in Run.
{ pose proof(YfU _ Bytes(dec_clock s)u _ Step)as Ex;destruct r;try discriminate;contradiction. }
destruct(warm_body_stepL(dec_clock s)u j M Ax J Fr Ts(companion_frame s(dec_clock s)_ _ _ _ eq_refl Lc)I Step)as(Iu&Fu&Tu&Lu&Eff).
assert(Au:Ya u x tab)by(unfold Ya;rewrite(proj1 Fu x Xi);rewrite<-(proj1 Fr x Xi);exact Ax).
destruct(IH(bound-(j+1))ltac:(lia)(j+1)u eq_refl(YI _ _ _ _ Step M)Au ltac:(lia)Fu Tu Lu Iu Run)as(At&Ft&Tt&Lt&Eff2).
split;[exact At|split;[exact Ft|split;[exact Tt|split;[exact Lt|exact(YejC lo tab s u t Eff Eff2)]]]].
Qed.
End WarmLoopL.
  Lemma companion_of_empty {F}(s:state 64 F)lo tab size lanes:sourceBase<=w2n tab ->YlI size ->8<=8*lanes ->YQ9 s lo tab size(8*lanes) ->YeB s tab ->linked_companion s lo tab size lanes.
Proof.
intros Base Wid Str8(hp&a&H&Al&Lim&Contents&Out)Root.
exists hp,(Build_table_instance tab size lanes a);split;[exact H|split;[reflexivity|split;[reflexivity|split;[reflexivity|split]]]].
- split;[split;[exact Base|split;[exact Wid|split;[exact Str8|exact(YL9 s hp tab size(8*lanes)a Contents)]]]|left;exact Root].
- intros b n c k(-> & ->)Seg.
unfold YV,YIi,Yr5 in Seg;cbn[Yo table_stride table_arrays_at table_lanes]in Seg.
destruct Out as(O1&O2&O3&O4).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];assumption.
Qed.
  Local Abbreviation lo:=(n2w 88:word 64).
Theorem level2_walkL {F}(m:state 64 F)h0 bo arr pl rows n bs cells s1 tab stop site(root:prog 64)(st0:state 64 F){result:Prop}:mapped m ->Yn m h0 ->w2n h0<=w2n Yy ->YlW bo arr pl rows n bs cells m ->(exists c,cells c) -> (forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n YG<=w2n a) ->FLOOKUP(locals s1)(strlit "aa")=Some(ValWord tab) ->Yzs s1 tab stop 20 24 ->w2n h0<=w2n tab ->aligned 3 tab=true ->mapped s1 ->be s1=be m ->frozen bo arr pl rows n bs cells m h0 s1 -> (exists kv,FLOOKUP(locals s1)(strlit "sender")=Some(ValWord kv) /\w2n lo<=w2n kv/\w2n kv+20<=w2n tab) -> (exists base,FLOOKUP(globals s1)YFI=Some(ValWord base) /\w2n lo<=w2n base/\w2n base+360<=w2n tab) -> (exists nalv,FLOOKUP(locals s1)(strlit "nal")=Some(ValWord nalv) /\w2n nalv+1<9223372036854775808/\ forall(s:state 64 F)j,(forall y,y<>strlit "i" ->FLOOKUP(locals s)y=FLOOKUP(locals s1)y) -> (forall a,YD lo(w2n tab-w2n lo)a ->memory s a=memory s1 a) ->memaddrs s=memaddrs s1 ->Ya s(strlit "i")(n2w j) ->j<w2n nalv+1 ->exists kv,eval s address_key=Some(ValWord kv) /\w2n lo<=w2n kv/\w2n kv+20<=w2n tab) -> (forall s3,YQ9 s3 lo tab 20 24 ->linked_companion s3 lo tab 20 3 ->mapped s3 ->be s3=be m ->frozen bo arr pl rows n bs cells m h0 s3 -> (forall y,y<>strlit "i" ->FLOOKUP(locals s3)y=FLOOKUP(locals s1)y) -> (forall a,YD lo(w2n tab-w2n lo)a ->memory s3 a=memory s1 a) ->memaddrs s3=memaddrs s1 ->reached root st0 YejI s3 ->caller_path Yol YcT site YejI s3 ->result) ->reached root st0 YNE s1 ->caller_path Yol YcT site YNE s1 ->result.
Proof.
intros Mm H0 Lh Im Cells Sp La Created Tlo At M1 B1 P1(kv&Ls&Kl&Kh)(base&Bp&Bl&Bh)(nalv&Ln&Nb&KA)L3 Q R.
pose proof(YejK m h0 bo arr pl rows n bs cells H0 Lh Im Cells Sp)as G80.
assert(Lo88:88<=w2n lo)by(vm_compute;discriminate).
assert(Wlo:w2n lo=88)by reflexivity.
assert(Gap:w2n lo+24<=w2n tab)by(rewrite Wlo;change(w2n YG)with 2701132496 in G80;lia).
assert(Sp88:forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n lo<=w2n a)by(intros c a Hc Rd;rewrite Wlo;pose proof(Sp c a Hc Rd);change(w2n YG)with 2701132496 in*;lia).
assert(Base:sourceBase<=w2n tab)by(change(w2n YG)with 2701132496 in G80;unfold sourceBase;lia).
assert(Xi:strlit "aa"<>strlit "i")by discriminate.
pose proof(w2n_lt tab)as Tt.
rewrite aa_cont_shape in R,Q.
  destruct(Yxr _ _ _ _ _ _ _ _ Q R eq_refl)as(x0&E0&R0&Q0);apply skip_run in E0;subst x0.
  destruct(Yxr _ _ _ _ _ _ _ _ Q0 R0 eq_refl)as(x1&E1&R1&Q1).
destruct(YejA s1 x1(strlit "aa")(Var Local(strlit "sender"))lo tab kv 20 24 3 M1 E1 La ltac:(cbn[eval];exact Ls)Base ltac:(left;left;reflexivity)eq_refl ltac:(lia)Lo88 Gap ltac:(lia)(Y1X lo tab kv 20 YejN At Kl Kh) (created_state s1 lo tab stop 20 24 Created Gap))as(T1&Keep1&Grow1&Loc1&Dom1&Byte1&Code1&Keys1).
assert(Cm0:linked_companion s1 lo tab 20 3).
{ apply(companion_of_empty s1 lo tab 20 3 Base ltac:(left;left;reflexivity)ltac:(lia)(created_state s1 lo tab stop 20 24 Created Gap)).
destruct Created as(_&_&_&ks&ns&od&hf&_&_&Rt&_);exact Rt. }
pose proof(table_insert_linked s1 x1(strlit "aa")(Var Local(strlit "sender"))lo tab kv 20 24 3 M1 E1 La ltac:(cbn[eval];exact Ls)Base ltac:(lia)Lo88 Gap ltac:(lia)(Y1X lo tab kv 20 YejN At Kl Kh)(created_state s1 lo tab stop 20 24 Created Gap)Cm0)as Cm1.
pose proof(YI _ _ _ _ E1 M1)as Mx1.
assert(Eff1:YejB lo tab s1 x1)by exact(conj Keep1(conj Grow1(conj Dom1(conj Byte1(conj Code1 Keys1))))).
pose proof(YejM m h0 bo arr pl rows n bs cells lo tab s1 x1 H0 Im Sp88 Tlo P1 M1 B1 Eff1 Mx1 ltac:(destruct T1 as(hq&_&Hq&_&Lq&_);exists hq;split;[exact Hq|exact Lq]))as Px1.
assert(Bx1:be x1=be m)by(rewrite Byte1;exact B1).
pose proof(Yao _ _ protected_precompiles(YejF,s1)(proj1 M1)eq_refl _ _ E1)as Pk1.
  destruct(Yxr _ _ _ _ _ _ _ _ Q1 R1 eq_refl)as(x2&E2&R2&Q2);apply skip_run in E2;subst x2.
  destruct(Yxr _ _ _ _ _ _ _ _ Q2 R2 eq_refl)as(x3&E3&R3&Q3).
destruct(Yc5 _ _ _ _ E3)as(v3&Ev3& ->);cbn[eval]in Ev3;injection Ev3 as<-.
set(x3:=set_var(strlit "i")(ValWord(n2w 0))x1)in*.
assert(L3a:FLOOKUP(locals x3)(strlit "aa")=Some(ValWord tab))by(unfold x3;rewrite Yhx by discriminate;rewrite Loc1;exact La).
  destruct(Yxr _ _ _ _ _ _ _ _ Q3 R3 eq_refl)as(x4&E4&R4&Q4).
rewrite warm_loop_body in E4.
assert(Ptr3:FLOOKUP(globals x3)YFI=Some(ValWord base))by(unfold x3;cbn[set_var set_locals globals];rewrite Pk1;exact Bp).
assert(Mx3:mapped x3)by exact Mx1.
assert(Px3:frozen bo arr pl rows n bs cells m h0 x3)by(apply(frozen_same bo arr pl rows n bs cells m h0 x1 x3);[reflexivity|exact Px1]).
assert(I3:Ya x3(strlit "i")(n2w 0))by(apply YaS).
assert(Cm3:linked_companion x3 lo tab 20 3)by(apply(companion_frame x1);[reflexivity|exact Cm1]).
destruct(warm_loop_stateL(strlit "aa")(strlit "i")Ybdg Ybdj lo tab 20 24 3 18 x3 Xi Base ltac:(left;left;reflexivity)eq_refl ltac:(lia)Lo88 Gap(proj1 warm_bodies_bytes)ltac:(change(dimword 64)with 18446744073709551616;lia))with(s:=x3)(t:=x4)(j:=0)as(L4a&Fr4&T4&Cm4&Eff4).
- intros s j w _ I J Gd Nz;cbn[Ybdj eval]in Gd;unfold Ywy in Gd;unfold Ya in I;rewrite I in Gd;cbn[asm.word_cmp ValWord]in Gd;rewrite YejJ in Gd by lia;destruct(N.ltb_spec j 18);[lia|injection Gd as<-;contradiction].
- intros s j(_&_&_&Ps)I J;exists(base+n2w(j*20))%w.
assert(W:w2n(base+n2w(j*20))%w=w2n base+j*20)by(rewrite Yq by lia;reflexivity).
split;[cbn[Ybdg eval extra.OPT_MMAP];unfold Ywy;rewrite Ps,Ptr3;unfold Ya in I;rewrite I;change(Some(ValWord(base+(n2w j*n2w 20+n2w 0))%w)=Some(ValWord(base+n2w(j*20))%w));rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity|].
split;[lia|apply Y1X;[exact YejN|exact At|lia|lia]].
- exact Mx3.
- exact L3a.
- lia.
- split;[intros;reflexivity|split;[intros;reflexivity|split;reflexivity]].
- exact T1.
- exact Cm3.
- exact I3.
- exact E4.
- pose proof(YI _ _ _ _ E4 Mx3)as Mx4.
pose proof(YejM m h0 bo arr pl rows n bs cells lo tab x3 x4 H0 Im Sp88 Tlo Px3 Mx3 Bx1 Eff4 Mx4 ltac:(destruct T4 as(hq&_&Hq&_&Lq&_);exists hq;split;[exact Hq|exact Lq]))as Px4.
destruct Eff4 as(Keep4&Grow4&Dom4&Byte4&Code4&Keys4).
destruct Fr4 as(Loc4&Mem4&Adr4&_).
  destruct(Yxr _ _ _ _ _ _ _ _ Q4 R4 eq_refl)as(x5&E5&R5&Q5).
destruct(Yc5 _ _ _ _ E5)as(v5&Ev5& ->);cbn[eval]in Ev5;injection Ev5 as<-.
set(x5:=set_var(strlit "i")(ValWord(n2w 0))x4)in*.
assert(Mx5:mapped x5)by exact Mx4.
assert(Px5:frozen bo arr pl rows n bs cells m h0 x5)by(apply(frozen_same bo arr pl rows n bs cells m h0 x4 x5);[reflexivity|exact Px4]).
assert(Bx5:be x5=be m)by(unfold x5;cbn[set_var set_locals be];rewrite Byte4;exact Bx1).
  assert(Lc5:forall y,y<>strlit "i" ->FLOOKUP(locals x5)y=FLOOKUP(locals s1)y).
{ intros y Ny;unfold x5;rewrite Yhx by(intros E;exact(Ny(eq_sym E)));rewrite(Loc4 y Ny);unfold x3;rewrite Yhx by(intros E;exact(Ny(eq_sym E)));rewrite Loc1;reflexivity. }
assert(Mc5:forall a,YD lo(w2n tab-w2n lo)a ->memory x5 a=memory s1 a).
{ intros a C;unfold x5;cbn[set_var set_locals memory];rewrite(Mem4 a C);unfold x3;cbn[set_var set_locals memory];exact(Keep1 a C). }
assert(Ad5:memaddrs x5=memaddrs s1)by(unfold x5;cbn[set_var set_locals memaddrs];rewrite Adr4;unfold x3;cbn[set_var set_locals memaddrs];exact Dom1).
assert(Lna:FLOOKUP(locals x5)(strlit "nal")=Some(ValWord nalv))by(rewrite Lc5 by discriminate;exact Ln).
assert(L5a:FLOOKUP(locals x5)(strlit "aa")=Some(ValWord tab))by(rewrite Lc5 by discriminate;exact La).
  destruct(Yxr _ _ _ _ _ _ _ _ Q5 R5 eq_refl)as(x6&E6&R6&Q6).
unfold YejH in E6.
assert(Cm5:linked_companion x5 lo tab 20 3)by(apply(companion_frame x4);[reflexivity|exact Cm4]).
destruct(warm_loop_stateL(strlit "aa")(strlit "i")address_key YejG lo tab 20 24 3(w2n nalv+1)x5 Xi Base ltac:(left;left;reflexivity)eq_refl ltac:(lia)Lo88 Gap(proj2 warm_bodies_bytes)ltac:(change(dimword 64)with 18446744073709551616;lia))with(s:=x5)(t:=x6)(j:=0)as(L6a&Fr6&T6&Cm6&Eff6).
+intros s j w(Fl&_&_&_)I J Gd Nz.
assert(Ns:Ya s(strlit "nal")nalv)by(unfold Ya;rewrite Fl by discriminate;exact Lna).
assert(Ge:eval s YejG=Some(ValWord(if word_lt(n2w j)(nalv+n2w 1)%w then n2w 1 else n2w 0))).
{ apply YejL;[cbn[eval];exact I|exact(Ybj s(strlit "nal")nalv(n2w 1)Ns)]. }
rewrite Gd in Ge;injection Ge as Ge.
rewrite<-(n2w_w2n nalv)in Ge;rewrite word_add_n2w,YejJ in Ge by lia.
destruct(N.ltb_spec j(w2n nalv+1));[exact H|contradiction].
+intros s j(Fl&Fm&Fa&_)I J.
destruct(KA s j ltac:(intros y Ny;rewrite(Fl y Ny);exact(Lc5 y Ny))ltac:(intros a C;rewrite(Fm a C);exact(Mc5 a C))ltac:(rewrite Fa;exact Ad5)I J)as(kv' &Ek&K1&K2).
exists kv';split;[exact Ek|split;[lia|apply Y1X;[exact YejN|exact At|lia|lia]]].
+exact Mx5.
+exact L5a.
+lia.
+split;[intros;reflexivity|split;[intros;reflexivity|split;reflexivity]].
+exact T4.
+exact Cm5.
+apply YaS.
+exact E6.
+pose proof(YI _ _ _ _ E6 Mx5)as Mx6.
pose proof(YejM m h0 bo arr pl rows n bs cells lo tab x5 x6 H0 Im Sp88 Tlo Px5 Mx5 Bx5 Eff6 Mx6 ltac:(destruct T6 as(hq&_&Hq&_&Lq&_);exists hq;split;[exact Hq|exact Lq]))as Px6.
destruct Eff6 as(Keep6&Grow6&Dom6&Byte6&Code6&Keys6).
destruct Fr6 as(Loc6&Mem6&Adr6&_).
destruct(Yxr _ _ _ _ _ _ _ _ Q6 R6 eq_refl)as(x7&E7&R7&Q7);apply skip_run in E7;subst x7.
apply(L3 x6 T6 Cm6 Mx6 ltac:(rewrite Byte6;exact Bx5)Px6);[| |exact(eq_trans Adr6 Ad5)|exact Q7|exact R7].
*intros y Ny;rewrite(Loc6 y Ny);exact(Lc5 y Ny).
*intros a C;rewrite(Mem6 a C);exact(Mc5 a C).
Qed.
  Lemma truncate_row_mono {F}(s:state 64 F)hp hq r:YaT s hp r ->w2n hp<=w2n hq ->YaT s hq r.
Proof.
intros((Base&Width&Wide&Rep) &Shape)Le;split;[|exact Shape].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
exact(Ymt s s hp hq _ _ _(table_lanes r)_ Rep Le Width eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
Qed.
Lemma companion_grow {F}(s t:state 64 F)lo tab size lanes(hs B ht:word 64):linked_companion s lo tab size lanes ->Yn s hs ->w2n hs<=w2n B ->Yn t ht ->w2n hs<=w2n ht ->memaddrs t=memaddrs s ->be t=be s ->(forall c:word 64,88<=w2n c ->w2n c+8<=w2n B ->memory t c=memory s c) ->linked_companion t lo tab size lanes.
Proof.
intros(hp&r&H&A&Bt&L&T&Ap)Hs HB Ht Le Dom Byte Keep.
assert(E:hp=hs)by(unfold Yn in H,Hs;rewrite H in Hs;injection Hs as ->;reflexivity);subst hp.
exists ht,r;split;[exact Ht|split;[exact A|split;[exact Bt|split;[exact L|split;[|exact Ap]]]]].
apply(truncate_row_mono t hs ht r);[|exact Le].
apply(Yfc s t hs r T Dom Byte).
intros b len cell Seg(C1&C2).
destruct T as((Base&_&Wide&Rep) &_).
destruct(YcE s hs _ _ _ _ Rep Base Wide b len Seg)as(B88&_&Hi).
apply Keep;lia.
Qed.
  Theorem level3_table_keysL {F}(m:state 64 F)h0 bo arr pl rows n bs cells s3 tab site(root:prog 64)(st0:state 64 F){result:Prop}:mapped m ->Yn m h0 ->w2n h0<=w2n Yy ->YlW bo arr pl rows n bs cells m ->(exists c,cells c) -> (forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n YG<=w2n a) ->w2n h0<=w2n tab ->YQ9 s3 lo tab 20 24 ->linked_companion s3 lo tab 20 3 ->mapped s3 ->be s3=be m ->frozen bo arr pl rows n bs cells m h0 s3 -> (exists akv nk,FLOOKUP(locals s3)(strlit "al_keys")=Some(ValWord akv) /\FLOOKUP(locals s3)(strlit "nkeys")=Some(ValWord nk) /\ w2n nk<9223372036854775808/\88<=w2n akv/\w2n akv+52*w2n nk<=w2n tab) -> (forall s5 tab_ak,linked_companion s5 lo tab 20 3 ->linked_companion s5(n2w 88)tab_ak 52 7 ->YQ9 s5(n2w 88)tab_ak 52 56 ->YCT s5 lo tab 20 24 tab_ak ->w2n tab+88<=w2n tab_ak ->aligned 3 tab_ak=true -> (exists hp,Yn s5 hp/\aligned 3 hp=true/\w2n tab_ak+88<=w2n hp<=w2n Yy) ->mapped s5 ->be s5=be m ->frozen bo arr pl rows n bs cells m h0 s5 ->FLOOKUP(locals s5)(strlit "ak")=Some(ValWord tab_ak) -> (forall y,y<>strlit "i" ->y<>strlit "ak" ->FLOOKUP(locals s5)y=FLOOKUP(locals s3)y) -> (forall c,88<=w2n c ->w2n c+8<=w2n tab_ak ->memory s5 c=memory s3 c) ->memaddrs s5=memaddrs s3 ->reached root st0 YPF s5 ->caller_path Yol YcT site YPF s5 ->result) ->reached root st0 YejI s3 ->caller_path Yol YcT site YejI s3 ->result.
Proof.
intros Mm H0 Lh Im Cells Sp Tlo T3 CmA3 M3 B3 P3(akv&nk&Lak&Lnk&Nb&A88&Aend)L4 Q R.
pose proof(YejK m h0 bo arr pl rows n bs cells H0 Lh Im Cells Sp)as G80.
assert(Base:sourceBase<=w2n tab)by(change(w2n YG)with 2701132496 in G80;unfold sourceBase;lia).
pose proof T3 as(hk&a3&Hk&Alk&Limk&Ct3&_).
pose proof(Yh1 s3 hk tab 20 24 a3 Ct3 Base ltac:(lia)tab 88 ltac:(left;split;reflexivity))as(_&_&Tk).
assert(Basek:sourceBase<=w2n hk)by lia.
pose proof(YejR s3 lo tab 20 24 hk T3 Base ltac:(lia)Hk)as Ti3.
pose proof(YF8 bo arr pl rows n bs cells m h0 s3 M3 B3 P3)as Cs.
rewrite ak_node_shape in R,Q.
inversion R as[Mk|? ? ? ? ? ? Mk|? ? ? ? Mk|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path];subst;try(vm_compute in Mk;discriminate Mk).
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&Args&Look&_);cbn[YI6 extra.OPT_MMAP eval]in Args;injection Args as<-.
pose proof Look as Look';unfold lookup_code in Look';rewrite(proj1 M3),Fn in Look';destruct(_&&_)%bool in Look';[injection Look' as Body Loc Shape;subst|discriminate Look'].
lazymatch type of Ev with evaluate(_,?ent)=_=>destruct(Y6v ent mid hk 52 56 8 _ M3 Hk Basek Limk Alk ltac:(vm_compute;reflexivity)ltac:(unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)ltac:(unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Ev)as(-> &stop&Created)end.
assert(Af:YeeC(strlit "htab_new")=true)by(vm_compute;reflexivity).
destruct(YeeY s3 mid _ _ _ _ _ _ hk Af M3 Enter Ev Hk Limk)as(Grow&Low&Keys).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom&_&Byte&_).
pose proof(YI _ _ _ _ Ev(M3:mapped(set_locals _(dec_clock s3))))as Mmid.
assert(Pmid:frozen bo arr pl rows n bs cells m h0 mid).
{ apply YKz;apply(YeeW bo arr pl rows n bs cells m h0 Im H0 s3 mid hk Cs Hk);[exact Mmid|rewrite Byte;exact B3|exact Grow|exact Low|exact Keys]. }
pose proof Created as(Hs&Als& (Rg1&Rg2) &_).
assert(Timid:YCT mid lo tab 20 24 hk).
{ apply(YejS s3 mid lo tab 20 24 3 hk Ti3 Base ltac:(lia)ltac:(left;left;reflexivity)eq_refl Dom Byte).
- intros hs Hs';unfold Yn in Hs',Hk;rewrite Hk in Hs';injection Hs' as<-;exists stop;split;[exact Hs|split;[exact Als|lia]].
- intros c _ C;exact(Low c C). }
assert(Qc:reached root st0 YejP(set_var(strlit "ak")(ValWord hk)(set_locals(locals s3)mid)))by(eapply reached_child;[exact Q|eapply continuation_run;eassumption]).
set(s4:=set_var(strlit "ak")(ValWord hk)(set_locals(locals s3)mid))in*.
rewrite ak_cont_shape in Path,Qc.
  destruct(Yxr _ _ _ _ _ _ _ _ Qc Path eq_refl)as(x5&E5&R5&Q5).
destruct(Yc5 _ _ _ _ E5)as(v5&Ev5& ->);cbn[eval]in Ev5;injection Ev5 as<-.
set(x5:=set_var(strlit "i")(ValWord(n2w 0))s4)in*.
assert(Mx5:mapped x5)by exact Mmid.
assert(Bx5:be x5=be m)by(unfold x5,s4;cbn[set_var set_locals be];rewrite Byte;exact B3).
assert(Px5:frozen bo arr pl rows n bs cells m h0 x5)by(apply(frozen_same bo arr pl rows n bs cells m h0 mid x5);[reflexivity|exact Pmid]).
assert(Lk5:FLOOKUP(locals x5)(strlit "ak")=Some(ValWord hk)).
{ unfold x5;rewrite Yhx by discriminate;unfold s4;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]. }
assert(Lc5:forall y,y<>strlit "i" ->y<>strlit "ak" ->FLOOKUP(locals x5)y=FLOOKUP(locals s3)y).
{ intros y Ni Na;unfold x5;rewrite Yhx by(intros E;exact(Ni(eq_sym E)));unfold s4;rewrite Yhx by(intros E;exact(Na(eq_sym E)));reflexivity. }
assert(Ti5:YCT x5 lo tab 20 24 hk)by exact Timid.
assert(Ck5:Yzs x5 hk stop 52 56)by exact Created.
assert(Lakx:FLOOKUP(locals x5)(strlit "al_keys")=Some(ValWord akv))by(rewrite Lc5 by discriminate;exact Lak).
assert(Lnkx:FLOOKUP(locals x5)(strlit "nkeys")=Some(ValWord nk))by(rewrite Lc5 by discriminate;exact Lnk).
assert(W88:w2n(n2w 88:word 64)=88)by reflexivity.
  destruct(Yxr _ _ _ _ _ _ _ _ Q5 R5 eq_refl)as(x6&E6&R6&Q6).
unfold key_loop in E6.
destruct(warm_loop_stateL(strlit "ak")(strlit "i")key_entry YejQ(n2w 88)hk 52 56 7(w2n nk)x5 ltac:(discriminate)Basek ltac:(left;right;left;reflexivity)eq_refl ltac:(lia)ltac:(rewrite W88;lia)ltac:(rewrite W88;lia)key_body_bytes ltac:(change(dimword 64)with 18446744073709551616;lia))with(s:=x5)(t:=x6)(j:=0)as(Lk6&Fr6&T6&CmK6&Eff6).
- intros s j w(Fl&_&_&_)I J Gd Nz.
assert(Ns:eval s(Var Local(strlit "nkeys"))=Some(ValWord nk))by(cbn[eval];rewrite Fl by discriminate;exact Lnkx).
pose proof(YejL s(Var Local(strlit "i"))(Var Local(strlit "nkeys"))(n2w j)nk I Ns)as Ge.
change(eval s YejQ=Some(ValWord(if word_lt(n2w j)nk then n2w 1 else n2w 0)))in Ge.
rewrite Gd in Ge;injection Ge as Ge.
rewrite<-(n2w_w2n nk)in Ge;rewrite YejJ in Ge by lia.
destruct(N.ltb_spec j(w2n nk));[exact H|contradiction].
- intros s j(Fl&_&_&_)I J;exists(akv+n2w(j*52))%w.
assert(As:FLOOKUP(locals s)(strlit "al_keys")=Some(ValWord akv))by(rewrite Fl by discriminate;exact Lakx).
assert(W:w2n(akv+n2w(j*52))%w=w2n akv+j*52)by(rewrite Yq by(pose proof(w2n_lt tab);lia);reflexivity).
split;[cbn[key_entry eval extra.OPT_MMAP];rewrite As;unfold Ya in I;rewrite I;change(Some(ValWord(akv+(n2w j*n2w 52+n2w 0))%w)=Some(ValWord(akv+n2w(j*52))%w));rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity|].
split;[pose proof(w2n_lt tab);lia|apply Y1X;[exact YejN|exact Alk|rewrite W88;lia|lia]].
- exact Mx5.
- exact Lk5.
- lia.
- split;[intros;reflexivity|split;[intros;reflexivity|split;reflexivity]].
- exact(created_state x5(n2w 88)hk stop 52 56 Ck5 ltac:(rewrite W88;lia)).
- apply(companion_of_empty x5(n2w 88)hk 52 7 Basek ltac:(left;right;left;reflexivity)ltac:(lia)(created_state x5(n2w 88)hk stop 52 56 Ck5 ltac:(rewrite W88;lia))).
destruct Ck5 as(_&_&_&ks&ns&od&hf&_&_&Rt&_);exact Rt.
- apply YaS.
- exact E6.
- pose proof(YI _ _ _ _ E6 Mx5)as Mx6.
pose proof T6 as(h6&a6&H6&Al6&Lim6&Ct6&_).
pose proof(Yh1 x6 h6 hk 52 56 a6 Ct6 Basek ltac:(lia)hk 88 ltac:(left;split;reflexivity))as(_&_&Hk6).
assert(Sp88:forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n(n2w 88:word 64)<=w2n a)by(intros c a Hc Rd;rewrite W88;pose proof(Sp c a Hc Rd);change(w2n YG)with 2701132496 in*;lia).
pose proof(YejM m h0 bo arr pl rows n bs cells(n2w 88)hk x5 x6 H0 Im Sp88 ltac:(lia)Px5 Mx5 Bx5 Eff6 Mx6 ltac:(exists h6;split;[exact H6|exact Lim6]))as Px6.
destruct Eff6 as(Keep6& (g5&g6&G5&G6&Gle) &Dom6&Byte6&Code6&Keys6).
destruct Fr6 as(Loc6&Mem6&Adr6&_).
assert(Ti6:YCT x6 lo tab 20 24 hk).
{ apply(YejS x5 x6 lo tab 20 24 3 hk Ti5 Base ltac:(lia)ltac:(left;left;reflexivity)eq_refl Dom6 Byte6).
- intros hs Hs';unfold Yn in Hs',G5,G6,H6;rewrite G5 in Hs';injection Hs' as<-;rewrite G6 in H6;injection H6 as<-.
exists g6;split;[exact G6|split;[exact Al6|lia]].
- intros c C1 C2;apply Keep6;unfold YD;rewrite W88;lia. }
destruct(Yxr _ _ _ _ _ _ _ _ Q6 R6 eq_refl)as(x7&E7&R7&Q7);apply skip_run in E7;subst x7.
assert(MemA:forall c,88<=w2n c ->w2n c+8<=w2n hk ->memory x6 c=memory s3 c).
{ intros c C1 C2;rewrite(Mem6 c ltac:(unfold YD;rewrite W88;lia));unfold x5,s4;cbn[set_var set_locals memory];exact(Low c C2). }
assert(CmA6:linked_companion x6 lo tab 20 3).
{ apply(companion_grow s3 x6 lo tab 20 3 hk hk h6 CmA3 Hk(N.le_refl _)H6 ltac:(lia)); [rewrite Adr6;unfold x5,s4;cbn[set_var set_locals memaddrs];exact Dom|rewrite Byte6;unfold x5,s4;cbn[set_var set_locals be];exact Byte|exact MemA]. }
apply(L4 x6 hk CmA6 CmK6 T6 Ti6 ltac:(lia)Alk ltac:(exists h6;split;[exact H6|split;[exact Al6|lia]])Mx6 ltac:(rewrite Byte6;exact Bx5)Px6 Lk6); [| |rewrite Adr6;unfold x5,s4;cbn[set_var set_locals memaddrs];exact Dom|exact Q7|exact R7].
+intros y Ni Na;rewrite(Loc6 y Ni);exact(Lc5 y Ni Na).
+intros c C1 C2;rewrite(Mem6 c ltac:(unfold YD;rewrite W88;lia));unfold x5,s4;cbn[set_var set_locals memory];exact(Low c C2).
Qed.
  Lemma companion_keep_above {F}(s t:state 64 F)tab size lanes(hs ht:word 64):linked_companion s(n2w 88)tab size lanes ->Yn s hs ->Yn t ht ->w2n hs<=w2n ht ->memaddrs t=memaddrs s ->be t=be s -> (forall c:word 64,w2n tab<=w2n c ->w2n c+8<=w2n hs ->memory t c=memory s c) ->linked_companion t(n2w 88)tab size lanes.
Proof.
intros(hp&r&H&A&Bt&L&T&Ap)Hs Ht Le Dom Byte Keep.
assert(E:hp=hs)by(unfold Yn in H,Hs;rewrite H in Hs;injection Hs as ->;reflexivity);subst hp.
exists ht,r;split;[exact Ht|split;[exact A|split;[exact Bt|split;[exact L|split;[|exact Ap]]]]].
apply(truncate_row_mono t hs ht r);[|exact Le].
apply(Yfc s t hs r T Dom Byte).
intros b len cell Seg(C1&C2).
pose proof T as((Base&_&Wide&Rep) &_).
destruct(YcE s hs _ _ _ _ Rep Base Wide b len Seg)as(B88&L24&Hi).
pose proof(Ap(n2w 88)(w2n tab-w2n(n2w 88:word 64))b len(conj eq_refl eq_refl)Seg)as Sa.
unfold YU in Sa;change(w2n(n2w 88:word 64))with 88 in Sa.
pose proof Base as Bs;rewrite A in Bs;change(2701131776<=w2n tab)in Bs.
apply Keep;lia.
Qed.
  Lemma insert_call_linked {F}(u t:state 64 F)x key tab kv hp r(owns:word 64->N->Prop):mapped u ->evaluate(panLang.Call(Some(None,None))(strlit "htab_set")[Var Local x;key;panLang.Const(n2w 1)],u)=(None,t) ->FLOOKUP(locals u)x=Some(ValWord tab) ->eval u key=Some(ValWord kv) ->Yn u hp ->aligned 3 hp=true ->w2n hp<=w2n Yy ->YaT u hp r ->Yo r=tab ->Yau owns r -> (forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) -> (forall cell,YcI kv(Yaw r)cell ->exists b n,owns b n/\YD b n cell) ->w2n kv+Yaw r<=dimword 64 ->exists stop new,Yn t stop/\w2n hp<=w2n stop/\YaT t stop(Yd7 r new) /\Yau owns(Yd7 r new) /\ forall b n a,owns b n ->YD b n a ->memory t a=memory u a.
Proof.
intros Mu Run Lx Ek H Al Lim Tr At Ap Owns Cover Fit.
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&p&ls&rt&v&z&Args&L&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lx,Ek in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mu),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>set(e:=en)in Body end.
assert(Me:mapped e)by exact Mu.
assert(Ht:Ya e(strlit "t")(Yo r))by(rewrite At;unfold Ya,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hk:Ya e(strlit "key")kv)by(unfold Ya,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hv:Ya e(strlit "value")(n2w 1))by(unfold Ya,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Te:YaT e hp r)by(apply(YiZ u e hp r);[reflexivity|exact Tr]).
assert(He:Yn e hp)by exact H.
assert(G:Ydn e hp owns[r]).
{ split;[intros r0[<-|[]];exact(conj(proj1 Te)Ap)|intros r0 q[<-|[]][<-|[]]N;contradiction]. }
assert(Cv:forall cell,YcI kv(Yaw r)cell ->exists b n,Yop owns[]b n/\YD b n cell).
{ intros cell Q;destruct(Cover cell Q)as(b&n&O&C);exists b,n;split;[left;exact O|exact C]. }
destruct(Yemw e z hp owns r[]kv(n2w 1)v Te G(fun q I=>match I with end)Owns Cv Fit He Al Lim Me Ht Hk Hv Body)as(stop&new&Hz&Alz&Span&_&Tz&Gz&Keep).
exists stop,new;split;[exact Hz|split;[exact(proj1 Span)|split;[apply(YiZ z _ stop _);[reflexivity|exact Tz]|split]]].
- exact(proj2(proj1 Gz _(or_introl eq_refl))).
- intros b n a O C;exact(Keep b n a(or_introl O)C).
Qed.
  Theorem level4_reached_tablesL {F}(m:state 64 F)h0 bo arr pl rows n bs cells s5 tab tab_ak site mv:Yn m h0 ->w2n h0<=w2n Yy ->YlW bo arr pl rows n bs cells m ->(exists c,cells c) -> (forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n YG<=w2n a) ->w2n h0<=w2n tab ->aligned 3 tab=true ->aligned 3 tab_ak=true ->YCT s5(n2w 88)tab 20 24 tab_ak ->w2n tab+88<=w2n tab_ak ->linked_companion s5(n2w 88)tab 20 3 ->linked_companion s5(n2w 88)tab_ak 52 7 -> (exists hp,Yn s5 hp/\aligned 3 hp=true/\w2n tab_ak+88<=w2n hp<=w2n Yy) ->mapped s5 ->be s5=be m ->frozen bo arr pl rows n bs cells m h0 s5 ->FLOOKUP(locals s5)(strlit "aa")=Some(ValWord tab) ->FLOOKUP(locals s5)(strlit "ak")=Some(ValWord tab_ak) ->FLOOKUP(locals s5)(strlit "m")=Some(ValWord mv) ->w2n h0<=w2n mv ->w2n mv+176<=w2n tab -> (exists r,(forall u:state 64 F,FLOOKUP(locals u)(strlit "tx")=FLOOKUP(locals s5)(strlit "tx") ->memaddrs u=memaddrs s5 ->memory u=memory s5 ->eval u(YNz 152)=Some(ValWord r)) /\(r<>n2w 0 ->88<=w2n r/\w2n r+20<=w2n tab)) -> (forall u,reached YPF s5 YRs u ->memory u=memory s5 ->FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals s5)(strlit "sender") ->Yejo m h0 bo arr pl rows n bs cells u(clock site)) -> (exists st pad,Yb5 s5 st pad YG) ->caller_path Yol YcT site YPF s5 ->(YQ9 s5(n2w 88)tab_ak 52 56 -> (YbO site mv 152/\YbO site mv 160) /\Ya site(strlit "m")mv/\(YPl site mv h0 tab/\(eval s5(YNz 152)=Some(ValWord(n2w 0)) ->Yejt site mv h0)) /\(forall field,(field<=24 \/field=40 \/field=48) ->Yl site mv field=Yl s5 mv field) /\(forall recipient,eval s5(YNz 152)=Some(ValWord recipient) ->recipient<>n2w 0 ->Yl site mv 32=panSem.Word recipient)) /\frozen bo arr pl rows n bs cells m h0 site/\ forall x,w2n YG<=w2n x ->w2n x+8<=w2n h0 -> (forall u,reached YPF s5 YRs u ->memory u=memory s5 ->FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals s5)(strlit "sender") ->Yejp u(clock site)x) ->memory site x=memory s5 x.
Proof.
intros H0 Lh Im Cells Sp Tlo At Atk Ti5 Gk CmA5 CmK5(hp5&Hp5&Al5&Lo5&Hi5)M5 B5 P5 La5 Lk5 Lm5 Hm Mt(r&Er&Rr)GA(st&pad&Lay5)R.
pose proof(YejK m h0 bo arr pl rows n bs cells H0 Lh Im Cells Sp)as G80.
assert(Fh:w2n YG<=w2n h0)by lia.
assert(Base:sourceBase<=w2n tab)by(change(w2n YG)with 2701132496 in G80;unfold sourceBase;lia).
assert(W88:w2n(n2w 88:word 64)=88)by reflexivity.
pose proof(w2n_lt tab)as Tt.
rewrite empty_node_shape in R.
inversion R as[Mk|? ? ? ? ? ? Mk|? ? ? ? Mk|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path];subst;try(vm_compute in Mk;discriminate Mk).
destruct(YejW s5 mid _ _ _ _ _(proj1 M5)Enter Ev)as(p&nb&Hp&Av& -> &Mm6&Dm6&Bm6&Cm6&Gm6&Hn6&Room6&Lim6).
cbn[extra.OPT_MMAP eval]in Av;injection Av as Enb;subst nb.
unfold Yn in Hp,Hp5;rewrite Hp5 in Hp;injection Hp as<-.
set(s6:=set_var(strlit "empty")(ValWord hp5)(set_locals(locals s5)mid))in*.
set(H6:=Yac hp5(n2w 8))in*.
assert(M6:mapped s6)by(split;[exact(eq_trans Cm6(proj1 M5))|exact(eq_trans Dm6(proj2 M5))]).
assert(B6:be s6=be m)by(unfold s6;cbn[set_var set_locals be];rewrite Bm6;exact B5).
assert(Hs6:Yn s6 H6)by exact Hn6.
assert(Room:w2n hp5+8<=w2n H6)by(pose proof(Room6 Hi5);change(w2n(n2w 8:word 64))with 8 in*;lia).
assert(Mem6:memory s6=memory s5)by exact Mm6.
assert(D6:memaddrs s6=memaddrs s5)by exact Dm6.
assert(Lc6:forall y,y<>strlit "empty" ->FLOOKUP(locals s6)y=FLOOKUP(locals s5)y)by(intros y Ny;unfold s6;rewrite Yhx by(intros E;exact(Ny(eq_sym E)));reflexivity).
assert(P6:frozen bo arr pl rows n bs cells m h0 s6).
{ pose proof(YF8 bo arr pl rows n bs cells m h0 s5 M5 B5 P5)as C5.
apply YKz;apply(YeeW bo arr pl rows n bs cells m h0 Im H0 s5 s6 hp5 C5 Hp5 M6 B6).
- exists H6;split;[exact Hs6|pose proof C5 as(_&_& (q&Q&Ql&_) &_);unfold Yn in Q;rewrite Hp5 in Q;injection Q as<-;split;[lia|exact Lim6]].
- intros a _;rewrite Mem6;reflexivity.
- intros k In;exact(Gm6 k(Yejd k In)). }
assert(Ti6:YCT s6(n2w 88)tab 20 24 tab_ak).
{ apply(Yejk s5 s6 tab 20 24 3 tab_ak Ti5 Base ltac:(lia)ltac:(left;left;reflexivity)eq_refl D6 ltac:(rewrite B6;exact(eq_sym B5))).
- intros hs Hs';unfold Yn in Hs';rewrite Hp5 in Hs';injection Hs' as<-;exists H6;split;[exact Hs6|split;[exact(YmB _ _)|lia]].
- intros c _ _;rewrite Mem6;reflexivity. }
assert(La6:FLOOKUP(locals s6)(strlit "aa")=Some(ValWord tab))by(rewrite Lc6 by discriminate;exact La5).
assert(Lk6:FLOOKUP(locals s6)(strlit "ak")=Some(ValWord tab_ak))by(rewrite Lc6 by discriminate;exact Lk5).
assert(Lm6:FLOOKUP(locals s6)(strlit "m")=Some(ValWord mv))by(rewrite Lc6 by discriminate;exact Lm5).
assert(Le6:FLOOKUP(locals s6)(strlit "empty")=Some(ValWord hp5))by(unfold s6;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]).
assert(Er6:eval s6(YNz 152)=Some(ValWord r))by(apply Er;[rewrite Lc6 by discriminate;reflexivity|exact D6|exact Mem6]).
assert(Lay6:Yb5 s6 st pad YG).
{ destruct Lay5 as(Ks&Kp&Rest);split;[|split;[|exact Rest]].
- change(FLOOKUP(globals mid)(strlit "keccak_st")=Some(ValWord st));rewrite(Gm6(strlit "keccak_st")ltac:(discriminate));exact Ks.
- change(FLOOKUP(globals mid)(strlit "keccak_pad")=Some(ValWord pad));rewrite(Gm6(strlit "keccak_pad")ltac:(discriminate));exact Kp. }
rewrite empty_cont_shape in Path.
  destruct(path_seq _ _ _ _ _ _ Path eq_refl)as(s7&E7&R7).
rewrite if_piece_shape in E7;rewrite evaluate_eqn in E7;cbn[evaluate_body]in E7.
assert(Gd:eval s6 recipient_guard=Some(ValWord(if bool_decide(r=n2w 0)then n2w 1 else n2w 0)))by exact(Yejr s6(YNz 152)(panLang.Const(n2w 0))r(n2w 0)Er6 eq_refl).
rewrite Gd in E7.
assert(Post:(r=n2w 0 ->Yl s7 mv 104=panSem.Word(n2w 0)) /\(forall field,(field<=24 \/field=40 \/field=48) ->Yl s7 mv field=Yl s6 mv field) /\(forall x,w2n YG<=w2n x ->w2n x+8<=w2n h0 -> (forall u,reached YPF s5 YRs u ->memory u=memory s5 ->FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals s5)(strlit "sender") ->Yejp u(clock site)x) ->memory s7 x=memory s6 x) /\frozen bo arr pl rows n bs cells m h0 s7/\mapped s7/\be s7=be m/\ FLOOKUP(locals s7)(strlit "aa")=Some(ValWord tab) /\FLOOKUP(locals s7)(strlit "ak")=Some(ValWord tab_ak) /\ FLOOKUP(locals s7)(strlit "m")=Some(ValWord mv) /\memaddrs s7=memaddrs s6/\ (forall c:word 64,w2n tab<=w2n c ->w2n c+8<=w2n H6 ->memory s7 c=memory s6 c) /\ exists H7 kv,Yn s7 H7/\aligned 3 H7=true/\w2n H6<=w2n H7<=w2n Yy/\ memory s7(mv+n2w 32)%w=panSem.Word kv/\pred_set.IN(mv+n2w 32)%w(memaddrs s6) /\ (r=n2w 0 ->aligned 3 kv=true/\w2n H6<=w2n kv/\w2n kv+24<=w2n H7) /\(r<>n2w 0 ->kv=r) /\((88<=w2n kv/\w2n kv+20<=w2n tab) \/(w2n tab_ak<=w2n kv/\w2n kv+20<=w2n H7))).
{ destruct(bool_decide(r=n2w 0))eqn:Rz;cbn[negb]in E7.
- apply bool_decide_spec in Rz;subst r.
change(evaluate(YRs,s6)=(None,s7))in E7.
assert(A6:reached YPF s5 YejX s6).
{ rewrite empty_node_shape;unfold s6;eapply reached_child;[apply reached_root|eapply continuation_run;eassumption]. }
assert(Qif:reached YPF s5 YejY s6)by(eapply reached_child;[exact A6|rewrite empty_cont_shape;apply seq_left_run]).
assert(Qc:reached YPF s5 YRs s6).
{ eapply reached_child;[exact Qif|rewrite if_piece_shape;exact(branch_run _ _ _ _ _ Gd)]. }
pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ R7))as T7.
destruct(Yejq m s6 s7 h0 bo arr pl rows n bs cells mv tab hp5 H6 st pad(clock site)H0 Im Sp(GA s6 Qc Mem6(Lc6(strlit "sender")ltac:(discriminate)))T7 M6 B6 P6 Lm6 Le6 Hm Mt Fh Hs6 ltac:(exact(YmB _ _))Lim6 Lay6 E7)as(Code7&Field7&W7&P7&M7&B7&Lc7&D7&K7& (H7&ctv&Hh7&Ah7&Act&Lc&Rc&Li7&Mw) &Dw).
split;[intros;exact Code7|].
split;[intros field Small;apply Field7;lia|].
split;[intros x A Z GAword;exact(W7 x A Z(GAword s6 Qc Mem6(Lc6(strlit "sender")ltac:(discriminate))))|].
split;[exact P7|split;[exact M7|split;[exact B7|split;[rewrite Lc7 by discriminate;exact La6|split;[rewrite Lc7 by discriminate;exact Lk6|]]]]].
split;[rewrite Lc7 by discriminate;exact Lm6|split;[exact D7|split;[intros c C1 C2;apply K7;lia|]]].
exists H7,ctv;split;[exact Hh7|split;[exact Ah7|split;[lia|split;[exact Mw|split;[exact Dw|split;[intros _;split;[exact Act|lia]|split;[congruence|right;lia]]]]]]].
- assert(Rnz:r<>n2w 0)by(intros E;subst r;rewrite(proj2(bool_decide_spec _)eq_refl)in Rz;discriminate Rz).
change(evaluate(YejZ,s6)=(None,s7))in E7.
destruct(Yejl m s6 s7 h0 bo arr pl rows n bs cells mv tab r hp5 H0 Im M6 B6 P6 Lm6 Le6 Hm Mt Er6 E7)as(Field7&W7&P7&M7&B7&L7&G7&D7&K7&Mw&Dw).
split;[contradiction|].
split;[exact Field7|].
split;[intros x A Z _;apply W7;lia|].
split;[exact P7|split;[exact M7|split;[exact B7|split;[rewrite L7;exact La6|split;[rewrite L7;exact Lk6|]]]]].
split;[rewrite L7;exact Lm6|split;[exact D7|split;[intros c C1 _;exact(K7 c C1)|]]].
exists H6,r;split;[unfold Yn;rewrite G7;exact Hs6|split;[exact(YmB _ _)|split;[lia|split;[exact Mw|split;[exact Dw|split;[contradiction|split;[auto|left;exact(Rr Rnz)]]]]]]]. }
destruct Post as(Code7&Field7&W7&P7&M7&B7&La7&Lk7&Lm7&D7&K7&H7&kv&Hh7&Ah7& (Lo7&Hi7) &Mw7&Dw&IfCreate&IfCall&Cov).
assert(Ti7:YCT s7(n2w 88)tab 20 24 tab_ak).
{ apply(Yejk s6 s7 tab 20 24 3 tab_ak Ti6 Base ltac:(lia)ltac:(left;left;reflexivity)eq_refl D7 ltac:(rewrite B7;exact(eq_sym B6))).
- intros hs Hs';unfold Yn in Hs',Hs6;rewrite Hs6 in Hs';injection Hs' as<-;exists H7;split;[exact Hh7|split;[exact Ah7|lia]].
- intros c Lo Hi;apply K7;lia. }
  destruct(path_seq _ _ _ _ _ _ R7 eq_refl)as(x7&E8&R8);apply skip_run in E8;subst x7.
destruct(path_seq _ _ _ _ _ _ R8 eq_refl)as(s8&E9&R9).
destruct(Yeje s7 s8 136(panLang.Const(n2w 1))mv E9 Lm7 ltac:(intros v E;cbn[eval]in E;injection E as<-;eauto))as(w136&_&K8&_&_&L8&G8&D8&B8&C8).
assert(Ne136:forall c:word 64,(w2n c<w2n mv \/w2n mv+144<=w2n c \/(w2n mv<=w2n c/\w2n c+8<=w2n mv+136)) ->c<>(mv+n2w 136)%w)by(intros c Oc E;subst c;rewrite Yzc in Oc by lia;lia).
assert(M8:mapped s8)by(split;[rewrite C8;exact(proj1 M7)|rewrite D8;exact(proj2 M7)]).
assert(B8':be s8=be m)by(rewrite B8;exact B7).
assert(P8:frozen bo arr pl rows n bs cells m h0 s8).
{ pose proof(YF8 bo arr pl rows n bs cells m h0 s7 M7 B7 P7)as C7.
apply YKz;apply(YeeX bo arr pl rows n bs cells m h0 Im H0 s7 s8 C7 M8 B8' G8);intros a A;apply K8,Ne136;left;lia. }
assert(Ti8:YCT s8(n2w 88)tab 20 24 tab_ak).
{ apply(Yejk s7 s8 tab 20 24 3 tab_ak Ti7 Base ltac:(lia)ltac:(left;left;reflexivity)eq_refl D8 ltac:(rewrite B8;reflexivity)).
- intros hs Hs';exists hs;split;[unfold Yn in*;rewrite G8;exact Hs'|unfold Yn in Hs',Hh7;rewrite Hh7 in Hs';injection Hs' as<-;split;[exact Ah7|lia]].
- intros c C1 _;apply K8,Ne136;right;left;lia. }
assert(Mw8:memory s8(mv+n2w 32)%w=panSem.Word kv)by(rewrite K8;[exact Mw7|apply Ne136;right;right;rewrite Yzc by lia;lia]).
assert(Hh8:Yn s8 H7)by(unfold Yn;rewrite G8;exact Hh7).
assert(CmA8:linked_companion s8(n2w 88)tab 20 3).
{ apply(companion_keep_above s5 s8 tab 20 3 hp5 H7 CmA5 Hp5 Hh8 ltac:(lia));[rewrite D8,D7;exact D6|exact(eq_trans B8'(eq_sym B5))|].
intros c C1 C2;rewrite(K8 c(Ne136 c ltac:(right;left;lia))),(K7 c ltac:(lia)ltac:(lia)),Mem6;reflexivity. }
assert(CmK8:linked_companion s8(n2w 88)tab_ak 52 7).
{ apply(companion_keep_above s5 s8 tab_ak 52 7 hp5 H7 CmK5 Hp5 Hh8 ltac:(lia));[rewrite D8,D7;exact D6|exact(eq_trans B8'(eq_sym B5))|].
intros c C1 C2;rewrite(K8 c(Ne136 c ltac:(right;left;lia))),(K7 c ltac:(lia)ltac:(lia)),Mem6;reflexivity. }
  destruct(path_seq _ _ _ _ _ _ R9 eq_refl)as(s9&E10&R10).
pose proof Ti8 as(hq&a&Hq&Alq&Limq&Ctq&Outq&Endq).
unfold Yn in Hq,Hh8;rewrite Hh8 in Hq;injection Hq as<-.
pose proof(Yh1 s8 H7 tab 20 24 a Ctq Base ltac:(lia))as Segs.
assert(Tq:w2n tab+88<=w2n H7)by(pose proof(Segs tab 88 ltac:(left;split;reflexivity));lia).
set(owns:=fun(b:word 64)(len:N)=>(b=n2w 88/\len=w2n tab-88) \/(b=tab_ak/\len=w2n H7-w2n tab_ak)).
assert(Ek:eval s8(panLang.Load One(Op asm.Add[Var Local(strlit "m");panLang.Const(n2w 32)]))=Some(ValWord kv)).
{ apply(Yejc s8 _(mv+n2w 32)%w kv);[exact(Ybj s8(strlit "m")mv(n2w 32)ltac:(unfold Ya;rewrite L8;exact Lm7))|rewrite D8,D7;exact Dw|exact Mw8]. }
assert(State:exists hp a,Yn s8 hp/\aligned 3 hp=true/\w2n hp<=w2n Yy/\Y2z s8 hp tab 20 24 a/\ forall b len,owns b len ->YoY b len tab(array_keys a)(array_nodes a)(array_order a)(Yde a)24/\ 88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ exists H7,a;split;[exact Hh8|split;[exact Ah7|split;[exact Hi7|split;[exact Ctq|]]]].
intros b len[(-> & ->)|(-> & ->)].
- split;[rewrite W88 in Outq;exact Outq|rewrite W88;lia].
- split;[|lia].
unfold YoY,YU.
pose proof(Endq tab 88 ltac:(left;split;reflexivity))as E1;pose proof(Endq _ _ ltac:(right;left;split;reflexivity))as E2;pose proof(Endq _ _ ltac:(right;right;left;split;reflexivity))as E3;pose proof(Endq _ _ ltac:(right;right;right;split;reflexivity))as E4.
lia. }
assert(Cover:forall c,YcI kv 20 c ->exists b len,owns b len/\YD b len c).
{ intros c Q;destruct Cov as[(C1&C2)|(C1&C2)].
- exists(n2w 88),(w2n tab-88);split;[left;split;reflexivity|].
pose proof(Y1X(n2w 88)tab kv 20 YejN At ltac:(rewrite W88;lia)C2 c Q)as Qc;rewrite W88 in Qc;exact Qc.
- exists tab_ak,(w2n H7-w2n tab_ak);split;[right;split;reflexivity|].
exact(Y1X tab_ak H7 kv 20 Atk Ah7 C1 C2 c Q). }
assert(Fitk:w2n kv+20<=dimword 64).
{ pose proof Tt as Tt';change(dimword 64)with 18446744073709551616 in*;change(w2n Yy)with 2952790016 in Hi7;destruct Cov as[(_&C2)|(_&C2)];lia. }
destruct(YejU s8 s9(strlit "aa")(panLang.Load One(Op asm.Add[Var Local(strlit "m");panLang.Const(n2w 32)]))tab kv 20 24 3 owns M8 E10 ltac:(rewrite L8;exact La7)Ek Base ltac:(left;left;reflexivity)eq_refl Fitk State Cover)as((stop&anew&Stop&Contents&Apart) &Kept9& (hu9&ht9&Hu9&Ht9&At9&Lo9&Hi9) &L9&D9&B9&C9&Keys9).
unfold Yn in Hu9,Hh8;rewrite Hh8 in Hu9;injection Hu9 as<-.
destruct CmA8 as(ha&ra&Ha&Ara&Bra&Lra&Tra&Apa).
assert(Eh:ha=H7)by(unfold Yn in Ha;rewrite Hh8 in Ha;injection Ha as ->;reflexivity);subst ha.
pose proof Tra as((_&_&_&RepA) &_);rewrite Ara in RepA.
pose proof(Ye4i s8 H7 H7 tab _ _ _ _ _ _ RepA(YL9 s8 H7 tab 20 24 a Ctq))as Ea.
assert(ApO:Yau owns ra).
{ intros b len c k[(-> & ->)|(-> & ->)]Seg.
- pose proof(Apa(n2w 88)(w2n tab-w2n(n2w 88:word 64))c k(conj eq_refl eq_refl)Seg)as Sa.
unfold YU in*;rewrite W88 in*;lia.
- unfold YV in Seg;rewrite Ara,Ea in Seg;unfold table_stride in Seg;rewrite Lra in Seg.
pose proof(Endq c k Seg);unfold YU;lia. }
destruct(insert_call_linked s8 s9(strlit "aa")(panLang.Load One(Op asm.Add[Var Local(strlit "m");panLang.Const(n2w 32)]))tab kv H7 ra owns M8 E10 ltac:(rewrite L8;exact La7)Ek Hh8 Ah7 Hi7 Tra Ara ApO ltac:(intros b0 n0[(-> & ->)|(-> & ->)];rewrite ?W88;lia)ltac:(rewrite Bra;intros cell Q;destruct(Cover cell Q)as(b0&n0&O&C);exists b0,n0;exact(conj O C))ltac:(rewrite Bra;exact Fitk))as(stopA&newA&HA&LeA&TA&ApA&KeepA).
assert(CmA9:linked_companion s9(n2w 88)tab 20 3).
{ exists stopA,(Yd7 ra newA);split;[exact HA|split;[exact Ara|split;[exact Bra|split;[exact Lra|split;[exact TA|]]]]].
intros b0 n0 c k(-> & ->)Seg;rewrite W88.
exact(ApA(n2w 88)(w2n tab-88)c k(or_introl(conj eq_refl eq_refl))Seg). }
assert(CmK9:linked_companion s9(n2w 88)tab_ak 52 7).
{ apply(companion_keep_above s8 s9 tab_ak 52 7 H7 stopA CmK8 Hh8 HA LeA D9 B9).
intros c C1 C2;exact(Kept9 tab_ak(w2n H7-w2n tab_ak)c(or_intror(conj eq_refl eq_refl))ltac:(unfold YD;lia)). }
pose proof(YI _ _ _ _ E10 M8)as M9.
assert(B9':be s9=be m)by(rewrite B9;exact B8').
assert(P9:frozen bo arr pl rows n bs cells m h0 s9).
{ pose proof(YF8 bo arr pl rows n bs cells m h0 s8 M8 B8' P8)as Cq.
pose proof Cq as(_&_& (q&Q&Ql&_) &_);unfold Yn in Q;rewrite Hh8 in Q;injection Q as<-.
apply YKz;apply(YefM m h0 bo arr pl rows n bs cells s8 s9 Cq M9 B9').
- exists ht9;split;[exact Ht9|lia].
- intros c(cc&Hc&Rd);apply(Kept9(n2w 88)(w2n tab-88)c(or_introl(conj eq_refl eq_refl))).
unfold YD;rewrite W88;pose proof(Sp cc c Hc Rd);pose proof(YeeV bo arr pl rows n bs cells m h0 Im H0 cc c Hc Rd).
change(w2n YG)with 2701132496 in*;lia.
- exact Keys9. }
assert(Lm9:FLOOKUP(locals s9)(strlit "m")=Some(ValWord mv))by(rewrite L9,L8;exact Lm7).
  destruct(path_seq _ _ _ _ _ _ R10 eq_refl)as(x9&E11&R11);apply skip_run in E11;subst x9.
destruct(path_seq _ _ _ _ _ _ R11 eq_refl)as(s10&E12&R12).
destruct(Yeje s9 s10 152(Var Local(strlit "aa"))mv E12 Lm9 ltac:(intros v E;cbn[eval]in E;rewrite L9,L8,La7 in E;injection E as<-;eauto))as(w152&E152&K10&W152&A152&L10&G10&D10&B10&C10).
assert(M10:mapped s10)by(split;[rewrite C10;exact(proj1 M9)|rewrite D10;exact(proj2 M9)]).
assert(B10':be s10=be m)by(rewrite B10;exact B9').
assert(P10:frozen bo arr pl rows n bs cells m h0 s10).
{ pose proof(YF8 bo arr pl rows n bs cells m h0 s9 M9 B9' P9)as Cq.
apply YKz;apply(YeeX bo arr pl rows n bs cells m h0 Im H0 s9 s10 Cq M10 B10' G10).
intros c A;apply K10;intros E;subst c;rewrite Yzc in A by lia;lia. }
destruct(path_seq _ _ _ _ _ _ R12 eq_refl)as(s11&E13&R13).
destruct(Yeje s10 s11 160(Var Local(strlit "ak"))mv E13 ltac:(rewrite L10;exact Lm9)ltac:(intros v E;cbn[eval]in E;rewrite L10,L9,L8,Lk7 in E;injection E as<-;eauto))as(w160&E160&K11&W160&A160&L11&G11&D11&B11&C11).
assert(M11:mapped s11)by(split;[rewrite C11;exact(proj1 M10)|rewrite D11;exact(proj2 M10)]).
assert(B11':be s11=be m)by(rewrite B11;exact B10').
assert(P11:frozen bo arr pl rows n bs cells m h0 s11).
{ pose proof(YF8 bo arr pl rows n bs cells m h0 s10 M10 B10' P10)as Cq.
apply YKz;apply(YeeX bo arr pl rows n bs cells m h0 Im H0 s10 s11 Cq M11 B11' G11).
intros c A;apply K11;intros E;subst c;rewrite Yzc in A by lia;lia. }
pose proof(Yejs _ _ _ _ _ R13 invoke_tail_marked)as SiteEq;subst site.
assert(HA11:Yn s11 stopA)by(unfold Yn in*;rewrite G11,G10;exact HA).
assert(Far:forall c:word 64,w2n tab<=w2n c ->memory s11 c=memory s9 c).
{ intros c C;rewrite K11,K10;[reflexivity| |];intros E;subst c;rewrite Yzc in C by lia;lia. }
assert(CmA11:linked_companion s11(n2w 88)tab 20 3).
{ apply(companion_keep_above s9 s11 tab 20 3 stopA stopA CmA9 HA HA11(N.le_refl _));[rewrite D11,D10;reflexivity|rewrite B11,B10;reflexivity|].
intros c C1 _;exact(Far c C1). }
assert(CmK11:linked_companion s11(n2w 88)tab_ak 52 7).
{ apply(companion_keep_above s9 s11 tab_ak 52 7 stopA stopA CmK9 HA HA11(N.le_refl _));[rewrite D11,D10;reflexivity|rewrite B11,B10;reflexivity|].
intros c C1 _;apply Far;lia. }
assert(Links:YbO s11 mv 152/\YbO s11 mv 160).
{ split.
- destruct CmA11 as(h&r0&_&Ar0&_&_&Tr0&_);exists h,r0;split;[rewrite Ar0|exact Tr0].
unfold Yl;rewrite K11;[pose proof E152 as Q;cbn[eval]in Q;rewrite L9,L8,La7 in Q;injection Q as<-;exact W152|].
intros E;apply(f_equal w2n)in E;rewrite !Yzc in E by lia;lia.
- destruct CmK11 as(h&r0&_&Ar0&_&_&Tr0&_);exists h,r0;split;[rewrite Ar0|exact Tr0].
unfold Yl;pose proof E160 as Q;cbn[eval]in Q;rewrite L10,L9,L8,Lk7 in Q;injection Q as<-;exact W160. }
split.
{ intros Tk5;split;[exact Links|];split;[unfold Ya;rewrite L11,L10;exact Lm9|].
split.
2:{ split.
2:{ intros recipient Eval Nz;pose proof(Er s5 eq_refl eq_refl eq_refl)as Read.
rewrite Read in Eval;injection Eval as<-;rewrite<-(IfCall Nz).
unfold Yl;rewrite K11,K10 by(intros E;apply(f_equal(@w2n 64))in E;rewrite !Yzc in E by lia;lia).
rewrite(Kept9(n2w 88)(w2n tab-88)(mv+n2w 32)%w(or_introl(conj eq_refl eq_refl)))by(unfold YD;rewrite W88,Yzc by lia;change(w2n YG)with 2701132496 in Fh;lia).
exact Mw8. }
intros field Small;unfold Yl in*;assert(Off:w2n(mv+n2w field)%w=w2n mv+field)by(apply Yzc;lia).
rewrite K11,K10 by(intros E;apply(f_equal(@w2n 64))in E;rewrite !Yzc in E by lia;lia).
rewrite(Kept9(n2w 88)(w2n tab-88)(mv+n2w field)%w(or_introl(conj eq_refl eq_refl)))by(unfold YD;rewrite W88;change(w2n YG)with 2701132496 in Fh;lia).
rewrite K8 by(apply Ne136;right;right;lia);rewrite(Field7 field Small),Mem6;reflexivity. }
pose proof(eq_trans(eq_sym Stop)Ht9)as Eq;injection Eq as<-.
assert(H11:Yn s11 stop)by(unfold Yn;rewrite G11,G10;exact Stop).
assert(Bak:sourceBase<=w2n tab_ak)by lia.
pose proof(YejR s5(n2w 88)tab_ak 52 56 hp5 Tk5 Bak ltac:(lia)Hp5)as Tk.
assert(Tk11:YCT s11(n2w 88)tab_ak 52 56 hp5).
{ apply(Yejk s5 s11 tab_ak 52 56 7 hp5 Tk Bak ltac:(lia)ltac:(left;right;left;reflexivity)eq_refl).
- rewrite D11,D10,D9,D8,D7;exact D6.
- rewrite B11';exact(eq_sym B5).
- intros h H;pose proof(eq_trans(eq_sym H)Hp5)as E;injection E as<-;exists stop;split;[exact H11|split;[exact At9|lia]].
- intros x X Y;rewrite K11,K10 by(intros E;subst x;rewrite Yzc in X by lia;lia).
rewrite(Kept9 tab_ak(w2n H7-w2n tab_ak)x(or_intror(conj eq_refl eq_refl)))by(unfold YD;lia).
rewrite(K8 x(Ne136 x ltac:(right;left;lia))),(K7 x ltac:(lia)ltac:(lia)),Mem6;reflexivity. }
destruct Tk11 as(hk&knew&Hk&_&_&Ck&_&KEnd).
pose proof(eq_trans(eq_sym Hk)H11)as Eq;injection Eq as<-.
set(aa:=Build_table_instance tab 20 3 anew).
set(ak:=Build_table_instance tab_ak 52 7 knew).
assert(Ar:YaB s9 hk aa).
{ split;[exact Base|split;[left;left;reflexivity|split;[change(8<=24);lia|exact Contents]]]. }
assert(A11:YaB s11 hk aa).
{ split;[exact Base|split;[left;left;reflexivity|split;[exact(proj1(proj2(proj2 Ar)))|]]].
apply(Ygu s9 s11 hk hk tab 20 24 3 anew Contents(N.le_refl _) (or_introl(or_introl eq_refl))eq_refl).
- rewrite D11,D10;reflexivity.
- rewrite B11,B10;reflexivity.
- intros b len x Seg[X Y];pose proof(proj1(Ydw s9 hk aa b len Ar Seg))as Begin.
change(w2n tab<=w2n b)in Begin;rewrite K11,K10 by(intros E;subst x;rewrite Yzc in X by lia;lia);reflexivity. }
assert(K11r:YaB s11 hk ak).
{ split;[exact Bak|split;[left;right;left;reflexivity|split;[change(8<=56);lia|exact Ck]]]. }
assert(S152:Yan s11 mv 152 tab).
{ split;[rewrite D11,D10;exact A152|];unfold Yl;rewrite K11.
- cbn[eval]in E152;rewrite L9,L8,La7 in E152;injection E152 as<-;exact W152.
- intros E;apply(f_equal w2n)in E;rewrite !Yzc in E by lia;lia. }
assert(S160:Yan s11 mv 160 tab_ak).
{ split;[rewrite D11;exact A160|];cbn[eval]in E160;rewrite L10,L9,L8,Lk7 in E160;injection E160 as<-;exact W160. }
destruct(Yej5 s11 hk mv tab tab_ak H7 aa ak eq_refl eq_refl Gk eq_refl eq_refl eq_refl eq_refl S152 S160 A11 K11r ltac:(apply(proj2(YfV _ _));intros b l I;exact(Apart b l(or_intror I)))ltac:(intros b l Sg;pose proof(KEnd b l Sg);lia))as(Rows&Both&Unique&Floor).
split.
2:{ intros Rzero;pose proof(Er s5 eq_refl eq_refl eq_refl)as Er5;rewrite Rzero in Er5;injection Er5 as EqR.
destruct(IfCreate ltac:(congruence))as(AlKey&KeyLow&KeyEnd).
split.
{ unfold Yl;rewrite K11,K10 by(intros E;apply(f_equal(@w2n 64))in E;rewrite !Yzc in E by lia;lia).
rewrite(Kept9(n2w 88)(w2n tab-88)(mv+n2w 104)%w(or_introl(conj eq_refl eq_refl)))by(unfold YD;rewrite W88,Yzc by lia;change(w2n YG)with 2701132496 in Fh;lia).
rewrite K8 by(apply Ne136;right;right;rewrite Yzc by lia;lia).
apply Code7;congruence. }
exists kv,hp5,H7,hk,[aa;ak].
split.
- unfold Yl;rewrite K11,K10 by(intros E;apply(f_equal(@w2n 64))in E;rewrite !Yzc in E by lia;lia).
rewrite(Kept9(n2w 88)(w2n tab-88)(mv+n2w 32)%w(or_introl(conj eq_refl eq_refl)))by(unfold YD;rewrite W88,Yzc by lia;change(w2n YG)with 2701132496 in Fh;lia).
exact Mw8.
- split;[exact H11|split;[exact AlKey|split;[lia|split;[lia|split;[lia|split;[lia|split]]]]]].
+split;[exact Fitk|intros x Q;exists hp5,(w2n H7-w2n hp5);split;[auto|]].
exact(Y1X hp5 H7 kv 20 Al5 Ah7 ltac:(lia)ltac:(lia)x Q).
+split;[exact Rows|intros q[<-|[<-|[]]];split;[exact A11| |exact K11r|]].
*intros b len Seg.
assert(Away:YU tab_ak(w2n H7-w2n tab_ak)b len).
{ apply(proj2(YfV owns aa)Apart tab_ak _ b len(or_intror(conj eq_refl eq_refl))Seg). }
unfold YU in*;lia.
*intros b len Seg;pose proof(KEnd b len Seg);unfold YU;lia. }
exists hk,[aa;ak];split;[exact H11|split;[exact At9|split;[exact Hi9|split;[exact Hm|split;[exact Mt|split;[lia|]]]]]].
exact(conj Rows(conj Both(conj Unique Floor))). }
split;[exact P11|].
intros x A Z Lookup;rewrite K11,K10 by(intros E;subst x;rewrite Yzc in Z by lia;lia).
rewrite(Kept9(n2w 88)(w2n tab-88)x(or_introl(conj eq_refl eq_refl)))by(unfold YD;rewrite W88;change(w2n YG)with 2701132496 in A;lia).
rewrite(K8 x(Ne136 x ltac:(left;lia))),(W7 x A Z Lookup),Mem6;reflexivity.
Qed.
  Theorem warming_from_framed_msg_tablesL {F}(a:state 64 F)mv bo arr pl rows n bs cells site(watch:word 64->Prop): (forall x,watch x ->w2n YG<=w2n x/\w2n x+8<=w2n mv) ->mapped a ->Yn a mv ->w2n mv<=w2n Yy ->YlW bo arr pl rows n bs cells a ->(exists c,cells c) -> (forall c x,cells c ->catalog_read_word a mv bs pl rows n bo arr c x ->w2n YG<=w2n x) -> (exists st pad,Yb5 a st pad YG) -> (exists kv,FLOOKUP(locals a)(strlit "sender")=Some(ValWord kv) /\88<=w2n kv/\w2n kv+20<=w2n mv) -> (exists akv nk,FLOOKUP(locals a)(strlit "al_keys")=Some(ValWord akv) /\FLOOKUP(locals a)(strlit "nkeys")=Some(ValWord nk) /\ w2n nk<9223372036854775808/\88<=w2n akv/\w2n akv+52*w2n nk<=w2n mv) -> (forall sn s1 tab,reached YkG a Yvg sn ->child_run Yvg sn YNE s1 ->Yn sn tab -> (exists base,FLOOKUP(globals s1)YFI=Some(ValWord base) /\w2n lo<=w2n base/\w2n base+360<=w2n tab) /\ (exists nalv,FLOOKUP(locals s1)(strlit "nal")=Some(ValWord nalv) /\w2n nalv+1<9223372036854775808/\ forall(s:state 64 F)j,(forall y,y<>strlit "i" ->FLOOKUP(locals s)y=FLOOKUP(locals s1)y) -> (forall x,YD lo(w2n tab-w2n lo)x ->memory s x=memory s1 x) ->memaddrs s=memaddrs s1 ->Ya s(strlit "i")(n2w j) ->j<w2n nalv+1 ->exists kv,eval s address_key=Some(ValWord kv) /\w2n lo<=w2n kv/\w2n kv+20<=w2n tab) /\ (exists r,(forall u:state 64 F,FLOOKUP(locals u)(strlit "tx")=FLOOKUP(locals s1)(strlit "tx") ->memaddrs u=memaddrs s1 -> (forall x,88<=w2n x ->w2n x+8<=w2n tab ->memory u x=memory s1 x) ->eval u(YNz 152)=Some(ValWord r)) /\ (r<>n2w 0 ->88<=w2n r/\w2n r+20<=w2n tab))) -> (forall u,reached YkG a YRs u ->FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals a)(strlit "sender") -> (forall x,88<=w2n x ->w2n x+8<=w2n mv ->memory u x=memory a x) ->Yejo a mv bo arr pl rows n bs cells u(clock site) /\forall x,watch x ->Yejp u(clock site)x) ->caller_path Yol YcT site YkG a ->(exists first,(YbO site mv 152/\YbO site mv 160) /\Ya site(strlit "m")mv/\YPl site mv mv first/\ (forall valid,(forall sn s1 tab,reached YkG a Yvg sn ->child_run Yvg sn YNE s1 ->Yn sn tab ->Yejz s1 mv valid) ->Yek0 site mv valid) /\Yek1 a site mv/\Yek2 a site mv) /\frozen bo arr pl rows n bs cells a mv site/\forall x,watch x ->memory site x=memory a x.
Proof.
intros Bounds Ma Ha Lh Ia Cells Sp(st&pad&Lay)(kv&Lsa&Ks1&Ks2)(akv&nk&Laka&Lnka&Nb&A88&Aend)Keys GA R.
pose proof(YejK a mv bo arr pl rows n bs cells Ha Lh Ia Cells Sp)as G80.
assert(Pa:frozen bo arr pl rows n bs cells a mv a).
{ apply YKz;split;[exact Ma|split;[reflexivity|split;[exists mv;split;[exact Ha|split;[lia|exact Lh]]|split]]];intros;reflexivity. }
assert(Q0:reached YkG a(DecCall(strlit "m")One(strlit "msg_new")[]Y3I)a)by(rewrite<-msg_node_shape;apply reached_root).
rewrite msg_node_shape in R.
inversion R as[Mk|? ? ? ? ? ? Mk|? ? ? ? Mk|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path];subst;try(vm_compute in Mk;discriminate Mk).
assert(Qm:reached YkG a Y3I(set_var(strlit "m")v(set_locals(locals a)mid)))by(eapply reached_child;[exact Q0|eapply continuation_run;[eassumption|exact Ev|first[eassumption|reflexivity]..]]).
assert(Af:YeeC(strlit "msg_new")=true)by(vm_compute;reflexivity).
destruct(YeeY a mid _ _ _ _ _ _ mv Af Ma Enter Ev Ha Lh)as(Grow&Low&Keys0).
assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Look&_).
pose proof Ev as Ev';rewrite(Yal _ _ _ _ _ _ _ _ _(proj1 Ma)Fn Look)in Ev'.
destruct(msg_new_heap(set_locals ls(dec_clock a))mid v mv(proj1 Ma)Ha Ev')as(Hmid& ->).
destruct(evaluate_invariants _ _ _ _ Ev)as(Dmid&_&Bmid&_).
pose proof(YI _ _ _ _ Ev(Ma:mapped(set_locals _(dec_clock a))))as Mmid.
assert(Ttab:w2n mv+176<=w2n(Yac mv(n2w 176))).
{ pose proof(Yejv mv(n2w 176)ltac:(change(w2n(n2w 176:word 64))with 176;change(w2n Yy)with 2952790016 in Lh;change(dimword 64)with 18446744073709551616;lia))as Hg.
change(w2n(n2w 176:word 64))with 176 in Hg;exact Hg. }
set(tab:=Yac mv(n2w 176))in*.
pose proof(YF8 bo arr pl rows n bs cells a mv a Ma eq_refl Pa)as Ca.
assert(Pmid:frozen bo arr pl rows n bs cells a mv mid).
{ apply YKz;apply(YeeW bo arr pl rows n bs cells a mv Ia Ha a mid mv Ca Ha Mmid ltac:(rewrite Bmid;reflexivity)Grow Low Keys0). }
set(sm:=set_var(strlit "m")(ValWord mv)(set_locals(locals a)mid))in*.
assert(Msm:mapped sm)by exact Mmid.
assert(Bsm:be sm=be a)by(unfold sm;cbn[set_var set_locals be];exact Bmid).
assert(Psm:frozen bo arr pl rows n bs cells a mv sm)by(apply(frozen_frame bo arr pl rows n bs cells a mv mid);[reflexivity|exact Pmid]).
assert(Lmm:FLOOKUP(locals sm)(strlit "m")=Some(ValWord mv))by(unfold sm;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]).
rewrite msg_cont_shape in Path,Qm.
destruct(Yejx Yejw Yvg YkG a sm site mv Path Qm Msm Lmm ltac:(intros o e In;pose proof msg_store_offsets as O;rewrite List.forallb_forall in O;specialize(O _ In);cbn[fst]in O;apply N.ltb_lt in O;change(w2n Yy)with 2952790016 in Lh;change(dimword 64)with 18446744073709551616;lia))as(sn&Psn&Qsn&Ksn&Lsn&Gsn&Dsn&Bsn&Csn).
assert(Msn:mapped sn)by(split;[rewrite Csn;exact(proj1 Msm)|rewrite Dsn;exact(proj2 Msm)]).
assert(Bsn':be sn=be a)by(rewrite Bsn;exact Bsm).
assert(Pfsn:frozen bo arr pl rows n bs cells a mv sn).
{ pose proof(YF8 bo arr pl rows n bs cells a mv sm Msm Bsm Psm)as Cq.
apply YKz;apply(YeeX bo arr pl rows n bs cells a mv Ia Ha sm sn Cq Msn Bsn' Gsn Ksn). }
assert(Hsn:Yn sn tab)by(unfold Yn;rewrite Gsn;exact Hmid).
pose proof(YF8 bo arr pl rows n bs cells a mv sn Msn Bsn' Pfsn)as(_&_& (q&Q&Ql&Qh) &_).
unfold Yn in Q,Hsn;rewrite Hsn in Q;injection Q as<-.
destruct(Yejy a sn mv bo arr pl rows n bs cells site Ha Ia Msn Bsn' Pfsn ltac:(intros hp Hp;unfold Yn in Hp;rewrite Hsn in Hp;injection Hp as<-;exact(YmB _ _))ltac:(intros hp Hp;unfold Yn in Hp;rewrite Hsn in Hp;injection Hp as<-;change(w2n YG)with 2701132496 in G80;unfold sourceBase;lia)Psn)as(s1&tab' &stop&P1&Cr1&La1&Created&Tab1&Pf1&M1&B1&Lc1&Low1).
unfold Yn in Tab1;rewrite Hsn in Tab1;injection Tab1 as<-.
destruct(Keys sn s1 tab Qsn Cr1 Hsn)as(KP&KA& (r&Er&Rr)).
assert(La_s1:forall y,y<>strlit "aa" ->y<>strlit "m" ->FLOOKUP(locals s1)y=FLOOKUP(locals a)y).
{ intros y Na Nm;rewrite Lc1 by exact Na;rewrite Lsn;unfold sm;rewrite Yhx by(intros E;exact(Nm(eq_sym E)));reflexivity. }
assert(KS:exists kv',FLOOKUP(locals s1)(strlit "sender")=Some(ValWord kv') /\w2n lo<=w2n kv' /\w2n kv'+20<=w2n tab)by(exists kv;split;[rewrite La_s1 by discriminate;exact Lsa|split;[change(w2n lo)with 88;exact Ks1|lia]]).
assert(Lak:FLOOKUP(locals s1)(strlit "al_keys")=Some(ValWord akv))by(rewrite La_s1 by discriminate;exact Laka).
assert(Lnk:FLOOKUP(locals s1)(strlit "nkeys")=Some(ValWord nk))by(rewrite La_s1 by discriminate;exact Lnka).
assert(Q1:reached YkG a YNE s1)by exact(reached_child _ _ _ _ _ _ Qsn Cr1).
assert(Lm1:FLOOKUP(locals s1)(strlit "m")=Some(ValWord mv))by(rewrite Lc1 by discriminate;rewrite Lsn;exact Lmm).
apply(level2_walkL a mv bo arr pl rows n bs cells s1 tab stop site YkG a Ma Ha Lh Ia Cells Sp La1 Created ltac:(lia) (YmB _ _)M1 B1 Pf1 KS KP KA);[|exact Q1|exact P1].
intros s3 T3 CmA3 M3 B3 P3 Lc3 Mc3 Ad3 Q3 R3.
apply(level3_table_keysL a mv bo arr pl rows n bs cells s3 tab site YkG a Ma Ha Lh Ia Cells Sp ltac:(lia)T3 CmA3 M3 B3 P3);[| |exact Q3|exact R3].
- exists akv,nk;split;[rewrite Lc3 by discriminate;exact Lak|split;[rewrite Lc3 by discriminate;exact Lnk|split;[exact Nb|split;[exact A88|lia]]]].
- intros s5 tab_ak CmA5 CmK5 Tk5 Ti5 Gk Atk Hp5 M5 B5 P5 Lk5 Lc5 Mc5 Ad5 Q5 R5.
assert(La5:FLOOKUP(locals s5)(strlit "aa")=Some(ValWord tab))by(rewrite Lc5 by discriminate;rewrite Lc3 by discriminate;exact La1).
assert(Lm5:FLOOKUP(locals s5)(strlit "m")=Some(ValWord mv))by(rewrite Lc5 by discriminate;rewrite Lc3 by discriminate;exact Lm1).
assert(Origin:forall u,reached YPF s5 YRs u ->memory u=memory s5 ->FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals s5)(strlit "sender") ->Yejo a mv bo arr pl rows n bs cells u(clock site) /\forall x,watch x ->Yejp u(clock site)x).
{ intros u Rcre Mem Send;apply(GA u(reached_trans _ _ _ _ _ _ Q5 Rcre)).
- rewrite Send,Lc5 by discriminate;rewrite Lc3 by discriminate;apply La_s1;discriminate.
- intros x X1 X2;rewrite Mem,(Mc5 x X1 ltac:(lia)),(Mc3 x ltac:(unfold YD;change(w2n lo)with 88;lia)), (Low1 x ltac:(lia)),(Ksn x ltac:(lia));exact(Low x X2). }
enough(Result:(YQ9 s5(n2w 88)tab_ak 52 56 ->(YbO site mv 152/\YbO site mv 160) /\Ya site(strlit "m")mv/\(YPl site mv mv tab/\(eval s5(YNz 152)=Some(ValWord(n2w 0)) ->Yejt site mv mv)) /\(forall field,(field<=24 \/field=40 \/field=48) ->Yl site mv field=Yl s5 mv field) /\(forall recipient,eval s5(YNz 152)=Some(ValWord recipient) ->recipient<>n2w 0 ->Yl site mv 32=panSem.Word recipient)) /\frozen bo arr pl rows n bs cells a mv site/\forall x,w2n YG<=w2n x ->w2n x+8<=w2n mv -> (forall u,reached YPF s5 YRs u ->memory u=memory s5 ->FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals s5)(strlit "sender") ->Yejp u(clock site)x) ->memory site x=memory s5 x).
{ destruct Result as(Tables&Fr&Kept);destruct(Tables Tk5)as(Links&Bind& (Pair&CreatedKey) &Field&Dest).
assert(Header:Yek1 a site mv).
{ intros field value Size Init;rewrite(Field field Size);unfold Yl.
assert(Off:w2n(mv+n2w field)%w=w2n mv+field)by(apply Yzc;pose proof(w2n_lt tab);lia).
change(w2n YG)with 2701132496 in G80.
rewrite(Mc5(mv+n2w field)%w ltac:(lia)ltac:(lia)),(Mc3(mv+n2w field)%w ltac:(unfold YD;change(w2n lo)with 88;lia));exact(Init sn s1 tab Qsn Cr1 Hsn). }
assert(Older:Yek2 a site mv).
{ intros x Floor Below Lookup;rewrite(Kept x Floor Below).
- change(w2n YG)with 2701132496 in Floor.
rewrite(Mc5 x ltac:(lia)ltac:(lia)),(Mc3 x ltac:(unfold YD;change(w2n lo)with 88;lia)), (Low1 x ltac:(lia)),(Ksn x ltac:(lia));exact(Low x Below).
- intros u AtU Mem Send;apply(Lookup u(reached_trans _ _ _ _ _ _ Q5 AtU)).
+rewrite Send,Lc5 by discriminate;rewrite Lc3 by discriminate;apply La_s1;discriminate.
+intros y Y1 Y2;rewrite Mem,(Mc5 y Y1 ltac:(lia)),(Mc3 y ltac:(unfold YD;change(w2n lo)with 88;lia)), (Low1 y ltac:(lia)),(Ksn y ltac:(lia));exact(Low y Y2). }
split;[|split;[exact Fr|]].
- exists tab;split;[exact Links|split;[exact Bind|split;[exact Pair|split;[|exact(conj Header Older)]]]];intros valid Seed.
destruct(Seed sn s1 tab Qsn Cr1 Hsn)as(key&Target&Read&Safe);exists key;split.
2:{ split;[|exact Safe].
assert(Read5:eval s5(YNz 152)=Some(ValWord key)).
{ pose proof(Er s1 eq_refl eq_refl(fun x _ _=>eq_refl))as E1.
rewrite Read in E1;injection E1 as<-.
apply Er;[rewrite Lc5,Lc3 by discriminate;reflexivity|rewrite Ad5;exact Ad3|].
intros x Lo Hi;rewrite(Mc5 x Lo ltac:(lia));apply Mc3;unfold YD;change(w2n lo)with 88;lia. }
split;[exact(Dest key Read5)|intros ->;exact(CreatedKey Read5)]. }
rewrite(Field 24 ltac:(lia));unfold Yl in*.
assert(Off:w2n(mv+n2w 24)%w=w2n mv+24)by(apply Yzc;pose proof(w2n_lt tab);lia).
change(w2n YG)with 2701132496 in G80.
rewrite(Mc5(mv+n2w 24)%w ltac:(lia)ltac:(lia)),(Mc3(mv+n2w 24)%w ltac:(unfold YD;change(w2n lo)with 88;lia));exact Target.
- intros x W;destruct(Bounds x W)as(Floor&Below).
exact(Older x Floor Below(fun u AtU Send Keep=>proj2(GA u AtU Send Keep)x W)). }
apply(level4_reached_tablesL a mv bo arr pl rows n bs cells s5 tab tab_ak site mv Ha Lh Ia Cells Sp ltac:(lia)(YmB _ _)Atk Ti5 Gk CmA5 CmK5 Hp5 M5 B5 P5 La5 Lk5 Lm5 ltac:(lia)Ttab);[|intros u Rcre Mem Send;exact(proj1(Origin u Rcre Mem Send))| |exact R5].
+exists r;split;[|exact Rr].
intros u Tu Du Mu;apply Er.
*rewrite Tu;rewrite Lc5 by discriminate;rewrite Lc3 by discriminate;reflexivity.
*rewrite Du,Ad5;exact Ad3.
*intros x X1 X2;rewrite Mu,(Mc5 x X1 ltac:(lia));apply Mc3;unfold YD;change(w2n lo)with 88;lia.
+destruct Lay as(Ks&Kp&Rest).
pose proof sponge_keys_kept as K;cbn[map forallb]in K;repeat rewrite Bool.andb_true_iff in K.
destruct K as((Cs&_) & (Cp&_) &_).
pose proof msg_sponge_keys as Km;cbn[map forallb]in Km;repeat rewrite Bool.andb_true_iff in Km.
destruct Km as(Bs&Bp&_).
destruct(Yaf _ _ Cs YkG a YPF s5(proj1 Ma)Bs Q5)as(_&Gs).
destruct(Yaf _ _ Cp YkG a YPF s5(proj1 Ma)Bp Q5)as(_&Gp).
exists st,pad;split;[rewrite Gs;exact Ks|split;[rewrite Gp;exact Kp|exact Rest]].
Qed.
End QbLL.
Module QbLM.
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
Import Qe2 Qat Qbi QbO Qa0 QeX Qc2 Qnr Qau QfS Qae QaJ QaT Qa9 QT QJ QZ QaQ Qb5 Qbh QiN QdO Qbm QbE Qdq QeH Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ QT Qaa QiN QbO Qab QJ QaJ Qau Qae.
Open Scope N_scope.
Import Qbh Qbi Qbm QbE Qdq Qa0 Qa9 Qmu QlO QiL QCf Qk3.
Definition YfpV(bs tx:word 64)(old fresh:list table_instance)index b len:= (b=bs/\len=80) \/(b=tx/\len=72) \/exists r,(r=index \/List.In r(old++fresh)) /\YV r b len.
Theorem YfpW {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes(extra ending:word 64 -> (word 64->N->Prop) -> (word 64->Prop) ->YAR ->Prop):YXx s bs pl rows n bo arr tx log buf cell dir floor packet bytes extra ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) -> (forall hp parts records zones old fresh index,Yn s hp ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo index)) ->YaB s hp index ->YvK parts records zones index ->Yau(YPu bs tx(old++fresh))index ->List.Forall2(YaU s bs)(block_rows++[YaL])old ->YcW s hp dir parts records zones ->YU5 parts records zones bs tx buf cell ->List.Forall2(YaU s tx)tx_rows fresh ->Ydn s hp(YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)(old++fresh) -> (forall r,List.In r(old++fresh) ->YvK parts records zones r) ->extra hp parts records zones ->exists top more rs zs,w2n hp<=w2n top/\ YpJ hp parts records zones more rs zs/\ YcW t top dir more rs zs/\ (forall base len a,YfpV bs tx old fresh index base len ->YD base len a ->memory t a=memory s a) /\ ending top more rs zs) ->YXx t bs pl rows n bo arr tx log buf cell dir floor packet bytes ending.
Proof.
intros(hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Reads&IX)Dom Byte Global Advance.
destruct(Advance hp parts records zones old fresh index H Name Ready Safe Apart B Dir Regions T Group Sep Reads)as(top&more&rs&zs&Grow&Step&End&Keep&Next).
assert(Below:forall b len,YcP parts records zones b len ->w2n b+len<=w2n hp).
{ intros b len((q&cap&Known&Lower&Upper) &_);pose proof(proj1(proj2(proj2(proj2 Dir)))q cap Known);lia. }
assert(Protect:forall b len,YcP parts records zones b len ->YcP more rs zs b len).
{ intros b len R;exact(Y1i hp _ _ _ _ _ _ _ _ R(Below b len R)Step). }
assert(Move:forall r,YaB s hp r ->(r=index \/List.In r(old++fresh)) ->YaB t top r).
{ intros r(Base&W&Wide&Live)S;split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg Inside;exact(Keep b len a(or_intror(or_intror(ex_intro _ r(conj S Seg))))Inside). }
pose proof Regions as(Bs&Tx&Cell&Buf&Key).
pose proof(Below _ _ Bs)as BsEnd;pose proof(Below _ _ Tx)as TxEnd.
exists top,more,rs,zs,old,fresh,index;split;[exact(proj1 End)|split;[exact End|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>Keep bs 80 a(or_introl(conj eq_refl eq_refl))))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>Keep tx 72 a(or_intror(or_introl(conj eq_refl eq_refl)))))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*eapply YlZ;[exact Group|exact Grow|exact Dom|exact Byte|].
intros r b len a I Seg;exact(Keep b len a(or_intror(or_intror(ex_intro _ r(conj(or_intror I)Seg))))).
*split.
-- intros r I Case;apply(Move r);[apply(Strong r I)|now right].
destruct Case as[Old|(i&Off&Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yl in*;rewrite<-Slot;symmetry;apply(Keep tx 72 _(or_intror(or_introl(conj eq_refl eq_refl)))).
unfold YD;assert(i+8<=72)by(cbn in Off;lia).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
-- split;[intros r I b len Seg;apply Protect;exact(Sep r I b len Seg)|].
split;[now rewrite Global|split;[exact Width|split;[exact Start|split;[exact(Move index Ready(or_introl eq_refl))|split;[exact Apart|split;[exact Scratch|]]]]]].
split;[intros b len Seg;apply Protect;exact(Safe b len Seg)|].
split;[exact(YeA1 hp dir _ _ _ _ _ _ floor Floor Bound Step)|split;[lia|]].
exact(conj(conj(Protect _ _ Bs)(conj(Protect _ _ Tx)(conj(Protect _ _ Cell)(conj(Protect _ _ Buf)(Protect _ _ Key)))))(conj Next IX)).
Qed.
End QbLM.
Module QbLN.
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
Import QDG Qat Qa9 Qau Qae Qa0 Qdq QbE QaT Qbm QZ QQ QJ Qab QU QT QpZ.
Open Scope N_scope.
Import Qkv QdO QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QaR QaJ QaD QKz Qax3 QcH Qek.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Q0I.
Theorem YfpX {F}(s t:state 64 F)bs tx msg fence first dst key value ret(owns:word 64->N->Prop):owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->mapped s ->Y7 s bs tx msg fence first owns ->Yl s msg 152=Word dst -> (forall h target,Yn s h ->Ybl s h target ->Yo target=dst ->YaB s h target) ->Ycg 20 owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->Y7 t bs tx msg fence first owns/\ forall b len a,owns b len ->YD b len a ->memory t a=memory s a.
Proof.
intros BsOwn TxOwn FenceOwn M(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Slot Strong(Fit&Query)ArgD Key Val Run.
set(spec:=Build_record_table 152 20 24 4).
assert(Member:List.In spec message_access_rows)by(left;reflexivity).
destruct(Ybv s msg _ _ spec Warm Member)as(pre&target&post&WarmEq& ((_&Dptr) &Dw&_)).
change(Yl s msg 152=Word(Yo target))in Dptr;change(Yaw target=20)in Dw.
rewrite Slot in Dptr;injection Dptr as Di.
set(front:=(old++fresh)++pre).
assert(Eq:(old++fresh)++warm=front++target::post)by(unfold front;rewrite WarmEq;repeat rewrite<-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
pose proof(Strong hp target Ptr(proj1(proj1 Gr target ltac:(apply in_elt))) (eq_sym Di))as Ready0.
assert(Q:forall x,YcI key(Yaw target)x ->exists b len,Yop owns(front++post)b len/\YD b len x).
{ rewrite Dw;intros x W;destruct(Query x W)as(b&len&O&Cell);exists b,len;exact(conj(or_introl O)Cell). }
destruct(YeGp s t hp owns front target post key value ret M ltac:(congruence)Key Val ND Bounds Q ltac:(congruence)Ptr A Max Ready0 Gr Run)as(top&arrays&P&Al&Span&Origin&Ready&Group&Keep).
assert(W:forall b len a,owns b len ->YD b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
split;[|exact W].
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YEl s t ret M Run)as Gl.
exists top,old,fresh,(pre++Yd7 target arrays::post).
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsOwn|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxOwn|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(YYc t msg _ pre target post arrays);rewrite<-WarmEq.
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L U];apply(W fence(w2n first-w2n fence)x);[exact FenceOwn|unfold YD;lia]]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*replace((old++fresh)++(pre++Yd7 target arrays::post))with(front++Yd7 target arrays::post)by(unfold front;repeat rewrite<-app_assoc;reflexivity).
split;[exact Group|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.
End QbLN.
Module QbLO.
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
Import QDG Qat Qa9 Qau Qa0 Qbi Qdq QbE QaT Qbm QZ QQ QJ Qab QU Qad QT QpZ.
Open Scope N_scope.
Import Qkv Qmu QiL QdO QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QaJ QaD QJq QlO QeX Qe2 QKz Q0I Qb4T.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QcH Q8w Qw6 Qek QeX Qb4T.
Theorem YfpY {F}(s t:state 64 F)hp dir parts records zones msg warm dst key value ret owns:YcW s hp dir parts records zones ->aligned 3 hp ->w2n hp<=w2n Yy ->List.Forall2(YaU s msg)message_access_rows warm ->Ydn s hp owns warm ->List.NoDup(map Yo warm) ->YC0 s hp parts records zones msg ->owns msg 176 -> (forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->Yl s msg 152=Word dst -> (forall row,List.In row warm ->Yo row=dst ->YaB s hp row) ->Ycg 20 owns key ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->exists top later,let more:=YxX parts hp top in w2n hp<=w2n top/\YpJ hp parts records zones more records zones/\YcW t top dir more records zones/\ YC0 t top more records zones msg/\List.Forall2(YaU t msg)message_access_rows later/\ Ydn t top owns later/\forall b len a,owns b len ->YD b len a ->memory t a=memory s a.
Proof.
intros Dir A Max Bind Gr Unique Heat Msg Bounds Slot Strong(Fit&Query)M T K V Run.
pose proof(YeZQ s hp parts records zones msg Heat warm Bind(fun r I=>proj1(proj1 Gr r I)))as Sep.
inversion Bind as[|spec item tail rest Fields Rest];subst.
destruct Fields as((_&S) &Bytes&_);change(Yl s msg 152=Word(Yo item))in S;change(Yaw item=20)in Bytes;rewrite Slot in S;injection S as Addr.
assert(Ne:forall r,List.In r rest ->Yo item<>Yo r).
{ cbn[map]in Unique;apply List.NoDup_cons_iff in Unique as[NoDup RestUnique];intros r I E;apply NoDup;rewrite E;apply in_map;exact I. }
assert(Q:forall x,YcI key(Yaw item)x ->exists b len,Yop owns rest b len/\YD b len x).
{ rewrite Bytes;intros x W;destruct(Query x W)as(b&len&O&Cell);exists b,len;exact(conj(or_introl O)Cell). }
destruct(Yepi s t hp owns item rest key value dir parts records zones ret M ltac:(congruence)K V Q ltac:(congruence)Ne Bounds Dir A Max(Strong item(or_introl eq_refl)(eq_sym Addr))Gr Sep Run)as(top&arrays&Ptr&Al&Span&Final&Growth&New&Group&SepNew&ReadCells&Keep).
assert(WordFrame:forall b len a,owns b len ->YD b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(B:List.Forall2(YaU t msg)message_access_rows(Yd7 item arrays::rest)).
{ apply(YYc t msg _[]item rest arrays).
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(Bounds _ _ Msg);pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>WordFrame msg 176 a Msg))|exact Bind].
intros row[<-|[<-|[]]];vm_compute;discriminate. }
exists top,(Yd7 item arrays::rest);cbv zeta.
split;[lia|split;[exact Growth|split;[exact Final|split;[|exact(conj B(conj Group WordFrame))]]]].
split;[exact(Y1i hp _ _ _ _ _ _ _ _(proj1 Heat) (proj2(proj2(Bounds _ _ Msg)))Growth)|].
exists(Yd7 item arrays::rest);split;[exact B|intros r I;exact(conj(proj1(proj1 Group r I))(SepNew r I))].
Qed.
End QbLO.
Module QbLP.
Import list.
Import pan_commonProps.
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
Import QDG Qat Qa9 Qau Qae Qa0 Qbi Qdq QaT Qbm QJ Qab QT QpZ.
Open Scope N_scope.
Import Qkv QdO Qb5 QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QaR QaJ QaD QJq QlO QqA Qe2 QKz Q0I.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Q8w Qek Qht Qbh QaQ.
Definition YfpZ(owns:word 64->N->Prop)msg old fresh index b n:=owns b n \/(b=msg/\n=176) \/YV index b n \/exists r,List.In r(old++fresh) /\YV r b n.
Theorem Yfpa {F}(s:state 64 F)hp bs tx msg fence first old fresh index owns:Y7 s bs tx msg fence first owns ->Yn s hp ->owns fence(w2n first-w2n fence) ->YbA s msg ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo index)) ->YaB s hp index ->List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh -> (forall r,List.In r(old++fresh) ->Ybl s hp r) ->let extended:=YfpZ owns msg old fresh index in(forall b n,extended b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) /\ exists warm,List.Forall2(YaU s msg)message_access_rows warm/\ List.NoDup(map Yo warm) /\Ydn s hp extended warm.
Proof.
intros(h&os&fs&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Hp Fence IX Name Ready B T Checked extended.
unfold Yn in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as<-.
assert(OS:old=os).
{ apply(Yif s hp hp bs _ _ _ B Block);intros r I; [apply Checked;apply in_or_app;auto|apply(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(Yif s hp hp tx _ _ _ T Tx);intros r I; [apply Checked;apply in_or_app;auto|apply(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs;rewrite map_app in ND.
pose proof(Bounds _ _ Fence)as(F0&F1&F2).
split.
- intros b len[O|[(-> & ->)|[Ix|(q&Q&Seg)]]].
+exact(Bounds b len O).
+lia.
+destruct Ready as(Base&Width&Wide&Live);exact(Yh1 _ _ _ _ _ _ Live Base Wide b len Ix).
+destruct(Checked q Q)as(Base&Width&Wide&Live);exact(YcE _ _ _ _ _ _ Live Base Wide b len Seg).
- exists warm;split;[exact Warm|split;[exact(NoDup_app_remove_l _ _ ND)|]].
assert(Inside:forall q,List.In q warm ->List.In q((old++fresh)++warm))by(intros;apply in_or_app;auto).
split;[|intros r q I J Ne;exact(proj2 Gr r q(Inside r I)(Inside q J)Ne)].
intros r I;destruct(proj1 Gr r(Inside r I))as(Rdy&Away).
split;[exact Rdy|intros b len p bytes[O|[(-> & ->)|[Ix|(q&Q&Seg)]]]Part].
+exact(Away b len p bytes O Part).
+pose proof(Away fence(w2n first-w2n fence)p bytes Fence Part);unfold YU in*;lia.
+exact(proj2(IX hp index Hp Name Ready b len Ix)warm r p bytes Warm I Rdy Part).
+assert(Ne:Yo r<>Yo q).
{ intro E;apply(NoDup_app_disj(map Yo(old++fresh))(map Yo warm)ND(Yo q)); [apply in_map;exact Q|rewrite<-E;apply in_map;exact I]. }
apply(proj2 Gr r q(Inside r I)(in_or_app _ _ _(or_introl Q))Ne b len p bytes Seg Part).
Qed.
End QbLP.
Module QbLQ.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qat QhP Qek QoC QmI Qa9 Qau QQ QJ Qab QU Qad Qae QT.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QaJ Q2U QBC Qb54 QcU QpN.
  Theorem Yfpb {F}(s t:state 64 F)hp owns pre dst post key value rv:mapped s ->Ya s(strlit "t")(Yo dst) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->List.NoDup(map Yo(pre++dst::post)) -> (forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->YpU(Yo dst)hp(array_keys(table_arrays_at dst))(array_nodes(table_arrays_at dst))(array_order(table_arrays_at dst)) (Yde(table_arrays_at dst))(table_stride dst)key(Yaw dst) ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YaT s hp dst ->Ydn s hp owns(pre++dst::post) ->evaluate(setter,s)=(Some(panSem.Return rv),t) ->exists top arrays,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\ (Yd7 dst arrays=dst \/w2n hp<=w2n(array_keys arrays)) /\ YaT t top(Yd7 dst arrays) /\Ydn t top owns(pre++Yd7 dst arrays::post) /\ forall b len x,Yop owns(pre++post)b len ->YD b len x ->memory t x=memory s x.
Proof.
intros M T K V ND Bounds Rq H Al Max Row G Run.
assert(Ne:forall q,List.In q(pre++post) ->Yo dst<>Yo q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yo pre)(map Yo post)(Yo dst)ND);rewrite<-map_app,E;apply in_map;exact I. }
pose proof(YDc s hp owns _(dst::pre++post) (fun r=>proj2(middle_members pre post dst r))G)as Group.
destruct(Yes9 s t hp owns dst(pre++post)key value rv Row Group Ne Bounds Rq H Al Max M T K V Run)as(top&arrays&P&A&Span&Origin&New&Rows&Frame).
exists top,arrays;refine(conj P(conj A(conj Span(conj Origin(conj New(conj _ Frame)))))).
exact(YDc t top owns _ _(fun r=>proj1(middle_members pre post(Yd7 dst arrays)r))Rows).
Qed.
End QbLQ.
Module QbLR.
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
Import QDG Qat Qa9 Qau Qa0 Qbi Qdq QbE QaT Qbm QZ QQ QJ Qab QU Qad QT QpZ.
Open Scope N_scope.
Import Qkv Qmu QiL QdO QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QaJ QaD QJq QlO QeX Qe2 QKz Q0I.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Q8w Qw6 Qek QeX.
Import words alignment.
Import Qawo Qat Qa9 Qau QeB Qmu QdO QiL QEf QGd QQ QT QJ QU Qad Q2U QaJ QcU.
Import Parameters.
Import Qat QaJ Qpl Qa9 Qau QJ QZ Qad Qab QQ QT QU QaQ Qb54 QcU QpN.
  Theorem Yfpc {F}(s t:state 64 F)hp dir parts records zones msg warm dst key value ret owns:YcW s hp dir parts records zones ->aligned 3 hp ->w2n hp<=w2n Yy ->List.Forall2(YaU s msg)message_access_rows warm ->Ydn s hp owns warm ->List.NoDup(map Yo warm) ->YC0 s hp parts records zones msg ->owns msg 176 -> (forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->Yl s msg 152=Word dst -> (forall row,List.In row warm ->Yo row=dst ->YaT s hp row/\ YpU(Yo row)hp(array_keys(table_arrays_at row))(array_nodes(table_arrays_at row))(array_order(table_arrays_at row)) (Yde(table_arrays_at row))(table_stride row)key(Yaw row)) ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->exists top later,let more:=YxX parts hp top in w2n hp<=w2n top/\YpJ hp parts records zones more records zones/\YcW t top dir more records zones/\ YC0 t top more records zones msg/\List.Forall2(YaU t msg)message_access_rows later/\ Ydn t top owns later/\(forall b len a,owns b len ->YD b len a ->memory t a=memory s a) /\ (forall b len a,YeW s hp dir parts records zones b len ->YD b len a ->memory t a=memory s a) /\ (exists item arrays rest,warm=item::rest/\later=Yd7 item arrays::rest/\Yo item=dst/\ (Yd7 item arrays=item \/w2n hp<=w2n(array_keys arrays))).
Proof.
intros Dir A Max Bind Gr Unique Heat Msg Bounds Slot Strong M T K V Run.
pose proof(YeZQ s hp parts records zones msg Heat warm Bind(fun r I=>proj1(proj1 Gr r I)))as Sep.
inversion Bind as[|spec item tail rest Fields Rest];subst.
destruct Fields as((_&S) &Bytes&_);change(Yl s msg 152=Word(Yo item))in S;change(Yaw item=20)in Bytes;rewrite Slot in S;injection S as Addr.
assert(Ne:forall r,List.In r rest ->Yo item<>Yo r).
{ cbn[map]in Unique;apply List.NoDup_cons_iff in Unique as[NoDup RestUnique];intros r I E;apply NoDup;rewrite E;apply in_map;exact I. }
destruct(Strong item(or_introl eq_refl)(eq_sym Addr))as(TrI&Rq).
destruct(YesA s t hp owns item rest key value dir parts records zones ret M ltac:(congruence)K V Rq Ne Bounds Dir A Max TrI Gr Sep Run)as(top&arrays&Ptr&Al&Span&Origin&Final&Growth&New&Group&SepNew&ReadCells&Keep).
assert(WordFrame:forall b len a,owns b len ->YD b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
assert(B:List.Forall2(YaU t msg)message_access_rows(Yd7 item arrays::rest)).
{ apply(YYc t msg _[]item rest arrays).
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(Bounds _ _ Msg);pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>WordFrame msg 176 a Msg))|exact Bind].
intros row[<-|[<-|[]]];vm_compute;discriminate. }
exists top,(Yd7 item arrays::rest);cbv zeta.
split;[lia|split;[exact Growth|split;[exact Final|split;[|exact(conj B(conj Group(conj WordFrame(conj ReadCells(ex_intro _ item(ex_intro _ arrays(ex_intro _ rest(conj eq_refl(conj eq_refl(conj(eq_sym Addr)Origin))))))))))]]]].
split;[exact(Y1i hp _ _ _ _ _ _ _ _(proj1 Heat) (proj2(proj2(Bounds _ _ Msg)))Growth)|].
exists(Yd7 item arrays::rest);split;[exact B|intros r I;exact(conj(proj1(proj1 Group r I))(SepNew r I))].
Qed.
End QbLR.
Module QbLS.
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
Import QDG Qat Qa9 Qau Qae Qa0 Qdq QbE QaT Qbm QZ QQ QJ Qab QU QT QpZ.
Open Scope N_scope.
Import Qkv QdO QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QaR QaJ QaD QKz Qax3 Qek.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Q0I QbLQ QcU QpN.
  Theorem Yfpd {F}(s t:state 64 F)bs tx msg fence first dst key value ret(owns:word 64->N->Prop):owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->mapped s ->Y7 s bs tx msg fence first owns ->Yl s msg 152=Word dst -> (forall h target,Yn s h ->Ybl s h target ->Yo target=dst ->YaT s h target/\ YpU(Yo target)h(array_keys(table_arrays_at target))(array_nodes(table_arrays_at target))(array_order(table_arrays_at target)) (Yde(table_arrays_at target))(table_stride target)key(Yaw target)) ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->Y7 t bs tx msg fence first owns/\ (forall b len a,owns b len ->YD b len a ->memory t a=memory s a) /\ (exists hp top target arrays,Yn s hp/\Ybl s hp target/\Yn t top/\Yo target=dst/\ YaT t top(Yd7 target arrays) /\(Yd7 target arrays=target \/w2n hp<=w2n(array_keys arrays))).
Proof.
intros BsOwn TxOwn FenceOwn M(hp&old&fresh&warm&Ptr&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Slot Strong ArgD Key Val Run.
set(spec:=Build_record_table 152 20 24 4).
assert(Member:List.In spec message_access_rows)by(left;reflexivity).
destruct(Ybv s msg _ _ spec Warm Member)as(pre&target&post&WarmEq& ((_&Dptr) &Dw&_)).
change(Yl s msg 152=Word(Yo target))in Dptr;change(Yaw target=20)in Dw.
rewrite Slot in Dptr;injection Dptr as Di.
set(front:=(old++fresh)++pre).
assert(Eq:(old++fresh)++warm=front++target::post)by(unfold front;rewrite WarmEq;repeat rewrite<-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as RdT.
destruct(Strong hp target Ptr RdT(eq_sym Di))as(Row0&Rq).
destruct(Yfpb s t hp owns front target post key value ret M ltac:(congruence)Key Val ND Bounds Rq Ptr A Max Row0 Gr Run)as(top&arrays&P&Al&Span&Origin&Ready&Group&Keep).
assert(W:forall b len a,owns b len ->YD b len a ->memory t a=memory s a)by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
split;[|split;[exact W|exists hp,top,target,arrays;exact(conj Ptr(conj RdT(conj P(conj(eq_sym Di)(conj Ready Origin)))))]].
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YEl s t ret M Run)as Gl.
exists top,old,fresh,(pre++Yd7 target arrays::post).
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsOwn|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxOwn|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(YYc t msg _ pre target post arrays);rewrite<-WarmEq.
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L U];apply(W fence(w2n first-w2n fence)x);[exact FenceOwn|unfold YD;lia]]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*replace((old++fresh)++(pre++Yd7 target arrays::post))with(front++Yd7 target arrays::post)by(unfold front;repeat rewrite<-app_assoc;reflexivity).
split;[exact Group|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.
End QbLS.
Module QbLT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QKD QRD Qat Qa9 Qau Qmv QU QaB Qad Qae QQs QZ QQ QJ QcU Q8O QN QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QN QT Qae Qad QQ Qaj Qab QJ QcU Qat Qau Qr8 QaB Qjy QZ QU Qaa Qfu.
Import alignment.
Import Qaa.
Import words.
Import QN QT QJ QaM Qdc QU ProtectedGlobal.
Import Parameters.
Import Qaj QQ QaX Qae Qad.
Import SourceSemantics.
Import QaT QZ QU Qaj QhI QaB QbY Qab Qat QfS Qa9 Qbv QcU QaD QaJ Qae Qaa Qbh Qau Qap Qb2 QRD Qg7.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QN QU QaQ QsR Qap.
Import Qaa QZ QeG QaH FrameIterationWork QJ Qab QaD.
Import Qby QQ ProtectedGlobal Qae Qad.
Import Qaj Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf QaB Qdc QLM QhA Qef QgV Qow QiB QaJ QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import Qbv QLq QMj QfS Qas QLA QFD QdO QEC Qau QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QaZ QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB Qr8.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae QZ Qef.
Import Classical.
Import QJ QU Qad QbX Qkm Qe0 Qqb.
Import Qqf QD2 QpM QME QN Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import SiteTracker.
Import Qab QQ QaB.
Import QiN QTA Qaj QaQ QaT QjJ QCJ QRY Qat Qae Qwr.
Import Qau QaJ Qby Qbh QaD QZ Qaa Qg7 Qfu QcU Qb2 Qbv Qap.
Import ffi.
Import QaD QCB QZ QT QU Qb1K Qb1M Qb1Z Qaa Qdc QaM QQ QaZ QJ QN Qae Qh5 Qad Qmv QcU QaJ Qat Qab Qa9 Qau Qg7 QbLK Qb07 Q7E QbLL Qfu Qbh.
Import QRD QDU Q0I Qb5.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Theorem Yfpe {F}(s t:state 64 F)child r hp a ret:mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yl s child 168=Word(Yo r) ->Ya s(strlit "addr")a ->YaT s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Yaw r<=24 ->aligned 3 a ->w2n a+24<=w2n hp ->Yau(fun b len=>b=a/\len=24)r ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) -> (forall cell,w2n Yy<=w2n cell ->memory t cell=memory s cell) /\ (forall key,List.In key[strlit "bs";strlit "ts";Yag false] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key).
Proof.
intros M Ev Slot Ha Tr H Al Lim Bytes Aa Ka Ap Run.
destruct warm_address_facts as(Bd&Tset).
rewrite Bd in Run.
pose proof(fun Hf=>YaG _ _ s t ret Hf Run)as RS;destruct(RS eq_refl)as(u&Call&Rt).
destruct(call_none _ _ s u Call)as(b&ls&rt&v&z&En&Body&Eu).
destruct(YdG s(strlit "htab_set")_ b ls rt _ _ _ 0%nat(strlit "t") (panLang.Load One(Op asm.Add[Var Global(strlit "ev");panLang.Const(n2w 168)]))(proj1 M)En Tset eq_refl eq_refl)as(tab& -> &Etab&Ht).
destruct(YdG s(strlit "htab_set")_ _ ls rt _ _ _ 1%nat(strlit "key")(Var Local(strlit "addr"))(proj1 M)En Tset eq_refl eq_refl)as(kw&_&Ek&Hk).
destruct(YdG s(strlit "htab_set")_ _ ls rt _ _ _ 2%nat(strlit "value")(panLang.Const(n2w 1))(proj1 M)En Tset eq_refl eq_refl)as(vw&_&_&Hv).
cbn[eval lookup_kvar]in Ek;unfold Ya in Ha;rewrite Ha in Ek;injection Ek as<-.
assert(Etr:tab=Yo r).
{ pose proof(Yecr s _ child 168 tab Ev Etab)as Sl;rewrite Slot in Sl;injection Sl as E0;exact(eq_sym E0). }
subst tab.
set(e2:=set_locals ls(dec_clock s))in*.
assert(Me2:mapped e2)by exact M.
assert(Tr2:YaT e2 hp r)by exact(Yh6 s e2 hp r eq_refl eq_refl eq_refl Tr).
assert(H2:Yn e2 hp)by exact H.
pose proof(YgH(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(panLang.Const(n2w 0)))eq_refl u t _ ltac:(rewrite Eu;exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)(proj1 M)))Rt)as Dt.
destruct(evaluate_invariants _ _ _ _ Body)as(Dz&_&Bz&_).
destruct(evaluate_invariants _ _ _ _ Rt)as(Dt' &_&Bt' &_).
assert(Mt:memory t=memory z)by(pose proof(f_equal fst Dt)as E0;cbn in E0;rewrite E0,Eu;reflexivity).
assert(Gt:globals t=globals z)by(pose proof(f_equal snd Dt)as E0;cbn in E0;rewrite E0,Eu;reflexivity).
assert(Dmt:memaddrs t=memaddrs s)by(rewrite Dt',Eu;exact Dz).
assert(Bmt:be t=be s)by(rewrite Bt',Eu;exact Bz).
split.
- intros cell Hc;rewrite Mt;exact(YOh e2 z hp r a vw v(proj1 Tr2)H2 Lim Me2 Ht Hk Hv Body cell Hc).
- intros key In;rewrite Gt;exact(YEl e2 z v Me2 Body key In).
Qed.
  Theorem Yfpf {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child key written second pa pb ret:let pair:=[auth_row written pa;auth_row second pb]in mapped s ->YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yv3 s bs pl rows n bo arr tx log builder msg fence first child ->(exists v,Yl s child 168=Word v) ->Ya s(strlit "addr")key ->aligned 3 key -> (forall hp r,Yn s hp ->Yl s msg 152=Word(Yo r) ->Ybl s hp r ->w2n key+24<=w2n hp/\Yau(fun c k=>c=key/\k=24)r/\Yeq s hp(Yur YnM written)pair/\ (forall row,List.In row pair ->Yau(YV row)r)) ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->exists hp stop moved,Yn s hp/\Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ Yl s msg 152=Word(Yo moved) /\YaT t stop moved/\Yeq t stop(Yur YnM written)pair/\ (forall row,List.In row pair ->Yau(YV row)moved) /\ Yv3 t bs pl rows n bo arr tx log builder msg fence first child.
Proof.
intros pair M Fr Ev(G& (C1&C2) &L1&L2)(v&V168)Key Ak KeyFacts Run.
destruct G as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&Bsg&Tsg&Bl&Tr&W&Gr&ND&Bnd).
inversion W as[|? a ? tl RA Rest];subst;inversion Rest as[|? b ? e RB End];subst;inversion End;subst.
destruct RA as((Da&Sa) &Wa&Ta),RB as((Db&Sb) &Wb&Tb).
change(Yl s msg 152=Word(Yo a))in Sa;change(Yl s msg 160=Word(Yo b))in Sb.
assert(Ia:List.In a((old++fresh)++[a;b]))by(apply in_or_app;right;cbn;tauto).
assert(Ib:List.In b((old++fresh)++[a;b]))by(apply in_or_app;right;cbn;tauto).
assert(Nab:Yo a<>Yo b).
{ rewrite map_app in ND;apply NoDup_app_remove_l in ND;cbn in ND;inversion ND as[|? ? Na _];intros E;apply Na;left;exact(eq_sym E). }
destruct(proj1 Gr a Ia)as(Ra&ApO).
pose proof(conj Ra(Yf6r s msg 152 hp a L1 Sa Ra))as TrA.
destruct(proj1 Gr b Ib)as(Rb&_).
pose proof(conj Rb(Yf6r s msg 160 hp b L2 Sb Rb))as TrB.
assert(Slot:Yl s child 168=Word(Yo a)).
{ unfold Ybi,load_table in C1;unfold Yl in*;rewrite V168,Sa in C1;cbn in C1;subst v;exact V168. }
assert(Wb24:Yaw a<=24)by(rewrite Wa;vm_compute;discriminate).
destruct(KeyFacts hp a H Sa Ra)as(Kh&ApK&Gp&PAp).
destruct(YfpP s t child a hp key written second pa pb ret M Ev Slot Key TrA H Al Lim Wb24 Ak Kh ApK Gp PAp Run)as(stop&moved&Hs&Als&Sp&Ad&By&St&Tm&Gm&Pm&Xm&Keep&D&B).
destruct(Yfpe s t child a hp key ret M Ev Slot Key TrA H Al Lim Wb24 Ak Kh ApK Run)as(Hi&Gn).
assert(High:forall off,off=168 \/off=176 ->memory t(child+n2w off)%w=memory s(child+n2w off)%w).
{ intros off Off;apply Hi;pose proof(proj1 Fr)as Lw;change(w2n Yy<=w2n child)in Lw;pose proof(proj1(proj2 Fr))as Up;change(w2n child+280<=2965299200)in Up.
rewrite Yq by(destruct Off as[-> | ->];change(dimword 64)with 18446744073709551616;lia);lia. }
set(owns:=YS bs pl rows n bo arr tx log builder fence first)in*.
assert(KeepB:forall b0 len x,88<=w2n b0 ->24<=len ->w2n b0+len<=w2n hp ->(forall c k,YV a c k ->YU b0 len c k) ->YD b0 len x ->memory t x=memory s x).
{ intros b0 len x L0 L24 Lh Sep C;apply(Keep b0 len x L0 L24 Lh);[|exact C].
intros b' n0 c k(-> & ->)Sg;exact(Sep c k Sg). }
destruct(YeaW s t bs pl rows n bo arr tx log builder msg fence first hp old fresh[a;b][]a moved stop Lay Gr(fun q m Q=>match Q with end)Ia Hs Als Sp(Gn _(or_introl eq_refl))(Gn _(or_intror(or_introl eq_refl)))D B KeepB Ad By St(proj1 Tm)Xm)as(RMt&_).
destruct(Bnd fence(w2n first-w2n fence)(or_intror(conj eq_refl eq_refl)))as(F88&F24&Fh).
assert(MsgKeep:forall off,(off=152 \/off=160) ->memory t(msg+n2w off)%w=memory s(msg+n2w off)%w).
{ intros off Off;apply(KeepB fence(w2n first-w2n fence));[exact F88|exact F24|exact Fh| |].
- intros c k Sg;exact(ApO fence(w2n first-w2n fence)c k(or_intror(conj eq_refl eq_refl))Sg).
- unfold YD;rewrite Yq by(pose proof(w2n_lt hp);destruct Off as[-> | ->];lia);destruct Off as[-> | ->];lia. }
assert(TrBt:YaT t stop b).
{ apply(truncate_row_mono t hp stop b);[|exact(proj1 Sp)].
apply(Yfc s t hp b TrB D B).
intros c k x Sg Cx.
destruct(YcE s hp _ _ _ _(proj2(proj2(proj2 Rb)))(proj1 Rb)(proj1(proj2(proj2 Rb)))c k Sg)as(C88&C24&Ch).
apply(KeepB c k x C88 C24 Ch);[|exact Cx].
intros c' k' Sa';exact(proj2 Gr a b Ia Ib Nab c k c' k' Sg Sa'). }
exists hp,stop,moved;split;[exact H|split;[exact Hs|split;[exact Als|split;[exact Sp|split;[rewrite Ad;exact Sa|split;[exact Tm|split;[exact Gm|split;[exact Pm|]]]]]]]].
split;[exact RMt|split].
- unfold Ybi,load_table in*;rewrite(High 168),(High 176),(MsgKeep 152),(MsgKeep 160)by auto;exact(conj C1 C2).
- split.
+exists stop,moved;split;[unfold Yl;rewrite(MsgKeep 152)by auto;rewrite Ad;exact Sa|exact Tm].
+exists stop,b;split;[unfold Yl;rewrite(MsgKeep 160)by auto;exact Sb|exact TrBt].
Qed.
End QbLT.
Module QbLU.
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
Import QDG Qat Qa9 Qau Qae Qa0 Qdq QaT Qbm QZ QQ QJ Qab QU QT QpZ Qkv Qmu QdO Qb5 QGd.
Import alignment.
Import QBC QaJ QJq QlO Qe2 QKz Q0I Q8w Qw6 Qek QeX QY3 Qht Qb3p QbLM Qk3 QbLN QbLO QbLP.
Import words alignment.
Import Qawo Qat Qa9 Qau QeB Qmu QdO QEf QGd QQ QT QJ QU Qae Q2U QaJ QcU.
Import Parameters.
Import Qat Qpl Qa9 Qau Qae QJ QZ Qab QQ QT QU QaQ.
Import QBC QaJ QKz Qax3 Qek Q0I QbLQ QcU QpN QbLR QbLS QTp QlO.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
  Theorem Yfpg {F}(s t:state 64 F)(X:word 64->N->Prop)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first dst key value ret owns:YwK s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->YbA s msg ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Yl s msg 152=Word dst -> (forall h target,Yn s h ->Ybl s h target ->Yo target=dst ->YaT s h target/\ YpU(Yo target)h(array_keys(table_arrays_at target))(array_nodes(table_arrays_at target))(array_order(table_arrays_at target)) (Yde(table_arrays_at target))(table_stride target)key(Yaw target)) ->mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) -> (YwK t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X/\YbA t msg) /\ (forall b len a,owns b len ->YD b len a ->memory t a=memory s a) /\ (exists hp top target arrays,Yn s hp/\Ybl s hp target/\Yn t top/\Yo target=dst/\ YaT t top(Yd7 target arrays) /\(Yd7 target arrays=target \/w2n hp<=w2n(array_keys arrays))).
Proof.
intros(RunTables&Catalog)Index Bo To Fence Slot Strong M T K V Run.
destruct(Yfpd s t bs tx msg fence first dst key value ret owns Bo To Fence M RunTables Slot Strong T K V Run)as(Final&Frame&Moved).
split;[|exact(conj Frame Moved)].
set(extra:=fun(top:word 64)parts records zones=>(YcP parts records zones packet bytes/\YC0 t top parts records zones msg) /\ (forall b len,YeW t top dir parts records zones b len ->X b len)).
assert(After:YXx t bs pl rows n bo arr tx log buf cell dir floor packet bytes(fun h ps rs zs=>extra h ps rs zs/\YbA t msg)).
{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(YEl s t ret M Run(Yag false)ltac:(cbn;tauto))as Global.
refine(YfpW s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Catalog Dom Byte Global _).
intros hp parts records zones old fresh index Hp Name Ready Safe Apart Block Dir Regions Tx Group Sep((Packet&Heat) &Cov).
destruct(Yfpa s hp bs tx msg fence first old fresh index owns RunTables Hp Fence Index Name Ready Block Tx(fun r I=>proj1(proj1 Group r I)))as(Bounds&warm&Bind&Unique&Gr).
set(ext:=YfpZ owns msg old fresh index)in*.
destruct RunTables as(h&os&fs&ws&H&A&Max&_);unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
destruct(Yfpc s t hp dir parts records zones msg warm dst key value ret ext Dir A Max Bind Gr Unique Heat(or_intror(or_introl(conj eq_refl eq_refl)))Bounds Slot(fun row I=>Strong hp row Hp(proj1(proj1 Gr row I)))M T K V Run)as(top&later&Grow&Step&EndDir&Heated&BoundRows&NewGroup&Keep&ReadCells&ExD).
exists top,(YxX parts hp top),records,zones;split;[exact Grow|split;[exact Step|split;[exact EndDir|split]]].
- intros b len a Fields C;apply(Keep b len a);[|exact C].
destruct Fields as[(-> & ->)|[(-> & ->)|(r& [->|I] &Piece)]].
+now left.
+now left.
+right;right;now left.
+right;right;right;exists r;auto.
- split;[split;[exact(conj(proj1(YeZN s t hp top dir parts records zones _ _ _ packet bytes Dir Packet Step EndDir))Heated)|]|].
{ intros b0 l0 Piece;apply Cov;exact(YxF s t hp top dir parts(YxX parts hp top)records zones Dir(fun b1 l1 P1 a1 C1=>ReadCells b1 l1 a1 P1 C1)b0 l0 Piece). }
refine(Yenb t msg top index later _ _ BoundRows(fun r I=>proj1(proj1 NewGroup r I))_).
+now rewrite Global.
+destruct Ready as(L&W&Wide&Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg;apply(Keep b len a);right;right;now left.
+intros b len Ix;split;[exact(proj1(Index hp index Hp Name Ready b len Ix))|].
intros r p bytes0 I Seg;exact(proj2(proj1 NewGroup r I)b len p bytes0(or_intror(or_intror(or_introl Ix)))Seg). }
destruct After as(h&ps&rs&zs&old&fresh&index&H&D&B&Tx&Group&Rdy&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Heated&IX) &Gap).
split;[split;[exact Final|]|exact IX].
exists h,ps,rs,zs,old,fresh,index;do 17(split;[assumption|]);exact(conj Heated Gap).
Qed.
End QbLU.
Module QbLV.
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
Import QDG Qat Qa9 Qa0 Qdq QaT Qbm QZ QQ QG QJ QY Qab Qac QU QT QpZ.
Open Scope N_scope.
Import Qkv QdO QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QaD Qb3 QJq QlO Qe2 QKz Q0I.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QfO Qb4W QKz Qab QaT QU Qb88 Qkt Qc7.
Import SourceSemantics Parameters.
Import Qb49 Qb89 QSq Qb9 Qc1 Qan Qah Qai QaU.
Theorem Yfph input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out block_lookup_tail s ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->Ya s(strlit "addr")addr ->Yl s tx 16=Word aw ->YiB s aw addr ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns.
Proof.
intros owns D start Root At Nib lo L F I U P Init Arg Slot Row Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
apply(Yez8 block_lookup_tail s s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw ret(path_mapped _ _ _ _ M Full)(reached_root _ _)Init Arg Slot Row);[|exact Run].
intros u v r W Inv E.
assert(K:FLOOKUP(globals u)YaF=Some(ValWord nib)).
{ rewrite(YiY input ctxt s0 k out u _ D Root(reached_trans _ _ _ _ _ _ At W)), <-(YiY input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(YaP _ _ _ _ W)as Time;rewrite Run,E in Time;cbn[snd]in Time.
exact(Yep3 input ctxt s0 k u v lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib r D(reached_trans _ _ _ _ _ _ Full W)K L F I U P Inv E ltac:(lia)).
Qed.
End QbLV.
Module QbLW.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX QG Qae.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU QhI Qag QbY Qab Qat QfS Qfi Qa9.
Import alignment.
Import QbE.
Import alignment.
Import QfO QaD QaJ Qas Qb3 QbE Qaup QzS QG Qab Qht Qag.
Local Abbreviation allocation:=(YhT false).
Import Qpl Qb7z Qb3q QatX.
Theorem Yfpi {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->YbA s msg ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->YbA t msg.
Proof.
intros owns M Base Root Low Before Hi Align KB Init Stable Run.
destruct(Yeys initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Base Root Low Before Hi Align KB Init Stable Run)as(Final&MsgWords&WarmWords).
destruct Init as((h&os&fs&ws&Ph&Al&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&More) &hp&parts&records&zones&old&fresh&index&H&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&Rest).
unfold Yn in Ph,H;rewrite H in Ph;injection Ph as<-.
set(none:=fun(_:word 64)(_:N)=>False).
assert(Away:Yau(YuR none buf)index)by(intros b k q n0[[]|B];apply Scratch;exact B).
assert(Range:forall b k,YuR none buf b k ->88<=w2n b/\24<=k/\w2n b+k<=w2n hp)by(intros b k[[]|(-> & ->)];unfold sourceBase in Low;lia).
destruct(YeBx initial s t hp index buf rv none M Base Root H Al ltac:(lia)Max Width Ready Away Range Align ltac:(pose proof(w2n_lt tx);lia)KB Name Run)as(top&arrays&Ptr&A&Span&New&Kept&Origin&_).
assert(R:forall r,List.In r ws ->Ybl s hp r)by(intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Yend s t msg hp top index(Yd7 index arrays)ws Stable H ltac:(lia)Name Ready _ New eq_refl Origin Warm _ R _).
- rewrite(Yao _ _(proj1 fill_preserves_builder_index)(allocation,s)(YN _ _(proj1 M)_ _ Root)(proj2 fill_preserves_builder_index)_ _ Run);exact Name.
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom MsgWords)|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
- intros r I;destruct(R r I)as(L&W&Wide&Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(Ymt s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)W eq_refl Dom Byte(fun b k a=>WarmWords hp ws H Warm R r b k a I)).
Qed.
End QbLW.
Module QbLX.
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
Import QDG Qat Qa9 Qa0 Qdq QaT Qbm QZ QQ QG QJ QY Qab Qac QU QT QpZ.
Open Scope N_scope.
Import Qkv QdO QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QaD Qb3 QJq QlO Qe2 QKz Q0I.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QfO Qb4W Q5t QKz Qab QaT QU Qb88 Qkt Qc7.
Import SourceSemantics Parameters.
Import Qb89 QSq Qb9 Qc1 Qan Qah Qai QaU Qht Qb6r Qb8B Qb88 Qb47 Q5t Qkt.
Theorem Yfpj input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out block_lookup_tail s ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->YbA s msg ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->Ya s(strlit "addr")addr ->Yl s tx 16=Word aw ->YiB s aw addr ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YbA t msg.
Proof.
intros owns D start Root At Nib lo L F I U P Init Stable Low Hi Arg Slot Row Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Ms.
destruct(YqK block_lookup_tail s s t addr ret(reached_root _ _) (proj1 Ms)Arg Run)as[Eq|(en&fin&before&last&rv&Mark&Entry&In&Exec&Next&_&Visit&RunW&Exit)].
- exact(YmU s t msg Eq Stable).
- assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Ms).
pose proof(YrY s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Init)as Te.
pose proof(YezA en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr rv Me Te(YmU s en msg Entry Stable)In Exec)as Se.
assert(SlotE:Yl en tx 16=Word aw)by(change(Yl(Yj en)tx 16=Word aw);now rewrite Entry).
assert(RowE:YiB en aw addr)by(change(YiB(Yj en)aw addr);rewrite Entry;exact Row).
destruct(Yez7 en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw rv Me Te In SlotE RowE Exec)as(Tf&_).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as To.
assert(Nb:FLOOKUP(globals before)YaF=Some(ValWord nib)).
{ rewrite(YiY input ctxt s0 k out before _ D Root To),<-(YiY input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,RunW in Time;cbn[snd]in Time.
exact(YmU last t msg Exit(Yeol input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(reached_trans _ _ _ _ _ _ Root To)Nb L F I U P(YrY fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next Tf)Low Hi(YmU fin before msg Next Se)RunW ltac:(lia))).
Qed.
End QbLX.
Module QbLY.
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
Import QDG Qat Qa9 Qau Qa0 Qdq QaT Qbm QZ QQ QG QJ QY Qab Qac QU QT QpZ.
Open Scope N_scope.
Import Qkv QdO QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QaD Qb3 QJq QlO Qe2 QKz Q0I.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QfO Qb4W Q5t QKz Qab QaT QU Qb88 Qkt Qc7.
Import SourceSemantics Parameters.
Import Qb89 QSq Qb9 Qc1 Qan Qah Qai QaU Qb8B Qb88 Q5t Qkt Qb8C Qb8D Q7I.
Theorem Yfpk input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out block_lookup_tail s ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->Ya s(strlit "addr")addr ->Yl s tx 16=Word aw ->YiB s aw addr ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YnD s t tx/\forall b len a,owns b len ->YD b len a ->lo<=w2n a ->memory t a=memory s a.
Proof.
intros owns D start Root At Nib lo L F I U P Init Arg Slot Row Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Ms.
destruct(YqK block_lookup_tail s s t addr ret(reached_root _ _) (proj1 Ms)Arg Run)as[Eq|(en&fin&before&last&rv&Mark&Entry&In&Exec&Next&_&Visit&RunW&Exit)].
- split;[split|].
+exact(f_equal(fun z=>Yl z tx 16)Eq).
+intros q Sq off O;exact(f_equal(fun z=>Yl z q off)Eq).
+intros b len a Own Cell Lo;exact(f_equal(fun z=>memory z a)Eq).
- assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Ms).
pose proof(YrY s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Init)as Te.
destruct(YezC en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr rv Me Te In Exec)as((Aw&Fields) &MarkW).
assert(SlotE:Yl en tx 16=Word aw)by(change(Yl(Yj en)tx 16=Word aw);now rewrite Entry).
assert(RowE:YiB en aw addr)by(change(YiB(Yj en)aw addr);rewrite Entry;exact Row).
destruct(Yez7 en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw rv Me Te In SlotE RowE Exec)as(Tf&_).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as To.
assert(Nb:FLOOKUP(globals before)YaF=Some(ValWord nib)).
{ rewrite(YiY input ctxt s0 k out before _ D Root To),<-(YiY input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,RunW in Time;cbn[snd]in Time.
destruct(YezB input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(reached_trans _ _ _ _ _ _ Root To)Nb L F I U P(YrY fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next Tf)RunW ltac:(lia))as((Bw&Later) &WitW).
assert(Bf:Yl before tx 16=Yl fin tx 16)by(exact(f_equal(fun z=>Yl z tx 16)Next)).
split;[split|].
+change(Yl(Yj t)tx 16=Yl(Yj s)tx 16);rewrite Exit,<-Entry;exact(eq_trans Bw(eq_trans Bf Aw)).
+intros q Sq off O;change(Yl(Yj t)q off=Yl(Yj s)q off);rewrite Exit,<-Entry.
assert(Se:Yl en tx 16=Word q)by(change(Yl(Yj en)tx 16=Word q);rewrite Entry;exact Sq).
exact(eq_trans(Later q(eq_trans Bf(eq_trans Aw Se))off O)(eq_trans(f_equal(fun z=>Yl z q off)Next)(Fields q Se off O))).
+intros b len a Own Cell Lo;change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry.
exact(eq_trans(WitW b len a Own Cell Lo)(eq_trans(f_equal(fun z=>memory z a)Next)(MarkW b len a Own Cell))).
Qed.
End QbLY.
Module QbLZ.
Import Qas Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX QG Qae.
Import SourceSemantics.
Import Qbm QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qaa QhI QbY Qab Qat QfS Qfi QbV Qa9 Qau.
Import alignment.
Import Qc2 QbO QbE.
Import alignment.
Import Qnr QfO Qas Qbh QbE Qaup QzS QG Qaa Qab QaT QcF QcC.
Theorem Yfpl {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns rv:mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial(YhT false)s ->sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->evaluate(YhT false,s)=(Some(panSem.Return rv),t) ->forall h r,Yn t h ->YaB t h r ->Yl t bs 72=Word(Yo r) ->exists hp,Yn s hp/\YaB s hp r/\Yl s bs 72=Word(Yo r).
Proof.
intros M Base Root Low Before Hi Align KB(Rt&hp&parts&records&zones&old&fresh&index&H&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&Rest)Run.
destruct Rt as(h&os&fs&ws&Ph&Al&Max&BTx&Tx&Fence&After&Top&_).
unfold Yn in Ph,H;rewrite H in Ph;injection Ph as<-.
set(prefix:=w2n arr+128-88).
set(pinned:=fun b k=>YPu bs tx(old++fresh)b k \/(b=n2w 88/\k=prefix)).
assert(IdxEnd:w2n(Yo index)+88<=w2n hp)by(exact(proj2(Ydw s hp index _ _ Ready(or_introl(conj eq_refl eq_refl))))).
assert(Range:forall b k,YuR pinned buf b k ->88<=w2n b/\24<=k/\w2n b+k<=w2n hp).
{ intros b k[[[(-> & ->)|[(-> & ->)|(q&In&Seg)]]|(-> & ->)]|(-> & ->)].
- change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
- unfold sourceBase in Low;lia.
- destruct(proj1(proj1 G q In))as(L&W&Wide&Live);exact(YcE s hp _ _ _ _ Live L Wide b k Seg).
- unfold prefix;change(w2n(n2w 88:word 64))with 88;lia.
- unfold sourceBase in Low;lia. }
assert(Away:Yau(YuR pinned buf)index)by(intros b k q m[[A|(-> & ->)]|A]Seg;[exact(Apart _ _ _ _ A Seg)|left;unfold prefix;change(w2n(n2w 88:word 64))with 88;pose proof(Ydw s hp index q m Ready Seg);lia|exact(Scratch _ _ _ _ A Seg)]).
destruct(YeBx initial s t hp index buf rv pinned M Base Root H Al ltac:(lia)Max Width Ready Away Range Align ltac:(pose proof(w2n_lt tx);lia)KB Name Run)as(top&arrays&_&_&_&_&_&_&Words).
intros h r P R Slot.
assert(Member:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ _ YaL Bl Member)as(xs&q&ys&Eq&Bind&_).
assert(Q:List.In q old)by(rewrite Eq;apply in_elt);assert(InQ:List.In q(old++fresh))by(apply in_or_app;now left).
pose proof(Strong q InQ(or_introl Q))as Rq;pose proof(proj2 Bind)as S;change(Yl s bs 72=Word(Yo q))in S.
assert(Cell:Yl t bs 72=Yl s bs 72).
{ unfold Yl;apply(Words(n2w 88)(w2n bs+80-88));[left;left;auto|unfold YD;change(w2n(n2w 88:word 64))with 88;rewrite Yq by(pose proof(w2n_lt hp);lia);unfold sourceBase in Low;lia|rewrite Yq by(pose proof(w2n_lt hp);lia);left;lia]. }
assert(Id:Yo r=Yo q)by congruence.
assert(Seg:YV q(Yo q)88)by(left;auto).
assert(Pin:pinned(Yo q)88)by(left;right;right;exists q;auto).
destruct(Range _ _(or_introl Pin))as(_&_&End).
assert(Own:YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx buf 64).
{ left;unfold YbE;cbn[builder_base YqB];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(Kp:forall off,List.In off[0;8;32;40;48;80] ->Yl t(Yo q)off=Yl s(Yo q)off).
{ intros off O;unfold Yl;apply(Words _ _ _ Pin);assert(off+8<=88)by(cbn in O;lia).
- unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- rewrite Yq by(pose proof(w2n_lt hp);lia);destruct(proj2(proj1 G q InQ)_ _ _ _ Own Seg);[right|left];lia. }
assert(D:YEc t(Yo q)=YEc s(Yo q))by(unfold YEc,YQU;repeat rewrite Kp by(cbn;tauto);reflexivity).
assert(E:r=q)by(rewrite<-(YrX t h r(YaQ t h r R)),Id,D;exact(YrX s hp q(YaQ s hp q Rq))).
subst r;exists hp;auto.
Qed.
End QbLZ.
Module QbLa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQ QG Qab Qac QT QJ Qr5 Qef.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qas QaD QhA Qau Qat Qae Qa9 QaT QU Qb3 QaQ.
Import lemmas.
Import Qb7j Qas.
Import alignment.
Import SourceSemantics Parameters.
Import Qag QES Qb7k Qb7l Qb7n Qb7m QsF.
Import Qb7s Qaup Qb80 QzS Qht Qfi QatX QaQ Qas QdO Qb7o QAW Qb5 Qb7p Qlq QEZ.
Local Abbreviation allocation:=(YhT false).
Theorem Yfpm {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv(X:word 64->N->Prop)out:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Y:=Ygb s t X in mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->X buf 64 ->(forall hp ix,Yn s hp ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ix)) ->YaB s hp ix ->forall b len,YV ix b len ->X b len) ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YyT X s dir out) ->YbA s msg ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->Yd2 t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YyT Y t dir out) /\ exists top ix,Yn t top/\YaB t top ix/\(forall b len,YV ix b len ->Y b len) /\FLOOKUP(globals t)(Yag false)=Some(ValWord(Yo ix)).
Proof.
intros owns Y M Base Root Low Before Hi Align KB Xb Cov Init Stable Run.
pose proof(Yeyt initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Base Root Low Before Hi Align KB(YdV s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)Stable Run)as Final.
destruct Init as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&IXapart&Scratch&SI&Floor&Limit&Regions& (Heat&origin&registry&R&Group&Accounts&Private) &IX).
destruct Accounts as(_&Addr&AC);destruct(YGp s hp dir _ _ AC)as(ks&ns&ord&half&AT).
set(keep:=Y6G s hp dir registry R ks ns ord half parts records zones).
pose proof(proj2 Group)as(_&_&_&_&_&Hp&Al&Max).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof Runtime as(heap&os&fs&ws&P&_&_&BL&TL&MF&Fst&Limit0&_).
assert(heap=hp)by(unfold Yn in H,P;rewrite H in P;now injection P);subst heap.
destruct Regions as(Bs&Tx&Cell&Buf&Key).
assert(Bounds:forall b n0,YuR keep buf b n0 ->88<=w2n b/\24<=n0/\w2n b+n0<=w2n hp).
{ intros b n0[Phys|(-> & ->)];[exact(YeyU X origin s hp dir registry R ks ns ord half parts records zones out Group AT Dir b n0 Phys)|unfold sourceBase in Low;lia]. }
assert(Apart:Yau(YuR keep buf)ix).
{ intros b n0 c k[Phys|BufReg]Piece;[|exact(Scratch _ _ _ _ BufReg Piece)].
exact(YWw X origin s hp dir registry R ks ns ord half parts records zones out c k Group AT Dir(Cov hp ix H Name Ready c k Piece)(SI c k Piece)b n0 Phys). }
destruct(YeBx initial s t hp ix buf rv keep M Base Root H Al ltac:(lia)Max Width Ready Apart Bounds Align ltac:(pose proof(w2n_lt tx);lia)KB Name Run)as(top&arrays&Hit&A&Grow&New&Kept&Origin&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Names:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(exact(Yao _ _(proj1 accounts_key_preserved)(allocation,s)(proj1 Ms)ltac:(vm_compute;reflexivity)_ _ Run)).
split.
- refine(YeyX X Y origin s t hp registry R out dir ks ns ord half parts records zones bs pl rows n bo arr tx log buf cell floor packet _ msg fence first owns Group Private Dir Addr Ms AT(ex_intro _ top(conj Hit(conj A Grow)))_ Dom Byte Names Final(fun top T=>Yeya s t hp top X H T)).
intros b len a Phys Cell0;apply(Words b len a Phys Cell0).
pose proof(YWw X origin s hp dir registry R ks ns ord half parts records zones out buf 64 Group AT Dir Xb Buf b len Phys)as Away.
unfold YD,YU in*;lia.
- exists top,(Yd7 ix arrays);refine(conj Hit(conj New(conj _ _)));[|rewrite(Yao _ _(proj1 fill_preserves_builder_index)(allocation,s)(proj1 Ms)(proj2 fill_preserves_builder_index)_ _ Run);exact Name].
exact(Yeyb s t hp top X ix(Yd7 ix arrays)H Hit New eq_refl Origin(Cov hp ix H Name Ready)).
Qed.
End QbLa.
Module QbLb.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qdc QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX QG.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU QhI Qag QbY Qab Qat QfS Qa9.
Import alignment.
Import alignment.
Import Qb5 QfO QaD Qas Qb3 QzS QG Qab Qht Qag.
Local Abbreviation allocation:=(YhT false).
Example allocation_record_names: (forallb(Qag.entry_ok(strlit "bs")YQr)(functions guestAst)=true/\keeps_key(strlit "bs")YQr allocation=true) /\ (forallb(Qag.entry_ok(strlit "ts")YQr)(functions guestAst)=true/\keeps_key(strlit "ts")YQr allocation=true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qb7y QMF Qb5w.
Theorem Yfpn {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->YbA s msg ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->forall X,Yj7 s bs tx msg owns X ->Yj7 t bs tx msg owns X.
Proof.
intros owns M Base Root Low Before Hi Align KB Tables Sep Run X Cov.
destruct(Yeyr initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Base Root Low Before Hi Align KB Tables Sep Run)as(Words&_).
pose proof(proj1 Tables)as R;pose proof R as(hp&os&fs&ws&H&Rest).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YeuO s t bs tx msg fence first hp hp owns X R H(N.le_refl _)Dom Byte Cov).
intros os0 fs0 ws0;exact(Words hp os0 fs0 ws0 H).
Qed.
End QbLb.
Module QbLc.
Import QBD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQ QG Qab Qac QT QJ Qr5 Qef.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qas QaD QhA Qau Qat QcF Qae Qa9 Qaa QaT QU Qb3 QaQ.
Import lemmas.
Import Qb7j Qas Qaa.
Import alignment.
Import SourceSemantics Parameters.
Import Qag QES Qb7k Qb7l Qb7n Qb7m QsF.
Import Qb7s Qaup Qb80 QzS Qht Qfi QatX QaQ Qas Qaa QcC QdO Qb7o QAW Qb5 Qlq.
Local Abbreviation allocation:=(YhT false).
Import QbLa QMP QB5 Qb8S Qb8T Qbv QayR Qld QEj.
Theorem Yfpo {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv(X:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Y:=Ygb s t X in mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->X buf 64 ->(forall hp ix,Yn s hp ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ix)) ->YaB s hp ix ->forall b len,YV ix b len ->X b len) ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV X s dir packet) ->YbA s msg ->YPR s dir buf ->YzB s ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->Yd2 t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV Y t dir packet) /\ YrP s t/\ YPR t dir buf/\YzB t/\load_table(memory t)tx 40=load_table(memory s)tx 40.
Proof.
intros owns Y M Base Root Low Before Hi Align KB Xb Cov Init Stable Span Pairs Run.
pose proof(Y3j _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as PlainStorage.
pose proof(proj1(Yfpm initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X packet M Base Root Low Before Hi Align KB Xb Cov PlainStorage Stable Run))as Next.
pose proof(Yeyt initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Base Root Low Before Hi Align KB(YdV s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)Stable Run)as Final.
destruct Init as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&IXapart&Scratch&SI&Floor&Limit&Regions& (Heat& (origin&registry&R&Group&Accounts&Private) &item&Named&Width60&Ready60&Guard) &IX).
destruct Accounts as(_&Addr&AC);destruct(YGp s hp dir _ _ AC)as(ks&ns&ord&half&AT).
set(keep:=fun b len=>Y6G s hp dir registry R ks ns ord half parts records zones b len \/YV item b len \/ (b=tx/\len=72)).
pose proof(proj2 Group)as(_&_&_&_&_&Hp&Al&Max).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof Runtime as(heap&os&fs&ws&P&_&_&BL&TL&MF&Fst&Limit0&_).
assert(heap=hp)by(unfold Yn in H,P;rewrite H in P;now injection P);subst heap.
destruct Regions as(Bs&Tx&Cell&Buf&Key).
assert(Bounds:forall b n0,YuR keep buf b n0 ->88<=w2n b/\24<=n0/\w2n b+n0<=w2n hp).
{ intros b n0[[Phys|[Seg|(-> & ->)]]|(-> & ->)];try(unfold sourceBase in Low;lia).
- exact(YeyU X origin s hp dir registry R ks ns ord half parts records zones packet Group AT Dir b n0 Phys).
- destruct Ready60 as(B0&W&Wide&Live);exact(Yh1 _ _ _ _ _ _ Live B0 Wide b n0 Seg). }
assert(Apart:Yau(YuR keep buf)ix).
{ intros b n0 c k[[Phys|[Seg|TxSeg]]|BufReg]Piece;[|exact(Yezf _ _(Pairs hp ix item H Name Named Ready Ready60)b n0 c k Seg Piece)|exact(IXapart _ _ _ _(or_intror(or_introl TxSeg))Piece)|exact(Scratch _ _ _ _ BufReg Piece)].
exact(YWw X origin s hp dir registry R ks ns ord half parts records zones packet c k Group AT Dir(Cov hp ix H Name Ready c k Piece)(SI c k Piece)b n0 Phys). }
destruct(YeBx initial s t hp ix buf rv keep M Base Root H Al ltac:(lia)Max Width Ready Apart Bounds Align ltac:(pose proof(w2n_lt tx);lia)KB Name Run)as(top&arrays&Hit&A&Grow&New&Kept&Origin&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Names:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(exact(Yao _ _(proj1 accounts_key_preserved)(allocation,s)(proj1 Ms)ltac:(vm_compute;reflexivity)_ _ Run)).
assert(NamedT:FLOOKUP(globals t)(Yag true)=Some(ValWord(Yo item))).
{ rewrite(Yao _ _(proj1 storage_index_global_closed)(allocation,s)(proj1 Ms)ltac:(vm_compute;reflexivity)_ _ Run);exact Named. }
assert(Ret:YaB t top item).
{ pose proof(Span hp item H Named Ready60)as Slab;destruct Ready60 as(Base0&Wi&Wide&Live);split;[exact Base0|split;[exact Wi|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes item)_ Live(proj1 Grow)Wi eq_refl Dom Byte).
intros b len a Seg C;apply(Words b len a(or_intror(or_introl Seg))C);specialize(Slab b len Seg);unfold YD in C;lia. }
split;[|split;[exact(Yezb s t hp top item H Named Ready60 NamedT Ret)|split;[exact(YezS t dir buf top item NamedT Ret(Span hp item H Named Ready60))|split]]].
- refine(Yeze t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns Y top parts records zones item Next _ NamedT Width60(conj Ret Guard)).
refine(YqC s t hp top dir parts parts records zones Dir Ms Dom Byte Hit(proj1 Grow)(or_introl eq_refl)Names _).
intros b len Piece a C;assert(Phys:Y6G s hp dir registry R ks ns ord half parts records zones b len)by(now right).
apply(Words b len a(or_introl Phys)C).
pose proof(YWw X origin s hp dir registry R ks ns ord half parts records zones packet buf 64 Group AT Dir Xb Buf b len Phys);unfold YD,YU in*;lia.
- intros h ac st P0 Na Ns Ra Rs.
assert(st=item)by(apply(Yba t h top st item(YaQ t h st Rs)(YaQ t top item Ret));rewrite NamedT in Ns;now injection Ns).
assert(ac=Yd7 ix arrays).
{ apply(Yba t h top ac _(YaQ t h ac Ra)(YaQ t top _ New)).
assert(NamedA:FLOOKUP(globals t)(Yag false)=Some(ValWord(Yo ix)))by(rewrite(Yao _ _(proj1 fill_preserves_builder_index)(allocation,s)(proj1 Ms)(proj2 fill_preserves_builder_index)_ _ Run);exact Name).
rewrite NamedA in Na;now injection Na. }
subst st ac;exact(Yezg s t hp top ix item _ Ready60 New eq_refl Origin(Pairs hp ix item H Name Named Ready Ready60)).
- unfold load_table;rewrite(Words tx 72 _(or_intror(or_intror(conj eq_refl eq_refl))));[reflexivity| |].
all:try unfold YD;rewrite Yq by(pose proof(w2n_lt fence);lia);lia.
Qed.
End QbLc.
Module QbLd.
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
Import QDG Qat Qa9 Qae Qa0 Qdq QaT Qbm QZ QQ QG QJ Qaf QY Qab QU QT QN QpZ.
Open Scope N_scope.
Import Qkv QdO Qb5 QcC QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QaD QcF QcC Qb3 QJq QlO Qe2 QKz Q0I.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qb4W Q5t QKz Qab QaT QU Qb88 Qkt Qc7.
Import SourceSemantics Parameters.
Import Qb89 Qb9 Qc1 Qan Qah Qai QbLV QHT.
Import alignment.
Import Qaw QzC QbLY QVC QbLZ QcC QcF QZv QbLa Qlq Qb7s QbLX Qht Qb6r Qb86 QbLb QMF Qb8a QMP QB5 Qb8Q Qb8V QOH QBD Qbv QbLc.
Theorem Yfpp input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret(X:word 64->N->Prop)prefix:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out(Yq7 false)s ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix -> (forall h r,Yn s h ->YaB s h r ->Yl s bs 72=Word(Yo r) ->forall b len,YV r b len ->X b len) -> (forall h r,Yn s h ->YaB s h r ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo r)) ->forall b len,YV r b len ->X b len) ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV X s dir packet) ->YbA s msg ->Ya s(strlit "addr")addr ->Yl s tx 16=Word aw ->YiB s aw addr ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YPR s dir buf ->Yru s bs ->evaluate(Yq7 false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YrP s t/\YPR t dir buf/\Yru t bs/\load_table(memory t)tx 40=load_table(memory s)tx 40/\exists Y:word 64->N->Prop,(forall b len,X b len ->Y b len) /\(Yj7 s bs tx msg owns X ->Yj7 t bs tx msg owns Y) /\YBC t bs Y/\Yd2 t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV Y t dir packet).
Proof.
intros owns D start Root At Nib lo L F I U P Buf Old EndPrefix Block Index Init Stable Arg Slot Row KB Low Hi Align Span InitialSep Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(C:code s=Yi)by exact(YN _ _(proj1 M)_ _ Full).
destruct(Ye5b false _ s s t addr buf ret C(reached_root _ _)Arg KB Run)as(g&m&a&z&v&G&En&Ga&Read&A&After&Key&Alloc&Exit&Cl&Time).
assert(Sg:Yl g tx 16=Word aw)by(change(Yl(Yj g)tx 16=Word aw);now rewrite En).
assert(Rg:YiB g aw addr)by(change(YiB(Yj g)aw addr);rewrite En;exact Row).
assert(Ng:FLOOKUP(globals g)YaF=Some(ValWord nib))by(change(FLOOKUP(globals(Yj g))YaF=Some(ValWord nib));now rewrite En).
assert(SgT:=YHb s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X En Init).
assert(BlockG:forall h r,Yn g h ->YaB g h r ->Yl g bs 72=Word(Yo r) ->forall b len,YV r b len ->X b len).
{ intros hp r Hp R S;apply(Block hp r);[change(Yn(Yj g)hp)in Hp;now rewrite En in Hp|change(YaB(Yj g)hp r)in R;now rewrite En in R|change(Yl(Yj g)bs 72=Word(Yo r))in S;now rewrite En in S]. }
destruct(Yezx input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix D Root(reached_trans _ _ _ _ _ _ At G)Ng L F I U P Old EndPrefix BlockG SgT Ga Sg Rg(Yezj s g dir buf En Span)(YJu s g bs En InitialSep)Read ltac:(lia))as(OriginM&SpanM&SepM&WM&Y&Ext&Track&Origin&BlockM&Reg).
assert(IndexA:forall h r,Yn a h ->FLOOKUP(globals a)(Yag false)=Some(ValWord(Yo r)) ->YaB a h r ->forall b len,YV r b len ->Y b len).
{ intros h r P0 N0 R0 q len Piece;destruct(Yyw s g a(YAG s g En)(Yyw g m a Origin(YAG m a After))h r P0 R0 N0)as(h0&H0&Ready0&Name0).
apply Ext;exact(Index h0 r H0 Ready0 Name0 q len Piece). }
assert(B:sourceBase<=w2n bs)by(unfold lo in L;change(w2n YG)with 2701132496 in L;unfold sourceBase;lia).
pose proof(Yfpj input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root(reached_trans _ _ _ _ _ _ At G)Ng L F I U P(YdV g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SgT) (YmU s g msg En Stable)Low Hi Ga Sg Rg Read ltac:(lia))as Sep.
pose proof(YHb m a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y After Reg)as RegA.
pose proof(YJu m a bs After SepM)as SepA.
destruct(Yfpo start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret Y M(Yaa _ _ _ D)(reached_trans _ _ _ _ _ _ Full A)B Low Hi Align Key(Ext _ _ Buf)IndexA RegA(YmU m a msg After Sep)(Yezj m a dir buf After SpanM)(proj1 SepA)Alloc)as(DoneI&OriginS&SpanZ&PairZ&WZ).
destruct(Yfpm start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret Y packet M(Yaa _ _ _ D)(reached_trans _ _ _ _ _ _ Full A)B Low Hi Align Key(Ext _ _ Buf)IndexA(Y3j _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RegA) (YmU m a msg After Sep)Alloc)as(Done&top&ix&Ptr&IxR&NewCover&IxName).
assert(SepZ:Yru z bs).
{ split;[exact PairZ|];intros h st r P0 N0 Rs Rr Eq.
destruct(Y67 z bs tx msg fence first owns(proj1 DoneI))as(tab&Cell).
change(Yo r=theWord(Yl z bs 72))in Eq;rewrite Cell in Eq;cbn in Eq.
destruct(Yfpl start a z bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns ret M(Yaa _ _ _ D)(reached_trans _ _ _ _ _ _ Full A)B Low Hi Align Key(YdV a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RegA)Alloc h r P0 Rr ltac:(rewrite Eq;exact Cell))as(h0&H0&Ready0&B0).
destruct(OriginS h st P0 N0 Rs)as(h1&H1&St&SR).
unfold Yn in H0,H1;rewrite H0 in H1;injection H1 as<-.
apply(proj2 SepA h0 st r H0 St SR Ready0);change(Yo r=theWord(Yl a bs 72));now rewrite B0. }
split;[exact(YFU s g _(YCR s g En) (YFU g m _ OriginM(YFU m a _(YCR m a After) (YFU a z _ OriginS(YCR z t Exit)))))|].
split;[exact(Yezj z t dir buf Exit SpanZ)|split;[exact(YJu z t bs Exit SepZ)|split]].
{ change(load_table(memory(Yj t))tx 40=load_table(memory(Yj s))tx 40);rewrite Exit,<-En;change(load_table(memory z)tx 40=load_table(memory g)tx 40);rewrite WZ,<-WM;exact(f_equal(fun z=>load_table(memory z)tx 40)After). }
exists(Ygb a z Y);split;[intros b len H;left;now apply Ext|]. split.
{ intros Cs;pose proof(YUu m a bs tx msg owns Y After(Track(YUu s g bs tx msg owns X En Cs)))as Ca.
pose proof(Yfpn start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret M(Yaa _ _ _ D)(reached_trans _ _ _ _ _ _ Full A)B Low Hi Align Key(YrY m a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ After(YdV m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)) (YmU m a msg After Sep)Alloc Y Ca)as Cz.
apply(YUu z t bs tx msg owns _ Exit).
exact(Yez4 z bs tx msg owns Y(Ygb a z Y)(fun b len Own=>or_introl Own)Cz). }
split;[|exact(YHb z t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit DoneI)].
apply(Yeyy z t bs _ Exit);intros hp r H R[Field|Name]b0 len Piece.
- destruct(Yfpl start a z bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ret M(Yaa _ _ _ D)(reached_trans _ _ _ _ _ _ Full A)B Low Hi Align Key(YrY m a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ After(YdV m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))Alloc hp r H R Field)as(h0&P0&R0&Field0).
left;exact(YezP m a bs Y After BlockM h0 r P0 R0 Field0 b0 len Piece).
- assert(E:r=ix)by(apply(Yba z hp top r ix(YaQ z hp r R)(YaQ z top ix IxR));rewrite IxName in Name;now injection Name).
subst r;exact(NewCover b0 len Piece).
Qed.
End QbLd.
Module QRV.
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
Import QDG Qat Qa9 Qau QaL Qae Qa0 Qdq QbE QaT Qbm QZ QQ QG QJ Qaf QY Qab Qac QU QT QN QpZ.
Open Scope N_scope.
Import Qkv QdO Qb5 QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC QaJ QaD Qb3 QJq QlO Qe2 QKz Q0I.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qb4W Qrz QKz Qab QaT QU Qb88 Qkt Qc7.
Import SourceSemantics Parameters.
Import Qb89 QSq Qb9 Qc1 Qan Qah Qai QaU QbLV QHT.
Import alignment.
Import Qaw QzC QbLY QZv Qlq QbLX Qht Qb86 Qb8a QMP QB5 Qb8Q Qb8V QOH Qpl QbLd QlC Qcw Qkt Qs2 QhW Qh9 Qaup Qfi.
  Lemma Yv5 {F}(s t:state 64 F)hp r:Yj t=Yj s ->Ybl s hp r ->Ybl t hp r.
Proof.
intros E(L&W&Wide&Content).
assert(Dom:memaddrs t=memaddrs s)by(change(memaddrs(Yj t)=memaddrs(Yj s));now rewrite E).
assert(Be:be t=be s)by(change(be(Yj t)=be(Yj s));now rewrite E).
assert(Mem:memory t=memory s)by(change(memory(Yj t)=memory(Yj s));now rewrite E).
split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(Ymt s t hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl Dom Be(fun _ _ c _ _=>f_equal(fun m=>m c)Mem)).
Qed.
Theorem Yfpq input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret(X:word 64->N->Prop)prefix(K:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out(Yq7 false)s ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix -> (forall h r,Yn s h ->YaB s h r ->Yl s bs 72=Word(Yo r) ->forall b len,YV r b len ->X b len) -> (forall h r,Yn s h ->YaB s h r ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo r)) ->forall b len,YV r b len ->X b len) ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV X s dir packet) ->YbA s msg ->Ya s(strlit "addr")addr ->Yl s tx 16=Word aw ->YiB s aw addr ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YPR s dir buf ->Yru s bs ->(forall h b len,Yn s h ->K b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h/\lo<=w2n b) -> (forall b len,K b len ->YU b len buf 64) -> (forall h r,Yn s h ->Ybl s h r ->Yl s bs 72=Word(Yo r) ->Yau K r) -> (forall h r,Yn s h ->YaB s h r ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo r)) ->Yau(YuR K buf)r) ->evaluate(Yq7 false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ycf K s t.
Proof.
intros owns D start Root At Nib lo L F I U P Buf Old EndPrefix Block Index Init Stable Arg Slot Row KB Low Hi Align Span InitialSep KBd KBf K72 KAI Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(C:code s=Yi)by exact(YN _ _(proj1 M)_ _ Full).
destruct(Ye5b false _ s s t addr buf ret C(reached_root _ _)Arg KB Run)as(g&m&a&z&v&G&En&Ga&Read&A&After&Key&Alloc&Exit&Cl&Time).
assert(Sg:Yl g tx 16=Word aw)by(change(Yl(Yj g)tx 16=Word aw);now rewrite En).
assert(Rg:YiB g aw addr)by(change(YiB(Yj g)aw addr);rewrite En;exact Row).
assert(Ng:FLOOKUP(globals g)YaF=Some(ValWord nib))by(change(FLOOKUP(globals(Yj g))YaF=Some(ValWord nib));now rewrite En).
assert(SgT:=YHb s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X En Init).
assert(BlockG:forall h r,Yn g h ->YaB g h r ->Yl g bs 72=Word(Yo r) ->forall b len,YV r b len ->X b len).
{ intros hp r Hp R S;apply(Block hp r);[change(Yn(Yj g)hp)in Hp;now rewrite En in Hp|change(YaB(Yj g)hp r)in R;now rewrite En in R|change(Yl(Yj g)bs 72=Word(Yo r))in S;now rewrite En in S]. }
destruct(Yezx input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix D Root(reached_trans _ _ _ _ _ _ At G)Ng L F I U P Old EndPrefix BlockG SgT Ga Sg Rg(Yezj s g dir buf En Span)(YJu s g bs En InitialSep)Read ltac:(lia))as(OriginM&SpanM&SepM&WM&Y&Ext&Track&Origin&BlockM&Reg).
pose proof(proj1 Init)as(hs&os&fs&ws&Hs&Als&Ms&BsTx&TxF&FM&MF&FH&Bsg&Tsg&Bl&Tl&Wl&Gr&ND&OB).
destruct(Ybv s bs _ _ YaL Bl ltac:(apply List.in_or_app;right;now left))as(xs&q&ys&Eq& (Slot72&_&_)).
assert(Iq:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;left;rewrite Eq;apply List.in_elt).
pose proof(proj1(proj1 Gr q Iq))as Rq.
assert(G72:Yl s bs 72=Word(Yo q))by(exact(proj2 Slot72)).
pose proof(K72 hs q Hs Rq G72)as Kq.
assert(Lm:lower<=clock m)by lia.
assert(Hg:Yn g hs)by(change(Yn(Yj g)hs);rewrite En;exact Hs).
assert(Cg:code g=Yi)by(change(code(Yj g)=Yi);rewrite En;exact C).
destruct(Yie(YVm false)g m(w2n hs)v Cg eq_refl eq_refl eq_refl(ex_intro _ hs(conj Hg(conj(N.le_refl _)Ms)))Read)as(hm&Hm&HmB).
assert(KeepM:Ycf K s m).
{ destruct(YqK block_lookup_tail g g m addr v(reached_root _ _)Cg Ga Read)as[Fm|(en2&fin2&before&last2&rv2&Mk&Entry2&In2&Exec2&Next2&_&Visit2&RunW&Exit2)].
- intros b len c Kb Cc;change(memory(Yj m)c=memory s c);rewrite Fm;change(memory(Yj g)c=memory s c);rewrite En;reflexivity.
- assert(Ce2:code en2=Yi)by(change(code(Yj en2)=Yi);rewrite Entry2;exact Cg).
assert(Bs2:FLOOKUP(globals en2)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(Yj en2))(strlit "bs")=Some(ValWord bs));rewrite Entry2;change(FLOOKUP(globals(Yj g))(strlit "bs")=Some(ValWord bs));rewrite En;exact Bsg).
assert(Sl2:Yan en2 bs 72(Yo q))by(change(Yan(Yj en2)bs 72(Yo q));rewrite Entry2;change(Yan(Yj g)bs 72(Yo q));rewrite En;exact Slot72).
destruct(Yp7 en2 fin2 bs(Yo q)rv2 Ce2 Bs2 Sl2 Exec2)as(en3&fin3&v3&key3&Entry3&Exit3&_&T3&K3&V3&Body3).
assert(R3:Ybl en3 hs q)by(exact(Yv5 en2 en3 hs q Entry3(Yv5 g en2 hs q Entry2(Yv5 s g hs q En Rq)))).
assert(H3:Yn en3 hs)by(change(Yn(Yj en3)hs);rewrite Entry3;change(Yn(Yj en2)hs);rewrite Entry2;exact Hg).
assert(M3:mapped en3)by(change(mapped(Yj en3));rewrite Entry3;change(mapped(Yj en2));rewrite Entry2;change(mapped(Yj g));rewrite En;exact(path_mapped _ _ _ _ M Full)).
assert(Keep3:forall b len c,K b len ->YD b len c ->memory fin3 c=memory en3 c).
{ intros b len c Kb Cc;destruct(KBd hs b len Hs Kb)as(B1&B2&B3&_).
exact(Ylk en3 fin3 hs q key3(n2w 1)v3 R3 H3 Ms M3 T3 K3 V3 Body3 b len c B1 B2 B3(proj1(YfV K q)Kq b len Kb)Cc). }
assert(He2:Yn en2 hs)by(change(Yn(Yj en2)hs);rewrite Entry2;exact Hg).
destruct(Yie(Yh guestFn_record_pre_state_read)en2 fin2(w2n hs)rv2 Ce2 eq_refl eq_refl eq_refl(ex_intro _ hs(conj He2(conj(N.le_refl _)Ms)))Exec2)as(hb&Hf2&HbB).
assert(Hb:Yn before hb)by(change(Yn(Yj before)hb);rewrite Next2;exact Hf2).
assert(Cb:code before=Yi)by(exact(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Full(reached_trans _ _ _ _ _ _ G Visit2)))).
assert(ToB:reached QG.entry_call start after_block_read before)by(exact(reached_trans _ _ _ _ _ _ Full(reached_trans _ _ _ _ _ _ G Visit2))).
assert(NibB:FLOOKUP(globals before)YaF=Some(ValWord nib)).
{ rewrite(YiY input ctxt s0 k out before _ D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ G Visit2))),<-(YiY input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(YaP _ _ _ _ Visit2)as TimeW;change(evaluate(YVm false,g))with(evaluate(block_lookup_tail,g))in Read;rewrite Read,RunW in TimeW;cbn[snd]in TimeW.
assert(KeepW:forall b len c,K b len ->YD b len c ->memory last2 c=memory before c).
{ intros b len c Kb(C1&C2);destruct(KBd hs b len Hs Kb)as(B1&B2&B3&B4).
assert(Lo1:w2n nib+64<=w2n c/\w2n YG<=w2n c)by(unfold lo in B4;lia).
apply(YkW before last2 c v Cb);[|exact RunW].
exact(initialized_witness_word input ctxt s0 k before last2 hb nib c lower v D ToB Hb(proj2 HbB)ltac:(lia)NibB(proj1 Lo1)(proj2 Lo1)U P RunW ltac:(lia)). }
intros b len c Kb Cc.
change(memory(Yj m)c=memory s c);rewrite Exit2;change(memory last2 c=memory s c);rewrite(KeepW b len c Kb Cc).
change(memory(Yj before)c=memory s c);rewrite Next2;change(memory(Yj fin2)c=memory s c);rewrite Exit3;change(memory fin3 c=memory s c);rewrite(Keep3 b len c Kb Cc).
change(memory(Yj en3)c=memory s c);rewrite Entry3;change(memory(Yj en2)c=memory s c);rewrite Entry2;change(memory(Yj g)c=memory s c);rewrite En;reflexivity. }
destruct Reg as(RtM&hp2&parts&records&zones&old&fresh&ai&Ptr&Dir&B&T&G2&Strong&Sep&NameAI&WidthAI&StartAI&ReadyAI&_).
assert(hp2=hm)by(unfold Yn in Ptr,Hm;rewrite Hm in Ptr;now injection Ptr);subst hp2.
pose proof RtM as(hm' &_&_&_&Hm' &AlM&_).
assert(hm'=hm)by(unfold Yn in Hm',Hm;rewrite Hm in Hm';now injection Hm');subst hm'.
assert(OriginB:YOA s m)by(exact(Yyw s g m(YAG s g En)Origin)).
destruct(OriginB hm ai Hm ReadyAI NameAI)as(h0&H0&R0&N0).
assert(h0=hs)by(unfold Yn in H0,Hs;rewrite Hs in H0;now injection H0);subst h0.
pose proof(KAI hs ai Hs R0 N0)as ApartAI.
assert(Ha:Yn a hm)by(change(Yn(Yj a)hm);rewrite After;exact Hm).
assert(RA:YaB a hm ai)by(change(YaB(Yj a)hm ai);rewrite After;exact ReadyAI).
assert(NA:FLOOKUP(globals a)(Yag false)=Some(ValWord(Yo ai)))by(change(FLOOKUP(globals(Yj a))(Yag false)=Some(ValWord(Yo ai)));rewrite After;exact NameAI).
assert(AlA:aligned 3 hm)by exact AlM.
assert(SB:sourceBase<=w2n hm)by(unfold lo in L;change(w2n YG)with 2701132496 in L;unfold sourceBase;lia).
assert(Bounds:forall b len,YuR K buf b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hm).
{ intros b len[Kb|(-> & ->)];[destruct(KBd hs b len Hs Kb)as(B1&B2&B3&_);lia|unfold lo in L;change(w2n YG)with 2701132496 in L;lia]. }
destruct(YeBx start a z hm ai buf ret K M(Yaa _ _ _ D)(reached_trans _ _ _ _ _ _ Full A)Ha AlA SB(proj2 HmB)WidthAI RA ApartAI Bounds Align ltac:(pose proof(w2n_lt tx);lia)Key NA Alloc)as(top&arrays&_&_&_&_&_&_&KeepZ).
intros b len c Kb Cc.
change(memory(Yj t)c=memory s c);rewrite Exit;change(memory z c=memory s c).
rewrite(KeepZ b len c Kb Cc);[|pose proof(KBf b len Kb)as Sa;destruct Cc;unfold YU in Sa;lia].
change(memory(Yj a)c=memory s c);rewrite After;change(memory m c=memory s c);exact(KeepM b len c Kb Cc).
Qed.
End QRV.
Module QbLe.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QRD Qat Qa9 Qau Qmv QU QaB Qad Qae QQs QZ QQ QJ QcU Qcq Q8O QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qae Qad QQ Qaj Qab QJ Q8c QcU Qat Qau Qr8 QaB Qjy QZ QU Qfu Qdq Qbm.
Import alignment.
Import Qcq Qaz.
Import words.
Import QT QJ QaM Qdc QU ProtectedGlobal.
Import Parameters.
Import Qaj QQ Qhy QaX Qae Qad.
Import SourceSemantics.
Import Qfq Qbm Qcq QeZ QaT Qde QZ QU Qdn Qaj QhI QaB QbY Qab Qaz Qat QfS Qfi Qa0 Qa9 QcU QaJ Qae Qau Qap QcF QRD.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QU QaQ Qap.
Import QZ QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal Qae Qad.
Import Qaj Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf QaB Qdc QLM QhA QzT Qkl Qef QgV Qow QiB QaJ QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas Qaz QLA Qc7 QFD Qe2 QdO Qkv QEC QeO QHD Qkt Qau Qa0 Qbm QaT Qat QMa QaM Qhy QaX Qfq Qcq QeZ Qde Qdn QhI QbY Qfi Qa9 Qdq QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QtV QkI QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QJv Qfq QiF Qnj Qha Qkb Qox QiP QmI Qok Qpi Qpj QoC Qek Qp4 Qkk QrA Qth QAp QzI Qnl Qy7 QHZ QIi QIj QIt QB2 QBy QA3.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB Qr8.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import QwX Qae QZ Qef.
Import Classical.
Import QJ QU Qad QbX Qkm Qe0 Qqb.
Import Qqf Qbm QD2 QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import SiteTracker.
Import Qab QcF QBC QQ QaB.
Import QpN QiN QTA Qaj QaQ QeZ QaT Qde Qa0 Qy7 QjJ QCJ QRY Qat Qae Qwr.
Import Qau QaJ Qpl Qby QZ Qfu QcU Qap.
Import ffi.
Import QCB Qde Qb1K Qb1M Qb1Z Qdc QaM Qcq Qh5 Qmv Qkk Qfu QRD Qas QDG Qa0 Qdq QaT Qbm QpZ Qkv Qb5 QJq Qe2.
Import Q8w Qht QbLN QbLO QbLP Qawo QdO QEf QGd Q2U Qat Qpl Qa9 Qau Qae QJ QZ Qad Qab QQ QT QU QaQ.
Import QBC QaJ QKz Qax3 Qek Q0I QbLQ QcU QpN QbLR QbLS QTp Qlq QlO QbLU Q8c QcF QtS QRV.
Import pan_commonProps.
Import Qaz Qe2 Qas Qkv QcF Qat Qp9 Qfi QfS QaT QWh QaQ Qcq Qb5 QdO QZ QT QU QiN QQ Qab QJ QaJ Qau Qae Qad Qbm Qdq Qa0 Qa9 QlO QCf Qpl QMF.
Import QTp Qlq.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
    Theorem Yfpr {F}(s t:state 64 F)(X:word 64->N->Prop)child r hp a ret bs pl rows n bo arr tx log buf cell dir floor packet(endp:word 64)msg fence first owns:mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yl s child 168=Word(Yo r) ->Ya s(strlit "addr")a ->YaT s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Yaw r<=24 ->aligned 3 a ->w2n a+24<=w2n hp ->Yau(fun b len=>b=a/\len=24)r ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->Yl s msg 152=Word(Yo r) ->YwK s bs pl rows n bo arr tx log buf cell dir floor packet(w2n endp-w2n packet)msg fence first owns X ->YbA s msg ->Yj7 s bs tx msg owns X -> (forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ix)) ->YaB s hp ix ->forall b n0,YV ix b n0 ->X b n0) ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->exists z:state 64 F,mapped z/\Yx t=Yx z/\memaddrs t=memaddrs z/\be t=be z/\ (YwK z bs pl rows n bo arr tx log buf cell dir floor packet(w2n endp-w2n packet)msg fence first owns X/\YbA z msg) /\ (forall b len a0,owns b len ->YD b len a0 ->memory z a0=memory s a0) /\ (exists h0 top target arrays,Yn s h0/\Ybl s h0 target/\Yn z top/\Yo target=Yo r/\ YaT z top(Yd7 target arrays) /\(Yd7 target arrays=target \/w2n h0<=w2n(array_keys arrays))).
Proof.
intros M Ev Slot Ha Tr H Al Lim Bytes Aa Ka Ap Run S152 Scan Ix Cov IxCov Bo To Fo.
destruct warm_address_facts as(Bd&Tset).
rewrite Bd in Run.
pose proof(fun Hf=>YaG _ _ s t ret Hf Run)as RS;destruct(RS eq_refl)as(u&Call&Rt).
destruct(call_none _ _ s u Call)as(b&ls&rt&v&z&En&Body&Eu).
destruct(YdG s(strlit "htab_set")_ b ls rt _ _ _ 0%nat(strlit "t") (panLang.Load One(Op asm.Add[Var Global(strlit "ev");panLang.Const(n2w 168)]))(proj1 M)En Tset eq_refl eq_refl)as(tab& -> &Etab&Ht).
destruct(YdG s(strlit "htab_set")_ _ ls rt _ _ _ 1%nat(strlit "key")(Var Local(strlit "addr"))(proj1 M)En Tset eq_refl eq_refl)as(kw&_&Ek&Hk).
destruct(YdG s(strlit "htab_set")_ _ ls rt _ _ _ 2%nat(strlit "value")(panLang.Const(n2w 1))(proj1 M)En Tset eq_refl eq_refl)as(vw&_&_&Hv).
cbn[eval lookup_kvar]in Ek;unfold Ya in Ha;rewrite Ha in Ek;injection Ek as<-.
assert(Etr:tab=Yo r).
{ pose proof(Yecr s _ child 168 tab Ev Etab)as Sl;rewrite Slot in Sl;injection Sl as E0;exact(eq_sym E0). }
subst tab.
set(e2:=set_locals ls(dec_clock s))in*.
assert(Me2:mapped e2)by exact M.
assert(Tr2:YaT e2 hp r)by exact(Yh6 s e2 hp r eq_refl eq_refl eq_refl Tr).
assert(H2:Yn e2 hp)by exact H.
pose proof(YgH(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(panLang.Const(n2w 0)))eq_refl u t _ ltac:(rewrite Eu;exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)(proj1 M)))Rt)as Dt.
destruct(evaluate_invariants _ _ _ _ Body)as(Dz&_&Bz&_).
destruct(evaluate_invariants _ _ _ _ Rt)as(Dt' &_&Bt' &_).
assert(Mt:memory t=memory z)by(pose proof(f_equal fst Dt)as E0;cbn in E0;rewrite E0,Eu;reflexivity).
assert(Gt:globals t=globals z)by(pose proof(f_equal snd Dt)as E0;cbn in E0;rewrite E0,Eu;reflexivity).
assert(Dmt:memaddrs t=memaddrs s)by(rewrite Dt',Eu;exact Dz).
assert(Bmt:be t=be s)by(rewrite Bt',Eu;exact Bz).
assert(Strong:forall h target,Yn e2 h ->Ybl e2 h target ->Yo target=Yo r ->YaT e2 h target/\YpU(Yo target)h(array_keys(table_arrays_at target))(array_nodes(table_arrays_at target)) (array_order(table_arrays_at target))(Yde(table_arrays_at target))(table_stride target)a(Yaw target)).
{ intros h target Hh Rt0 Ad.
assert(Eh:h=hp)by(unfold Yn in Hh,H2;rewrite H2 in Hh;injection Hh as ->;reflexivity);subst h.
assert(Et:target=r)by exact(eq_sym(Yba e2 hp hp r target(proj1 Tr2)Rt0(eq_sym Ad)));subst target.
split;[exact Tr2|exact(Yecq hp r a 3 Aa ltac:(cbn;lia)ltac:(cbn;lia)Ap)]. }
destruct(Yz2 s e2 bs pl rows n bo arr tx log buf cell dir floor packet(w2n endp-w2n packet)msg fence first owns M eq_refl eq_refl eq_refl eq_refl Fo(conj(YdV s bs pl rows n bo arr tx log buf cell dir floor packet(w2n endp-w2n packet)msg fence first owns _ Scan)Ix))as(_&Ix2).
pose proof(YexK s e2 bs pl rows n bo arr tx log buf cell dir floor packet endp msg fence first hp hp owns X M Scan H H2 Al(conj(N.le_refl _)Lim)Cov IxCov(fun k _=>eq_refl)eq_refl eq_refl(fun b0 n0 a0 _ _=>eq_refl))as Scan2.
destruct(Yfpg e2 z X bs pl rows n bo arr tx log buf cell dir floor packet(w2n endp-w2n packet)msg fence first(Yo r)a vw v owns Scan2 Ix2 Bo To Fo S152 Strong Me2 Ht Hk Hv Body)as(ScIx&Frame&Moved).
exists z;split;[exact(conj(eq_trans(evaluate_code_invariant _ _ _ _ Body)(proj1 M))(eq_trans Dz(proj2 M)))|].
split;[unfold Yx;rewrite Mt,Gt;reflexivity|split;[exact(eq_trans Dmt(eq_sym Dz))|split;[exact(eq_trans Bmt(eq_sym Bz))|]]].
split;[exact ScIx|split;[exact Frame|]].
destruct Moved as(h0&top&target&arrays&Hh0&Rd0&Ht0&At0&Tt0&Or0).
exists h0,top,target,arrays;split;[exact Hh0|split;[exact(Yv5 e2 s h0 target eq_refl Rd0)|split;[exact Ht0|split;[exact At0|split;[exact Tt0|exact Or0]]]]].
Qed.
End QbLe.
Module QbLf.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qat Qa9 Qau Qmv Qae QZ QJ Q8O QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QT Qae Qab QJ Qat Qau Qjy QZ Qaa Qdq Qbm.
Import alignment.
Import Qaa.
Import words.
Import QT QJ QaM Qdc ProtectedGlobal.
Import Parameters.
Import Qhy QaX Qae.
Import SourceSemantics.
Import Qbm QaT QZ QhI QbY Qab Qat QfS Qa0 Qa9 Qbi QaD QaJ Qae Qaa Qbh Qau Qap QcF.
Import asm.
Import Qk2 Qlc.
Import list.
Import alist.
Import Base.
Import QT QaQ Qap.
Import Qaa QZ QeG QaH FrameIterationWork QJ Qab QaD.
Import Qby ProtectedGlobal Qae.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QaJ QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC Qau Qa0 Qbm QaT Qbi Qat QMa QaM Qhy QaX QhI QbY Qa9 Qdq QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QtV QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import Qf9 QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae QZ Qef.
Import Classical.
Import QJ QbX Qkm Qe0 Qqb.
Import Qqf Qbm QD2 QpM QME Qbe QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import SiteTracker.
Import Qab QcF Qbi.
Import QiN QTA QaQ QaT Qa0 QjJ QCJ QRY Qat Qae Qwr.
Import Qau QaJ Qby Qbh QaD QZ Qaa Qap.
Import ffi.
Import QCB Qb1K Qb1N Qb1M Qb1c Qb1Z Qdc QaM Qh5 Qmv Qas Qaa Qa0 Qbi Qdq QaT Qbm Qb5.
Import QdO Qat Qa9 Qbh Qau Qae QJ QZ Qab QT QaQ.
Import QaJ QaD QcC QTp QlO QcF.
Import pan_commonProps.
Import Qas QfS Qb5 QaD QT QiN Qab.
Import QlO QCf.
Import QdO QaJ Qbh QaT Qa0 Qbi QcF Qae QaQ Qau QZ QcC QMF Qdq Qbm QSw Qaa.
Import SiteTracker ProtectedGlobal Qmv QJ Qa9 Qat.
Import Q0l QTp.
Open Scope N_scope.
  Lemma Yfps {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(X Y:word 64->N->Prop):YwK s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->(forall b len,X b len ->Y b len) ->YwK s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns Y.
Proof.
intros(Tables&h0&parts&records&zones&old&fresh&index&H0&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Heat0&DirCover) &IX)Sub.
split;[exact Tables|exists h0,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);split;[split;[exact Heat0|intros b len P;exact(Sub b len(DirCover b len P))]|exact IX].
Qed.
Import Qdq Qbm QcF Qbh QSw.
  Lemma Yfpt {F}(s z:state 64 F)(bs tx msg fence first:word 64)(owns X:word 64->N->Prop)(hp:word 64)old fresh warm target moved(top:word 64):Yn s hp ->List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->List.Forall2(YaU s msg)message_access_rows warm ->Ydn s hp owns((old++fresh)++warm) ->Yj7 s bs tx msg owns X ->w2n bs+80<=w2n hp ->w2n tx+72<=w2n hp ->w2n fence<=w2n msg ->w2n msg+176<=w2n first ->w2n first<=w2n hp ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) -> (forall b len a,owns b len ->YD b len a ->memory z a=memory s a) ->List.In target((old++fresh)++warm) ->Yn z top ->Ybl z top moved ->Yo moved=Yo target -> (forall base bytes cell,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->Yau(fun c k=>c=base/\k=bytes)target ->YD base bytes cell ->memory z cell=memory s cell) ->Yj7 z bs tx msg owns(fun b len=>X b len \/YV moved b len).
Proof.
intros Hp B T W G Cover Bsh Txh FM MF Fh Ob Ot Of Frame It Ht Rm Am Keep.
pose proof(w2n_lt hp)as HL.
apply(Yez3 s z bs tx msg owns hp old fresh warm X _ Hp B T W G Cover(fun b len P=>or_introl P)).
- intros spec I.
assert(Off:record_offset spec+8<=80)by(apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity]).
unfold Yl;apply(Frame bs 80 _ Ob);unfold YD;rewrite Yq by lia;lia.
- intros spec I.
assert(Off:record_offset spec+8<=72)by(unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity||(vm_compute;discriminate)).
unfold Yl;apply(Frame tx 72 _ Ot);unfold YD;rewrite Yq by lia;lia.
- intros spec[<-|[<-|[]]];unfold Yl;apply(Frame fence(w2n first-w2n fence)_ Of);unfold YD;change(record_offset _)with 152||change(record_offset _)with 160;rewrite Yq by lia;lia.
- intros r q top' Ir Ht' Rq Aq.
destruct(classic(Yo r=Yo target))as[E|NE].
+right;assert(Eq:q=moved).
{ unfold Yn in Ht,Ht';rewrite Ht in Ht';injection Ht' as<-.
exact(Yba z top top q moved Rq Rm(eq_trans Aq(eq_trans E(eq_sym Am)))). }
subst q;intros b len S;right;exact S.
+left;destruct(proj1 G r Ir)as((Base&Wd&Wide&Rep) &_).
apply(YIe s z hp top' r q(conj Base(conj Wd(conj Wide Rep)))Rq Aq).
intros a C;destruct(YcE s hp _ _ _ _ Rep Base Wide(Yo r)88(or_introl(conj eq_refl eq_refl)))as(H88&_&Hh).
apply(Keep(Yo r)88 a H88 ltac:(lia)Hh);[|exact C].
intros b' n' c k(-> & ->)Sg.
exact(proj2 G target r It Ir(fun E=>NE(eq_sym E))(Yo r)88 c k(or_introl(conj eq_refl eq_refl))Sg).
Qed.
Import QcC.
  Lemma Yfpu {F}(s z:state 64 F)(hp top:word 64)ix0 moved(X:word 64->N->Prop):Yn s hp ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ix0)) ->YaB s hp ix0 -> (forall ix,FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ix)) ->YaB s hp ix ->forall b n,YV ix b n ->X b n) ->FLOOKUP(globals z)(Yag false)=FLOOKUP(globals s)(Yag false) ->YRc s z(Yo ix0) ->Yn z top ->forall ix,FLOOKUP(globals z)(Yag false)=Some(ValWord(Yo ix)) ->YaB z top ix ->forall b n,YV ix b n ->X b n \/YV moved b n.
Proof.
intros H G0 R0 IxCov Gz Hd Ht ix Gix Rix b n Sg.
rewrite Gz,G0 in Gix;injection Gix as Ea.
assert(E:ix=ix0)by exact(YIe s z hp top ix0 ix(YaQ s hp ix0 R0)(YaQ z top ix Rix)(eq_sym Ea)Hd).
subst ix;left;exact(IxCov ix0 G0 R0 b n Sg).
Qed.
Import Qat.
  End QbLf.
Module QbLg.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QKD QRD QdY Qat Qa9 Qmv QU Qad Qae QQs QQ QJ Qjy QaV Q8O QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qs2 QjR QaJ Qab QN QJ Qy4 QbEy.
Import alist.
Definition Yfpv {F}(en:state 64 F)written second:=forall hp a b,Yn en hp ->Yeq en hp(Yur YnM written) [auth_row written a;auth_row second b] ->exists dest,Ya en(strlit "t")(Yo dest) /\ Ybl en hp dest/\ forall row,List.In row[auth_row written a;auth_row second b] ->Yau(YV row)dest.
Theorem Yfpw {F}(s t:state 64 F)xs body ls rt out written second hp a b:mapped s ->w2n written<=w2n second ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Yeq s hp(Yur YnM written)[auth_row written a;auth_row second b] ->QJ.entry_call s(strlit "htab_set")xs body ls rt ->Yfpv(set_locals ls(dec_clock s))written second ->evaluate(body,set_locals ls(dec_clock s))=(out,t) ->Yah out ->exists top,Yn t top/\aligned 3 top/\w2n top<=w2n Yy/\ Yeq t top(Yur YnM written)[auth_row written a;auth_row second b].
Proof.
intros M Order H A Cap Group Enter Layout Run Good.
pose proof Enter as(vs&Av&_).
destruct warm_address_facts as(_&Fn).
destruct(QbEy.entry3 s _ _ _ _ _ _ vs body ls rt(proj1 M)Fn Av Enter)as(tab&key&val& -> & -> &Loc).
set(e:=set_locals ls(dec_clock s))in*.
destruct(YcOd e t out(proj1 M)Run Good)as(rv& ->).
assert(Gr:Yeq e hp(Yur YnM written)[auth_row written a;auth_row second b]).
{ apply(YyO s e hp hp _ _ Group ltac:(lia)eq_refl eq_refl);reflexivity. }
destruct(Layout hp a b H Gr)as(dest&T&Ready&Peers).
assert(K:Ya e(strlit "key")key)by(unfold e,Ya;rewrite Loc;reflexivity).
assert(V:Ya e(strlit "value")val)by(unfold e,Ya;rewrite Loc;reflexivity).
destruct(YIQ(w2n hp)e t _ M(ex_intro _ hp(conj H(conj(N.le_refl _)Cap)))Run Logic.I)as(top&Pt&Size).
destruct(Y2t e t _ M(ex_intro _ hp(conj H A))Run Logic.I)as(h&P&Al);rewrite Pt in P;injection P as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exists top;split;[exact Pt|split;[exact Al|split;[exact(proj2 Size)|]]].
apply(YyO e t hp top _ _ Gr(proj1 Size)D B).
intros row base n cell I Seg Inside;destruct(proj1(proj1 Gr row I))as(Base&Width&Wide&Contents).
destruct(Yh1 e hp _ _ _ _ Contents Base Wide base n Seg)as(L&Len&Hi).
assert(Apart:Yau(fun c k=>c=base/\k=n)dest)by(intros c k x m(-> & ->)Part;exact(Peers row I _ _ _ _ Seg Part)).
exact(Ylk e t hp dest key val rv Ready H Cap M T K V Run base n cell L Len Hi(proj1(YfV _ _)Apart base n(conj eq_refl eq_refl))Inside).
Qed.
Theorem Yfpx {F}(s t:state 64 F)xs body ls rt out written second:mapped s ->w2n written<=w2n second ->Yjf s written second ->QJ.entry_call s(strlit "htab_set")xs body ls rt ->Yfpv(set_locals ls(dec_clock s))written second ->evaluate(body,set_locals ls(dec_clock s))=(out,t) ->Yah out ->Yjf t written second.
Proof.
intros M Order(hp&a&b&H&A&Cap&Gr)Ent Layout E Good.
destruct(Yfpw s t xs body ls rt out written second hp a b M Order H A Cap Gr Ent Layout E Good)as(top&Pt&Al&Size&Rows);exists top,a,b;auto.
Qed.
End QbLg.
Module QbLh.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QyN QQs Qbf Qae QnC QJ SiteTracker Qe0 Qav Qca QF4 Qb1Z QQ QT.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QKD Qmv Qat Qa9.
Import QbJX Qf5 Qdx Qab QHK QpI QbK3 QbLg QbIk Qb4R QCa QoG QaV Q8O.
Definition account_query f:=existsb(fun k=>bool_decide(f=strlit k))["account_exists";"validate_authorization_checks";"get_pre_state_account";"get_account"].
Definition Yfpy f:=bool_decide(f=strlit "htab_set") ||bool_decide(f=strlit "get_code") ||bool_decide(f=strlit "ws_get_account_optional").
Definition Yfpz f:=arithmetic_reader 8 f||bool_decide(f=strlit "acct_empty")||Yfpy f.
Fixpoint query_check(depth:nat)f:bool:=match depth with|O=>Yfpz f|S d=>Yfpz f||Yfm YmL(query_check d)(bodyof f)end.
Example Yfq0:forallb(query_check 5)(map strlit["account_exists";"validate_authorization_checks";"get_pre_state_account";"get_account"])=true.
Proof. vm_compute;reflexivity. Qed.
Definition Yfq1 {F} root(en:state 64 F)written second:= (forall u,reached root en(Yh guestFn_htab_set)u ->Yfpv u written second) /\ (forall u hp a b,reached root en(Yh guestFn_get_code)u ->Yn u hp ->Yeq u hp(Yur YnM written)[auth_row written a;auth_row second b] ->YflS u written second a b) /\ (forall u t hp cell out,reached root en YxB u ->Yjf u written second ->Yn u hp ->w2n written<=w2n cell ->w2n cell+8<=w2n hp ->evaluate(YxB,u)=(out,t) ->Yah out ->memory t cell=memory u cell).
Lemma Yfq2:bodyof(strlit "acct_empty")=Yh guestFn_acct_empty.
Proof. vm_compute;reflexivity. Qed.
Lemma Yfq3:bodyof(strlit "htab_set")=Yh guestFn_htab_set.
Proof. vm_compute;reflexivity. Qed.
Lemma Yfq4:bodyof(strlit "get_code")=Yh guestFn_get_code.
Proof. vm_compute;reflexivity. Qed.
Lemma Yfq5:bodyof(strlit "ws_get_account_optional")=Yh guestFn_ws_get_account_optional.
Proof. vm_compute;reflexivity. Qed.
Lemma Yfq6 {F}(e t:state 64 F)written second r:mapped e ->w2n written<=w2n second ->Yjf e written second ->evaluate(Yh guestFn_acct_empty,e)=(r,t) ->Yah r ->Yjf t written second.
Proof.
intros Me Order Pe Run Good;destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
- pose proof Pe as(hp&a&d&H&A&Cap&_);destruct(Y5f(w2n hp)e t _ Me(ex_intro _ hp(conj H(conj(N.le_refl _)Cap)))Run Logic.I)as(top&Pt&Size);destruct(Y5e e t _ Me(ex_intro _ hp(conj H A))Run Logic.I)as(h&Ph&Al);rewrite Pt in Ph;injection Ph as<-;destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Bt&_);exact(Ywj e t written second hp top Pe H Pt Al Size Dom Bt(fun a _ Hi=>YZZ e t hp rv Me H Cap Run a ltac:(lia))Order).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YcDn(strlit "EvmErr")err(Yh guestFn_acct_empty,e)t Run)as(label&ex&v&At& -> &_).
pose proof(YaR YcMz YpA dispatch_nonfee_closed(Yh guestFn_acct_empty)e(Raise(strlit "EvmErr")ex)v(proj1 Me)ltac:(vm_compute;reflexivity)At)as Bad;discriminate Bad.
Qed.
Lemma Yfq7 {F}(e t:state 64 F)written second r:mapped e ->w2n written<=w2n second ->Yjf e written second -> (forall hp a d,Yn e hp ->Yeq e hp(Yur YnM written)[auth_row written a;auth_row second d] ->YflS e written second a d) ->evaluate(Yh guestFn_get_code,e)=(r,t) ->Yah r ->Yjf t written second.
Proof.
intros Me Order Pe Codes Run Good;destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
- destruct Pe as(hp&a&d&H&A&Cap&Gr).
exact(YflU e t hp written second a d rv Me Order H A Cap Gr(Codes hp a d H Gr)Run).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YcDn(strlit "EvmErr")err(Yh guestFn_get_code,e)t Run)as(label&ex&v&At& -> &_).
pose proof(YaR YcMz YpA dispatch_nonfee_closed(Yh guestFn_get_code)e(Raise(strlit "EvmErr")ex)v(proj1 Me)ltac:(vm_compute;reflexivity)At)as Bad;discriminate Bad.
Qed.
End QbLh.
Module QbLi.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QKD Qat Qa9 Qmv QU Qae QQs QJ Qjy Q8O Qav QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qab QN QJ Qaf.
Import alist.
Import QbLg QbLh Qkl QcT Ql1 QhA Qdt QbJU QaR Qa0 Qbm Qaxq QaT QU Qca Qaq.
Definition Yfq8:=[block_reads;QhA.Yt1;transaction_code].
Definition Yfq9(p:prog 64):=match p with|Call _ f args|DecCall _ _ f args _=>YJi f&&negb(existsb(fun k=>YcOU k args)Yfq8) |_=>false end.
Definition YfqA:=map strlit["account_exists";"validate_authorization_checks";"get_pre_state_account";"get_account"].
Definition YfqB:=Eval vm_compute in grow_preparation 14 YfqA.
Definition YfqC f:=existsb(fun k=>bool_decide(f=k))YfqB.
Definition YfqD f:=excludes_site Yfq9 YfqC(bodyof f) &&excludes_site(Yiw YGh(fun _=>false))(fun _=>true)(bodyof f) &&negb(YGh(bodyof f)).
Example query_origin_quote:forallb(YaD Yfq9 YfqC)(functions guestAst)=true/\ forallb YfqD YfqA=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YfqE {F} f(en v:state 64 F):account_query f=true ->code en=Yi ->reached(bodyof f)en(Yh guestFn_htab_set)v ->exists field holder tab key,List.In field Yfq8/\YF7 v field holder tab key.
Proof.
intros Q C At;unfold account_query in Q;apply existsb_exists in Q as(k&K&Eq);apply bool_decide_spec in Eq;subst f.
assert(In:List.In(strlit k)YfqA)by(now apply in_map).
pose proof(proj1(forallb_forall _ _)(proj2 query_origin_quote)_ In)as Checks.
unfold YfqD in Checks;repeat rewrite Bool.andb_true_iff in Checks;destruct Checks as((Exclude&NoParents) &Off).
apply Bool.negb_true_iff in Off.
destruct setter_incoming_checked as(Decl&Parents).
destruct(Ygm YGh(fun _=>false)YJi Decl Parents(bodyof(strlit k))en v(Yh guestFn_htab_set)C NoParents Off At eq_refl)as(site&x&V&_& [Bad|(fn&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(YaR _ _(proj1 query_origin_quote)_ _ _ _ C Exclude V)as Good.
assert(M:existsb(fun d=>YcOU d args)Yfq8=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];change(negb(existsb(fun d=>YcOU d args)Yfq8)=false)in Good;now apply Bool.negb_false_iff in Good. }
apply existsb_exists in M as(field&I&Arg);rewrite(YcOW _ _ Arg)in Enter.
destruct(YCt x field _ ls rt(YN _ _ C _ _ V)Enter)as(_&h&tab&key&Fields&_).
exists field,h,tab,key;auto.
Qed.
Definition YfqF {F}(en:state 64 F)written second:=forall hp a d,Yn en hp ->Yeq en hp(Yur YnM written)[auth_row written a;auth_row second d] ->exists bs tx msg fence first owns,Y7 en bs tx msg fence first owns/\ forall row,List.In row[auth_row written a;auth_row second d] ->forall c k,YV row c k ->exists b n,owns b n/\w2n b<=w2n c/\w2n c+k<=w2n b+n.
Theorem YfqG {F} f(en v:state 64 F)written second:account_query f=true ->code en=Yi ->reached(bodyof f)en(Yh guestFn_htab_set)v ->YfqF v written second ->Yfpv v written second.
Proof.
intros Q C At Reg hp a d Heap Group.
destruct(Reg hp a d Heap Group)as(bs&tx&msg&fence&first&owns&Tables&Cover).
destruct(YfqE f en v Q C At)as(field&holder&tab&key&Member&Fields).
pose proof Tables as(h&os&fs&ws&_&_&_&_&_&_&_&_&Bs&Ts&_).
assert(Slot:YeK8 v bs tx msg tab/\Ya v(strlit "t")tab).
{ destruct Member as[<-|[<-|[<-|[]]]];destruct Fields as(G&Dom&Slot&T&_);split;try exact T.
- rewrite Bs in G;injection G as<-;exists bs,(block_rows++[YaL]),YaL;split;[auto|split;[apply List.in_or_app;right;now left|exact(conj Dom Slot)]].
- rewrite Ts in G;injection G as<-;exists tx,tx_rows,(Build_record_table 8 20 24 32);split;[right;left;auto|split;[cbn;tauto|exact(conj Dom Slot)]].
- rewrite Ts in G;injection G as<-;exists tx,tx_rows,(Build_record_table 40 52 56 8);split;[right;left;auto|split;[cbn;tauto|exact(conj Dom Slot)]]. }
destruct Slot as(Slot&T).
destruct(YfjQ v bs tx msg fence first owns tab Tables Slot)as(h0&dest&H&_&Addr&Ready&Away).
unfold Yn in H,Heap;rewrite Heap in H;injection H as<-.
exists dest;split;[now rewrite Addr|split;[exact Ready|]].
intros row I c k x len Seg Part;destruct(Cover row I c k Seg)as(b&n&O&Low&High).
destruct(Away b n x len O Part);[left|right];lia.
Qed.
End QbLi.
Module QbLj.
Import Base.
Import words.
Import panSem.
Import string.
Import mlstring.
Import finite_map.
Import Qbh Qab Qau QMF QaR Qat QcC QcF QaT Qae QJ Qa9 QaQ.
Open Scope N_scope.
Import Qb8d QVk QbLi QKD QQs Qmv Qa9.
  Lemma YfqH {F}(s:state 64 F)hp bs tx msg fence first region X peers:Y7 s bs tx msg fence first region ->Yj7 s bs tx msg region X ->Yn s hp ->(forall peer,List.In peer peers ->YaB s hp peer/\Yau X peer) ->Y7 s bs tx msg fence first(Yop region peers).
Proof.
intros(h&os&fs&ws&Ptr&A&Cap&Bs&Tx&Fence&Msg&Top&Bg&Tg&Block&Fresh&Warm&Gr&ND&Bounds)Cover H Peers.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
exists hp,os,fs,ws;do 13(split;[assumption|]);split;[|split;[exact ND|]].
- split;[|exact(proj2 Gr)];intros row I;pose proof(proj1 Gr row I)as(R&Old).
split;[exact R|];intros c k b n[O|(peer&J&Seg)]Part;[exact(Old c k b n O Part)|].
destruct(Peers peer J)as((Low&_&Wide&Live) &Away).
destruct R as(L&_&Stride&Values).
destruct(YcE s hp _ _ _ _ Values L Stride b n Part)as(_&Mn&Fit).
destruct(Yh1 s hp _ _ _ _ Live Low Wide c k Seg)as(_&Mk&_).
assert(Sep:YU b n c k).
{ apply(Yf03 b c n k X);[lia|pose proof(w2n_lt hp);lia|lia| |intros p len O;exact(Away p len c k O Seg)].
intros a Cell;eapply(Cover hp os fs ws H Block Fresh Warm Gr);right;right;right;exists row,b,n;auto. }
destruct Sep;unfold YU;auto.
- intros b n[O|(peer&J&Seg)];[exact(Bounds b n O)|].
destruct(proj1(Peers peer J))as(L&_&W&Contents).
exact(Yh1 s hp _ _ _ _ Contents L W b n Seg).
Qed.
Theorem YfqI {F}(s:state 64 F)written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra:Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns s extra ->forall hp a d,Yn s hp ->Yeq s hp(Yur YnM written)[auth_row written a;auth_row second d] ->Y7 s bs tx msg fence first(Yop owns[auth_row written a;auth_row second d]).
Proof.
intros(h&a0&d0&X&H&A&Cap&Group&Bounds&Below&Cover&Scan&_)hp a d Ptr Pair.
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
assert(Same:forall p q,YaB s hp p ->YaB s hp q ->Yo p=Yo q ->p=q).
{ intros p q P Q;exact(Yba s hp hp p q(YaQ _ _ _ P)(YaQ _ _ _ Q)). }
pose proof(Same _ _(proj1(proj1 Group _(or_introl eq_refl))) (proj1(proj1 Pair _(or_introl eq_refl)))eq_refl)as E.
pose proof(Same _ _(proj1(proj1 Group _(or_intror(or_introl eq_refl)))) (proj1(proj1 Pair _(or_intror(or_introl eq_refl))))eq_refl)as D.
rewrite E,D in Group.
apply(YfqH s hp bs tx msg fence first owns X _(proj1 Scan)Cover Ptr).
intros peer I;destruct(proj1 Group peer I)as(R&Apart);split;[exact R|].
intros c k b len O Seg;exact(Apart c k b len(or_introl O)Seg).
Qed.
Lemma YfqJ {F}(s:state 64 F)written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra:Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns s extra ->YfqF s written second.
Proof.
intros Layout hp a d Ptr Pair;exists bs,tx,msg,fence,first,(Yop owns[auth_row written a;auth_row second d]);split.
- exact(YfqI s written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra Layout hp a d Ptr Pair).
- intros peer I c k Seg;exists c,k;split;[right;exists peer;auto|lia].
Qed.
Lemma YfqK {F}(s:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)buf size len:Y7 s bs tx msg fence first owns ->owns buf size ->24<=len<=size ->Y7 s bs tx msg fence first(fun b n=>owns b n \/(b=buf/\n=len)).
Proof.
intros(h&os&fs&ws&Ptr&A&Cap&Bs&Tx&Fence&Msg&Top&Bg&Tg&Block&Fresh&Warm&Gr&ND&Bounds)Own Fit.
exists h,os,fs,ws;do 13(split;[assumption|]);split;[|split;[exact ND|]].
- split;[|exact(proj2 Gr)];intros row I;destruct(proj1 Gr row I)as(R&Away);split;[exact R|].
intros b n c k[O|(-> & ->)]Seg;[exact(Away b n c k O Seg)|].
specialize(Away buf size c k Own Seg);unfold YU in*;lia.
- intros b n[O|(-> & ->)];[exact(Bounds b n O)|specialize(Bounds buf size Own);lia].
Qed.
End QbLj.
Module QbLk.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbJO QbJ5 QyN QcK Qq3 SiteEm SiteTracker Qca QJ Qaf QT QN QnC.
Open Scope N_scope.
Local Opaque evaluate.
Import QbJQ.
Import Qe0.
Definition account_mark(p:prog 64):=match p with|panLang.Call _ f(panLang.Load One(Op asm.Add[Var Global g;Const off])::_) |DecCall _ _ f(panLang.Load One(Op asm.Add[Var Global g;Const off])::_)_=>bool_decide(f=strlit "htab_set")&&((bool_decide(g=strlit "bs")&&bool_decide(off=n2w 72))|| (bool_decide(g=strlit "ts")&&bool_decide(off=n2w 8))) |_=>false end.
Definition YfqL:=map strlit["record_pre_state_read";"get_account_optional";"get_pre_state_account_optional"].
Definition YfqM(p:prog 64):=match p with|Seq(Call(Some(_,None))_ _)tail=>forallb(fun x=>negb(account_mark x))(subs tail) |_=>false end.
Example account_mark_owners:forallb(fun p=>negb(account_mark p))(subs YcL)=true/\ forallb(fun g=>existsb(fun k=>bool_decide(g=k))YfqL||forallb(fun p=>negb(account_mark p))(subs(bodyof g)))YSi=true/\ forallb(fun g=>YfqM(bodyof g))YfqL=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YfqN {F} p(e u:state 64 F)site:YfqM p=true ->lreach p e site u ->account_mark site=true ->u=e.
Proof.
destruct p;try discriminate;destruct p1;try discriminate.
lazymatch goal with o:option _|- _=>destruct o as[[dst catch]|];try discriminate;destruct catch;try discriminate end.
intros Check Path Hit;destruct(lreach_seq _ _ _ _ _ Path)as[(-> & ->)|[First|(v&Run&Tail)]];[discriminate| |].
- exact(proj2(YGb _ _ _ _ _ _ First)).
- pose proof(proj1(forallb_forall _ _)Check _(lreach_sub _ _ _ _ Tail))as Bad.
change(negb(account_mark site)=true)in Bad;rewrite Hit in Bad;discriminate.
Qed.
Theorem YfqO {F}(en s:state 64 F)site:code en=Yi ->reached YcL en site s ->account_mark site=true ->exists g,In g YfqL/\reached YcL en(bodyof g)s.
Proof.
intros C Visit Mark;destruct account_mark_owners as(No&Class&Heads);destruct delegation_update_scope as(A&B&_).
pose(YfjD:=fun f I=>YsY f YSi(proj1(forallb_forall _ _)A f I)).
pose(child_member:=fun g f Ig I=>YsY f YSi(proj1(forallb_forall _ _) (proj1(forallb_forall _ _)B g Ig)f I)).
destruct(YOu _ _ _ _ Visit)as[L|(p&u&g&xs&b&ls&sh&Prior&Here&Enter&L)].
- pose proof(proj1(forallb_forall _ _)No _(lreach_sub _ _ _ _ L))as Bad;change(negb(account_mark site)=true)in Bad;rewrite Mark in Bad;discriminate.
- assert(Ig:In g YSi).
{ destruct(YdiV YcL en YSi C YfjD child_member _ _ Prior)as[P|(f&If&Ip)].
- exact(YfjD g(YK4 _ _ _ _(lreach_sub _ _ _ _ P)Here)).
- exact(child_member f g If(YK4 _ _ _ _ Ip Here)). }
pose proof(Ybz _ _ _ _ _ _ _ _ _ Prior Here Enter)as Inside.
pose proof(entry_body _ _ _ _ _ _(YN _ _ C _ _ Prior)Enter)as Body.
pose proof(proj1(forallb_forall _ _)Class _ Ig)as K;apply orb_true_iff in K as[K|K].
+apply existsb_exists in K as(g' &Ig' &Eq);apply bool_decide_spec in Eq;subst g'.
pose proof(proj1(forallb_forall _ _)Heads g Ig')as Head;subst b.
pose proof(YfqN _ _ _ _ Head L Mark)as ->;exists g;auto.
+subst b;pose proof(proj1(forallb_forall _ _)K _(lreach_sub _ _ _ _ L))as Bad;change(negb(account_mark site)=true)in Bad;rewrite Mark in Bad;discriminate.
Qed.
End QbLk.
Module QbLl.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbd QbJ5 QbJ9 QbLk QyN Qb1Z Qav QJ QN QT Qca SiteTracker.
Definition YfqP(p:prog 64):=match p with|Dec a _ _(Dec n _ _(Dec i _ _ _))=>bool_decide(a=strlit "auths") &&bool_decide(n=strlit "n") &&bool_decide(i=strlit "i") |_=>false end.
Definition reader_entry(p:prog 64):=match p with|Seq a _=>account_mark a|DecCall x _ f[Var Local k;Var Global empty;Const _]_=>bool_decide(x=strlit "eq") &&bool_decide(f=strlit "memeq") &&bool_decide(k=strlit "code_hash") &&bool_decide(empty=strlit "empty_code_hash") |_=>false end.
Definition YfqQ:=Eval vm_compute in fwd_iter 24(map strlit["htab_new";"htab_set";"u256_is_zero"]).
Definition YfqR f:=existsb(fun k=>bool_decide(f=k))YfqQ.
Example reader_gate_checks:forallb(cut_entry YfqP reader_entry YfqR)(functions guestAst)=true/\ YfA YfqP reader_entry YfqR YcL=true/\ forallb(fun g=>negb(YfA YfqP reader_entry YfqR(bodyof g)))YfqL=true/\ YfA YfqP reader_entry YfqR(Yh guestFn_get_code)=false/\ forallb(YaD YfqP Yfi6)(functions guestAst)=true/\ filter YfqP(subs YcL)=[YkE].
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YfqS {F}(en s:state 64 F)body:code en=Yi ->reached YcL en body s -> ((exists g,In g YfqL/\body=bodyof g) \/body=Yh guestFn_get_code) ->exists gate,lreach YcL en YkE gate/\reached YkE gate body s.
Proof.
intros C Visit Reader;destruct reader_gate_checks as(Closed&Init&Acct&Get&Lex&Unique).
assert(Bad:YfA YfqP reader_entry YfqR body=false).
{ destruct Reader as[(g&I& ->)| ->];[|exact Get].
apply negb_true_iff;exact(proj1(forallb_forall _ _)Acct g I). }
destruct(Yfu _ _ _ Closed _ _ _ _ C Init Bad Visit)as(q&gate&On&Pre&Post).
pose proof(Yfi7 YfqP en gate q Lex C Pre On)as Path.
assert(InQ:In q(filter YfqP(subs YcL))).
{ apply filter_In;split;[exact(lreach_sub _ _ _ _ Path)|exact On]. }
rewrite Unique in InQ;destruct InQ as[<-|[]];exists gate;auto.
Qed.
End QbLl.
Module QbLm.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaM QrM Qac6 Qaq QU QeS Qe0 Qbg Qac Q7M Qaj Qbf QJ QN QT SiteTracker QsI QQJ Qeu Qak QeO Quw QQ Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst arithmetic_reader arithmetic_read_only.
Lemma YfqT {F} mark allow target(u:state 64 F)p s: @read_env F allow ->caller_path mark target u p s ->find_read_prefix allow mark p=Some target ->code s=Yi ->Yx u=Yx s.
Proof.
intros Readers Path;induction Path;intros Found C;[reflexivity| | |];cbn[find_read_prefix]in Found;rewrite H in Found;try discriminate Found.
- destruct(arithmetic_read_only allow a)eqn:Read in Found;[|discriminate Found].
rewrite(IHPath Found(eq_trans(evaluate_code_invariant _ _ _ _ H0)C)).
exact(YdJ _ Readers a Read _ _ _ C H0).
- destruct(allow f)eqn:Read in Found;[|discriminate Found].
assert(Cmid:code mid=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ H1);exact C).
rewrite(IHPath Found Cmid);destruct H0 as(vs&Args&Lookup&Tick);rewrite C in Lookup.
exact(Readers f Read _ _ _ _ Lookup(set_locals ls(dec_clock s))_ _ C H1).
Qed.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Example code_mark_scope:first_mark_before_call Ycuk(strlit "htab_set")getcode=Some Ycul/\ allcalls(strlit "htab_set")YJD=[].
Proof. vm_compute;split;reflexivity. Qed.
Theorem YfqU {F}(s u:state 64 F)q args buf:mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=dimword 64 ->lreach getcode s q u ->YJ q(strlit "htab_set")args ->q=Yep 40 "k" /\Ya u(strlit "k")buf/\globals u=globals s/\ memaddrs u=memaddrs s/\be u=be s/\Yeh s u(w2n buf)52.
Proof.
intros M Buf Fit At Here.
destruct(YsW _ _ _ _ _ _ _ _(proj1 code_mark_scope)At Here)as(en&Path&Tail).
pose proof(YfqT _ _ _ _ _ _(Yb3 8)Path(proj1 get_code_read_prefix)(proj1 M))as Data.
pose proof(Ydb _ _ _ _(proj1 M)(YAH _ _ _ _ _ Path))as C.
rewrite(proj1 code_insert_suffix)in Tail.
destruct(YmD _ _ _ _ _ _ _ _ Tail)as[(-> &_)|(b&ls&rt&val&z&En&E&Sh&Rest)].
{ destruct Here as[Bad _];discriminate Bad. }
destruct(lreach_seq _ _ _ _ _ Rest)as[(-> &_)|[Hit|(mid&_&Wrong)]];[contradiction| |].
2:{ pose proof(Ygi _ _ _ _ _ _ Wrong Here)as Bad;rewrite(proj2 code_mark_scope)in Bad;contradiction. }
apply YGb in Hit as(-> & ->).
destruct En as(vs&Args&Lookup&Tick).
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Lookup)as ->.
set(mk:=set_locals ls(dec_clock en))in*.
assert(Sk:FLOOKUP(globals mk)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite(f_equal snd Data:globals en=globals s);exact Buf).
pose proof(YQ6 mk z buf val C Sk Fit E)as ->.
destruct(YjU mk z buf _ C Sk Fit E)as(G&W).
split;[reflexivity|split;[apply YaS|split]].
- change(globals z=globals s);rewrite G;exact(f_equal snd Data).
- split;[exact(eq_trans(proj2(path_mapped _ _ _ _ M(Y8 _ _ _ _ At)))(eq_sym(proj2 M)))|split].
+exact(Quw.reached_byte_order _ _ _ _(Y8 _ _ _ _ At)).
+intros a Away;change(memory z a=memory s a);rewrite(W a Away);change(memory en a=memory s a);now rewrite(f_equal fst Data:memory en=memory s).
Qed.
End QbLm.
Module QbLn.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qsi Qcd Qa6 Qbd QaW Qdf Qag QG Qaf QJ QT QN QY Qaz Qbz.
Open Scope N_scope.
Local Opaque evaluate.
Example destroy_requires_initialization:YfA Yeg ProofBatch0087.Qsi.Y1B ProofBatch0087.Qsi.YfiR(Yh guestFn_destroy_storage)=false.
Proof. vm_compute;reflexivity. Qed.
Theorem YfqV input ctxt s0 k en bs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_destroy_storage)en ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->forall p u,reached(Yh guestFn_destroy_storage)en p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)).
Proof.
intros D start Root G p u Within.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0087.Qsi.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfu _ _ _ Closed _ _ _ _ C Good destroy_requires_initialization Root)as(q&st&Q&At&Path).
pose proof(Yc7 Yeg _ _ _ _ C At Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(initialized_block_key_address input ctxt s0 k st D At)as(base&BG&Key).
pose proof(YN _ _ C _ _ At)as Cs.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Path)),BG in G;injection G as<-.
rewrite(proj2(Yaf _ _ Keeps _ _ _ _ Cs Stable(reached_trans _ _ _ _ _ _ Path Within)));exact Key.
Qed.
End QbLn.
Module QBo.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qcd Qa6 Qdf Qag QG Qaf QJ QQ QT Qaz Qbz QdD Qeq QbCe QbCf QaE QeA Qaw Qah.
Open Scope N_scope.
Local Opaque evaluate.
Theorem YyF input ctxt s0 k st p u bs tx:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yev st ->reached Yev st p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals u)(strlit "ts")=Some(ValWord tx) ->w2n bs+80<=w2n tx ->exists log,w2n(YE bs)+64<=w2n log/\w2n log+YP<=w2n tx/\ FLOOKUP(globals st)(strlit "journal")=Some(ValWord log).
Proof.
intros D start Init At B T Positive.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YN _ _(proj1 M)_ _ Init)as C.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)At)),BG in B;injection B as<-.
destruct(Yyj start st M(Yaa _ _ _ D)Init)as(buf&log&stop& (Buf&J&Cap&Pt) &Pre&Size).
change(FLOOKUP(globals st)sk_key=Some(ValWord buf))in Buf;rewrite Key in Buf;injection Buf as<-.
assert(Floor:YkB(YlB(w2n log+YP))st)by(exists stop;exact(conj Pt Size)).
destruct(YfIQ st _ C Floor(YfIU input ctxt s0 k st D Init)_ _ At)as(w&W&Bound).
rewrite T in W;injection W as<-;exists log;split;[exact Pre|split;[|exact J]].
destruct Bound as[->|Ok];[change(w2n block+80<=0)in Positive;lia|exact Ok].
Qed.
End QBo.
Module QbLo.
Import Base.
Import Ast.
Import QbKd Qbd Qsi.
Example written_after_initialization:YfA Yeg ProofBatch0087.Qsi.Y1B ProofBatch0087.Qsi.YfiR YfnB=false.
Proof. vm_compute;reflexivity. Qed.
End QbLo.
Module QbLp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qag QaW Qdc Qa6 Qbd QQ Qaf QJ QY QG Qbz QdC Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import QbKd QbJ3 QVk QbLj QKD QbJ9 Qmv QbK3 QyN QBo QaR QaE QeA QdD Qeq Qaw Qah Qaz Qcd Qdf Qsi SiteTracker Qdc QQ Qat Qas.
Import QbLo QU.
Local Opaque evaluate Yi guestAst YfA Yfht.
Theorem YfqW {F}(start en gate:state 64 F)written:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcL en ->lreach YcL en YkE gate ->Ya gate(strlit "written")written ->exists st key log,reached QG.entry_call start Yev st/\ reached Yev st YkE gate/\ FLOOKUP(globals st)sk_key=Some(ValWord key) /\FLOOKUP(globals st)(strlit "journal")=Some(ValWord log) /\w2n key+64<=w2n log/\w2n log+YP<=w2n written.
Proof.
intros M Base Root Prefix W;destruct(YfnC start en gate written M Base Root Prefix W)as(pre&At&H&Rest).
destruct ProofBatch0087.Qsi.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 M)Good written_after_initialization At)as(q&st&Q&Visit&Path).
pose proof(Yc7 Yeg _ _ _ _(proj1 M)Visit Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(Yyj start st M Base Visit)as(key&log&stop& (Buf&J&Cap&Top) &Gap&Size).
assert(Floor:YkB(YlB(w2n log+YP))st)by(exists stop;auto).
destruct constructor_heap_checks as(Writers&_).
destruct(Yqf Yfht Yev st pre YfnB(w2n log+YP)Writers(YN _ _(proj1 M)_ _ Visit)(proj1(proj2 initialized_tail_checked))Floor Path ltac:(vm_compute;reflexivity))as(hp&Ptr&Bound&_).
unfold Yn in H;rewrite H in Ptr;injection Ptr as<-.
exists st,key,log;exact(conj Visit(conj(reached_trans _ _ _ _ _ _ Path Rest)(conj Buf(conj J(conj Gap Bound))))).
Qed.
Theorem YfqX input ctxt s0 k en gate written p u bs tx:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YcL en ->lreach YcL en YkE gate ->Ya gate(strlit "written")written ->reached YkE gate p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals u)(strlit "ts")=Some(ValWord tx) ->w2n bs+80<=w2n tx ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)) /\w2n(YE bs)+64<=w2n written/\w2n(YE bs)+64<=w2n tx.
Proof.
intros D start Root Prefix W Here Bs Ts Positive.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
destruct(YfqW start en gate written M(Qaw.Yaa _ _ _ D)Root Prefix W)as(st&key&log&Visit&Path&Buf&J&Gap&Fit).
pose proof(reached_trans _ _ _ _ _ _ Path Here)as Full.
destruct(YyF input ctxt s0 k st p u bs tx D Visit Full Bs Ts Positive)as(j&Lo&Hi&_).
destruct(initialized_block_key_address input ctxt s0 k st D Visit)as(base&BG&Key).
rewrite Key in Buf;injection Buf as<-.
pose proof(YN _ _(proj1 M)_ _ Visit)as C.
rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Full)),BG in Bs;injection Bs as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
rewrite(proj2(Yaf _ _ Keeps _ _ _ _ C Stable Full));split;[exact Key|lia].
Qed.
Definition YfqY {F}(s:state 64 F)written second a d:=exists bs tx msg fence first owns,Y7 s bs tx msg fence first owns/\ (exists bytes,52<=bytes/\owns(YE bs)bytes) /\ forall row,List.In row[auth_row written a;auth_row second d] ->forall c k,YV row c k ->exists b n,owns b n/\w2n b<=w2n c/\w2n c+k<=w2n b+n.
Theorem YfqZ input ctxt s0 k en gate written second p u a d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YcL en ->lreach YcL en YkE gate ->Ya gate(strlit "written")written ->reached YkE gate p u ->YfqY u written second a d ->YflS u written second a d.
Proof.
intros D start Root Prefix W Here(bs&tx&msg&fence&first&owns&Tables& (bytes&Len&Buf) &Cover).
pose proof Tables as(h&os&fs&ws&_&_&_&Pos&_&_&_&_&B&T&_).
destruct(YfqX input ctxt s0 k en gate written p u bs tx D Root Prefix W Here B T Pos)as(Sk&Old&Before).
set(addr:=YE bs).
exists bs,tx,msg,fence,first,(fun b n=>owns b n \/(b=addr/\n=52)),addr.
split;[exact(YfqK u bs tx msg fence first owns addr bytes 52 Tables Buf ltac:(lia))|].
split;[exact Sk|split;[unfold addr;lia|split;[unfold addr;lia|split;[right;auto|]]]].
intros peer I c width Seg;destruct(Cover peer I c width Seg)as(b&n&O&Lo&Hi);exists b,n;auto.
Qed.
End QbLp.
Module QbLq.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaM Qe0 Qbf QJ QN QT SiteTracker QsI QQJ QQ Qbe Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst arithmetic_reader arithmetic_read_only.
Import QbLm Qat QbJ2 Qaq QaR Qae QnC Qau QaT Qby Qas.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QfK QWs Qaz Qmv QQs QbV QdY QKD.
Lemma Yfqa {F}(s t:state 64 F)bs tx msg fence first owns bytes:Y7 s bs tx msg fence first owns ->owns(YE bs)bytes ->52<=bytes ->w2n(YE bs)+52<=w2n tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->Yeh s t(w2n(YE bs))52 ->Y7 t bs tx msg fence first owns.
Proof.
intros Tabs O Len Gap G D B W;pose proof Tabs as(hp&os&fs&ws&H&A&Cap&Bs&Tx&Fence&Msg&Bound&_).
pose proof(Yk3 bs ltac:(lia))as KLow.
destruct(YBr s bs tx msg fence first hp owns Tabs H)as(old&fresh&warm&_&_&_&Group&Frame).
apply(Frame t hp);try solve[unfold Yn;now rewrite G|exact A|lia|now rewrite G|exact D|exact B].
intros a Cell;apply W;destruct Cell as[Old|[New|[Mslot|(r&b&n&I&Seg&Word)]]].
- left;unfold YD in Old;lia.
- right;unfold YD in New;lia.
- right;unfold YD in Mslot;lia.
- pose proof(proj2(proj1 Group r I)_ _ _ _ O Seg)as Apart.
unfold YD in Word;unfold YU in Apart;lia.
Qed.
Lemma Yfqb {F}(s u:state 64 F)ls q xs hp written second a d buf:mapped s ->w2n written<=w2n second ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n written ->lreach getcode s q u ->YJ q(strlit "htab_set")xs ->let e:=set_locals ls(dec_clock u)in Yn e hp ->Yeq e hp(Yur YnM written)[auth_row written a;auth_row second d] ->Yn s hp/\Yeq s hp(Yur YnM written)[auth_row written a;auth_row second d].
Proof.
intros M Order Sk End Lex Call e H Group.
destruct(YfqU s u q xs buf M Sk ltac:(pose proof(w2n_lt written);lia)Lex Call)as(_&_&G&D&B&W).
split;[unfold Yn in*;change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp))in H;now rewrite G in H|].
apply(YyO e s hp hp _ _ Group(N.le_refl _) (eq_sym D)(eq_sym B)).
intros row c n cell I Seg Inside;pose proof(proj1(Ydw e hp row c n(proj1(proj1 Group row I))Seg))as Low.
symmetry;apply W;right;unfold YD in Inside;destruct I as[<-|[<-|[]]];cbn[auth_row Yo]in Low;lia.
Qed.
End QbLq.
Module QbLr.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbJO QbJ5 QyN QcK Qq3 SiteEm SiteTracker Qca QJ Qaf QT QN QnC.
Open Scope N_scope.
Local Opaque evaluate.
Import QbJQ.
Definition Yfqc(p:prog 64):=match p with|panLang.Call _ f(panLang.Load One(Op asm.Add[Var Global g;Const off])::_) |DecCall _ _ f(panLang.Load One(Op asm.Add[Var Global g;Const off])::_)_=>bool_decide(f=strlit "htab_set")&&bool_decide(g=strlit "ts")&&bool_decide(off=n2w 40) |_=>false end.
Example delegated_code_check:forallb(fun p=>negb(Yfqc p))(subs YcL)=true/\ forallb(fun g=>bool_decide(g=strlit "get_code") ||forallb(fun p=>negb(Yfqc p))(subs(bodyof g)))YSi=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yfqd {F} mark(en s:state 64 F)site:forallb(fun p=>negb(mark p))(subs YcL)=true ->forallb(fun g=>bool_decide(g=strlit "get_code") ||forallb(fun p=>negb(mark p))(subs(bodyof g)))YSi=true ->code en=Yi ->reached YcL en site s ->mark site=true ->exists u,reached YcL en(Yh guestFn_get_code)u/\ lreach(Yh guestFn_get_code)u site s.
Proof.
intros No Class C Visit Mark;destruct delegation_update_scope as(A&B&_).
pose(YfjD:=fun f I=>YsY f YSi(proj1(forallb_forall _ _)A f I)).
pose(child_member:=fun g f Ig I=>YsY f YSi(proj1(forallb_forall _ _) (proj1(forallb_forall _ _)B g Ig)f I)).
destruct(YOu _ _ _ _ Visit)as[L|(p&u&g&xs&b&ls&sh&Prior&Here&Enter&L)].
- pose proof(proj1(forallb_forall _ _)No _(lreach_sub _ _ _ _ L))as Bad;change(negb(mark site)=true)in Bad;rewrite Mark in Bad;discriminate.
- assert(Ig:In g YSi).
{ destruct(YdiV YcL en YSi C YfjD child_member _ _ Prior)as[P|(f&If&Ip)].
- exact(YfjD g(YK4 _ _ _ _(lreach_sub _ _ _ _ P)Here)).
- exact(child_member f g If(YK4 _ _ _ _ Ip Here)). }
pose proof(Ybz _ _ _ _ _ _ _ _ _ Prior Here Enter)as Inside.
pose proof(entry_body _ _ _ _ _ _(YN _ _ C _ _ Prior)Enter)as Body.
pose proof(proj1(forallb_forall _ _)Class _ Ig)as K;apply orb_true_iff in K as[K|K].
+apply bool_decide_spec in K;subst g;exists(set_locals ls(dec_clock u));subst b;exact(conj Inside L).
+subst b;pose proof(proj1(forallb_forall _ _)K _(lreach_sub _ _ _ _ L))as Bad;change(negb(mark site)=true)in Bad;rewrite Mark in Bad;discriminate.
Qed.
End QbLr.
Module QbLs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdx QQ QJ.
Open Scope N_scope.
Import Qf5 QN QT QcK.
Local Opaque evaluate Yi guestAst.
Import QyN QU.
Import QpI SiteTracker.
Import Q9z Q9s QbK1 QKD QbJi Qat.
Definition Yfqe(f:funname):=existsb(fun g=>bool_decide(f=g))(map strlit["recover_authority";"warm_address";"validate_authorization_checks"]).
Example selector_end_quote:Yfm YmL Yfqe YFl=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yfqf {F}(s chosen:state 64 F)written second tab key:mapped s ->Yjf s written second ->(tab=written \/tab=second) ->Ya s(strlit "authority")(n2w 0) ->evaluate(YFl,s)=(None,chosen) ->Ya chosen(strlit "authority")key ->key<>n2w 0 ->YyK chosen tab=YyK s tab ->YyK chosen tab<=w2n key.
Proof.
intros M(hp&a&b&Ptr&A&Cap&Pair)Table Zero Run K NZ Frame.
destruct(YflM s chosen key M Zero Run K NZ)as(ls&z&_&_&Recover&_).
assert(Nonzero:ValWord key<>ValWord(n2w 0))by(intros Eq;injection Eq as Eq;contradiction).
destruct(YfWk(set_locals ls(dec_clock s))z hp _ M Ptr A Cap Recover Nonzero)as(Eq&_);injection Eq as Eq;subst key.
rewrite Frame;destruct Table as[->| ->].
- exact(Yfk0 s hp(auth_row written a)(proj1(proj1 Pair _(or_introl eq_refl)))).
- exact(Yfk0 s hp(auth_row second b)(proj1(proj1 Pair _(or_intror(or_introl eq_refl))))).
Qed.
End QbLs.
Module QbLt.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qdx Qaj QpI Qaq Qca Qe0 SiteTracker QJ Qfz QbK1 Qf5.
Section Prefix.
Variables(mark leaf:prog 64->bool)(callee:funname->bool).
Definition Yfqg(p:prog 64):=existsb mark(subs p).
Fixpoint before_setter(p:prog 64):bool:=if Yfqg p then match p with|Dec _ _ _ a=>before_setter a|DecCall _ _ f _ a=>negb(mark p) &&callee f&&before_setter a|Seq a b=>before_setter a&&before_setter b&&(negb(Yfqg b)||(negb(Yfqg a) &&Yfm leaf callee a)) |If _ a b=>before_setter a&&before_setter b|Call(Some(_,None))_ _=>true|_=>false end else true.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis same:forall x y,Yx y=Yx x ->P x ->P y.
Hypothesis leaves:forall p,leaf p=true ->ProofBatch0063.Qfz.Yyn root start P p.
Hypothesis calls:forall p f xs,mark p=false ->callee f=true ->YJ p f xs ->Yhc root start P p f xs.
Lemma Yfqh p s q(u:state 64 F):lreach p s q u ->mark q=true ->Yfqg p=true.
Proof. intros R Hit;apply existsb_exists;exists q;split;[exact(lreach_sub _ _ _ _ R)|exact Hit]. Qed.
Theorem Yfqi p:before_setter p=true ->forall s q u,lreach root start p s ->P s ->lreach p s q u ->mark q=true ->P u.
Proof.
induction p;intros Check st q u At Live Path Hit;pose proof(Yfqh _ _ _ _ Path Hit)as Seen;cbn[before_setter]in Check;rewrite Seen in Check;try discriminate Check;destruct(lreach_first _ _ _ _ Path)as[(_& ->)|(v&z&Step&Rest)];try exact Live;pose proof(lrs _ _ _ _ _ _ At Step)as Next.
- inversion Step;subst;eapply IHp;[exact Check|exact Next|exact(same st(set_var m val st)eq_refl Live)|exact Rest|exact Hit].
- repeat rewrite andb_true_iff in Check;destruct Check as((L&R) &Pre);inversion Step;subst.
+eapply IHp1;eassumption.
+pose proof(Yfqh _ _ _ _ Rest Hit)as InR;rewrite InR in Pre;cbn in Pre.
eapply IHp2;[exact R|exact Next| |exact Rest|exact Hit].
apply andb_true_iff in Pre as(Absent&Full);apply negb_true_iff in Absent.
assert(Left:lreach root start p1 st)by(eapply lrs;[exact At|apply l_seql]).
refine(Yeu5 p1 st P same leaf callee _ _ p1 Full st None _(lr0 _ _)Live _ Logic.I);[| |assumption].
*intros node Ok x o endp Local;exact(leaves node Ok x o endp(Yqu _ _ _ _ _ _ Left Local)).
*intros node f xs Ok Here x body ls rt o endp Local.
assert(Off:mark node=false)by(destruct(mark node)eqn:Test;[pose proof(Yfqh _ _ _ _ Local Test);congruence|reflexivity]).
exact(calls node f xs Off Ok Here x body ls rt o endp(Yqu _ _ _ _ _ _ Left Local)).
- apply andb_true_iff in Check as(L&R);inversion Step;subst;match type of Rest with lreach(if ?g then _ else _)_ _ _=>destruct g end;[eapply IHp1|eapply IHp2];eassumption.
- destruct o as[[dst[h|]]|];try discriminate;inversion Step.
- repeat rewrite andb_true_iff in Check;destruct Check as((Off&C) &B);apply negb_true_iff in Off;inversion Step;subst.
eapply IHp;[exact B|exact Next| |exact Rest|exact Hit].
lazymatch type of At with lreach _ _ ?site _=>lazymatch goal with E:QJ.entry_call st ?f ?xs ?body ?ls ?rt,Bdy:evaluate(_,_)=(Some(panSem.Return ?rv),?fin) |- P ?dst=>exact(same fin dst eq_refl(calls site f xs Off C(conj eq_refl eq_refl)st body ls rt _ fin At Live E Bdy Logic.I))end end.
Qed.
End Prefix.
Definition Yfqj(name:mlstring)(p:prog 64):=match p with|Call _ f(Var Local k::_)|DecCall _ _ f(Var Local k::_)_=>bool_decide(f=strlit "htab_set") &&bool_decide(k=name) |_=>false end.
Definition Yfqk(f:funname):=existsb(fun n=>bool_decide(f=n)) (map strlit["account_exists";"charge_state_gas";"charge_gas";"htab_has"]).
Definition Yfql(f:funname):=Yfqk f||existsb(fun n=>bool_decide(f=n)) (map strlit["htab_set";"get_pre_state_account";"get_code";"is_valid_delegation";"memeq"]).
Example authority_setter_prefixes:before_setter(Yfqj(strlit "written"))YmL Yfqk Yjr=true/\ before_setter(Yfqj(strlit "set_for"))YmL Yfql Yjr=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qaq.
Open Scope N_scope.
End QbLt.
Module QbLu.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbJO QyN QcK Qq3 SiteEm SiteTracker Qca QJ Qaq Qaf QT QN QnC.
Open Scope N_scope.
Local Opaque evaluate.
Import QbJQ QcT Qav.
Import Qe0 QbLk QbLr QbLi QbLh QhA Qkl QcT QbLt.
Definition read_mark(p:prog 64):=account_mark p||Yfqc p.
Definition Yfqm g:=existsb(fun k=>bool_decide(g=k))YfqL||bool_decide(g=strlit "get_code").
Example query_mark_declarations:forallb(Yrq(Yfqg read_mark)Yfqm)(functions guestAst)=true/\ forallb(fun g=>negb(Yfqg read_mark(bodyof g)))YfqA=true/\ forallb(fun g=>forallb(fun p=>negb(Yfqc p))(subs(bodyof g)))YfqL=true/\ forallb(fun p=>negb(account_mark p))(subs(Yh guestFn_get_code))=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yfqn {F} root(e s:state 64 F)q:Yfqg read_mark root=false ->code e=Yi ->reached root e q s ->read_mark q=true -> (exists g,In g YfqL/\reached root e(bodyof g)s) \/exists getter,reached root e(Yh guestFn_get_code)getter/\lreach(Yh guestFn_get_code)getter q s.
Proof.
intros Off C At Mark;destruct query_mark_declarations as(Decl&_&Readers&Code).
assert(Has:forall p z,lreach p z q s ->Yfqg read_mark p=true).
{ intros p z Path;apply existsb_exists;exists q;split;[exact(lreach_sub _ _ _ _ Path)|exact Mark]. }
destruct(YOu _ _ _ _ At)as[L|(node&u&g&xs&b&ls&rt&Prior&Here&Enter&L)].
{ pose proof(Has _ _ L)as On;rewrite Off in On;discriminate On. }
pose proof(YN _ _ C _ _ Prior)as Cu.
pose proof(Yb33(Yfqg read_mark)Yfqm Decl _ _ _ _ _ _ Cu Enter(Has _ _ L))as Name.
pose proof(entry_body _ _ _ _ _ _ Cu Enter)as Body.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Prior Here Enter)as Visit;subst b.
unfold Yfqm in Name;apply orb_true_iff in Name as[Acct|Lookup].
- apply existsb_exists in Acct as(k&I&Eq);apply bool_decide_spec in Eq;subst k.
pose proof(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)Readers _ I)_(lreach_sub _ _ _ _ L))as No.
assert(M:account_mark q=true)by(unfold read_mark in Mark;change(negb(Yfqc q)=true)in No;apply negb_true_iff in No;rewrite No,orb_false_r in Mark;exact Mark).
pose proof(proj1(forallb_forall _ _)(proj2(proj2 account_mark_owners))_ I)as Head.
pose proof(YfqN _ _ _ _ Head L M)as ->;left;exists g;auto.
- apply bool_decide_spec in Lookup;subst g;right;exists(set_locals ls(dec_clock u));auto.
Qed.
Lemma Yfqo site args:YJ site(strlit "htab_set")args ->existsb(fun d=>YcOU d args)Yfq8=true ->read_mark site=true.
Proof.
intros Here Fields;apply existsb_exists in Fields as(field&Fld&Match).
rewrite(YcOW _ _ Match)in Here;destruct Fld as[<-|[<-|[<-|[]]]];destruct site;try contradiction;destruct Here as[-> ->];reflexivity.
Qed.
Lemma Yfqp site args:YJ site(strlit "htab_set")args ->Yfq9 site=false ->existsb(fun d=>YcOU d args)Yfq8=true.
Proof.
intros Here Good;destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];change(negb(existsb(fun d=>YcOU d args)Yfq8)=false)in Good;now apply Bool.negb_false_iff in Good.
Qed.
Lemma Yfqq {F} (root:prog 64)(e v:state 64 F):excludes_site Yfq9 YfqC root=true ->excludes_site(Yiw YGh(fun _=>false))(fun _=>true)root=true ->YGh root=false ->Yfqg read_mark root=false ->code e=Yi ->reached root e(Yh guestFn_htab_set)v ->exists q u args ls,(reached root e q u/\YJ q(strlit "htab_set")args/\v=set_locals ls(dec_clock u)) /\ ((exists g,In g YfqL/\reached root e(bodyof g)u) \/exists getter,reached root e(Yh guestFn_get_code)getter/\lreach(Yh guestFn_get_code)getter q u).
Proof.
intros Exclude NoParents Off No C At;destruct setter_incoming_checked as(Decl&Parents).
destruct(Ygm YGh(fun _=>false)YJi Decl Parents root e v(Yh guestFn_htab_set)C NoParents Off At eq_refl)as(site&x&V&_& [Bad|(fn&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(YaR _ _(proj1 query_origin_quote)_ _ _ _ C Exclude V)as Good.
assert(M:existsb(fun d=>YcOU d args)Yfq8=true).
{ exact(Yfqp site args Here Good). }
exists site,x,args,ls;split;[auto|].
exact(Yfqn root e x site No C V(Yfqo site args Here M)).
Qed.
Lemma Yfqr f:account_query f=true ->List.In f YfqA.
Proof.
unfold account_query;intros Q;apply existsb_exists in Q as(k&K&Eq).
apply bool_decide_spec in Eq;subst f;now apply in_map.
Qed.
Definition Yfqs f:=YfqD f&&negb(Yfqg read_mark(bodyof f)).
Example quoted_reader_checks:forallb Yfqs YfqA=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yfqt a b c d:(a&&b&&negb c&&negb d)%bool=true ->a=true/\b=true/\c=false/\d=false.
Proof. destruct a,b,c,d;simpl;intuition discriminate. Qed.
Local Opaque bodyof excludes_site Yfqg YGh YfqC.
Theorem Yfqu {F} f(e v:state 64 F):account_query f=true ->code e=Yi ->reached(bodyof f)e(Yh guestFn_htab_set)v ->exists q u args ls,(reached(bodyof f)e q u/\YJ q(strlit "htab_set")args/\v=set_locals ls(dec_clock u)) /\ ((exists g,In g YfqL/\reached(bodyof f)e(bodyof g)u) \/exists getter,reached(bodyof f)e(Yh guestFn_get_code)getter/\lreach(Yh guestFn_get_code)getter q u).
Proof.
intros Q C At.
pose proof(proj1(forallb_forall _ _)quoted_reader_checks f(Yfqr f Q))as Check.
unfold Yfqs,YfqD in Check.
destruct(Yfqt _ _ _ _ Check)as(A&B&Off&No).
exact(Yfqq(bodyof f)e v A B Off No C At).
Qed.
End QbLu.
Module QbLv.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaM Qe0 Qac Qbf QJ Qaf QN QT SiteTracker QsI QQJ QY QQ Qbe Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst arithmetic_reader arithmetic_read_only.
Import QbLm Qat QbJ2 Qaq Qae QnC Qac QaT QU Qby Qas.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import Qaz Qmv QQs QKD QbLp QbLi.
Import SourceSemantics Parameters.
Import QbLq Qa6 Qag QG QbJ9 Qaw Qah QyN Qaz Qbz.
Theorem Yfqv input ctxt s0 k en gate written second s q u xs ls:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YcL en ->lreach YcL en YkE gate ->Ya gate(strlit "written")written ->w2n written<=w2n second ->reached YkE gate getcode s ->lreach getcode s q u ->YJ q(strlit "htab_set")xs -> (forall hp a d,Yn s hp ->Yeq s hp(Yur YnM written) [auth_row written a;auth_row second d] ->YfqY s written second a d) ->YfqF(set_locals ls(dec_clock u))written second.
Proof.
intros D start Root Pre W Order Getter Path Here Rows hp a d Ptr Pair.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)(Y8 _ _ _ _ Pre))Getter)as Mg.
destruct(YfqW start en gate written M(Qaw.Yaa _ _ _ D)Root Pre W)as(st&key&log&At&Tail&Sk&J&Old&Top).
pose proof(YN _ _(proj1 M)_ _ At)as Cs.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
assert(Key:FLOOKUP(globals s)sk_key=Some(ValWord key)).
{ rewrite(proj2(Yaf _ _ Keeps _ _ _ _ Cs Stable(reached_trans _ _ _ _ _ _ Tail Getter)));exact Sk. }
destruct(Yfqb s u ls q xs hp written second a d key Mg Order Key ltac:(lia)Path Here Ptr Pair)as(H&Before).
destruct(Rows hp a d H Before)as(bs&tx&msg&fence&first&owns&Tables& (bytes&Len&Buf) &Cover).
pose proof Tables as(h0&os&fs&ws&_&_&_&Pos&_&_&_&_&B&T&_).
destruct(YfqX input ctxt s0 k en gate written _ s bs tx D Root Pre W Getter B T Pos)as(Sk0&_&End).
rewrite Key in Sk0;injection Sk0 as ->.
destruct(YfqU s u q xs(YE bs)Mg Key ltac:(pose proof(w2n_lt tx);lia)Path Here)as(_&_&G&Dom&Byte&Words).
exists bs,tx,msg,fence,first,owns;split;[|exact Cover].
apply(Yfqa s(set_locals ls(dec_clock u))bs tx msg fence first owns bytes Tables Buf Len ltac:(lia)G Dom Byte Words).
Qed.
End QbLv.
Module QbLw.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QyN Qbf QnC QG QY Qaf QJ Qaq SiteTracker Qe0 Qca QF4 Qb1Z QQ QN QT Qac.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QKD Qmv Qat Qa9.
Import QbJX Qdb Qf5 Qdx Qab QbJc QHK QpI QbLg QbIk QaV QC9 Qce QbLh.
Local Opaque arithmetic_reader arithmetic_read_only Yfm bodyof Yi guestAst.
Lemma Yfqw {F}(s t:state 64 F)f args body ls rt r written second:mapped s ->base_addr s=n2w sourceBase ->w2n written<=w2n second ->Yfpz f=true ->QJ.entry_call s f args body ls rt ->Yfq1 body(set_locals ls(dec_clock s))written second ->Yjf s written second ->evaluate(body,set_locals ls(dec_clock s))=(r,t) ->Yah r ->Yjf t written second.
Proof.
intros Ms Base Order Leaf Enter(Setters&Codes&Witness)Pair Run Good.
pose proof(entry_body _ _ _ _ _ _(proj1 Ms)Enter)as Id.
set(e:=set_locals ls(dec_clock s))in*;assert(Me:mapped e)by exact Ms.
pose proof(Y1T s e written second Order eq_refl eq_refl eq_refl Pair)as Pe.
unfold Yfpz in Leaf;repeat rewrite Bool.orb_true_iff in Leaf;destruct Leaf as[[Reader|Empty]|Special].
- destruct Enter as(vs&_&Look&_);rewrite(proj1 Ms)in Look.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(Y1T e t written second Order(Yb3 8 f Reader _ _ _ _ Look e t r(proj1 Me)Run)D B Pe).
- apply bool_decide_spec in Empty;subst f;rewrite Yfq2 in Id;subst body.
exact(Yfq6 e t written second r Me Order Pe Run Good).
- unfold Yfpy in Special;repeat rewrite Bool.orb_true_iff in Special;destruct Special as[[Setter|Code]|Ws].
+apply bool_decide_spec in Setter;subst f;rewrite Yfq3 in Id;subst body.
exact(Yfpx s t args _ ls rt r written second Ms Order Pair Enter(Setters e(reached_root _ _))Run Good).
+apply bool_decide_spec in Code;subst f;rewrite Yfq4 in Id;subst body.
exact(Yfq7 e t written second r Me Order Pe(fun hp a d=>Codes e hp a d(reached_root _ _))Run Good).
+apply bool_decide_spec in Ws;subst f;rewrite Yfq5 in Id;subst body.
pose proof Pe as(hp&a&d&H&A&Cap&Gr);pose proof(proj1(proj1(proj1 Gr _(or_introl eq_refl))))as BaseW;change(sourceBase<=w2n written)in BaseW;pose proof(Yv7 e written second hp Pe H)as Floor;assert(Res:Yb2c r)by(clear -Good;destruct r as[[| | | |v|tag err|event]|];cbn in*;tauto);destruct(Yfh5 e t hp r(proj1 Me)Base H ltac:(lia)A Cap Run Res)as(top&Pt&Al&Size);destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Bt&_);exact(Ywj e t written second hp top Pe H Pt Al Size Dom Bt(fun cell Low High=>Witness e t hp cell r(reached_root _ _)Pe H Low High Run Good)Order).
Qed.
Definition Yfqx {F} root(en:state 64 F)written second(allow:funname->bool):=forall f site args s body ls rt r t,allow f=true ->reached root en site s ->YJ site f args ->QJ.entry_call s f args body ls rt ->Yfq1 body(set_locals ls(dec_clock s))written second ->Yjf s written second ->evaluate(body,set_locals ls(dec_clock s))=(r,t) ->Yah r ->Yjf t written second.
Lemma Yfqy {F} root(en:state 64 F)written second(allow:funname->bool):mapped en ->w2n written<=w2n second ->Yfqx root en written second allow ->forall f site args s body ls rt r t,Yfm YmL allow body=true ->reached root en site s ->YJ site f args ->QJ.entry_call s f args body ls rt ->Yfq1 body(set_locals ls(dec_clock s))written second ->Yjf s written second ->evaluate(body,set_locals ls(dec_clock s))=(r,t) ->Yah r ->Yjf t written second.
Proof.
intros M Order IH f site args s body ls rt r t Desc At Here Enter Layout Pair Run Good.
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(e:=set_locals ls(dec_clock s))in*;assert(Me:mapped e)by exact Ms.
pose proof(YVo _ _ _ _ _ _ _ _ _ At Here Enter _ _(reached_root _ _))as Full.
pose proof(Y1T s e written second Order eq_refl eq_refl eq_refl Pair)as Pe.
destruct Layout as(Setters&Codes&Witness).
refine(YEx _ e(fun x=>Yjf x written second)YmL allow Me(fun x y _=>Y1T x y written second Order)_ _ Desc r t Pe Run _).
+intros q Leaf x o z Lex Live Ev Flow;destruct(evaluate_invariants _ _ _ _ Ev)as(D&_&B&_).
exact(Y1T x z written second Order(YdJ no_reads Yh3 q Leaf x z o(Ydb _ _ _ _(proj1 Me)Lex)Ev)D B Live).
+intros q g xs Allow Call x b loc sh o z Lex Live Ent Ev Flow.
refine(IH g q xs x b loc sh o z Allow(reached_trans _ _ _ _ _ _ Full(Y8 _ _ _ _ Lex))Call Ent _ Live Ev Flow).
pose proof(YVo _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ Lex)Call Ent _ _(reached_root _ _))as Child.
split;[intros v V;exact(Setters _(reached_trans _ _ _ _ _ _ Child V))|split].
*intros v h a d V;exact(Codes _ h a d(reached_trans _ _ _ _ _ _ Child V)).
*intros v y h cell out V;exact(Witness _ y h cell out(reached_trans _ _ _ _ _ _ Child V)).
+destruct r;[exact Good|contradiction].
Qed.
Lemma Yfqz d f:query_check(S d)f=true ->Yfpz f=true \/Yfm YmL(query_check d)(bodyof f)=true.
Proof. exact(proj1(Bool.orb_true_iff _ _)). Qed.
Theorem Yfr0 {F} root(en:state 64 F)written second depth:mapped en ->base_addr en=n2w sourceBase ->w2n written<=w2n second ->Yfqx root en written second(query_check depth).
Proof.
intros M Base Order.
assert(Leaves:Yfqx root en written second Yfpz).
{ intros f site args s body ls rt r t Ch At Here Enter Layout Pair Run Good.
exact(Yfqw s t f args body ls rt r written second(path_mapped _ _ _ _ M At) (eq_trans(YR6 _ _ _ _ At)Base)Order Ch Enter Layout Pair Run Good). }
induction depth as[|depth IH];intros f site args s body ls rt r t Ch At Here Enter Layout Pair Run Good.
- exact(Leaves _ _ _ _ _ _ _ _ _ Ch At Here Enter Layout Pair Run Good).
- destruct(Yfqz depth f Ch)as[Leaf|Desc].
+exact(Leaves _ _ _ _ _ _ _ _ _ Leaf At Here Enter Layout Pair Run Good).
+pose proof(entry_body _ _ _ _ _ _(YN _ _(proj1 M)_ _ At)Enter)as Id.
rewrite<-Id in Desc;exact(Yfqy root en written second(query_check depth)M Order IH f site args s body ls rt r t Desc At Here Enter Layout Pair Run Good).
Qed.
End QbLw.
Module QbLx.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QyN QQs Qae QnC QG QY Qaf QJ SiteTracker Qe0 QU Qca QF4 Qb1Z QQ QT.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QKD QbJ9 Qmv Qat Qa9.
Import QbJX Qdx Qab QHK QpI QbK3 QbLi QbLh QbKl QbKk QbP QAl QCr Qar QdD Qeq.
Definition Yfr1 {F} b(e:state 64 F)written second:= (forall v,reached b e(Yh guestFn_htab_set)v ->YfqF v written second) /\ (forall v hp a d,reached b e(Yh guestFn_get_code)v ->Yn v hp ->Yeq v hp(Yur YnM written)[auth_row written a;auth_row second d] ->YflS v written second a d).
Theorem Yfr2 {F}(start parent gate e:state 64 F)written second f b:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcL parent -> (forall k,List.In k YBY ->YiN start k) -> (forall v,reached YcL parent Yw0 v ->YZ v) ->lreach YcL parent YkE gate ->Ya gate(strlit "written")written ->reached YkE gate b e ->account_query f=true ->b=bodyof f ->Yfr1 b e written second ->Yfq1 b e written second.
Proof.
intros M Base Root Constants Arena Prefix W Path Q Id(Sets&Codes).
pose proof(Y8 _ _ _ _ Prefix)as Begin.
pose proof(reached_trans _ _ _ _ _ _ Begin Path)as Child.
pose proof(reached_trans _ _ _ _ _ _ Root Child)as Source.
split;[|split;[exact Codes|]].
- intros v Visit;apply(YfqG f e v written second Q(YN _ _(proj1 M)_ _ Source)); [rewrite<-Id;exact Visit|exact(Sets _ Visit)].
- intros v z hp cell out Visit Pv H Low High E Flow.
pose proof(reached_trans _ _ _ _ _ _ Path Visit)as ToV.
assert(Floor:YkB(YlB(w2n cell+8))v).
{ destruct Pv as(h&a&d&P&_&Cap&_);unfold Yn in H,P;rewrite H in P;injection P as<-;exists hp;auto. }
refine(initialized_witness_word start parent gate v z written cell out M Base Root Prefix W ToV Low Floor _ E Flow).
exact(YfnY start v cell M Base Constants(reached_trans _ _ _ _ _ _ Source Visit)Floor(fun x V=>Arena _(reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ Visit V)))).
Qed.
End QbLx.
Module QbLy.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import QZ QT QJX QU QaE QQ Qac Qab QJ QDU QJr QaJ QWB Qat QaT Qae Qa0 Qad.
Open Scope N_scope.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation journal_set:= (Yh guestFn_jset).
Local Abbreviation table_set:= (Yh guestFn_htab_set).
Local Definition Yfr3:=Build_record_table 16 20 24 32.
Theorem Yfr4 {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->reached commit en journal_set s ->evaluate(journal_set,s)=(Some(panSem.Return ret),t) ->exists inside last v hp row key value,reached commit en table_set inside/\evaluate(table_set,inside)=(Some(panSem.Return v),last) /\ Yj t=Yj last/\R inside/\Ybl inside hp row/\ Yn inside hp/\w2n hp<=w2n Yy/\ Yl inside tx 16=Word(Yo row) /\ Ya inside(strlit "t")(Yo row) /\Ya inside(strlit "key")key/\ Ya inside(strlit "value")value/\ (forall a,w2n Yy<=w2n a ->memory inside a=memory s a).
Proof.
intros R Map Layout Before After Log Cap Visit Run.
pose proof Layout as(h&past&fresh&warm&Ptr&Al&Fit&Bs&Tx&Fence&Msg&First&Block&Ts&_).
destruct(Yzr en s tx(proj1 Map)Visit Ts)as(tab&key&value&_&Field&T&K&V).
destruct(YeVg commit en s t bs pl rows n bo arr tx log builder msg fence first tab key value ret Map Layout Before After Log Cap T K V Visit Run)as(inside&last&v&Seen&Eval&End&Live&Table&Key&Value&Old&High).
pose proof(eq_trans(Old 16 ltac:(lia))Field)as Fld.
destruct(YAZ inside bs pl rows n bo arr tx log builder msg fence first Yfr3 tab Live ltac:(unfold Yfr3;cbn[tx_rows List.In];tauto)Fld)as(hp&row&Hp&Hi&Address&_&Ready&Apart).
subst tab;exists inside,last,v,hp,row,key,value;repeat first[assumption|split].
Qed.
Theorem Yfr5 {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret a:mapped en ->Yak s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->reached commit en journal_set s ->evaluate(journal_set,s)=(Some(panSem.Return ret),t) ->scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros Map Layout Before After Log Cap Visit Run High.
destruct(Yfr4 en s t bs pl rows n bo arr tx log builder msg fence first ret Map Layout Before After Log Cap Visit Run)as(inside&last&v&hp&row&key&value&Seen&Eval&End&_&Ready&Heap&Fit&_&Table&Key&Value&Older).
change(memory(Yj t)a=memory s a);rewrite End.
change(memory last a=memory s a).
rewrite(YOh inside last hp row key value v Ready Heap Fit(path_mapped _ _ _ _ Map Seen)Table Key Value Eval a High).
exact(Older a High).
Qed.
End QbLy.
Module QPC.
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
Import Qas Qat Qau QfS Qae QaD QaT Qa9 QU QQ QN QT Qaf QJ QZ QaQ QaE QiN QdO QbE QcG QGI Q2G Qac Qab Qb4Z QkS QJX QJs QxM Qek Qb3.
Import panLang.
Import Q7P Qbf Qfc QFq Q3u Qaj Qby.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Fixpoint indexed_commit_callee(fuel:nat)(f:funname):bool:=commit_writer f||arithmetic_reader 10 f||match fuel with|O=>false|S k=>match FLOOKUP Yi f with|Some(_,(p,_))=>checked_frame_control(fun _=>false)(indexed_commit_callee k)p|None=>false end end.
Local Example commit_control:checked_frame_control(fun _=>false)(indexed_commit_callee 4)commit=true.
Proof. vm_compute;reflexivity. Qed.
Local Example commit_writer_decls:FLOOKUP Yi(strlit "jset")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\ FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi arithmetic_reader.
Theorem Y3J {F}(en t:state 64 F)(P:state 64 F->Prop)ret:mapped en ->evaluate(commit,en)=(Some(panSem.Return ret),t) -> (forall s z,Yj z=Yj s ->P s ->P z) -> (forall s z,mapped s ->Yx z=Yx s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z) -> (forall b u v value,(b=jset \/b=clear_storage) ->reached commit en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->P u ->P v) ->P en ->P t.
Proof.
intros Map Run Lift Same Step Start;pose proof(proj1 Map)as Code.
assert(Writers:Yyp commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
apply(Lift v(Yj v)eq_refl).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
exact(Step jset u v value(or_introl eq_refl)Visit Eval(Lift(Yj u)u eq_refl Inv)).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
exact(Step clear_storage u v value(or_intror eq_refl)Visit Eval(Lift(Yj u)u eq_refl Inv)). }
assert(Callees:forall fuel,Yyp commit en P(indexed_commit_callee fuel)).
{ induction fuel as[|fuel IH];intros f vs body ls rt Check Lookup u v value Visit Eval Inv;cbn[indexed_commit_callee]in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Write|Pure]|Nested].
all:try solve[exact(Writers f vs body ls rt Write Lookup u v value Visit Eval Inv)].
all:try solve[pose proof(YN _ _ Code _ _ Visit)as C;destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_);apply(Lift v(Yj v)eq_refl);exact(Same u v(path_mapped _ _ _ _ Map Visit) (@Yb3 F 10 f Pure vs body ls rt Lookup u v _ C Eval)D B(Lift(Yj u)u eq_refl Inv))].
- discriminate Nested.
- unfold lookup_code in Lookup;destruct(FLOOKUP Yi f)as[[ps[p sh]]|]eqn:Decl;[|discriminate Lookup].
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard in Lookup end; [injection Lookup as<- _ _|discriminate Lookup].
exact(YNH commit en P Code(fun _=>false)(indexed_commit_callee fuel)IH ltac:(intros p' Impossible;discriminate Impossible)p Nested u v _ Visit Eval Logic.I Inv). }
apply(Lift(Yj t)t eq_refl).
exact(YNH commit en P Code(fun _=>false)(indexed_commit_callee 4) (Callees 4%nat)ltac:(intros p Impossible;discriminate Impossible)commit commit_control en t _(reached_root _ _)Run Logic.I(Lift en(Yj en)eq_refl Start)).
Qed.
Import QbLy QkM.
Theorem Yfr6 {F}(en t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word64->Prop)key ret:let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbK st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in mapped en ->Ya en(strlit "addr")key ->Ycg 20 owns key -> (forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet -> (forall a,watch a ->scratchStart<=w2n a \/exists b len,owns b len/\YD b len a) -> (forall a,watch a ->~(w2n log<=w2n a<w2n log+YP)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n arr+128 ->w2n log+YP<=floor ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->reg en ->commit_rows en tx fence ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->commit_rows t tx fence/\reg t/\forall a,watch a ->memory t a=memory en a.
Proof.
intros base reg Map Key Q Base Room Cover Away Before After IxLo FloorLo J Cap Init Rows Run.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
set(P:=fun s:state 64 F=>commit_rows s tx fence/\reg s/\forall a,watch a ->memory s a=memory en a).
assert(Lift:forall s z,Yj z=Yj s ->P s ->P z).
{ intros s z E(C&R&W);split;[change(commit_rows(Yj z)tx fence);now rewrite E|split].
- exact(YgR s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R).
- intros a A;exact(eq_trans(f_equal(fun st=>memory st a)E)(W a A)). }
assert(Same:forall s z,mapped s ->Yx z=Yx s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z).
{ intros s z Ms Data Dom Byte((S&hp&H&A) &R&W).
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&Al&Max&_).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[split|split].
- apply(YFx s z tx fence S Dom);[now rewrite Gl|intros;now rewrite Mem].
- exists hp;split;[unfold Yn;now rewrite Gl|].
apply(YYF s z tx hp A Dom Byte);[unfold Yl;now rewrite Mem|intros;now rewrite Mem].
- refine(YhJ s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl.
- intros a Wa;rewrite Mem;exact(W a Wa). }
assert(Writers:forall b u v value,(b=jset \/b=clear_storage) ->reached commit en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->P u ->P v).
{ intros body u v value Kind Visit Eval(C&R&W).
pose proof(path_mapped _ _ _ _ Map Visit)as Mu.
destruct Kind as[->| ->].
- pose proof(Ym2 en u commit jset(or_introl eq_refl)Code Visit)as Bind.
destruct(YeqM en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key value Map Visit Key Q Base R Before After IxLo FloorLo ltac:(rewrite Bind;[exact J|cbn[transfer_table_bindings List.map List.In];tauto])ltac:(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto])C Eval)as(C1&R1&Kept).
split;[exact C1|split;[exact R1|intros a Wa]];transitivity(memory u a);[|exact(W a Wa)].
destruct(Cover a Wa)as[High|(b&len&O&Fit)];[|exact(Kept b len a O Fit(Away a Wa))].
refine(Yfr5 en u v bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first value a Map _ Before After _ _ Visit Eval High).
+exact(Yen u bs tx msg fence first owns _(fun b len B=>Base b len(or_introl B))(proj1 R)).
+rewrite Bind;[exact J|cbn[transfer_table_bindings List.map List.In];tauto].
+rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto].
- pose proof(YSH u v value Mu(YenI u tx fence(proj1 C))Eval)as Data.
destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_);exact(Same u v Mu Data D B(conj C(conj R W))). }
exact(Y3J en t P ret Map Run Lift Same Writers(conj Rows(conj Init(fun _ _=>eq_refl)))).
Qed.
Theorem Yfr7 {F}(en t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns(watch:word64->Prop)key ret:let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbK st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in mapped en ->Ya en(strlit "addr")key ->Ycg 20 owns key -> (forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet -> (forall a,watch a ->exists b len,owns b len/\YD b len a) -> (forall a,watch a ->~(w2n log<=w2n a<w2n log+YP)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n arr+128 ->w2n log+YP<=floor ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->reg en ->commit_rows en tx fence ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->commit_rows t tx fence/\reg t/\forall a,watch a ->memory t a=memory en a.
Proof.
intros base reg M Key Query Included Room Cover.
exact(Yfr6 en t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch key ret M Key Query Included Room(fun a W=>or_intror(Cover a W))).
Qed.
End QPC.
Module QbLz.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QKD QdY Qat QbV Qa9 Qau Qmv QU Qae QQs QQ QJ Qjy Q8O Qav QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qab QN QJ.
Import lemmas.
Import QaT QaD.
Import QbH Qlc Qce Qme Qe3 Qfd QaS Qav SiteTracker QJ.
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Example commit_frontier_checks:check_marks[]commit_body=true/\Yg8 commit_body=true/\ excludes_site Ynb Yno commit_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import QPC QcG QiN QaE Qas Qdv Q7P QaD Qb3 Qek.
Definition Yfr8 {F}(en:state 64 F)written second:=forall hp a d,Yn en hp ->Yeq en hp(Yur YnM written)[auth_row written a;auth_row second d] ->exists bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key,YbK en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\ Q7P.commit_rows en tx fence/\Ya en(strlit "addr")key/\Ycg 20 owns key/\ (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) /\ w2n msg+176<=w2n packet/\YbC en log/\YbW bs tx log bo arr floor/\ w2n log+YP<=w2n written/\ forall row,List.In row[auth_row written a;auth_row second d] ->forall c k,YV row c k ->exists b len,owns b len/\w2n b<=w2n c/\w2n c+k<=w2n b+len.
Theorem Yfr9 {F}(en t:state 64 F)written second rv:mapped en ->w2n written<=w2n second ->Yjf en written second ->Yfr8 en written second ->evaluate(commit_body,en)=(Some(panSem.Return rv),t) ->Yjf t written second.
Proof.
intros M Order Pair Reg Run;destruct Pair as(hp&a&d&H&A&Cap&Group).
destruct(Reg hp a d H Group)as(bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&msg&fence&first&packet&stop&owns&key&R&Rows&Key&Owned&Included&Room& (J&JC) &Bounds&Before&Cover).
destruct Bounds as(BL&LB&BA&AT&AF).
set(watch:=fun cell=>exists row c k,List.In row[auth_row written a;auth_row second d] /\ YV row c k/\YD c k cell).
assert(Protected:forall cell,watch cell ->exists b len,owns b len/\YD b len cell).
{ intros cell(row&c&k&I&Seg& (Lo&Hi));destruct(Cover row I c k Seg)as(b&len&O&L&U).
exists b,len;split;[exact O|unfold YD;lia]. }
assert(Away:forall cell,watch cell ->~(w2n log<=w2n cell<w2n log+YP)).
{ intros cell(row&c&k&I&Seg& (Lo&Hi)).
pose proof(proj1(Ydw en hp row c k(proj1(proj1 Group row I))Seg))as Low.
destruct I as[<-|[<-|[]]];cbn[auth_row Yo]in Low;lia. }
destruct(Yfr7 en t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch key rv M Key Owned Included Room Protected Away BL ltac:(lia)ltac:(lia)ltac:(lia)J JC R Rows Run)as(_& (Final&_) &Keep).
destruct commit_frontier_checks as(Mark&Pure&No).
destruct Final as(top&os&fs&ws0&Ptr&Al&Max&_).
assert(Init:YaJ(w2n hp)(globals en))by(exists hp;exact(conj H(conj(N.le_refl _)Cap))).
destruct(YGM _ _ _ _ _(proj1 M)Mark Pure No Init Run Logic.I)as(h&P&Size).
unfold Yn in Ptr;rewrite Ptr in P;injection P as<-.
exists top,a,d;split;[exact Ptr|split;[exact Al|split;[exact(proj2 Size)|]]].
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);apply(YyO en t hp top _ _ Group(proj1 Size)D B).
intros row c k cell I Seg In;apply Keep;exists row,c,k;auto.
Qed.
End QbLz.
Module QbM0.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QyN Qbf QnC QY QJ Qaq SiteTracker Qe0 Qav Qca QF4 Qb1Z QQ QN QT Qac.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QKD Qmv Qat Qa9.
Import QbJX Qdb Qf5 Qdx Qab QbJc QHK QpI QoG QaV QC9 QbLh.
Local Opaque arithmetic_reader arithmetic_read_only Yfm bodyof Yi guestAst.
Import QbFB Qby QbLw QbLz Ql1 Q8O.
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation nonce:=(Yh guestFn_increment_nonce).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Example authorization_getter_check:Yfm YmL(query_check 5)getter=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfrA {F}(en t:state 64 F)written second rv:mapped en ->base_addr en=n2w sourceBase ->w2n written<=w2n second ->Yjf en written second ->Yfq1 getter en written second ->evaluate(getter,en)=(Some(panSem.Return rv),t) ->Yjf t written second.
Proof.
intros M Base Order Pair(Sets&Codes&Witness)Run.
refine(YEx getter en(fun v=>Yjf v written second)YmL(query_check 5)M(fun x y _=>Y1T x y written second Order)_ _ authorization_getter_check _ t Pair Run Logic.I).
- intros q Leaf x o z Lex Live Ev Flow;destruct(evaluate_invariants _ _ _ _ Ev)as(D&_&B&_).
exact(Y1T x z written second Order(YdJ no_reads Yh3 q Leaf x z o(Ydb _ _ _ _(proj1 M)Lex)Ev)D B Live).
- intros q f xs Ch Here x b ls rt o z Path Live Ent E Flow;pose proof(Y8 _ _ _ _ Path)as Visit.
refine(Yfr0 getter en written second 5 M Base Order f q xs x b ls rt o z Ch Visit Here Ent _ Live E Flow).
pose proof(YVo _ _ _ _ _ _ _ _ _ Visit Here Ent _ _(reached_root _ _))as Enter.
split;[intros v V;exact(Sets _(reached_trans _ _ _ _ _ _ Enter V))|split].
+intros v h a d V;exact(Codes _ h a d(reached_trans _ _ _ _ _ _ Enter V)).
+intros v y h cell out V;exact(Witness _ y h cell out(reached_trans _ _ _ _ _ _ Enter V)).
Qed.
Definition YfrB:=Eval vm_compute in grow_preparation 14[strlit "increment_nonce"].
Definition YfrC f:=existsb(fun k=>bool_decide(f=k))YfrB.
Example nonce_avoids_evm:forallb(YaD YcMz YfrC)(functions guestAst)=true/\excludes_site YcMz YfrC nonce=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YfrD {F}(en t:state 64 F)written second r:mapped en ->base_addr en=n2w sourceBase ->w2n written<=w2n second ->Yjf en written second -> (forall x,reached nonce en getter x ->Yfq1 getter x written second) -> (forall x,reached nonce en commit x ->Yfr8 x written second) ->evaluate(nonce,en)=(r,t) ->Yah r ->Yjf t written second.
Proof.
intros M Base Order Pair Get Commit Run Good;destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
- refine(YfW0 en t rv(fun v=>Yjf v written second)M Pair _ _ _ _ _ Run).
+intros x z E;change(Yjf(Yj x)written second ->Yjf(Yj z)written second);now rewrite E.
+intros x z v At Live E;exact(YfrA x z written second v(path_mapped _ _ _ _ M At) (eq_trans(YR6 _ _ _ _ At)Base)Order Live(Get x At)E).
+intros x At(h&a&d&H&A&Cap&_);eauto.
+intros x z h top At Live Fr.
refine(Ywj x z written second h top Live(table_heap_before _ _ _ _ Fr)(table_heap_after _ _ _ _ Fr) (table_heap_aligned _ _ _ _ Fr)(table_heap_span _ _ _ _ Fr)(table_memory_domain _ _ _ _ Fr) (table_byte_order _ _ _ _ Fr) (fun c _ Hi=>table_older_words _ _ _ _ Fr c Hi)Order).
+intros x z v At Live E;exact(Yfr9 x z written second v(path_mapped _ _ _ _ M At)Order Live(Commit x At)E).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YcDn(strlit "EvmErr")err(nonce,en)t Run)as(label&ex&v&At& -> &_).
pose proof(YaR _ _(proj1 nonce_avoids_evm)nonce en _ _(proj1 M)(proj2 nonce_avoids_evm)At)as Bad;discriminate Bad.
Qed.
End QbM0.
Module QbM1.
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
Import Qas Qat QfS Qae QaT Qa9 QT QJ QaQ QiN QdO QcG Q2G Qab QJX QJs QxM.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Definition commit_rows {F}(s:state 64 F)tx fence:=storage_before s tx fence/\exists hp,Yn s hp/\YSC s tx hp.
End QbM1.
Module QbM2.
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
Import Qas QcF Qat Qa0 Qau QfS Qae QaT Qa9 QT QJ QZ QaQ Qbh QaR QaE QiN QdO QbE QcG Q2G Qab QJX QJs QxM.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Definition commit_rows {F}(s:state 64 F)tx fence:=storage_before s tx fence/\exists hp,Yn s hp/\YSC s tx hp.
Import Qb9A Qfu QcU QNP.
Lemma YfrE {F}(s t:state 64 F)bs tx msg fence first owns h top spec dst log:Y7 s bs tx msg fence first owns ->Yn s h ->Yn t top ->w2n h<=w2n top ->owns log YP ->List.In spec tx_rows ->Yl s tx(record_offset spec)=Word dst ->Yf1i s dst ->memaddrs t=memaddrs s ->be t=be s ->Yy8 s t h log ->Yf1i t dst.
Proof.
intros(hp&os&fs&ws&Hp&_&_&_&_&_&_&_&_&_&_&Tx&_&Group&_)H T Span Own Member Field Strong Dom Byte Write.
pose proof(eq_trans(eq_sym Hp)H)as Equal;injection Equal as<-.
destruct(Ybv s tx _ fs _ Tx Member)as(xs&q&ys&Eq& (_&Sl) &_).
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group q Iq)as(Rq&Apart).
assert(Addr:Yo q=dst)by(congruence).
pose proof(Strong hp q Hp Addr Rq)as Ready.
assert(After:YaT t top q).
{ eapply Ysp;[|exact Span].
apply(Yfc s t hp q(conj Rq Ready)Dom Byte).
intros b len a Seg[Lo Hi];pose proof(Apart _ _ _ _ Own Seg)as Far.
pose proof Rq as(Base&Width&Wide&Live).
pose proof(YcE _ _ _ _ _ _ Live Base Wide b len Seg).
apply Write;unfold YU in Far;lia. }
intros p row Ptr Same Item;pose proof(eq_trans(eq_sym T)Ptr)as Ident;injection Ident as<-.
assert(row=q)by(apply(Yba t top top row q Item(proj1 After));congruence).
subst row;exact(proj2 After).
Qed.
End QbM2.
Module QbM3.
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
Import Qas Qat Qa0 Qau QfS Qae QaD QaT Qa9 QU QQ QT QJ QZ QaQ Qb5 QaE QiN QdO QcG Q2G Qac Qab QkS Qb4a QJX QJs QlH QxM Qek Qb3 Qaa.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Definition commit_rows {F}(s:state 64 F)tx fence:=storage_before s tx fence/\exists hp,Yn s hp/\YSC s tx hp.
Import QbM1 Qdv QbM2 Qb9A Qb9B.
Theorem YfrF {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec dst key val rv:let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let reg:=fun st=>YbK st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in mapped s ->(forall b len,base b len ->owns b len) ->YbC s log ->YbW bs tx log bo arr floor ->List.In spec tx_rows ->record_offset spec<=64 ->Yl s tx(record_offset spec)=Word dst -> ~List.In(record_offset spec)[8;24;40;56] ->Yf1i s dst ->Ycg(record_key_size spec)owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->reg s ->evaluate(jset,s)=(Some(panSem.Return rv),t) ->reg t/\forall b len a,owns b len ->YD b len a -> ~(w2n log<=w2n a<w2n log+YP) ->memory t a=memory s a.
Proof.
intros base reg Ms Base(J&Cap) (Before&Bo&Arr&Tx&Floor)Member Off Slot Mut Ready Query Tab K0 Value R Run.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_&_&_&_&_&Bounds).
destruct(Y2i jset s s t h log dst key val rv Ms Ptr Max ltac:(pose proof(w2n_lt tx);lia)J Cap Tab K0 Value(reached_root _ _)Run)as(en&fin&v&top&count&Visit&Exec&End&_&T&K&V&Al&Span&_&Names&Dom&Byte&Write).
assert(Jown:owns log YP)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Top:Yn en top)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(Yeq4 s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Ms R Ptr Top Al Span Before ltac:(lia)ltac:(lia)ltac:(lia)Jown Nm Dom Byte Write)as Ren.
assert(Strong:Yf1i en dst).
{ exact(YfrE s en bs tx msg fence first owns h top spec dst log(proj1 R)Ptr Top(proj1 Span)Jown Member Slot Ready Dom Byte Write). }
assert(Field:Yl en tx(record_offset spec)=Word dst).
{ rewrite<-Slot;unfold Yl;apply Write;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
destruct(Yf1l false en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop spec dst key val v owns Base(path_mapped _ _ _ _ Ms Visit)Ren Member Mut Strong Field(proj1 Query)(proj2 Query)T K V Exec)as(_&RF&Cells).
split;[exact(YgR fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End RF)|].
intros b len a O Cell Away;change(memory(Yj t)a=memory s a);rewrite End.
exact(eq_trans(Cells b len a O Cell)(Write a ltac:(destruct Cell;pose proof(Bounds b len O);lia)Away)).
Qed.
End QbM3.
Module QbM4.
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
Import Qcq Qa9 Qat QT QN Qha Qab QaT Qa0 QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qax3 QKz Qef Qkl Q2U.
Import QBC SiteTracker.
Import Permutation.
Import Qawz.
Import lemmas.
Import QiN QaQ.
Import Qfu Qpl.
Import Qb0o Qb0t Qbf Qfc.
Local Abbreviation destroy:=(Yh guestFn_destroy_storage).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Local Abbreviation make_key:=(Yh guestFn_sk_make).
Local Abbreviation journal_del:=(Yh guestFn_jdel).
Definition destroy_callee f:=arithmetic_reader 10 f||bool_decide(f=strlit "htab_set") ||bool_decide(f=strlit "sk_make") ||bool_decide(f=strlit "jdel").
Example destroy_directory_checks:checked_frame_control(fun _=>false)destroy_callee destroy=true/\ FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)) /\ FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(make_key,One)) /\ FLOOKUP Yi(strlit "jdel")=Some([(strlit "t",One);(strlit "key",One)],(journal_del,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst arithmetic_reader.
Import QUm.
End QbM4.
Module QbM5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT Qbv Qap Qaa QjU Qeu Qbe Qat Qau QcU Qfu.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YfrG {F}(s t:state 64 F)floor child a b buf ret:code s=Yi ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=scratchStart -> (forall r,r=a \/r=b ->forall base len,YV r base len ->YU buf 64 base len) ->YH child ->YfF s floor child a b ->evaluate(Yh guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->YfF t floor child a b.
Proof.
intros C Buf High ApartBuf(Low&End&_) (Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb)Run.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&Bt&_).
destruct(YjU s t buf ret C Buf ltac:(change scratchStart with 2952790016 in High;change(dimword 64)with 18446744073709551616;lia)Run)as(_&W).
assert(P:forall r,(r=a \/r=b) ->YaT s floor r ->YaT t floor r).
{ intros r Bound R;apply(Yfc s t floor r R D Bt).
intros base len addr Seg(Lo&Hi);specialize(ApartBuf r Bound base len Seg);unfold YU in ApartBuf;apply W;lia. }
assert(H:forall off,off<=176 ->load_table(memory t)child off=load_table(memory s)child off).
{ intros off Small;unfold load_table;f_equal;apply W;right;change(w2n child+280<=2965299200)in End;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold YfF;rewrite !H by lia;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a(or_introl eq_refl)Ra)(conj(P b(or_intror eq_refl)Rb)(conj Apart(conj Ca Cb)))))))).
Qed.
End QbM5.
Module QbM6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT Qad Qbv Qap QjU Qbe Qat Qau.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaT QcF QZ QaR.
Lemma YfrH {F}(s:state 64 F)bs tx msg fence first owns child floor a b:Y7 s bs tx msg fence first owns ->YfF s floor child a b ->load_table(memory s)child 168=load_table(memory s)msg 152 ->load_table(memory s)child 176=load_table(memory s)msg 160 ->forall r,r=a \/r=b ->forall buf count base len,owns buf count ->YV r base len ->YU buf count base len.
Proof.
intros(h&old&fresh&warm&H&Al&Limit&Bsf&Txf&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Group&Unique&Bounds)C Ac St.
inversion Warm as[|? ? ? ? Ba Tail];subst;inversion Tail as[|? ? ? ? Bb End];subst;inversion End;subst.
destruct Ba as((_&Sa) &_),Bb as((_&Sb) &_).
cbn[record_offset]in Sa,Sb.
pose proof C as(Pa&Pb&Wa&Wb&Ra&Rb&_);rewrite Ac in Pa;rewrite St in Pb.
unfold load_table in Pa,Pb;unfold Yl in Sa,Sb;rewrite Sa in Pa;rewrite Sb in Pb;cbn[theWord]in Pa,Pb.
lazymatch type of Pa with Yo a=Yo ?x=>set(account:=x)in*end.
lazymatch type of Pb with Yo b=Yo ?x=>set(storage:=x)in*end.
assert(Ia:List.In account((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
assert(Ib:List.In storage((old++fresh)++[account;storage]))by(apply in_or_app;right;cbn;auto).
assert(Aeq:a=account)by(exact(Yba s floor h a account(proj1 Ra)(proj1(proj1 Group account Ia))Pa)).
assert(Beq:b=storage)by(exact(Yba s floor h b storage(proj1 Rb)(proj1(proj1 Group storage Ib))Pb)).
intros r[->| ->]buf n base len Own Seg.
- rewrite Aeq in Seg;exact(proj2(proj1 Group account Ia)buf n base len Own Seg).
- rewrite Beq in Seg;exact(proj2(proj1 Group storage Ib)buf n base len Own Seg).
Qed.
Import QbM5.
Theorem YfrI {F}(s t:state 64 F)bs tx msg fence first owns child floor a b buf ret:Y7 s bs tx msg fence first owns ->owns buf 64 ->load_table(memory s)child 168=load_table(memory s)msg 152 ->load_table(memory s)child 176=load_table(memory s)msg 160 ->code s=Yi ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->YH child ->YfF s floor child a b ->evaluate(Yh guestFn_sk_make,s)=(Some(panSem.Return ret),t) ->YfF t floor child a b.
Proof.
intros Group Own Ac St C B Fr Rows Run.
pose proof Group as(h&os&fs&ws&Hp&Al&Limit&Bs&Tx&Fence&Top&First&Gb&Gt&Or&Tr&Wr&Gr&Unique&Bounds).
pose proof(Bounds buf 64 Own)as(_&_&End).
apply(YfrG s t floor child a b buf ret C B);[change(w2n Yy)with scratchStart in Limit;lia| |exact Fr|exact Rows|exact Run].
intros r One base len Seg;exact(YfrH s bs tx msg fence first owns child floor a b Group Rows Ac St r One buf 64 base len Own Seg).
Qed.
End QbM6.
Module QbM7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT Qae Qad Qbv Qap Qaa QjU Qbe Qat Qau QcU Qfu.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbh QaR QbM6 QkB QiN QaE Qa9.
Theorem YfrJ {F}(s t:state 64 F)bs tx msg fence first owns child floor a b hp top log:Y7 s bs tx msg fence first owns ->Yn s hp ->owns log YP ->load_table(memory s)child 168=load_table(memory s)msg 152 ->load_table(memory s)child 176=load_table(memory s)msg 160 ->YH child ->YfF s floor child a b ->w2n top<=w2n Yy ->memaddrs t=memaddrs s ->be t=be s ->YUo s t hp top log ->YfF t hp child a b.
Proof.
intros Group Ptr Own Ac St(Low&End&Al)Rows Limit Dom Byte Frame.
pose proof(YyC s bs tx hp msg fence first owns child floor a b Group Ptr Rows Ac St)as At.
pose proof Group as(h&os&fs&ws&H&_&Hi&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds log YP Own)as(_&_&LogEnd).
destruct At as(Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb).
assert(P:forall r,(r=a \/r=b) ->YaT s hp r ->YaT t hp r).
{ intros r One R;apply(Yfc s t hp r R Dom Byte).
pose proof R as((Base&Width&Wide&Rep) &_);intros base len addr Seg(Lo&EndWord).
pose proof(YcE s hp _ _ _ _ Rep Base Wide base len Seg)as(_&_&Bound).
pose proof(YfrH s bs tx msg fence first owns child floor a b Group Rows Ac St r One log YP base len Own Seg)as Sep.
unfold YU in Sep;apply Frame;[left;lia|lia]. }
assert(C:forall off,off<=176 ->load_table(memory t)child off=load_table(memory s)child off).
{ intros off Small;unfold load_table;f_equal;apply Frame;change(w2n child+280<=2965299200)in End;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);change(w2n Yy)with scratchStart in Hi,Limit;[right;lia|lia]. }
unfold YfF;rewrite !C by lia;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a(or_introl eq_refl)Ra)(conj(P b(or_intror eq_refl)Rb)(conj Apart(conj Ca Cb)))))))).
Qed.
End QbM7.
Module QbM8.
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
Import QQ Qaj QT QN QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qab QaA QaZp QaM QaB QaX QaE QaQ Qad Qqb Qr7 Qae Qbe.
Import QiN QbX Qdi.
Import alignment.
Import QlH Qaxw.
Definition YfrK:=Call(Some(None,None))(strlit "htab_del")[Var Local(strlit "t");Var Local(strlit "key")]:prog 64.
Theorem YfrL {F} root(start s t:state 64 F)hp log tab key n ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->reached root start(Yh guestFn_jdel)s ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->Yx t=Yx s \/exists en fin rv next,reached root start(Yh guestFn_htab_del)en/\ evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return rv),fin) /\Yj t=Yj fin/\ Ya en(strlit "t")tab/\Ya en(strlit "key")key/\ aligned 3 next/\w2n hp<=w2n next<=w2n Yy/\ globals en=(globals s|+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w) /\ memaddrs en=memaddrs s/\be en=be s/\YUo s en hp next log.
Proof.
intros M H Fit Bound J Cap T K N At Run.
destruct(YeKR root start s t hp log ret M H Fit Bound J Cap At Run)as[Same|(z&last&next&Site&Pub&Frame&Al&Size&G&D&B&Mem&L)];[left;exact Same|right].
destruct(YaG journal_increment(Seq YfrK(panLang.Return(Const(n2w 0))))z last ret eq_refl Pub)as(u&Inc&Tail).
assert(Nz:FLOOKUP(globals z)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(E:u=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w)z).
{ unfold journal_increment in Inc;rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc.
assert(Add:eval z(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)])=Some(ValWord(n+n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite Nz;reflexivity).
rewrite Add in Inc;destruct(is_valid_value _ _ _ _)in Inc;[now injection Inc|discriminate Inc]. }
subst u;set(u:=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w)z)in*.
assert(AtCall:reached root start YfrK u)by(eapply reached_child;[eapply reached_child;[exact Site|apply seq_right_run;exact Inc]|apply seq_left_run]).
destruct(YaG YfrK _ u last ret eq_refl Tail)as(after&Call&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
destruct(YbP _ _ _ _ _ Call Logic.I)as(vs&pc&ls&rt&rv&fin&Args&Look&Ev&_& ->).
assert(ArgsEq:vs=[ValWord tab;ValWord key]).
{ change(extra.OPT_MMAP(eval u)[Var Local(strlit "t");Var Local(strlit "key")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;change(locals u)with(locals z)in Args.
rewrite(L _(or_introl eq_refl)),(L _(or_intror(or_introl eq_refl))),T,K in Args;now injection Args. }
subst vs;assert(C:code u=Yi).
{ pose proof(evaluate_code_invariant _ _ _ _ Ev)as Cpu;change(code fin=code u)in Cpu.
pose proof(f_equal code Frame)as Ct;change(code t=code fin)in Ct;rewrite<-Cpu,<-Ct,(evaluate_code_invariant _ _ _ _ Run);exact(proj1 M). }
assert(Fn:FLOOKUP Yi(strlit "htab_del")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_del,One)))by(vm_compute;reflexivity).
pose proof Look as LL;unfold lookup_code in LL;rewrite C,Fn in LL;destruct(_&&_)%bool in LL;[injection LL as<- <- <-|discriminate LL].
lazymatch type of Ev with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(SiteEn:reached root start(Yh guestFn_htab_del)en).
{ eapply reached_child;[exact AtCall|apply called_run with(rt:=One);exists[ValWord tab;ValWord key];split;[exact Args|split;[exact Look|exact(YkD _ _ _ _ Call)]]]. }
exists en,fin,rv,next;refine(conj SiteEn(conj Ev(conj Frame(conj eq_refl(conj eq_refl(conj Al(conj Size(conj _(conj D(conj B Mem)))))))))).
change(globals z|+(strlit "journal_n",ValWord(n+n2w 1)%w)=(globals s|+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w));now rewrite G.
Qed.
End QbM8.
Module QbM9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QU Qae Qad Qbv Qap QjU Qbe Qat.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaR QiN QaE Qa9 QbM7 QQ QJ Qac Qab QGb QlH QayH QaJ QVR.
Section Journal.
Context {F}(s t:state 64 F)(bs tx msg fence first:word 64)(owns:word 64->N->Prop)(child tab hp log:word 64)(ret:panSem.v 64).
Hypothesis M:mapped s.
Hypothesis Fr:YH child.
Hypothesis Group:Y7 s bs tx msg fence first owns.
Hypothesis Ptr:Yn s hp.
Hypothesis Own:owns log YP.
Hypothesis Ac:load_table(memory s)child 168=load_table(memory s)msg 152.
Hypothesis St:load_table(memory s)child 176=load_table(memory s)msg 160.
Hypothesis J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log).
Hypothesis Cap:FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)).
Hypothesis T:Ya s(strlit "t")tab.
Context(floor:word 64)(a b row:table_instance).
Hypothesis Seed:YfF s floor child a b.
Hypothesis Target:Yo row=tab.
Hypothesis Ready:Ybl s hp row.
Hypothesis ApartA:Yau(YV a)row.
Hypothesis ApartB:Yau(YV b)row.
Hypothesis ApartLog:Yau(fun p size=>p=log/\size=YP)row.
Local Lemma YfrM:w2n hp<=w2n Yy/\w2n log+YP<=dimword 64.
Proof.
destruct Group as(h&os&fs&ws&H&_&Hi&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-;pose proof(Bounds log YP Own)as(_&_&Bound);pose proof(w2n_lt hp);lia.
Qed.
Local Lemma YfrN en last rv top count:mapped en ->Ya en(strlit "t")tab ->w2n hp<=w2n top<=w2n Yy ->globals en=(globals s|+(strlit "heap_ptr",ValWord top))|+(strlit "journal_n",ValWord count) ->memaddrs en=memaddrs s ->be en=be s ->YUo s en hp top log -> ((exists k v,Ya en(strlit "key")k/\Ya en(strlit "value")v/\evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),last)) \/evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return rv),last)) ->YfF last hp child a b.
Proof.
intros Mapped Tab(Grow&Hi)G D B W E.
pose proof(YfrJ s en bs tx msg fence first owns child floor a b hp top log Group Ptr Own Ac St Fr Seed Hi D B W)as R.
pose proof(Yebz s en hp top log row Ready ApartLog Grow D B W)as Live.
assert(H:Yn en top)by(unfold Yn;rewrite G,!FLOOKUP_UPDATE;reflexivity).
rewrite<-Target in Tab;exact(YeL6 en last hp top child a b row rv R Fr Grow Live ApartA ApartB H Hi Mapped Tab E).
Qed.
Theorem YfrO key value:Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->YfF t hp child a b.
Proof.
intros Key Value Run;destruct YfrM as(Fit&Bound).
destruct(YEM _ s s t hp log tab key value ret M Ptr Fit Bound J Cap T Key Value(reached_root _ _)Run)as(en&last&rv&top&n&At&E&Frame&_&Tab&K&V&_&Size&_&G&D&B&W).
apply(YdDW last t hp child a b(f_equal(@memory _ _)Frame)(f_equal(@memaddrs _ _)Frame)(f_equal(@be _ _)Frame)).
apply(YfrN en last rv top _(path_mapped _ _ _ _ M At)Tab Size G D B W);left;exists key,value;auto.
Qed.
End Journal.
End QbM9.
Module QbMA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QU Qbv Qap Qbe Qat.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaR QiN QaE Qa9 QQ QJ Qab QHX QBA QbM9.
Section JournalEntry.
Context {F}(s t:state 64 F)(bs tx hp log buf msg fence first child tab kind:word 64)(outer:table_instance)(rows:list table_instance)(owns:word 64->N->Prop)(ret:panSem.v 64).
Hypothesis M:mapped s.
Hypothesis Fr:YH child.
Hypothesis Group:Y7 s bs tx msg fence first owns.
Hypothesis Tx:owns tx 72.
Hypothesis Log:owns log YP.
Hypothesis Reg:forall r,List.In r rows ->forall b n,YV r b n ->owns b n.
Hypothesis Dir:YnR s tx hp log buf outer rows.
Hypothesis Ac:load_table(memory s)child 168=load_table(memory s)msg 152.
Hypothesis St:load_table(memory s)child 176=load_table(memory s)msg 160.
Hypothesis Known:Yx1 s tx(Yo outer)rows tab kind.
Hypothesis T:Ya s(strlit "t")tab.
End JournalEntry.
End QbMA.
Module QbMB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qdc ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX.
Import SourceSemantics.
Import Qac QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import Qac QhI QbY Qab Qat QfS Qa0 Qa9.
Import alignment.
Import Qhl ProtectedGlobal.
Import Qap Qbv QaR QkB Qb0t Qac QjI QadG.
Theorem YfrP {F}(start s t:state 64 F)bs tx msg fence first owns child ret:mapped start ->reached(Yh guestFn_destroy_storage)start(Yh guestFn_htab_set)s ->Y7 s bs tx msg fence first owns ->YH child ->load_table(memory s)child 168=load_table(memory s)msg 152 ->load_table(memory s)child 176=load_table(memory s)msg 160 ->YBh s child ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YBh t child.
Proof.
intros M Visit Group Fr Ac St(floor&a&b&Bound&Rows)Run.
pose proof Group as(hp&os&fs&ws&Ptr&Al&Lim&Bs&Tx&Fence&Top&First&Gb&Ts&O&T&W&Gr&Unique&Bounds).
destruct(Y2V start s tx(proj1 M)Visit Ts)as(tab&addr&_&Field&Tab&Key&Val).
pose proof(YyC s bs tx hp msg fence first owns child floor a b Group Ptr Rows Ac St)as At.
exists hp,a,b;split;[exact Bound|].
apply(YdBX s t bs tx msg fence first owns child hp a b transaction_fields(Build_record_table 24 52 56 32)tab addr(n2w 1)ret Group Ptr At Fr Ac St);[discriminate|unfold owner_rows,tx_rows;cbn;tauto|exact Field|exact(path_mapped _ _ _ _ M Visit)|exact Tab|exact Key|exact Val|exact Run].
Qed.
End QbMB.
Module QbMC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qfc QJ Qab Qbf QN QT.
Open Scope N_scope.
Local Definition set_body:=Yh guestFn_set_account.
Local Definition delete_storage_body:=Yh guestFn_destroy_storage.
Local Definition destroy_body:=Yh guestFn_destroy_account.
Local Definition commit_body:=Yh guestFn_modify_state_commit.
Local Definition account_writes f:bool:=bool_decide(f=strlit "set_account")||bool_decide(f=strlit "destroy_storage").
Local Definition commit_calls f:bool:=account_writes f||bool_decide(f=strlit "destroy_account")||arithmetic_reader 8 f.
Local Example commit_control_checked:checked_frame_control(fun _=>false)account_writes destroy_body=true/\ checked_frame_control(fun _=>false)commit_calls commit_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example commit_leaf_declarations:FLOOKUP Yi(strlit "set_account")=Some([(strlit "addr",One);(strlit "a",One)],(set_body,One)) /\ FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(delete_storage_body,One)) /\ FLOOKUP Yi(strlit "destroy_account")=Some([(strlit "addr",One)],(destroy_body,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Yi evaluate.
Import QjI.
Section Rows.
Context {F}(s t:state 64 F)(child:word 64)(ret:panSem.v 64).
Local Abbreviation P:=(fun u:state 64 F=>YBh u child).
Hypothesis C:code s=Yi.
Hypothesis Leaves:forall b en last rv, (b=set_body \/b=delete_storage_body) ->reached commit_body s b en ->evaluate(b,en)=(Some(panSem.Return rv),last) ->P en ->P last.
End Rows.
End QbMC.
Module QbMD.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QN QT QJ Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QaQ Qac Qae Qab QN8 QBA QaE Qaxk.
Import ProtectedGlobal.
Import QN9 Qau.
Import QaT.
Import QHX Qa9 Qay2.
Import Parameters.
Import QBA QaJ QiN QN8 QN9 Qb0v Qb0x Qb0y QVR QbM8 Qm5.
Theorem YfrQ {F}(s t:state 64 F)tx hp log buf outer rows n tab addr ret:mapped s ->w2n tx+72<=w2n hp ->88<=w2n tx ->88<=w2n log ->w2n log+YP<=w2n tx ->YnR s tx hp log buf outer rows ->Yebs s tx hp log outer rows n ->Ya s(strlit "t")tab ->Ya s(strlit "key")addr ->Yx1 s tx(Yo outer)rows tab hp ->YeJw s tx hp log outer rows ->YCJ(Yh guestFn_jdel)s log ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->exists top c,w2n hp<=w2n top/\(c=n \/w2n c=w2n n+1) /\YnR t tx top log buf outer rows/\Yebs t tx top log outer rows c.
Proof.
intros M End Tx Low Hi D Hist T K Good(r&Target&Ready&Apart)U Run.
unfold Ya in Target;rewrite T in Target;injection Target as Id;subst tab.
pose proof D as(_&_&_&_&H&Fit&Log&Limit&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&BE&_).
destruct(YfrL _ s s t hp log(Yo r)addr n ret M H Fit ltac:(pose proof(w2n_lt hp);lia)Log Limit T K(proj1 Hist)(reached_root _ _)Run)as[Same|(en&fin&rv&next&At&Ev&Exit&Te&Ke&Al&Size&G&Dom&Byte&Mem)].
- pose proof(f_equal snd Same:globals t=globals s)as Names;pose proof(f_equal fst Same:memory t=memory s)as Memory.
assert(Final:Yn t hp)by(unfold Yn;rewrite Names;exact H).
assert(Dt:YnR t tx hp log buf outer rows).
{ apply(YeJb s t tx hp hp log buf outer rows D End Final(proj1(proj2(proj2(proj2 D))))ltac:(lia));[intros;rewrite Names;reflexivity|exact Domain|exact BE|intros;rewrite Memory;reflexivity]. }
destruct(Yebx true s t tx hp hp log buf outer rows n(Yo r)addr ret M End Low D Hist T K Good U Run Final ltac:(intros;rewrite Memory;reflexivity))as(c&Choice&Last).
exists hp,c;exact(conj(N.le_refl _) (conj Choice(conj Dt Last))).
- destruct(Yeby s en tx hp next log buf outer rows(n+n2w 1)%w D End Hi Al Size G Dom Byte Mem)as(Dir&Words).
assert(Re:Ybl en next r).
{ refine(Yebz s en hp next log r Ready _(proj1 Size)Dom Byte Mem).
intros b len d k Own Seg;exact(Apart b len d k(or_intror Own)Seg). }
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(YeJx en fin tx next log buf outer rows rv Dir Tx ltac:(lia)Low ltac:(lia)Me(ex_intro _ r(conj Te(conj Re Apart)))(or_intror Ev))as(top&Grow&Done&_).
pose proof(YeJl fin t _ _ _ _ _ _ Exit Done)as Dt.
pose proof Dt as(_&_&_&_&Ht&_).
assert(Word:forall a,YD tx 72 a ->memory t a=memory s a).
{ intros a Cell;rewrite(f_equal(@memory _ _)Exit:memory t=memory fin),<-(Words a Cell).
apply(Ywu en fin r next rv Re(proj1 Me)Te Ev).
intros(b&len&Seg&L&R);pose proof(Apart tx 72 b len(or_introl(or_introl(conj eq_refl eq_refl)))Seg)as Gap;unfold YU in Gap;unfold YD in Cell;lia. }
destruct(Yebx true s t tx hp top log buf outer rows n(Yo r)addr ret M End Low D Hist T K Good U Run Ht Word)as(c&Choice&Last).
exists top,c;split;[lia|exact(conj Choice(conj Dt Last))].
Qed.
End QbMD.
Module QbME.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QN QT QJ Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QaQ Qab.
Import ProtectedGlobal.
Import Qaf.
Import QaT.
Import Qa9.
Import Parameters.
Import QG QiN Qaxr QbX.
Import list.
Lemma YfrR {F}(deleting:bool)(start s:state 64 F):let body:=if deleting then Yh guestFn_jdel else Yh guestFn_jset in code start=Yi ->reached QG.entry_call start body s ->exists tab key,Ya s(strlit "t")tab/\Ya s(strlit "key")key/\ (deleting=false ->exists val,Ya s(strlit "value")val).
Proof.
intros body C At.
assert(Kind:body=Yh guestFn_jset \/body=Yh guestFn_jdel)by(destruct deleting;auto).
destruct(YeKF start s body C Kind At)as(k&f&x&xs&caller&ls&rt&Path&N&_& (vs&Args&Lookup&Tick) & ->).
unfold journal_name in N;apply Bool.orb_true_iff in N as[N|N];apply bool_decide_spec in N;subst f;unfold lookup_code in Lookup;rewrite(YN _ _ C _ _ Path)in Lookup.
- assert(D:FLOOKUP Yi(strlit "jset")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_jset,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_&&_)%bool eqn:Shape in Lookup;[injection Lookup as Ebody Els Ert;subst ls|discriminate Lookup].
apply andb_true_iff in Shape as(_&Types);apply bool_decide_spec in Types.
inversion Types as[|? a ? ? A Rest1];subst.
inversion Rest1 as[|? b ? ? B Rest2];subst.
inversion Rest2 as[|? c ? ? V Rest3];subst.
inversion Rest3;subst.
destruct(YfI a(eq_sym A))as(tab& ->).
destruct(YfI b(eq_sym B))as(key& ->).
destruct(YfI c(eq_sym V))as(value& ->).
exists tab,key;split;[reflexivity|split;[reflexivity|intro;exists value;reflexivity]].
- assert(D:FLOOKUP Yi(strlit "jdel")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_jdel,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_&&_)%bool eqn:Shape in Lookup;[injection Lookup as BodyEq Els Ert;subst ls|discriminate Lookup].
assert(Del:deleting=true)by(destruct deleting;[reflexivity|discriminate BodyEq]).
apply andb_true_iff in Shape as(_&Types);apply bool_decide_spec in Types.
inversion Types as[|? a ? ? A Rest1];subst.
inversion Rest1 as[|? b ? ? B Rest2];subst.
inversion Rest2;subst.
destruct(YfI a(eq_sym A))as(tab& ->).
destruct(YfI b(eq_sym B))as(key& ->).
exists tab,key;split;[reflexivity|split;[reflexivity|discriminate]].
Qed.
End QbME.
Module QbMF.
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
Import Qa9 Qat QT QU QN Qha Qab QaT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qef.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import QaQ.
Import QG QEC.
Import QaT.
Import Qaxr.
Import QbX QiN.
Lemma YfrS {F}(s:state 64 F)f x xs ls rt:code s=Yi ->journal_name f=true ->QJ.entry_call s f(x::xs)(Yh guestFn_jset)ls rt ->f=strlit "jset" /\exists tab,Ya(set_locals ls(dec_clock s))(strlit "t")tab/\eval s x=Some(ValWord tab).
Proof.
intros C Name(vs&Args&Lookup&Tick).
change(extra.OPT_MMAP(eval s)(x::xs)=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;destruct(eval s x)as[v|]eqn:E in Args;[|discriminate Args].
destruct(extra.OPT_MMAP(eval s)xs)as[tail|]in Args;[|discriminate Args];injection Args as<-.
unfold journal_name in Name;apply Bool.orb_true_iff in Name as[N|N];apply bool_decide_spec in N;subst f;unfold lookup_code in Lookup;rewrite C in Lookup.
- assert(D:FLOOKUP Yi(strlit "jset")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_jset,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_&&_)%bool eqn:G in Lookup;[injection Lookup as<- <-|discriminate Lookup].
apply andb_true_iff in G as(_&Types);apply bool_decide_spec in Types;inversion Types as[|a b aa bb Sh Rest];subst.
destruct(YfI v(eq_sym Sh))as(tab& ->);split;[reflexivity|exists tab;destruct tail as[|a[|b rest]];split;congruence||reflexivity].
- assert(D:FLOOKUP Yi(strlit "jdel")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_jdel,One)))by(vm_compute;reflexivity).
rewrite D in Lookup;destruct(_&&_)%bool in Lookup;discriminate Lookup.
Qed.
End QbMF.
Module QbMG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import panLang.
Import Ast.
Import QN QT Qap Qbe Qat.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiN Qa9 QJ Qab QbM9 Qaxr.
Local Abbreviation direct_set off key value:=(panLang.Call(Some(None,None))(strlit "jset")[YeKB off;key;value]).
End QbMG.
Module QbMH.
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
Import Qcq Qa9 Qat QT QU QN Qha Qab QaT Qa0 QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qax3 QKz Qef Qkl Q2U.
Import QBC SiteTracker.
Import Permutation.
Import Qawz.
Import lemmas.
Import QiN QaQ.
Import Qfu Qpl.
Import Qb0o Qb0t.
Local Abbreviation destroy:=(Yh guestFn_destroy_storage).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Local Abbreviation make_key:=(Yh guestFn_sk_make).
Local Abbreviation journal_del:=(Yh guestFn_jdel).
Import QUm QbM4 Qap.
Import alignment.
Import Qaxr Qly QoD.
Import lemmas.
Definition YfrT:prog 64:=panLang.Call(Some(None,None))(strlit "jset")[YeKB 48;Var Local(strlit "h");Var Local(strlit "sl")].
Definition YfrU:prog 64:=Seq(Store(Var Local(strlit "sl"))(Var Local(strlit "code"))) (Seq(Store(increment(strlit "sl")(n2w 8))(Var Local(strlit "code_len")))YfrT).
Definition YFy:prog 64:=DecCall(strlit "sl")One(strlit "alloc")[Const(n2w 16)]YfrU.
Local Lemma YfrV {F}(s t:state 64 F)de ve addr word:eval s de=Some(ValWord addr) ->eval s ve=Some(ValWord word) ->evaluate(Store de ve,s)=(None,t) ->locals t=locals s/\globals t=globals s/\forall p,p<>addr ->memory t p=memory s p.
Proof.
intros D V E;pose proof(Yac0 s t de ve addr(panSem.Word word)D V E)as W.
destruct(store_step de ve s t None E)as[(X&_)|(_&d&v&m&_&_&_& ->)];[discriminate X|exact(conj eq_refl(conj eq_refl W))].
Qed.
End QbMH.
Module QJl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qap Qgk QaH QJ Qa3 FrameIterationWork QaP Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap FrameIterationWork.
Import Parameters.
Import Qbp QaX Qcs Qef.
Import ProtectedGlobal.
Import Qr7 Qbe QJ.
Import lemmas.
Import extra.
Import QaQ Qat Qa9.
Definition YiK:=match Yh guestFn_set_code with|DecCall _ _ _ _(Seq _(DecCall _ _ _ _ updates))=>updates|_=>panLang.Skip end.
End QJl.
Module Q5C.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QJ Qap QJl.
Import asm.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YWS:exp 64:=Cmp Equal(Var Local(strlit "eq")) (panLang.Const(n2w 0)).
Definition YfrW:=match YiK with Seq _(DecCall _ _ _ _ body)=>body|_=>panLang.Skip end.
End Q5C.
Module QbMI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qap Qgk QaH QJ Qa3 FrameIterationWork QaP Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap FrameIterationWork.
Import Parameters.
Import Qbp QaX Qcs Qef.
Import ProtectedGlobal.
Import Qr7 Qbe QJ.
Import lemmas.
Import extra.
Definition Y2s:prog 64:=Seq(Call(Some(Some(Local,strlit "a"),None))(strlit "acct_copy")[Var Local(strlit "a")]) (Seq(Store(increment(strlit "a")(n2w 48))(Var Local(strlit "h"))) (Seq(Call(Some(None,None))(strlit "modify_state_commit")[Var Local(strlit "addr");Var Local(strlit "a")])(panLang.Return(Const(n2w 0))))).
End QbMI.
Module Q7g.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ Qap Qaa Qgk QaH QJ Qaf Qa3 FrameIterationWork QaP Qab QaA QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap Qaa FrameIterationWork.
Import Parameters.
Import Qbp QaX Qcs Qef.
Import ProtectedGlobal Qa4.
Import Qae Qbj QaA Qaa Qad Qr7 Qbe QJ.
Import lemmas.
Import extra.
Import QbMI QajP Qby QbMH Qab Qtb.
Local Definition copy_a:prog 64:=Call(Some(Some(Local,strlit "a"),None))(strlit "acct_copy")[Var Local(strlit "a")].
Local Example copy_names:forallb(fun key=>call_global_check key(preserves_key key 5)copy_a)[strlit "bal_accounts";strlit "bal_idx_accts"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfrX {F}(s t:state 64 F)hp hash ret:mapped s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Ya s(strlit "h")hash ->evaluate(Y2s,s)=(Some(panSem.Return ret),t) ->exists en fin value,reached Y2s s(Yh guestFn_modify_state_commit)en/\ (forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) /\ Ya en(strlit "a")hp/\table_heap_frame s en hp(Yac hp(n2w 56)) /\ (forall key,List.In key[strlit "bal_accounts";strlit "bal_idx_accts"] ->FLOOKUP(globals en)key=FLOOKUP(globals s)key) /\ evaluate(Yh guestFn_modify_state_commit,en)=(Some(panSem.Return value),fin) /\Yj t=Yj fin/\forall a,scratchStart<=w2n a ->memory en a=memory s a.
Proof.
intros M H Al Fit Hv Run.
unfold Y2s in Run.
lazymatch type of Run with evaluate(Seq ?q ?rest,_)=_=>destruct(YdO q rest s _ _(YnG q eq_refl)Run)as(u&Copy&Tail);pose proof(reached_child Y2s s _ _ _ _(reached_root _ _)(seq_right_run q rest s u Copy))as At end.
destruct(YdbW s u(strlit "a")hp M H Al Fit Copy)as(Au&End&_&Fm&HighCopy).
assert(Hu:Ya u(strlit "h")hash)by(unfold Ya;rewrite(Yl4(strlit "h")copy_a eq_refl s u None Copy I);exact Hv).
lazymatch type of Tail with evaluate(Seq ?q ?rest,_)=_=>destruct(YdO q rest u _ _(YnG q eq_refl)Tail)as(v&Put&Next);pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest u v Put))as St end.
assert(Dest:eval u(increment(strlit "a")(n2w 48))=Some(ValWord(hp+n2w 48)%w))by(exact(Ybj u _ _ _ Au)).
destruct(QbMH.YfrV u v(increment(strlit "a")(n2w 48)) (Var Local(strlit "h")) (hp+n2w 48)%w hash Dest Hu Put)as(Loc&G&W).
destruct(evaluate_invariants _ _ _ _ Put)as(D&_&Bt&_).
assert(Updated:table_heap_frame s v hp(Yac hp(n2w 56))).
{ destruct Fm as[Old New Align Span Bs Ts Dom Byte Older].
constructor;[exact Old|unfold Yn;now rewrite G|exact Align|exact Span|now rewrite G|now rewrite G|exact(eq_trans D Dom)|exact(eq_trans Bt Byte)|].
intros x Bound;rewrite W;[exact(Older x Bound)|intros ->;rewrite Yq in Bound by(pose proof(w2n_lt Yy);lia);lia]. }
lazymatch type of Next with evaluate(Seq ?q ?rest,_)=_=>destruct(YdO q rest v _ _(YnG q eq_refl)Next)as(z&Commit&Ret);pose proof(reached_child _ _ _ _ _ _ St(seq_left_run q rest v))as Site end.
destruct(Ydh v z None _ _ Commit)as(p&ls&sh&value&fin&Ent&Body&Last&Nm).
pose proof(reached_child _ _ _ _ _ _ Site(called_run _ _ _ _ _ _ _ Ent))as Visit.
pose proof Ent as(args&Get&Look&Tick).
assert(Fs:FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(Yh guestFn_modify_state_commit,One)))by(vm_compute;reflexivity).
assert(Acopy:Ya v(strlit "a")hp)by(unfold Ya;now rewrite Loc).
cbn[extra.OPT_MMAP eval]in Get;rewrite Acopy in Get;destruct(FLOOKUP(locals v)(strlit "addr"))as[addr|]eqn:Addr in Get;[injection Get as<-|discriminate Get].
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ Site),Fs in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
pose proof(Yqg _ _ _ Ret)as ->.
eexists;exists fin,value;refine(conj Visit(conj _(conj eq_refl(conj _(conj _(conj Body(conj Last _))))))).
- intros key Key;unfold Ya in Key;rewrite Loc,(Yl4(strlit "addr")copy_a eq_refl s u None Copy I),Key in Addr;injection Addr as<-;reflexivity.
- eapply(Yd3e s v);[reflexivity|exact Updated].
- intros key K;change(FLOOKUP(globals v)key=FLOOKUP(globals s)key);rewrite G.
pose proof copy_names as All;rewrite forallb_forall in All;exact(YbU key _(YbM key 5)copy_a(All key K)s u None(proj1 M)Copy).
- intros a High;change(memory v a=memory s a);rewrite W;[exact(HighCopy a High)|].
intros ->;pose proof(proj2(table_heap_span _ _ _ _ Fm))as Bound.
change(w2n(Yac hp(n2w 56))<=2952790016)in Bound;change(2952790016<=w2n(hp+n2w 48)%w)in High;rewrite Yq in High by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem YfrY {F}(s t:state 64 F)hp hash ret:mapped s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Ya s(strlit "h")hash ->evaluate(Y2s,s)=(Some(panSem.Return ret),t) ->exists en fin value,reached Y2s s(Yh guestFn_modify_state_commit)en/\ (forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) /\ Ya en(strlit "a")hp/\table_heap_frame s en hp(Yac hp(n2w 56)) /\ (forall key,List.In key[strlit "bal_accounts";strlit "bal_idx_accts"] ->FLOOKUP(globals en)key=FLOOKUP(globals s)key) /\ evaluate(Yh guestFn_modify_state_commit,en)=(Some(panSem.Return value),fin) /\Yj t=Yj fin.
Proof.
intros M HP Al Fit Hash Run;destruct(YfrX s t hp hash ret M HP Al Fit Hash Run)as(en&fin&v&At&Key&A&Heap&Names&E&Last&_).
exists en,fin,v;auto 12.
Qed.
Import Qlc.
End Q7g.
Module QbMJ.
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
Import Qcq Qa9 Qat Qbj Qad QT QU QQ QN Qha Qab QaT Qa0 QJ Qaa Qae Qaf.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qax3 QKz Qef Qkl Q2U.
Import QBC SiteTracker.
Import Permutation.
Import Qawz.
Import lemmas.
Import QiN QZ QaQ.
Import Qfu Qpl.
Import QG Qb0o Qb0t.
Local Abbreviation destroy:=(Yh guestFn_destroy_storage).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Local Abbreviation make_key:=(Yh guestFn_sk_make).
Local Abbreviation journal_del:=(Yh guestFn_jdel).
Import QUm QbM4 Qap QbMC QG.
Import alignment.
Import QaZ Qbb Qbk Qaxr QaC Quu.
Import lemmas.
Import QbMH Qak QbMF Qaxs Qbj Qby Qmv Qab.
Theorem YfrZ {F}(s t:state 64 F)hp tx hash codeptr n:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Ya s(strlit "h")hash ->Ya s(strlit "code")codeptr ->Ya s(strlit "code_len")n ->evaluate(YFy,s)=(None,t) ->exists en fin val tab,reached YFy s(Yh guestFn_jset)en/\ Ya en(strlit "t")tab/\Ya en(strlit "key")hash/\Ya en(strlit "value")hp/\ Yl en tx 48=Word tab/\table_heap_frame s en hp(Yac hp(n2w 16)) /\ (forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals en)k=FLOOKUP(globals s)k) /\ evaluate(Yh guestFn_jset,en)=(Some(panSem.Return val),fin) /\Yj t=Yj fin/\forall a,w2n Yy<=w2n a ->memory en a=memory s a.
Proof.
intros Ms H Fit Ts Hs Code Len Run;pose proof(reached_root YFy s)as At.
destruct(Yhn _ _ _ _ _ s t Run)as(args&p&ls&sh&val&z&last&Args&Look&Al&Stores& ->).
change(Some[ValWord(n2w 16)]=Some args)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
assert(Tick:clock s<>0)by(exact(YHU _ _ _ _ _ s _ Run)).
assert(Ent:QJ.entry_call s(strlit "alloc")[Const(n2w 16)]p ls sh)by(exists[ValWord(n2w 16)];auto).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Al with evaluate(_,?en)=_=>destruct(Yd8 en z(n2w 16)val(proj1 Ms)eq_refl Al)as(base&P&Size&Hi& -> &Mem&G)end.
change(Yn s base)in P;unfold Yn in H,P;rewrite H in P;injection P as<-;specialize(Size Fit);change(w2n hp+16<=w2n(Yac hp(n2w 16)))in Size.
pose proof(reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ _ _ _ _ _ _ Ent Al eq_refl eq_refl))as Start.
lazymatch type of Stores with evaluate(_,?entry)=_=>set(b:=entry)in*end.
assert(Sl:Ya b(strlit "sl")hp)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Cb:Ya b(strlit "code")codeptr)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Code).
assert(Nb:Ya b(strlit "code_len")n)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
destruct(Ya5 _ _ _ _ Stores)as(u&S0&Tail);destruct(Ya5 _ _ _ _ Tail)as(v&S8&Put).
destruct(QbMH.YfrV b u(Var Local(strlit "sl"))(Var Local(strlit "code"))hp codeptr Sl Cb S0)as(Lu&Gu&W0).
assert(Su:Ya u(strlit "sl")hp)by(unfold Ya;rewrite Lu;exact Sl).
assert(Nu:Ya u(strlit "code_len")n)by(unfold Ya;rewrite Lu;exact Nb).
destruct(QbMH.YfrV u v(increment(strlit "sl")(n2w 8))(Var Local(strlit "code_len")) (hp+n2w 8)%w n(Ybj _ _ _ _ Su)Nu S8)as(Lv&Gv&W8).
pose proof(reached_child _ _ _ _ _ _ Start(seq_right_run _ _ _ _ S0))as Next.
pose proof(reached_child _ _ _ _ _ _ Next(seq_right_run _ _ _ _ S8))as Visit.
assert(Global:globals v=globals s|+(strlit "heap_ptr",ValWord(Yac hp(n2w 16))))by(rewrite Gv,Gu;exact G).
assert(Ptr:Yn v(Yac hp(n2w 16)))by(unfold Yn;rewrite Global,FLOOKUP_UPDATE;reflexivity).
pose proof(Qbb.YbH _ _ _ _ Visit)as D.
pose proof(Qbk.reached_byte_order _ _ _ _ Visit)as B.
assert(Keep:forall addr,w2n addr+8<=w2n hp \/scratchStart<=w2n addr ->memory v addr=memory s addr).
{ intros addr Bound;rewrite W8,W0;[exact(f_equal(fun m=>m addr)Mem)|intro Eq;subst addr;change(w2n Yy)with scratchStart in Hi;lia|intro Eq;subst addr;rewrite Yq in Bound by(change(dimword 64)with 18446744073709551616;change(w2n Yy)with 2952790016 in Hi;lia);change(w2n Yy)with scratchStart in Hi;lia]. }
destruct(Ydh v last None _ _ Put)as(pc&env&rt&value&fin&EntJ&Body&Last&_).
pose proof(reached_child _ _ _ _ _ _ Visit(called_run _ _ _ _ _ _ _ EntJ))as Enter.
pose proof(YN _ _(proj1 Ms)_ _ Visit)as Cv.
assert(Fs:FLOOKUP Yi(strlit "jset")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_jset,One)))by(vm_compute;reflexivity).
pose proof EntJ as(vs&Av&Lk&_);pose proof(Yal v _ _ _ _ _ _ _ _ Cv Fs Lk)as ->.
destruct(YfrS v(strlit "jset")(YeKB 48)[Var Local(strlit "h");Var Local(strlit "sl")]env rt Cv eq_refl EntJ)as(_&tab&Tab&Tv).
assert(Hv:Ya v(strlit "h")hash).
{ unfold Ya;rewrite Lv,Lu;unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hs. }
assert(Sv:Ya v(strlit "sl")hp)by(unfold Ya;rewrite Lv;exact Su).
change(extra.OPT_MMAP(eval v)[YeKB 48;Var Local(strlit "h");Var Local(strlit "sl")]=Some vs)in Av.
cbn[extra.OPT_MMAP]in Av;rewrite Tv in Av;cbn[eval]in Av;rewrite Hv,Sv in Av;injection Av as<-.
unfold lookup_code in Lk;rewrite Cv,Fs in Lk;destruct(_&&_)%bool in Lk;[injection Lk as<- <-|discriminate Lk].
assert(TvName:FLOOKUP(globals v)(strlit "ts")=Some(ValWord tx))by(rewrite Global,FLOOKUP_UPDATE;exact Ts).
pose proof(YeKG v tx 48 tab TvName Tv)as Slot.
eexists;exists fin,value,tab;refine(conj Enter(conj Tab(conj eq_refl(conj eq_refl(conj(proj2 Slot)(conj _(conj _(conj Body(conj Last _))))))))).
- constructor;[exact H|exact Ptr|apply YmB|lia| | |exact D|exact B|intros;apply Keep;auto];lazymatch goal with|- _=FLOOKUP(globals s)?k=>change(FLOOKUP(globals v)k=FLOOKUP(globals s)k);rewrite Global,FLOOKUP_UPDATE;reflexivity end.
- intros k Ne;change(FLOOKUP(globals v)k=FLOOKUP(globals s)k);rewrite Global,FLOOKUP_UPDATE;destruct(decide _);congruence.
- intros a High;apply Keep;right;exact High.
Qed.
Theorem Yfra {F}(s t:state 64 F)hp tx hash codeptr n:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Ya s(strlit "h")hash ->Ya s(strlit "code")codeptr ->Ya s(strlit "code_len")n ->evaluate(YFy,s)=(None,t) ->exists en fin val tab,reached YFy s(Yh guestFn_jset)en/\ Ya en(strlit "t")tab/\Ya en(strlit "key")hash/\Ya en(strlit "value")hp/\ Yl en tx 48=Word tab/\table_heap_frame s en hp(Yac hp(n2w 16)) /\ (forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals en)k=FLOOKUP(globals s)k) /\ evaluate(Yh guestFn_jset,en)=(Some(panSem.Return val),fin) /\Yj t=Yj fin.
Proof.
intros M HP Max Ts Hash Code Len Run;destruct(YfrZ s t hp tx hash codeptr n M HP Max Ts Hash Code Len Run)as(en&fin&v&tab&V&T&K&N&Slot&Heap&Names&E&Last&_).
exists en,fin,v,tab;auto 12.
Qed.
End QbMJ.
Module QbMK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QJ Qaf QY QQ Qap QbMH QJl Qc0 Qtb QbC QU QaA QB3.
Import asm.
Import extra.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Q5C Q7g QbMJ Qby Qab QZ Qtb QU Qac Qad Qae.
Open Scope N_scope.
Section Updates.
Context {F:Type}(s:state 64 F)(P:state 64 F->Prop)(tx ptr n hash:word 64).
Local Abbreviation root:=YiK.
Hypothesis M:mapped s.
Hypothesis Same:forall x y,Yj y=Yj x ->P x ->P y.
Hypothesis Heap:forall x,P x ->exists hp,Yn x hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yy.
Hypothesis Transfer:forall x y hp top,mapped x ->table_heap_frame x y hp top -> (forall k,List.In k[strlit "bal_accounts";strlit "bal_idx_accts"] ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->P x ->P y.
Hypothesis Publish:forall x y v tab desc,reached root s(Yh guestFn_jset)x ->Ya x(strlit "t")tab ->Ya x(strlit "key")hash ->Ya x(strlit "value")desc ->Yl x tx 48=Word tab ->P x ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),y) ->P y.
Hypothesis Account:forall b x y v,(b=Yh guestFn_get_account \/b=Yh guestFn_modify_state_commit) ->reached root s b x ->(forall key,Ya s(strlit "addr")key ->Ya x(strlit "addr")key) ->P x ->evaluate(b,x)=(Some(panSem.Return v),y) ->P y.
Theorem Yfrb t ret:FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Ya s(strlit "h")hash ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")n ->evaluate(root,s)=(Some(panSem.Return ret),t) ->P s ->P t.
Proof.
intros Ts Hash Code Len Run Ps.
set(g:=If YWS YFy panLang.Skip).
set(q:=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]YfrW).
change(evaluate(Seq g q,s)=(Some(panSem.Return ret),t))in Run.
assert(Exit:forall(u v:state 64 F)w,evaluate(g,u)<>(Some(panSem.Return w),v)).
{ intros u v w E;exact(no_return_sound(g,u)eq_refl _ _ E w eq_refl). }
destruct(YdO g q s t ret Exit Run)as(u&Test&Rest).
pose proof(reached_root YiK s)as Root.
pose proof(reached_child _ _ _ _ _ _ Root(seq_left_run g q s))as Guard.
pose proof(reached_child _ _ _ _ _ _ Root(seq_right_run g q s u Test))as Next.
assert(Pu:P u).
{ destruct(YrC _ _ _ _ Test)as[(flag&V&NZ&Install)| ->];[|exact Ps].
assert(Site:reached root s YFy s).
{ eapply reached_child;[exact Guard|];pose proof(branch_run YWS YFy panLang.Skip s flag V)as B.
destruct(bool_decide(flag=n2w 0))eqn:Is;[apply bool_decide_spec in Is;contradiction|exact B]. }
destruct(Heap s Ps)as(hp&H&Al&Max).
destruct(Yfra s u hp tx hash ptr n M H Max Ts Hash Code Len Install)as(x&fin&v&tab&Visit&T&K&Val&Slot&Fm&G&Ev&Back).
apply(Same fin u Back).
exact(Publish x fin v tab hp(reached_trans _ _ _ _ _ _ Site Visit)T K Val Slot(Transfer s x _ _ M Fm ltac:(intros k[<-|[<-|[]]];apply G;discriminate)Ps)Ev). }
assert(Address:forall key,Ya s(strlit "addr")key ->Ya u(strlit "addr")key)by(intros key K;unfold Ya;rewrite(Yl4(strlit "addr")g eq_refl _ _ _ Test I);exact K).
assert(Hu:Ya u(strlit "h")hash)by(unfold Ya;rewrite(Yl4(strlit "h")g eq_refl _ _ _ Test Logic.I);exact Hash).
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Next Rest)as(args&p&ls&sh&val&z&last&A&Look&Site&Ev&Body&E& ->).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof Look as Lookup.
unfold lookup_code in Look;rewrite(YN _ _(proj1 M)_ _ Next),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Site with reached _ _ _ ?st=>set(en:=st)in*end.
assert(Key:forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key).
{ intros key Named;cbn[extra.OPT_MMAP eval]in A;rewrite(Address key Named)in A;injection A as<-;reflexivity. }
pose proof(Account _ en z val(or_introl eq_refl)Site Key(Same u en eq_refl Pu)Ev)as Pz.
lazymatch type of E with evaluate(_,?x)=_=>set(c:=x)in*end.
assert(Pc:P c)by(exact(Same z c eq_refl Pz)).
assert(Hc:Ya c(strlit "h")hash)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hu).
assert(Ac:forall key,Ya s(strlit "addr")key ->Ya c(strlit "addr")key)by(intros key K;unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact(Address key K)).
destruct(Heap c Pc)as(hp&Ptr&Al&Max).
destruct(YfrY c last hp hash ret(path_mapped _ _ _ _ M Body)Ptr Al Max Hc E)as(x&fin&v&Visit&Addr&Fresh&Frame&Keys&Exec&Back).
eapply(Same fin);[exact Back|].
exact(Account _ x fin v(or_intror eq_refl) (reached_trans _ _ _ _ _ _ Body Visit) (fun key K=>Addr key(Ac key K)) (Transfer c x _ _(path_mapped _ _ _ _ M Body)Frame Keys Pc)Exec).
Qed.
End Updates.
End QbMK.
Module QbML.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QKD QdY Qat QbV Qa9 Qmv Qae QQs QJ Qjy Q8O Qav QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qab QN QJ QgR.
Import lemmas.
Import Qbi QaT.
Import QbH Qlc Qce Qe3 Qfd Qav SiteTracker QJ.
Import QcG QiN QaE Qas Qdv QaD Qb3 Qek.
Import Qb9A Qby.
Local Abbreviation publish:=(Yh guestFn_jset).
Local Abbreviation code_row:=(Build_record_table 48 32 32 8).
Example publish_frontier_checks:check_marks[]publish=true/\Yg8 publish=true/\ excludes_site Ynb Yno publish=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition Yfrc {F}(en:state 64 F)written second tx dst key:=forall hp a d,Yn en hp ->Yeq en hp(Yur YnM written)[auth_row written a;auth_row second d] ->exists bs pl rows n bo arr log buf ws dir floor msg fence first packet stop owns,YbK en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\ Yf1i en dst/\Ycg 32 owns key/\ (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) /\ YbC en log/\YbW bs tx log bo arr floor/\w2n log+YP<=w2n written/\ forall row,List.In row[auth_row written a;auth_row second d] ->forall c k,YV row c k ->exists b len,owns b len/\w2n b<=w2n c/\w2n c+k<=w2n b+len.
Import Qab.
End QbML.
Module Q67.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ Qap Qgk QaH QJ Qaf Qa3 FrameIterationWork QaP Qab QaA QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap FrameIterationWork.
Import Parameters.
Import Qbp QaX Qcs Qef.
Import ProtectedGlobal Qa4.
Import Qae QB3 Qbj QaA Qad Qr7 Qbe QJ.
Import lemmas.
Import extra.
Import QaY QgF Qfe QVE QcB QaQ Qat Qa9 Qs0 QJl Qab Qb5.
Local Definition deposit_hash_statement:=discard "keccak256"[Var Local(strlit "code");Var Local(strlit "code_len");Var Local(strlit "h")].
Local Definition named:=strlit "heap_ptr"::[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false].
Local Example hash_globals_checked:forallb(fun key=>call_global_check key(preserves_key key 6)deposit_hash_statement)named=true.
Proof. vm_compute;reflexivity. Qed.
Import alignment.
Lemma Yfrd {F} (s t:state 64 F)src len dst st pad out n a:code s=Yi ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->eval s dst=Some(ValWord out) ->eval s len=Some(ValWord n) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n a ->w2n pad+136<=w2n a ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->w2n out+32<=dimword 64 ->evaluate(discard "keccak256"[src;len;dst],s)=(None,t) ->memory t a=memory s a.
Proof.
intros C St Pad D L As Ap Rs Rp Ro Fit E.
pose proof(w2n_lt a)as Room.
apply(Ybng s t src len dst st pad out n C St Pad D L As Ap ltac:(lia)ltac:(lia)Fit E(Yjx a(memory s a))).
- unfold YzR,YiR,Yok;cbn[Yjx cells];destruct Ro;repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.
Theorem Yfre {F}(s t:state 64 F)hp n st pad frontier ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "code_len")n ->Yb5 s st pad frontier ->evaluate(Yh guestFn_set_code,s)=(Some(panSem.Return ret),t) ->exists en fin,reached(Yh guestFn_set_code)s YiK en/\ Ya en(strlit "h")hp/\Ya en(strlit "code_len")n/\ (forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\ Yn en(Yac hp(n2w 32)) /\w2n hp+32<=w2n(Yac hp(n2w 32))<=w2n Yy/\ (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)k=FLOOKUP(globals s)k) /\ memaddrs en=memaddrs s/\be en=be s/\ (forall a,w2n frontier<=w2n a ->(w2n a+8<=w2n hp \/w2n hp+32<=w2n a) ->memory en a=memory s a) /\ evaluate(YiK,en)=(Some(panSem.Return ret),fin) /\Qab.Yj t=Qab.Yj fin.
Proof.
intros M Ptr Fit Len Scratch Run.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&val&z&last&Args&Look&_&Al&At&Tail& ->).
change(Some[ValWord(n2w 32)]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Al with evaluate(_,?en)=_=>destruct(Yd8 en z(n2w 32)val(proj1 M)eq_refl Al)as(p&P&Grow&Limit& -> &Mem&G)end.
change(Yn s p)in P;unfold Yn in Ptr,P;rewrite Ptr in P;injection P as<-.
specialize(Grow Fit);change(w2n hp+32<=w2n(Yac hp(n2w 32)))in Grow.
lazymatch type of Tail with evaluate(Seq ?q ?rest,?x)=_=>set(c:=x)in*;destruct(YdO q rest c last ret(YnG q eq_refl)Tail)as(u&Hash&Compare);pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest c u Hash))as Visit end.
assert(D:Ya c(strlit "h")hp)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Nc:Ya c(strlit "code_len")n)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
assert(S:Yb5 c st pad frontier).
{ destruct Scratch as(St&Pd&Rest);unfold Yb5;unfold c;cbn[set_var set_locals globals];rewrite G;cbn[set_locals dec_clock globals];rewrite !FLOOKUP_UPDATE;exact(conj St(conj Pd Rest)). }
pose proof(evaluate_invariants _ _ _ _ Al)as(Dz&_&Bz&_).
destruct(Ydh c u None _ _ Hash)as(hbody&hls&hsh&hval&hfin&Hen&Hrun&Hframe&Names).
change(locals u=locals c)in Names.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Visit Compare)as(vs&pc&ls&sh&v&mid&fin&_&L&_&Eq&Hit&Updates& ->).
pose proof(YN _ _(proj1 M)_ _ Visit)as Cu;rewrite Cu in L.
pose proof(YPG(strlit "memeq")eq_refl vs pc ls sh L(set_locals ls(dec_clock u))mid _ Cu Eq)as Obs.
lazymatch type of Updates with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(V:forall k w,k<>strlit "eq" ->Ya c k w ->Ya en k w).
{ intros k w Ne H;unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|rewrite Names;exact H]. }
pose proof(evaluate_invariants _ _ _ _ Eq)as(Dm&_&Bm&_).
assert(Keys:forall k,List.In k named ->FLOOKUP(globals u)k=FLOOKUP(globals c)k).
{ intros k K;pose proof hash_globals_checked as All;rewrite forallb_forall in All.
exact(YbU k _(@YbM F k 6)deposit_hash_statement(All k K)c u None(YN _ _(proj1 M)_ _ At)Hash). }
pose proof(evaluate_invariants _ _ _ _ Hash)as(Du&_&Bu&_).
assert(Ge:globals en=globals u)by exact(f_equal snd Obs).
exists en,fin;split;[exact Hit|split;[exact(V(strlit "h")hp ltac:(discriminate)D)|split;[exact(V(strlit "code_len")n ltac:(discriminate)Nc)|]]].
split.
- intros k Neh Nee;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|rewrite Names].
unfold c;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- split.
{ unfold Yn;rewrite Ge,(Keys _(or_introl eq_refl));change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yac hp(n2w 32))));rewrite G,FLOOKUP_UPDATE;reflexivity. }
split;[lia|split].
+intros k K;rewrite Ge,(Keys k(or_intror K));change(FLOOKUP(globals z)k=FLOOKUP(globals s)k);rewrite G,FLOOKUP_UPDATE;destruct(decide _);[cbn in K;intuition congruence|reflexivity].
+split;[exact(eq_trans Dm(eq_trans Du Dz))|split;[exact(eq_trans Bm(eq_trans Bu Bz))|split;[|exact(conj Updates eq_refl)]]].
intros a Low Old;rewrite(f_equal(fun m=>m a)(f_equal fst Obs):memory en a=memory u a).
transitivity(memory c a);[|exact(f_equal(fun m=>m a)Mem)].
destruct S as(St&Pad&Ast&Ap&Sp&Pf).
eapply(Yfrd c u(Var Local(strlit "code")) (Var Local(strlit "code_len")) (Var Local(strlit "h"))st pad hp n a(YN _ _(proj1 M)_ _ At)St Pad D Nc Ast Ap);try exact Hash;try lia.
pose proof(w2n_lt Yy);lia.
Qed.
Theorem Yfrf {F}(s t:state 64 F)hp n st pad frontier ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "code_len")n ->Yb5 s st pad frontier ->evaluate(Yh guestFn_set_code,s)=(Some(panSem.Return ret),t) ->exists en fin,reached(Yh guestFn_set_code)s YiK en/\ Ya en(strlit "h")hp/\Ya en(strlit "code_len")n/\ (forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\ Yn en(Yac hp(n2w 32)) /\w2n hp+32<=w2n(Yac hp(n2w 32))<=w2n Yy/\ (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)k=FLOOKUP(globals s)k) /\ memaddrs en=memaddrs s/\be en=be s/\ (forall a,w2n frontier<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a) /\ evaluate(YiK,en)=(Some(panSem.Return ret),fin) /\Qab.Yj t=Qab.Yj fin.
Proof.
intros M HP Max Narg Layout Run.
destruct(Yfre s t hp n st pad frontier ret M HP Max Narg Layout Run)as(en&fin&Hit&Hash&Len&Names&Ptr&Room&Keys&Dom&Byte&Mem&Updates&Last).
exists en,fin;refine(conj Hit(conj Hash(conj Len(conj Names(conj Ptr(conj Room(conj Keys(conj Dom(conj Byte(conj _(conj Updates Last))))))))))).
intros addr Low Bound;exact(Mem addr Low(or_introl Bound)).
Qed.
End Q67.
Module Q2c.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qav QcB Qan QG QQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qbs QmQ QcB QeQ Qu3 Qmo QiZ Qdc.
Local Definition code_mark(p:prog 64):=match p with|DecCall k _ f _(Seq(panLang.Call _ name _)_)=>bool_decide(k=strlit "h" /\f=strlit "alloc" /\name=strlit "keccak256") |_=>false end.
Example early_set_code_exclusion:forallb(YaD code_mark YL6)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yfrg {F} a b(s dest:state 64 F)p:code s=Yi ->excludes_site code_mark YL6 a=true ->code_mark p=true ->reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(Ya3 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(YaR _ _ early_set_code_exclusion _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem Yfrh {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->code_mark p=true ->reached QG.entry_call s p u ->Yb5 u YcZ YcY YG.
Proof.
intros M Base Mark Path;destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(Yfrg YgO _ entry u p C eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(Yfrg YnI _ a u p Ca eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(Yfrg Yn3 _ b u p Cb eq_refl Mark T2)as(c&Sponge&T3).
exact(YbLQ entry a b c M Base Mem Sha Sponge p u T3).
Qed.
Corollary Y6j {F}(s u:state 64 F):mapped s ->base_addr s=n2w sourceBase ->reached QG.entry_call s(Yh guestFn_set_code)u ->Yb5 u YcZ YcY YG.
Proof. intros M B Site;exact(Yfrh s u(Yh guestFn_set_code)M B eq_refl Site). Qed.
End Q2c.
Module QbMM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QyN Qbf QnC QJ SiteTracker Qe0 Qav Qca QF4 Qb1Z QN QT.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import Qmv Qat Qa9.
Import QbJX Qdx Qab QHK QpI QoG.
Local Opaque arithmetic_reader arithmetic_read_only Yfm bodyof Yi guestAst.
Import Qby Ql1 Q8O.
Local Abbreviation Ytw:=(Yh guestFn_set_code).
Definition code_family:=Eval vm_compute in grow_preparation 14[strlit "set_code"].
Definition code_member f:=existsb(fun k=>bool_decide(f=k))code_family.
Example code_avoids_evm:forallb(YaD YcMz code_member)(functions guestAst)=true/\excludes_site YcMz code_member Ytw=true.
Proof. vm_compute;split;reflexivity. Qed.
End QbMM.
Module QbMN.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbLh QbLw QC9 Qac QQ QJ QY Qaq Qdx QpI Qaj Qab Qbf Qdb Qf5 QaV Qca QN QT SiteTracker.
Local Opaque evaluate Yi guestAst arithmetic_reader arithmetic_read_only Yfm bodyof.
Section Query.
Context {F}(root:prog 64)(en:state 64 F)(P:state 64 F->Prop).
Definition Yfri(allow:funname->bool):=forall site f xs u b ls rt o t,allow f=true ->reached root en site u ->YJ site f xs ->QJ.entry_call u f xs b ls rt ->P u ->evaluate(b,set_locals ls(dec_clock u))=(o,t) ->Yah o ->P t.
Theorem Yfrj depth:mapped en ->(forall x y:state 64 F,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->Yfri Yfpz ->Yfri(query_check depth).
Proof.
intros M Same Leaves;induction depth as[|depth IH];[exact Leaves|].
intros q f xs u b ls rt o t Ch At Here Ent Inv Ev Good.
destruct(Yfqz depth f Ch)as[Leaf|Desc];[exact(Leaves q f xs u b ls rt o t Leaf At Here Ent Inv Ev Good)|].
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(entry_body _ _ _ _ _ _(proj1 Mu)Ent)as Id;rewrite<-Id in Desc.
pose proof(YVo _ _ _ _ _ _ _ _ _ At Here Ent _ _(reached_root _ _))as Full.
set(e:=set_locals ls(dec_clock u))in*;assert(Me:mapped e)by exact Mu.
refine(YEx b e P YmL(query_check depth)Me(fun x y _=>Same x y)_ _ Desc o t(Same u e eq_refl eq_refl eq_refl Inv)Ev ltac:(destruct o;[exact Good|contradiction])).
- intros site Check x r z Path Live Run Flow;destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(Same x z(YdJ no_reads Yh3 site Check x z r(Ydb _ _ _ _(proj1 Me)Path)Run)D B Live).
- intros site g args Allow Call x body loc sh r z Path Live Enter Run Flow.
exact(IH site g args x body loc sh r z Allow(reached_trans _ _ _ _ _ _ Full(Y8 _ _ _ _ Path))Call Enter Live Run Flow).
Qed.
End Query.
End QbMN.
Module QbMO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbJi QbKj QKD QbV Qa9 Qaa QU QZ Qat QJ QG QQ QyN SiteTracker QeI QaV QN QT.
Import Qae Qaq QbJ9 Qac QY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Yfrk {F}(s t:state 64 F)written second hp tab:Yjf s written second ->Yn s hp ->w2n written<=w2n second -> (tab=written \/tab=second) -> (forall c,w2n written<=w2n c ->w2n c+8<=w2n hp ->memory t c=memory s c) ->YyK t tab=YyK s tab.
Proof.
intros(h&a&d&H&A&Cap&G)P Order Which Keep.
unfold Yn in H,P;rewrite H in P;injection P as<-.
assert(Span:forall r,List.In r[auth_row written a;auth_row second d] ->w2n(Yo r)+88<=w2n h).
{ intros r I;exact(proj2(Ydw s h r(Yo r)88(proj1(proj1 G r I))(or_introl(conj eq_refl eq_refl)))). }
assert(Range:w2n written<=w2n tab/\w2n tab+88<=w2n h).
{ destruct Which as[->| ->];split;try lia;[exact(Span _(or_introl eq_refl))|exact(Span _(or_intror(or_introl eq_refl)))]. }
apply Yfk1;unfold Yl;apply Keep;rewrite Yq by(pose proof(w2n_lt h);lia);lia.
Qed.
Theorem Yfrl {F}(start parent gate:state 64 F)site xs written second tab:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcL parent ->lreach YcL parent YkE gate ->Ya gate(strlit "written")written ->FLOOKUP(globals start)Yiu=Some(ValWord(n2w 0)) ->YJ site(strlit "recover_authority")xs ->w2n written<=w2n second ->(tab=written \/tab=second) ->forall u b ls rt o t,lreach YkE gate site u ->Yjf u written second ->QJ.entry_call u(strlit "recover_authority")xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(o,t) ->Yah o ->YyK t tab=YyK u tab.
Proof.
intros M Base Root Pre W Zero Here Order Which u b ls rt o t At Pair Ent E Good.
pose proof Pair as(hp&a&d&Ptr&_).
exact(Yfrk u t written second hp tab Pair Ptr Order Which(YfnO start parent gate site xs written second M Base Root Pre W Zero Here u b ls rt o t hp At Ent Pair Ptr E Good)).
Qed.
Import QbLs QbJc QbJe QbK1 QpI Qdx Qbf Qaj Qab Qdb Qf5.
Theorem Yfrm {F}(start parent gate before chosen:state 64 F)written second tab key:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcL parent ->lreach YcL parent YkE gate ->Ya gate(strlit "written")written ->FLOOKUP(globals start)Yiu=Some(ValWord(n2w 0)) ->lreach YkE gate YFl before ->w2n written<=w2n second ->(tab=written \/tab=second) ->Yjf before written second ->Ya before(strlit "authority")(n2w 0) ->evaluate(YFl,before)=(None,chosen) ->Ya chosen(strlit "authority")key ->key<>n2w 0 -> (forall site f xs u b ls rt o t,(f=strlit "warm_address" \/f=strlit "validate_authorization_checks") ->lreach YFl before site u ->YJ site f xs ->Yjf u written second ->QJ.entry_call u f xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(o,t) ->Yah o ->Yjf t written second/\YyK t tab=YyK u tab) ->Yjf chosen written second/\YyK chosen tab<=w2n key.
Proof.
intros M Base Root Pre W Zero Select Order Which Pair K0 Run K Pos Other.
pose proof(reached_trans _ _ _ _ _ _ Root(Y8 _ _ _ _ Pre))as Gate.
pose proof(path_mapped _ _ _ _ M Gate)as Mg.
pose proof(path_mapped _ _ _ _ Mg(Y8 _ _ _ _ Select))as Mb.
set(P:=fun x:state 64 F=>Yjf x written second/\YyK x tab=YyK before tab).
assert(Same:forall x y:state 64 F,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq Dom Byte(Rows&End);split;[exact(Y1T x y written second Order Eq Dom Byte Rows)|].
rewrite<-End;apply Yfk1;unfold Yl;now rewrite(f_equal fst Eq:memory y=memory x). }
assert(Final:P chosen).
{ refine(YEx YFl before P YmL Yfqe Mb(fun x y _=>Same x y)_ _ selector_end_quote None chosen(conj Pair eq_refl)Run Logic.I).
- intros q Leaf x o z Here Live Ev Good;destruct(evaluate_invariants _ _ _ _ Ev)as(D&_&B&_).
exact(Same x z(YdJ no_reads Yh3 q Leaf x z o(Ydb _ _ _ _(proj1 Mb)Here)Ev)D B Live).
- intros q f xs Write Here x b ls rt o z Path(Rows&End)Ent E Good.
unfold Yfqe in Write;apply existsb_exists in Write as(g&In&Eq);apply bool_decide_spec in Eq;subst f.
destruct In as[<-|In].
+pose proof(Yqu _ _ _ _ _ _ Select Path)as Full.
split;[|rewrite<-End;exact(Yfrl start parent gate q xs written second tab M Base Root Pre W Zero Here Order Which x b ls rt o z Full Rows Ent E Good)].
exact(Yfjt _ gate q xs written second Mg(eq_trans(YR6 _ _ _ _ Gate)Base)Order(YfnO start parent gate q xs written second M Base Root Pre W Zero Here)x b ls rt o z Full Rows Ent E Good).
+assert(Kind:g=strlit "warm_address" \/g=strlit "validate_authorization_checks")by(destruct In as[<-|[<-|[]]];auto).
destruct(Other q g xs x b ls rt o z Kind Path Here Rows Ent E Good)as(Rows' &Keep);exact(conj Rows'(eq_trans Keep End)). }
destruct Final as(Final&End);exact(conj Final(Yfqf before chosen written second tab key Mb Pair Which K0 Run K Pos End)).
Qed.
End QbMO.
Module QbMP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbJi QKD QQs Qae Qaq QJ QT QN QbJ9 QQ SiteTracker QbKA QbK4 Qca Qac QcF QcC Qat QdY Qa9 QaV Qmv QpI QyN QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Yfrn {F}(s t:state 64 F)hp top r:YaB s hp r ->YaB t top r ->YyK t(Yo r)=YyK s(Yo r).
Proof.
intros R T;unfold YyK;rewrite(YrX _ _ _(YaQ _ _ _ R)), (YrX _ _ _(YaQ _ _ _ T));reflexivity.
Qed.
Theorem Yfro {F}(parent gate:state 64 F)written second site xs tab:mapped parent ->lreach YcL parent YkE gate ->Yflg parent ->Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->(tab=written \/tab=second) ->YJ site(strlit "warm_address")xs ->forall u b ls rt o t,lreach YkE gate site u ->Yjf u written second ->QJ.entry_call u(strlit "warm_address")xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(o,t) ->Yah o ->Yjf t written second/\YyK t tab=YyK u tab.
Proof.
intros M Prefix Reg W S Which Here u b ls rt o t Path(hp&a&d&H&A&Cap&G)Ent E Good.
pose proof(Y8 _ _ _ _(Yqu _ _ _ _ _ _ Prefix Path))as At.
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(entry_body _ _ _ _ _ _(proj1 Mu)Ent)as Id.
change(b=Yh guestFn_warm_address)in Id;subst b.
set(e:=set_locals ls(dec_clock u))in*.
destruct(Reg site u xs _ ls rt At Here Ent)as(h&child&warm&Ptr&Max&Ev&Slot&Ready&Peers).
change(Yn u h)in Ptr;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(Ge:Yeq e hp(Yur YnM written)[auth_row written a;auth_row second d]).
{ apply(YyO u e hp hp _ _ G ltac:(lia)eq_refl eq_refl);reflexivity. }
destruct(YflX e t child warm hp written second a d o Mu Ev Slot Ready H A Cap Ge(Peers gate written second a d Prefix Path W S G)E Good)as(top&Pt&Al&Size&New).
split;[exists top,a,d;auto|].
destruct Which as[->| ->].
- exact(Yfrn u t hp top _(proj1(proj1 G _(or_introl eq_refl)))(proj1(proj1 New _(or_introl eq_refl)))).
- exact(Yfrn u t hp top _(proj1(proj1 G _(or_intror(or_introl eq_refl))))(proj1(proj1 New _(or_intror(or_introl eq_refl))))).
Qed.
Import SourceSemantics Parameters.
Import QG QbMO QbK1 QeI.
Theorem Yfrp {F}(start parent gate before chosen:state 64 F)written second tab key:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcL parent ->lreach YcL parent YkE gate ->Yflg parent ->Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->FLOOKUP(globals start)Yiu=Some(ValWord(n2w 0)) ->lreach YkE gate YFl before ->w2n written<=w2n second ->(tab=written \/tab=second) ->Yjf before written second ->Ya before(strlit "authority")(n2w 0) ->evaluate(YFl,before)=(None,chosen) ->Ya chosen(strlit "authority")key ->key<>n2w 0 -> (forall site xs u b ls rt o t,lreach YFl before site u ->YJ site(strlit "validate_authorization_checks")xs ->Yjf u written second ->QJ.entry_call u(strlit "validate_authorization_checks")xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(o,t) ->Yah o ->Yjf t written second/\YyK t tab=YyK u tab) ->Yjf chosen written second/\YyK chosen tab<=w2n key.
Proof.
intros M Base Root Pre Reg W S Zero Select Order Which Pair K0 Run K Pos Validate.
refine(Yfrm start parent gate before chosen written second tab key M Base Root Pre W Zero Select Order Which Pair K0 Run K Pos _).
intros site f xs u b ls rt o t[->| ->]At Here Rows Ent E Good.
- exact(Yfro parent gate written second site xs tab(path_mapped _ _ _ _ M Root)Pre Reg W S Which Here u b ls rt o t(Yqu _ _ _ _ _ _ Select At)Rows Ent E Good).
- exact(Validate site xs u b ls rt o t At Here Rows Ent E Good).
Qed.
End QbMP.
Module QbMQ.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qdx QJ Qaq Qaj QN SiteTracker Qf0.
Open Scope N_scope.
Import Qfz QQ Qac Qbk.
Local Opaque evaluate Yi.
Import QbLt.
Theorem Yfrq {F} root(start:state 64 F)(P:state 64 F->Prop)mark leaf allow:mapped start -> (forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) -> (forall q,leaf q=true ->ProofBatch0063.Qfz.Yyn root start P q) -> (forall q f xs,mark q=false ->allow f=true ->YJ q f xs ->Yhc root start P q f xs) ->before_setter mark leaf allow root=true ->forall q t,P start ->lreach root start q t ->mark q=true ->P t.
Proof.
intros M Move Leaves Calls Check.
set(Lift:=fun x:state 64 F=>exists u,mapped u/\be u=be start/\P u/\Yx x=Yx u).
assert(Same:forall x y:state 64 F,Yx y=Yx x ->Lift x ->Lift y).
{ intros x y Eq(u&Mu&B&Pu&E);exists u;repeat split;try apply Mu;auto;congruence. }
assert(Get:forall x:state 64 F,mapped x ->be x=be start ->Lift x ->P x).
{ intros x Mx Bx(u&Mu&B&Pu&E);apply(Move u x Mu E);[rewrite(proj2 Mx),(proj2 Mu);reflexivity|congruence|exact Pu]. }
assert(Pack:forall x:state 64 F,mapped x ->be x=be start ->P x ->Lift x)by(intros;exists x;auto).
intros q t Init Path Hit;pose proof(Y8 _ _ _ _ Path)as Re.
apply(Get t(path_mapped _ _ _ _ M Re)(reached_byte_order _ _ _ _ Re)).
refine(Yfqi mark leaf allow root start Lift Same _ _ root Check start q t(lr0 _ _) (Pack start M eq_refl Init)Path Hit).
- intros node Ok x r z At Live E Flow;pose proof(Y8 _ _ _ _ At)as R.
pose proof(path_mapped _ _ _ _ M R)as Mx;pose proof(reached_byte_order _ _ _ _ R)as B.
apply(Pack z(YI _ _ _ _ E Mx)(eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))B)).
exact(Leaves node Ok x r z At(Get x Mx B Live)E Flow).
- intros node f xs Off Ok Here x body ls rt r z At Live En E Flow;pose proof(Y8 _ _ _ _ At)as R.
pose proof(path_mapped _ _ _ _ M R)as Mx;pose proof(reached_byte_order _ _ _ _ R)as B.
apply(Pack z(YI _ _ _ _ E(Mx:mapped(set_locals ls(dec_clock x)))) (eq_trans(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))B)).
exact(Calls node f xs Off Ok Here x body ls rt r z At(Get x Mx B Live)En E Flow).
Qed.
End QbMQ.
Module QbMR.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QyN QQs Qbf QnC QG QY Qaf QJ Qaq SiteTracker Qe0 QU Qav Qca QF4 Qb1Z QQ QN QT Qac.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QKD QbJ9 Qmv Qat Qa9.
Import QbJX Qdb Qf5 Qdx Qaj Qab QbJc QHK QpI QZ QdY QeI QbK3 QbKA QbLg QCa QoG QaV QC9 QbLh.
Local Opaque arithmetic_reader arithmetic_read_only Yfm bodyof Yi guestAst.
Import Q8O QbMN QbJi QbMO QbMP.
Lemma Yfrr {F}(s t:state 64 F)f args body ls rt r written second tab:mapped s ->w2n written<=w2n second ->(tab=written \/tab=second) ->Yfpz f=true ->QJ.entry_call s f args body ls rt ->Yfq1 body(set_locals ls(dec_clock s))written second ->Yjf s written second ->evaluate(body,set_locals ls(dec_clock s))=(r,t) ->Yah r ->YyK t tab=YyK s tab.
Proof.
intros M Order Which Leaf Enter(Sets&Codes&Witness)Pair Run Good.
pose proof(entry_body _ _ _ _ _ _(proj1 M)Enter)as Id.
set(e:=set_locals ls(dec_clock s))in*.
pose proof Pair as(hp&a&d&H&A&Cap&G).
assert(Ge:Yeq e hp(Yur YnM written)[auth_row written a;auth_row second d]).
{ apply(YyO s e hp hp _ _ G ltac:(lia)eq_refl eq_refl);reflexivity. }
assert(Fixed:forall top,Yeq t top(Yur YnM written)[auth_row written a;auth_row second d] ->YyK t tab=YyK s tab).
{ intros top New;destruct Which as[->| ->].
- exact(Yfrn s t hp top _(proj1(proj1 G _(or_introl eq_refl)))(proj1(proj1 New _(or_introl eq_refl)))).
- exact(Yfrn s t hp top _(proj1(proj1 G _(or_intror(or_introl eq_refl))))(proj1(proj1 New _(or_intror(or_introl eq_refl))))). }
unfold Yfpz in Leaf;repeat rewrite Bool.orb_true_iff in Leaf;destruct Leaf as[[Reader|Empty]|Special].
- destruct Enter as(vs&_&Look&_);rewrite(proj1 M)in Look.
pose proof(Yb3 8 f Reader _ _ _ _ Look e t r(proj1 M)Run)as Data.
apply Yfk1;unfold Yl;rewrite(f_equal fst Data:memory t=memory e);reflexivity.
- apply bool_decide_spec in Empty;subst f;rewrite Yfq2 in Id;subst body.
destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
+refine(Yfrk s t written second hp tab Pair H Order Which _).
intros c L U;exact(YZZ e t hp rv M H Cap Run c ltac:(lia)).
+change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YcDn(strlit "EvmErr")err _ _ Run)as(label&ex&v&At& -> &_).
pose proof(YaR YcMz YpA dispatch_nonfee_closed(Yh guestFn_acct_empty)e(Raise(strlit "EvmErr")ex)v(proj1 M)ltac:(vm_compute;reflexivity)At)as Bad;discriminate Bad.
- unfold Yfpy in Special;repeat rewrite Bool.orb_true_iff in Special;destruct Special as[[Setter|Code]|Ws].
+apply bool_decide_spec in Setter;subst f;rewrite Yfq3 in Id;subst body.
destruct(Yfpw s t args _ ls rt r written second hp a d M Order H A Cap G Enter(Sets e(reached_root _ _))Run Good)as(top&_&_&_&New);exact(Fixed top New).
+apply bool_decide_spec in Code;subst f;rewrite Yfq4 in Id;subst body.
destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
*destruct(YflT e t hp written second a d rv M Order H A Cap Ge(Codes e hp a d(reached_root _ _)H Ge)Run)as(top&_&_&_&New);exact(Fixed top New).
*change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YcDn(strlit "EvmErr")err _ _ Run)as(label&ex&v&At& -> &_).
pose proof(YaR YcMz YpA dispatch_nonfee_closed(Yh guestFn_get_code)e(Raise(strlit "EvmErr")ex)v(proj1 M)ltac:(vm_compute;reflexivity)At)as Bad;discriminate Bad.
+apply bool_decide_spec in Ws;subst f;rewrite Yfq5 in Id;subst body.
refine(Yfrk s t written second hp tab Pair H Order Which _).
intros c L U;exact(Witness e t hp c r(reached_root _ _)(ex_intro _ hp(ex_intro _ a(ex_intro _ d(conj H(conj A(conj Cap Ge))))))H L U Run Good).
Qed.
Import QbLw.
Theorem Yfrs {F} root(en t:state 64 F)written second tab depth r:mapped en ->base_addr en=n2w sourceBase ->w2n written<=w2n second ->(tab=written \/tab=second) ->Yfm YmL(query_check depth)root=true ->Yfq1 root en written second ->Yjf en written second ->evaluate(root,en)=(r,t) ->Yah r ->Yjf t written second/\YyK t tab=YyK en tab.
Proof.
intros M Base Order Which Check Layout Pair Run Good.
set(P:=fun x:state 64 F=>Yjf x written second/\YyK x tab=YyK en tab).
assert(Same:forall x y:state 64 F,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Data Dom Byte(Rows&End);split;[exact(Y1T x y written second Order Data Dom Byte Rows)|].
rewrite<-End;apply Yfk1;unfold Yl;now rewrite(f_equal fst Data:memory y=memory x). }
assert(Leaves:Yfri root en P Yfpz).
{ intros q f xs u b ls rt o z Leaf At Here Ent(Rows&End)E Flow.
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(YVo _ _ _ _ _ _ _ _ _ At Here Ent _ _(reached_root _ _))as V.
assert(Sub:Yfq1 b(set_locals ls(dec_clock u))written second).
{ destruct Layout as(Sets&Codes&Witness);split;[|split].
- intros x X;exact(Sets _(reached_trans _ _ _ _ _ _ V X)).
- intros x h a d X;exact(Codes _ h a d(reached_trans _ _ _ _ _ _ V X)).
- intros x y h c o' X;exact(Witness _ y h c o'(reached_trans _ _ _ _ _ _ V X)). }
split;[exact(Yfqw u z f xs b ls rt o written second Mu(eq_trans(YR6 _ _ _ _ At)Base)Order Leaf Ent Sub Rows E Flow)|].
exact(eq_trans(Yfrr u z f xs b ls rt o written second tab Mu Order Which Leaf Ent Sub Rows E Flow)End). }
refine(YEx root en P YmL(query_check depth)M(fun x y _=>Same x y)_ _ Check r t(conj Pair eq_refl)Run ltac:(destruct r;[exact Good|contradiction])).
- intros q Leaf x o z Path Live E Flow;destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
exact(Same x z(YdJ no_reads Yh3 q Leaf x z o(Ydb _ _ _ _(proj1 M)Path)E)D B Live).
- intros q f xs Allow Here x b ls rt o z Path Live Ent E Flow.
exact(Yfrj root en P depth M Same Leaves q f xs x b ls rt o z Allow(Y8 _ _ _ _ Path)Here Ent Live E Flow).
Qed.
Example validate_end_quote:Yfm YmL(query_check 5)(Yh guestFn_validate_authorization_checks)=true.
Proof. vm_compute;reflexivity. Qed.
Import QbK1 QbLx QAl QbP QCr Qar.
Theorem Yfrt {F}(start parent gate before chosen:state 64 F)written second tab key:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcL parent ->lreach YcL parent YkE gate ->Yflg parent ->Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->FLOOKUP(globals start)Yiu=Some(ValWord(n2w 0)) ->lreach YkE gate YFl before ->w2n written<=w2n second ->(tab=written \/tab=second) ->Yjf before written second ->Ya before(strlit "authority")(n2w 0) ->evaluate(YFl,before)=(None,chosen) ->Ya chosen(strlit "authority")key ->key<>n2w 0 -> (forall k,List.In k YBY ->YiN start k) -> (forall v,reached YcL parent Yw0 v ->YZ v) -> (forall site xs u b ls rt,lreach YFl before site u ->YJ site(strlit "validate_authorization_checks")xs ->QJ.entry_call u(strlit "validate_authorization_checks")xs b ls rt ->Yfr1 b(set_locals ls(dec_clock u))written second) ->Yjf chosen written second/\YyK chosen tab<=w2n key.
Proof.
intros M Base Root Pre Reg W S Zero Select Order Which Pair K0 Run K Pos Constants Arena Validate.
refine(Yfrp start parent gate before chosen written second tab key M Base Root Pre Reg W S Zero Select Order Which Pair K0 Run K Pos _).
intros site xs u b ls rt o t Path Here Rows Ent E Good.
pose proof(Y8 _ _ _ _(Yqu _ _ _ _ _ _ Select Path))as At.
pose proof(YVo _ _ _ _ _ _ _ _ _ At Here Ent _ _(reached_root _ _))as V.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _(Y8 _ _ _ _ Pre)At))as U.
pose proof(entry_body _ _ _ _ _ _(YN _ _(proj1 M)_ _ U)Ent)as Id.
pose proof(Yfr2 start parent gate _ written second(strlit "validate_authorization_checks")b M Base Root Constants Arena Pre W V ltac:(change(account_query(strlit "validate_authorization_checks")=true);vm_compute;reflexivity)Id(Validate site xs u b ls rt Path Here Ent))as Layout.
assert(B:bodyof(strlit "validate_authorization_checks")=Yh guestFn_validate_authorization_checks)by(vm_compute;reflexivity).
rewrite B in Id;subst b.
exact(Yfrs _(set_locals ls(dec_clock u))t written second tab 5 o(path_mapped _ _ _ _ M U) (eq_trans(YR6 _ _ _ _ U)Base)Order Which validate_end_quote Layout(Y1T u _ written second Order eq_refl eq_refl eq_refl Rows)E Good).
Qed.
End QbMR.
Module QbMS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QyN Qae QnC QG Qaf QJ SiteTracker Qe0 QF4 Qb1Z QQ QT.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QKD QbJ9 Qmv Qat Qa9.
Import QbJX Qdx Qab QbI Qw3 QHK Qag Qcu Qaa QpI.
Import QbJd QbMO QbJi.
Theorem Yfru {F}(en gate:state 64 F)ev written second tab site f xs:mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->lreach YcL en YkE gate ->w2n written<=w2n second ->(tab=written \/tab=second) ->YqE f=true ->forall u b ls rt r t,lreach YkE gate site u ->Yjf u written second ->QJ.entry_call u f xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(r,t) ->Yjf t written second/\YyK t tab=YyK u tab.
Proof.
intros M Ev Low Room Prefix Order Which Fee u b ls rt r t Path Pair Enter Run.
pose proof(Y8 _ _ _ _(Yqu _ _ _ _ _ _ Prefix Path))as At.
pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof(proj2(Yaf _ _(proj1 active_writer_table)_ en _ _(proj1 M)delegation_keeps_active At))as G.
assert(Member:fee_member f=true)by(unfold fee_member;rewrite Fee;reflexivity).
pose proof(YCw _ _ charge_heap_check _ _ _ _ _ _ C Enter Member)as Stable.
pose proof(Yao _ _ charge_heap_check(_,set_locals ls(dec_clock u))C Stable _ _ Run)as HPtr.
pose proof Pair as(hp&a&d&Ptr&Al&Max&_).
assert(Top:Yn t hp)by(unfold Yn;rewrite HPtr;exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Keep:forall cell,w2n written<=w2n cell ->w2n cell+8<=w2n hp ->memory t cell=memory u cell).
{ intros cell _ Below.
assert(Away:forall i,List.In i[64;72;184;192] ->cell<>(ev+n2w i)%w).
{ intros i In Eq;assert(Small:i<280)by(destruct In as[<-|[<-|[<-|[<-|[]]]]];lia).
subst cell;rewrite Yq in Below by lia;change(w2n hp<=scratchStart)in Max;lia. }
pose proof(YUW u f xs b ls rt ev cell C(eq_trans G Ev)Away Fee Enter)as Safe.
exact(Yh0 b(set_locals ls(dec_clock u))cell C Safe(_,set_locals ls(dec_clock u))(reached_root _ _)(checked_callee u f xs b ls rt C Enter)_ _ Run). }
split;[exact(Ywj u t written second hp hp Pair Ptr Top Al ltac:(lia)D B Keep Order)|exact(Yfrk u t written second hp tab Pair Ptr Order Which Keep)].
Qed.
End QbMS.
Module QbMT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QyN Qbf QnC QG QY QJ Qaq SiteTracker Qe0 QU Qca QF4 Qb1Z QQ QN QT Qac.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QKD QbJ9 Qmv Qat Qa9.
Import QbJX Qdb Qf5 Qdx Qaj Qab QbJc Qw3 QHK QpI QZ QC9 QbLh.
Local Opaque arithmetic_reader arithmetic_read_only Yfm bodyof Yi guestAst.
Import Q8O QbJi.
Import QbMQ QbMR QbK1 QbLt QbMS QbLx QAl QbP QCr Qar.
Example account_exists_end_quote:Yfm YmL(query_check 5)(Yh guestFn_account_exists)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yfrv {F}(start parent gate chosen u:state 64 F)ev written second site(key:word 64):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcL parent ->FLOOKUP(globals parent)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->lreach YcL parent YkE gate ->Ya gate(strlit "written")written ->lreach YkE gate Yjr chosen ->w2n written<=w2n second ->Yjf chosen written second ->YyK chosen written<=w2n key ->lreach Yjr chosen site u ->Yfqj(strlit "written")site=true -> (forall k,List.In k YBY ->YiN start k) -> (forall v,reached YcL parent Yw0 v ->YZ v) -> (forall q xs x b ls rt,lreach Yjr chosen q x ->YJ q(strlit "account_exists")xs ->QJ.entry_call x(strlit "account_exists")xs b ls rt ->Yfr1 b(set_locals ls(dec_clock x))written second) ->Yjf u written second/\YyK u written<=w2n key.
Proof.
intros M Base Root Ev EvLo EvHi Prefix W Suffix Order Pair Bound Site Hit Constants Arena Reg.
pose proof(reached_trans _ _ _ _ _ _ Root(Y8 _ _ _ _ Prefix))as Gate.
pose proof(reached_trans _ _ _ _ _ _ Gate(Y8 _ _ _ _ Suffix))as Chosen.
pose proof(path_mapped _ _ _ _ M Chosen)as Mc.
set(P:=fun x:state 64 F=>Yjf x written second/\YyK x written<=w2n key).
assert(Same:forall x y:state 64 F,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Data Dom Byte(Rows&End);split;[exact(Y1T x y written second Order Data Dom Byte Rows)|].
assert(Keep:YyK y written=YyK x written).
{ apply Yfk1;unfold Yl;now rewrite(f_equal fst Data:memory y=memory x). }
now rewrite Keep. }
refine(Yfrq Yjr chosen P(Yfqj(strlit "written"))YmL Yfqk Mc(fun x y _=>Same x y)_ _(proj1 authority_setter_prefixes)site u(conj Pair Bound)Site Hit).
- intros q Leaf x o z Path Live E Flow;destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
exact(Same x z(YdJ no_reads Yh3 q Leaf x z o(Ydb _ _ _ _(proj1 Mc)Path)E)D B Live).
- intros q f xs Off Ok Here x b ls rt o z Path(Rows&End)Ent E Good.
pose proof(Yqu _ _ _ _ _ _ Suffix Path)as Full.
pose proof(reached_trans _ _ _ _ _ _ Gate(Y8 _ _ _ _ Full))as ToX.
pose proof(path_mapped _ _ _ _ M ToX)as Mx.
destruct(YqE f)eqn:Fee.
+destruct(Yfru parent gate ev written second written q f xs(path_mapped _ _ _ _ M Root)Ev EvLo EvHi Prefix Order(or_introl eq_refl)Fee x b ls rt o z Full Rows Ent E)as(Pz&Keep);split;[exact Pz|now rewrite Keep].
+destruct(arithmetic_reader 8 f)eqn:Read.
*destruct Ent as(vs&_&Look&_);rewrite(proj1 Mx)in Look.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
exact(Same x z(Yb3 8 f Read _ _ _ _ Look(set_locals ls(dec_clock x))z o(proj1 Mx)E)D B(conj Rows End)).
*assert(Name:f=strlit "account_exists").
{ unfold Yfqk in Ok;apply existsb_exists in Ok as(g&In&Eq);apply bool_decide_spec in Eq;subst f.
destruct In as[<-|[<-|[<-|[<-|[]]]]];try reflexivity;vm_compute in Fee,Read;congruence. }
subst f;pose proof(entry_body _ _ _ _ _ _(proj1 Mx)Ent)as Id.
pose proof(YVo _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ Full)Here Ent _ _(reached_root _ _))as V.
pose proof(Yfr2 start parent gate _ written second(strlit "account_exists")b M Base Root Constants Arena Prefix W V ltac:(vm_compute;reflexivity)Id(Reg q xs x b ls rt Path Here Ent))as Layout.
assert(B:bodyof(strlit "account_exists")=Yh guestFn_account_exists)by(vm_compute;reflexivity).
rewrite B in Id;subst b.
destruct(Yfrs _(set_locals ls(dec_clock x))z written second written 5 o Mx(eq_trans(YR6 _ _ _ _ ToX)Base)Order(or_introl eq_refl)account_exists_end_quote Layout(Y1T x _ written second Order eq_refl eq_refl eq_refl Rows)E Good)as(Pz&Keep);split;[exact Pz|rewrite Keep;exact End].
Qed.
End QbMT.
Module QbMU.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QyN Qbf QnC QG QJ Qaq SiteTracker Qe0 QU Qca QF4 Qb1Z QN QT.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QbJ9 Qmv Qat Qa9.
Import QbJX Qdx Qab QHK QpI QbLh.
Local Opaque arithmetic_reader arithmetic_read_only Yfm bodyof Yi guestAst.
Import Q8O.
Import QbK1 QbLt QbLx.
Lemma Yfrw {F} root(gate before chosen:state 64 F)key:lreach root gate Y4p before ->evaluate(YFl,before)=(None,chosen) ->Ya chosen(strlit "authority")key ->key<>n2w 0 ->lreach root gate YFl before/\lreach root gate Yjr chosen.
Proof.
intros P Run K NZ;destruct selection_shapes as(_&_&_&_&Shape&_);rewrite Shape in P.
split;[exact(lrs _ _ _ _ _ _ P(l_seql _ _ _))|].
pose proof(lrs _ _ _ _ _ _ P(l_seqr _ _ _ _ Run))as Tail.
pose proof(lrs _ _ _ _ _ _ Tail(l_seql _ _ _))as IfAt.
assert(Guard:eval chosen YflB=Some(ValWord(n2w 1))).
{ cbn[YflB eval];rewrite K;change(Some(ValWord(if negb(bool_decide(key=n2w 0))then n2w 1 else n2w 0))=Some(ValWord(n2w 1:word 64)));destruct(bool_decide(key=n2w 0))eqn:Is;[apply bool_decide_spec in Is;contradiction|reflexivity]. }
exact(lrs _ _ _ _ _ _ IfAt(l_branch _ _ _ _ _ Guard)).
Qed.
Definition Yfrx {F}(gate:state 64 F)written second:=forall q f xs u b ls rt,lreach YkE gate q u ->account_query f=true ->YJ q f xs ->QJ.entry_call u f xs b ls rt ->Yfr1 b(set_locals ls(dec_clock u))written second.
End QbMU.
Module QbMV.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QyN Qbf QnC QeS QG QJ Qaq SiteTracker Qe0 QU QF4 Qb1Z QN QT.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QbJ9 Qmv Qat Qa9.
Import QbJX QbJa Qdx Qab Qw3 QHK QpI QZ QbLh QbKk QbLx QbLz QbML QJl.
Definition Yfry F:=prog 64 ->state 64 F ->word 64 ->word 64 ->Prop.
Definition Yfrz F:=prog 64 ->state 64 F ->prog 64 ->list(exp 64) ->word 64 ->word 64 ->Prop.
Definition Yfs0 {F}(query:Yfry F)root(gate:state 64 F)site f xs written second:=forall u b ls rt,lreach root gate site u ->QJ.entry_call u f xs b ls rt ->let e:=set_locals ls(dec_clock u)in query b e written second.
Definition Yfs1 {F}:=Yfs0(@Yfr1 F).
Local Opaque arithmetic_reader arithmetic_read_only Yfm guestAst Yi.
Lemma Yfs2 f:account_query f=true ->query_check 5 f=true.
Proof.
intros Q;unfold account_query in Q;apply existsb_exists in Q as(k&K&Eq).
apply bool_decide_spec in Eq;subst f.
pose proof Yfq0 as C;rewrite forallb_forall in C.
apply C;now apply in_map.
Qed.
Definition Yfs3 F:=state 64 F ->word 64 ->Prop ->Prop.
Definition Yfs4 {F}:Yfs3 F:=fun _ _ claim=>claim.
Definition Yfs5 {F}(guard:Yfs3 F)(query:Yfry F)root(gate:state 64 F)site xs written second:=forall u b ls rt,lreach root gate site u ->QJ.entry_call u(strlit "increment_nonce")xs b ls rt ->let e:=set_locals ls(dec_clock u)in(forall x,reached b e(Yh guestFn_get_account)x ->query(Yh guestFn_get_account)x written second) /\ (forall x,reached b e(Yh guestFn_modify_state_commit)x ->guard x written(Yfr8 x written second)).
Definition Yfs6 {F}(guard:Yfs3 F)(query:Yfry F)root(gate:state 64 F)site xs written second:=forall u b ls rt,lreach root gate site u ->QJ.entry_call u(strlit "set_code")xs b ls rt ->let e:=set_locals ls(dec_clock u)in exists tx,FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx) /\ (forall v x tab hash,reached b e YiK v ->Ya v(strlit "h")hash ->reached YiK v(Yh guestFn_jset)x ->Ya x(strlit "key")hash ->Yl x tx 48=Word tab ->guard x written(Yfrc x written second tx tab hash)) /\ (forall x,reached b e(Yh guestFn_get_account)x ->query(Yh guestFn_get_account)x written second) /\ (forall x,reached b e(Yh guestFn_modify_state_commit)x ->guard x written(Yfr8 x written second)).
Lemma Yfs7 f:Yfjl f=true ->YqE f=false ->account_query f=false ->f<>strlit "warm_address" ->bool_decide(f=strlit "get_code")=false ->bool_decide(f=strlit "htab_set")=false ->bool_decide(f=strlit "recover_authority")=false ->bool_decide(f=strlit "increment_nonce")=false ->f=strlit "set_code".
Proof.
intros W;unfold Yfjl in W;apply existsb_exists in W as(k&K&Eq);apply bool_decide_spec in Eq;subst f.
repeat destruct K as[<-|K];try contradiction;vm_compute;intuition congruence.
Qed.
Definition Yfs8 {F}(guard:Yfs3 F)(lookup:Yfrz F)(query:Yfry F)(en:state 64 F):=forall gate written second,lreach YcL en YkE gate ->w2n written+88<=w2n second ->Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->forall site f xs,Yfjl f=true ->YqE f=false ->YJ site f xs ->f<>strlit "warm_address" ->if bool_decide(f=strlit "get_code")then lookup YkE gate site xs written second else if bool_decide(f=strlit "htab_set")then True else if bool_decide(f=strlit "recover_authority")then True else if account_query f then Yfs0 query YkE gate site f xs written second else if bool_decide(f=strlit "increment_nonce")then Yfs5 guard query YkE gate site xs written second else Yfs6 guard query YkE gate site xs written second.
Example no_loop_get_account:allcalls(strlit "get_account")YkE=[].
Proof. vm_compute;reflexivity. Qed.
End QbMV.
Module QbMW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qag Qdc Qbd QQ Qaf QJ QY QG Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import QbJ3 QVk QbLj QKD QQs QbJ9 Qmv QyN Qio QaE QeA SiteTracker Qdc QQ QaD Qat Qas.
Import QU.
Local Opaque evaluate Yi guestAst YfA Yfht.
Import QbLp Qdv QcG QbLz Qb3 Q7P Qek QaQ.
Lemma Yfs9 {F}(start en gate u:state 64 F)written p log:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcL en ->lreach YcL en YkE gate ->Ya gate(strlit "written")written ->reached YkE gate p u ->FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->YbC u log/\w2n log+YP<=w2n written.
Proof.
intros M Base Root Prefix W Here J.
destruct(YfqW start en gate written M Base Root Prefix W)as(st&key&j&Visit&Path&_&Initial&_&Old).
pose proof(reached_trans _ _ _ _ _ _ Path Here)as Full.
assert(Keep:forall k,Y90 k ->FLOOKUP(globals u)k=FLOOKUP(globals st)k).
{ intros k[Stable All];exact(proj2(Yaf _ _ All _ _ _ _(YN _ _(proj1 M)_ _ Visit)Stable Full)). }
destruct journal_globals_fixed as(Journal&Capacity).
rewrite(Keep _ Journal),Initial in J;injection J as<-.
destruct(Yyj start st M Base Visit)as(buf&actual&stop& (_&_&Cap&_) &_).
split;[unfold YbC;rewrite(Keep _ Journal),(Keep _ Capacity);auto|exact Old].
Qed.
Lemma YfsA {F}(u:state 64 F)written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra:Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u extra ->forall hp a d,Yn u hp ->Yeq u hp(Yur YnM written)[auth_row written a;auth_row second d] ->YbK u bs pl rows n bo arr tx log buf ws dir floor msg fence first(Yop owns[auth_row written a;auth_row second d])packet(w2n stop-w2n packet).
Proof.
intros Layout hp a d Ptr Pair;split.
- exact(YfqI u written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra Layout hp a d Ptr Pair).
- destruct Layout as(h&aa&dd&X&_&_&_&_&_&_&_&Scan&_).
destruct Scan as(T&h0&parts&records&zones&old&fresh&index&A&B&C&D&E&F1&G&H&I&J&K&L&M&N1&O&P&Q& ((Packet&_) &_) &IX).
exists h0,parts,records,zones,old,fresh,index;do 18(split;[assumption|]);exact IX.
Qed.
Lemma YfsB size(owns:word 64->N->Prop)peers key:Ycg size owns key ->Ycg size(Yop owns peers)key.
Proof.
intros(Fit&Words);split;[exact Fit|intros c At].
destruct(Words c At)as(b&n&O&Cell);exists b,n;split;[left;exact O|exact Cell].
Qed.
Theorem YfsC {F}(start en gate u:state 64 F)written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra key:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcL en ->lreach YcL en YkE gate ->Ya gate(strlit "written")written ->reached YkE gate(Yh guestFn_modify_state_commit)u ->Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u extra ->Q7P.commit_rows u tx fence ->Ya u(strlit "addr")key ->Ycg 20 owns key -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->w2n msg+176<=w2n packet ->FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->YbW bs tx log bo arr floor ->Yfr8 u written second.
Proof.
intros M Base Root Prefix W At Layout Rows Key Owned Regions Room J Geometry hp a d Ptr Pair.
destruct(Yfs9 start en gate u written _ log M Base Root Prefix W At J)as(Names&Old).
exists bs,pl,rows,n,bo,arr,tx,log,buf,ws,dir,floor,msg,fence,first,packet,stop,(Yop owns[auth_row written a;auth_row second d]),key.
split;[exact(YfsA u written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra Layout hp a d Ptr Pair)|].
split;[exact Rows|split;[exact Key|split;[apply YfsB;exact Owned|]]].
split;[intros b len R;left;exact(Regions b len R)|split;[exact Room|split;[exact Names|split;[exact Geometry|split;[exact Old|]]]]].
intros row I c k Seg;exists c,k;split;[right;exists row;auto|lia].
Qed.
Theorem YfsD {F}(u:state 64 F)written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra:Ymn written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u extra -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->forall hp a d,Yn u hp ->Yeq u hp(Yur YnM written)[auth_row written a;auth_row second d] ->YfqY u written second a d.
Proof.
intros Layout Regions hp a d Ptr Pair.
exists bs,tx,msg,fence,first,(Yop owns[auth_row written a;auth_row second d]).
split;[exact(YfqI u written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns extra Layout hp a d Ptr Pair)|].
split;[exists 64;split;[lia|left;apply Regions;left;apply Qio.active_key_region]|].
intros row I c k Seg;exists c,k;split;[right;exists row;auto|lia].
Qed.
End QbMW.
Module QbMX.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QyN QQs Qbf Qae QnC QG QJ SiteTracker Qe0 Qca QF4 Qb1Z QN QT.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QKD Qmv Qat Qa9.
Import QbJX Qdx Qab QHK QpI QbLi QbMV QbLp.
Definition YfsE {F} root(gate:state 64 F)site xs written second:=forall u b ls rt,lreach root gate site u ->QJ.entry_call u(strlit "get_code")xs b ls rt ->forall hp a d,Yn u hp ->Yeq u hp(Yur YnM written) [auth_row written a;auth_row second d] ->YfqY(set_locals ls(dec_clock u))written second a d.
Definition YfsF {F} b(e:state 64 F)written second:= (forall v,reached b e(Yh guestFn_htab_set)v ->YfqF v written second) /\ (forall v hp a d,reached b e(Yh guestFn_get_code)v ->Yn v hp ->Yeq v hp(Yur YnM written)[auth_row written a;auth_row second d] ->YfqY v written second a d).
Import Qdv QaE.
Definition YfsG {F}(s:state 64 F)(written:word 64):=forall log,FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YbC s log/\ w2n log+YP<=w2n written.
Definition YfsH {F}:Yfs3 F:=fun s written claim=>YfsG s written ->claim.
Definition YfsI {F}:=Yfs8(@YfsH F) (@YfsE F)(@YfsF F).
Local Opaque evaluate arithmetic_reader bodyof guestAst Yi.
End QbMX.
Module QbMY.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaM Qe0 Qbf QJ Qaf QN QT SiteTracker Qca QsI QQJ QY Qbe Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst arithmetic_reader arithmetic_read_only.
Import QbLm Qat QbJ2 Qae QnC QaT QU Qby Qas.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import Qmv QQs QdY QKD QbLp QbLi.
Import SourceSemantics Parameters.
Import QbLq QG QbJ9 QyN.
Import QbLu QbLv QbLh Qca QbLk QbMX Qzh.
Definition YfsJ {F} root(e:state 64 F)written second:= (forall g u,In g YfqL ->reached root e(bodyof g)u ->YfqF u written second) /\ (forall u hp a d,reached root e getcode u ->Yn u hp ->Yeq u hp(Yur YnM written)[auth_row written a;auth_row second d] ->YfqY u written second a d).
Lemma YfsK {F}(s:state 64 F)ls written second:YfqF s written second ->YfqF(set_locals ls(dec_clock s))written second.
Proof.
intros Rows hp a d H Group;set(e:=set_locals ls(dec_clock s))in*.
assert(G0:Yeq s hp(Yur YnM written)[auth_row written a;auth_row second d]).
{ apply(YyO e s hp hp _ _ Group(N.le_refl _)eq_refl eq_refl);reflexivity. }
destruct(Rows hp a d H G0)as(bs&tx&msg&fence&first&owns&Tables&Cover).
exists bs,tx,msg,fence,first,owns;split;[|exact Cover].
pose proof Tables as(top&os&fs&ws&P&Al&Cap&_).
apply(YHm s e bs tx msg fence first top top owns Tables P P Al ltac:(lia));reflexivity.
Qed.
Theorem YfsL input ctxt s0 k en gate written second f e:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YcL en ->lreach YcL en YkE gate ->Ya gate(strlit "written")written ->w2n written<=w2n second ->reached YkE gate(bodyof f)e ->account_query f=true ->YfsJ(bodyof f)e written second ->YfsF(bodyof f)e written second.
Proof.
intros D start Root Pre W Order Visit Q(Accounts&Codes);split;[|exact Codes].
assert(C:code e=Yi)by exact(YN QG.entry_call start(evaluate_decls_functions _ guestAst s0 D)_ _(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _(Y8 _ _ _ _ Pre)Visit))).
intros v Hit;destruct(Yfqu f e v Q C Hit)as(q&u&xs&ls& (At&Here& ->) & [Acct|Code]).
- destruct Acct as(g&Name&Entry);exact(YfsK u ls written second(Accounts g u Name Entry)).
- destruct Code as(getter&Enter&Path).
refine(Yfqv input ctxt s0 k en gate written second getter q u xs ls D Root Pre W Order(reached_trans _ _ _ _ _ _ Visit Enter)Path Here _).
intros hp a d H G;exact(Codes getter hp a d Enter H G).
Qed.
End QbMY.
Module QbMZ.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaM Qe0 Qbf QJ QN QT SiteTracker QsI QQJ Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst arithmetic_reader arithmetic_read_only.
Import QbLm Qat QbJ2 QnC QaT QU Qby Qas.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import Qmv.
Import SourceSemantics Parameters.
Import QbLq QbJ9 QyN.
Import QbLv QbLk.
Import QbMY Qas.
Definition YfsM {F}(en:state 64 F):=forall gate written second,lreach YcL en YkE gate ->w2n written+88<=w2n second ->Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->YfsJ YkE gate written second.
End QbMZ.
Module QbMa.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QU.
Open Scope N_scope.
Import asm.
Import QPP QQh Qow Quj QbX QaC Qap QCu.
Import list.
Import Qcs QtL QVW QF7 Qa3 Qab QaC.
Import Qkz.
Import FrameIterationWork.
Import Qa9G Qa2 Que Qbr Qap Qam.
Import lemmas.
Import Qr7 Qbe Qakr Qa3C Qdd QmZ QzB QaC.
Definition output_window {F}(s:state 64 F)(rec:word 64):=exists size,Ya s(strlit "out_size")size/\(size=n2w 0 \/exists base off,eval s(Ybc(strlit "ev")24)=Some(ValWord base) /\Ya s(strlit "out_start")off/\ w2n(base+off)%w+w2n size<=w2n rec).
Lemma copied_message_output {F}(s t:state 64 F)ev rec tail:code s=Yi ->Ykn ev rec tail ->output_window s rec ->evaluate(YtP,s)=(None,t) ->forall a,w2n rec<=w2n a ->memory t a=memory s a.
Proof.
intros C Geo(size&Size&Window)Run.
destruct(Yhn _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&u&Args&Look&Call&Body& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "out_size");YlN 128]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Size in Args.
destruct(eval s(YlN 128))as[loaded|]eqn:Read;[|discriminate Args].
destruct(YgT _ _ _ Read)as(len& ->);injection Args as<-.
rewrite C in Look;change(strlit "min")with(YadZ true)in Look.
pose proof(Yadb true size len _ _ _(dec_clock s)z val Look Call)as ->.
unfold lookup_code in Look;rewrite Yada in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
pose proof(@YCM F _(fun x=>x) (fun _=>false)ltac:(intros f Bad;discriminate Bad) (Yh guestFn_min)eq_refl(set_locals ls(dec_clock s))z _ C Call)as Same.
set(actual:=YSh true size len)in*.
set(st:=set_var(strlit "actual")(ValWord actual)(set_locals(locals s)z))in*.
assert(Mem:memory st=memory s)by exact(f_equal(@memory 64 F)Same).
assert(Fr:Yj st=Yj s)by exact Same.
assert(A:Ya st(strlit "actual")actual)by(unfold Ya,st;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Bound:w2n actual<=w2n size)by(unfold actual;rewrite Yadc;apply N.le_min_l).
rewrite evaluate_eqn in Body;cbn[evaluate_body eval]in Body;rewrite A in Body;cbn[ValWord word_cmp]in Body.
destruct(decide(actual=n2w 0))as[Z|NZ].
- subst actual;rewrite Z in Body;change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Body;cbn iota in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;injection Body as<-;intros a I;change(memory st a=memory s a);rewrite Mem;reflexivity.
- assert(T:bool_decide(actual=n2w 0)=false)by(unfold bool_decide;destruct(decide _);congruence).
rewrite T in Body;cbn iota in Body.
destruct Window as[Z|(base&off&Base&Off&W)].
+rewrite Z in Bound;change(w2n actual<=0)in Bound;exfalso;apply NZ;rewrite<-(n2w_w2n actual);f_equal;lia.
+assert(Here:Ya st(strlit "out_start")off)by(unfold st,Ya;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Off).
assert(Bs:eval st(Ybc(strlit "ev")24)=Some(ValWord base))by(change(eval(Yj st)(Ybc(strlit "ev")24)=Some(ValWord base));rewrite Fr;exact Base).
assert(Cs:code st=Yi)by(change(code(Yj st)=Yi);rewrite Fr;exact C).
pose proof(YaKz st(Ybc(strlit "ev")24)(Var Local(strlit "out_start"))base off Bs Here)as Dst.
intros a I;change(memory u a=memory s a);rewrite<-Mem.
apply(YdeS st u ev rec tail _(Ybc(strlit "ev")144)(Var Local(strlit "actual")) (base+off)%w(w2n actual)Cs Geo Dst);[rewrite n2w_w2n;exact A|lia|exact Body|exact I].
Qed.
End QbMa.
Module QP2.
Import QF4.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QU.
Open Scope N_scope.
Import asm.
Import Qtb QPP QQh Qow Qaq Quj QbX QZ Qap QCu.
Import list.
Import Qcs QtL QVW QjO QF7 Qa3 Qab.
Import Qkz.
Import FrameIterationWork.
Import Qa9G Qa2 Que Qap Qam.
Import lemmas.
Import Qr7 Qbe QbMa QzB Q4r Qa3C Qdd QmZ Qab.
Import Qe0 QeS QFr SiteTracker.
  Definition copy_call:prog 64:=panLang.Call(Some(None,None))(strlit "memcpy") [Op asm.Add[Ybc(strlit "ev")24;Var Local(strlit "out_start")];Ybc(strlit "ev")144;Var Local(strlit "actual")].
Lemma cc_eq:YtP=DecCall(strlit "actual")One(strlit "min")[Var Local(strlit "out_size");YlN 128] (If(Cmp NotEqual(Var Local(strlit "actual"))(panLang.Const(n2w 0)))copy_call panLang.Skip).
Proof. reflexivity. Qed.
Lemma YfsN {F}(s u:state 64 F)q args size:code s=Yi ->Ya s(strlit "out_size")size ->lreach YtP s q u ->YJ q(strlit "memcpy")args ->forall d src n,extra.OPT_MMAP(eval u)args=Some[ValWord d;ValWord src;ValWord n] ->exists len,eval s(YlN 128)=Some(ValWord len) /\ w2n n=N.min(w2n size)(w2n len) /\0<w2n n/\ forall base off,eval s(Ybc(strlit "ev")24)=Some(ValWord base) ->Ya s(strlit "out_start")off ->d=(base+off)%w.
Proof.
intros C Size R Here.
rewrite cc_eq in R.
destruct(YmD _ _ _ _ _ _ _ _ R)as[(-> &_)|(b&ls&rt&val&z&En&Call&Sh&R1)];[notsite Here|].
pose proof En as(vs&Args&Look&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Size in Args.
destruct(eval s(YlN 128))as[loaded|]eqn:Read;[|discriminate Args].
destruct(YgT _ _ _ Read)as(len& ->);injection Args as<-.
rewrite C in Look;change(strlit "min")with(YadZ true)in Look.
pose proof(Yadb true size len _ _ _(dec_clock s)z val Look Call)as ->.
unfold lookup_code in Look;rewrite Yada in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
pose proof(@YCM F _(fun x=>x) (fun _=>false)ltac:(intros f Bad;discriminate Bad) (Yh guestFn_min)eq_refl(set_locals ls(dec_clock s))z _ C Call)as Same.
set(actual:=YSh true size len)in*.
set(st:=set_var(strlit "actual")(ValWord actual)(set_locals(locals s)z))in*.
assert(Fr:Yj st=Yj s)by exact Same.
assert(A:FLOOKUP(locals st)(strlit "actual")=Some(ValWord actual))by(unfold st;exact(Ypo _ _ _)).
assert(Bound:w2n actual=N.min(w2n size)(w2n len))by(unfold actual;rewrite Yadc;reflexivity).
destruct(YdNE _ _ _ _ _ _ R1)as[(-> &_)|(gw&Gw&Rb)];[notsite Here|].
destruct(negb(bool_decide(gw=n2w 0)))eqn:Nz.
2:{ apply YJf in Rb;[subst q;notsite Here|intros rr ww LL;inversion LL]. }
change(lreach copy_call st q u)in Rb;unfold copy_call in Rb;apply YGb in Rb;destruct Rb as(-> & ->).
cbn[YJ]in Here;destruct Here as[_<-].
intros d src n Av;destruct(mmap3 _ _ _ _ _ _ _ Av)as(A1&_&A3).
cbn[eval]in A3;rewrite A in A3;injection A3 as<-.
exists len;split;[reflexivity|split;[exact Bound|split]].
- destruct(N.eq_dec(w2n actual)0)as[Zero|Pos];[|lia].
assert(A0:actual=n2w 0)by(rewrite<-(n2w_w2n actual),Zero;reflexivity).
cbn[eval]in Gw;rewrite A,A0 in Gw;vm_compute in Gw;injection Gw as<-;vm_compute in Nz;discriminate Nz.
- intros base off Base Off.
assert(Ho:Ya st(strlit "out_start")off)by(unfold st,Ya;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;exact Off).
assert(Bs:eval st(Ybc(strlit "ev")24)=Some(ValWord base))by(change(eval(Yj st)(Ybc(strlit "ev")24)=Some(ValWord base));rewrite Fr;exact Base).
pose proof(YaKz st(Ybc(strlit "ev")24)(Var Local(strlit "out_start"))base off Bs Ho)as Dst;rewrite Dst in A1;now injection A1.
Qed.
Theorem YfsO {F}(s u:state 64 F)q f args rec:code s=Yi ->output_window s rec ->lreach YtP s q u ->YJ q f args ->bulk_f f=true ->YfVQ u f args rec.
Proof.
intros C(size&Size&Window)R Here Bf.
destruct(YfVR f Bf)as[->| ->];[exfalso;pose proof(Ygi _ _ _ _ _ _ R Here)as I;vm_compute in I;exact I|].
split;[intro Q;discriminate Q|intros _ d src n Av].
destruct(YfsN s u q args size C Size R Here d src n Av)as(len&_&Min&Pos&Dst).
destruct Window as[->|(base&off&Base&Off&Bound)].
- change(w2n(n2w 0:word 64))with 0 in Min;lia.
- rewrite(Dst base off Base Off);lia.
Qed.
Ltac skipseq P R Here:=let P':=fresh "P" in let R':=fresh "R" in destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[?Rl|(?w& ?Ew&P' &R')]]; [notsite Here|exfalso;match goal with Rl:lreach _ _ _ _|- _=>pose proof(Ygi _ _ _ _ _ _ Rl Here)as I;vm_compute in I;exact I end|];clear P R;rename P' into P;rename R' into R.
Import QvD QAJ Qmt.
Local Opaque evaluate Yi guestAst.
Lemma YfsP {F} (ds s:state 64 F):evaluate(If(Cmp NotEqual(YlN 160)(panLang.Const(n2w 0)))YjW YlG,ds)=(None,s) ->exists arm,(arm=YjW \/arm=YlG) /\evaluate(arm,ds)=(None,s).
Proof.
intros Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval ds _)as[[[w]| |]|]in Run;try discriminate Run.
destruct(negb(bool_decide(w=n2w 0)))in Run;eauto.
Qed.
Lemma Y3n {F} key e(s t:state 64 F):evaluate(Assign Global key e,s)=(None,t) ->memory t=memory s/\ locals t=locals s.
Proof.
intros Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s e)as[v|]in Run;[|discriminate];destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-;split;reflexivity|discriminate].
Qed.
Lemma YfsQ {F} (s mid:state 64 F)w:eval s(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) ->negb(bool_decide(w=n2w 0))=false ->evaluate(YcH,s)=(None,mid) ->mid=s.
Proof.
intros Test Message Run;apply Bool.negb_false_iff in Message;apply bool_decide_spec in Message;subst w.
set(yes:=match YcH with If _ a _=>a|_=>panLang.Skip end).
pose proof(YaxS _ yes panLang.Skip s mid None Test Run)as Skip.
rewrite evaluate_eqn in Skip;injection Skip as<-;reflexivity.
Qed.
Lemma YfsR {F}(en:state 64 F)actual ch value rec parent:eval en(Var Global(strlit "cur_cont"))=Some actual ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->Yl en rec 0=panSem.Word parent ->eval(set_var(strlit "child")ch(set_var(strlit "rec")actual en))(YaXV 0)=Some value ->value=ValWord parent.
Proof.
intros R Cur Cell Read;change(FLOOKUP(globals en)(strlit "cur_cont")=Some actual)in R;rewrite Cur in R;injection R as<-.
lazymatch type of Read with eval ?st _=_=>apply(YGJ st rec 0 parent value);[|exact Cell|exact Read]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YfsS {F}(sn mid ds:state 64 F)e parent:Ya sn(strlit "parent")parent ->evaluate(Assign Global(strlit "ev")(Var Local(strlit "parent")),sn)=(None,mid) ->evaluate(Assign Global(strlit "cur_cont")e,mid)=(None,ds) ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent).
Proof.
intros Par A B;rewrite evaluate_eqn in A;cbn[evaluate_body eval]in A;rewrite Par in A.
destruct(is_valid_value _ _ _ _)in A;[injection A as<-|discriminate].
rewrite evaluate_eqn in B;cbn[evaluate_body]in B;destruct(eval _ e)as[v|]in B;[|discriminate].
destruct(is_valid_value _ _ _ _)in B;[injection B as<-|discriminate].
cbn[set_kvar set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Ltac keepseq P R Here E:=let P':=fresh "P" in let R':=fresh "R" in destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[?Rl|(?w&E&P' &R')]]; [notsite Here|exfalso;match goal with Rl:lreach _ _ _ _|- _=>pose proof(Ygi _ _ _ _ _ _ Rl Here)as I;vm_compute in I;exact I end|];clear P R;rename P' into P;rename R' into R.
Lemma YfsT {F}(e u:state 64 F)q args:lreach(Yh guestFn_finish_child)e q u ->YJ q(strlit "memcpy")args ->exists ds arm s,lreach(Yh guestFn_finish_child)e YeJ ds/\ memory ds=memory e/\(forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\(arm=YjW \/arm=YlG) /\ evaluate(arm,ds)=(None,s) /\ lreach(Yh guestFn_finish_child)e YtP s/\lreach YtP s q u.
Proof.
intros R Here.
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Rl|(wz&_&_&Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(Ygi _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> &_)|(gwz&Test&Pb&Rb)];[notsite Here|].
destruct(negb(bool_decide(gwz=n2w 0)))eqn:Message.
{ exfalso;pose proof(Ygi _ _ _ _ _ _ Rb Here)as I;vm_compute in I;exact I. }
destruct(tseq _ _ _ _ _ _ _ Pb Rb)as[(-> &_)|[Rl2|(w3z&Arm&P3&R3)]];[notsite Here| |].
{ exfalso;pose proof(Ygi _ _ _ _ _ _ Rl2 Here)as I;vm_compute in I;exact I. }
lazymatch type of Arm with evaluate(_,?ds)=_=>destruct(YfsP ds w3z Arm)as(arm&Which&Run);exists ds,arm,w3z;split;[exact P|split;[|split;[|exact(conj Which(conj Run(conj P3 R3)))]]]end.
all:destruct(Y3n _ _ _ _ SetRec)as(Mrec&Lrec).
all:destruct(Y3n _ _ _ _ SetEv)as(Mev&Lev).
all:pose proof(Yl4(strlit "kind")YcH eq_refl _ _ None Create Logic.I)as K.
all:cbn[eval]in Test;rewrite Lrec,Lev,K in Test.
all:lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>pose proof(YfsQ sn mid gwz Test Message Create)as Same end.
- now rewrite Mrec,Mev,Same.
- intros rec parent Cur Word;rewrite Same in SetEv.
refine(YfsS _ _ _ _ parent _ SetEv SetRec).
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(YfsR e v v0 v1 rec parent Ev Cur Word Ev1).
Qed.
Lemma YfsU {F}(e u:state 64 F)q args:lreach(Yh guestFn_finish_child)e q u ->YJ q(strlit "memcpy")args ->exists ds arm s,lreach(Yh guestFn_finish_child)e YeJ ds/\ memory ds=memory e/\ (arm=YjW \/arm=YlG) /\ evaluate(arm,ds)=(None,s) /\ lreach(Yh guestFn_finish_child)e YtP s/\lreach YtP s q u.
Proof.
intros Site Here;destruct(YfsT e u q args Site Here)as(ds&arm&s&D&Mem&_&Which&Run&Scope&Copy);exists ds,arm,s;auto 8.
Qed.
Lemma YfsV {F}(e u:state 64 F)q args:lreach(Yh guestFn_finish_child)e q u ->YJ q(strlit "memcpy")args ->exists s,lreach(Yh guestFn_finish_child)e YtP s/\lreach YtP s q u.
Proof.
intros Site Here;destruct(YfsU e u q args Site Here)as(ds&arm&s&_&_&_&_&Scope&Copy);now exists s.
Qed.
  Import Parameters.
End QP2.
Module QSN.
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
Import QP2 Qtl SiteTracker QF4 Qe0 QFr QeS QtL QjO QvD QAJ Qmt QCd QDD QZ Qap QaG Qaq Qes Qfa QQ Qae QN QT QJ Qtb QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma call_leaf {F} o f xs(s u:state 64 F)q:lreach(panLang.Call o f xs)s q u ->match o with Some(_,Some _)=>False|_=>True end ->q=panLang.Call o f xs/\u=s.
Proof.
intros R H;destruct(lreach_first _ _ _ _ R)as[E|(r&w&L&_)];[exact E|exfalso].
inversion L;subst;exact H.
Qed.
Lemma YfsW {F} key ex(s t:state 64 F):evaluate(Assign Global key ex,s)=(None,t) -> (exists v,eval s ex=Some v/\FLOOKUP(globals t)key=Some v) /\(forall k,k<>key ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
Proof.
intros Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s ex)as[v|]eqn:V in Run;[|discriminate].
destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate].
split;[exists v;split;[exact V|cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|contradiction]]|].
intros k N;cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[subst;contradiction|reflexivity].
Qed.
Definition YfsX {F}(ds u:state 64 F):= (exists a b c,evaluate(YiJ,ds)=(None,a) /\evaluate(YVq,a)=(None,b) /\ evaluate(YqQ,b)=(None,c) /\evaluate(Yqd,c)=(None,u)) \/ (exists a,evaluate(Ydt,ds)=(None,a) /\evaluate(Yqd,a)=(None,u)).
Lemma YfsY {F}(e u:state 64 F)q args:lreach(Yh guestFn_finish_child)e q u ->YJ q(strlit "stack_push")args -> (exists ds w,lreach(Yh guestFn_finish_child)e YeJ ds/\ eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/exists ds,lreach(Yh guestFn_finish_child)e YeJ ds/\memory ds=memory e/\ (forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)) /\ (forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k) /\ YfsX ds u.
Proof.
intros R Here.
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 adv P R Here.
keepseq P R Here Create. keepseq P R Here SetEv. keepseq P R Here SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Rl|(wz&_&_&Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(Ygi _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> &_)|(gwz&Test&Pb&Rb)];[notsite Here|].
destruct(negb(bool_decide(gwz=n2w 0)))eqn:Message.
{ left;lazymatch type of P with lreach _ _ _ ?ds=>exists ds,gwz;split;[exact P|split;[exact Test|exact Message]]end. }
right.
destruct(tseq _ _ _ _ _ _ _ Pb Rb)as[(-> &_)|[Rl2|(w3z&Arm&P3&R3)]];[notsite Here| |].
2:{ exfalso;pose proof(Ygi _ _ _ _ _ _ R3 Here)as I;vm_compute in I;exact I. }
destruct(Y3n _ _ _ _ SetRec)as(Mrec&Lrec).
destruct(Y3n _ _ _ _ SetEv)as(Mev&Lev).
pose proof(Yl4(strlit "kind")YcH eq_refl _ _ None Create Logic.I)as K.
cbn[eval]in Test;rewrite Lrec,Lev,K in Test.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid) =>pose proof(YfsQ sn mid gwz Test Message Create)as Same end.
destruct(YfsW _ _ _ _ SetRec)as(_&Krec).
destruct(YfsW _ _ _ _ SetEv)as(_&Kev).
lazymatch type of P with lreach _ _ _ ?ds=>exists ds end.
split;[exact P|split;[now rewrite Mrec,Mev,Same|split;[|split]]].
- intros rec parent Cur Word;rewrite Same in SetEv.
refine(YfsS _ _ _ _ parent _ SetEv SetRec).
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(YfsR e v v0 v1 rec parent Ev Cur Word Ev1).
- intros k N1 N2;rewrite(Krec k N2),(Kev k N1),Same;reflexivity.
- pose proof(lrs _ _ _ _ _ _ Pb(l_seql _ _ _))as Pi2.
destruct(tif _ _ _ _ _ _ _ _ Pi2 Rl2)as[(-> &_)|(aw&ATest&Pa&Ra)];[notsite Here|].
destruct(negb(bool_decide(aw=n2w 0)))eqn:Failed;unfold YfsX.
+left.
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here|exfalso;pose proof(Ygi _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa1 Ra1)as[(-> &_)|[Rx|(b&Eb&Pa2&Ra2)]];[notsite Here|exfalso;pose proof(Ygi _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa2 Ra2)as[(-> &_)|[Rx|(c&Ec&Pa3&Ra3)]];[notsite Here|exfalso;pose proof(Ygi _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa3 Ra3)as[(-> &_)|[Rx|(x&Ex&Pa4&Ra4)]];[notsite Here|exfalso;pose proof(Ygi _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(call_leaf _ _ _ _ _ _ Ra4 Logic.I)as(_& ->).
exists a,b,c;split;[exact Ea|split;[exact Eb|split;[exact Ec|exact Ex]]].
+right.
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rx|(a&Ea&Pa1&Ra1)]];[notsite Here|exfalso;pose proof(Ygi _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(tseq _ _ _ _ _ _ _ Pa1 Ra1)as[(-> &_)|[Rx|(x&Ex&Pa2&Ra2)]];[notsite Here|exfalso;pose proof(Ygi _ _ _ _ _ _ Rx Here)as I;vm_compute in I;exact I|].
destruct(call_leaf _ _ _ _ _ _ Ra2 Logic.I)as(_& ->).
exists a;split;[exact Ea|exact Ex].
Qed.
Import Qac.
Lemma YfsZ {F}(s t:state 64 F)ev:memory t=memory s ->FLOOKUP(globals t)(strlit "frame_mem_ptr")=FLOOKUP(globals s)(strlit "frame_mem_ptr") ->FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr") ->Yhs s ev ->Yhs t ev.
Proof.
intros Mem Fp Sp(base&sp&cap&fp&top&C8&C16&C232&Rest).
exists base,sp,cap,fp,top;unfold Yl in*;rewrite Mem,Fp,Sp;auto.
Qed.
  Theorem Yfsa {F}(e u:state 64 F)q args(rec parent prev hp ew:word 64):mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 0=panSem.Word parent ->YH parent ->Yhs e parent ->Yss e parent prev ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->Yn e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) -> (forall ds a,lreach(Yh guestFn_finish_child)e YeJ ds ->memory ds=memory e ->evaluate(YiJ,ds)=(None,a) ->parent_fields ds a parent) -> (forall ds a,lreach(Yh guestFn_finish_child)e YeJ ds ->memory ds=memory e ->evaluate(Ydt,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart) ->lreach(Yh guestFn_finish_child)e q u ->YJ q(strlit "stack_push")args -> (exists ds w,lreach(Yh guestFn_finish_child)e YeJ ds/\ eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/YF u parent/\Yhs u parent/\Yd95 u parent.
Proof.
intros M Cur Word Fr Placed Room Low Gap Hp Hpl Emp Roll Merge Site Here.
destruct(YfsY e u q args Site Here)as[Creation|(ds&Pds&Mem&EvF&Keys&Prefix)];[left;exact Creation|right].
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ Pds))as Ms.
pose proof(EvF rec parent Cur Word)as Evds.
assert(Kf:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k)by exact Keys.
assert(Pds':Yhs ds parent)by(apply(YfsZ e ds parent Mem);[apply Kf|apply Kf|exact Placed];intro X;vm_compute in X;discriminate X).
assert(Roomd:Yss ds parent prev)by exact(YfSg e ds parent prev Mem Room).
assert(Empd:FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew))by(rewrite Kf;[exact Emp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a&b&c&Ea&Eb&Ec&Ex)|(a&Ea&Ex)].
- assert(Acc:evaluate(Yo9,a)=(None,c)).
{ unfold Yo9;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
assert(Hpd:Yn ds hp)by(unfold Yn;rewrite Kf;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct(YfSc ds a c u parent prev hp ew Ms Evds Fr Roomd Hpd Hpl Low Gap Empd Ea(Roll ds a Pds Mem Ea)Acc Ex)as(W&K).
destruct(YfSZ ds u parent Pds' W K)as(Pu&Wu).
exact(conj(YKC _ _ _ K Evds)(conj Pu Wu)).
- destruct(Merge ds a Pds Mem Ea)as(Pa&hp' &Hp' &Hpl').
destruct(YfSd ds a u parent prev hp' ew Ms Evds Fr Roomd Low Gap Empd Ea Pa Hp' Hpl' Ex)as(W&K).
destruct(YfSZ ds u parent Pds' W K)as(Pu&Wu).
exact(conj(YKC _ _ _ K Evds)(conj Pu Wu)).
Qed.
Theorem Yfsb {F}(e u:state 64 F)q args(rec parent prev hp ew:word 64):mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 0=panSem.Word parent ->YH parent ->Yhs e parent ->Yss e parent prev ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->Yn e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) -> (forall ds a,lreach(Yh guestFn_finish_child)e YeJ ds ->memory ds=memory e ->YF ds parent ->(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k) ->evaluate(YiJ,ds)=(None,a) ->parent_fields ds a parent) -> (forall ds a,lreach(Yh guestFn_finish_child)e YeJ ds ->memory ds=memory e ->YF ds parent ->(forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k) ->evaluate(Ydt,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart) ->lreach(Yh guestFn_finish_child)e q u ->YJ q(strlit "stack_push")args -> (exists ds w,lreach(Yh guestFn_finish_child)e YeJ ds/\ eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/YF u parent/\Yhs u parent/\Yd95 u parent.
Proof.
intros M Cur Word Fr Placed Room Low Gap Hp Hpl Emp Roll Merge Site Here.
destruct(YfsY e u q args Site Here)as[Creation|(ds&Pds&Mem&EvF&Keys&Prefix)];[left;exact Creation|right].
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ Pds))as Ms.
pose proof(EvF rec parent Cur Word)as Evds.
assert(Kf:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k)by exact Keys.
assert(Pds':Yhs ds parent)by(apply(YfsZ e ds parent Mem);[apply Kf|apply Kf|exact Placed];intro X;vm_compute in X;discriminate X).
assert(Roomd:Yss ds parent prev)by exact(YfSg e ds parent prev Mem Room).
assert(Empd:FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew))by(rewrite Kf;[exact Emp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a&b&c&Ea&Eb&Ec&Ex)|(a&Ea&Ex)].
- assert(Acc:evaluate(Yo9,a)=(None,c)).
{ unfold Yo9;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
assert(Hpd:Yn ds hp)by(unfold Yn;rewrite Kf;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct(YfSc ds a c u parent prev hp ew Ms Evds Fr Roomd Hpd Hpl Low Gap Empd Ea(Roll ds a Pds Mem Evds Kf Ea)Acc Ex)as(W&K).
destruct(YfSZ ds u parent Pds' W K)as(Pu&Wu).
exact(conj(YKC _ _ _ K Evds)(conj Pu Wu)).
- destruct(Merge ds a Pds Mem Evds Kf Ea)as(Pa&hp' &Hp' &Hpl').
destruct(YfSd ds a u parent prev hp' ew Ms Evds Fr Roomd Low Gap Empd Ea Pa Hp' Hpl' Ex)as(W&K).
destruct(YfSZ ds u parent Pds' W K)as(Pu&Wu).
exact(conj(YKC _ _ _ K Evds)(conj Pu Wu)).
Qed.
End QSN.
