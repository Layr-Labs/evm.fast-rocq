From Candidate Require Import ProofBatch0103 ProofBatch0067 ProofBatch0054 ProofBatch0006 ProofBatch0023 ProofBatch0000 ProofBatch0074 ProofBatch0042 ProofBatch0036 ProofBatch0012 ProofBatch0029 ProofBatch0007 ProofBatch0002 ProofBatch0057 ProofBatch0011 ProofBatch0055 ProofBatch0014 ProofBatch0070 ProofBatch0003 ProofBatch0059 ProofBatch0077 ProofBatch0076 ProofBatch0021 ProofBatch0024 ProofBatch0047 ProofBatch0128 ProofBatch0130 ProofBatch0013 ProofBatch0056 ProofBatch0001 ProofBatch0087 ProofBatch0039 ProofBatch0080 ProofBatch0088 ProofBatch0090 ProofBatch0104 ProofBatch0079 ProofBatch0065 ProofBatch0040 ProofBatch0072 ProofBatch0068 ProofBatch0051 ProofBatch0085 ProofBatch0089 ProofBatch0093 ProofBatch0018 ProofBatch0063 ProofBatch0034 ProofBatch0129 ProofBatch0120 ProofBatch0081 ProofBatch0125 ProofBatch0126 ProofBatch0022 ProofBatch0026 ProofBatch0035 ProofBatch0082 ProofBatch0058 ProofBatch0028 ProofBatch0119 ProofBatch0046 ProofBatch0041 ProofBatch0025 ProofBatch0004 ProofBatch0123 ProofBatch0092 ProofBatch0122 ProofBatch0095 ProofBatch0127 ProofBatch0064 ProofBatch0100 ProofBatch0121 ProofBatch0075 ProofBatch0083 ProofBatch0062 ProofBatch0084 ProofBatch0032 ProofBatch0044 ProofBatch0098 ProofBatch0097 ProofBatch0066 ProofBatch0086 ProofBatch0078 ProofBatch0124 ProofBatch0052 ProofBatch0096 ProofBatch0099 ProofBatch0045 ProofBatch0073 ProofBatch0094 ProofBatch0111 ProofBatch0038 ProofBatch0071 ProofBatch0060 ProofBatch0009 ProofBatch0043 ProofBatch0109 ProofBatch0102 ProofBatch0101 ProofBatch0069 ProofBatch0053 ProofBatch0010 ProofBatch0108 ProofBatch0105 ProofBatch0114 ProofBatch0113 ProofBatch0019 ProofBatch0037 ProofBatch0005 ProofBatch0020 ProofBatch0091 ProofBatch0118 ProofBatch0116.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require Parameters SourceSemantics SubmissionModel NatE Challenge Observations SourceAllocation.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Stdlib Require Relations ZArith List.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.
From Stdlib.Sorting Require Permutation.
Module QcbJ.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qxd Qb5 Qji QZ Qag QU Qb3 Qk3 QUd QaX QaM QQ Qkf Qel Qg6 QqE QbB QyH QJ Qab Qdw QaR QN Qae Qby Qbb QvB Qad Qvl QER QZ6 Qb3m.
Open Scope N_scope.
Lemma Yihw:forall k,List.In k Yr3 ->YdMc k.
Proof.
assert(K:List.forallb(fun k=>List.forallb(Qag.entry_ok k YdMb)(functions guestAst))Yr3=true)by(vm_compute;reflexivity).
rewrite List.forallb_forall in K;exact K.
Qed.
Local Opaque evaluate Yi.
Theorem Yihx {F}(s t:state 64 F)msg ptr packet bs pl rows n bo arr tx log buf ws dir floor fence first owns:mapped s ->Ya s(strlit "msg")msg ->Yqk s msg ->Yl s msg 24=Word ptr ->YaV s bs tx msg fence first owns ->YgU s bs pl rows n bo arr tx log buf ws dir floor(w2n fence) ->evaluate(Ybk,s)=(Some(panSem.Return(ValWord packet)),t) ->exists route last stop,reached Ybk s Yd9 route/\evaluate(Yd9,route)=(Some(panSem.Return(ValWord packet)),last) /\ Yj t=Yj last/\Ya route(strlit "msg")msg/\Yl route msg 24=Word ptr/\ Ya route(strlit "out")packet/\w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop/\ table_heap_frame s route packet stop/\ (forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals route)key=FLOOKUP(globals s)key) /\ (forall key,List.In key Yr3 ->FLOOKUP(globals route)key=FLOOKUP(globals s)key) /\Y7 route bs tx msg fence first(Yai owns packet stop) /\ YnC route bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet).
Proof.
intros M Msg Region Cell Tables Cat Run;pose proof(proj1 M)as C.
destruct(Yhh _ _ _ _(proj1 Ysu)_ _ _ _ _(reached_root Ybk s)Run)as(route&last&Path&Visit&Slots&E).
pose proof(Y9w _ _ _ _ _ Path)as Steps;change(follows_route YpR YhO s Yd9 route)in Steps.
destruct(YTc s route Yd9 msg ptr C Msg Region Cell Steps)as(_&Arg&Read&out&Out&Fit).
assert(Ret:ValWord packet=ValWord out)by(exact(YbQp(strlit "out")Yd9 ltac:(vm_compute;reflexivity)route last _ out Out E)).
injection Ret as<-.
destruct(Ykq _ _ _ _ _ Path _ _ E)as(z&Full&Final);rewrite Run in Full;injection Full as<-.
destruct(YzA s t(ValWord packet)C Run)as(base&V&Heap&_);injection V as<-.
destruct Region as(hp&fp&sp&Arena&Ordered&Room).
assert(Eq:hp=packet)by(pose proof(proj1 Arena)as H;unfold Yn in H;rewrite Heap in H;now injection H).
subst hp.
destruct(YN5 s route Yd9 packet fp sp C Arena Ordered Steps)as(Ptrs&Order&Span&Keep).
set(stop:=Yac packet(n2w 96))in*.
destruct Order as(_&Max&_&_&_&Align&_).
assert(Bound:w2n packet<=w2n stop<=w2n Yy)by(change(w2n stop<=w2n Yy)in Max;lia).
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals route)key=FLOOKUP(globals s)key).
{ intros key In;pose proof wrapper_catalog_globals as Reflected;rewrite List.forallb_forall in Reflected.
exact(YCm key(Reflected key In)s route Yd9 packet fp sp C Arena Ordered Steps). }
assert(Layout:table_heap_frame s route packet stop).
{ constructor;try assumption;[exact(proj1 Ptrs)|apply Keys;now left|apply Keys;right;now left|exact(YbH _ _ _ _ Visit)|exact(reached_byte_order _ _ _ _ Visit)]. }
exists route,last,stop;do 10(split;[assumption|]).
split;[intros key H;exact(YCm key(Yihw key H)s route Yd9 packet fp sp C Arena Ordered Steps)|].
exact(YenC s route packet stop bs pl rows n bo arr tx log buf ws dir floor fence first msg owns M Tables Cat Layout Span Keys).
Qed.
End QcbJ.
Module Q5R.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Parameters.
Import QaD QfL Qb5 Qas QZ QU Qb3 Qk3 QQ Qkf QaH QbB Qac QJ QaU Qab QcXy QcbI QkS QkY Qdw Qa5 QY QaR QG Qae Qby Qcp QvB QcbJ Qxd.
Open Scope N_scope.
Section Wrapper.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Definition Yihy(entry:state 64 F)msg tx log buf dir floor fence first(regions:word 64->N->Prop)(watch:word 64->Prop):=forall en mid frame packet stop,let owns:=Yai regions packet stop in let registered:=fun s=>Y7 s bs tx msg fence first owns/\ YnC s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in wrapper_packet_origin start lower Ycq en msg packet ->reached QG.entry_call start Ycq en ->evaluate(Ycq,en)=(Some(panSem.Return(ValWord frame)),mid) ->lower<=clock mid ->Ya en(strlit "msg")msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->table_heap_frame entry en packet stop ->(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)key=FLOOKUP(globals entry)key) ->registered en ->registered mid ->Yav en ->Yav mid.
Definition Yihz(entry:state 64 F)msg tx log buf dir floor fence first(regions:word 64->N->Prop)(watch:word 64->Prop):=forall route last packet stop,let owns:=Yai regions packet stop in let registered:=fun s=>Y7 s bs tx msg fence first owns/\ YnC s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in wrapper_packet_origin start lower Yd9 route msg packet ->reached QG.entry_call start Yd9 route ->evaluate(Yd9,route)=(Some(panSem.Return(ValWord packet)),last) ->lower<=clock last ->Ya route(strlit "msg")msg ->Yl route msg 24=Word(n2w 0) ->Ya route(strlit "out")packet ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop -> (forall a,watch a ->w2n a+8<=w2n packet) ->table_heap_frame entry route packet stop ->(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals route)key=FLOOKUP(globals entry)key) ->Yl entry msg 24=Word(n2w 0) ->(forall key,List.In key Yr3 ->FLOOKUP(globals route)key=FLOOKUP(globals entry)key) ->reached Ybk entry Yd9 route ->registered route ->registered last/\(Yav route ->Yav last) /\forall a,watch a ->memory last a=memory route a.
Theorem Yii0(site:state 64 F)ls ret msg ptr packet tx log buf dir floor fence first(owns:word 64->N->Prop)(watch:word 64->Prop):let s:=set_locals ls(dec_clock site)in mapped start ->reached QG.entry_call start YcT site ->QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybk ls One ->evaluate(Ybk,s)=(Some(panSem.Return(ValWord packet)),ret) ->lower<=clock ret ->Ya s(strlit "msg")msg ->Yqk s msg ->Yl s msg 24=Word ptr -> (ptr=n2w 0 \/sourceBase<=w2n ptr) ->Yn s packet -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaV s bs tx msg fence first owns ->YgU s bs pl rows n bo arr tx log buf ws dir floor(w2n fence) -> (forall a,watch a ->w2n a+8<=w2n packet) -> (sourceBase<=w2n ptr ->Yenp start lower bo arr pl rows n bs ws s msg tx log buf dir floor fence first owns watch) -> (sourceBase<=w2n ptr ->Yihy s msg tx log buf dir floor fence first owns watch) ->Yihz s msg tx log buf dir floor fence first owns watch ->Yav s ->Yav ret/\ exists stop,Y7 ret bs tx msg fence first(Yai owns packet stop) /\ YnC ret bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet) /\ forall a,watch a ->w2n a+8<=w2n packet ->memory ret a=memory s a.
Proof.
intros s M At Enter Run Cut Named Region Cell Low Hp Cover Tables Cat Before Process PL Create Links.
assert(Visit:reached QG.entry_call start Ybk s)by(eapply reached_child;[exact At|eapply bound_run;exact Enter]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
assert(Origin:forall p en,reached Ybk s p en ->wrapper_packet_origin start lower p en msg packet).
{ intros p en To;exists site,ls,ret;exact(conj At(conj Enter(conj Run(conj Cut(conj Named(conj Hp To)))))). }
destruct Low as[->|Low].
- destruct(Yihx s ret msg(n2w 0)packet bs pl rows n bo arr tx log buf ws dir floor fence first owns Ms Named Region Cell Tables Cat Run)as(route&last&stop&To&End&Frame&Msg&Target&Out&Room&Span&Layout&Keys&GKeep&Init).
pose proof(YaP _ _ _ _ To)as T;rewrite Run,End in T;cbn[snd]in T.
destruct(Create route last packet stop(Origin _ _ To) (reached_trans _ _ _ _ _ _ Visit To)End ltac:(lia)Msg Target Out Room Span Before Layout Keys Cell GKeep To Init)as(Last&Carry&Keep).
destruct(YgR last ret bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first _ Frame Last)as(Gr&Scan).
split.
{ apply(Ycc last ret Frame).
apply Carry;exact(Yib5 s route bs tx msg fence first packet stop owns Tables Layout Links). }
exists stop;split;[exact Gr|split;[exact Scan|]].
intros a E Below;change(memory(Yj ret)a=memory s a);rewrite Frame;change(memory last a=memory s a).
rewrite(Keep a E);exact(table_older_words _ _ _ _ Layout a Below).
- destruct(Yihv s ret msg ptr packet bs pl rows n bo arr tx log buf ws dir floor fence first owns Cover Ms Named Region Cell Low Tables Cat Run)as(en&mid&frame&stop&To&Body&Msg&Room&Span&Layout&Keys&Init&Finish).
pose proof(YaP _ _ _ _ To)as T;rewrite Run,Body in T;cbn[snd]in T.
destruct(Process Low en mid frame packet stop(Origin _ _ To) (reached_trans _ _ _ _ _ _ Visit To)Body ltac:(lia)Msg Room Span Layout Keys Init)as(End&Keep).
destruct(Finish End)as((Returned&Scan) &Carry&Tail).
split.
{ apply Carry;exact(PL Low en mid frame packet stop(Origin _ _ To) (reached_trans _ _ _ _ _ _ Visit To)Body ltac:(lia)Msg Room Span Layout Keys Init End(Yib5 s en bs tx msg fence first packet stop owns Tables Layout Links)). }
exists stop;split;[exact Returned|split;[exact Scan|]];intros a E Below.
rewrite(Tail a Below),(Keep a E);exact(table_older_words _ _ _ _ Layout a Below).
Qed.
End Wrapper.
End Q5R.
Module QDC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QfL Qb5 QZ Qm6 QU Qb3 Qk3 Qah Qht QQ Qgk QEs QTr Qac Qai Qavj QJ Q5R QAq QcG QkS QbKo QfO QkY QbL QfF QY QaR QG Qez Qae Qby QLH Qcp QJS.
Open Scope N_scope.
Definition Yii1 {F}(after:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns:= (registered_scan_tables after bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA after msg) /\ w2n pl+64<=w2n msg/\w2n bo+72<=w2n msg/\(w2n arr+128<=w2n buf/\w2n buf+64<=w2n tx/\w2n arr+128<=floor) /\ Ytl after msg bs/\YQp after msg stop.
Definition Yii2 {F}(start:state 64 F)lower bo arr pl rows n bs ws msg tx log buf dir floor fence first(base:word 64->N->Prop) :=forall after last frame packet stop,let owns:=Yai base packet stop in let registered:=fun s=>Y7 s bs tx msg fence first owns/\ YnC s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last -> (exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) ->Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->opened_child_layout after frame ->Ynz after frame ->Yl after frame 112=panSem.Word msg ->YdH after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after ->Yii1 after bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ->registered last ->Yav after ->Yav last.
Theorem Yii3 input ctxt s0 k lower bo arr pl rows n bs ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->forall site ls msg tx log buf dir floor fence first base watch, (w2n arr+128<=w2n buf/\w2n buf+64<=w2n tx/\w2n arr+128<=floor) ->Yfo4 site bs pl rows n bo arr tx log buf ws dir floor fence ->YPl site msg fence first ->Ytl site msg bs ->Yii2 start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base ->Yihy start lower bo arr pl rows n bs ws(set_locals ls(dec_clock site))msg tx log buf dir floor fence first base watch.
Proof.
intros D start U P site ls msg tx log buf dir floor fence first base watch ArrTx Seed Warm Recipient Tail en mid frame packet stop owns registered Origin Root Run Cut Name MsgEnd Span Prefix SavedKeys(Group&Catalog)Final Links.
pose proof Group as(hp&old&fresh&warm&Ptr&Align&High&_&_&_&Room&First&_&_&_&_&_&_&_&Fits).
destruct(Ycd _ _ _ U P)as(U' &P').
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YeEf input ctxt s0 k lower en mid frame msg hp D U' P' Root Name ltac:(change(w2n hp<=scratchStart)in High;lia)Ptr Align High Run Cut)as(after&last&Visit&Exec&Time&Exit&Cur& (Child&Named) &Layout&Saved&Link&Low&Frame&Keys&Handles).
assert(OriginAfter:wrapper_packet_origin start lower YaA after msg packet).
{ destruct Origin as(originSite&originLs&ret&R&E&V&T&Local&Heap&To).
exists originSite,originLs,ret;exact(conj R(conj E(conj V(conj T(conj Local(conj Heap(reached_trans _ _ _ _ _ _ To Visit))))))). }
assert(PacketOwned:owns packet(w2n stop-w2n packet))by(right;auto).
assert(After:registered after).
{ refine(YhJ en after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp(path_mapped _ _ _ _ M Root) (conj Group Catalog)PacketOwned MsgEnd Frame _ _);apply Keys;cbn;tauto. }
assert(AfterLinks:Yav after).
{ destruct Frame as[H T A S B G Dom Byte Keep].
refine(Yf2F en after bs tx msg fence first hp hp owns hp 0 Group H T(N.le_refl _)ltac:(lia) (or_intror eq_refl)B G Dom Byte _ Links).
intros x Bound _;exact(Keep x Bound). }
assert(SiteFrame:table_heap_frame site en packet stop)by(destruct Prefix;constructor;assumption).
assert(Names2:forall key,List.In key[strlit "bal_accounts";Yag false] ->FLOOKUP(globals after)key=FLOOKUP(globals en)key).
{ intros key[<-|[<-|[]]];apply Keys;cbn;tauto. }
destruct(Yfo6 site en after bs pl rows n bo arr tx log buf ws dir floor fence msg first packet stop hp owns Seed Warm SiteFrame Frame(fun key I=>SavedKeys key(or_intror(or_intror I)))Names2(proj1 After)PacketOwned)as(Scan&Pl&Bo).
pose proof(YeoK site en msg bs packet stop Recipient SiteFrame MsgEnd)as InEn.
pose proof(table_heap_after _ _ _ _ SiteFrame)as HpStop;pose proof(table_heap_before _ _ _ _ Frame)as Before.
unfold Yn in HpStop,Before;rewrite HpStop in Before;injection Before as<-.
pose proof(YeoK en after msg bs stop stop InEn Frame ltac:(lia))as InAfter.
pose proof(Yfo7 site msg fence first packet Warm(table_heap_before _ _ _ _ SiteFrame))as SeedHead.
pose proof(Yfo8 site en msg packet stop SeedHead SiteFrame)as EntryHead.
pose proof(Yfo8 en after msg stop stop EntryHead Frame)as AfterHead.
apply(Ycc last mid Exit).
refine(Tail after last frame packet stop OriginAfter(reached_trans _ _ _ _ _ _ Root Visit)Exec Time Cur Child Named Layout Saved Link(Handles(Yfnl en bs tx msg fence first owns Group))MsgEnd Span After(conj Scan(conj Pl(conj Bo(conj ArrTx(conj InAfter AfterHead)))))_ AfterLinks).
exact(YgR mid last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Exit)Final).
Qed.
End QDC.
Module QSj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qhe Qab QcF QN Qau Qat Qae QcC.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yi.
Import QcD Qml QeF QaR.
Import ProtectedGlobal.
Import pan_commonProps.
Import list.
Import Qcb0 QJ Qab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QAm QsP Q4d QZx QaD Qas Qdw Qb3 Qby.
Lemma allocation_active(s:S)bs tx msg fence first(small owns:word 64->N->Prop):YaV s bs tx msg fence first owns -> (forall b len,small b len ->owns b len) ->YaV s bs tx msg fence first small.
Proof.
intros(h&old&fresh&warm&H&A&Cap&BT&TF&FM&MF&FH&B&T&Bl&Tr&Wr&G&ND&Bounds)Cover.
exists h,old,fresh,warm;do 13(split;[assumption|]).
split;[|split;[exact ND|intros b len R;exact(Bounds b len(Cover b len R))]].
split;[|exact(proj2 G)].
intros r I;destruct(proj1 G r I)as(R&Sep);split;[exact R|].
intros b len c k Own;exact(Sep b len c k(Cover b len Own)).
Qed.
  Theorem packet_cache_seed(start s en:S)bs pl rows n bo arr tx log buf msg fence first packet stop owns:Yow s bs pl rows n bo arr tx log buf msg fence first ->YdM start s bs arr ->YaV s bs tx msg fence first owns -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->table_heap_frame s en packet stop ->w2n packet+96<=w2n stop ->FLOOKUP(globals en)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->process_cache_exit start en bs arr tx msg fence first packet/\ Yow en bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros(world&item&Gaps&Place&Live&Journal&Group) (h&w&q&Hw&Work&W&_&Gap)Tables Cover Heap Span Key.
destruct Live as(hp&H&A&Cap&Low&Ready).
pose proof Ready as(Name& (_&Slot) &_&_&R).
destruct W as(Name0& (_&Slot0) &_&_&R0).
rewrite Name in Name0;injection Name0 as<-.
rewrite Slot in Slot0;injection Slot0 as Addr.
assert(E:item=q)by exact(Yba s hp h item q(YaQ _ _ _ R)(YaQ _ _ _ R0)Addr).
subst q.
pose proof(YicY s bs pl rows n bo arr tx log _ msg fence first _(allocation_active s bs tx msg fence first _ owns Tables Cover)Group)as Protected.
pose proof Heap as[Before After Align Bounds Bs Ts D B Keep].
unfold Yn in Before,H;rewrite Before in H;injection H as<-.
pose proof Tables as(top&_&_&_&Ptr&_&_&BT&TF&FM&MF&FH&_).
unfold Yn in Ptr;rewrite Before in Ptr;injection Ptr as<-.
destruct(placed_cache_frame s en packet stop packet bs world item Heap(N.le_refl _)Key Ready Place ltac:(lia))as(_&NewPlace).
assert(NewLive:Yay en world item).
{ exists stop;refine(conj After(conj Align(conj(proj2 Bounds)(conj Low _)))).
refine(Yjd s en packet stop world item Ready(proj1 Bounds)Key D B _).
intros b len a Reg Cell;apply Keep;pose proof(Yl7 s packet world item Low Ready b len Reg);unfold YD in Cell;lia. }
set(base:=YnU world item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
pose proof(Ycyh s en bs tx msg fence first packet stop base Protected Before After Align ltac:(lia)Bs Ts D B Keep)as More.
split.
- exists world,item,(Yai base packet stop),(w2n stop-w2n packet).
split;[exact(or_introl(or_introl(or_intror(conj eq_refl eq_refl))))|].
split;[intros b len Seg;exact(proj2(proj2(Gaps b len Seg)))|].
refine(conj(or_intror(conj eq_refl eq_refl))(conj _(conj Work(conj NewPlace(conj NewLive(conj _(conj _(Yzj en bs tx msg fence first _ More)))))))).
+lia.
+intros b len Seg;destruct(Gap b len Seg)as[L|[L _]];auto.
+intros b len Seg Late;split;[|exact(or_introl(or_intror(or_intror Seg)))].
left;exact(proj2(proj2(Yl7 s packet world item Low Ready b len(or_intror Seg)))).
- exists world,item;refine(conj Gaps(conj NewPlace(conj NewLive(conj Journal _)))).
apply Yzj.
exact(allocation_active en bs tx msg fence first base _ More(fun b len Own=>or_introl Own)).
Qed.
Import QYW.
Lemma creation_cache_frame(x y:S)bs pl rows n bo arr tx log buf msg fence first:Yj y=Yj x ->Yow x bs pl rows n bo arr tx log buf msg fence first ->Yow y bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Frame(world&item&Gaps&Place&Live&Journal&Group).
exists world,item;refine(conj Gaps(conj _(conj _(conj Journal(YhE x y bs tx msg fence first _ Frame Group))))).
- change(Ycm(Yj y)world bs);rewrite Frame;exact Place.
- exact(Ypm x y world item Live(f_equal(fun s=>(memory s,globals s))Frame) (f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame)).
Qed.
Lemma allocation_heap_frame(s x y:S)packet stop:table_heap_frame s x packet stop ->Yj y=Yj x ->table_heap_frame s y packet stop.
Proof.
intros H E;destruct H;constructor;try assumption.
all:match goal with|- ?Z=>let app:=eval pattern y in Z in lazymatch app with ?P _=>change(P(Yj y));rewrite E;assumption end end.
Qed.
End QSj.
Module Q2w.
Import QcZt QcZw Qra.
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
Import QT Qag QgH Qh6 Qcu Qaa QbQ Qap QaG QbP QaV QQ QdI QJ Qab QlZ Qfb Qsv QoQ QtD QN QbB4 Qk1 QA9.
Open Scope N_scope.
Import QkF QiM Qat.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QMz Qa4 ProtectedGlobal.
Section Start.
Variable Step:S->Prop.
Hypothesis Yigj:forall x y,Yj y=Yj x ->Step x ->Step y.
Hypothesis Yii4:forall x y,mapped x ->memaddrs y=memaddrs x ->be y=be x -> (forall k,List.In k(strlit "ws"::Ysi) ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) -> (forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Step x ->Step y.
Lemma Yii5(s t:S)ev rec ret:mapped s ->empty_word s ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev -> (forall en z r,reached(Yh guestFn_frame_start)s prologue en ->Yj en=Yj s ->evaluate(prologue,en)=(r,z) ->Yah r ->Step z) ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Step t.
Proof.
intros M Empty Ev Cur Fr Lo Gap Keep Run.
destruct(YW9 _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Site&Path&Tail&End).
assert(Men:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yao _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yao _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Cur. }
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\Step before).
{ destruct Path as[(v&B&_&S0)|(v&handler&B&Err&S0&Ch&Catch)].
- split;[rewrite(f_equal globals S0:globals before=globals z);exact(proj2(Bind _ B))|].
exact(Yigj z before S0(Keep en z _ Site Entry B Logic.I)).
- destruct(Yiv handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yj st=Yj z)by exact S0.
assert(Mst:mapped st)by(change(mapped(Yj st));rewrite Hst;exact(YI _ _ _ _ B Men)).
assert(Em:empty_word st).
{ change(empty_word(Yj st));rewrite Hst;change(YiN z(strlit "evm_empty")).
refine(Yuv _ en z _ _ _ B);change(empty_word(Yj en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez&Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(Yvn st u ev rec err rv Mst Em V Fr R Lo Gap Loc Hand)as(Keys&Words).
destruct(YNU st u ev rec rv(proj1 Mst)V R Hand)as(_&Cu&_).
split;[rewrite(f_equal globals Res:globals before=globals u);exact Cu|].
destruct(evaluate_invariants _ _ _ _ Hand)as(D&_&Byte&_).
apply(Yigj u before Res).
refine(Yii4 st u Mst D Byte _(fun a Bound=>Words a ltac:(lia)) (Yigj z st Hst(Keep en z _ Site Entry B eq_refl))).
intros k[<-|K].
+exact(YbU(strlit "ws")_(YbM(strlit "ws")5)YnY ltac:(vm_compute;reflexivity)st u _(proj1 Mst)Hand).
+apply Keys;cbn in K|-*;tauto. }
destruct Pre as(R&Prev).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&Byte&_).
destruct(YLE _ _ _ _ R Tail)as(G&W).
assert(Low:forall a,w2n a+8<=scratchStart ->memory last a=memory before a).
{ intros a Bound;destruct W as[->|(_&Safe)];[reflexivity|apply Safe].
intro E;subst a;rewrite Yq in Bound by(pose proof(w2n_lt ev);lia);lia.
}
apply(Yigj last t End).
refine(Yii4 before last _ D Byte _ Low Prev).
2:{ intros k _;now rewrite G. }
change(mapped(Yj before)).
destruct Path as[(v&B&_&S0)|(v&handler&B&Err&S0&Ch&Catch)].
- rewrite S0;exact(YI _ _ _ _ B Men).
- destruct(Yiv handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
rewrite Res;apply(YI _ _ _ _ Hand).
change(mapped(Yj handler));rewrite S0;exact(YI _ _ _ _ B Men).
Qed.
End Start.
End Q2w.
Module Q0G.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qaa Qab QN Qau Qat Qae.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yi.
Import QcD.
Import QnY Qa4 QU ProtectedGlobal QQ QZ.
Import pan_commonProps.
Import list.
Import Qcb0 QJ Qab.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qadk QH4 Qdg QaG Qai Qap Qa4 ProtectedGlobal QU QG QQ QN QT QJ Qab.
Open Scope N_scope.
Local Opaque evaluate.
Import QAm Qaw7 QcHl.
Local Definition handler_cache_keys:=map strlit["ws";"heap_ptr";"bs";"ts"].
Lemma handler_cache_keys_ok:forallb(fun k=>call_global_check k(preserves_key k 4)Yzq)handler_cache_keys=true.
Proof. vm_compute;reflexivity. Qed.
Theorem matched_cache_return(start h t:S)lower child msg rv bs arr tx fence first packet:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start Yle h ->lower<=clock h ->YH child ->YF h child ->Ya h(strlit "msg")msg ->YCo h ->evaluate(Yle,h)=(Some(panSem.Return rv),t) ->process_cache_exit start h bs arr tx msg fence first packet ->process_cache_exit start t bs arr tx msg fence first packet.
Proof.
intros M B U P At Time Fr Ev Msg Snap Run(world&item&owns&bytes&Region&MsgGap&Owned&End&Work&Place& (hp&Ptr&A&Cap&Low&Ready) &Gap&Apart&Tables).
destruct(YeFC start h t lower child msg rv handler_cache_keys handler_cache_keys_ok M B U P At Time Fr Ev Msg Snap Run)as(Keys&Words).
pose proof Tables as(top&_&_&_&H&_&_&BT&TF&FM&MF&FH&_).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
assert(Top:Yn t hp)by(unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keep:forall a,w2n a+8<=w2n hp ->a<>(msg+n2w 48)%w ->memory t a=memory h a).
{ intros a Bound;apply Words;change(w2n hp<=scratchStart)in Cap;lia. }
assert(Early:forall a,w2n a+8<=w2n bs ->memory t a=memory h a).
{ intros a Limit;apply Keep;[lia|intros ->;rewrite Yq in Limit by(pose proof(w2n_lt hp);lia);lia]. }
exists world,item,owns,bytes.
do 5(split;[assumption|]).
pose proof Ready as(_& (_&Slot) &_&Room&_).
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Limit&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
split.
- exists lo,hi;split;[exact Min|].
apply(Yr7 h t world bs lo hi(Yo item)Forest Eq Room).
intros a L R;apply Early;lia.
- split.
+exists hp;refine(conj Top(conj A(conj Cap(conj Low _)))).
refine(Yjd h t hp hp world item Ready(N.le_refl _) (Keys _(or_introl eq_refl))Dom Byte _).
intros b len a Reg Cell;pose proof(Yl7 h hp world item Low Ready b len Reg)as Fit.
unfold YD in Cell;destruct Reg as[(-> & ->)|Seg];[apply Early;lia|].
apply Keep;[lia|intros ->;rewrite Yq in Cell by(pose proof(w2n_lt hp);lia)].
specialize(MsgGap b len Seg);unfold YU in MsgGap;lia.
+split;[exact Gap|split;[exact Apart|]].
refine(Yhpo h t bs tx msg fence first owns hp hp 48 ltac:(lia)ltac:(lia)ltac:(lia)Tables Region Ptr Top A(conj(N.le_refl _)Cap)_ Dom Byte Keep).
intros k[-> | ->];apply Keys;cbn;tauto.
Qed.
End Q0G.
Module QcbK.
Import QRU QyU QEs QRx QYy QKM QZy QhA QcbE QcbF QaD Qas Qaz QUS Q0q QBU Qgk Qln Qaw QbL Qaa QcK QXH Qv7 QCX Qcu Qak Qag Qaq QGS QtS QfO Qht QsQ QJ Qch Ql4 Qig QVV Qw2 QJm Qx9 Qcb8 Qdv.
Import Qck QcJ QY7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qch Qa4 QU QxH Qaw Qb3 Qbk QaG Qah Qht QQ QaH Qdg Qgk QAi Qac Qai Qbr Ql4 QH4 Qij QMz QWK Qd8 QJ QaU Qab Qaj QQt QcG QkS QQa QtS QfO QkY QbL QfF QY QS6 QN QG Qae Qby Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSE QSj QAm.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q0T Q2w QaV QdI Q0G Qap.
Section Tail.
Variables(start:S) (lower:N) (bo arr pl rows n bs ws msg tx log buf dir:word 64) (floor:N) (fence first packet stop:word 64) (owns:word 64->N->Prop).
Local Abbreviation Done s:= (process_cache_exit start s bs arr tx msg fence first packet).
Local Abbreviation live_child_cache:= (Qx9.live_child_cache bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns start).
Lemma child_cache_same(s t:S):owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->live_child_cache s ->live_child_cache t.
Proof.
intros Owned Room Ms Eq Dom Byte((Group&Cat) &Cold&Cache).
pose proof(f_equal fst Eq:memory t=memory s)as Mem;pose proof(f_equal snd Eq:globals t=globals s)as Gl.
pose proof Group as(hp&old&fresh&warm&Ptr&Align&High&_).
assert(Fr:table_heap_frame s t hp hp).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Align|exact(conj(N.le_refl _)High)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a Bound;now rewrite Mem]. }
split.
- refine(YhJ s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ms(conj Group Cat)Owned Room Fr _ _);now rewrite Gl.
- exact(packet_cache_open start s t hp hp bs pl rows n bo arr tx log buf msg fence first packet Fr ltac:(now rewrite Gl)Cold Cache).
Qed.
Lemma live_child_older:owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->forall x y,mapped x ->memaddrs y=memaddrs x ->be y=be x -> (forall k,List.In k(strlit "ws"::Ysi) ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) -> (forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->live_child_cache x ->live_child_cache y.
Proof.
intros Owned Room x y M Dom Byte Keys Mem((Group&Cat) &Cold&Cache).
pose proof Group as(hp&old&fresh&warm&Ptr&Align&High&_).
assert(Fr:table_heap_frame x y hp hp).
{ constructor;try assumption.
- unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr.
- exact(conj(N.le_refl _)High).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a Bound;apply Mem;change(w2n hp<=scratchStart)in High;lia. }
split.
- refine(YhJ x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M(conj Group Cat)Owned Room Fr _ _);apply Keys;cbn;tauto.
- exact(packet_cache_open start x y hp hp bs pl rows n bo arr tx log buf msg fence first packet Fr(Keys _(or_introl eq_refl))Cold Cache).
Qed.
Lemma fields_same(s t:S)frame:live_child_cache s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->transfer_fields s msg tx fence frame owns ->transfer_fields t msg tx fence frame owns.
Proof.
intros(_& (world&item&_&_&_&_&Group) &_).
exact(Yihq s t bs tx msg fence first frame owns _ Group(or_introl(Ylb _ _ _ _ _ _ _ _ _ _ _))).
Qed.
Definition prepared_cache_sites(post:S) (frame:word 64):= (forall head finish out,reached prepared post driver head ->evaluate(driver,head)=(Some(panSem.Return out),finish) ->lower<=clock finish ->live_child_cache head ->Done finish).
Lemma live_child_frame(x y:S):Yj y=Yj x ->live_child_cache x ->live_child_cache y.
Proof.
intros Frame(Reg&Cold&Cache).
exact(conj(YgR x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame Reg) (conj(creation_cache_frame x y _ _ _ _ _ _ _ _ _ _ _ _ Frame Cold) (process_exit_frame start x y _ _ _ _ _ _ _ Frame Cache))).
Qed.
Theorem prepared_post_return(Post:S->Prop)input ctxt s0 k post last frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YbI start lower ->YbW bs tx log bo arr floor ->wrapper_packet_origin start lower prepared post msg packet -> (forall z,reached prepared post(Yh guestFn_modify_state_commit)z ->YbC z log) ->reached QG.entry_call start prepared post ->lower<=clock last ->YF post frame ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->live_child_cache post ->transfer_fields post msg tx fence frame owns -> (forall x y,Yj y=Yj x ->Post x ->Post y) -> (forall head finish out,reached prepared post driver head ->evaluate(driver,head)=(Some(panSem.Return out),finish) ->lower<=clock finish ->live_child_cache head ->Post finish) ->Post last.
Proof.
intros D Eq U P Seeds Geo Origin JournalAt Root Cut Active Owned Room Ev(Reg&Cold&Cache)Fields PostFrame DriveSite.
destruct(Ycd _ _ _ U P)as(U' &P').
assert(M:mapped start)by(rewrite Eq;exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D))).
pose proof(Yfnj input ctxt s0 k lower post last frame bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)D)as Step.
rewrite<-Eq in Step.
destruct(Step U' P' Root Cut Active Reg Owned Room Ev)as(launch&en&mid&rv&head&finish&out&Visit&Entry&In&InitRun&Head&Fh&Drive&T&Fend& (h&HF&Cells) &RegEn&Older&Link&Geometry&Quiet).
destruct(packet_cache_open start post launch h h bs pl rows n bo arr tx log buf msg fence first packet HF ltac:(now rewrite(proj1 Cells))Cold Cache)as(CL&PL).
assert(Initial:live_child_cache en).
{ exact(conj RegEn(conj(creation_cache_frame launch en _ _ _ _ _ _ _ _ _ _ _ _ In CL) (process_exit_frame start launch en _ _ _ _ _ _ _ In PL))). }
pose proof(reached_trans _ _ _ _ _ _ Visit Entry)as AtStart.
pose proof(reached_trans _ _ _ _ _ _ Visit Head)as AtHead.
assert(Time:lower<=clock mid).
{ pose proof(YaP _ _ _ _ AtStart)as A;rewrite Ev,InitRun in A;cbn[snd]in A;lia. }
apply(PostFrame finish last Fend).
apply(DriveSite head finish out AtHead Drive T).
destruct(classic(YkC en frame))as[Silent|ActiveStart].
- destruct Geometry as(EvEn&Fr&Empty&rec&Name&Low&Gap).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root AtStart))as Me.
pose proof(proj1 RegEn)as(hp&os&fs&ws0&Ptr&Align&High&_).
destruct(YeE4 en mid frame rec rv hp(strlit "ws"::Ysi)ltac:(vm_compute;reflexivity)ltac:(cbn;tauto)Me Empty EvEn Name Fr Low Gap Silent Ptr Align High InitRun)as(Framed&K).
destruct(packet_cache_open start en mid hp hp bs pl rows n bo arr tx log buf msg fence first packet Framed(K _(or_introl eq_refl)) (proj1(proj2 Initial)) (proj2(proj2 Initial)))as(Cm&Pm).
exact(conj(proj1(Quiet Silent))(conj(creation_cache_frame mid head _ _ _ _ _ _ _ _ _ _ _ _ Fh Cm) (process_exit_frame start mid head _ _ _ _ _ _ _ Fh Pm))).
- apply(live_child_frame mid head Fh).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root AtStart))as Me.
pose proof Geometry as(EvEn&Fr&Empty&rec&Name&Low&Gap).
refine(Yii5 live_child_cache live_child_frame(live_child_older Owned Room)en mid frame rec rv Me Empty EvEn Name Fr Low Gap _ InitRun).
intros u z r Site Same Body Finished.
pose proof(YaP _ _ _ _ Site)as Z;rewrite InitRun,Body in Z;cbn[snd]in Z.
pose proof(live_child_frame en u Same Initial)as LiveU.
assert(ActiveU:YF u frame).
{ unfold YF;rewrite(f_equal(@globals 64 _)Same:globals u=globals en);exact EvEn. }
assert(Slot:Yl u frame 112=Yl post frame 112).
{ exact(eq_trans(f_equal(fun z=>Yl z frame 112)Same)Link). }
pose proof(transfer_fields_launch start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns post launch u h frame(conj Reg(conj Cold Cache))HF(eq_trans Same In)Slot Fields)as Inputs.
pose proof(transfer_fields_move start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns u frame lower(path_mapped _ _ _ _ Me Site)ActiveU Fr LiveU Inputs)as Reads.
assert(O:wrapper_packet_origin start lower prologue u msg packet).
{ destruct Origin as(o&ls&ret0&V&E&Ex0&C&N&Hp&Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier(reached_trans _ _ _ _ _ _ AtStart Site)))))))). }
pose proof(move_writer_from_seeds start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k u lower D Eq U P(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Root AtStart)Site)O(fun z0 R=>JournalAt z0(reached_trans _ _ _ _ _ _ AtStart(reached_trans _ _ _ _ _ _ Site R)))Geo(path_mapped _ _ _ _ Me Site)Owned Room Reads)as Move.
pose proof Geo as(BL&LB&BA&AT&ArrLo).
pose proof(dispatch_cache_writer bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns input ctxt s0 k u frame lower D)as StepDispatch.
rewrite<-Eq in StepDispatch.
pose proof(StepDispatch(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Root AtStart)Site)ActiveU Fr ltac:(lia)ArrLo)as Dispatch.
refine(Yiha live_child_cache u z r lower _(path_mapped _ _ _ _ Me Site)LiveU Body Finished ltac:(lia) (conj Move(conj Dispatch _))).
+intros x y Mx(Gl&Dom&Byte&Words).
refine(live_child_older Owned Room x y Mx Dom Byte _ Words).
intros;now rewrite Gl.
+assert(Tlaunch:lower<=clock launch).
{ pose proof(YaP _ _ _ _ Visit)as A;rewrite Ev in A.
destruct(evaluate(Ycj,launch))as[rr zz]eqn:E;cbn[snd]in A;pose proof(evaluate_clock _ _ _ _ E);lia. }
assert(Evx:FLOOKUP(globals launch)(strlit "ev")=Some(ValWord frame))by(rewrite<-(f_equal(@globals 64 _)In:globals en=globals launch);exact EvEn).
assert(Curx:FLOOKUP(globals launch)(strlit "cur_cont")=Some(ValWord rec))by(rewrite<-(f_equal(@globals 64 _)In:globals en=globals launch);exact Name).
pose proof(Yiht input ctxt s0 k lower launch u r z frame rec live_child_cache D)as Emit.
rewrite<-Eq in Emit.
refine(Emit U P Seeds Tlaunch(reached_trans _ _ _ _ _ _ Root Visit)Evx Curx(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Root AtStart)Site) (eq_trans Same In)Body Finished ltac:(lia)_ _).
*intros y((Group&_) &_).
destruct Group as(hp&os&fs&ws0&Ptr&Align&High&_);exists hp;auto.
*intros x y hp top Mx Framed Keys(Registered&ColdX&CacheX).
split.
-- refine(YhJ x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp top Mx Registered Owned Room Framed _ _);apply Keys;cbn;tauto.
-- exact(packet_cache_open start x y hp top bs pl rows n bo arr tx log buf msg fence first packet Framed(Keys _(or_introl eq_refl))ColdX CacheX).
Qed.
Theorem prepared_cache_return input ctxt s0 k post last frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YbI start lower ->YbW bs tx log bo arr floor ->wrapper_packet_origin start lower prepared post msg packet -> (forall z,reached prepared post(Yh guestFn_modify_state_commit)z ->YbC z log) ->reached QG.entry_call start prepared post ->lower<=clock last ->YF post frame ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->live_child_cache post ->transfer_fields post msg tx fence frame owns ->prepared_cache_sites post frame ->Done last.
Proof.
intros D Eq U P Seeds Geo Origin JournalAt Root Cut Active Owned Room Ev Live Fields Sites.
exact(prepared_post_return(fun x=>Done x)input ctxt s0 k post last frame D Eq U P Seeds Geo Origin JournalAt Root Cut Active Owned Room Ev Live Fields(fun x y=>process_exit_frame start x y bs arr tx msg fence first packet)Sites).
Qed.
Definition prepared_data(s:S)frame(raised:bool):=live_child_cache s/\(raised=false ->transfer_fields s msg tx fence frame owns).
Local Abbreviation Scan s:=(registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\YbA s msg).
Local Abbreviation Data frame:=(depth_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns).
Local Abbreviation Covered:=(forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len).
Definition depth_cache_sites(after:S) (frame:word 64):= (forall depth,reached YaA after Ya4 depth ->Yx depth=Yx after -> ~(exists te,Yl depth msg 8=Word te/\Yl depth te 152=Word(n2w 0)) ->forall site args x body ls rt o y,YJ site(strlit "set_delegation")args ->reached Ya4 depth site x ->QJ.entry_call x(strlit "set_delegation")args body ls rt ->let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(o,y) ->Yah o ->lower<=clock y ->YF call frame ->Data frame call ->Data frame y) /\ (forall depth en,reached YaA after Ya4 depth ->Yx depth=Yx after ->reached Ya4 depth YaN en ->YF en frame ->Data frame en ->Ytl en msg bs/\ forall gate,reached YaN en YBa gate ->Data frame gate ->Yfoc gate frame msg).
Lemma depth_cache_return input ctxt s0 k(after depth finish:S)frame raised v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->reached QG.entry_call start YaA after ->wrapper_packet_origin start lower YaA after msg packet ->Covered ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n bs+80<=w2n arr+128 ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->opened_child_layout after frame ->YF after frame ->mapped depth ->reached YaA after Ya4 depth ->Yx depth=Yx after ->evaluate(Ya4,depth)=(YdZ raised v,finish) ->lower<=clock finish ->live_child_cache depth ->transfer_fields depth msg tx fence frame owns ->owns fence(w2n first-w2n fence) ->Scan depth -> (forall en,reached Ya4 depth YaN en ->YgY en(frame+n2w 112)%w) ->depth_cache_sites after frame ->prepared_data finish frame raised.
Proof.
intros Decls Begin Root Origin Cover Early TxEnd U Pa BA AF AB BT Layout Active M At Eq Body Time L F Region Scan0 Order(Auth&Plain).
pose proof(proj1 Layout)as Rec.
assert(Ev:YF depth frame)by(unfold YF;rewrite(f_equal snd Eq:globals depth=globals after);exact Active).
assert(Dom:memaddrs depth(frame+n2w 112)%w)by(apply(Ycr depth frame _ M Rec);[lia|reflexivity]).
assert(Cells:Yer frame)by(apply YlU;rewrite<-(proj2 M);apply(Ycr depth frame _ M Rec);[lia|reflexivity|lia|reflexivity]).
assert(Flow:Yah(YdZ raised v))by(destruct raised;reflexivity).
enough(End:Data frame finish).
{ destruct(depth_data_live start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns finish End)as(G&Fields);exact(conj G(fun _=>Fields)). }
refine(depth_data_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns depth finish _ M Ev Rec Cells(conj Scan0(conj(proj2 L)F))Region Body Flow Time _).
intros site f args x body ls rt o y K Here Visit Enter call Eval Good Cut Data0.
assert(Cur:YF call frame).
{ unfold YF;change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord frame)).
rewrite(proj2(Yaf _ _(proj1 active_writer_table)Ya4 depth site x(proj1 M)depth_keeps_active Visit));exact Ev. }
unfold YFB in K;apply orb_true_iff in K as[K|K];apply bool_decide_spec in K;subst f.
- refine(Auth depth At Eq _ site args x body ls rt o y Here Visit Enter Eval Good Cut Cur Data0).
intros(te&Env&Zero).
pose proof(Yd2Q depth x frame msg te site(proj1 M)Ev Dom(proj1(proj2 F))Env Zero Visit)as Bad.
destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Bad.
- pose proof(path_mapped _ _ _ _ M Visit)as Mx.
assert(Fn:FLOOKUP Yi(strlit "prepare_dispatch")=Some([],(YaN,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&Args&Look&Tick).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
pose proof(Ybz Ya4 depth site x _ args YaN ls rt Visit Here Enter)as Entry.
destruct(Plain depth call At Eq Entry Cur Data0)as(Recipient&Warm).
refine(phased_dispatch_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop owns frame owns call y o(path_mapped _ _ _ _ M Entry)Cur Rec Cells Data0 Region Eval Good Cut Warm _).
intros R leaf name xs u p loc sh r z Phase Writer NotCopy H V E sub Run Valid Bound Ac Init.
assert(Inc:forall b len,owns b len ->R b len).
{ intros b len O;destruct Phase as[(-> &_)|(k0&t0&m0& -> &_)];[exact O|now left]. }
pose proof(Inc _ _ Region)as RegionR.
assert(CoverR:forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->R b len)by(intros b len O;exact(Inc b len(Cover b len O))).
pose proof(path_mapped _ _ _ _ M Entry)as Mc.
destruct(decide(name=strlit "warm_address"))as[->|NotWarm].
{ exact(warm_phase_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns call u z leaf xs p loc sh r lower Mc Rec Phase CoverR Writer H V E Run Valid Bound Ac Init Cur). }
destruct(decide(name=strlit "compute_jumpdests"))as[->|Other].
+exact(dispatch_bitmap start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns call u z leaf xs p loc sh r(path_mapped _ _ _ _ M Entry) (Order call Entry)RegionR V H E Run Valid Init).
+pose proof(reached_trans _ _ _ _ _ _ Entry V)as Leaf.
pose proof(Ybz Ya4 depth leaf u name xs p loc sh Leaf H E)as Sub.
refine(account_data_calls start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns input ctxt s0 k u z leaf name xs p loc sh r Decls Begin(path_mapped _ _ _ _ M Leaf)Writer NotCopy Other H E Run Valid Bound(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At Sub))Rec RegionR Init(storage_data_sites start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns input ctxt s0 k lower YaA after p sub Decls Begin Origin(reached_trans _ _ _ _ _ _ At Sub) (path_mapped _ _ _ _ M Sub)Rec CoverR Early TxEnd(conj _ _))).
*intros d res last Inside Exec Flow0 Budget Start.
pose proof(Ybz YaN call leaf u name xs p loc sh V H E)as FromCall.
exact(witness_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns input ctxt s0 k lower after depth call d last res Decls Begin U Pa Origin Root Layout At Eq Entry(reached_trans _ _ _ _ _ _ FromCall Inside)CoverR BA AF AB BT Exec Flow0 Budget Start).
*intros tab argv a fn setloc out result last Inside Here0 Enter0 entry0 Eval0 Flow0 Budget Seed0.
destruct Here0 as[_<-].
pose proof(reached_trans _ _ _ _ _ _ Sub Inside)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as MapA.
destruct tab.
-- exact(address_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns a last block_reads fn setloc out result CoverR Rec MapA(or_intror eq_refl) (read_phase_query bo arr pl rows n bs msg tx log buf floor fence first packet stop R frame owns call u a leaf name xs p loc sh block_reads Mc Cur Rec(proj1(proj2(proj2(proj2 Data0))))Recipient Phase CoverR Writer Other H V E Inside(or_intror eq_refl))Enter0 Eval0 Flow0 Seed0).
-- exact(address_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns a last QhA.Yt1 fn setloc out result CoverR Rec MapA(or_introl eq_refl) (read_phase_query bo arr pl rows n bs msg tx log buf floor fence first packet stop R frame owns call u a leaf name xs p loc sh QhA.Yt1 Mc Cur Rec(proj1(proj2(proj2(proj2 Data0))))Recipient Phase CoverR Writer Other H V E Inside(or_introl eq_refl))Enter0 Eval0 Flow0 Seed0).
-- assert(Map0:mapped start)by(rewrite Begin;exact(conj(evaluate_decls_functions _ guestAst s0 Decls)(YQ guestAst _ s0 Decls))).
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Visit0.
rewrite Begin in Origin.
exact(code_mark_data start bo arr pl rows n bs ws msg tx log buf dir floor fence first packet stop R frame owns a last fn setloc out result CoverR Rec Map0(reached_trans _ _ _ _ _ _ Root Visit0) (wrapper_path_key input ctxt s0 k lower YaA after msg packet _ a Decls Origin Visit0)Enter0 Eval0 Flow0 Seed0).
-- exfalso;apply NotWarm;exact(Yfot u a name xs p loc sh(proj1(path_mapped _ _ _ _ M Leaf))Writer E Inside).
Qed.
Definition child_cache_sites(after last:S) (frame:word 64):=depth_cache_sites after frame/\ (forall post,reached YaA after prepared post ->evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->YF post frame ->live_child_cache post ->prepared_cache_sites post frame) /\ (forall handler done,reached YaA after Yle handler ->evaluate(Yle,handler)=(Some(panSem.Return(ValWord frame)),done) ->lower<=clock done ->Ya handler(strlit "msg")msg ->YF handler frame ->Yfnr after handler msg ->~YCo handler -> ~(exists te,Yl after msg 8=Word te/\Yl after te 152=Word(n2w 0)) ->live_child_cache handler ->forall depth finish v,reached YaA after Ya4 depth ->Yx depth=Yx after ->mapped depth ->YF depth frame ->YH frame ->Yer frame ->Data frame depth ->evaluate(Ya4,depth)=(YdZ true v,finish) ->lower<=clock finish ->Yj handler=Yj finish -> (forall en,reached Ya4 depth YaN en ->YgY en(frame+n2w 112)%w) ->Done done).
Theorem child_cache_return input ctxt s0 k(after last:S)frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YbI start lower ->YbW bs tx log bo arr floor ->wrapper_packet_origin start lower YaA after msg packet -> (forall z,reached YaA after(Yh guestFn_modify_state_commit)z ->YbC z log) ->reached QG.entry_call start YaA after ->opened_child_layout after frame ->Yl after frame 112=Word msg ->mapped after ->Ya after(strlit "msg")msg ->YF after frame ->evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last ->owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->live_child_cache after ->transfer_fields after msg tx fence frame owns ->owns fence(w2n first-w2n fence) ->Scan after ->Covered ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->child_cache_sites after last frame ->Done last.
Proof.
intros D Init U P Seeds Geo Origin JournalAt Root Layout0 Link Ma Named Active Run Cut Owned Room Initial Fields Region ScanInit Cover Early AB BT(DepthSite&PreparedSites&HandlerSite).
pose proof(proj1 Layout0)as Rec.
assert(Prepared:forall post,reached YaA after prepared post ->evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->YF post frame ->live_child_cache post ->transfer_fields post msg tx fence frame owns ->Done last).
{ intros post To Ev Ac Live Inputs.
assert(O:wrapper_packet_origin start lower prepared post msg packet).
{ destruct Origin as(o&ls&ret0&V&E&Ex0&C&N&Hp&Earlier).
exists o,ls,ret0;exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier To))))))). }
exact(prepared_cache_return input ctxt s0 k post last frame D Init U P Seeds Geo O(fun z R=>JournalAt z(reached_trans _ _ _ _ _ _ To R)) (reached_trans _ _ _ _ _ _ Root To)Cut Ac Owned Room Ev Live Inputs(PreparedSites post To Ev Ac Live)). }
destruct(Yfns after last(ValWord frame)msg(proj1 Ma)Named Run)as[Skip|(raised&depth&finish&v&Prep&To&Eq&Body&Result)].
- destruct Skip as(post&At&Same&Normal).
apply(Prepared post At Normal).
+unfold YF;rewrite(f_equal snd Same:globals post=globals after);exact Active.
+exact(child_cache_same after post Owned Room Ma Same(YbH _ _ _ _ At) (Qbk.reached_byte_order _ _ _ _ At)Initial).
+exact(fields_same after post frame Initial Same(YbH _ _ _ _ At) (Qbk.reached_byte_order _ _ _ _ At)Fields).
- pose proof(reached_trans _ _ _ _ _ _ Prep To)as Depth.
pose proof(path_mapped _ _ _ _ Ma Depth)as Md.
pose proof(YbH _ _ _ _ Depth)as Dom;pose proof(Qbk.reached_byte_order _ _ _ _ Depth)as Byte.
pose proof(YaP _ _ _ _ Depth)as T;rewrite Run,Body in T;cbn[snd]in T.
assert(Order:forall en,reached Ya4 depth YaN en ->YgY en(frame+n2w 112)%w).
{ intros en Hit.
destruct(Ycd _ _ _ U P)as(Up&Pp).
assert(M0:mapped start)by(rewrite Init;exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D))).
refine(YvO start after depth en lower frame _ M0 _ Up Pp(reached_trans _ _ _ _ _ _ Root Prep)_ Layout0 To Eq Hit _).
- rewrite Init;exact(Qaw.Yaa _ _ _ D).
- pose proof(evaluate_clock _ _ _ _ Run);lia.
- destruct Rec as(_&High&_);change(w2n frame+280<=2965299200)in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(BA:w2n bs+80<=w2n arr+128)by(unfold YbW in Geo;lia).
pose proof(depth_cache_return input ctxt s0 k after depth finish frame raised v D Init Root Origin Cover Early(proj1(proj2(proj2(proj2 Geo))))U P BA(proj2(proj2(proj2(proj2 Geo))))AB BT Layout0 Active Md Depth Eq Body ltac:(lia) (child_cache_same after depth Owned Room Ma Eq Dom Byte Initial) (fields_same after depth frame Initial Eq Dom Byte Fields)Region(Yz2 after depth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ma(f_equal fst Eq)(f_equal snd Eq)Dom Byte Region ScanInit)Order DepthSite)as(Gf&Ff).
assert(Live:YF finish frame).
{ unfold YF;rewrite(YbU _ _(@Yoh _ _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)Body).
rewrite(f_equal snd Eq:globals depth=globals after);exact Active. }
destruct raised.
+destruct Result as(handler&done&Entry&Same&Handler&End&Msg&SavedBank&Snap).
pose proof(YaP _ _ _ _ Entry)as A;rewrite Run,Handler in A;cbn[snd]in A.
apply(process_exit_frame start done last bs arr tx msg fence first packet End).
assert(N:Ya handler(strlit "msg")msg)by(unfold Ya;rewrite Msg;exact Named).
assert(L:YF handler frame)by(unfold YF;rewrite(f_equal(@globals _ _)Same:globals handler=globals finish);exact Live).
pose proof(live_child_frame finish handler Same Gf)as Current.
destruct(classic(YCo handler))as[Yes|No].
*destruct(Ycd _ _ _ U P)as(Up&Sp).
assert(M:mapped start)by(rewrite Init;exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D))).
refine(matched_cache_return start handler done lower frame msg _ bs arr tx fence first packet M _ Up Sp(reached_trans _ _ _ _ _ _ Root Entry)_ Rec L N Yes Handler(proj2(proj2 Current))).
-- rewrite Init;exact(Yaa _ _ _ D).
-- pose proof(evaluate_clock _ _ _ _ Handler);lia.
*assert(Auth:~(exists te,Yl after msg 8=Word te/\Yl after te 152=Word(n2w 0))).
{ intros(te&Env&Zero);apply No,Snap.
pose proof(f_equal fst Eq:memory depth=memory after)as Mem.
pose proof(f_equal snd Eq:globals depth=globals after)as Gl.
assert(Cells:Yer frame)by(apply YlU;rewrite<-(proj2 Md);apply(Ycr depth frame _ Md Rec);[lia|reflexivity|lia|reflexivity]).
pose proof(proj1(proj1 Initial))as(h&os&fs&ws0&Ptr&Al&Max&_&_&_&Fit&EndHeap&_).
change(w2n h<=scratchStart)in Max.
rewrite<-Gl;refine(Yd8I depth finish frame msg te _ Md _ Rec Cells _ ltac:(lia)_ _ Body _); [rewrite Gl;exact Active|unfold Yl;now rewrite Mem|unfold Yl;now rewrite Mem|unfold Yl;now rewrite Mem|reflexivity]. }
refine(HandlerSite handler done Entry Handler ltac:(lia)N L SavedBank No Auth Current depth finish v Depth Eq Md _ Rec _ _ Body ltac:(lia)Same Order).
-- unfold YF;rewrite(f_equal snd Eq:globals depth=globals after);exact Active.
-- apply YlU;rewrite<-(proj2 Md);apply(Ycr depth frame _ Md Rec);[lia|reflexivity|lia|reflexivity].
-- exact(conj(Yz2 after depth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ma(f_equal fst Eq)(f_equal snd Eq)Dom Byte Region ScanInit) (conj(proj2(child_cache_same after depth Owned Room Ma Eq Dom Byte Initial)) (fields_same after depth frame Initial Eq Dom Byte Fields))).
+destruct Result as(post&At&Same&Normal).
apply(Prepared post At Normal).
*unfold YF;rewrite(f_equal snd Same:globals post=globals finish);exact Live.
*destruct(evaluate_invariants _ _ _ _ Body)as(Df&_&Bf&_).
apply(child_cache_same finish post Owned Room(YI _ _ _ _ Body Md)Same);[rewrite Df,Dom;exact(YbH _ _ _ _ At)|rewrite Bf,Byte;exact(Qbk.reached_byte_order _ _ _ _ At)|exact Gf].
*destruct(evaluate_invariants _ _ _ _ Body)as(Df&_&Bf&_).
refine(fields_same finish post frame Gf Same _ _(Ff eq_refl)).
-- rewrite Df,Dom;exact(YbH _ _ _ _ At).
-- rewrite Bf,Byte;exact(Qbk.reached_byte_order _ _ _ _ At).
Qed.
End Tail.
End QcbK.
Module QcbL.
Import Qac.
Import panProps.
Import panLang.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QaF QaV QQ Qbc Qb4 QJ Qab Q4y QcG QN Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QeJ QcK QcPo Qh4.
Import asm.
Import extra.
  Definition Yii6(n:N):funname*list(exp 64):=match n with|49=>(strlit "op_balance",[]) |59=>(strlit "op_extcodesize",[]) |60=>(strlit "op_extcodecopy",[]) |63=>(strlit "op_extcodehash",[]) |71=>(strlit "op_selfbalance",[]) |84=>(strlit "op_sload",[]) |85=>(strlit "op_sstore",[]) |93=>(strlit "op_tstore",[]) |240=>(strlit "op_create",[]) |241=>(strlit "op_call",[]) |242=>(strlit "op_callcode",[]) |244=>(strlit "op_delegatecall",[]) |245=>(strlit "op_create2",[]) |250=>(strlit "op_staticcall",[]) |255=>(strlit "op_selfdestruct",[]) |_=>(strlit "op_log",[Op asm.Sub[Var Local(strlit "op");panLang.Const(n2w 160)]])end.
Definition Yii7(n:N):option(funname*list(exp 64)):=match Ygr(n2w n)dispatcher with|Some(_,Some(Seq(panLang.Call(Some(None,None))f args)(panLang.Return _)))=>Some(f,args) |_=>None end.
Example writer_routes:map Yii7 Yf2=map(fun n=>Some(Yii6 n))Yf2.
Proof. vm_compute;reflexivity. Qed.
Lemma Yii8 n:List.In n Yf2 ->Yii7 n=Some(Yii6 n).
Proof.
generalize writer_routes;generalize Yf2 as xs.
induction xs as[|a xs IH];[contradiction|].
cbn[map];intros Eq[<-|In];injection Eq as Head Tail;[exact Head|exact(IH Tail In)].
Qed.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let L:=fun s:state 64 F=> (YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s) /\Ycs s.
Definition Y0t(s:state 64 F)(byte:word 8)lower:=let entry:=Ya2 s(w2w byte)in let '(f,args):=Yii6(w2n byte)in forall ls rt r z,QJ.entry_call entry f args(Ypj f)ls rt ->let call:=set_locals ls(dec_clock entry)in reached Yz s(Ypj f)call ->evaluate(Ypj f,call)=(r,z) ->Yah r ->lower<=clock z ->L call ->L z.
Lemma handler_leaf s byte lower:mapped s ->List.In(w2n byte)Yf2 ->Y0t s byte lower ->YiGm bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s byte lower.
Proof.
intros M In Body;unfold YiGm;cbv zeta;set(entry:=Ya2 s(w2w byte));intros steps dest fn args ret Route At res z E Flow Cut Live.
pose proof(Yii8 _ In)as W.
unfold Yii7 in W;change(n2w(w2n byte):word 64)with(w2w byte:word 64)in W.
rewrite Route in W;destruct dest as[[[d|][h|]]|];try discriminate W.
injection W as W;unfold Y0t in Body;rewrite<-W in Body;fold entry in Body.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look in E;[|injection E as<- <-;contradiction].
destruct(clock entry=?0)eqn:Tick in E;[injection E as<- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Enter:QJ.entry_call entry fn args b ls rt)by(exists vs;auto).
pose proof(YF6 _ _ _ _ _ _(proj1(path_mapped _ _ _ _ M At))Enter)as Name;subst b.
set(call:=set_locals ls(dec_clock entry)).
assert(Here:reached Yz s(Ypj fn)call)by(exact(Ybz _ _ _ _ _ _ _ _ _ At(conj eq_refl eq_refl)Enter)).
assert(Start:L call)by(exact(YiGn bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns entry call eq_refl Live)).
fold call in E;destruct(evaluate(Ypj fn,call))as[[out|]u]eqn:B in E;[destruct out as[| | | |v|tag exn|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;[injection E as<- <-;contradiction|injection E as<- <-].
eapply(YiGn bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns u);[reflexivity|exact(Body ls rt _ u Enter Here B I Cut Start)].
- injection E as<- <-.
eapply(YiGn bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns u);[reflexivity|exact(Body ls rt _ u Enter Here B Flow Cut Start)].
Qed.
End Driver.
End QcbL.
Module QcbM.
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
Import Qlu Qe5 Qas Qab.
Open Scope N_scope.
Import QsP QAm Qat.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcVg QiM Qfb QeK.
Lemma ordinary_pin_return(start a b:S)bs pl rows n bo arr tx log buf msg fence first packet:YiVE a b bs pl rows n bo arr tx log buf msg fence first ->Yfz a b bs tx msg fence first ->Yow a bs pl rows n bo arr tx log buf msg fence first ->process_cache_exit start a bs arr tx msg fence first packet ->Yow b bs pl rows n bo arr tx log buf msg fence first/\ process_cache_exit start b bs arr tx msg fence first packet.
Proof.
intros(ws&kb&X&Bundle&Keep)Pass(world&item&Loc&_&Live&Journal&Group) (u&q&owns&bytes&Fence&Gap&Owned&Size&Work&_&L&Clear&Other&Tables).
destruct(YXz bs pl rows n bo arr tx log buf msg fence first ws kb X a Bundle)as(stamp&Pin).
pose proof(proj2(YiQv bs pl rows n bo arr tx log buf msg fence first ws kb X stamp a Pin))as At.
destruct(YiQv bs pl rows n bo arr tx log buf msg fence first ws kb X stamp b(Keep stamp Pin))as((_&next&addr&rows0& (Place&Prefix) &_) &New).
destruct(live_cache_unique a u q world item L Live)as(-> & ->).
destruct(live_cache_unique a ws(fst stamp)u q At L)as(-> & ->).
destruct(Pass _ Group)as(more&T&Incl).
split.
- exists ws,(fst stamp);exact(conj Loc(conj Place(conj New(conj Journal(YeA b bs tx msg fence first _ _ T Incl))))).
- destruct(Pass _ Tables)as(wide&R&Sub).
exists ws,(fst stamp),owns,bytes.
exact(conj Fence(conj Gap(conj Owned(conj Size(conj Work(conj Place(conj New(conj Clear(conj Other(YeA b bs tx msg fence first _ _ R Sub)))))))))).
Qed.
End QcbM.
Module QcbN.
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
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qdl QZ QcNY QcNV QcMH Qaw Qb1 Qko Qan QaF Qap QbD Qah Qzs Qf8 QbFL QbFM QcB QrE Qql QQ Qac Qai QJ Qab Qaj Q8j QcOt QY QN Qc5 QG QdB Qkg Qa0 Qar QBv Qkq Q0f QcOw QpF.
Open Scope N_scope.
Local Opaque guestAst Yi.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Import Qrb QcNV Q0f QcNU QdB Qkg Qa0 QwB QbD QaG QcNY Qc5 QcNQ QSI QcNZ QcNa QcMx Qkq QcNS QcNP Q8V Qru QcOb QcNF QcLm QcLl QcLv QcN6 Q75 QcN2 Q7K Q8U Q4t QcMD QcN5 QcMu.
  Lemma Yii9 input ctxt s0 k lower(a u:RunState)ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YaE a ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yad a ev ->YZ a ->Yd5 a bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first a ev ->Yl a ev 168=Yl a msg 152 ->YjZ a msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yb7 a tx -> (forall spec,List.In spec tx_rows ->Ygp a tx spec) ->forall d e,reached Yz a(YfB d)e ->Yj e=Yj a ->YKs d e ev rec.
Proof.
intros D start U P Site Body Low Ex Fr Gap Pb Arena Ix Target Link Init Journal Fields Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
intros d e Handler Ea.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yaa _ _ _ D);reflexivity. }
pose proof(YG8 start a Yz M Base ltac:(vm_compute;reflexivity)Site)as Scratch.
pose proof(proj1 Ix)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YQH input ctxt s0 k a D Site)as(block&B&Floor).
rewrite Bs in B;injection B as<-.
pose proof(YfT input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(reached_trans _ _ _ _ _ _ Site Handler)as Root.
assert(ScratchE:Yb5 e YcZ YcY YG).
{ unfold Yb5;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yx HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
pose proof(Yd0 a e bs pl rows n bo arr tx log builder msg fence first(f_equal Yx Ea)(f_equal memaddrs Ea)(f_equal be Ea) (conj(proj1 Ix)(conj(proj2(proj2 Ix))(conj Fields Links))))as Ie.
pose proof(YiAe input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE(conj I(conj(conj(Yfg a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (Yfh bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))) (proj1(proj2(proj2 Ie))) (proj2(proj2(proj2 Ie))))as G.
destruct(YiAY input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low(path_mapped _ _ _ _ M Root)Fr Gap Floor Order ScratchE(conj I(conj(conj(Yfg a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (Yfh bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H)))))Journal G)as(Prefix&Sender).
assert(Le:Yl e ev 168=Yl e msg 152).
{ change(Yl(Yj e)ev 168=Yl(Yj e)msg 152);rewrite Ea;exact Link. }
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Ready:forall en,reached(YfB d)e Yby en ->forall w,reached Yby en Ygg w ->YiAS a w ev).
{ intros en AtG w Rw.
destruct(Sender en AtG)as(Src&Warm&Transport&ca&Arg&Owned).
destruct(YiAX input ctxt s0 k lower a u en w ev bs tx msg fence first D U P Site(reached_trans _ _ _ _ _ _ Handler AtG)Body Low(path_mapped _ _ _ _ Me AtG) (Warm Le)Rw)as(_&Make).
exact(Make ca Arg Owned(Transport(Y9a a e msg Ea Init))). }
assert(Both:forall h,reached(YfB d)e YcK h ->tail_active h ->forall w last v,reached YcK h YhP w ->evaluate(YhP,w)=(Some(Exception(strlit "EvmErr")v),last) ->Yi5D w).
{ intros h V(child&r&Stack)w last ex Sc Fault.
destruct(Yi9N d e h(proj1 Me)V)as(en&AtG&Hit).
assert(Warm:forall b s,reached Yby en Ygg b ->evaluate(YsG,b)=(None,s) ->YiAE a s).
{ intros b s R RunW;exact(YiAT a b s ev(path_mapped _ _ _ _ Me(reached_trans _ _ _ _ _ _ AtG R)) (Ready en AtG b R)RunW). }
destruct(YiAg input ctxt s0 k lower a u en h YcK D U P Site(reached_trans _ _ _ _ _ _ Handler AtG)Body Low(path_mapped _ _ _ _ Me AtG)Hit(or_intror eq_refl)Warm)as(actual&Contract).
pose proof Contract as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Active&_).
pose proof(proj1(proj1 Stack))as Ev;unfold YF in Active,Ev;rewrite Active in Ev;injection Ev as<-.
exact(YiAh input ctxt s0 k lower a u h w last actual r ex D U P Site(reached_trans _ _ _ _ _ _ Handler V)Body Low Contract Stack Sc Fault).
}
assert(Commits:forall en branch t,reached(YfB d)e Yby en ->reached Yby en branch t ->(branch=gc_col \/branch=YcK) ->YiAC t).
{ intros en branch t V R Arms.
refine(YiAJ input ctxt s0 k lower a u en t branch D U P Site(reached_trans _ _ _ _ _ _ Handler V)Body Low(path_mapped _ _ _ _ Me V)R Arms _).
intros w s Hit RunW.
exact(YiAT a w s ev(path_mapped _ _ _ _ Me(reached_trans _ _ _ _ _ _ V Hit)) (Ready en V w Hit)RunW). }
assert(Forget:forall en,YJh a en ev bs tx msg fence first ->Y0n en ev bs tx msg fence first).
{ intros en(p&rs&n0&b&ar&lg&bu&sp&F&A&E&L&R&S&O&N&H&B0&W&_).
exists p,rs,n0,b,ar,lg,bu,sp;repeat first[assumption|split]. }
assert(Reads:forall en w,reached(YfB d)e Yby en ->reached Yby en Ygg w ->Yi5Y w ev/\Yi5b w ev).
{ intros en w AtG Rw.
destruct(Sender en AtG)as(SourceEntry0&Warm&Transport&ca&Arg&Owned).
destruct(Yi97 input ctxt s0 k lower a u en w ev bs tx msg fence first D U P Site(reached_trans _ _ _ _ _ _ Handler AtG)Body Low(path_mapped _ _ _ _ Me AtG) (Forget en(Warm Le))Rw)as(Row&Make).
exact(conj Row(Make ca Arg Owned(Transport(Y9a a e msg Ea Init)))). }
assert(Nonce:forall en t branch,reached(YfB d)e Yby en ->reached Yby en branch t -> (branch=gc_col \/branch=YcK) ->Yi9T t).
{ intros en t branch AtG AtB Arms.
pose proof(path_mapped _ _ _ _ Me AtG)as Men.
refine(Yi9b input ctxt s0 k lower a u en t branch D U P Site(reached_trans _ _ _ _ _ _ Handler AtG)Body Low Men AtB Arms _).
intros w s Rw RunW;exact(Yi9c w s ev(path_mapped _ _ _ _ Men Rw) (proj2(Reads en w AtG Rw))RunW). }
assert(Inputs:inputs92 d e ev rec).
{
split.
- intros en AtG.
pose proof(path_mapped _ _ _ _ Me AtG)as Men.
split;[exact(sender_runtime en Men(proj1(Sender en AtG)))|split].
{ intros t Hit;exact(nonce_read t true(path_mapped _ _ _ _ Men Hit) (Nonce en t gc_col AtG Hit(or_introl eq_refl))(YiAD t true(path_mapped _ _ _ _ Men Hit) (Commits en _ _ AtG Hit(or_introl eq_refl)))). }
intros w Rw.
pose proof(reached_trans _ _ _ _ _ _ Handler AtG)as RG.
destruct(Reads en w AtG Rw)as(Row&Seed).
pose proof(path_mapped _ _ _ _ Men Rw)as Mw.
split;[exact Row|split;[exact(Yi5f w ev Mw Seed)|]].
exact(Yi6D input ctxt s0 k lower a u w ev D U P Site(reached_trans _ _ _ _ _ _ RG Rw)Body Low Mw Seed).
- intros h AtH;split.
{ destruct(Yi9N d e h(proj1 Me)AtH)as(en&AtG&Hit).
exact(nonce_read h false(path_mapped _ _ _ _ Me AtH) (Nonce en h YcK AtG Hit(or_intror eq_refl))(YiAD h false(path_mapped _ _ _ _ Me AtH) (Commits en _ _ AtG Hit(or_intror eq_refl)))). }
intros w last ex ActiveTail R Iw Fault.
exact(Yi5I input ctxt s0 k lower a u w last e ev rec ex D U P Site(reached_trans _ _ _ _ _ _ Handler(reached_trans _ _ _ _ _ _ AtH R))Body Low Fr Gap(Both h AtH ActiveTail w last ex R Fault)Iw Fault). }
split;[exact Inputs|split].
- intros h AtH w last ex Act Sc Fault;exact(Both h AtH Act w last ex Sc Fault).
- exact(YiDU input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low Me Fr Gap Floor Order ScratchE(conj I(conj(conj(Yfg a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (Yfh bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H)))))).
Qed.
End QcbN.
Module QcbO.
Import Qf8 Qvc.
Import SourceSemantics Parameters.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qdl Qas QZ QT Qko QaF QbD Qah QQ Qbu Qac Qai QJ Qab QcW6 QcW7 QcOi QcWA Qru QcOx QlZ QY QN Qkc QG QpF Qar.
Open Scope N_scope.
Import QkF Qat.
Import QcbN Qb2 QjU Qco QkB QaR Qcp Qb4 Qb1 Qap QaV QwB Qkq Q0f QfZ QU.
Local Opaque evaluate guestAst Yi.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
  Lemma YiiA input ctxt s0 k lower(a u e t:RunState)d r owns fl aa ak ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YaE a ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yad a ev ->YZ a ->Yd5 a bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first a ev ->Y7 a bs tx msg fence first owns ->Yav a ->YfF a fl ev aa ak ->Ybi a ev msg ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->reached Yz a(YfB d)e ->Yj e=Yj a ->evaluate(YfB d,e)=(r,t) ->Yah r ->YKs d e ev rec/\ (forall en,reached(YfB d)e Yby en ->YJh a en ev bs tx msg fence first/\ exists ca,Ya en(strlit "contract_address")ca/\Yci en bs tx msg fence first ca/\YjZ en msg 152) /\ (Ycs t \/ (exists w last,reached Yz a YhP w/\evaluate(YhP,w)=(None,last) /\Yj t=Yj last)).
Proof.
intros D start U P Site Body Low Ex Fr Gap Pb Arena Ix Target R Tables Rows Child Journal At Eq Run Flow.
pose proof(proj1 Ix)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Tables bs tx Bs Ts)as(Fields&TxRows&_).
assert(Link:Yl a ev 168=Yl a msg 152).
{ rewrite !Ybx;exact(f_equal panSem.Word(proj1 Child)). }
assert(Init:YjZ a msg 152).
{ intros h0 P0.
destruct(YyC a bs tx h0 msg fence first owns ev fl aa ak R P0 Rows(proj1 Child)(proj2 Child))as(A&_&_&_&Ra&_).
exists aa;split;[rewrite A,(proj1 Child);apply Ybx|exact Ra]. }
pose proof(Yii9 input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Ex Fr Gap Pb Arena Ix Target Link Init Journal Fields TxRows d e At Eq)as Ctx.
pose proof(proj2(YiEV input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Ex Fr Gap Pb Arena Ix Target Link Init Journal Fields TxRows d e At Eq))as Sender.
refine(conj Ctx(conj Sender _)).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site At))as Me.
destruct(YiDz input ctxt s0 k lower a u e t d ev rec r D U P Site At Body Low Me Fr Gap Ctx Run Flow)as[(((St&_) &_) &_)|(_&_&h&z&w&last&Visit&_&_&_&Sc&_&Call&Exit)].
- left;destruct(Yft t ev rec St)as(sp&_&L&H).
exists ev,rec;exact(conj Fr(conj(N.le_trans _ _ _ L H)(conj Gap(proj1 St)))).
- right;exists w,last;exact(conj(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Sc))(conj Call Exit)).
Qed.
End QcbO.
Module QcbP.
Import Qra.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qfa Qbf Qxd Qas QBV Qgu QT QpT QU Q2L Qap QaO QaK Qcf Q7k QaE QV1 QCM Qbo QpI QbOP Qj7 Qs4 QAB QQ QvE Qka Qac Q3r Qaq QbK Qaj Q1j QcRU QcRW Q68 Qfb Qsv QoQ Qmx Qfz QN SiteTracker QMy Qak QaA.
Open Scope N_scope.
Import QkF QiM Qat Qy3 QcaU QtD.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Section LocalWrite.
Context(a e o:S) (ev rec bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Context(Reg:S->Prop).
Hypothesis Older:forall x y,mapped x ->memaddrs y=memaddrs x ->be y=be x -> (forall k,List.In k Yjt ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) -> (forall p,w2n p+8<=scratchStart ->memory y p=memory x p) ->Reg x ->Reg y.
Local Abbreviation Current:=(Yrg cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X).
Let FullState:=fun x=>Current x/\Yigo Reg x.
Lemma YiiB(x:S):FullState x ->Current x/\Reg x.
Proof.
intros(L&y&M& (G&D&B&Low) &R).
exact(conj L(Older y x M D B ltac:(intros;now rewrite G)Low R)).
Qed.
Lemma YiiC(x z:S):YH ev ->w2n rec+104<=w2n ev ->globals z=globals x ->memaddrs z=memaddrs x ->be z=be x -> (forall q,(forall i,List.In i(184::Ykg) ->q<>(ev+n2w i)%w) ->memory z q=memory x q) ->FullState x ->qbb o ev rec z ->FullState z.
Proof.
intros Fr Gap G D B Keep(L&Del)Iz.
split;[exact(YiS2 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X Before After x z Fr Gap G D B Keep L Iz)|].
refine(Yigr Reg x z(conj G(conj D(conj B _)))Del).
intros q H;apply Keep;intros i I;apply Yrv;[exact Fr|cbn[Ykg List.In]in I;intuition lia|lia].
Qed.
Lemma YiiD(x z:S):YH ev ->w2n rec+104<=w2n ev ->Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->FullState x ->FullState z.
Proof.
intros Fr Gap E D B L.
exact(YiiC x z Fr Gap(f_equal snd E:globals z=globals x)D B(fun q _=>f_equal(fun m=>m q)(f_equal fst E:memory z=memory x))L(YqP o x z ev rec E(proj1(proj1(proj1 L))))).
Qed.
Lemma YiiE(x z:S)dst val r:YH ev ->w2n rec+104<=w2n ev ->YwN[64;72;184]dst val=true ->FullState x ->evaluate(panLang.Store dst val,x)=(r,z) ->YaX r ->FullState z.
Proof.
intros Fe Gap Sp L Body Fl.
pose proof(proj1(proj1(proj1 L)))as Ix.
pose proof(YfyB x z o ev rec _ _ _ Sp Fe Gap Ix Body Fl)as Iz.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dst)as[[[ptr]| |]|]eqn:A,(eval x val)as[w|]eqn:V;try(injection E as<- <-;cbn in Fl;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Fl;contradiction).
injection E as<- _.
destruct(YB8 _ _ _ x ev ptr w Sp(proj1(proj1(proj1(proj1 Ix))))A V)as(i&wv&In& -> & ->).
refine(YiiC x z Fe Gap(proj2(Ybr _ _ _ _ Body))D B _ L Iz).
intros q Free;apply(proj2(proj2(YbT _ _ _ _ _ _ A V Body)));apply Free.
cbn[List.In Ykg]in In|-*;tauto.
Qed.
Lemma YiiF(x z:S)r:mapped x ->YH ev ->w2n rec+104<=w2n ev ->FullState x ->evaluate(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)],x)=(r,z) ->YaX r ->FullState z.
Proof.
intros Mx Fe Gap L Run Flow.
pose proof(YfyA x z o ev rec r Mx Fe Gap(proj1(proj1(proj1 L)))Run Flow)as Iz.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
pose proof(proj1(proj1(proj1(proj1(proj1 L)))))as Sx.
pose proof(proj1 Sx)as(Ev&Cur& (empty&Empty) &_).
assert(Safe:@YEX HostMemory.HostMemory(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])).
{ assert(Ck:evm_error_free(evm_safe_callee 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])=true)by(vm_compute;reflexivity).
exact(YBJ _(Yn9 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])Ck). }
assert(NR:QaA.normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];cbn;auto;try contradiction Flow.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Safe x z ex(proj1 Mx)Run). }
destruct(YbP _ _ x z r Run NR)as(vs&p&ls&sh&out&u&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(Y9C entry u ev empty out ltac:(unfold Ya;cbn[set_locals locals];vm_compute;reflexivity)Ev Empty Body)as(G&Keep)end.
lazymatch type of Iz with qbb _ _ _ ?y=>refine(YiiC x y Fe Gap G D B _ L Iz)end.
intros q Free;apply Keep;intros i I;apply Free;cbn[Ykg List.In]in I|-*;tauto.
Qed.
Lemma YiiG root(h:S)site f args:mapped h ->YH ev ->w2n rec+104<=w2n ev -> (f=strlit "charge_state_gas" \/f=strlit "credit_state_gas_refund") ->YJ site f args ->YcR root h FullState site f args.
Proof.
intros M Fr Gap Kind Here x p ls rt r z At L Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 L)))as Ix.
pose proof Enter as(vs&_&Found&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Free:forall q,(forall i,List.In i(184::Ykg) ->q<>(ev+n2w i)%w) ->forall i,List.In i[64;72;192] ->q<>(ev+n2w i)%w).
{ intros q H i I;apply H;cbn[Ykg List.In]in I|-*;tauto. }
destruct Kind as[->| ->].
- pose proof(Yfy9 root h o ev rec site args M Fr Gap Here x p ls rt r z At Ix Enter Run Flow)as Iz.
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)charge_lookup Found)as ->.
set(c:=set_locals ls(dec_clock x))in*.
refine(YiiC x z Fr Gap(YfYJ c z r(proj1 Mx)Run)D B _ L Iz).
intros q H;exact(YHt c z ev _ YbOb r(proj1 Mx) (proj1(proj1(proj1(proj1 Ix))))(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked)) (proj2(proj2 state_charge_writes_checked))charge_cw Run q(Free q H)).
- pose proof(Yfxw root h o ev rec site args M Fr Gap Here x p ls rt r z At Ix Enter Run Flow)as Iz.
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)YfYI Found)as ->.
set(c:=set_locals ls(dec_clock x))in*.
refine(YiiC x z Fr Gap(YfYK c z r(proj1 Mx)Run)D B _ L Iz).
intros q H;exact(YHt c z ev _[strlit "min"]r(proj1 Mx) (proj1(proj1(proj1(proj1 Ix))))(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked)) (proj2(proj2 credit_writes_checked))credit_cw Run q(Free q H)).
Qed.
Lemma YiiH root(h:S)site f args:mapped h ->YH ev ->w2n rec+104<=w2n ev ->YcN f=true ->YJ site f args ->YcR root h FullState site f args.
Proof.
intros M Fr Gap Check Here x p ls rt r z At Live Enter Run Flow.
destruct(YiiB x Live)as(L&G).
split;[exact(YiS7 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X Before After root h site f args M Fr Gap Check Here x p ls rt r z At L Enter Run Flow)|].
pose proof(proj1(proj1(proj1(proj1 L))))as Sx.
destruct(YDF root h x ev rec M Fr site f args Check Here x p ls rt r z At(conj(proj1 Sx)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Run Flow)as(_&Keys&Low).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
pose proof(path_mapped _ _ _ _ M At)as Mx.
refine(Yigp Reg z(YI _ _ _ _ Run Mx)(Older x z Mx D B _ Low G)).
intros k I;apply Keys;apply in_or_app;now right.
Qed.
Lemma YiiI(s t:S)stmt r writers:Yjk YGL(YC3 writers)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Current s ->Reg s -> (forall site f args,writers f=true ->YJ site f args ->Yhc stmt s(fun x=>Current x/\Reg x)site f args) ->evaluate(stmt,s)=(r,t) ->YaX r ->Current t/\Reg t.
Proof.
intros Check M Fe Gap Init Seed Writers Run Flow.
apply YiiB.
pose proof(fun x z=>YiiD x z Fe Gap)as T.
refine(YEx stmt s FullState(fun p=>YGL p||arithmetic_read_only(arithmetic_reader 5)p) (YFY(YC3 writers))M(fun x z _=>T x z)_ _ Check r t(conj Init(Yigp Reg s M Seed))Run Flow).
- intros q Kind x r0 z Route Full Body Fl.
pose proof(Y8 _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Kind as[Sp|Read].
2:{ destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(T x z(YdJ _(Yb3 5)q Read x z r0(proj1 Mx)Body)D B Full). }
unfold YGL in Sp;apply Bool.orb_true_iff in Sp as[Rc|Sp].
+apply YfYA in Rc;subst q.
exact(YiiF x z r0 Mx Fe Gap Full Body Fl).
+destruct q;try discriminate Sp.
exact(YiiE x z _ _ r0 Fe Gap Sp Full Body Fl).
- intros site f args CheckFn Here.
apply orb_true_iff in CheckFn as[Ar|CheckFn].
{ apply Ytz;exact(reader_invocation stmt s FullState f Ar T M site args Here). }
unfold YC3 in CheckFn;rewrite !orb_true_iff in CheckFn.
destruct CheckFn as[[[[Stack|Lt]|Cg]|Credit]|Wr].
+apply Ytz.
exact(YiiH stmt s site f args M Fe Gap Stack Here).
+apply bool_decide_spec in Lt;subst f.
assert(Ar:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply Ytz;exact(reader_invocation stmt s FullState _ Ar T M site args Here).
+apply bool_decide_spec in Cg;apply Ytz.
exact(YiiG stmt s site f args M Fe Gap(or_introl Cg)Here).
+apply bool_decide_spec in Credit;apply Ytz.
exact(YiiG stmt s site f args M Fe Gap(or_intror Credit)Here).
+intros x p ls rt rv z Route L Enter Body Fl.
destruct(Writers site f args Wr Here x p ls rt rv z Route(YiiB x L)Enter Body Fl)as(Post&Next).
exact(conj Post(Yigp Reg z(YI _ _ _ _ Body(path_mapped _ _ _ _ M(Y8 _ _ _ _ Route)))Next)).
Qed.
End LocalWrite.
End TrackCache.
End QcbP.
Module QcbQ.
Import QcbP QtD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qdl QcA Quw Qji QBV Qkq Q2L Qap Qbl QaE QaV QCw Qbo QaM QQ Qac Qaq QJ Qab Qaj Qy3 QcTv Q68 Qfz QN QSe.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Section LocalWrite.
Context(a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(buf msg fence first ws kb:word 64)(sel:word 64->N->Prop).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Context(Reg:S->Prop).
Hypothesis Older:forall x y,mapped x ->memaddrs y=memaddrs x ->be y=be x -> (forall k,List.In k Yjt ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) -> (forall p,w2n p+8<=scratchStart ->memory y p=memory x p) ->Reg x ->Reg y.
Local Abbreviation Live:=(fun x=>Yrg cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel x/\Reg x).
Lemma YiiJ(x y:S):mapped x ->YH ev ->w2n rec+104<=w2n ev ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Live x ->Live y.
Proof.
intros M Fr Gap E D B(State&Held).
split;[exact(YiS3 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After x y Fr Gap E D B State)|].
refine(Older x y M D B _ _ Held).
- intros key _;now rewrite(f_equal snd E:globals y=globals x).
- intros q _;now rewrite(f_equal fst E:memory y=memory x).
Qed.
Lemma YiiK(en:S)p mark c yes b(s t:S)r arm:mapped en ->YH ev ->w2n rec+104<=w2n ev ->prefix_target mark[]p=Some(Seq(If c yes panLang.Skip)b) -> (forall y v,evaluate(before_mark mark p,s)=(v,y) ->YaX v ->Live y) ->Yjk YGL(YC3 arm)yes=true -> (forall u,reached Yby en yes u ->forall site f args,arm f=true ->YJ site f args ->Yhc yes u Live site f args) ->reached Yby en p s ->evaluate(p,s)=(r,t) ->Yah r ->Live t \/exists m last,reached Yby en b m/\Live m/\evaluate(b,m)=(r,last) /\Yj t=Yj last.
Proof.
intros M Fr Gap Cut Prefix L ArmSites Root Run Flow.
assert(Cases:evaluate(before_mark mark p,s)=(r,t) \/exists u last,caller_path mark(Seq(If c yes panLang.Skip)b)u p s/\ reached Yby en(Seq(If c yes panLang.Skip)b)u/\evaluate(Seq(If c yes panLang.Skip)b,u)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(Yhh _ _ _ _ Cut _ _ _ _ _ Root Run)as(u&last&Path&Site&_&Bind).
right;exists u,last;auto.
- exact(YDG _ _ _ Cut _ _ _ _ _ _ Root Run). }
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Go:YaX r)by(destruct r;[exact Flow|exact Logic.I]).
destruct Cases as[Pre|(u&last&Path&Site&Bind)];[left;exact(Prefix t r Pre Go)|].
destruct(Ykq _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfS _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Prefix pre None Exec Logic.I)as Ipre.
assert(Iu:Live u).
{ pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(YI _ _ _ _ Exec Ms)as Mp.
refine(YiiJ pre u Mp Fr Gap(eq_sym Data)_ _ Ipre).
- rewrite(proj2 Mu),(proj2 Mp);reflexivity.
- rewrite(reached_byte_order _ _ _ _ Site),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Exec)))), (reached_byte_order _ _ _ _ Root);reflexivity. }
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Arm:forall m v,evaluate(If c yes panLang.Skip,u)=(v,m) ->YaX v ->Live m).
{ intros m v E G;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:Guard;try(injection E as<- <-;cbn in G;contradiction).
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ Guard))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
- exact(YiiI cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After Reg Older u m _ v arm L(path_mapped _ _ _ _ M Site)Fr Gap(proj1 Iu) (proj2 Iu) (ArmSites u SiteB)E G).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<- <-;exact Iu. }
destruct(seq_split _ _ _ _ _ Bind)as[(m&Test&Rest)|(_&Test)].
- right;exists m,last;exact(conj(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Test)) (conj(Arm m None Test Logic.I)(conj Rest Exit))).
- left;exact(YiiJ last t(YI _ _ _ _ Bind(path_mapped _ _ _ _ M Site))Fr Gap(f_equal(@Yx HostMemory.HostMemory)Exit)(f_equal memaddrs Exit)(f_equal be Exit)(Arm last r Test Go)).
Qed.
End LocalWrite.
End TrackCache.
End QcbQ.
Module QcbR.
Import Qan QP6 QcaL Q0J Qaz QfZ QcaE QcZt QcG QaD QdZ QcaF QcaH QcZw QcXJ QkD QiM QKi QaF Qae Qfb Qau Qag Qev Qb5 Qat QcbP QcTv Qdv Qzq Qb3 QaT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbt Q7y QWa Qbgd Qdl Qas QT Qkq Q2L QcMr QoG Qan QaF QbQ Qap Qbl QaG QaE Qf8 Qbo Qsl QQ Qba Qac Qw7 Qai Qaq QJ QbR QcOd Qy3 Q1j QlZ Qfz Qnu QY QN SiteTracker QG Qak.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Lemma YiiL sel ws kb input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first site args cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya1 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yby h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YF h ev ->empty_word h ->Yd5 h bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first h ev ->w2n YG<=w2n bs ->Yaj bs tx ->Yg0 start Yz a ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbW bs tx log bo arr floor ->w2n(YE bs)+64<=w2n log ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) -> (forall b len,chosen b len ->owns b len) ->let G:=YGd bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen in YJ site(strlit "get_account")args ->Yhc(before_mark gc_m1 Yby)h(fun x=>Yrg cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel x/\G x)site(strlit "get_account")args.
Proof.
intros Decl start builder Work Before After U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order(out&Init&Origin)Nib Sp Pl Bounds KeyGap Room Cover Sub G Here x p ls rt r z Route(Live&Reg&Covered)Enter Body Fl.
split;[exact(YiSA cacheTag sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first site args Decl Work Before After U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order Here x p ls rt r z Route Live Enter Body Fl)|].
pose proof(proj1 Live)as L.
destruct L as(_&_&_&Index&_).
pose proof(Y8 _ _ _ _ Route)as At.
destruct(Yi90 h x site args(proj1 M)At Here)as(Path& ->).
pose proof(proj1 Idx)as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&Msg&First&_).
change(w2n hp<=scratchStart)in Hi.
destruct(YgjF h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)as(Clear&addr&KeyAt&Key0&_).
pose proof(Yi91 h x ev Fr Clear)as Outer.
destruct(YCl h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_&Pass).
pose proof(Ymd bs tx msg fence first h x addr Pass Key0)as Key.
pose proof Enter as(vs&Args&Lookup&_).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(Yed _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr&_).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
destruct(Ysk a u h x z gc_m1 Yby site _ sender_args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs0&_&Found&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YpA(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yip(strlit "get_account")Dn _ _ _ _ Lookup(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
set(c:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Into.
pose proof(YiX x c _ _ _ _ _ _ _ _ _ _ _ _ Index eq_refl eq_refl eq_refl)as Ic.
pose proof(Ymd bs tx msg fence first h c addr(YvD h x c _ _ _ _ _ eq_refl Pass)Key0)as Kc.
pose proof Bounds as(BL&LB&BA&AT&AF).
pose proof(Yvf bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x c eq_refl Reg)as Re.
split.
+refine(Yigc bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns Cover input ctxt s0 k lower Decl U P Nib Sp Pl ltac:(lia)ltac:(lia)Room ltac:(lia)c z rv addr _ Body Lz Addr Kc Re).
exists out;exact(conj Init(reached_trans _ _ _ _ _ _ Origin Rp)).
+pose proof(history_getter_tracked input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first Decl Into U P Body Lz Floor addr(YwL bs tx msg fence first c addr Kc(proj2(proj2 Ic)))Addr Ic owns(proj1(proj1 Re)))as Frozen.
destruct(evaluate_invariants _ _ _ _ Body)as(DomainZ&_&ByteZ&_).
refine(YPz dir tx(w2n arr+128)chosen c z Mx(Yo8 _ _ _ _ x c eq_refl Covered)_ DomainZ ByteZ _ _ _).
*intros h0 H.
pose proof(proj1(proj1 Re))as(hh&os&fs&wm&PtrZ&_&Max&_).
unfold Yn in PtrZ,H;rewrite PtrZ in H;injection H as<-.
destruct(YfYp c z(w2n hh)rv(proj1 Mx) (ex_intro _ hh(conj PtrZ(conj(N.le_refl _)Max)))Body)as(topZ&Q&Span).
exists topZ;exact(conj Q(proj1 Span)).
*refine(Yao(strlit "bal_accounts")Yht _(Yh guestFn_get_account,c)(proj1 Mx)_ _ _ Body);vm_compute;reflexivity.
*refine(Yao(Yag false)Yht _(Yh guestFn_get_account,c)(proj1 Mx)_ _ _ Body);vm_compute;reflexivity.
*intros b len O LowZ _ watch CellZ;apply Frozen;split;[unfold YD in CellZ;lia|exists b,len;exact(conj(Sub b len O)CellZ)].
Qed.
Lemma YiiM sel ws kb input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first t r cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya1 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yby h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YcA bs tx msg fence first h ev ->w2n YG<=w2n bs ->Yaj bs tx ->Yg0 start Yz a ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbW bs tx log bo arr floor ->w2n(YE bs)+64<=w2n log ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) -> (forall b len,chosen b len ->owns b len) ->let G:=YGd bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen in Yrg cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel h ->G h ->evaluate(before_mark gc_m1 Yby,h)=(r,t) ->YaX r ->Yrg cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel t/\G t.
Proof.
intros D start builder Work Before After U P Site R DRun Low M Fr Gap Target Floor Order Under Nib Sp Pl Bounds KeyGap Room Cover Sub G L Gh Run Flow.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Cover;right;auto).
refine(YiiI cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After G(Yifx bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen Owned Room)h t _ r YWW(proj1 Y48)M Fr Gap L Gh _ Run Flow).
intros site f args Name Here;unfold YWW in Name;apply bool_decide_spec in Name;subst f.
destruct(proj1 L)as(((St&_) &_) &_&_&Ix&_).
destruct(proj1 St)as(Ev&_&Emp&_).
exact(YiiL sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first site args cell dir floor packet stop owns chosen D Work Before After U P Site R DRun Low M Fr Gap Ev Emp Ix Target Floor Order Under Nib Sp Pl Bounds KeyGap Room Cover Sub Here).
Qed.
End TrackCache.
End QcbR.
Module QcbS.
Import Qan QcW1 QcaN QcZw Qzq QdZ Qb3 QaD QcZt Qdv QkD QcW0 Qra.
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
Import HostMemory.
Import extra.
Import Qbt QWa QfZ Qvv Qdl QbZ QeA Qas QT Qkq Q0f QAn QcN1 QwB Q7K QaF Qap Qbl QaE Qsl QQ QbF Qf2 Qac Qai Qaq QJ QbR Qab Q8j QcTo QcRe Qy3 QcTz QcOs QlZ QcOt Qfz QY QN Qc5 SiteTracker QG Qaz.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma YiiN sel ws kb input ctxt s0 k lower(a u en o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya1 start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yby en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->YH ev ->w2n rec+104<=w2n ev ->Yg0 start Yz a ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbW bs tx log bo arr floor ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) -> (forall b len,chosen b len ->owns b len) ->let G:=YGd bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen in forall branch h root,(branch=gc_col/\root=gc_col \/branch=YcK/\root=before_mark Yp8 YcK) ->reached Yby en branch h ->YbC a log -> (exists child,YDQ h child msg) ->forall site args,YJ site(strlit "increment_nonce")args ->Yhc root h(fun x=>Yrg cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel x/\G x)site(strlit "increment_nonce")args.
Proof.
intros D start builder Work High Before After U P Site R DRun Low M Fr Gap Under Nib Sp Pl Bounds Room Cover Sub G branch h root Kind At(Journal&Cap) (child&Packet)site args Here x p ls rt r z Route(State&Reg&Covered)Enter Body Fl.
split;[exact(YiW1 cacheTag sel ws kb input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log buf msg fence first D Work High Before After U P Site R DRun Low M Fr Gap branch h root Kind At Journal(ex_intro _ child Packet)site args Here x p ls rt r z Route State Enter Body Fl)|].
pose proof(proj1 State)as Live.
destruct Live as(Bank&Quiet&Words&Ix&Pack).
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(reached_trans _ _ _ _ _ _ R At)as Rh.
pose proof(Y8 _ _ _ _ Route)as Reach.
pose proof(path_mapped _ _ _ _ Mh Reach)as Mx.
assert(Visit:reached Yz a p(set_locals ls(dec_clock x))).
{ destruct Kind as[(-> & ->)|(-> & ->)].
- exact(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rh Reach) (YLW x site _ args p ls rt Here Enter)).
- exact(proj2(Ysk a u h x z Yp8 YcK site _ args p ls rt r lower Rh DRun Low Reach Here Enter Body)). }
pose proof(Ya7 _ _ _ _ _ _ _ _ Visit DRun Body)as Bound.
assert(Time:lower<=clock z)by lia.
assert(Hit:exists hit,lreach(nonce_part hit)h site x).
{ destruct Kind as[(-> & ->)|(-> & ->)];[exists true|exists false];exact Route. }
destruct Hit as(hit&L).
pose proof Packet as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&Act&_).
destruct(Yi9S h x child hit site args Mh Act L Here)as(Gas&Names& ->).
destruct(YiLN x child bs pl rows n bo arr tx log builder msg fence first(YiBJ h x child msg Packet Gas Names)Ix)as(Tables&Floor&sender&Sender&Key).
assert(J:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ change(FLOOKUP(globals(set_locals ls(dec_clock x)))(strlit "journal")=Some(ValWord log)).
rewrite(dispatch_journal input ctxt s0 k a _ _ _ D Site Visit(proj1 journal_globals_fixed));exact Journal. }
destruct Enter as(vs&Args&Lookup&_);rewrite(proj1 Mx)in Lookup;assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity);destruct(Yed _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr& ->);cbn[QWa.sender_args extra.OPT_MMAP eval]in Args;rewrite Sender in Args;injection Args as<-.
all:destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
all:try solve[change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(YjH(Yh guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)nonce_evm_check _ _ Body ex eq_refl)].
all:set(c:=set_locals ls(dec_clock x))in*;pose proof(Yd0 x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tc;assert(Kc:Qdl.Ycp bs tx msg fence first c sender)by(destruct Key as[Sep|Created];[now left|right];exact(Yca x c _ _ _ _ _ _(QbZ.Ya0 x c _ _ _ _ _ eq_refl)Created)).
assert(Jc:YbC c log).
{ split;[exact J|].
rewrite(dispatch_journal input ctxt s0 k a _ _ _ D Site Visit(proj2 journal_globals_fixed));exact Cap. }
destruct Bounds as(BL&LB&BA&AT&AF).
exact(covered_creation_nonce input ctxt s0 k lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns c z rv sender a chosen D U P Nib Sp Pl ltac:(lia)ltac:(lia)Under Visit Tc Sub Room Cover Addr Kc Jc(conj BL(conj LB(conj BA(conj AT AF))))High Body Time(conj(Yvf bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x c eq_refl Reg) (Yo8 _ _ _ _ x c eq_refl Covered))).
Qed.
End TrackCache.
End QcbS.
Module QcbT.
Import Qas Qwr Qae QcXJ Qcac QcZr QhO QkD QcZt QcG Qsl Qev Qag Qb5 Qap QcZq QbOC QcZw QcTx QaT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import Qbt QSI QfZ QbZ Qas QZ QT QU Qkq Q7n QcM3 Q4t Qko Qap Qbl QaE QrE Qsl QQ Qhl Qbr Qkm Qaq Qab Qy3 QcRT QcRS QlZ Qfb Qfz QjJ QN Qat SiteTracker QaT Qae QcU.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiiO sel ws kb(a e o s:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca site args cell dir floor packet bytes(owns chosen:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yl s ev 168=Yl s msg 152 ->YjZ s msg 152 ->Ya s(strlit "contract_address")ca ->Yci s bs tx msg fence first ca ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) -> (forall b len,chosen b len ->owns b len) ->let G:=YGd bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns chosen in YJ site(strlit "warm_address")args ->Yhc(before_mark gc_m2 Ygg)s(fun x=>Yrg cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel x/\G x)site(strlit "warm_address")args.
Proof.
intros builder Before After M Fr Gap Link Tr K Created Bs Tx Fence Incl G Here x p ls rt r z Route(Live& (Reg&Links) &Covered)Enter Body Fl.
split;[exact(YiSF cacheTag sel ws kb a e o s ev rec bs pl rows n bo arr tx log buf msg fence first ca site args Before After M Fr Gap Link Tr K Created Here x p ls rt r z Route Live Enter Body Fl)|].
pose proof(proj1 Live)as L.
destruct L as(Ix&Quiet&Words&Idx&Pack).
assert(E:x=s/\args=QSI.YnJ).
{ change(lreach(Seq YsG YSu)s site x)in Route.
destruct(YdW _ _ _ _ _ Route)as[[->_]|[L|(u&_&L)]];[contradiction Here| |].
- destruct(YeOY _ _ _ _ _ _ L)as[[-> ->]|(dst&tag&key&h&body&ls' &rt' &exn&u&sh&Eq&_)];[|discriminate Eq].
split;[reflexivity|symmetry;exact(proj2 Here)].
- exfalso;exact(Yfj _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)). }
destruct E as[-> ->].
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
destruct Enter as(vs&_&Look&_);rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
destruct(Yed _ _ _ _ _ _ _ _ Fn Look)as(addr&_&Addr& ->).
exact(Y2F(set_locals ls(dec_clock s))z ex(proj1 M)Body). }
destruct(YiL2 s z p ls rt rv M Enter Body)as(t&Run&Exit).
pose proof(proj1(proj1 Ix))as Ex.
pose proof(proj1(proj1 Ex))as Ev.
destruct(proj1 Idx)as(hp&old&fresh&warm&Ptr&Al&Lim&_).
destruct(Tr hp Ptr)as(row&Slot&Row).
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycr s ev 168 M Fr);[lia|reflexivity]).
destruct(Y9O s t ev(Yo row)ca M K Ev(conj D(eq_trans Link Slot))Run)as(en&fin&value&Entry&ExitFin&Names&Tab&Key&V&SetCall).
pose proof(Yfg s en _ _ _ _ _ _ _ _ _ _ _ _ Entry Idx)as(Rm&Cache&IdxE).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(SlotE:Yl en msg 152=Word(Yo row))by(rewrite(f_equal(fun x=>Yl x msg 152)Entry:Yl en msg 152=Yl s msg 152);exact Slot).
assert(H:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact Ptr).
pose proof(Yh6 s en hp row(f_equal memory Entry)(f_equal memaddrs Entry)(f_equal be Entry)Row)as Re.
pose proof(Yca s en bs tx msg fence first ca(Ya0 s en _ _ _ _ _ Entry)Created)as Ce.
pose proof(Yi5V en bs tx msg fence first ca hp row Ce SlotE H(proj1 Re))as Query.
destruct(warm_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns s en Entry(conj Reg(conj Links(YPA s dir _ _ chosen owns Incl Covered))))as(A&B&C).
pose proof(Yifo en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns row hp ca _ value Bs Tx Fence Me A B C(or_introl SlotE)Re H(or_intror Query)Tab Key V SetCall)as Post.
assert(End:Yj z=Yj fin)by exact(eq_trans(eq_sym Exit)ExitFin).
destruct(warm_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns fin z End Post)as(Az&Bz&_).
refine(conj(conj Az Bz)(Yo8 _ _ _ _ fin z End _)).
destruct(Yfx7 en fin bs tx msg fence first row hp ca _ value owns Bs Tx Fence Me(proj1 A) (or_introl SlotE)Re H(or_intror Query)Tab Key V SetCall)as(_&W&_&top&Pt&Grow).
destruct(evaluate_invariants _ _ _ _ SetCall)as(Dom&_&Byte&_).
refine(YPz dir tx(w2n arr+128)chosen en fin Me(Yo8 _ _ _ _ s en Entry Covered)_ Dom Byte _ _ _).
- intros h Ph;unfold Yn in H,Ph;rewrite H in Ph;injection Ph as<-;exists top;auto.
- refine(Yao(strlit "bal_accounts")Yht _(Yh guestFn_htab_set,en)(proj1 Me)_ _ _ SetCall);vm_compute;reflexivity.
- refine(Yao(Yag false)Yht _(Yh guestFn_htab_set,en)(proj1 Me)_ _ _ SetCall);vm_compute;reflexivity.
- intros b len O _ _ addr Cell;exact(W b len addr(Incl b len O)Cell).
Qed.
End TrackCache.
End QcbT.
Module QcbU.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbOl Qdl QZ QoG Qan QaG QbD Qf8 QDV QUq QYI QSU QcOu Qnu QaJ QuM QKv QzG Qb2 QT Qqq QU QIF Qb1 QaF Qap QzY Qft QaV Qpf Qsl QQ Qac QcMV QOk Qai Qaq QJ Qab Qaj QY QN QG Qak QIk Qg7 Qar QZX QcaI Q0J QcaB.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma receipt_lookup_packet_watch(o:S)watch input ctxt s0 k lower(x z:S)bs pl rows n bo arr tx log builder msg fence first args p ls rt r key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start p(set_locals ls(dec_clock x)) ->lower<=clock z ->mapped x ->QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->w2n YG<=w2n bs ->Yd5 x bs pl rows n bo arr tx log builder msg fence first -> (YiEP x bs tx key \/Yet x bs tx key) ->Ya(set_locals ls(dec_clock x))(strlit "addr")key ->read_watch o bs tx msg fence first watch x ->read_watch o bs tx msg fence first watch z.
Proof.
intros D start U P Rp Lz Mx Enter Run Fl Floor Ix Query Arg(Old&X&Rx&Track).
pose proof(proj1(YiVJ(fun _ _=>False)input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt r key D U P Rp Lz Mx Enter Run Fl Floor Ix Query Arg X Rx))as Rz.
split;[|exists X;exact(conj Rz Track)].
refine(eq_trans _ Old).
destruct Enter as(vs&_&Found&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof(YiX x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
destruct(watch_frame o bs tx msg fence first watch x en eq_refl(conj Old(ex_intro _ X(conj Rx Track))))as(_&Y&Ry&Ty).
destruct Query as[Query|K].
2:{ exact(history_lookup_tracked input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first D Rp U P Run Lz Floor key(YC6 x en _ _ _ K eq_refl eq_refl eq_refl)Arg Ien Y Ry watch Ty). }
assert(Q:YiEP en bs tx key).
{ destruct Query as[Low|(Tx&Bl)];[now left|right].
exact(conj(YoZ x en _ _ _ _ eq_refl Tx)(YoZ x en _ _ _ _ eq_refl Bl)). }
exact(history_getter_tracked input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first D Rp U P Run Lz Floor key Q Arg Ien Y Ry watch Ty).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(Yip(strlit "get_account")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex(proj1 Mx)Run).
Qed.
Lemma sender_lookup_packet_watch(o:S)watch input ctxt s0 k lower op(h x z:S)ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start p(set_locals ls(dec_clock x)) ->lower<=clock z ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->w2n YG<=w2n bs -> (op=241 \/op=242) ->mapped h ->YH ev ->YF h ev ->reached(YeM op)h site x ->sender_site site=true ->YJ site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args p ls rt ->Yd5 x bs pl rows n bo arr tx log builder msg fence first -> (exists pm addr,Yl h ev 112=panSem.Word pm/\ Yfyv ev(pm+n2w 32)%w/\ Yl h pm 32=panSem.Word addr/\ (op=241 ->Yl x pm 32=panSem.Word addr) /\ Ycp bs tx msg fence first x addr) ->read_watch o bs tx msg fence first watch x ->read_watch o bs tx msg fence first watch z.
Proof.
intros D start U P Rp Lz Run Fl Floor Op M Fr Ev At Site Here Entry Ix Sender.
destruct(Yi6G op h x ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt Op M Fr Ev At Site Here Entry Ix Sender)as(addr&Key&Arg).
exact(receipt_lookup_packet_watch o watch input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt r addr D U P Rp Lz(path_mapped _ _ _ _ M At)Entry Run Fl Floor Ix(or_introl(YwL bs tx msg fence first x addr Key(proj2(proj2 Ix))))Arg).
Qed.
Lemma paid_sender_site_packet_watch(o:S)watch input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->Yj e=Yj(Ya2 a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->Yad a ev ->Yak a bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first a ev ->sender_site site=true ->YJ site(strlit "get_account")args ->forall x p ls rt r z,reached(YeM op)e site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->read_watch o bs tx msg fence first watch x ->read_watch o bs tx msg fence first watch z.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt r z At En Run Fl.
pose proof(YTd input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(Yi8f input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb At Yes Here)as(Ix&Keep&Reg).
destruct(Ysk a u e x z Yb8 _ site _ args p ls rt r lower Rl Body Low At Here En Run)as(Lz&Rp).
refine(sender_lookup_packet_watch o watch input ctxt s0 k lower op e x z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt r D U P(reached_trans _ _ _ _ _ _ Site Rp)Lz Run Fl(proj1 Lay)Op Me Fr _ At Yes Here En Ix _).
- unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)).
- exact(YLy op a e x ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ(fun _=>Keep)(fun pm addr Ptr Field Key=>Ymd bs tx msg fence first a x addr Reg Key)).
Qed.
Lemma paid_nested_packet_watch(o:S)watch input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yj e=Yj(Ya2 a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->let P:=fun v=>Ygs v ev rec ev bs pl rows n bo arr tx log builder msg fence first in YsM(YeM op)e P ->YJ site(strlit "get_account")args ->sender_site site=false ->forall v b l ty,reached(YeM op)e site v ->QJ.entry_call v(strlit "get_account")args b l ty ->forall res fin,evaluate(b,set_locals l(dec_clock v))=(res,fin) ->Yah res ->read_watch o bs tx msg fence first watch v ->read_watch o bs tx msg fence first watch fin.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here0 No v b l ty Rv Entry.
subst f0.
intros res fin Run Fl.
destruct(Ysk a u e v fin Yb8 _ site _ args b l ty res lower Rd DRun Low Rv Here0 Entry Run)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
assert(Mk:Yi7V site=true).
{ unfold Yi7V;rewrite No;destruct site;cbn[YJ]in Here0;try contradiction;destruct Here0 as[->_];reflexivity. }
destruct(Yi7g _ _ _ _(proj1 M)(getter_roots op Op)Rv Mk)as(q0&x&av&ls&rt&At&Here&Enter& ->).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fc Look)as Eq;subst site.
assert(J:Ylj e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnQ a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(YpW a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
assert(Tx:lower<=clock x).
{ pose proof(evaluate_clock _ _ _ _ Run)as C.
change(clock(set_locals l(dec_clock(set_locals ls(dec_clock x)))))with(clock x-1-1)in C;lia. }
destruct(YT8 input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first q0(strlit "ext_code_of")av(Yh guestFn_ext_code_of)ls rt D U Saved Op M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At Tx(or_introl eq_refl)Here Enter)as(key&_&_&Ien&Addr&Target).
set(en:=set_locals ls(dec_clock x))in*.
refine(receipt_lookup_packet_watch o watch input ctxt s0 k lower en fin bs pl rows n bo arr tx log builder msg fence first args b l ty res key D U Saved(reached_trans _ _ _ _ _ _ Site Rp)Lz Mv Entry Run Fl Floor Ien(or_intror Target)_).
destruct Here0 as(_& <-).
destruct Entry as(vals&Av&L&_).
change(extra.OPT_MMAP(eval en)[Var Local(strlit "addr")]=Some vals)in Av.
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mv),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _;reflexivity|discriminate L].
Qed.
End QcbU.
Module QcbV.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qfa Qbf Qxd Qas QBV Qgu QT QpT QU Q2L Qap QaO QaK Qcf Q7k QV1 QCM Qbo QpI QbOP Qj7 Qs4 QAB QQ QvE Qka Qac Q3r Qaq QbK Qaj Q1j QcRU QcRW Q68 Qfb Qsv QoQ Qmx Qfz QN SiteTracker QMy Qak QaA.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Section LocalWrite.
Context(a e o:S) (ev rec bs pl rows n bo arr tx log buf msg fence first watch:word 64).
Let builder:=BuilderKeyBuffer buf.
Local Abbreviation Live:=(YsK a e o ev rec bs pl rows n bo arr tx log builder msg fence first).
Definition creation_watch(x:S):=Live x/\memory x watch=memory a watch.
Hypothesis Below:w2n watch+8<=scratchStart.
Lemma YiiP(x z:S):YH ev ->w2n rec+104<=w2n ev ->globals z=globals x ->memaddrs z=memaddrs x ->be z=be x -> (forall q,(forall i,List.In i(184::Ykg) ->q<>(ev+n2w i)%w) ->memory z q=memory x q) ->creation_watch x ->qbb o ev rec z ->creation_watch z.
Proof.
intros Fr Gap G D B Keep(L&Ix)Iz.
split;[exact(YiL4 a e o ev rec bs pl rows n bo arr tx log builder msg fence first x z Fr Gap G D B Keep L Iz)|].
rewrite<-Ix;apply Keep;intros i I;apply Yrv;[exact Fr|cbn[Ykg List.In]in I;intuition lia|lia].
Qed.
Lemma YiiQ(x z:S):YH ev ->w2n rec+104<=w2n ev ->Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->creation_watch x ->creation_watch z.
Proof.
intros Fr Gap E D B L.
exact(YiiP x z Fr Gap(f_equal snd E:globals z=globals x)D B(fun q _=>f_equal(fun m=>m q)(f_equal fst E:memory z=memory x))L(YqP o x z ev rec E(proj1(proj1 L)))).
Qed.
Lemma YiiR(x z:S)dst val r:YH ev ->w2n rec+104<=w2n ev ->YwN[64;72;184]dst val=true ->creation_watch x ->evaluate(panLang.Store dst val,x)=(r,z) ->YaX r ->creation_watch z.
Proof.
intros Fe Gap Sp L Body Fl.
pose proof(proj1(proj1 L))as Ix.
pose proof(YfyB x z o ev rec _ _ _ Sp Fe Gap Ix Body Fl)as Iz.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dst)as[[[ptr]| |]|]eqn:A,(eval x val)as[w|]eqn:V;try(injection E as<- <-;cbn in Fl;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Fl;contradiction).
injection E as<- _.
destruct(YB8 _ _ _ x ev ptr w Sp(proj1(proj1(proj1(proj1 Ix))))A V)as(i&wv&In& -> & ->).
refine(YiiP x z Fe Gap(proj2(Ybr _ _ _ _ Body))D B _ L Iz).
intros q Free;apply(proj2(proj2(YbT _ _ _ _ _ _ A V Body)));apply Free.
cbn[List.In Ykg]in In|-*;tauto.
Qed.
Lemma YiiS(x z:S)r:mapped x ->YH ev ->w2n rec+104<=w2n ev ->creation_watch x ->evaluate(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)],x)=(r,z) ->YaX r ->creation_watch z.
Proof.
intros Mx Fe Gap L Run Flow.
pose proof(YfyA x z o ev rec r Mx Fe Gap(proj1(proj1 L))Run Flow)as Iz.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
pose proof(proj1(proj1(proj1(proj1 L))))as Sx.
pose proof(proj1 Sx)as(Ev&Cur& (empty&Empty) &_).
assert(Safe:@YEX HostMemory.HostMemory(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])).
{ assert(Ck:evm_error_free(evm_safe_callee 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])=true)by(vm_compute;reflexivity).
exact(YBJ _(Yn9 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])Ck). }
assert(NR:QaA.normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];cbn;auto;try contradiction Flow.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Safe x z ex(proj1 Mx)Run). }
destruct(YbP _ _ x z r Run NR)as(vs&p&ls&sh&out&u&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(Y9C entry u ev empty out ltac:(unfold Ya;cbn[set_locals locals];vm_compute;reflexivity)Ev Empty Body)as(G&Keep)end.
lazymatch type of Iz with qbb _ _ _ ?y=>refine(YiiP x y Fe Gap G D B _ L Iz)end.
intros q Free;apply Keep;intros i I;apply Free;cbn[Ykg List.In]in I|-*;tauto.
Qed.
Lemma creation_watch_gas root(h:S)site f args:mapped h ->YH ev ->w2n rec+104<=w2n ev -> (f=strlit "charge_state_gas" \/f=strlit "credit_state_gas_refund") ->YJ site f args ->YcR root h creation_watch site f args.
Proof.
intros M Fr Gap Kind Here x p ls rt r z At L Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1 L))as Ix.
pose proof Enter as(vs&_&Found&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Free:forall q,(forall i,List.In i(184::Ykg) ->q<>(ev+n2w i)%w) ->forall i,List.In i[64;72;192] ->q<>(ev+n2w i)%w).
{ intros q H i I;apply H;cbn[Ykg List.In]in I|-*;tauto. }
destruct Kind as[->| ->].
- pose proof(Yfy9 root h o ev rec site args M Fr Gap Here x p ls rt r z At Ix Enter Run Flow)as Iz.
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)charge_lookup Found)as ->.
set(c:=set_locals ls(dec_clock x))in*.
refine(YiiP x z Fr Gap(YfYJ c z r(proj1 Mx)Run)D B _ L Iz).
intros q H;exact(YHt c z ev _ YbOb r(proj1 Mx) (proj1(proj1(proj1(proj1 Ix))))(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked)) (proj2(proj2 state_charge_writes_checked))charge_cw Run q(Free q H)).
- pose proof(Yfxw root h o ev rec site args M Fr Gap Here x p ls rt r z At Ix Enter Run Flow)as Iz.
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)YfYI Found)as ->.
set(c:=set_locals ls(dec_clock x))in*.
refine(YiiP x z Fr Gap(YfYK c z r(proj1 Mx)Run)D B _ L Iz).
intros q H;exact(YHt c z ev _[strlit "min"]r(proj1 Mx) (proj1(proj1(proj1(proj1 Ix))))(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked)) (proj2(proj2 credit_writes_checked))credit_cw Run q(Free q H)).
Qed.
Lemma YiiT root(h:S)site f args:mapped h ->YH ev ->w2n rec+104<=w2n ev ->YcN f=true ->YJ site f args ->YcR root h creation_watch site f args.
Proof.
intros M Fr Gap Check Here x p ls rt r z At(L&BundleX)Enter Run Flow.
split;[exact(YiL9 a e o ev rec bs pl rows n bo arr tx log builder msg fence first root h site f args M Fr Gap Check Here x p ls rt r z At L Enter Run Flow)|].
pose proof(proj1(proj1(proj1 L)))as Sx.
destruct(YDF root h x ev rec M Fr site f args Check Here x p ls rt r z At(conj(proj1 Sx)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Run Flow)as(_&Keys&Low).
rewrite<-BundleX;exact(Low watch Below).
Qed.
Lemma YiiU(s t:S)stmt r writers:Yjk YGL(YC3 writers)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->creation_watch s -> (forall site f args,writers f=true ->YJ site f args ->Yhc stmt s creation_watch site f args) ->evaluate(stmt,s)=(r,t) ->YaX r ->creation_watch t.
Proof.
intros Check M Fe Gap Init Writers Run Flow.
pose proof(fun x z=>YiiQ x z Fe Gap)as T.
refine(YEx stmt s creation_watch(fun p=>YGL p||arithmetic_read_only(arithmetic_reader 5)p) (YFY(YC3 writers))M(fun x z _=>T x z)_ _ Check r t Init Run Flow).
- intros q Kind x r0 z Route Full Body Fl.
pose proof(Y8 _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Kind as[Sp|Read].
2:{ destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(T x z(YdJ _(Yb3 5)q Read x z r0(proj1 Mx)Body)D B Full). }
unfold YGL in Sp;apply Bool.orb_true_iff in Sp as[Rc|Sp].
+apply YfYA in Rc;subst q.
exact(YiiS x z r0 Mx Fe Gap Full Body Fl).
+destruct q;try discriminate Sp.
exact(YiiR x z _ _ r0 Fe Gap Sp Full Body Fl).
- intros site f args Reg Here.
apply orb_true_iff in Reg as[Ar|Reg].
{ apply Ytz;exact(reader_invocation stmt s creation_watch f Ar T M site args Here). }
unfold YC3 in Reg;rewrite !orb_true_iff in Reg.
destruct Reg as[[[[Stack|Lt]|Cg]|Credit]|Wr].
+apply Ytz.
exact(YiiT stmt s site f args M Fe Gap Stack Here).
+apply bool_decide_spec in Lt;subst f.
assert(Ar:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply Ytz;exact(reader_invocation stmt s creation_watch _ Ar T M site args Here).
+apply bool_decide_spec in Cg;apply Ytz.
exact(creation_watch_gas stmt s site f args M Fe Gap(or_introl Cg)Here).
+apply bool_decide_spec in Credit;apply Ytz.
exact(creation_watch_gas stmt s site f args M Fe Gap(or_intror Credit)Here).
+exact(Writers site f args Wr Here).
Qed.
End LocalWrite.
End QcbV.
Module QcbW.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbgL Qdl QcMG QcMF QcMP QaF Qsl Qba Qw7 QcOH QSU QWL Qai QcOa QcOv QY QpF Qbdc QBv QTg QbdJ QbdI QbdE QZ QT QcMM Qan Qaa Qap QcB Q6b Qbo QJg QQ Qac QJ QcOY QN QG Qae Qad QcOZ QP3 QcbU QaR Qau.
Import lemmas.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Local Abbreviation Scratch:=(fun x:S=>Yb5 x YcZ YcY YG).
Import Qdc QdD Qeq QdC.
Lemma creation_output_region(h en:S)second msg f args size b(hp:word 64):mapped h ->YhzG h msg ->output_callee f size b ->reached(creation_prefix second)h(panLang.Call(Some(None,None))f args)en ->Yn en(Yac hp size) ->w2n hp<=w2n Yy ->w2n YG<=w2n(msg+n2w 32)%w/\w2n(msg+n2w 32)%w+8<=w2n hp/\w2n msg+176<=w2n hp.
Proof.
intros M(bs&pl&rows&n&bo&arr&tx&log&builder&fence&first&R&Low)Kind Visit Ptr Top.
destruct R as(q&old&fresh&warm&P&_&Cap&A&B&C&D&E&_).
assert(Init:YkB(YlB(w2n msg+176+88))h)by(exists q;split;[exact P|lia]).
assert(Obs:YiDM(panLang.Call(Some(None,None))f args)=true).
{ destruct Kind as[(_& -> &_)|(_& [(-> &_)|(-> &_)])];vm_compute;reflexivity. }
destruct(Yqf YiDM _ h en _ _(proj1 YiDN) (proj1 M)(proj2 YiDN second)Init Visit Obs)as(stop&Hp&Floor&_).
unfold Yn in Ptr;rewrite Ptr in Hp;injection Hp as<-.
assert(Sz:w2n size<=32)by(destruct Kind as[(-> &_)|(-> &_)];vm_compute;discriminate).
change(w2n Yy)with 2952790016 in*.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
unfold Yac in Floor;rewrite w2n_align in Floor.
unfold word_add in Floor;rewrite !w2n_n2w in Floor;change(w2n(n2w 7:word 64))with 7 in Floor;change(dimword 64)with 18446744073709551616 in Floor.
rewrite !N.mod_small in Floor by lia;change(2^3)with 8 in Floor.
pose proof(N.div_mod(w2n hp+(w2n size+7))8 ltac:(discriminate));lia.
Qed.
Lemma history_creation_pair(h:S)ev rec second msg watch:YhzG h msg ->w2n YG<=w2n watch ->w2n watch+8<=w2n msg+176 ->mapped h ->Scratch h ->YH ev ->w2n rec+104<=w2n ev ->Y3T(creation_prefix second)h(launch_cell h ev rec watch 0).
Proof.
intros Root Floor EndWatch M Layout Fe Gap.
apply Ygai;[exact M|].
intros k size f args x hp en b ls rt val z Fill Visit I P Cap Bound Mem Gl D B Key Enter Run.
assert(Room:w2n hp+w2n size<=w2n(Yac hp size)).
{ destruct I as((_&_&h0&fp&sp& (Hp&_) &_&Top&_) &_).
unfold Yn in P;rewrite Hp in P;injection P as ->;apply Bound;exact Top. }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(YgbW h en second _ M Layout Visit)as ScratchE.
destruct(Ygal en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind&Dest).
set(e:=set_locals ls(dec_clock en))in*.
assert(Ptr:Yn e(Yac hp size)).
{ change(Yn en(Yac hp size));unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(Post:fresh_output x z hp(Yac hp size)).
{ refine(Ygaj x e z hp size b val P Cap Room Mem Gl D B Run _).
destruct Kind as[(-> &_& ->)|(-> & [(_& ->)|(_& ->)])].
- refine(Ygak e z hp val(proj1 Me)Dest _ Run).
change(w2n hp+32<=w2n(Yac hp(n2w 32)))in Room.
change(w2n Yy)with scratchStart in Cap;lia.
- exact(Yi6r e z hp(Yac hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yac;apply aligned_align)Room Cap Dest Run).
- exact(Yi6s e z hp(Yac hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yac;apply aligned_align)Room Cap Dest Run). }
split;[exact(Yi6t x z h ev rec hp(Yac hp size)Fe Gap Post(proj1 I))|].
rewrite<-(proj2 I);unfold Yl.
rewrite(proj1 WORD_ADD_0).
destruct(proj1 I)as(_&_&h0&fp&sp& (Hp&_) &_&Top&_).
unfold Yn in P;rewrite Hp in P;injection P as ->.
destruct(creation_output_region h en second msg f args size b _ M Root Kind Visit Ptr Top)as(Lo&Hi&TopMsg).
exact(fresh_low _ _ _ _ Post _ Floor ltac:(lia)).
Qed.
Lemma history_creation_setup(owns:word 64->N->Prop)base len watch input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfB d)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yaj bs tx ->Yb5 e YcZ YcY YG ->QcMP.sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->Y7 e bs tx msg fence first owns ->owns base len ->YD base len watch ->w2n bs<=w2n watch ->w2n watch+8<=w2n msg+176 ->forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaX r ->launch_cell e ev rec watch 0 pre.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed RX Owned Cell WL WH pre r Run Flow.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
assert(Msg:YhzG e msg).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj(proj1(proj1(proj1(proj2 Seed))))Floor). }
pose proof RX as(hp0&os&fs&ws&_&_&Max&_&_&_&Mf&Fh&_).
change(w2n hp0<=scratchStart)in Max.
assert(Loc:YS2 ev watch 0)by(right;rewrite(proj1 WORD_ADD_0);lia).
refine(YiDS watch 0 start e pre e d ev rec r Loc C Root M Fr Gap _(history_creation_pair e ev rec d msg watch Msg ltac:(lia)WH M Scratch Fr Gap) (conj(proj1 Seed)eq_refl)Run Flow).
intros site f args(-> & ->)Here x p ls rt rv z At(Live&Slot0)Enter Body Fl.
destruct Seed as(I& (Idx&Target) &_).
split.
- refine(proj1(YiCj input ctxt s0 k lower a u e e ev rec YjM(Yh guestFn_op_create)site args D U P Site Rd DRun Low Fr Gap Here _ x p ls rt rv z At Live Enter Body Fl)).
intros t q vs ret Hit CallE.
exact(Yi6P start e t ev rec bs pl rows n bo arr tx log builder msg fence first site args q vs ret C Root M Fr Gap I Idx Target Hit Here CallE).
- rewrite<-Slot0.
destruct(Ysk a u e x z YjM(Yh guestFn_op_create)site _ args p ls rt rv lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
destruct(Yi6O start e x ev rec site args C Root M Fr Gap I At Here)as((Outer&Slot) &V).
pose proof(proj1(proj1(proj1(proj1 I))))as Ev.
destruct(YCl e x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(Cells&Pass).
destruct Outer as(Dom&B&Keys&Writes).
assert(Same:FLOOKUP(globals x)(strlit "ev")=FLOOKUP(globals e)(strlit "ev"))by exact(eq_trans V(eq_sym Ev)).
pose proof(proj2(YFQ ev bs pl rows n bo arr tx log builder msg fence first e x(conj Ev Idx)Keys Same Dom B(fun a A=>Writes a(or_introl A))))as Ix.
destruct(YLy 241 e e x ev bs pl rows n bo arr tx log builder msg fence first Fr eq_refl(proj1 Idx)Target(fun _=>Cells)(fun pm addr _ _=>Ymd bs tx msg fence first e x addr Pass))as(pm&key&Ptr&Safe&Old&Now&Mode).
destruct(YgiH e x ev bs tx msg fence first site args p ls rt M V At Here Enter ltac:(exists pm,key;exact(conj Ptr(conj Safe(conj Old(conj(Now eq_refl)Mode)))))Slot)as(addr&Addr&Key).
destruct(Pass owns RX)as(Y&Ry&Incl).
unfold Yl;rewrite(proj1 WORD_ADD_0).
refine(proj1(receipt_lookup_packet_watch x watch input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt rv addr D U P(reached_trans _ _ _ _ _ _ Site Rp)Lz(path_mapped _ _ _ _ M At)Enter Body Fl Floor Ix(or_introl(YwL bs tx msg fence first x addr Key(proj2(proj2 Ix))))Addr _)).
split;[reflexivity|exists Y;split;[exact Ry|split;[exact WL|exists base,len;exact(conj(Incl base len Owned)Cell)]]].
Qed.
End QcbW.
Module QcbX.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbt QWa Qbgd Qdl Qas QT Qkq Q2L QcMr Qan QaF QbQ Qap Qbl QaG Qf8 Qbo Qsl QQ Qba Qac Qw7 Qai Qaq QJ QcOd Q1j QlZ Qfz Qnu QY QN SiteTracker QG.
Open Scope N_scope.
Import QcbU QaR Qau QcbV QcbW.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Lemma creation_sender_watch(X:word 64->N->Prop)base len watch input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Y7 a bs tx msg fence first X ->X base len ->YD base len watch ->w2n bs<=w2n watch ->w2n watch+8<=scratchStart ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yby h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YF h ev ->empty_word h ->Yd5 h bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first h ev ->w2n YG<=w2n bs ->Yaj bs tx ->YJ site(strlit "get_account")args ->Yhc(before_mark gc_m1 Yby)h(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "get_account")args.
Proof.
intros Decl start builder RA Reg Word WL Below U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order Here x p ls rt r z Route(L&Seed)Enter Body Fl.
split;[exact(YiKq input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first site args Decl U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order Here x p ls rt r z Route L Enter Body Fl)|].
destruct L as(_&_&_&Index&Pack).
pose proof(Y8 _ _ _ _ Route)as At.
destruct(Yi90 h x site args(proj1 M)At Here)as(Path& ->).
pose proof(proj1 Idx)as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&Msg&First&_).
change(w2n hp<=scratchStart)in Hi.
destruct(YgjF h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)as(Clear&addr&KeyAt&Key0&_).
pose proof(Yi91 h x ev Fr Clear)as Outer.
destruct(YCl h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_&Pass).
pose proof(Ymd bs tx msg fence first h x addr Pass Key0)as Key.
pose proof Enter as(vs&Args&Lookup&_).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(Yed _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr&_).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
destruct(Ysk a u h x z gc_m1 Yby site _ sender_args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
refine(proj1(receipt_lookup_packet_watch a watch input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first sender_args p ls rt r addr Decl U P(reached_trans _ _ _ _ _ _ Site Rp)Lz Mx Enter Body Fl Floor Index(or_introl(YwL bs tx msg fence first x addr Key(proj2(proj2 Index))))Addr _)).
split;[exact Seed|exists X;split;[exact(proj1(Pack X RA))|split;[exact WL|exists base,len;exact(conj Reg Word)]]].
Qed.
Lemma creation_watch_prefix(X:word 64->N->Prop)base len watch input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Y7 a bs tx msg fence first X ->X base len ->YD base len watch ->w2n bs<=w2n watch ->w2n watch+8<=scratchStart ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yby h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YcA bs tx msg fence first h ev ->w2n YG<=w2n bs ->Yaj bs tx ->creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch h ->evaluate(before_mark gc_m1 Yby,h)=(r,t) ->YaX r ->creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch t.
Proof.
intros D start builder RA Reg Word WL Below U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow.
refine(YiiU a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below h t _ r YWW(proj1 Y48)M Fr Gap L _ Run Flow).
intros site f args Name Here;unfold YWW in Name;apply bool_decide_spec in Name;subst f.
destruct(proj1 L)as(((St&_) &_) &_&_&Ix&_).
destruct(proj1 St)as(Ev&_&Emp&_).
exact(creation_sender_watch X base len watch input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first site args D RA Reg Word WL Below U P Site R DRun Low M Fr Gap Ev Emp Ix Target Floor Order Here).
Qed.
End QcbX.
Module QcbY.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qdl QcA Quw Qji QBV Qkq Q2L Qan QaF Qap Qbl QaV QCw Qbo QaM QQ Qba Qac Qai Qaq QJ Qab Qaj QcOd QcbX Q68 Qfz QN QG QSe.
Open Scope N_scope.
Import QaR Qau QcbV.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Section LocalWrite.
Context(a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(buf msg fence first watch:word 64).
Hypothesis Below:w2n watch+8<=scratchStart.
Local Abbreviation Live:=(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch).
Lemma creation_watch_stage(en:S)p mark c yes b(s t:S)r arm:mapped en ->YH ev ->w2n rec+104<=w2n ev ->prefix_target mark[]p=Some(Seq(If c yes panLang.Skip)b) -> (forall y v,evaluate(before_mark mark p,s)=(v,y) ->YaX v ->Live y) ->Yjk YGL(YC3 arm)yes=true -> (forall u,reached Yby en yes u ->forall site f args,arm f=true ->YJ site f args ->Yhc yes u Live site f args) ->reached Yby en p s ->evaluate(p,s)=(r,t) ->Yah r ->Live t \/exists m last,reached Yby en b m/\Live m/\evaluate(b,m)=(r,last) /\Yj t=Yj last.
Proof.
intros M Fr Gap Cut Prefix L ArmSites Root Run Flow.
assert(Cases:evaluate(before_mark mark p,s)=(r,t) \/exists u last,caller_path mark(Seq(If c yes panLang.Skip)b)u p s/\ reached Yby en(Seq(If c yes panLang.Skip)b)u/\evaluate(Seq(If c yes panLang.Skip)b,u)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(Yhh _ _ _ _ Cut _ _ _ _ _ Root Run)as(u&last&Path&Site&_&Bind).
right;exists u,last;auto.
- exact(YDG _ _ _ Cut _ _ _ _ _ _ Root Run). }
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Go:YaX r)by(destruct r;[exact Flow|exact Logic.I]).
destruct Cases as[Pre|(u&last&Path&Site&Bind)];[left;exact(Prefix t r Pre Go)|].
destruct(Ykq _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfS _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Prefix pre None Exec Logic.I)as Ipre.
assert(Iu:Live u).
{ pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(YI _ _ _ _ Exec Ms)as Mp.
refine(YiiQ a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below pre u Fr Gap(eq_sym Data)_ _ Ipre).
- rewrite(proj2 Mu),(proj2 Mp);reflexivity.
- rewrite(reached_byte_order _ _ _ _ Site),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Exec)))), (reached_byte_order _ _ _ _ Root);reflexivity. }
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Arm:forall m v,evaluate(If c yes panLang.Skip,u)=(v,m) ->YaX v ->Live m).
{ intros m v E G;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:Guard;try(injection E as<- <-;cbn in G;contradiction).
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ Guard))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
- exact(YiiU a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below u m _ v arm L(path_mapped _ _ _ _ M Site)Fr Gap Iu(ArmSites u SiteB)E G).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<- <-;exact Iu. }
destruct(seq_split _ _ _ _ _ Bind)as[(m&Test&Rest)|(_&Test)].
- right;exists m,last;exact(conj(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Test)) (conj(Arm m None Test Logic.I)(conj Rest Exit))).
- left;exact(YiiQ a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below last t Fr Gap(f_equal(@Yx HostMemory.HostMemory)Exit)(f_equal memaddrs Exit)(f_equal be Exit)(Arm last r Test Go)).
Qed.
End LocalWrite.
Lemma creation_watch_first_cut(X:word 64->N->Prop)base len watch input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Y7 a bs tx msg fence first X ->X base len ->YD base len watch ->w2n bs<=w2n watch ->w2n watch+8<=scratchStart ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yby h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YcA bs tx msg fence first h ev ->w2n YG<=w2n bs ->Yaj bs tx ->creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch h ->evaluate(Yby,h)=(r,t) ->Yah r ->let P:=creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch in P t \/exists m last,reached Yby h Ygg m/\P m/\evaluate(Ygg,m)=(r,last) /\Yj t=Yj last.
Proof.
intros D start RA Reg Cell WL Below U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow.
destruct gc_cut1 as(C1&S1);rewrite S1 in C1.
refine(creation_watch_stage a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below h _ _ _ _ _ h t r(fun _=>false)M Fr Gap C1 _(proj1(proj2 Y48))_(reached_root _ _)Run Flow).
- intros y v;exact(creation_watch_prefix X base len watch input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first y v D RA Reg Cell WL Below U P Site R DRun Low M Fr Gap Target Floor Order L).
- intros x _ site f args Bad;discriminate Bad.
Qed.
Lemma creation_watch_to_nonce(X:word 64->N->Prop)base len watch input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Y7 a bs tx msg fence first X ->X base len ->YD base len watch ->w2n bs<=w2n watch ->w2n watch+8<=scratchStart ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yby h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YcA bs tx msg fence first h ev ->w2n YG<=w2n bs ->Yaj bs tx ->creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch h -> (forall m,reached Yby h Ygg m ->creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch m ->forall site f args,YI7 f=true ->YJ site f args ->Yhc(before_mark gc_m2 Ygg)m(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site f args) -> (forall x,reached Yby h gc_col x ->forall site args,YJ site(strlit "increment_nonce")args ->Yhc gc_col x(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "increment_nonce")args) ->evaluate(Yby,h)=(r,t) ->Yah r ->let P:=creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch in P t \/exists m last,reached Yby h YcK m/\P m/\evaluate(YcK,m)=(r,last) /\Yj t=Yj last.
Proof.
intros D start RA Reg Cell WL Below U P Site R DRun Low M Fr Gap Target Floor Order L Reads Inc Run Flow.
destruct(creation_watch_first_cut X base len watch input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first t r D RA Reg Cell WL Below U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow)as[Done|(m&last&Visit&Im&Rest&Exit)];[now left|].
destruct gc_cut2 as(C2&S2);rewrite S2 in C2.
destruct Y48 as(_&_&K&J).
assert(Prefix:forall y v,evaluate(before_mark gc_m2 Ygg,m)=(v,y) ->YaX v ->creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch y).
{ intros y v;exact(YiiU a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below m y _ v YI7 K(path_mapped _ _ _ _ M Visit)Fr Gap Im(Reads m Visit Im)). }
destruct(creation_watch_stage a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below h _ _ _ _ _ m last r YNK M Fr Gap C2 Prefix J ltac:(intros x A site f args Name Here;unfold YNK in Name;apply bool_decide_spec in Name;subst f;exact(Inc x A site args Here))Visit Rest Flow)as[Done|(y&z&Hit&Iy&Body&Final)].
- left;exact(YiiQ a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch Below last t Fr Gap(f_equal(@Yx HostMemory.HostMemory)Exit)(f_equal memaddrs Exit)(f_equal be Exit)Done).
- right;exists y,z;exact(conj Hit(conj Iy(conj Body(eq_trans Exit Final)))).
Qed.
End QcbY.
Module QcbZ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import QaD Qbt QSI QfZ QbZ Qas QZ QT QU Qkq Q7n QcM3 Q4t Qko Qap Qbl Qf8 QrE Qsl QQ Qhl QYW Qbr Qkm Qaq Qab QcRT QcRS QlZ Qfb Qfz QjJ QN Qau Qat SiteTracker QaT Qae QcU.
Open Scope N_scope.
Import QcbV QaR.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem creation_warm_word(X:word 64->N->Prop)base len watch(s t:S)ev bs pl rows n bo arr tx log buf msg fence first ca:let builder:=BuilderKeyBuffer buf in Y7 s bs tx msg fence first X ->X base len ->YD base len watch ->mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yl s ev 168=Yl s msg 152 ->YjZ s msg 152 ->Ya s(strlit "contract_address")ca ->Yci s bs tx msg fence first ca ->Yd5 s bs pl rows n bo arr tx log builder msg fence first ->evaluate(YsG,s)=(None,t) ->memory t watch=memory s watch.
Proof.
intros builder RX Reg Cell M Fr Ev Link Tr K Created I Run.
destruct(proj1 I)as(hp&old&fresh&warm&Ptr&Al&Lim&_).
destruct(Tr hp Ptr)as(r&Slot&Row).
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycr s ev 168 M Fr);[lia|reflexivity]).
destruct(Y9O s t ev(Yo r)ca M K Ev(conj D(eq_trans Link Slot))Run)as(en&fin&rv&Entry&Exit&Names&Tab&Key&V&SetCall).
pose proof(Yfg s en _ _ _ _ _ _ _ _ _ _ _ _ Entry I)as(Rm&Cache&Idx).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(SlotE:Yl en msg 152=Word(Yo r))by(rewrite(f_equal(fun x=>Yl x msg 152)Entry:Yl en msg 152=Yl s msg 152);exact Slot).
assert(H:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact Ptr).
pose proof(Yh6 s en hp r(f_equal memory Entry)(f_equal memaddrs Entry)(f_equal be Entry)Row)as Re.
pose proof(Yca s en bs tx msg fence first ca(Ya0 s en _ _ _ _ _ Entry)Created)as Ce.
pose proof(Yi5V en bs tx msg fence first ca hp r Ce SlotE H(proj1 Re))as Query.
pose proof(Yi6 en bs tx msg fence first _ X Rm(YhE s en _ _ _ _ _ X Entry RX))as Both.
destruct(Yi5W en fin bs tx msg fence first r hp ca(n2w 1)rv(fun b l=>YS bs pl rows n bo arr tx log builder fence first b l \/X b l)ltac:(left;left;left;left;auto)ltac:(left;left;right;auto)ltac:(left;right;auto)Me Both(or_introl SlotE)Re H Query Tab Key V SetCall)as(_&Keep&_).
rewrite(f_equal memory Exit:memory t=memory fin), <- (f_equal memory Entry:memory en=memory s).
exact(Keep base len watch(or_intror Reg)Cell).
Qed.
Lemma YiiV(X:word 64->N->Prop)base len watch(a e o s:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca site args:let builder:=BuilderKeyBuffer buf in Y7 a bs tx msg fence first X ->X base len ->YD base len watch ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yl s ev 168=Yl s msg 152 ->YjZ s msg 152 ->Ya s(strlit "contract_address")ca ->Yci s bs tx msg fence first ca ->YJ site(strlit "warm_address")args ->Yhc(before_mark gc_m2 Ygg)s(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "warm_address")args.
Proof.
intros builder RA Reg Cell M Fr Gap Link Tr K Created Here x p ls rt r z Route(L&Seed)Enter Body Fl.
split;[exact(YiL3 a e o s ev rec bs pl rows n bo arr tx log builder msg fence first ca site args M Fr Gap Link Tr K Created Here x p ls rt r z Route L Enter Body Fl)|].
destruct L as(Ix&Quiet&Words&Idx&Pack).
assert(E:x=s/\args=QSI.YnJ).
{ change(lreach(Seq YsG YSu)s site x)in Route.
destruct(YdW _ _ _ _ _ Route)as[[->_]|[L|(u&_&L)]];[contradiction Here| |].
- destruct(YeOY _ _ _ _ _ _ L)as[[-> ->]|(dst&tag&key&h&body&ls' &rt' &exn&u&sh&Eq&_)];[|discriminate Eq].
split;[reflexivity|symmetry;exact(proj2 Here)].
- exfalso;exact(Yfj _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)). }
destruct E as[-> ->].
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
destruct Enter as(vs&_&Look&_);rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
destruct(Yed _ _ _ _ _ _ _ _ Fn Look)as(addr&_&Addr& ->).
exact(Y2F(set_locals ls(dec_clock s))z ex(proj1 M)Body). }
destruct(YiL2 s z p ls rt rv M Enter Body)as(t&Run&Exit).
pose proof(proj1(proj1 Ix))as Ex.
pose proof(proj1(proj1 Ex))as Ev.
rewrite<-Seed, <- (f_equal memory Exit:memory t=memory z).
exact(creation_warm_word X base len watch s t ev bs pl rows n bo arr tx log buf msg fence first ca(proj1(Pack X RA))Reg Cell M Fr Ev Link Tr K Created Idx Run).
Qed.
End QcbZ.
Module Qcba.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbt Qbf QSI QfZ QbZ Qas QT QU Qkq Q2L Q75 Q7K Q7n Q4t QoG Qko Qan QaF Qap Qbl Qah Qf8 QaV QrE Qsl QQ QbF Qac Qai Qkm Qaq QJ Qab QcRZ QcRR QcbY QcbZ Qll QlZ Qfz QjJ QY QN SiteTracker QG.
Open Scope N_scope.
Import QaR Qau QcbV.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Import Qcak QzD QYW.
Theorem created_alive_word input ctxt s0 k sys(en z:S)ret lower bs pl rows n bo arr tx log buf msg fence first target X watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_is_account_alive)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock z ->w2n YG<=w2n bs ->Yd5 en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")target ->Yci en bs tx msg fence first target ->Y7 en bs tx msg fence first X ->tracked X bs watch ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->memory z watch=memory en watch.
Proof.
intros D start main builder Sys Visit U P Time Sponge Ix Addr Mode RX Track Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Run as Whole.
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
assert(Child:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
pose proof(Ya7 _ _ _ _ _ _ _ _ Child Whole B)as T.
pose proof(YiX en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(YlJ x bs tx msg fence first target(Yca en x _ _ _ _ _ _(Ya0 en x _ _ _ _ _ eq_refl)Mode)(proj2(proj2 I)))as(Kp&Kb).
pose proof(proj2(history_optional input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys At)U P B ltac:(lia)Sponge target(or_intror(conj Kp Kb))eq_refl(proj1 I)X(YhE en x _ _ _ _ _ X eq_refl RX))watch Track)as Mid.
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YI _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdJ _(Yb3 12)_ Check u last _(proj1 My)Rest)as Data.
exact(eq_trans(f_equal(fun g=>fst g watch)Data)Mid).
Qed.
Lemma creation_alive_watch(X:word 64->N->Prop)base len watch input ctxt s0 k lower(a u s o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Y7 a bs tx msg fence first X ->X base len ->YD base len watch ->w2n bs<=w2n watch ->w2n watch+8<=scratchStart ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Ygg s ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Y2X s ev bs tx msg fence first ca ->YJ site(strlit "is_account_alive")args ->Yhc(before_mark gc_m2 Ygg)s(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "is_account_alive")args.
Proof.
intros D start builder RA Reg Cell WL Below U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route(L0&Bundle)Enter Body Fl.
split;[exact(YiLF input ctxt s0 k lower a u s o e ev rec bs pl rows n bo arr tx log builder msg fence first ca site args D U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route L0 Enter Body Fl)|].
destruct L0 as(Ix0&Quiet&Words&Ix&Pack).
pose proof(Y8 _ _ _ _ Route)as At.
destruct(Ysk a u s x z gc_m2 Ygg site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
change(lreach(Seq YsG YSu)s site x)in Route.
destruct(YdW _ _ _ _ _ Route)as[[->_]|[L|(w&Warm&L)]].
- contradiction.
- exfalso;exact(Yfj _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QSI.YnJ Y6V)w site x)in L.
destruct(Yfy _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&fin&_&_&_&_&Rest)].
2:{ exfalso;exact(Yfj _ _ _ _ _ _ Rest Here ltac:(vm_compute;reflexivity)). }
pose proof(proj2 Here)as Eq;subst args.
destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&_&Ev&Link&Tr&K0&C0&I0&Floor&Order&_).
destruct(YZV s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)as(Names&Created&_).
assert(K:Ya w(strlit "contract_address")ca)by(unfold Ya;rewrite Names;exact K0).
destruct Enter as(vs&Args&Look&_).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yip(strlit "is_account_alive")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock w))z ex(proj1 Mx)Body). }
destruct(Yed _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QSI.YnJ extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock w))in*.
pose proof(Yfg w en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Yca w en bs tx msg fence first ca(Ya0 w en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as V.
rewrite<-Bundle.
refine(created_alive_word input ctxt s0 k a en z rv lower bs pl rows n bo arr tx log buf msg fence first ca X watch D Site Rp U P Lz Floor Index Addr Cx(YhE w en _ _ _ _ _ X eq_refl(proj1(Pack X RA)))_ Body).
split;[exact WL|exists base,len;exact(conj Reg Cell)].
Qed.
Lemma watch_to_deploy_sites(X:word 64->N->Prop)base len watch input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Y7 a bs tx msg fence first X ->X base len ->YD base len watch ->w2n bs<=w2n watch ->w2n watch+8<=scratchStart ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yby h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->w2n rec+104<=w2n ev ->Y0n h ev bs tx msg fence first ->Ya h(strlit "contract_address")ca ->Yci h bs tx msg fence first ca ->YjZ h msg 152 ->creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch h -> (forall m,reached Yby h Ygg m ->Y2X m ev bs tx msg fence first ca ->creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch m ->forall site args,YJ site(strlit "account_deployable")args ->Yhc(before_mark gc_m2 Ygg)m(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "account_deployable")args) -> (forall x,reached Yby h gc_col x ->forall site args,YJ site(strlit "increment_nonce")args ->Yhc gc_col x(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "increment_nonce")args) ->evaluate(Yby,h)=(r,t) ->Yah r ->let P:=creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch in P t \/exists m last,reached Yby h YcK m/\P m/\evaluate(YcK,m)=(r,last) /\Yj t=Yj last.
Proof.
intros D start RA Reg Cell WL Below U P Site R DRun Low M Gap Sender K Created Tr L Deploy Inc Run Flow.
pose proof Sender as(pl0&rows0&n0&bo0&arr0&log0&b0&sp0&Fr&_&_&_&Target&Floor&Order&_).
refine(creation_watch_to_nonce X base len watch input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first t r D RA Reg Cell WL Below U P Site R DRun Low M Fr Gap Target Floor Order L _ Inc Run Flow).
intros m At Im site f args Name Here.
pose proof(proj2(Yi96 input ctxt s0 k lower a u h m ev bs tx msg fence first D U P Site R DRun Low M Sender At)ca K Created Tr)as Seed.
pose proof(path_mapped _ _ _ _ M At)as Mm.
unfold YI7 in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
- apply bool_decide_spec in W;subst f.
destruct Seed as(pl1&rows1&n1&bo1&arr1&log1&b1&_&_&Link&T&Arg&C&_).
exact(YiiV X base len watch a e o m ev rec bs pl rows n bo arr tx log buf msg fence first ca site args RA Reg Cell Mm Fr Gap Link T Arg C Here).
- apply bool_decide_spec in A;subst f.
exact(creation_alive_watch X base len watch input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log buf msg fence first ca site args D RA Reg Cell WL Below U P Site(reached_trans _ _ _ _ _ _ R At)DRun Low Mm Fr Gap Seed Here).
- apply bool_decide_spec in B;subst f;exact(Deploy m At Seed Im site args Here).
Qed.
End Qcba.
Module Qcbb.
Import QcTy QaD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbt Qbf QSI QfZ QbZ Qas QT QU Qkq Q75 Q7K Q7n Q4t QoG Qan QaF Qap Qbl Qah QaE Qf8 QrE Qsl QQ QbF Qac Qai Qkm Qaq QJ QbR Qab QcRZ QcRR Qy3 QcTw QcTx Qll QlZ Qfz QjJ QY QN SiteTracker QG.
Open Scope N_scope.
Import QkF QiM Qat Qcp Qcal Qlj Qap Qab Qau Qca8 QcXJ QkD QcZt Qdv QcG QaD Qb3 Qcw Qev Qag Qb5 Qae Qzq QdZ Qaz.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbf Qas QT QU Qan QaF Qah QaE Qf8 QQ QbF Qbu Qac Qai Qaq QJ QbR Qll QY QN SiteTracker QG.
Import Q0A Qfb Qsv.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qcba QfZ QbZ QcZw.
Theorem YiiW input ctxt s0 k sys(en z:S)ret lower bs pl rows n bo arr tx log buf msg fence first target(X:word 64->N->Prop)cell dir floor packet(stop:word 64)(owns:word 64->N->Prop) :evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_is_account_alive)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock z ->w2n YG<=w2n bs ->Yd5 en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")target ->Yci en bs tx msg fence first target ->let G:=fun u=>YbK u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yav u in let R:=YfH dir(w2n arr+128)(w2n tx)X(F:=HostMemory.HostMemory)in Yg0 start main sys ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbW bs tx log bo arr floor ->w2n(YE bs)+59<=w2n tx ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) -> (forall b len,X b len ->owns b len) ->G en ->R en ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->G z/\R z.
Proof.
intros D start main builder Sys Visit U P Time Sponge Ix Addr Mode G R(out&Init&Origin)Nib Sp Pl Bounds Gap Room Sub Incl Reg Rx Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Run as Whole.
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
assert(Child:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
pose proof(Ya7 _ _ _ _ _ _ _ _ Child Whole B)as T.
pose proof(YiX en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
pose proof Bounds as(BL&JB&BA&AT&AF).
pose proof(Yvf bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns en x eq_refl Reg)as Gx.
assert(Gy:G y).
{ exact(YigI input ctxt s0 k lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x y _ target D U P Nib Sp Pl ltac:(lia)ltac:(lia) (ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Origin At))) (reached_trans _ _ _ _ _ _ Sys At)B ltac:(lia)Room Sub Gap eq_refl(or_intror(Yca en x _ _ _ _ _ _(Ya0 en x _ _ _ _ _ eq_refl)Mode)) (proj1 Gx)(proj2 Gx)). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as ->Exit.
assert(Same:Yj z=Yj last)by(subst z;reflexivity).
pose proof(YI _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdJ _(Yb3 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
assert(Dg:globals last=globals y)by exact(f_equal snd Data).
pose proof(proj1(proj1 Gy))as(top&_&_&_&H&_).
split.
- apply(Yvf bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns last z Same).
refine(Yi1D bs pl rows n bo arr tx log buf cell dir floor msg fence first packet _ owns y last top My(Sub _ _(or_intror(conj eq_refl eq_refl)))Room Dom Byte H _ _ Gy).
+intros;now rewrite Dg.
+intros q _;exact(f_equal(fun g=>fst g q)Data).
- apply(Yo8 _ _ _ _ last z Same).
destruct(evaluate_invariants _ _ _ _ B)as(Dm&_&Bt&_).
refine(YPz dir tx(w2n arr+128)X en last M Rx _(eq_trans Dom Dm) (eq_trans Byte Bt)_ _ _).
+intros h H0.
pose proof(proj1(proj1 Gx))as(hp&os&fs&wm&Ptr&_&Max&_).
change(Yn x h)in H0;unfold Yn in Ptr,H0;rewrite Ptr in H0;injection H0 as<-.
destruct(Yie(Yh guestFn_get_account_optional)x y(w2n hp)_(proj1 M)ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity) (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))B)as(q&Q&Span).
exists q;split;[unfold Yn;now rewrite Dg|exact(proj1 Span)].
+rewrite Dg;refine(Yao(strlit "bal_accounts")Yht _(Yh guestFn_get_account_optional,x)(proj1 M)_ _ _ B);vm_compute;reflexivity.
+rewrite Dg;refine(Yao(Yag false)Yht _(Yh guestFn_get_account_optional,x)(proj1 M)_ _ _ B);vm_compute;reflexivity.
+intros base len Own High _ watch Cell;rewrite<-(f_equal(fun st=>memory st watch)Same:memory z watch=memory last watch);refine(created_alive_word input ctxt s0 k sys en z ret lower bs pl rows n bo arr tx log buf msg fence first target owns watch D Sys Visit U P Time Sponge Ix Addr Mode(proj1(proj1 Reg))_ Whole).
split;[unfold YD in Cell;lia|exists base,len;exact(conj(Incl base len Own)Cell)].
Qed.
Section TrackCache.
Context(cacheTag:YfQ).
Lemma YiiX sel ws kb input ctxt s0 k lower(a u s o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca site args cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya1 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Ygg s ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Y2X s ev bs tx msg fence first ca ->Yg0 start Yz a ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbW bs tx log bo arr floor ->w2n(YE bs)+64<=w2n log ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) -> (forall b len,chosen b len ->owns b len) ->let G:=YGd bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen in YJ site(strlit "is_account_alive")args ->Yhc(before_mark gc_m2 Ygg)s(fun x=>Yrg cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel x/\G x)site(strlit "is_account_alive")args.
Proof.
intros D start builder Work Before After U P Site R DRun Low M Fr Gap Seed Under Nib Sp0 Pl Bounds KeyGap Room Cover Sub G Here x p ls rt r z Route(Live&Reg&Covered)Enter Body Fl.
split;[exact(YiSG cacheTag sel ws kb input ctxt s0 k lower a u s o e ev rec bs pl rows n bo arr tx log buf msg fence first ca site args D Work Before After U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route Live Enter Body Fl)|].
pose proof(proj1 Live)as L0.
destruct L0 as(Ix0&Quiet&Words&Ix&Pack).
pose proof(Y8 _ _ _ _ Route)as At.
destruct(Ysk a u s x z gc_m2 Ygg site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
change(lreach(Seq YsG YSu)s site x)in Route.
destruct(YdW _ _ _ _ _ Route)as[[->_]|[L|(w&Warm&L)]].
- contradiction.
- exfalso;exact(Yfj _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QSI.YnJ Y6V)w site x)in L.
destruct(Yfy _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&fin&_&_&_&_&Rest)].
2:{ exfalso;exact(Yfj _ _ _ _ _ _ Rest Here ltac:(vm_compute;reflexivity)). }
pose proof(proj2 Here)as Eq;subst args.
destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&_&Ev&Link&Tr&K0&C0&I0&Floor&Order&_).
destruct(YZV s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)as(Names&Created&_).
assert(K:Ya w(strlit "contract_address")ca)by(unfold Ya;rewrite Names;exact K0).
destruct Enter as(vs&Args&Look&_).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yip(strlit "is_account_alive")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock w))z ex(proj1 Mx)Body). }
destruct(Yed _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QSI.YnJ extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock w))in*.
pose proof(Yfg w en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Yca w en bs tx msg fence first ca(Ya0 w en _ _ _ _ _ eq_refl)Created)as Cx.
exact(YiiW input ctxt s0 k a en z rv lower bs pl rows n bo arr tx log buf msg fence first ca chosen cell dir floor packet stop owns D Site Rp U P Lz Floor Index Addr Cx Under Nib Sp0 Pl Bounds ltac:(lia)Room Cover Sub(Yvf bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns w en eq_refl Reg) (Yo8 _ _ _ _ w en eq_refl Covered)Body).
Qed.
End TrackCache.
End Qcbb.
Module Qcbc.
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
Import panSem.
Import alist.
Import panProps.
Import asm.
Import Parameters.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import SourceSemantics.
Import SourceSemantics Parameters.
Import ListNotations.
Import QaD Qbcw Qbcz Qbd2 QbZ Qbd7 QbdB Qbd6 QbA7 Qas QT QU QO1 Qan Qah Qf8 QrE QQ QbF Qac Qai QJ QgY Qab QlZ Qfb QoQ Qnu QY QN QG Qae.
Open Scope N_scope.
Import QaR QYW QzD Qb48 QcLy.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root_read:=(Yh guestFn_ws_storage_root_of).
Theorem deploy_checks_word X watch main sys input ctxt s0 k(s t:S)sp key ret lower bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start main sys ->reached main sys deploy_checks s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(deploy_checks,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n YG<=w2n bs ->Ya s(strlit "addr")key ->Yfp s bs 72 20 key ->Yd5 s bs pl rows n bo arr tx log builder msg fence first ->Y7 s bs tx msg fence first X ->tracked X bs watch ->memory t watch=memory s watch.
Proof.
intros D start builder Sys Visit U P Run Low Sp Floor Sponge Key Bk Ix RX Track.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
pose proof(proj1 Ix)as RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YgaQ _ _ _ _ _ _(reached_root _ _) (proj1 Ms)Key Run)as[Eq|(x&y&a&b&r&q&Rx&Ex&Kx&Mark&Ra&Ea&Read&Et)].
{ exact(f_equal(fun x:S=>memory x watch)Eq). }
pose proof(path_mapped _ _ _ _ Ms Rx)as Mx.
pose proof(Ycu s x _ _ _ _ _ _ _ _ _ _ _ _ Ex RM)as R.
destruct(Yf4f x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark)as(G&hp&H&Fit).
pose proof(YoZ s x bs 72 20 key Ex Bk)as Bx.
pose proof(Yga0 x y key r bs pl rows n bo arr tx log builder msg fence first Mx R Bx Kx Mark(Yfg s x _ _ _ _ _ _ _ _ _ _ _ _ Ex Ix))as Iy.
pose proof(reached_trans _ _ _ _ _ _ At Ra)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(Yi5L input ctxt s0 k a D Root)as(bs0&nib&B&Nib&Bound).
pose proof(proj1 Iy)as(h2&os&fs&warm2&HH&Align&Hi&BT&TF&FM&MF&Fh&BG&_).
rewrite(f_equal globals Ea:globals a=globals y),BG in B;injection B as<-.
unfold Yn in H,HH;rewrite H in HH;injection HH as<-.
assert(Ha:Yn a hp)by(change(Yn(Yj a)hp);rewrite Ea;exact H).
pose proof(Ya7 _ _ _ _ _ _ _ _ Ra Run Read)as Time.
set(O:=YS bs pl rows n bo arr tx log builder fence first).
set(Both:=fun b len=>O b len \/X b len).
pose proof(Yi6 x bs tx msg fence first O X R(YhE s x _ _ _ _ _ X Ex RX))as Joined.
destruct(YgZw x y key r bs pl rows n bo arr tx log builder msg fence first Mx R Bx Kx Mark Both Joined ltac:(left;left;left;left;split;reflexivity)ltac:(left;left;right;split;reflexivity)ltac:(left;right;split;reflexivity))as(Y&Keep).
assert(T:tracked Both bs watch).
{ destruct Track as(W&base&len&Reg&Cell);split;[exact W|exists base,len;exact(conj(or_intror Reg)Cell)]. }
pose proof(tracked_below y bs tx msg fence first Both hp watch Y H T)as Room.
pose proof(proj1 T)as WL.
rewrite(f_equal memory Et:memory t=memory b), <- (f_equal memory Ex:memory x=memory s), <- (Keep bs watch T), <- (f_equal memory Ea:memory a=memory y).
apply(YFt a b watch q(proj1 Ma));[|exact Read].
exact(YFE input ctxt s0 k a b hp nib watch lower q D Root Ha Hi Room Nib ltac:(lia)ltac:(lia)U P Read ltac:(lia)).
Qed.
End Qcbc.
Module Qcbd.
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
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qbt Qbcb Qbae QSI QfZ Qbcw QbZ Qas QT QU Qkq QcMC QcMJ Q75 Q7K Q7n Q4t Qko Qan Qco QaF Qap QP6 Qbl QaG Qah Qf8 QaV QrE Qsl QQ QbF Qba Qf2 Qac Qai Qbr Qkm Qaf Qaq QJ Qab Qcbc QzD QYW Q0J QcRa QcRd Qcba QcPe QlZ Qfb Qbv Qfz Qfv Qnu QjJ QY QN Qkc SiteTracker QG.
Open Scope N_scope.
Import QaR Qau QcbV.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Lemma deploy_entry:Yh guestFn_account_deployable=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.
Theorem deploy_word X watch main sys input ctxt s0 k(en z:S)sp target ret lower bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_account_deployable)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n YG<=w2n bs ->Yaj bs tx ->Ya en(strlit "addr")target ->Yci en bs tx msg fence first target ->Yd5 en bs pl rows n bo arr tx log builder msg fence first ->Y7 en bs tx msg fence first X ->tracked X bs watch ->memory z watch=memory en watch.
Proof.
intros D start builder Sys Sub U P Run Low Sp Floor Sponge Order Addr Created Ix RX Track.
pose proof(reached_trans _ _ _ _ _ _ Sys Sub)as Visit.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ C _ _ Visit)as Ce.
rewrite deploy_entry in Visit,Run,Sub.
destruct(Yfw _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(Ce),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in*end.
pose proof(Ya7 _ _ _ _ _ _ _ _ ReadSite Run Get)as Time.
pose proof(reached_trans _ _ _ _ _ _ Visit ReadSite)as Root.
pose proof(Yca en e bs tx msg fence first target(Ya0 en e _ _ _ _ _ eq_refl)Created)as CeKey.
destruct(Yi6k input ctxt s0 k e mid target lower bs pl rows n bo arr tx log builder msg fence first value D Root U P(Yfg en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)eq_refl(or_intror CeKey)Sponge Order Get ltac:(lia))as(Pass&Im&Cells&_).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
assert(Key:Ya x(strlit "addr")target)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
pose proof(Yfg mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Im)as Ixx.
pose proof(Yca e mid bs tx msg fence first target Pass CeKey)as(Al&_&Owned).
pose proof(proj2(YVb mid bs tx msg fence first target Owned Al(proj2(proj2 Im))))as Bk.
pose proof(YK9 e mid sp value(path_mapped _ _ _ _ Map Root)Sp Get)as Sx.
pose proof(Ya7 _ _ _ _ _ _ _ _ Post Run Tail)as Time2.
pose proof(Yfg en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ie.
destruct(YlJ e bs tx msg fence first target CeKey(proj2(proj2 Ie)))as(Tx&Bl).
pose proof(YhE en e _ _ _ _ _ X eq_refl RX)as RE.
pose proof(YiGO(fun _ _=>False)input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first D Root U P Get ltac:(lia)Sponge target(or_intror(conj Tx Bl))eq_refl Ie)as P1.
pose proof(history_getter_tracked input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first D Root U P Get ltac:(lia)Sponge target(or_intror(conj Tx Bl))eq_refl Ie X RE watch Track)as Held.
rewrite(f_equal memory Frame:memory z=memory last).
refine(eq_trans _ Held).
exact(deploy_checks_word X watch main sys input ctxt s0 k x last sp target ret lower bs pl rows n bo arr tx log buf msg fence first D Sys(reached_trans _ _ _ _ _ _ Sub Post)U P Tail ltac:(lia)Sx Floor Sponge Key(YoZ mid x _ _ _ _ eq_refl Bk)Ixx(YhE mid x _ _ _ _ _ X eq_refl(proj1(P1 X RE)))Track).
Qed.
Lemma creation_deploy_watch(X:word 64->N->Prop)base len watch input ctxt s0 k lower(a u s o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Y7 a bs tx msg fence first X ->X base len ->YD base len watch ->w2n bs<=w2n watch ->w2n watch+8<=scratchStart ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Ygg s ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Y2X s ev bs tx msg fence first ca ->YJ site(strlit "account_deployable")args ->Yhc(before_mark gc_m2 Ygg)s(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "account_deployable")args.
Proof.
intros D start builder RA Reg Cell WL Below U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route(L0&Bundle)Enter Body Fl.
split;[exact(YiLL input ctxt s0 k lower a u s o e ev rec bs pl rows n bo arr tx log builder msg fence first ca site args D U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route L0 Enter Body Fl)|].
destruct L0 as(Ix0&Quiet&Words&Ix&Pack).
pose proof(Y8 _ _ _ _ Route)as At.
destruct(Ysk a u s x z gc_m2 Ygg site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ Route))as Mx.
change(lreach(Seq YsG YSu)s site x)in Route.
destruct(YdW _ _ _ _ _ Route)as[[->_]|[L|(w&Warm&L)]].
- contradiction.
- exfalso;exact(Yfj _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QSI.YnJ Y6V)w site x)in L.
destruct(Yfy _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&fin&E&Call&_&_&Rest)].
+exfalso;pose proof(proj1 Here)as Bad;discriminate Bad.
+rewrite YgYy,YgZ2 in R.
pose proof(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ w _ _ _ E))as Hit.
pose proof(Ya7 _ _ _ _ _ _ _ _ Hit DRun Call)as Ck.
destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&_&Ev&Link&Tr&K0&C0&I0&Floor&Order&_).
destruct(YZV s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)as(Nw&CreatedW&Iw&_).
assert(Kw:Ya w(strlit "contract_address")ca)by(unfold Ya;rewrite Nw;exact K0).
assert(Aw:YF w ev).
{ destruct(Y9O s w ev(load_table(memory s)ev 168)ca M K0 Ev(conj(Ycr s ev 168 M Fr ltac:(lia)eq_refl)(Ybx s ev 168))Warm)as(en&endw&rv&Entry&Exit&_&_&_&_&RunW).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
unfold YF;rewrite(f_equal globals Exit:globals w=globals endw), (YXd en endw _(proj1 Me)RunW _(or_introl eq_refl)), (f_equal globals Entry:globals en=globals s);exact Ev.
}
destruct(YiLH input ctxt s0 k lower w fin b l ty val ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca D U P(reached_trans _ _ _ _ _ _ Site Hit)(YI _ _ _ _ Warm M)Floor Iw CreatedW Kw Order Aw E Call ltac:(lia))as(Active&Iq&Cq&Kq).
set(q:=set_var(strlit "alive")val(set_locals(locals w)fin))in*.
assert(Mq:mapped q)by exact(YI _ _ _ _ Call(YI _ _ _ _ Warm M)).
destruct(Yi6C ev q x site args Mq Active Rest Here)as(G&Names& ->).
destruct(YiLI q x ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca Fr Active G Names Iq Cq Kq)as(Created&K).
destruct Enter as(vs&Args&Look&_).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(Yed _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QSI.YnJ extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjH(Yh guestFn_account_deployable,set_locals ls(dec_clock x))(proj1 Mx)ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl). }
set(en:=set_locals ls(dec_clock x))in*.
pose proof(Yfg x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Yca x en bs tx msg fence first ca(Ya0 x en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as V.
destruct(Yft x ev rec(proj1(proj1 Ix0)))as(sp&Sp&Lo&Hi).
pose proof(proj1(proj1(proj1(proj1 Ix0))))as Ex.
rewrite<-Bundle.
refine(deploy_word X watch Yz a input ctxt s0 k en z sp ca rv lower bs pl rows n bo arr tx log buf msg fence first D Site Rp U P Body Lz Sp Lo Floor Order Addr Cx Index(YhE x en _ _ _ _ _ X eq_refl(proj1(Pack X RA)))_).
split;[exact WL|exists base,len;exact(conj Reg Cell)].
Qed.
Lemma watch_to_nonce_sites(X:word 64->N->Prop)base len watch input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Y7 a bs tx msg fence first X ->X base len ->YD base len watch ->w2n bs<=w2n watch ->w2n watch+8<=scratchStart ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yby h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->w2n rec+104<=w2n ev ->Y0n h ev bs tx msg fence first ->Ya h(strlit "contract_address")ca ->Yci h bs tx msg fence first ca ->YjZ h msg 152 ->creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch h -> (forall x,reached Yby h gc_col x ->forall site args,YJ site(strlit "increment_nonce")args ->Yhc gc_col x(creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch)site(strlit "increment_nonce")args) ->evaluate(Yby,h)=(r,t) ->Yah r ->let P:=creation_watch a e o ev rec bs pl rows n bo arr tx log buf msg fence first watch in P t \/exists m last,reached Yby h YcK m/\P m/\evaluate(YcK,m)=(r,last) /\Yj t=Yj last.
Proof.
intros D start RA Reg Cell WL Below U P Site R DRun Low M Gap Sender K Created Tr L Inc Run Flow.
pose proof Sender as(pl0&rows0&n0&bo0&arr0&log0&b0&sp0&Fr&_).
refine(watch_to_deploy_sites X base len watch input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first ca t r D RA Reg Cell WL Below U P Site R DRun Low M Gap Sender K Created Tr L _ Inc Run Flow).
intros m At Seed Im site args Here.
exact(creation_deploy_watch X base len watch input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log buf msg fence first ca site args D RA Reg Cell WL Below U P Site(reached_trans _ _ _ _ _ _ R At)DRun Low(path_mapped _ _ _ _ M At)Fr Gap Seed Here).
Qed.
End Qcbd.
Module Qcbe.
Import Qaz QbZ Qau QcTz Qcbd Q0o Q08 QkM Q3d QcXJ QcZt Qdv QcG QaD Qb3 Qcw Qev Qag Qb5 Qae QkD Qzq QdZ QcZw Qra.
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
Import SourceSemantics.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qbt Qbcb QSI QfZ QbZ Qas QT QU Qkq QcMC QcMJ Q75 Q7K Q7n Q4t Qan Qco QaF Qap Qbl QaG QaE QrE Qsl QQ QbF Qf2 Qac Qai Qbr Qkm Qaq QJ QbR Qab QcTt QcRa QcRd Qy3 QcTy QlZ Qfb Qbv Qfz Qnu QjJ QY QN Qkc SiteTracker QG.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma YiiY sel ws kb input ctxt s0 k lower(a u s o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca site args cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya1 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Ygg s ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Y2X s ev bs tx msg fence first ca ->Yg0 start Yz a ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbW bs tx log bo arr floor ->w2n(YE bs)+64<=w2n log ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) -> (forall b len,chosen b len ->owns b len) ->let G:=YGd bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen in YJ site(strlit "account_deployable")args ->Yhc(before_mark gc_m2 Ygg)s(fun x=>Yrg cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel x/\G x)site(strlit "account_deployable")args.
Proof.
intros D start builder Work Before After U P Site R DRun Low M Fr Gap Seed Under Nib Sp0 Pl Bounds KeyGap Room Cover Sub Extra Here x p ls rt r z Route(Live&Reg&Covered)Enter Body Fl.
split;[exact(YiSJ cacheTag sel ws kb input ctxt s0 k lower a u s o e ev rec bs pl rows n bo arr tx log buf msg fence first ca site args D Work Before After U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route Live Enter Body Fl)|].
pose proof(proj1 Live)as L0.
destruct L0 as(Ix0&Quiet&Words&Ix&Pack).
pose proof(Y8 _ _ _ _ Route)as At.
destruct(Ysk a u s x z gc_m2 Ygg site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ Route))as Mx.
change(lreach(Seq YsG YSu)s site x)in Route.
destruct(YdW _ _ _ _ _ Route)as[[->_]|[L|(w&Warm&L)]].
- contradiction.
- exfalso;exact(Yfj _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QSI.YnJ Y6V)w site x)in L.
destruct(Yfy _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&fin&E&Call&_&_&Rest)].
+exfalso;pose proof(proj1 Here)as Bad;discriminate Bad.
+rewrite YgYy,YgZ2 in R.
pose proof(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ w _ _ _ E))as Hit.
pose proof(Ya7 _ _ _ _ _ _ _ _ Hit DRun Call)as Ck.
destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&_&Ev&Link&Tr&K0&C0&I0&Floor&Order&_).
destruct(YZV s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)as(Nw&CreatedW&Iw&_).
assert(Kw:Ya w(strlit "contract_address")ca)by(unfold Ya;rewrite Nw;exact K0).
assert(Aw:YF w ev).
{ destruct(Y9O s w ev(load_table(memory s)ev 168)ca M K0 Ev(conj(Ycr s ev 168 M Fr ltac:(lia)eq_refl)(Ybx s ev 168))Warm)as(en&endw&rv&Entry&Exit&_&_&_&_&RunW).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
unfold YF;rewrite(f_equal globals Exit:globals w=globals endw), (YXd en endw _(proj1 Me)RunW _(or_introl eq_refl)), (f_equal globals Entry:globals en=globals s);exact Ev.
}
destruct(YiLH input ctxt s0 k lower w fin b l ty val ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca D U P(reached_trans _ _ _ _ _ _ Site Hit)(YI _ _ _ _ Warm M)Floor Iw CreatedW Kw Order Aw E Call ltac:(lia))as(Active&Iq&Cq&Kq).
set(q:=set_var(strlit "alive")val(set_locals(locals w)fin))in*.
assert(Mq:mapped q)by exact(YI _ _ _ _ Call(YI _ _ _ _ Warm M)).
destruct(Yi6C ev q x site args Mq Active Rest Here)as(G&Names& ->).
destruct(YiLI q x ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca Fr Active G Names Iq Cq Kq)as(Created&K).
destruct Enter as(vs&Args&Look&_).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(Yed _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QSI.YnJ extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjH(Yh guestFn_account_deployable,set_locals ls(dec_clock x))(proj1 Mx)ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl). }
set(en:=set_locals ls(dec_clock x))in*.
pose proof(Yfg x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Yca x en bs tx msg fence first ca(Ya0 x en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as V.
destruct(Yft x ev rec(proj1(proj1 Ix0)))as(sp&Sp&Lo&Hi).
pose proof(Yvf bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x en eq_refl Reg)as Re.
split.
*destruct Under as(out&Init&Path).
destruct Cx as(Al&_&X&RX&Address).
set(wide:=fun p len=>owns p len \/X p len).
pose proof(Yi6 en bs tx msg fence first owns X(proj1(proj1 Re))RX)as Both.
pose proof(YigA en bs tx msg fence first ca wide Both(or_intror Address)Al)as Query.
destruct Bounds as(BL&LB&BA&AT&AF).
destruct(YiMe _(or_introl eq_refl)input ctxt s0 k lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wide en z rv D U P Nib Sp0 Pl ltac:(lia)ltac:(lia) (ex_intro _ out(conj Init(reached_trans _ _ _ _ _ _ Path Rp)))V Body Lz Room(fun b len H=>or_introl(Cover b len H)) (ex_intro _ ca(conj Addr Query)) (YiMf _(or_introl eq_refl)en lower bs tx msg fence first wide ca Mx ltac:(left;apply Cover;left;left;left;left;auto)ltac:(left;apply Cover;left;left;right;auto)Addr Query) (conj Both(proj2(proj1 Re))) (proj2 Re))as((Tables&Cat) &Links).
exact(conj(conj(Yen z bs tx msg fence first wide owns(fun p len H=>or_introl H)Tables)Cat)Links).
*destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
refine(YPz dir tx(w2n arr+128)chosen en z Mx(Yo8 _ _ _ _ x en eq_refl Covered)_ Dom Byte _ _ _).
-- intros h H.
pose proof(proj1(proj1 Re))as(hp&os&fs&wm&Ptr&_&Max&_).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
destruct(Yie(Yh guestFn_account_deployable)en z(w2n hp)_(proj1 Mx)eq_refl eq_refl eq_refl(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Body)as(top&Pt&Span).
exists top;exact(conj Pt(proj1 Span)).
-- refine(Yao(strlit "bal_accounts")Yht _(Yh guestFn_account_deployable,en)(proj1 Mx)_ _ _ Body);vm_compute;reflexivity.
-- refine(Yao(Yag false)Yht _(Yh guestFn_account_deployable,en)(proj1 Mx)_ _ _ Body);vm_compute;reflexivity.
-- intros b0 len O High _ watch Cell.
destruct Bounds as(BL&LB&BA&AT&AF).
refine(deploy_word owns watch Yz a input ctxt s0 k en z sp ca rv lower bs pl rows n bo arr tx log buf msg fence first D Site Rp U P Body Lz Sp Lo Floor Order Addr Cx Index(proj1(proj1 Re))_).
split;[unfold YD in Cell;lia|exists b0,len;exact(conj(Sub b0 len O)Cell)].
Qed.
End TrackCache.
End Qcbe.
Module Qcbf.
Import Qan QcOd Qbo Qaj QcbQ QcbP QcbR QcbS QcbT Qcbb Qcbe QcZw Qdv Qzq QdZ Qb3 QaD QcTw Q2L QcW0 Qra.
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
Import HostMemory.
Import extra.
Import QWa QfZ Qdl Qas QT QU Qkq Q0f QcN1 QwB Q7K Qko QaF Qap Qbl QaE QaV QQ QbF Qac Qai Qaq QJ QbR Qab Q8j QcTo QcRe Qy3 QcTz QcOs QlZ QcOt Qfz QY QN SiteTracker QG Qaz.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Theorem YiiZ sel ws kb input ctxt s0 k lower(a u en o e t:S)ev rec r bs pl rows n bo arr tx log buf msg fence first ca cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya1 start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yby en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->w2n rec+104<=w2n ev ->YJh a en ev bs tx msg fence first ->Ya en(strlit "contract_address")ca ->Yci en bs tx msg fence first ca ->YjZ en msg 152 ->Yg0 start Yz a ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbW bs tx log bo arr floor ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) -> (forall b len,chosen b len ->owns b len) ->let G:=YGd bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen in YbC a log ->G en ->Yrg cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel en ->evaluate(Yby,en)=(r,t) ->Yah r ->let Q:=fun x=>Yrg cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel x/\G x in Q t \/exists m last,reached Yby en YcK m/\Q m/\evaluate(YcK,m)=(r,last) /\Yj t=Yj last/\ (exists child,YDQ m child msg) /\ (forall site args,YJ site(strlit "increment_nonce")args ->Yhc(before_mark Yp8 YcK)m Q site(strlit "increment_nonce")args).
Proof.
intros D start builder Work High Before After U P Site R Body Low M Gap Seed Arg Key Link Under Nib Front Pl Bounds Room Cover Sub G Journal Held Init Run Flow Q.
pose proof Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&sp&Fr&Ev&Emp&Idx&Target&Floor&Order&Sp&Lo&Hi&Aa&_).
assert(Sender:Y0n en ev bs tx msg fence first).
{ exists pl0,rows0,n0,bo0,arr0,log0,builder0,sp;do 10(split;[assumption|]);exact Aa. }
assert(Ready:forall w,reached Yby en Ygg w ->YiEK msg a w ev).
{ intros w At;exact(proj2(YiEM input ctxt s0 k lower a u en w ev bs tx msg fence first D U P Site R Body Low M Seed At)ca Arg Key Link). }
assert(Contract:forall branch h,reached Yby en branch h ->(branch=gc_col \/branch=YcK) ->exists child,YDQ h child msg).
{ intros branch h At Kind;refine(YiEJ msg input ctxt s0 k lower a u en h branch D U P Site R Body Low M At Kind _).
intros w s Hit Warm;exact(YiEL msg a w s ev(path_mapped _ _ _ _ M Hit)(Ready w Hit)Warm). }
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Cover;right;auto).
pose proof(Yifx bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen Owned Room)as Older.
pose proof(YiiN cacheTag sel ws kb input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log buf msg fence first cell dir floor packet stop owns chosen D Work High Before After U P Site R Body Low M Fr Gap Under Nib Front Pl Bounds Room Cover Sub)as Nonce.
destruct gc_cut1 as(C1&S1);rewrite S1 in C1.
destruct gc_cut2 as(C2&S2);rewrite S2 in C2.
destruct Y48 as(_&Short&Reads&Inc).
pose proof(YiiK cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After G Older en)as Stage.
destruct(Stage _ _ _ _ _ en t r(fun _=>false)M Fr Gap C1(fun y v=>YiiM cacheTag sel ws kb input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log buf msg fence first y v cell dir floor packet stop owns chosen D Work Before After U P Site R Body Low M Fr Gap Target Floor Order Under Nib Front Pl Bounds High Room Cover Sub Init Held)Short ltac:(intros x _ site f args Bad;discriminate Bad)(reached_root _ _)Run Flow)as[Done|(m&last&Visit&Im&Rest&Exit)];[now left|].
pose proof(proj2(Yi96 input ctxt s0 k lower a u en m ev bs tx msg fence first D U P Site R Body Low M Sender Visit)ca Arg Key Link)as ReadSeed.
pose proof(path_mapped _ _ _ _ M Visit)as Mm.
assert(Prefix:forall y v,evaluate(before_mark gc_m2 Ygg,m)=(v,y) ->YaX v ->Q y).
{ intros y v.
refine(YiiI cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After G Older m y _ v YI7 Reads Mm Fr Gap(proj1 Im) (proj2 Im)_).
intros site f args Name Here.
unfold YI7 in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
- apply bool_decide_spec in W;subst f.
destruct ReadSeed as(pl1&rows1&n1&bo1&arr1&log1&b1&_&_&L&T&K&C&_).
exact(YiiO cacheTag sel ws kb a e o m ev rec bs pl rows n bo arr tx log buf msg fence first ca site args cell dir floor packet(w2n stop-w2n packet)owns chosen Before After Mm Fr Gap L T K C ltac:(apply Cover;left;left;left;left;auto)ltac:(apply Cover;left;left;right;auto)ltac:(apply Cover;left;right;auto)Sub Here).
- apply bool_decide_spec in A;subst f.
exact(YiiX cacheTag sel ws kb input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log buf msg fence first ca site args cell dir floor packet stop owns chosen D Work Before After U P Site(reached_trans _ _ _ _ _ _ R Visit)Body Low Mm Fr Gap ReadSeed Under Nib Front Pl Bounds High Room Cover Sub Here).
- apply bool_decide_spec in B;subst f.
exact(YiiY cacheTag sel ws kb input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log buf msg fence first ca site args cell dir floor packet stop owns chosen D Work Before After U P Site(reached_trans _ _ _ _ _ _ R Visit)Body Low Mm Fr Gap ReadSeed Under Nib Front Pl Bounds High Room Cover Sub Here). }
destruct(Stage _ _ _ _ _ m last r YNK M Fr Gap C2 Prefix Inc ltac:(intros x A site f args Name Here;unfold YNK in Name;apply bool_decide_spec in Name;subst f;exact(Nonce gc_col x gc_col(or_introl(conj eq_refl eq_refl))A Journal(Contract _ _ A(or_introl eq_refl))site args Here))Visit Rest Flow)as[Done|(y&z&Hit&Iy&Tail&Final)].
- left;exact(YiiJ cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After G Older last t(YI _ _ _ _ Rest Mm)Fr Gap(f_equal(@Yx HostMemory.HostMemory)Exit) (f_equal memaddrs Exit)(f_equal be Exit)Done).
- pose proof(Contract _ _ Hit(or_intror eq_refl))as Facts.
right;exists y,z;refine(conj Hit(conj Iy(conj Tail(conj(eq_trans Exit Final)(conj Facts _))))).
exact(Nonce YcK y _(or_intror(conj eq_refl eq_refl))Hit Journal Facts).
Qed.
End TrackCache.
End Qcbf.
Module Qcbg.
Import QcW2 Qcbf QcbQ QcbP QcZw Qdv Qzq QdZ Qb3 QaD Qan QcW0 Qra.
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
Import HostMemory.
Import extra.
Import QfZ QHf QcA Quw Qas QB4 Qji QkC Qlt Qqz QT QU Qkq Q2L Q0f QwB Q8U Qli Qaw Qko QaF Qap Qbl Qah QaE QaV QCw Qbo QaM QQ Qf2 Qac Qai QgV Qaq QJ QbR Qab Qaj QcRg Qy3 QcW1 QcOg QlZ Qfz QY QN Qkc SiteTracker QG Qaz QSe Qos.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation prefix:=(before_mark Yp8 YcK).
Lemma Yiia sel ws kb input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first mark body site args cell dir floor packet bytes(owns chosen:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YJ site(strlit "child_message")args ->owns packet bytes ->w2n msg+176<=w2n packet ->let G:=YGd bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns chosen in Yhc(before_mark mark body)h(fun x=>Yrg cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel x/\G x)site(strlit "child_message")args.
Proof.
intros D start builder Before After U P Site Rd DRun Cut Fe Gap Here Owned Room G x p ls rt r z Route(State&Reg)Enter Body Fl.
split;[exact(YiW3 cacheTag sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first mark body site args D Before After U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route State Enter Body Fl)|].
pose proof(proj1 State)as Live.
destruct Live as(Ix&Quiet&Words&Idx&Pack).
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(Y8 _ _ _ _ Route)as At.
destruct(Yg4 mark _ _ _ _ _ _ _ _ Rd At Here)as(site' &R' &H').
pose proof(Yxt _ _ _ _ R')as Bound;rewrite DRun in Bound;cbn[snd]in Bound.
pose proof(YdMo start a Yz lower site' x args Map(Qaw.Yaa _ _ _ D)U P Site R' H' ltac:(lia))as Ga.
pose proof(proj1(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Site R')))as C.
destruct Enter as(vs&_&Look&_);rewrite C in Look.
destruct(YI3(dec_clock x)vs p ls rt Look)as(-> &gas&bank&Typed).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjH(Yh guestFn_child_message,set_locals ls(dec_clock x))C ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl). }
pose proof Ga as(hp&fp&sp& (_&Fp&Sp) &_&_&Floor&Order&_).
destruct(YTT(set_locals ls(dec_clock x))z fp sp gas bank rv C Sp Fp Order Typed Body)as(region&Rlo&Rhi&Outside).
destruct(Yft x ev rec(proj1(proj1 Ix)))as(q&Q&_&Cap).
rewrite Sp in Q;injection Q as<-.
destruct(YPx(set_locals ls(dec_clock x))z fp sp rv C Sp Fp Order Body)as(m&_&_&_&Gm).
change(globals z=globals x|+ (strlit "scratch_ptr",ValWord m))in Gm.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
assert(Keep:forall b,w2n b+8<=scratchStart ->memory z b=memory x b).
{ intros b L;apply Outside;left;lia. }
refine(Yifx bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns chosen Owned Room x z(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Site R'))Dom Byte _ Keep Reg).
intros key I;rewrite Gm,FLOOKUP_UPDATE;vm_compute in I;repeat destruct I as[<-|I];try contradiction;reflexivity.
Qed.
Theorem Yiib sel ws kb input ctxt s0 k lower(a u en o e t:S)ev rec r bs pl rows n bo arr tx log buf msg fence first ca cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya1 start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yby en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->w2n rec+104<=w2n ev ->YJh a en ev bs tx msg fence first ->Ya en(strlit "contract_address")ca ->Yci en bs tx msg fence first ca ->YjZ en msg 152 ->Yg0 start Yz a ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbW bs tx log bo arr floor ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) -> (forall b len,chosen b len ->owns b len) ->let G:=YGd bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen in YbC a log ->G en ->Yrg cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel en ->evaluate(Yby,en)=(r,t) ->Yah r ->let Q:=fun x=>Yrg cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel x/\G x in Q t \/exists h z w last v,reached Yby en YcK h/\Q h/\Yj t=Yj z/\ evaluate(YcK,h)=(r,z) /\reached YcK h YhP w/\Q w/\ evaluate(YhP,w)=(v,last) /\Yj t=Yj last/\ ((v=None/\r=Some(panSem.Return(ValWord(n2w 1)))) \/ (v=r/\exists err,r=Some(Exception(strlit "EvmErr")err))).
Proof.
intros D start builder Work High Before After U P Site R DRun Low Me Gap Seed Arg Key Link Under Nib Front Pl Bounds Room Cover Sub G Journal Held Init Run Flow Q.
pose proof Seed as(_&_&_&_&_&_&_&_&Fr&_).
destruct(YiiZ cacheTag sel ws kb input ctxt s0 k lower a u en o e t ev rec r bs pl rows n bo arr tx log buf msg fence first ca cell dir floor packet stop owns chosen D Work High Before After U P Site R DRun Low Me Gap Seed Arg Key Link Under Nib Front Pl Bounds Room Cover Sub Journal Held Init Run Flow)as[Done|(h&z&At&Bank&Rest&Exit&Info&Inc)];[now left|].
pose proof(path_mapped _ _ _ _ Me At)as Mh.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Cover;right;auto).
pose proof(Yifx bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen Owned Room)as Older.
assert(Check:forall pre v,evaluate(prefix,h)=(v,pre) ->YaX v ->Q pre).
{ intros pre v Prefix Good.
refine(YiiI cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After G Older h pre _ v YPf YiDm Mh Fr Gap(proj1 Bank) (proj2 Bank)_ Prefix Good).
intros site f args Name Here;unfold YPf,YNK in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
- exact(Inc site args Here).
- exact(Yiia sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first Yp8 YcK site args cell dir floor packet(w2n stop-w2n packet)owns chosen D Before After U P Site(reached_trans _ _ _ _ _ _ R At)DRun Low Fr Gap Here Owned Room). }
assert(Cases:evaluate(prefix,h)=(r,z) \/exists w last,caller_path Yp8(Seq YhP(panLang.Return(panLang.Const(n2w 1))))w YcK h/\ reached Yby en(Seq YhP(panLang.Return(panLang.Const(n2w 1))))w/\ evaluate(Seq YhP(panLang.Return(panLang.Const(n2w 1))),w)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(Yhh _ _ _ _ sc_cut _ _ _ _ _ At Rest)as(w&last&Path&Visit&_&Bind).
right;exists w,last;auto.
- exact(YDG _ _ _ sc_cut _ _ _ _ _ _ At Rest). }
destruct Cases as[Early|(w&last&Path&Visit&Bind)].
{ left;assert(Go:YaX r)by(destruct r;[exact Flow|exact Logic.I]).
exact(YiiJ cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After G Older z t(YI _ _ _ _ Rest Mh)Fr Gap(f_equal(@Yx HostMemory.HostMemory)Exit)(f_equal memaddrs Exit)(f_equal be Exit)(Check z r Early Go)). }
destruct(Ykq _ _ _ _ _ Path _ _ Bind)as(z' &Back&Final);rewrite Rest in Back;injection Back as<-.
destruct(YfS _ _ _ _ _ Path)as(pre&Exec&Data).
assert(Iw:Q w).
{ destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
refine(YiiJ cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After G Older pre w(YI _ _ _ _ Exec Mh)Fr Gap(eq_sym Data)_ _(Check pre None Exec Logic.I)).
- rewrite Dom,(proj2 Mh),(proj2(path_mapped _ _ _ _ Me Visit));reflexivity.
- rewrite Byte,(reached_byte_order _ _ _ _ Visit),(reached_byte_order _ _ _ _ At);reflexivity. }
pose proof(reached_child _ _ _ _ _ _(cut_path_reaches _ _ _ _ _ Path)(seq_left_run _ _ _))as Call.
right;exists h,z,w.
destruct(seq_split _ _ _ _ _ Bind)as[(m&Test&Ret)|(_&Test)].
- exists m,None;refine(conj At(conj Bank(conj Exit(conj Rest(conj Call(conj Iw(conj Test _))))))).
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;destruct(_<=?_)in Ret;injection Ret as<- <-;try contradiction Flow;split;[exact(eq_trans Exit Final)|left;auto].
- exists last,r;refine(conj At(conj Bank(conj Exit(conj Rest(conj Call(conj Iw(conj Test(conj(eq_trans Exit Final)_)))))))).
right;split;[reflexivity|].
destruct r as[[| | | |ret|tag err|evt]|];try contradiction.
+exfalso;exact(YiDn w last ret Test).
+change(tag=strlit "EvmErr")in Flow;subst tag;exists err;reflexivity.
Qed.
End TrackCache.
End Qcbg.
Module Qcbh.
Import QaD Qra QcP.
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
Import alist.
Import extra.
Import Qlu Qbdc QCm QTg QbdJ QbdI QbdE QEF QcMM Qan Qap QbD QaE QcB QQ Qac Qfb QoQ QN Qae Qar Qad.
Open Scope N_scope.
Import QkF QiM Qat QcaS QcZw QcaU Qas Qab QJ QN.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Packet.
Context(e:S) (ev rec bs pl rows n bo arr tx log msg fence first:word 64).
Variable ws kb buf:word 64.
Variable sel:word 64->N->Prop.
Variable watch:word 64.
Context(cell dir packet:word 64)(floor bytes:N)(owns chosen:word 64->N->Prop).
Let Reg:=YGd bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns chosen.
Definition Yiic(x:S):= (((Ylt e x ev ev ev ev ev ev rec watch/\ (YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb sel/\QcP.account_snapshot e x bs tx/\Yigo Reg x)) /\ Yad x ev/\YZ x) /\record_words e x rec).
  Lemma Yiid second early: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n bs<=w2n arr+128 ->w2n rec<=w2n watch ->mapped e ->Yb5 e YcZ YcY YG ->w2n YG<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Y3T(creation_cut early second)e(Yiic).
Proof.
intros Sub Low Level M Layout Floor Fe Gap Front Before After.
apply Ygai;[exact M|].
intros k size f args x hp en b ls rt val z Fill Visit I P Cap Bound Mem Gl D B Key Enter Run.
assert(Room:w2n hp+w2n size<=w2n(Yac hp size)).
{ destruct I as(((_&_) &_&h0&fp&sp& (Hp&_) &_&Top&_) &_).
unfold Yn in P;rewrite Hp in P;injection P as ->;apply Bound;exact Top. }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
enough(Out:fresh_output x z hp(Yac hp size)).
{ destruct I as((((_&Cell) &Ix&Snap&Del) &Buf&Ga) &Words).
destruct(YgZh x z hp _ ev rec Out Fe Gap e watch Level Cell Buf Ga)as(Cz&Bz&Az&Wz).
assert(Iz:YcU cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ destruct Out as[H T Al Span G Dom Byte Keep High].
refine(YGn cacheTag x z hp _ bs pl rows n bo arr tx log buf msg fence first ws kb sel H T Al Span Dom Byte _ Before After _ Ix).
- intros key A;apply G;cbn in A;repeat destruct A as[<-|A];try contradiction;discriminate.
- intros q Lo End;apply Keep;lia. }
assert(Empty:Qlu.Yfz e z ev ev ev ev ev).
{ intros y(_&_&_&_&_&_&_&Bad&_);lia. }
assert(Sz:QcP.account_snapshot e z bs tx).
{ destruct Out as[H T Al Span G Dom Byte Keep High].
refine(Ych e x z bs tx Snap(YiRh cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel x z hp Ix H Dom Byte _)).
intros q Lo End;apply Keep;lia. }
assert(Next:Reg z).
{ destruct Del as(y&My& (Gy&Dy&By&Wy) &Init).
destruct Out as[H T Al Span G Dom Byte Keep High].
refine(Yigl y z bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp _ chosen My Sub Low _ Init T Al Span _ _ _ _).
- unfold Yn in*;now rewrite<-Gy.
- intros key A;rewrite<-Gy;apply G;cbn in A;repeat destruct A as[<-|A];try contradiction;discriminate.
- now rewrite Dom,Dy.
- now rewrite Byte,By.
- intros q Lo End;rewrite Keep,Wy;try reflexivity;change(w2n Yy)with scratchStart in Span;lia. }
pose proof(YI _ _ _ _ Run Me)as Mz.
refine(conj(conj(conj(conj Empty Cz)(conj Iz(conj Sz(Yigp Reg z Mz Next))))(conj Bz Az))_).
intros i L;exact(eq_trans(Wz i L)(Words i L)). }
pose proof(YgbW e en second _ M Layout(YgaX early second e en f args Visit))as ScratchE.
destruct(Ygal en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind&Dest).
set(entry:=set_locals ls(dec_clock en))in*.
refine(Ygaj x entry z hp size b val P Cap Room Mem Gl D B Run _).
assert(Ptr:Yn entry(Yac hp size)).
{ change(Yn en(Yac hp size));unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct Kind as[(-> &_& ->)|(-> & [(_& ->)|(_& ->)])].
- refine(Ygak entry z hp val(proj1 Me)Dest _ Run).
change(w2n hp+32<=w2n(Yac hp(n2w 32)))in Room.
change(w2n Yy)with scratchStart in Cap;lia.
- exact(Yi6r entry z hp(Yac hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yac;apply aligned_align)Room Cap Dest Run).
- exact(Yi6s entry z hp(Yac hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yac;apply aligned_align)Room Cap Dest Run).
Qed.
End Packet.
End TrackCache.
End Qcbh.
Module Qcbi.
Import Qra.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlu QCm QBv QbcG QbdE Qdl QL7 Qas QcMP Qap QaE QaV Qfp Qpf QQ Qbu Qaq QJ Qab QYe QcRJ QcW4 QcW3 QlZ QyE QcRI Qfb Qsv QN QG Qa7.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import QcW5 Qcbh QcZw QcaU QQ.
Lemma Yiie sel ws kb(start e x z:S)site ev rec args p ls rt r q bs pl rows n bo arr tx log msg fence first buf cell dir floor packet bytes(owns chosen:word 64->N->Prop):owns packet bytes ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->panSem.code start=Yi ->reached QG.entry_call start site x ->YJ site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->Ye0 ev rec q ->Yiic cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf sel q cell dir packet floor bytes owns chosen x ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Yiic cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf sel q cell dir packet floor bytes owns chosen z.
Proof.
intros Owned Room Before After Cs Root Here Mx Fr Gap Clear((((_&Cell) &Bundle&Snap&Del) &Buf&Ga) &Words)Enter Body Fl.
set(Reg:=YGd bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns chosen).
pose proof(Yigq Reg(Yify bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns chosen Owned Room)x Del)as Live.
destruct(YiVj x ev rec 88 Fr Gap(proj1 Cell)eq_refl)as(_&_&_&_&Slot).
assert(Id:Yfz x x bs tx msg fence first).
{ intros own R;exists own;split;auto. }
destruct(Yifz bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns chosen Owned Room cacheTag start x z x ev rec ws kb sel site args p ls rt r Cs Root Here Mx Fr Gap Enter Body Fl Before After(conj(conj(conj(conj Id Slot)(conj Bundle(fun _ _=>eq_refl)))(conj Buf Ga))(fun _ _=>eq_refl)))as(_&Next).
assert(Empty:Yfz e x ev ev ev ev ev).
{ intros y(_&_&_&_&_&_&_&Bad&_);lia. }
destruct(expand_create_bundle cacheTag sel ws kb start e x z site ev rec args p ls rt r q bs pl rows n bo arr tx log msg fence first buf Before After Cs Root Here Mx Fr Gap Clear(conj(conj(conj(conj Empty Cell)(conj Bundle Snap))(conj Buf Ga))Words)Enter Body Fl)as(((Watch&Pin&Step) &Placed) &Rec).
exact(conj(conj(conj Watch(conj Pin(conj Step(Yigp Reg z(YI _ _ _ _ Body Mx)(Next Live)))))Placed)Rec).
Qed.
End TrackCache.
End Qcbi.
Module Qcbj.
Import Qan QP6 QcaL Q0J Qaz QfZ QcaE QcZt Qdv QcG Qzq Qb3 QaD QdZ QcaF QcaH QcZw QcXJ QkD QiM QKi QaF Qae Qfb Qau Qag Qev Qb5 Qat.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QfZ Qdl Qas QT QoG QaF Qap QaE Qf8 Qpf Qsl QQ Qac QUq QYI QSU Qai Qaq QJ QbR Qab Qll QZX Qfb QY QN QG Qak.
Open Scope N_scope.
Import QkF QiM Qat QBv Qdl Qas QT QcMG QcMF QcML QcMP QoG Qan QaF Qap QaE Qf8 Q6b Qsl QQ Qba Qac QWL Qai Qaq QJ QbK QbR QcW3 QlZ QY QN QG Qak.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import QcW4 Qcbh QcaU Qdv.
Lemma Yiif X q ws kb input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first buf site args cell dir floor packet(stop:word 64)(owns sel:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya1 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh guestFn_op_create)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yaj bs tx ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->w2n rec<=w2n q ->YJ site(strlit "get_account")args ->Yg0 start Yz a ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbW bs tx log bo arr floor ->w2n(YE bs)+64<=w2n log ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) -> (forall b len,sel b len ->owns b len) ->let G:=YGd bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns sel in YcR(creation_prefix false)e(Yiic cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf X q cell dir packet floor(w2n stop-w2n packet)owns sel)site(strlit "get_account")args.
Proof.
intros D start builder Work Before After U P Site Rd DRun Low M Fr Gap Floor Order Scan Level Here(out&Init&Path)Nib Sp Pl Bounds KeyGap Room Cover Sub G x p ls rt r z At((( (Watch&Cell) &Seed&Snap&Del) &Buf&Ga) &Words)Enter Body Fl.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Cover;right;auto).
destruct(YiW7 cacheTag X q ws kb input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf site args D Work Before After U P Site Rd DRun Low M Fr Gap Floor Order Scan Level Here x p ls rt r z At(conj(conj(conj(conj Watch Cell)(conj Seed Snap))(conj Buf Ga))Words)Enter Body Fl)as(((WatchZ&Pin&Step) &Placed) &Rec).
destruct(Yigq G(Yify bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns sel Owned Room)x Del)as(Reg&Covered).
destruct Scan as(Ie& (Idx&Target) &_).
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(Ysk a u e x z YjM(Yh guestFn_op_create)site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Time&Rp).
destruct(Yi6p start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt C Root M Fr Gap Ie Idx Target At Here Enter)as(key&Addr&Key&Phase).
destruct(Yi6O start e x ev rec site args C Root M Fr Gap Ie At Here)as(((Dom&Byte&Keys&Writes) &Slot) &V).
pose proof(proj1(proj1(proj1(proj1 Ie))))as Ev.
assert(SameEv:FLOOKUP(globals x)(strlit "ev")=FLOOKUP(globals e)(strlit "ev"))by exact(eq_trans V(eq_sym Ev)).
pose proof(proj2(YFQ ev bs pl rows n bo arr tx log builder msg fence first e x(conj Ev Idx)Keys SameEv Dom Byte(fun a A=>Writes a(or_introl A))))as Index.
destruct Enter as(vs&_&L&_);pose proof L as Lg;rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YpA(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yip(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
set(c:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Into.
pose proof(YiX x c _ _ _ _ _ _ _ _ _ _ _ _ Index eq_refl eq_refl eq_refl)as Ic.
pose proof(YI _ _ _ _ Body Mx)as Mz.
refine(conj(conj(conj WatchZ(conj Pin(conj Step(Yigp G z Mz _))))Placed)Rec).
pose proof Bounds as(BL&LB&BA&AT&AF).
pose proof(Yvf bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x c eq_refl Reg)as Re.
split.
+refine(Yigc bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns Cover input ctxt s0 k lower D U P Nib Sp Pl ltac:(lia)ltac:(lia)Room ltac:(lia)c z rv key _ Body Time Addr Key Re).
exists out;exact(conj Init(reached_trans _ _ _ _ _ _ Path Rp)).
+pose proof(history_getter_tracked input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first D Into U P Body Time Floor key(YwL bs tx msg fence first c key Key(proj2(proj2 Ic)))Addr Ic owns(proj1(proj1 Re)))as Frozen.
destruct(evaluate_invariants _ _ _ _ Body)as(DomainZ&_&ByteZ&_).
refine(YPz dir tx(w2n arr+128)sel c z Mx(Yo8 _ _ _ _ x c eq_refl Covered)_ DomainZ ByteZ _ _ _).
*intros h H.
pose proof(proj1(proj1 Re))as(hp&os&fs&wm&Ptr&_&Max&_).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
destruct(YfYp c z(w2n hp)rv(proj1 Mx) (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Body)as(topZ&Q&Span).
exists topZ;exact(conj Q(proj1 Span)).
*refine(Yao(strlit "bal_accounts")Yht _(Yh guestFn_get_account,c)(proj1 Mx)_ _ _ Body);vm_compute;reflexivity.
*refine(Yao(Yag false)Yht _(Yh guestFn_get_account,c)(proj1 Mx)_ _ _ Body);vm_compute;reflexivity.
*intros b len O LowZ _ addr CellZ;apply Frozen;split;[unfold YD in CellZ;lia|exists b,len;exact(conj(Sub b len O)CellZ)].
Qed.
End TrackCache.
End Qcbj.
Module Qcbk.
Import Qra QcP.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlu QCm QBv QbcG QbdE Qdl QL7 Qas QcMP Qli Qaw QdX QdM Qan QaF Qap QbD Qah QaE Qfp QbFL QcB Q6b Qbo QrE Qpf Qql QQ Qba Qbu Qac Qai QJ QbR Qab Qaj QYe QcRJ QcW4 QcW3 QlZ QyE QcRI Qfb Qsv QY QN QG QpF Qar Qa7.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import Qcbh Qcbi Qcbj QcaU QcZw Qdv Qzq QdZ Qb3 QaD Qaz.
Lemma Yiig X ws kb input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first buf d cell dir floor packet(stop:word 64)(owns sel:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya1 start ws ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YcU cacheTag e bs pl rows n bo arr tx log buf msg fence first ws kb X ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfB d)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yaj bs tx ->Yb5 e YcZ YcY YG ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->Yg0 start Yz a ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbW bs tx log bo arr floor ->w2n(YE bs)+64<=w2n log ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) -> (forall b len,sel b len ->owns b len) ->let G:=YGd bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns sel in G e ->forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaX r ->forall q,Ye0 ev rec q ->Yfq ev rec q ->cellP e ev rec q(memory e q) ->Yiic cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf X q cell dir packet floor(w2n stop-w2n packet)owns sel pre.
Proof.
intros D start builder Work Front Before After Bundle U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed Under Nib Sp Pl Bounds KeyGap Room Cover Sub G Reg pre r Run Flow q Clear Hand Cell.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
pose proof(proj1(proj2(proj2 Clear)))as Level.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Cover;right;auto).
assert(Sub0:forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->owns b len)by(intros;apply Cover;now left).
assert(LowArr:w2n bs<=w2n arr+128)by(destruct Bounds as(A&B&L&_);lia).
set(Layout:=fun x:S=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X/\QcP.account_snapshot e x bs tx/\Yigo G x).
assert(Shift:forall x z,Ypn x z ev ->Layout x ->Layout z).
{ intros x z D0(Old&Snap&Del);split.
- exact(YtI cacheTag x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(proj1 D0)Old).
- split;[|exact(Yigr G x z(proj1 D0)Del)].
destruct D0 as((_&Dom&Byte&Below) &_).
exact(Ych e x z bs tx Snap(Y3W cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x z Old Dom Byte Below)). }
refine(YgaY e ev ev ev ev ev ev rec q Fr Gap Clear Hand Layout Shift e false d M _(Yiid cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf X q cell dir packet floor(w2n stop-w2n packet)owns sel d false Sub0 LowArr Level M Scratch Floor Fr Gap Front Before After)e r pre(reached_root _ _)_ Run Flow).
- intros site f args[->|(-> & ->)]Here.
+intros x p ls rt rr z At I Enter Body Fl.
destruct(Yg4 YjM _ _ _ _ _ _ _ _ Root At Here)as(w&V&Hw).
exact(Yiie cacheTag X ws kb start e x z w ev rec args p ls rt rr q bs pl rows n bo arr tx log msg fence first buf cell dir floor packet(w2n stop-w2n packet)owns sel Owned Room Before After C V Hw(path_mapped _ _ _ _ M At)Fr Gap Clear I Enter Body Fl).
+exact(Yiif cacheTag X q ws kb input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf site args cell dir floor packet stop owns sel D Work Before After U P Site Rd DRun Low M Fr Gap Floor Order Seed Level Here Under Nib Sp Pl Bounds KeyGap Room Cover Sub).
- destruct Seed as((_&Buf&Ga) & (Ix&_) &_).
assert(Empty:Yfz e e ev ev ev ev ev).
{ intros y(_&_&_&_&_&_&_&Bad&_);lia. }
exact(conj(conj(conj(conj Empty Cell)(conj Bundle(conj(Yjc e bs tx)(Yigp G e M Reg))))(conj Buf Ga)) (fun _ _=>eq_refl)).
Qed.
Lemma Yiih sel ws kb root stack tail l input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first buf d cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya1 start ws ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YcU cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfB d)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->Yj e=Yj a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->YZ a ->Yad a ev ->YfM a bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first a ev ->Yg0 start Yz a ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbW bs tx log bo arr floor ->w2n(YE bs)+64<=w2n log ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) -> (forall b len,chosen b len ->owns b len) ->let G:=YGd bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen in G e ->forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaX r ->YcU cacheTag pre bs pl rows n bo arr tx log buf msg fence first ws kb sel/\QcP.account_snapshot a pre bs tx/\G pre.
Proof.
intros D start builder Work Front Before After Bundle U P Site Handler Body Low Ea Nest X Arena Pb(Floor&Order&Ix&_)Target Under Nib Sp Pl Bounds KeyGap Room Cover Sub G Reg pre r Run Flow.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 X)as Ex.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yaa _ _ _ D);reflexivity. }
pose proof(YG8 start a Yz M Base ltac:(vm_compute;reflexivity)Site)as Scratch.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
assert(ScratchE:Yb5 e YcZ YcY YG).
{ unfold Yb5;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yx HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
assert(Seed:sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e).
{ exact(conj I(conj(conj(Yfg a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (Yfh bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))). }
destruct(YkK e ev rec 112 Fr Gap(proj1(proj1 I))eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Cls:Ye0 ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Alias;apply Qa7.YdI in Alias;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(Yiig sel ws kb input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf d cell dir floor packet stop owns chosen D Work Front Before After(pinned_frame cacheTag a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Ea Bundle)U P Site Handler Body Low Me Fr Gap Floor Order ScratchE Seed Under Nib Sp Pl Bounds KeyGap Room Cover Sub Reg pre r Run Flow _ Cls Hand Cell)as(((_&Stored&Snap&Del) &_) &_).
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Cover;right;auto).
split;[exact Stored|split].
- exact(Ych a e pre bs tx(Yej a a e bs tx Ea(Yjc a bs tx))Snap).
- exact(Yigq G(Yify bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen Owned Room)pre Del).
Qed.
End TrackCache.
End Qcbk.
Module Qcbl.
Import Qcaw QcOi Qb4 Qb1 QwK Qkc Qcbg Qcbk QcZw QcZt QkD Qdv Qzq QdZ Qb3 QaD Qbya QbnH QcP Qra.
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
Import HostMemory.
Import extra.
Import QXZ QfZ Qyi QGR Qdl QEF QHf Qas QZ QU Qkq Q8V Q0f QVx QdM Qko Qan QaF QbD Qah QGj QaE QaV Qfp QRF Qbo Qs4 QrE Qpf QQ Qbu Qac Qai QJ QbR Qab Qaj Q91 QcRM Qy3 QcW2 Q1j QcW5 Qru QlZ Qzi Q4P Qfb Qey QY QN QG Qaz QpF Qar.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma Yiii sel ws kb root stack tail l input ctxt s0 k lower(a u e t:S)ev rec bs pl rows n bo arr tx log msg fence first buf d r cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya1 start ws ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YcU cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->w2n(YE bs)+64<=w2n log ->YbC a log ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfB d)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->Yj e=Yj a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->YZ a ->Yad a ev ->YfM a bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first a ev ->Ycx a bs tx msg fence first((ev,rec)::tail) ->YKs d e ev rec ->evaluate(YfB d,e)=(r,t) ->Yah r -> (forall en,reached(YfB d)e Yby en ->YJh a en ev bs tx msg fence first/\ exists ca,Ya en(strlit "contract_address")ca/\Yci en bs tx msg fence first ca/\YjZ en msg 152) ->Yg0 start Yz a ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbW bs tx log bo arr floor ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) -> (forall b len,chosen b len ->owns b len) ->let Reg:=YGd bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen in Reg e ->Reg t/\Ycs t.
Proof.
intros D start builder Work Front Before After Bundle High Journal U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain Ctx Run Flow Sender Under Nib Sp Pl Bounds Room Cover Sub Reg Held.
pose proof Ctx as(_&_&Setup).
assert(Shift:forall x y,Yj y=Yj x ->Reg x ->Reg y).
{ intros x y Eq(R&C).
exact(conj(Yvf bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x y Eq R) (Yo8 _ _ _ _ x y Eq C)). }
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(Yiih cacheTag sel ws kb root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf d cell dir floor packet stop owns chosen D Work Front Before After Bundle U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Under Nib Sp Pl Bounds High Room Cover Sub Held)as EarlyB.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
assert(Place:forall x:S,YaE x ev rec ->Ycs x).
{ intros x St;destruct(Yft x ev rec St)as(sp&_&L&H).
exists ev,rec;exact(conj Fr(conj(N.le_trans _ _ _ L H)(conj Gap(proj1 St)))). }
assert(ErrStack:forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycs t).
{ intros ex E0.
destruct(YiDz input ctxt s0 k lower a u e t d ev rec r D U P Site Handler Body Low Me Fr Gap Ctx Run Flow)as[(((St&_) &_) &_)|((val&H) &_)].
- exact(Place t St).
- congruence. }
pose proof(YiKm root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain)as Prefix.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/ (exists ex,r=Some(Exception(strlit "EvmErr")ex))).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- left;exists ret;reflexivity.
- change(tag=strlit "EvmErr")in Flow;subst tag;right;exists ex;reflexivity. }
destruct(YRt e t d r Me Shape Run)as[(ex&Early)|(pre&caller&ls&rt&mid&Pre&Data&Path&Enter&At&Outcome)].
- split;[exact(proj2(proj2(EarlyB t _ Early eq_refl)))|].
destruct(Setup t _ Early eq_refl)as(((St&_) &_) &_);exact(Place t St).
- destruct(Prefix pre None Pre Logic.I)as(Fields&Cells&Words&Ix&Pass).
set(en:=set_locals ls(dec_clock caller))in*.
destruct(YVN d e en(proj1 Me)At)as(z&Exec&Eq).
rewrite Pre in Exec;injection Exec as<-.
assert(C:YOc a en ev).
{ intros c q Fr0 Gap0 Cl Hand Cell.
exact(cellP_data pre en _ _ _ _(f_equal(@Yx HostMemory.HostMemory)Eq)(Cells c q Fr0 Gap0 Cl Hand Cell)). }
assert(W:record_words e en rec).
{ intros i Hi;unfold Yl;rewrite(f_equal memory Eq:memory en=memory pre);exact(Words i Hi). }
pose proof(Yfg pre en _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix)as Index.
pose proof(YiS a pre en _ _ _ _ _ _ Pass(Ypf pre en _ _ _ _ _ _ Eq))as Pn.
destruct(EarlyB pre None Pre Logic.I)as(Bpre&Spre&Gpre).
pose proof(pinned_frame cacheTag pre en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Bpre)as Ben.
pose proof(Yej a pre en bs tx Eq Spre)as Sen.
assert(Step:forall rr,evaluate(Yby,en)=(rr,mid) ->Yah rr ->Reg mid/\ (YaE mid ev rec \/ ((rr=Some(panSem.Return(ValWord(n2w 1))) /\Ycs mid) \/exists ex,rr=Some(Exception(strlit "EvmErr")ex)))).
{ intros rr BodyRun Good.
destruct(Setup pre None Pre Logic.I)as((Banks&Buffer&_) &Entry).
assert(Init:YsK a e e ev rec bs pl rows n bo arr tx log builder msg fence first en).
{ refine(conj(Yho e pre en ev rec Eq(conj Banks Buffer))(conj _(conj W(conj Index Pn)))).
intros c q Fr0 G Cl Hand _;exact(C c q Fr0 G Cl Hand). }
destruct(Sender en At)as(Seed&ca&Arg&Key&Link).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(reached_trans _ _ _ _ _ _ Handler At)as Rh.
destruct(Yiib cacheTag sel ws kb input ctxt s0 k lower a u en e e mid ev rec rr bs pl rows n bo arr tx log buf msg fence first ca cell dir floor packet stop owns chosen D Work High Before After U P Site Rh Body Low Men Gap Seed Arg Key Link Under Nib Sp Pl Bounds Room Cover Sub Journal(Shift pre en Eq Gpre) (conj Init(conj Ben Sen))BodyRun Good)as[(((((St&_) &_) &_) &_) &Done)|(h&z&w&last&v&V&Live&Zframe&Rest&Call&Iw&Test&Exit&Cases)].
{ exact(conj Done(or_introl St)). }
assert(F:YrA rr).
{ destruct Cases as[(_&Ret)|(_&Err)];[left;eexists;exact Ret|now right]. }
pose proof(YiEX input ctxt s0 k lower a u en h w z ev rec rr bs tx msg fence first ca D U P Site Rh Body Low Men Gap Seed Arg Key Link V(proj1(proj1(proj1(proj1(proj1 Live)))))Call Rest F)as Launch.
assert(ChildCase:v=None \/exists ex,v=Some(Exception(strlit "EvmErr")ex)).
{ destruct Cases as[(-> &_)|(-> &Err)];auto. }
destruct(YihL cacheTag sel ws kb input ctxt s0 k lower a u w last e v ev rec bs pl rows n bo arr tx log buf msg fence first cell dir floor packet stop owns chosen D U P Nib Sp Pl Front Bundle Under(reached_trans _ _ _ _ _ _ Rh(reached_trans _ _ _ _ _ _ V Call))Body Low(proj1 Journal)Bounds High Sub Room Cover Fr Gap(proj1 Iw) (proj2 Iw)Launch Test ChildCase)as(Done&Placed).
split;[exact(Shift last mid Exit Done)|right].
destruct Cases as[(H&Ret)|(_&Bad)].
- left;exact(conj Ret(registered_stack_frame last mid Exit(Placed H))).
- now right. }
destruct Outcome as[(err& -> &Throw&Back)|(val&w&Call&Tail&Back)].
+exact(conj(Shift mid t Back(proj1(Step _ Throw eq_refl))) (ErrStack err eq_refl)).
+set(post:=set_var(strlit "started")val(set_locals(locals caller)mid))in*.
assert(F:Yj post=Yj mid)by exact(QVx.frame_set_var mid _ val _).
enough(Reg w/\Ycs w)as(Rw&Pw)by exact(conj(Shift w t Back Rw)(registered_stack_frame w t Back Pw)).
destruct(Step _ Call Logic.I)as(Gmid&Alt).
pose proof(Shift mid post F Gmid)as Gpost.
destruct Alt as[St|[(E&Sw)|(ex&E)]].
*assert(Mp:mapped post)by exact(YI _ _ _ _ Call(path_mapped _ _ _ _ Me At)).
assert(Go:YaX r)by(destruct r;[exact Flow|exact Logic.I]).
pose proof(YeG mid post ev rec(f_equal(@Yx _)F)St)as(Stack&Bank&Record).
split;[|exact(Place w(Y3a _ post w ev rec 1 _ started_tail_checked Mp Fr Stack Bank Record Tail Go))].
pose proof(refund_stack _ post w ev rec 1 _ started_tail_checked Mp Fr Stack Tail Go)as Refund.
destruct(YhIk post w Refund)as(Dom&Byte&Keys).
exact(Yifx bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)owns chosen(Cover _ _(or_intror(conj eq_refl eq_refl)))Room post w Mp Dom Byte Keys(Ygxc post w Refund)Gpost).
*injection E as H;subst val.
assert(Hs:Ya post(strlit "started")(n2w 1))by(unfold Ya,post;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Y2x post w _ Hs Tail)as(ret& ->).
assert(Ew:Yj w=Yj post)by(rewrite(QGj.started_skip post w ret Hs Tail);reflexivity).
exact(conj(Shift post w Ew Gpost)(registered_stack_frame mid w(eq_trans Ew F)Sw)).
*discriminate E.
Qed.
End TrackCache.
End Qcbl.
Module Qcbm.
Import QcaR QcaV QcaY QcZg QEU Qbdv QbgS QbZ Qzv Qxd QCi QDs Qbgb QbgV Qil Qan Qaa QbP QaU Qaj QlZ QIC QcWG QID QIz Qsv QoQ Qcao Qcap Qcaq QD9 QDQ Qdl Qas QT QaF Qbk QaG Qpf QQ QbF Qbu Qac Qai Qb4 QJ Qab QFd QyE QEI Qfb QY QN Qc5 QG Qlk Qar Q18 Qcar Qcat Qcau QcaJ Qcag QcaH Qcah Qzq Qdv QdZ Qb3 QaD Qah QXf Qcab QcZw Qcae QX7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdR QbdT QbZ QSf Qas QbSV QZ QT QcM8 Q0n QIF Qb1 Qan QaF Qaa Qap QcMS Qpf QKi QQ QbF Qbu QbSU Qac Qai Qb4 QJ Qab Qaj QXG QcVy QyE QcRu QcRy Qfb QY QN QG QCO Qar.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import alignment.
Lemma Yiij input ctxt s0 k lower(s en t:S)ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet(stop:word 64)(owns sel:word 64->N->Prop):let bytes:=w2n stop-w2n packet in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg0 start Yz s ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbW bs tx log bo arr floor -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n ws ->YH ev ->w2n rec+104<=w2n ev -> (forall b len,sel b len ->owns b len) ->w2n msg+176<=w2n packet ->let G:=YGd bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in let builder:=BuilderKeyBuffer buf in reached Yz s Ybn en ->lower<=clock t ->evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),t) ->Ybu en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Y14 en en bs tx msg fence first ->YgyP en t rec ->YaE en ev rec ->YZ en ->Yqc en ev rec ->YcU cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb X ->G en ->G t/\Ycs t.
Proof.
intros bytes D start(o&Out&Path)Nib Sp Pl Bounds Cover U P Front Parent Sep Incl Room G builder Main Time Launch T J Rows Layout Stack Arena Between Seed Init.
pose proof(reached_trans _ _ _ _ _ _ Path Main)as Origin.
pose proof(reached_trans _ _ _ _ _ _ Out Origin)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(CutTime:lower<=clock(snd(evaluate(Ybn,en))))by(rewrite Launch;exact Time).
split.
2:{ refine(Yifl input ctxt s0 k lower en t ev rec D M Root U P CutTime Me Arena Parent Sep Stack Between(YgcV false en t ev rec(proj1 Me)Arena Parent Sep Stack Between Logic.I Launch)_).
destruct Rows as(from0&to0&H);exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,from0,to0;exact(conj T(conj J H)). }
destruct Layout as(entry&final&child&cr&cm&out&At&Run&End&Ev&Cur&Fr&Lo&Gap&_&_&Ptr&Mode&Args&Keys&Older&Globals).
pose proof(path_mapped _ _ _ _ Me At)as Mi.
pose proof(reached_trans _ _ _ _ _ _ Root At)as R.
pose proof(Ye8 input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
assert(Di:memaddrs entry=memaddrs en)by(now rewrite(proj2 Mi),(proj2 Me)).
pose proof(reached_byte_order _ _ _ _ At)as Bi.
destruct(evaluate_invariants _ _ _ _ Run)as(Df&_&Bf&_).
destruct(evaluate_invariants _ _ _ _ Launch)as(Dt&_&Bt&_).
assert(Owned:owns packet bytes)by(apply Cover;right;split;reflexivity).
assert(Started:G final).
2:{ refine(Yify bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room final t(YI _ _ _ _ Run Mi)_ Started).
exact(conj(f_equal snd End)(conj(eq_trans Dt(eq_sym(eq_trans Df Di)))(conj(eq_trans Bt(eq_sym(eq_trans Bf Bi))) (fun a _=>f_equal(fun d=>fst d a)End)))). }
refine(Yigk bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns sel Owned Room entry final child cr out Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ CutTime(YaP _ _ _ _ At))as TimeE.
pose proof(N.le_trans _ _ _ TimeE(YaP _ _ _ _ Pro))as TimeP.
destruct(Ygj3 en en entry cm _ _ _ _ _ _ _ _ _ _ _ _ Me eq_refl Di Bi At Keys Older Args Rows T J)as(_&Te&Je&sender&recipient&From&To&A&C).
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;pose proof(w2n_lt child);lia).
assert(Initial:G p).
{ refine(Yifx bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room en p Me(eq_trans(f_equal(@memaddrs 64 _)E)Di) (eq_trans(f_equal(@be 64 _)E)Bi)_ _ Init).
- intros key I;rewrite(f_equal globals E:globals p=globals entry);exact(Keys key I).
- intros a B;rewrite(f_equal memory E:memory p=memory entry);apply Older;lia. }
destruct Seed as(_&item&ad&inner& (Placed&Cache) &_).
destruct(Yk9 en ws bs item(proj1 Cache)Placed)as(_&Bound).
destruct(proj1 Cache)as(_&_&_&_&_&World&_).
assert(W:FLOOKUP(globals p)(strlit "ws")=Some(ValWord ws)).
{ rewrite(f_equal globals E:globals p=globals entry),Globals by(cbn;tauto);exact World. }
assert(Act:YF p child)by(change(YF(Yj p)child);now rewrite E).
rewrite Body in TimeP;cbn[snd]in TimeP.
pose proof Bounds as(BL&LB&BA&AT&AF).
refine(Yigt bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel(fun b len H=>Cover b len(or_introl H))ltac:(lia)Owned Room input ctxt s0 k p z child(cr+n2w 103)%w lower r ws D Visit Act Fr ltac:(lia)_ _ Front ltac:(lia)W Initial Body Flow TimeP _).
- change(Yhy(Yj p)child(cr+n2w 103)%w);rewrite E;exact(proj2(proj2 Mode)).
- intros w High;exact(Y0C input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
- assert(Cells:forall q i,Yl p q i=Yl entry q i)by(intros;unfold Yl;now rewrite(f_equal memory E:memory p=memory entry)).
assert(H:globals p=globals entry)by exact(f_equal globals E).
exact(Yigy buf cell dir floor packet stop owns sel input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log msg fence first sender recipient D U P Visit(ex_intro _ o(conj Out(reached_trans _ _ _ _ _ _ Origin(reached_trans _ _ _ _ _ _ At Pro))))Nib Sp Pl Bounds Room Cover Incl Initial Body TimeP Act Fr(eq_trans(Cells _ _)Ptr) (Yd0 entry p _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)E)(f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E)Te)ltac:(now rewrite H) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgB entry p _ _ _ _ _ sender(Ya0 entry p _ _ _ _ _ E)A) (YgB entry p _ _ _ _ _ recipient(Ya0 entry p _ _ _ _ _ E)C)).
Qed.
End TrackCache.
End Qcbm.
Module Qcbn.
Import QMm Qcao Qcap Qcaq QfZ QD9 QDQ Qdl Qas Qb2 QT QdM QaF Qbk QbJ QaG Qft QbD QaV Qpf QQ QbF Qbu Qac Qai Qb4 QJ Qab QFd QyE QEI Qfb QY QaJ Qnc QN Qc5 QG Qlk Qbb Qg7 Qar Q18 Qcar Qcat Qcau Qhh Qih QcaJ Qcag QcaH Qcah Qzq Qdv QdZ Qb3 QaD QXf QbR Qaz Qcab QcZw Qcae QX7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdR QbdT QSf Qas QbSV Qb2 QZ QT QcM8 Q0n QIF Qb1 QdM Qan QaF Qap QbJ Qft QbD QcMS QaV Qpf QKi QQ QbF Qbu QbSU Qac Qai Qb4 QJ Qab QXG QcVy QyE QcRu QcRy Qfb QY QaJ QN QG QCO Qg7 Qar.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import alignment.
Lemma Yiik input ctxt s0 k lower(s u h t:S)op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet(stop:word 64) (owns sel:word 64->N->Prop):let bytes:=w2n stop-w2n packet in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let f0:=Yax op in Yg0 start Yz s ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbW bs tx log bo arr floor -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->reached Yz s(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(None,u) ->lower<=clock u ->eval s Yar=Some(ValWord(n2w op)) ->(op=241 \/op=242) ->Yj h=Yj s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->Ya1 start ws ->w2n(YE bs)+64<=w2n log ->mapped s ->YaC s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yad s ev ->YZ s -> (forall b len,sel b len ->owns b len) ->let Layout:=fun x=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in let G:=YGd bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in w2n msg+176<=w2n packet ->Layout s ->G h ->let builder:=BuilderKeyBuffer buf in Yak s bs pl rows n bo arr tx log builder msg fence first ->YfM s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbO s msg 152 ->YbO s msg 160 ->YcA bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) -> (forall b len,sel b len ->X b len) -> (forall en mid,reached Yz s Ybn en ->lower<=clock mid ->evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Ybu en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Y14 en en bs tx msg fence first ->YgyP en mid rec ->YaE en ev rec ->YZ en ->Yqc en ev rec ->Layout en ->G en ->G mid/\Ycs mid) ->G t/\Ycs t.
Proof.
intros bytes D start f0 Origin Nib Sp Pl Bounds Cover Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Ms(_&_&Chain)N Inv Buf Arena Incl Layout G Room Seed Init builder RM Lay Links W1 W2 Targ Journal InX Push.
pose proof Origin as(out&O&Path).
pose proof(reached_trans _ _ _ _ _ _ O Path)as Site.
pose proof Bounds as(BL&LB&BA&AT&AF).
assert(Owned:owns packet bytes)by(apply Cover;right;split;reflexivity).
assert(Ah:YZ h)by(change(YZ(Yj h));rewrite Eq;exact Arena).
pose proof(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ Hit Body Run))as Time.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
assert(Kind:f0=guestFn_op_callcode \/f0=guestFn_op_call)by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
pose proof(YihC cacheTag input ctxt s0 k lower s u h t op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet stop owns sel D Origin Nib Sp Pl Bounds Cover Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Ms Fr Gap(proj1 Inv)Buf Ah Arena Incl Room(pinned_frame cacheTag s h bs pl rows n bo arr tx log buf msg fence first ws kb X ltac:(lia)ltac:(lia)Eq Seed)Init RM Lay Links W1 W2 Targ InX)as Prefix.
refine(YihD cacheTag bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room input ctxt s0 k lower s h t f0 r ev rec ws kb X D Site Hit U P Time ltac:(tauto)Eq Run Flow Ms Fr Gap(proj1 Inv)_ _).
- intros pre rr E Fl;destruct(Prefix pre rr E Fl)as(Bank&Q&R&L);exact(conj Bank(conj Q R)).
- intros pre v en mid val E(tgt&Path0)Data0 Ret Reach Act Same0 Call End Args Live(Q&Reg).
pose proof(proj2(proj2(proj2(Prefix pre None E I))))as LogEq.
pose proof(eq_trans Data0(eq_sym Same0))as Data.
pose proof Live as((Ex&Obs) &_).
pose proof(YeG pre en ev rec(eq_sym Data)Ex)as St.
assert(Log:Yqc en ev rec).
{ intros p Cell;apply(YRT s ev rec(proj1(proj1(proj2 Inv)))p).
change(Yl s ev 88=panSem.Word p). rewrite<-(f_equal(fun x=>Yl x ev 88)Eq:Yl h ev 88=Yl s ev 88),<-LogEq.
unfold Yl;rewrite(f_equal fst Data:memory pre=memory en);exact Cell. }
assert(Cs:YaC en ev rec tail).
{ refine(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St)))_)).
apply(YqU s en ev rec _ _ Chain(proj1(Yra _ _ _ _ _ N))).
intros q W;rewrite<-(f_equal fst Data:memory pre=memory en),(Obs q W);exact(f_equal(fun x=>memory x q)Eq). }
assert(Ga:YZ en).
{ unfold YZ,YaH;rewrite<-(f_equal snd Data:globals pre=globals en);exact(proj2(proj2 Live)). }
pose proof(reached_trans _ _ _ _ _ _ Hit Reach)as At.
destruct(YihE input ctxt s0 k lower s u op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Op Fr Gap(proj1 Inv)Arena Lay Links W1 W2 Buf RM Targ Journal h Hit Eq pre E(proj2(proj1 Reg)))as(Tables&LogName&Key).
assert(Knd:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
assert(Ev:YF h ev)by(unfold YF;rewrite(f_equal(@globals _ _)Eq:globals h=globals s);exact(proj1(proj1(proj1 Inv)))).
destruct(YTe h pre v en ev f0 tgt bs tx msg fence first Knd(path_mapped _ _ _ _ Ms Hit)Fr Ev Path0 Data0 Args Key)as(sender&recipient&From&To&Sender&Recipient).
pose proof(eq_trans Same0(eq_sym Data0))as Same.
destruct(evaluate_invariants _ _ _ _ E)as(D0&_&B&_).
assert(Pass:forall addr,Ycp bs tx msg fence first pre addr ->Ycp bs tx msg fence first en addr).
{ intros addr[K|K];[now left|right].
refine(Yca pre en bs tx msg fence first addr _ K).
intros other R.
refine(Yji pre en bs tx msg fence first other R _ _ _ _).
- rewrite D0;exact(YbH _ _ _ _ Reach).
- rewrite B;exact(reached_byte_order _ _ _ _ Reach).
- intros key _;now rewrite(f_equal snd Same:globals en=globals pre).
- intros q _;now rewrite(f_equal fst Same:memory en=memory pre). }
assert(Ien:Ybu en bs pl rows n bo arr tx log builder msg fence first).
{ refine(Yd0 pre en _ _ _ _ _ _ _ _ _ _ _ _ Same _ _ Tables).
- rewrite D0;exact(YbH _ _ _ _ Reach).
- rewrite B;exact(reached_byte_order _ _ _ _ Reach). }
assert(Jen:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(now rewrite(f_equal snd Same:globals en=globals pre)).
assert(Keys:Y14 en en bs tx msg fence first).
{ exists sender,recipient;exact(conj From(conj To(conj(Pass sender Sender)(Pass recipient Recipient)))). }
assert(Heap:YlR pre en).
{ refine(conj(f_equal snd Same)(conj _(conj _ _))).
- rewrite D0;exact(YbH _ _ _ _ Reach).
- rewrite B;exact(reached_byte_order _ _ _ _ Reach).
- intros;now rewrite(f_equal fst Same:memory en=memory pre). }
refine(Push en mid At(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ At Body Call))Call Ien Jen Keys _ St Ga Log(YtI cacheTag pre en bs pl rows n bo arr tx log buf msg fence first ws kb X ltac:(lia)ltac:(lia)Heap Q) (Yify bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room pre en(YI _ _ _ _ E(path_mapped _ _ _ _ Ms Hit))Heap Reg)).
refine(YgyR en en mid ev rec tail root stack(path_mapped _ _ _ _ Ms At)Ga eq_refl Fr Gap St Cs N Log _ Call).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,recipient.
exact(conj Ien(conj Jen(conj From(conj To(conj(Pass sender Sender)(Pass recipient Recipient)))))).
Qed.
End TrackCache.
End Qcbn.
Module Qcbo.
Import Q18 Qcar Qcat Qcau Qhh Qih QcaJ Qcag QcaH Qcah Qzq Qdv QdZ Qb3 QaD QXf QbR Qaz Qcab QcZw Qcae QX7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdR QbdT QSf Qas QbSV Qb2 QZ QT QcM8 Q0n QIF Qb1 QdM Qan QaF Qap QbJ Qft QbD QcMS QaV Qpf QKi QQ QbF Qbu QbSU Qai Qb4 QJ Qab QXG QcVy QyE QcRu QcRy Qfb QY QaJ QN QG QCO Qg7 Qar.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import alignment.
Lemma Yiil input ctxt s0 k lower(s u h t:S)op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet(stop:word 64) (owns sel:word 64->N->Prop):let bytes:=w2n stop-w2n packet in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let f0:=Yax op in Yg0 start Yz s ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbW bs tx log bo arr floor -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->reached Yz s(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(None,u) ->lower<=clock u ->eval s Yar=Some(ValWord(n2w op)) ->(op=244 \/op=250) ->Yj h=Yj s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->Ya1 start ws ->w2n(YE bs)+64<=w2n log ->mapped s ->YaC s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yad s ev ->YZ s -> (forall b len,sel b len ->owns b len) ->let Layout:=fun x=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in let G:=YGd bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel in w2n msg+176<=w2n packet ->Layout s ->G h ->let builder:=BuilderKeyBuffer buf in Yak s bs pl rows n bo arr tx log builder msg fence first ->YfM s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbO s msg 152 ->YbO s msg 160 ->G t/\Ycs t.
Proof.
intros bytes D start f0 Origin Nib Sp Pl Bounds Cover Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Ms(_&_&Chain)N Inv Buf Arena Incl Layout G Room Seed Init builder RM Lay Links W1 W2.
pose proof Origin as(out&O&Path).
pose proof(reached_trans _ _ _ _ _ _ O Path)as Site.
pose proof Bounds as(BL&LB&BA&AT&AF).
assert(Owned:owns packet bytes)by(apply Cover;right;split;reflexivity).
assert(Ah:YZ h)by(change(YZ(Yj h));rewrite Eq;exact Arena).
assert(Bh:Yad h ev)by(change(Yad(Yj h)ev);rewrite Eq;exact Buf).
pose proof(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ Hit Body Run))as Time.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
pose proof(YihF cacheTag input ctxt s0 k lower s u h t op r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet stop owns sel D Origin Nib Sp Pl Bounds Cover Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Ms Fr Gap(proj1 Inv)Bh Ah Arena Incl Room(pinned_frame cacheTag s h bs pl rows n bo arr tx log buf msg fence first ws kb X ltac:(lia)ltac:(lia)Eq Seed)Init RM Lay Links W1 W2)as Prefix.
refine(YihI cacheTag bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns sel Owned Room input ctxt s0 k lower s h t f0 r ev rec ws kb X D Site Hit U P Time Kind Eq Run Flow Ms Fr Gap(proj1 Inv)_ _).
- intros pre rr E Fl;destruct(Prefix pre rr E Fl)as(Bank&Q&R&L);exact(conj Bank(conj(conj Q R)L)).
- intros pre en mid E Data At Args Launch Live(Q&Reg)LogEq Ret Fin.
pose proof Live as((Ex&Obs) &_).
pose proof(YeG pre en ev rec(eq_sym Data)Ex)as St.
assert(Log:Yqc en ev rec).
{ intros p Cell;apply(YRT s ev rec(proj1(proj1(proj2 Inv)))p).
change(Yl s ev 88=panSem.Word p). rewrite<-(f_equal(fun x=>Yl x ev 88)Eq:Yl h ev 88=Yl s ev 88),<-LogEq.
unfold Yl;rewrite(f_equal fst Data:memory pre=memory en);exact Cell. }
assert(Cs:YaC en ev rec tail).
{ refine(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St)))_)).
apply(YqU s en ev rec _ _ Chain(proj1(Yra _ _ _ _ _ N))).
intros q W;rewrite<-(f_equal fst Data:memory pre=memory en),(Obs q W);exact(f_equal(fun x=>memory x q)Eq). }
exact(YihH cacheTag input ctxt s0 k op h pre en mid ev rec root stack tail bs pl rows n bo arr tx log buf msg fence first ws kb X cell dir floor packet bytes owns sel D(reached_trans _ _ _ _ _ _ Site Hit)Op E Data At Args Launch Live Fr Gap Log Cs N(proj1 Work)ltac:(lia) (fun b len W=>Cover b len(or_introl W))Q Reg).
Qed.
End TrackCache.
End Qcbo.
Module Qcbp.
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
Import QAC QMm QT Qag QU QTf QgH Qcu QaF QbQ Qap QaG QaV QQ Qbc Qac Qay Qct Qaq QJ QaU Qab QtD Qgz QN QJ8 QbFv SiteTracker Qao.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi dispatcher guestAst.
Section History.
Context {F:Type}(s:state 64 F)(watch:word 64)(P:state 64 F->Prop).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Hypothesis Below:w2n watch+8<=scratchStart.
Hypothesis Transfer:forall x y,YlR x y ->P x ->P y.
Let Step:=fun x=>P x/\memory x watch=memory s watch.
Lemma watch_move x y:YlR x y ->Step x ->Step y.
Proof.
intros A(I&W);split;[exact(Transfer x y A I)|].
exact(eq_trans(proj2(proj2(proj2 A))watch Below)W).
Qed.
Lemma Yiim(x y:state 64 F):Yj y=Yj x ->Step x ->Step y.
Proof.
intros Eq;apply watch_move;apply(Yfey x x y Eq);repeat split;intros;reflexivity.
Qed.
Definition Yiin main(start:state 64 F)lower:Prop:=forall h site f args x body ls rt v z,reached main start opcode h ->Yj h=Yj s ->List.In f YOK ->lreach opcode h site x ->YJ site f args ->Step x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Step z.
Theorem Yiio main(start t:state 64 F)lower ev rec:mapped start ->Ya9 s ev rec ->reached main start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->lower<=clock(snd(evaluate(main,start))) ->Step s ->Yiin main start lower ->evaluate(Yz,s)=(None,t) ->memory t watch=memory s watch.
Proof.
intros Map Live Site Fetch Fe Gap Lo Time Seed Writers Call.
pose proof(path_mapped _ _ _ _ Map Site)as M.
assert(Body:forall h y r,reached main start opcode h ->Yj h=Yj s ->evaluate(opcode,h)=(r,y) ->Yah r ->Step y).
{ intros h y r Hit Eq Run Good.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Hit))as End;rewrite Run in End.
assert(Ev:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1 Live)).
refine(YgQK h y ev Step r lower(path_mapped _ _ _ _ Map Hit)Ev Fe _ _ _ Run Good End).
- intros x z _;exact(watch_move x z).
- intros site f args x p ls rt v z Name At Here Px.
exact(Writers h site f args x p ls rt v z Hit Eq Name At Here Px).
- exact(Yiim s h Eq Seed). }
set(op:=255)in Fetch.
assert(Kind:List.In op YfZl)by(right;now left).
set(Q:=fun y:state 64 F=>Step y/\YF y ev/\ FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\empty_word y).
set(en:=Ya2 s(n2w op)).
pose proof(Yjn main start s t _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,Yj y=Yj x ->Q x ->Q y).
{ intros x y SF(W&St).
split;[exact(Yiim x y SF W)|].
unfold YF,empty_word in*;now rewrite(f_equal(@globals 64 _)SF:globals y=globals x). }
assert(Post:forall h y r,reached main start(Yh(Ywi op))h ->Yj h=Yj s ->evaluate(Yh(Ywi op),h)=(r,y) ->Yah r ->Q y).
{ intros h y r Visit Eq Eval Good.
split;[exact(Body h y r Visit Eq Eval Good)|].
destruct Live as(Ev&Cur& (w&W) &_).
pose proof(f_equal(@globals 64 _)Eq:globals h=globals s)as G.
assert(Code:code h=Yi)by(rewrite(f_equal(@code 64 _)Eq:code h=code s);exact(proj1 M)).
unfold YF in*.
assert(Keep:forall(key:mlstring)allow,List.forallb(entry_ok key allow)(functions guestAst)=true ->keeps_key key allow(Yh(Ywi op))=true ->FLOOKUP(globals y)key=FLOOKUP(globals h)key).
{ intros key allow Table Ok;exact(Yao _ _ Table(Yh(Ywi op),h)Code Ok r y Eval). }
split;[rewrite(Keep _ _(proj1 active_writer_table)ltac:(reflexivity));cbn[snd];rewrite G;exact Ev|].
split;[rewrite(Keep _ _(proj2 active_writer_table)ltac:(reflexivity));cbn[snd];rewrite G;exact Cur|].
exists w;rewrite(Keep _ _ empty_key_call_graph ltac:(reflexivity));cbn[snd];rewrite G;exact W. }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->Q z).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YBO main start en z op _ _ ret(YXW op Kind) (YXV op Kind)(proj1 M)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YBN main start en z op _ _ exn(YXW op Kind) (YXV op Kind)(proj1 M)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval eq_refl)).
}
destruct(Yaz YA Yz s)as(k&W).
destruct(YhL s t _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Act z _ Run Logic.I)as(Wz&Ez&_);exact(proj2 Wz).
- destruct(Act z _ Run eq_refl)as(Qz&Ez&Cz&Bz).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&last&v&_&Arg&Exec&Fin).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(Yvn entry last ev rec err v Mz Bz Ez Fe Cz Lo Gap Arg Exec)as(Keys&Words).
rewrite(f_equal(@memory 64 _)Fin:memory t=memory last).
exact(eq_trans(Words watch ltac:(lia))(proj2 Qz)).
Qed.
End History.
End Qcbp.
Module Qcbq.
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
Import QBo QiD QzM Qzv QFg QE4 Qdl QbZ Qh0 QfK QeA Qas QT Qag QU Qaw Qan QaF QaW Qah Qa6 QmG QaE QvZ Qcd Qbd QQ Qba Qac Qai Qdf Qaf Qsi QJ QbR Qab Qaq Qaj Qll QDe QEp QY QN Qc5 SiteTracker QG Qaz Qbz.
Import QCp QcaX Qfb Qau QaR Qat.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Theorem move_placed_word(X:word 64->N->Prop)base len watch input ctxt s0 k sys ws item items address lo kb lower en v t bs pl rows n bo arr tx log buf msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in let builder:=BuilderKeyBuffer buf in let Step:=@Yut HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in reached QG.entry_call start main sys ->reached main sys move en ->Ya1 start ws ->YpC log items item ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(move,en)=(Some(panSem.Return v),t) ->lower<=clock t ->Ybu en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Ycp bs tx msg fence first en sender ->Ycv bs recipient ->Step en ->Y7 en bs tx msg fence first X ->X base len ->YD base len watch ->w2n log+YP<=w2n base ->(w2n watch+8<=w2n tx \/w2n watch+8<=w2n msg+176) ->Step t/\Y7 t bs tx msg fence first X/\memory t watch=memory en watch.
Proof.
intros D start main builder Step Sys Site Work Gap U P Whole Cut Live Journal Sender Recipient SR RR Old RX Reg Cell Low EndWatch.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Pro.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct ProofBatch0087.Qsi.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 M)Good move_initialized Pro)as(q&st&Q&Init&Path).
pose proof(Yc7 Yeg _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YN _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YyF input ctxt s0 k st move en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yaf _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YDq input ctxt s0 k st D Init)as(sk&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(Yyj start st M(Yaa _ _ _ D)Init)as(buf' &log' &stop& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YE block))by(apply Yk3;lia).
assert(Order:Yaj block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YE block)))by(rewrite(proj2(Yaf _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yaf _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)))by(rewrite(proj2(Yaf _ _ CK _ _ _ _ C CapStable Path));exact Cap).
destruct(history_transfer_word_region X base len watch input ctxt s0 k en t v lower block pl rows n bo arr tx j builder msg fence first sender recipient D Pro RX Reg Cell Low ltac:(lia)EndWatch Live U P Whole Cut Sponge Sender Recipient SR(or_introl RR)Order Buf Before BeforeTx Log Cap0)as(_&Own&Word).
split;[|exact(conj(Own X RX)Word)].
exact(YiV7 input ctxt s0 k ws item items en t v lower buf address lo kb block pl rows n bo arr tx j msg fence first sender recipient D Pro Work Gap AfterKey Old Live U P Whole Cut Sponge Sender Recipient(YBn _ _ _ _ _ _ _ SR) (or_introl RR)Order Buf Before BeforeTx Log Cap0).
Qed.
Theorem history_destruction_transfer_region input ctxt initial k kb ws(X:word 64->N->Prop)base len watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yz in let builder:=BuilderKeyBuffer buf in Ya1 boot ws ->X base len ->YD base len watch ->w2n log+YP<=w2n base ->(w2n watch+8<=w2n tx \/w2n watch+8<=w2n msg+176) ->reached QG.entry_call boot main s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->eval s Yar=Some(ValWord(n2w 255)) ->Yco s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcA bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->forall h site args x body ls rt v z,reached main s opcode h ->Yj h=Yj s ->lreach opcode h site x ->YJ site(strlit "move_ether")args ->Yjw x bs pl rows n bo arr tx log buf msg fence first ws kb X ->QJ.entry_call x(strlit "move_ether")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yjw z bs pl rows n bo arr tx log buf msg fence first ws kb X/\memory z watch=memory x watch.
Proof.
intros D boot main builder Work Reg Cell Low EndWatch Sys U P Before After M Fetch B Loc Order Floor Time Init Journal.
intros h site args x body ls rt v z Hit Eq At Here Old En Call Bound.
destruct Old as(Rt&item&address&inner&Pl&Gaps&Loc0&High&Rs&Sep).
assert(Gap:YpC log inner item).
{ intros b0 size0 c size[(-> & ->)|(q&I&Seg)]Piece.
- exact(Loc0 c size Piece).
- pose proof(Sep q I c size b0 size0(or_intror(or_intror Piece))Seg)as Away.
unfold YU in*;tauto. }
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yd0 s h bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Init)as Ih.
destruct(YgoF input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower D Sys Hit U P Mh Eq(Ygj s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)Loc Floor Order Time Ih At Here)as(Ix&key&Sender&SR&Recipient&RR& ->).
pose proof(Y8 _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ Mh Path)as Mx.
pose proof(YeF _ _ _ _ _ _ _ _ _ Path Here En)as Into.
assert(Jx:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ assert(Keep:keeps_key(strlit "journal")YdE opcode=true)by(vm_compute;reflexivity).
rewrite(proj2(Yaf _ _(proj2(proj1 journal_globals_fixed))_ _ _ _(proj1 Mh)Keep Path)).
exact(eq_trans(f_equal(fun st=>FLOOKUP(globals st)(strlit "journal"))Eq)Journal). }
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Sender,Recipient;rewrite Sender,Recipient in Read.
destruct(FLOOKUP(locals x)(strlit "bal"))as[amount|]eqn:A in Read;[injection Read as<-|discriminate Read].
assert(Fn:FLOOKUP Yi(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_move_ether,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct(move_placed_word X base len watch input ctxt initial k s ws item inner address(w2n tx)kb lower y v z bs pl rows n bo arr tx log buf msg fence first key(ev+n2w 240)%w D Sys(reached_trans _ _ _ _ _ _ Hit Into)Work Gap U P Call Bound(Yd0 x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)Jx eq_refl eq_refl(YgB x y bs tx msg fence first key(Ya0 x y bs tx msg fence first eq_refl)SR)RR(YDS bs pl rows n bo arr tx log buf address msg fence first(w2n tx)kb ws item inner Before After x y eq_refl(conj Rs Pl)) (Ya0 x y _ _ _ _ _ eq_refl X Rt)Reg Cell Low EndWatch)as((Rnew&Pnew) &Rz&Word).
split;[split;[exact Rz|]|exact Word].
exists item,address,inner;exact(conj Pnew(conj Gaps(conj Loc0(conj High(conj Rnew Sep))))).
Qed.
Theorem Yiip input ctxt initial k kb ws(X:word 64->N->Prop)base len watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yz in let builder:=BuilderKeyBuffer buf in Ya1 boot ws ->X base len ->YD base len watch ->w2n log+YP<=w2n base ->w2n watch+8<=w2n tx ->reached QG.entry_call boot main s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->eval s Yar=Some(ValWord(n2w 255)) ->Yco s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcA bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->forall h site args x body ls rt v z,reached main s opcode h ->Yj h=Yj s ->lreach opcode h site x ->YJ site(strlit "move_ether")args ->Yjw x bs pl rows n bo arr tx log buf msg fence first ws kb X ->QJ.entry_call x(strlit "move_ether")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yjw z bs pl rows n bo arr tx log buf msg fence first ws kb X/\memory z watch=memory x watch.
Proof.
intros D boot main builder Work Reg Cell Low EndWatch.
exact(history_destruction_transfer_region input ctxt initial k kb ws X base len watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Work Reg Cell Low(or_introl EndWatch)).
Qed.
End Qcbq.
Module Qcbr.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD QfZ QbiM Qdl QbZ Qh0 Qas QT QU Qan QaF QaE Qf8 QQ Qba Qac Qai Qaq QJ QbR Qab Qll Qnu QY QN SiteTracker QG.
Import QcVS Q0J QcOu QcPe Qfb QYW QzD.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem history_destruction_getter input ctxt s0 k sys(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower kb bs pl rows n bo arr tx log buf msg fence first ws X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in let builder:=BuilderKeyBuffer buf in let C:=fun q:S=>Yjw q bs pl rows n bo arr tx log buf msg fence first ws kb X in reached QG.entry_call start main sys ->reached main sys opcode h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya1 start ws ->mapped h ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->Yj h=Yj o ->YcA bs tx msg fence first o ev ->Yaj bs tx ->lreach opcode h site x ->YJ site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->C x ->C z/\frozen X bs x z.
Proof.
intros D start main builder C Sys Hit U P Sponge Before After Work M B Eq Loc Order At Here En Run Bound Old.
destruct Old as(Rt&item&address&inner&Pl&Gaps&Loc0&High&Rs&Sep).
destruct(YiUs input ctxt s0 k sys h x z o root stack ev rec tail l a b site args body ls rt v lower kb bs pl rows n bo arr tx log buf address msg fence first(w2n tx)ws item inner D Sys Hit U P Sponge Before After Work M B Eq Loc Order At Here En Run Bound(conj Rs Pl))as((Rnew&Pnew) &_).
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ At)Here En)as Into.
destruct(YgoA input ctxt s0 k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z D(reached_trans _ _ _ _ _ _ Sys Hit)U P M Eq B Loc Sponge Order At Here En Run Bound)as(key&Key&Ix&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(reached_trans _ _ _ _ _ _ Hit Into)as Path.
pose proof(YiX x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
assert(A:Ya y(strlit "addr")key)by reflexivity.
assert(Query:YiEP y bs tx key).
{ destruct Key as[SepKey|New];[now left|right].
exact(YlJ y bs tx msg fence first key(Yca x y _ _ _ _ _ _(Ya0 x y _ _ _ _ _ eq_refl)New)(proj2(proj2 I))). }
pose proof(YhE x y bs tx msg fence first X eq_refl Rt)as Ry.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Visit.
split.
- split.
+exact(proj1(YiGO X input ctxt s0 k y z v lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Run Bound Sponge key Query A I X Ry)).
+exists item,address,inner;exact(conj Pnew(conj Gaps(conj Loc0(conj High(conj Rnew Sep))))).
- exact(history_getter_tracked input ctxt s0 k y z v lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Run Bound Sponge key Query A I X Ry).
Qed.
End Qcbr.
Module Qcbs.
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
Import QbYY QbZU Qbl3 QAC QeS Qci QZ QT QIv Qcu Qap QfB QaG Qzp QQ Qkl Qac Qbr Qaq QJ Qll Qey QN Qat SiteTracker Qc9 Qjf Qae Qak.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Import QaR.
Lemma Yiiq {F}(s h x t:state 64 F)ev rec tail bs tx msg fence first hp site args body ls rt ret(X:word 64->N->Prop) (watch:word 64):Y7 x bs tx msg fence first X ->(w2n watch+8<=w2n tx \/w2n watch+8<=w2n msg+176) ->mapped h ->YF h ev ->YH ev ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yn s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->YcG s ev rec ->covered_step s x tx msg ->memaddrs x=memaddrs s -> (forall tab,Yl s ev 136=Word tab ->forall a,Yzu s tab ev a ->memory x a=memory s a) ->YgZ x ->lreach opcode h site x ->YJ site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return ret),t) ->memory t watch=memory x watch.
Proof.
intros RT Low M Ev Fr Res H Msg Tx(tab&ok&on&oo&oc&size&stride&Pub&R&Order&_&BoundRec&_)Step Dom Keep Heap At Here(vs&Args&Look&Tick)Run.
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Mu.
pose proof(eq_trans(proj2(Yo2 _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Yvw At))Ev)as Eu.
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mu)setter_decl Look)as Eq;subst body.
rewrite(proj1 Mu)in Look;destruct(Y2u _ _ _ Look)as(d&key&val& -> &T&K&V).
pose proof(Ygi _ _ _ _ _ _ At Here)as In;rewrite deletion_arguments in In.
destruct In as[<-|[]].
destruct(QeS.mmap_nth _ _ _ 0%nat _ Args eq_refl)as(w& [= <-] &Arg).
assert(Slot:Yl x ev 136=Word tab).
{ unfold Yl;rewrite(Keep tab Pub _(or_intror(or_introl eq_refl)));exact Pub. }
change(eval x(Yhb 136)=Some(ValWord d))in Arg.
rewrite(Yfl x ev 136 tab Eu(Ycr x ev 136 Mu Fr ltac:(lia)eq_refl)Slot)in Arg.
injection Arg as<-.
set(y:=set_locals ls(dec_clock x)).
pose proof(YHC s x y tx msg Step(YOE x y tx msg eq_refl eq_refl eq_refl))as Sy.
assert(My:mapped y)by exact Mu.
pose proof Heap as(cursor&P&Lo&Max&A).
assert(Py:Yn y cursor)by exact P.
destruct RT as(ptr&old&fresh&warm&Now&_&_&_&TF&FM&MF&FH&_).
refine(Ygsn s y t ev tx msg hp watch tab ok on oo oc size stride key(Word val)ret H Pub Order R Sy Dom(fun p B=>Keep tab Pub p(or_intror(or_intror B)))My Heap T K V Run _ _).
- exists ptr;split;[exact Now|lia].
- intros base len Seg;destruct Res as(owns&Rt&Tickets).
destruct(Tickets ev rec(or_introl eq_refl)base len Seg)as(Own&Above);left;lia.
Qed.
End Qcbs.
Module Qcbt.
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
Import QiD QbZR QAC QbZQ QblR QbYi QbiV QbiX Qdl QbZ QI8 Qbid Qh0 Qas QZ QT Qag Qcu Qan Qmj QaF QfB QaG Qah QcLU QaE QQ Qba Qbu Qac Qai QJ QcVR QDe QY Qnc QN Qau Qc5 Qat SiteTracker QG.
Import Qcbs Qfb Qbie Qll Qab Qaq QaR.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Theorem Yiir input ctxt initial k kb ws X(watch:word 64)s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yz in let builder:=BuilderKeyBuffer buf in Ykl s bs tx msg fence first ev ->Y7 s bs tx msg fence first X -> (forall p len,YcF s ev p len ->X p len) -> (w2n watch+8<=w2n tx \/w2n watch+8<=w2n msg+176) ->reached QG.entry_call boot main s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->eval s Yar=Some(ValWord(n2w 255)) ->Yco s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcA bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->forall h site args x body ls rt v z,reached main s opcode h ->Yj h=Yj s ->lreach opcode h site x ->YJ site(strlit "htab_set")args ->Yjw x bs pl rows n bo arr tx log buf msg fence first ws kb X ->QJ.entry_call x(strlit "htab_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yjw z bs pl rows n bo arr tx log buf msg fence first ws kb X/\memory z watch=memory x watch.
Proof.
intros D boot main builder Log R0 Incl Low Sys U P Before After M Fetch B Loc Order Floor Time Init Journal.
intros h site args x body ls rt v z Hit Eq At Here Old En Call Bound.
destruct Old as(Rx&item&address&inner&Pl&Gaps&Loc0&High&Rs&Sep).
assert(SepRows:forall q,List.In q inner ->Yau(YcF s ev)q).
{ intros q I p len c sz A;apply(Sep q I p len c sz);left;exact(Incl p len A). }
assert(SepCache:forall p len,YcF s ev p len ->forall c sz,YV item c sz ->YU p len c sz).
{ intros p len A;apply High;exact(Incl p len A). }
pose proof(reached_root Yz s)as Site.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:YcG s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaK _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Prev:Ycb s x bs tx msg fence first).
{ refine(YgSs h x site args(fun u=>Ycb s u bs tx msg fence first)Mh _ _ _ At Here).
- intros u w Data Dm By Pre owns Rtmp.
refine(Yji u w bs tx msg fence first owns(Pre owns Rtmp)Dm By _ _).
+intros name _;now rewrite(f_equal snd Data:globals w=globals u).
+intros p _;now rewrite(f_equal fst Data:memory w=memory u).
- intros mid Path owns Rtmp.
exact(proj1(Ygte input ctxt initial k main s h mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path owns Rtmp)).
- intros q u argv p ls0 rt0 w val A C Ent R Pre.
pose proof(YKM input ctxt initial k main s h u s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDo h u q argv A C))as Prefix.
assert(Slot:Yl s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YGY s u ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ guestAst _ initial D)).
pose proof(Y8 _ _ _ _ A)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeF _ _ _ _ _ _ _ _ _ Trail C Ent)as Into.
pose proof(eq_trans(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Yvw Trail))Eh)as Ex.
destruct Ent as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of R with evaluate(_,?st)=_=>set(y:=st)in*end.
exact(Ygok input ctxt initial k s y w ev rec bs tx msg fence first val D M0(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit Into))Fr Ex Packet Log Header(Yfr s u y _ _ _ _ _ Pre(Ya0 u y _ _ _ _ _ eq_refl))R). }
destruct(Yi3l input ctxt initial k main s s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log(fun h' mid H E Path=>Y15 input ctxt initial k main s h' mid s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)h site args x Hit Eq At Here)as(Hx&Cov&Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
pose proof(path_mapped _ _ _ _ Mh(Y8 _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1(proj2(proj1(proj2 B))))as Chain.
pose proof(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))as Dom.
split.
- split.
+exact(proj1(Ygon s h x z ev rec tail bs tx msg fence first hp site args body ls rt v Mh Eh Fr Chain Ptr ltac:(lia)ltac:(lia)Packet Cov Dom Cells Hx At Here En Call)Prev X R0).
+destruct(YiUp s h x z pl rows n bo arr log buf address(w2n tx)kb ws item inner ev rec tail bs tx msg fence first hp site args body ls rt v Before After SepRows SepCache Prev(conj Rs Pl)Mh Eh Fr Chain Ptr ltac:(lia)ltac:(lia)Packet Cov Dom Cells Hx At Here En Call)as((Rnew&Pnew) &_).
exists item,address,inner;exact(conj Pnew(conj Gaps(conj Loc0(conj High(conj Rnew Sep))))).
- exact(Yiiq s h x z ev rec tail bs tx msg fence first hp site args body ls rt v X watch Rx Low Mh Eh Fr Chain Ptr ltac:(lia)ltac:(lia)Packet Cov Dom Cells Hx At Here En Call).
Qed.
Theorem Yiis input ctxt initial k kb ws X(watch:word 64)s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yz in let builder:=BuilderKeyBuffer buf in Ykl s bs tx msg fence first ev ->Y7 s bs tx msg fence first X -> (forall p len,YcF s ev p len ->X p len) ->w2n watch+8<=w2n tx ->reached QG.entry_call boot main s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->eval s Yar=Some(ValWord(n2w 255)) ->Yco s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcA bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->forall h site args x body ls rt v z,reached main s opcode h ->Yj h=Yj s ->lreach opcode h site x ->YJ site(strlit "htab_set")args ->Yjw x bs pl rows n bo arr tx log buf msg fence first ws kb X ->QJ.entry_call x(strlit "htab_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yjw z bs pl rows n bo arr tx log buf msg fence first ws kb X/\memory z watch=memory x watch.
Proof.
intros D boot main builder Log R0 Incl Low.
exact(Yiir input ctxt initial k kb ws X watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Log R0 Incl(or_introl Low)).
Qed.
End Qcbt.
Module Qcbu.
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
Import QiD QAC QbZQ QblR QbYi QbiV Qdl QbZ QI8 Qh0 Qas QZ QT Qag Qcu Qan Qmj QaF QfB QaG Qah QaE QQ Qba Qbu Qac Qai QJ Qll QDe QY QN Qau Qc5 Qat SiteTracker QG.
Import QcVW Qfb QbXd QblS Qbid Qab Qaq QaR.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Theorem Yiit input ctxt initial k kb ws X(watch:word 64)s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yz in let builder:=BuilderKeyBuffer buf in Ykl s bs tx msg fence first ev ->Y7 s bs tx msg fence first X -> (forall p len,YcF s ev p len ->X p len) -> (w2n watch+8<=w2n tx \/w2n watch+8<=w2n msg+176) ->reached QG.entry_call boot main s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->eval s Yar=Some(ValWord(n2w 255)) ->Yco s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcA bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->forall h site args x body ls rt v z,reached main s opcode h ->Yj h=Yj s ->lreach opcode h site x ->YJ site(strlit "emit_transfer_log")args ->Yjw x bs pl rows n bo arr tx log buf msg fence first ws kb X ->QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yjw z bs pl rows n bo arr tx log buf msg fence first ws kb X/\memory z watch=memory x watch.
Proof.
intros D boot main builder Res R0 Incl Low Sys U P Before After M Fetch B Loc Order Floor Time Init Journal.
intros h site args x body ls rt v z Hit Eq At Here Old En Call Bound.
destruct Old as(Rt&item&address&inner&Pl&Gaps&Loc0&High&Rs&Sep).
assert(SepRows:forall q,List.In q inner ->Yau(YcF s ev)q).
{ intros q I p len c sz A;apply(Sep q I p len c sz);left;exact(Incl p len A). }
assert(SepCache:forall p len,YcF s ev p len ->forall c sz,YV item c sz ->YU p len c sz).
{ intros p len A;apply High;exact(Incl p len A). }
destruct(YiUy input ctxt initial k address(w2n tx)kb ws item inner s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Res SepRows SepCache Sys U P Before After M Fetch B Loc Order Floor Time Init Journal h site args x body ls rt v z Hit Eq At Here(conj Rs Pl)En Call Bound)as((Rnew&Pnew) &_).
pose proof(reached_root Yz s)as Site.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:YcG s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaK _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(YKM input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDo h x site args At Here))as Prefix.
assert(Slot:Yl s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YGY s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ guestAst _ initial D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Y8 _ _ _ _ At)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeF _ _ _ _ _ _ _ _ _ Trail Here En)as Into.
pose proof(eq_trans(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Yvw Trail))Eh)as Ex.
destruct En as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Ygte input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDo h x site args At Here))as Rel.
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit Into))as Visit.
assert(Pre:Ycb s y bs tx msg fence first).
{ intros owns RT;exact(Ya0 x y _ _ _ _ _ eq_refl owns(proj1(Rel owns RT))). }
split.
- split.
+exact(Ygok input ctxt initial k s y z ev rec bs tx msg fence first v D M0 Visit Fr Ex Packet Res Header Pre Call X R0).
+exists item,address,inner;exact(conj Pnew(conj Gaps(conj Loc0(conj High(conj Rnew Sep))))).
- destruct Rt as(hp&os&fs&ws0&Ptr&_&Max&_&Tx&Fm&Mf&Fh&_).
refine(Y1s input ctxt initial k y z ev hp v watch D M0 Visit Fr Ex Ptr Max ltac:(lia)_ Call).
refine(Ygtf s y ev rec l watch Packet Fr Slot Header _ _).
+change(w2n hp<=scratchStart)in Max;lia.
+intros data cap Data Size Small Heap;left;destruct(Res l data cap Slot Data Size Small Heap)as(Above&_);lia.
Qed.
Theorem Yiiu input ctxt initial k kb ws X(watch:word 64)s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yz in let builder:=BuilderKeyBuffer buf in Ykl s bs tx msg fence first ev ->Y7 s bs tx msg fence first X -> (forall p len,YcF s ev p len ->X p len) ->w2n watch+8<=w2n tx ->reached QG.entry_call boot main s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->eval s Yar=Some(ValWord(n2w 255)) ->Yco s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcA bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->forall h site args x body ls rt v z,reached main s opcode h ->Yj h=Yj s ->lreach opcode h site x ->YJ site(strlit "emit_transfer_log")args ->Yjw x bs pl rows n bo arr tx log buf msg fence first ws kb X ->QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yjw z bs pl rows n bo arr tx log buf msg fence first ws kb X/\memory z watch=memory x watch.
Proof.
intros D boot main builder Res R0 Incl Low.
exact(Yiit input ctxt initial k kb ws X watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Res R0 Incl(or_introl Low)).
Qed.
End Qcbu.
Module Qcbv.
Import Qae QcXJ Qcac QcZr QhO QkD QcZt QcG Qcp QbOO Qct Qsl QHe QbYo QbAX Qev Qag Qb5 Qap.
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
Import QiD QbYq Qas QZ QT QU Qco Qaa QaE QQ Qbu Qac Qaq QJ Qll QkB QN Qat SiteTracker Qad.
Import QcVT Qfb QaD QkM.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import extra.
Import alignment.
Section Warm.
Context {F:Type}(o:state 64 F)(bs pl rows n bo arr tx log buf msg fence first:word 64)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(ws:word 64)(X:word 64->N->Prop).
Local Abbreviation Step x:=(Yjw x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Context(cell dir:word 64)(floor:N)(packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun u:state 64 F=>YbK u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes/\Yav u.
Let Reads:=YfH dir(w2n arr+128)(w2n tx)X(F:=F).
Lemma Yiiv(h x z:state 64 F)root stack ev rec tail l a b site args body ls rt v: (forall p len,YS bs pl rows n bo arr tx log builder fence first p len ->owns p len) -> (forall p len,X p len ->owns p len) ->mapped h ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->lreach opcode h site x ->YJ site(strlit "warm_address")args ->QJ.entry_call x(strlit "warm_address")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->Step x ->G x ->Reads x ->Ya9 x ev rec ->Step z/\G z/\Reads z/\Ya9 z ev rec.
Proof.
intros Sub Incl M B At Here En Run Old Reg Rx Stack.
destruct(Yih2 o bs pl rows n bo arr tx log buf msg fence first kb ws X Before After h x z root stack ev rec tail l a b site args body ls rt v M B At Here En Run Old)as(Post&Keep).
split;[exact Post|].
destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Ygj o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)as(N&Ix&LF&LH).
destruct(YaK _ _ _ N)as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(Hp&Al&Lim&_).
pose proof(YyC y bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yl y ev 168=Word(Yo a))by(rewrite TA;apply Ybx).
assert(S152:Yl y msg 152=Word(Yo a))by(rewrite TA,(proj1 Links);apply Ybx).
assert(Key:Ya y(strlit "addr")(ev+n2w 240)%w)by reflexivity.
assert(BsO:owns bs 80)by(apply Sub;left;left;left;split;reflexivity).
assert(TxO:owns tx 72)by(apply Sub;left;right;split;reflexivity).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply Sub;right;split;reflexivity).
destruct(Yifp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns y z ev a hp _ v Fr Mx Act S168 Row Hp Lim Key Run S152 Hi ltac:(now rewrite Bytes)BsO TxO FenceO(warm_frame bs pl rows n bo arr tx log buf cell dir floor msg fence first packet bytes owns x y eq_refl(conj(proj1 Reg)(conj(proj2 Reg)(YPA x dir _ _ X owns Incl Rx)))))as(Rz&Lz&_).
split;[exact(conj Rz Lz)|].
split.
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YPz dir tx(w2n arr+128)X y z Mx(Yo8 _ _ _ _ x y eq_refl Rx)_ Dom Byte _ _ _).
+intros q H;unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
destruct(Yf73(Yh guestFn_warm_address)y z hp(Some(panSem.Return v))ltac:(vm_compute;reflexivity)Mx Hp Al Lim Run Logic.I)as(top&Pt&_&Grow&_).
exists top;auto.
+refine(Yao(strlit "bal_accounts")Yht _(Yh guestFn_warm_address,y)(proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
+refine(Yao(Yag false)Yht _(Yh guestFn_warm_address,y)(proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
+intros p len O _ _ q Cell;exact(Keep p len q O Cell).
- refine(YfxX y z ev rec scratchStart Fr Pf _(QHe.warm_address_above y z ev a hp _ v Fr Mx Act S168 Row Hp Lim Key Run) (YiU x y ev rec eq_refl Stack)).
intros k In.
destruct(YgQo y z ev a _ v Fr Mx Act S168 Key Run)as[Same|(entry&fin&ret&Start&End&T&K&V&SetCall)].
+now rewrite(f_equal(@globals 64 _)Same:globals z=globals y).
+rewrite(f_equal(@globals 64 _)End:globals z=globals fin).
assert(C:code entry=Yi)by exact(eq_trans(f_equal(@code 64 _)Start)(proj1 Mx)).
rewrite(YXd entry fin _ C SetCall k In).
now rewrite(f_equal(@globals 64 _)Start:globals entry=globals y).
Qed.
End Warm.
End Qcbv.
Module Qcbw.
Import Qbu Qcbr QbOO.
Import Qcal QcXJ QkD Qcw Qev Qag Qb5 Qae Qdl QC0 Qan QaF Qap QP6 QFc Qf8 Qfp QQ QbF Qac Qw7 QQH QWL Qai QJ QQz QY QN Qau QYd QG Qca3 Qca4 Q3d Qzq QaD Qb3 Qas QcG Qcp QdZ QcZt Qlj Qaz QeK Qct Qdv Qab.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD QfZ QbiM Qdl QbZ Qh0 Qas QT QU Qan QaF QaE Qf8 QQ Qba Qac Qai Qaq QJ QbR Qab Qll Qnu QY QN SiteTracker QG.
Import QcVS Qfb.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem Yiiw input ctxt s0 k sys(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower kb bs pl rows n bo arr tx log buf msg fence first ws X cell dir floor packet(stop:word 64)(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in let builder:=BuilderKeyBuffer buf in let C:=fun q:S=>Yjw q bs pl rows n bo arr tx log buf msg fence first ws kb X in reached QG.entry_call start main sys ->reached main sys opcode h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya1 start ws ->mapped h ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->Yj h=Yj o ->YcA bs tx msg fence first o ev ->Yaj bs tx ->lreach opcode h site x ->YJ site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->let G:=fun u=>YbK u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yav u in let R:=YfH dir(w2n arr+128)(w2n tx)X(F:=HostMemory.HostMemory)in Yg0 start main sys ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbW bs tx log bo arr floor ->w2n(YE bs)+59<=w2n tx ->w2n msg+176<=w2n packet -> (forall p len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop p len ->owns p len) ->C x ->G x ->R x ->Ya9 x ev rec ->C z/\G z/\R z/\Ya9 z ev rec.
Proof.
intros D start main builder C Sys Hit U P Sponge Before After Work M B Eq Loc Order At Here En Run Bound G R(out&Init&Origin)Nib Sp Pl Bounds GapKey Room Cover Old Reg Covered Stack.
destruct(history_destruction_getter input ctxt s0 k sys h x z o root stack ev rec tail l a b site args body ls rt v lower kb bs pl rows n bo arr tx log buf msg fence first ws X D Sys Hit U P Sponge Before After Work M B Eq Loc Order At Here En Run Bound Old)as(Post&Keep).
split;[exact Post|].
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ At)Here En)as Into.
destruct(YgoA input ctxt s0 k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z D(reached_trans _ _ _ _ _ _ Sys Hit)U P M Eq B Loc Sponge Order At Here En Run Bound)as(key&Key&Ix&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(reached_trans _ _ _ _ _ _ Hit Into)as Path.
pose proof(YiX x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
assert(A:Ya y(strlit "addr")key)by reflexivity.
pose proof Bounds as(_&JB&BA&AT&AF).
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Visit.
assert(O:Yg0 start(Yh guestFn_get_account)y)by(exists out;exact(conj Init(reached_trans _ _ _ _ _ _ Origin Path))).
pose proof(Yvf bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x y eq_refl Reg)as Gy.
assert(K:Ycp bs tx msg fence first y key).
{ destruct Key as[Sep|New];[now left|right]. exact(Yca x y _ _ _ _ _ _(Ya0 x y _ _ _ _ _ eq_refl)New). }
split.
- destruct K as[Sep|Created].
+refine(Yig7 _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns y z v key D U P Nib Sp Pl ltac:(lia)ltac:(lia)O Visit Run Bound Room Cover A _(proj1 Gy)(proj2 Gy)).
intros call dst Rc Lc Slot.
exact(Yig9 call bs pl rows n bo arr tx log builder msg fence first dst key(YeA call bs tx msg fence first _ owns Rc(fun p len H=>Cover p len(or_introl H)))Lc GapKey Slot Sep).
+exact(YigB input ctxt s0 k lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns y z v key D U P Nib Sp Pl ltac:(lia)ltac:(lia)O Visit Run Bound Room Cover A Created(proj1 Gy)(proj2 Gy)).
- split.
+destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YPz dir tx(w2n arr+128)X x z Mx Covered _ Dom Byte _ _ _).
*intros h0 H0.
pose proof(proj1(proj1 Reg))as(hp&os&fs&wm&Ptr&_&Max&_).
unfold Yn in Ptr,H0;rewrite Ptr in H0;injection H0 as<-.
destruct(Yie(Yh guestFn_get_account)y z(w2n hp)_(proj1 Mx)ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity) (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Run)as(q&Q&Span).
exists q;exact(conj Q(proj1 Span)).
*refine(Yao(strlit "bal_accounts")Yht _(Yh guestFn_get_account,y)(proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
*refine(Yao(Yag false)Yht _(Yh guestFn_get_account,y)(proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
*intros base len Own High _ watch Cell;apply Keep;split;[unfold YD in Cell;lia|exists base,len;auto].
+destruct(YaK _ _ _(proj1 B))as((Fr&_&_) &_).
pose proof Stack as(_&_&_&base&ht&cap&fp&sp&_&_&_&_&_&_&_&Ptr&_&_&_&Top).
pose proof(proj1 I)as Live.
pose proof(proj2(proj2 I))as Reads.
pose proof(YwL bs tx msg fence first y key K Reads)as Query.
assert(Phase:YH4 true y tx key).
{ destruct Query as[[L|H]|[R0 _]].
- left;right;exact(Yi4S y bs pl rows n bo arr tx log builder msg fence first key Live Reads L).
- left;left;exact(conj(proj1 Reads)H).
- right;exact R0. }
refine(YfxX y z ev rec(w2n ev)Fr(N.le_refl _)_ _(YiU x y ev rec eq_refl Stack)).
*intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
-- exact(Yua y z _(proj1 Mx)Run _(or_introl eq_refl)).
-- exact(Yua y z _(proj1 Mx)Run _(or_intror(or_introl eq_refl))).
-- exact(Yua y z _(proj1 Mx)Run _(or_intror(or_intror(or_introl eq_refl)))).
-- exact(Yua y z _(proj1 Mx)Run _(or_intror(or_intror(or_intror eq_refl)))).
-- pose proof(YK9 y z sp v Mx Ptr Run)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Ptr].
*intros q Big;exact(YKL input ctxt s0 k y z v q sp lower bs pl rows n bo arr tx log builder msg fence first D Visit Live key Phase A Ptr ltac:(lia) (N.le_trans _ _ _(proj1 Fr)Big)U P Run Bound).
Qed.
End Qcbw.
Module Qcbx.
Import Qbu Qcbr QbOO.
Import Qcal QcXJ QkD Qcw Qev Qag Qb5 Qae Qdl QC0 Qan QaF Qap QFc Qfp QQ QbF Qac Qw7 QWL Qai QJ Qaj QQz QY QN Qau QYd QG Qzq QaD Qb3 Qas QcG Qcp QdZ QcZt Qlj Qaz Qct Qdv Qab.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD QbiM Qdl QbZ Qh0 Qas QT QU Qan QaF QaE QQ Qba Qac Qai Qaq QJ QbR Qab Qll Qnu QY QN SiteTracker QG.
Import QcVS Qfb.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Import QiD Qzv QE4 Qdl QbZ Qh0 QeA Qas QT Qag QU Qan QaF Qa6 QaE QQ Qba Qac Qai QJ QbR Qab Qaq Qaj Qll QDe QEp QY QN Qc5 SiteTracker QG Qaz.
Import QCp QcaX Qfb Qau Qat Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Import Qcbq QcaW QbiT QbYh QcIW Qat.
Theorem Yiix input ctxt initial k kb ws(X:word 64->N->Prop)cell dir floor packet stop(owns:word 64->N->Prop)s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yz in let builder:=BuilderKeyBuffer buf in Ya1 boot ws ->reached QG.entry_call boot main s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->eval s Yar=Some(ValWord(n2w 255)) ->Yco s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcA bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->YbC s log ->Ya9 s ev rec ->let G:=fun u=>YbK u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yav u in let R:=YfH dir(w2n arr+128)(w2n tx)X(F:=HostMemory.HostMemory)in Yg0 boot main s ->Ybe boot pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbW bs tx log bo arr floor ->w2n(YE bs)+59<=w2n tx ->w2n msg+176<=w2n packet -> (forall p len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop p len ->owns p len) ->forall h site args x body ls rt v z,reached main s opcode h ->Yj h=Yj s ->lreach opcode h site x ->YJ site(strlit "move_ether")args ->Yjw x bs pl rows n bo arr tx log buf msg fence first ws kb X ->G x ->R x ->Ya9 x ev rec ->QJ.entry_call x(strlit "move_ether")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yjw z bs pl rows n bo arr tx log buf msg fence first ws kb X/\G z/\R z/\Ya9 z ev rec.
Proof.
intros D boot main builder Work Sys U P Before After M Fetch B Loc Order Floor Time Init(Journal&Cap)AtStart G R(out&Out&Origin)Nib Sp Pl Bounds GapKey Room Cover.
intros h site args x body ls rt v z Hit Eq At Here Old Reg Covered Stack En Call Bound.
pose proof Bounds as(_&JB&BA&AT&AF).
assert(Words:forall base len watch,X base len ->YD base len watch ->w2n arr+128<=w2n base ->w2n base+len<=w2n tx ->Yjw z bs pl rows n bo arr tx log buf msg fence first ws kb X/\memory z watch=memory x watch).
{ intros base len watch O C Above End.
exact(Yiip input ctxt initial k kb ws X base len watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Work O C ltac:(lia)ltac:(destruct C;lia)Sys U P Before After M Fetch B Loc Order Floor Time Init Journal h site args x body ls rt v z Hit Eq At Here Old En Call Bound). }
split.
{ destruct Covered as(hp&parts&records&zones&index&H&Seed&Read).
destruct(Read(Yo index)88(or_intror(or_introl(conj eq_refl eq_refl))))as(O&Lo&Hi).
exact(proj1(Words _ _(Yo index)O ltac:(unfold YD;lia)Lo Hi)). }
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yd0 s h bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Init)as Ih.
destruct(YgoF input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower D Sys Hit U P Mh Eq(Ygj s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)Loc Floor Order Time Ih At Here)as(Ix&key&Sender&SR&Recipient&RR& ->).
pose proof(Y8 _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ Mh Path)as Mx.
pose proof(YeF _ _ _ _ _ _ _ _ _ Path Here En)as Into.
assert(Jx:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ assert(Keep:keeps_key(strlit "journal")YdE opcode=true)by(vm_compute;reflexivity).
rewrite(proj2(Yaf _ _(proj2(proj1 journal_globals_fixed))_ _ _ _(proj1 Mh)Keep Path)).
exact(eq_trans(f_equal(fun st=>FLOOKUP(globals st)(strlit "journal"))Eq)Journal). }
assert(Cx:FLOOKUP(globals x)(strlit "journal_cap")=Some(ValWord(n2w YbQ))).
{ assert(Keep:keeps_key(strlit "journal_cap")YdE opcode=true)by(vm_compute;reflexivity).
rewrite(proj2(Yaf _ _(proj2(proj2 journal_globals_fixed))_ _ _ _(proj1 Mh)Keep Path)).
exact(eq_trans(f_equal(fun st=>FLOOKUP(globals st)(strlit "journal_cap"))Eq)Cap). }
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Sender,Recipient;rewrite Sender,Recipient in Read.
destruct(FLOOKUP(locals x)(strlit "bal"))as[amount|]eqn:A in Read;[injection Read as<-|discriminate Read].
assert(Fn:FLOOKUP Yi(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_move_ether,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(reached_trans _ _ _ _ _ _ Hit Into)as Seg.
pose proof(reached_trans _ _ _ _ _ _ Sys Seg)as Visit.
pose proof(YgB x y bs tx msg fence first key(Ya0 x y bs tx msg fence first eq_refl)SR)as Sy.
split.
{ pose proof(Yvf bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x y eq_refl Reg)as Gy.
exact(Yigx input ctxt initial k lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns y z v key(ev+n2w 240)%w D U P Nib Sp Pl ltac:(lia)ltac:(lia) (ex_intro _ out(conj Out(reached_trans _ _ _ _ _ _ Origin Seg)))Visit Room Cover eq_refl eq_refl Sy RR(conj Jx Cx)Bounds GapKey(proj1 Gy)Call Bound(proj2 Gy)). }
split.
+destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
refine(YPz dir tx(w2n arr+128)X x z Mx Covered _ Dom Byte _ _ _).
*intros h0 H0.
pose proof(proj1(proj1 Reg))as(hp&os&fs&wm&Ptr&_&Max&_).
unfold Yn in Ptr,H0;rewrite Ptr in H0;injection H0 as<-.
destruct(Yie(Yh guestFn_move_ether)y z(w2n hp)_(proj1 Mx)ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity) (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Call)as(q&Q&Span).
exists q;exact(conj Q(proj1 Span)).
*refine(Yao(strlit "bal_accounts")Yht _(Yh guestFn_move_ether,y)(proj1 Mx)_ _ _ Call);vm_compute;reflexivity.
*refine(Yao(Yag false)Yht _(Yh guestFn_move_ether,y)(proj1 Mx)_ _ _ Call);vm_compute;reflexivity.
*intros base len Own High End watch Cell;exact(proj2(Words base len watch Own Cell High End)).
+destruct(YaK _ _ _(proj1 B))as((Fr&_&_) &_).
pose proof Stack as(_&_&_&base&ht&cap&fp&sp&_&_&_&_&_&_&_&Ptr&_).
pose proof AtStart as(_&_&_&b0&ht0&cap0&fp0&sp0&_&_&_&_&_&_&_&P0&F0&_&Le&Top).
destruct(YgoO input ctxt initial k lower y v z bs pl rows n bo arr tx log builder msg fence first key(ev+n2w 240)%w D U P Visit Call Bound(Yd0 x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)Jx eq_refl eq_refl Sy RR)as(_&_&_&_&High).
refine(YfxX y z ev rec(w2n ev)Fr(N.le_refl _)_ _(YiU x y ev rec eq_refl Stack)).
*intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]];try(apply(YhrX y z _(proj1 Mx)Call);cbn[YhrV List.map List.In];tauto).
transitivity(Some(ValWord sp));[exact(YhrU y z sp v Mx Ptr Call)|symmetry;exact Ptr].
*intros q Big;pose proof(N.le_trans _ _ _(proj1 Fr)Big)as Hi.
refine(High q Hi(YgQT input ctxt initial k h q lower D U P(reached_trans _ _ _ _ _ _ Sys Hit)Hi _ move y z _ Into Call Bound)).
rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exists fp0,sp0;repeat split;try assumption;lia.
Qed.
End Qcbx.
Module Qcby.
Import Qb5 Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT QiN QeR QQ Qab QJ Qau Qae Qad.
Open Scope N_scope.
Import Qa9 QaT.
Import QcXL QkD QcSS QazI QcG Qcp QbOs QcXM QcXJ.
Theorem Yiiy {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top old fresh warm sel:mapped s ->YIA s bs tx msg fence first hp old fresh warm owns ->YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->Yav s ->YfH dir(w2n arr+128) (w2n tx)sel s ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy -> (forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->memaddrs t=memaddrs s ->be t=be s -> (forall a,Yi1 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a) -> (forall a,w2n a+8<=w2n tx ->memory t a=memory s a) ->YbK t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav t/\YfH dir(w2n arr+128) (w2n tx)sel t.
Proof.
intros M Layout(_&Cat)Links C0 End Al Grow Keys Dom Byte Keep Low.
pose proof C0 as(h&parts&records&zones&ix&Ptr&Frozen&Span).
pose proof Layout as(H&_&_&_&Fit&_&_&_&Bs&Ts&_).
unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
assert(Cold:forall a,Yi1 bs tx msg(old++fresh)a ->memory t a=memory s a).
{ intros a C;apply Keep.
destruct C as[B|[T|[MsgCell|(i&b&n0&I&Seg&Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists i,b,n0;split;[apply in_or_app;now left|auto]. }
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(apply Keys;cbn;tauto).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(apply Keys;cbn;tauto).
split.
- split.
+refine(YiZd s bs tx msg fence first hp old fresh warm owns Layout t top End Al Grow BG TG Dom Byte _).
intros a C;now apply Keep.
+refine(YiZc s t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top old fresh warm(w2n tx)parts records zones ix M Cat Layout Cold End(proj1 Grow) (Keys _ _) (Keys _ _)Dom Byte Frozen _).
*cbn;tauto.
*cbn;tauto.
*intros b len P a C;apply Low;pose proof(Span b len P)as(_&_&Hi).
unfold YD in C;lia.
- split;[exact(YiMz s t bs tx msg fence first hp top old fresh warm owns Layout Cold End(proj1 Grow) (eq_trans BG Bs)(eq_trans TG Ts)Dom Byte Links)|].
refine(YPz dir tx(w2n arr+128)sel s t M C0 _ Dom Byte(Keys _ _) (Keys _ _)_).
+intros h0 P0;unfold Yn in H,P0;rewrite H in P0;injection P0 as<-;exists top;exact(conj End(proj1 Grow)).
+cbn;tauto.
+cbn;tauto.
+intros base len Own High Hi watch Cell;apply Low;unfold YD in Cell;lia.
Qed.
End Qcby.
Module Qcbz.
Import Qcby Qb5 Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaD QZ QT QaE QiN QeR QQ Qac Qab QJ QN.
Open Scope N_scope.
Import Qa9 QaR QaT.
Import QkD QcG Qcp QbOs.
Import QcZt Qcbu Qba5 QbYe Qct QbOO Qbl5 QbXb QblU Qas QZ QT Qag Qa4 Qap QfB QaG QaE QeR QQ Qac QJ QN QG QA1 Qb5 Qup.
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
Import QiD QAC QbZQ QblR QbYi QbiV Qdl QbZ QI8 Qh0 Qas QZ QT Qag Qcu Qan Qmj QaF QfB QaG Qah QaE QQ Qba Qbu Qac Qai QJ Qll QDe QY QN Qc5 Qat SiteTracker QG.
Import QcVW Qfb Qab Qaq QaR.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Theorem Yiiz input ctxt initial k kb ws X cell dir floor packet(stop:word 64) (owns:word 64->N->Prop)s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yz in let builder:=BuilderKeyBuffer buf in Ykl s bs tx msg fence first ev ->Y7 s bs tx msg fence first X -> (forall p len,YcF s ev p len ->X p len) ->reached QG.entry_call boot main s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->eval s Yar=Some(ValWord(n2w 255)) ->Yco s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcA bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->let G:=fun u=>YbK u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yav u in let R:=YfH dir(w2n arr+128)(w2n tx)X(F:=HostMemory.HostMemory)in(forall p len,YS bs pl rows n bo arr tx log builder fence first p len ->owns p len) ->forall h site args x body ls rt v z,reached main s opcode h ->Yj h=Yj s ->lreach opcode h site x ->YJ site(strlit "emit_transfer_log")args ->Yjw x bs pl rows n bo arr tx log buf msg fence first ws kb X ->G x ->R x ->Ya9 x ev rec ->QJ.entry_call x(strlit "emit_transfer_log")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yjw z bs pl rows n bo arr tx log buf msg fence first ws kb X/\G z/\R z/\Ya9 z ev rec.
Proof.
intros D boot main builder Res R0 Incl Sys U P Before After M Fetch B Loc Order Floor Time Init Journal G R Cover.
intros h site args x body ls rt v z Hit Eq At Here Old Reg Covered Stack En Call Bound.
assert(Words:forall watch,w2n watch+8<=w2n tx ->Yjw z bs pl rows n bo arr tx log buf msg fence first ws kb X/\memory z watch=memory x watch).
{ intros watch End;exact(Yiiu input ctxt initial k kb ws X watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Res R0 Incl End Sys U P Before After M Fetch B Loc Order Floor Time Init Journal h site args x body ls rt v z Hit Eq At Here Old En Call Bound). }
split;[exact(proj1(Words bs ltac:(lia)))|].
pose proof(reached_root Yz s)as Site.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:YcG s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaK _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(YKM input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDo h x site args At Here))as Prefix.
assert(Slot:Yl s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YGY s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ guestAst _ initial D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Y8 _ _ _ _ At)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeF _ _ _ _ _ _ _ _ _ Trail Here En)as Into.
pose proof(eq_trans(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Yvw Trail))Eh)as Ex.
destruct En as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Ygte input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDo h x site args At Here))as Rel.
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit Into))as Visit.
assert(Pre:Ycb s y bs tx msg fence first).
{ intros X0 RT;exact(Ya0 x y _ _ _ _ _ eq_refl X0(proj1(Rel X0 RT))). }
pose proof(Yvf bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x y eq_refl Reg)as((Runtime&Cat) &Links).
destruct Runtime as(hp&old&fresh&warm&Layout).
pose proof Layout as(H&Align&Lim&BT&TF&FM&MF&FH&Bs&Ts&Bl&Tr&Wm&Gr&ND&Bounds).
assert(Lay:Yhe y bs pl rows n bo arr tx log builder msg fence first hp old fresh warm).
{ refine(conj H(conj Align(conj Lim(conj BT(conj TF(conj FM(conj MF(conj FH(conj Bs(conj Ts(conj Bl(conj Tr(conj Wm _))))))))))))).
split;[split;[|exact(proj2 Gr)]|split;[exact ND|intros p len O;exact(Bounds p len(Cover p len O))]].
intros r I;destruct(proj1 Gr r I)as(Ready&Apart).
exact(conj Ready(fun b1 len p bytes O=>Apart b1 len p bytes(Cover b1 len O))). }
destruct(YgNP y z _ hp v(or_introl eq_refl)Mx H Align Lim Call)as(top&Pt&Al&Span).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals z)key=FLOOKUP(globals y)key).
{ intros key[<-|[<-|[<-|[<-|[]]]]];lazymatch goal with|- FLOOKUP _ ?key=_=>exact(YbU _ _(YbM key 10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)y z _(proj1 Mx)Call)end. }
assert(Keep:forall a,Yi1 bs tx msg((old++fresh)++warm)a ->memory z a=memory y a).
{ intros a0 Cell;exact(Ygti input ctxt initial k s y z ev rec l hp v a0 bs pl rows n bo arr tx log builder msg fence first old fresh warm D M0 Visit Fr Ev Ex Packet Slot Header After Res Pre Lay(or_introl Cell)Call). }
destruct(Yiiy y z bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet)hp top old fresh warm X Mx Layout(proj1(Yvf bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x y eq_refl Reg))Links(Yo8 dir(w2n arr+128) (w2n tx)X x y eq_refl Covered)Pt Al Span Keys Dom Byte Keep(fun p H0=>proj2(Words p H0)))as(Gz&Lz&Rz).
split;[exact(conj Gz Lz)|split;[exact Rz|]].
- refine(YfxX y z ev rec(w2n ev)Fr(N.le_refl _)_ _(YiU x y ev rec eq_refl Stack)).
+intros key[<-|[<-|[<-|[<-|[<-|[]]]]]];lazymatch goal with|- FLOOKUP _ ?key=_=>exact(YbU _ _(YbM key 10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)y z _(proj1 Mx)Call)end.
+intros a0 Above;exact(YgQM input ctxt initial k y z ev hp v a0 D M0 Visit Fr Ex H Lim(or_intror(N.le_trans _ _ _(proj1 Fr)Above)) (YgTt s x ev rec a0 Packet Fr Header Above)Call).
Qed.
End Qcbz.
Module Qcc0.
Import Qb5.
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
Import QbYY QbZ QKh Qci QZ QT QU QbAm QD6 QE1 Qwr Qaa Qap QbDq QQ QJ Qey QN QDa QjR SiteTracker Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qbie Qcby Qct QbOO QkD QcG Qcp Qa4.
Import ListNotations.
Theorem Yij0 {F}(s x t:state 64 F)ev rec tail bs tx msg fence first hp tab ok on oo oc size stride key value ret pl rows n bo arr log buf cell dir floor owns packet bytes sel:Ycx s bs tx msg fence first((ev,rec)::tail) ->Yn s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->Yl s ev 136=Word tab ->YsR tab ok on oo ev stride oc ->YnX s tab ok on oo oc size stride ->w2n rec+104<=w2n oo ->QbYY.covered_step s x tx msg ->memaddrs x=memaddrs s -> (forall a,YTO s tab a ->memory x a=memory s a) ->mapped x ->YgZ x ->Ya x(strlit "t")tab ->Ya x(strlit "key")key ->FLOOKUP(locals x)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,x)=(Some(panSem.Return ret),t) ->Ycb s x bs tx msg fence first -> (forall a,w2n a+8<=w2n tx ->memory t a=memory x a) ->let G:=fun u=>YbK u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes/\Yav u in let Read:=YfH dir(w2n arr+128)(w2n tx)sel(F:=F)in YH ev ->G x ->Read x ->Ya9 x ev rec ->G t/\Read t/\Ya9 t ev rec.
Proof.
intros Res H Msg Tx Pub Order R BoundRec Step Dom Keep M(h&P&Lo&Max&A)T K V Run.
destruct(Step hp H)as(z&Z&Le&Cover).
pose proof(Ydo x h z P Z)as Id;subst z.
assert(Rx:YnX x tab ok on oo oc size stride).
{ apply(YWM s x tab ok on oo oc size stride R Dom);[|exact Keep].
intros low(q&Q&Bound&_);pose proof(Ydo s hp q H Q)as Eq;subst q.
exists h;exact(conj P(conj(N.le_trans _ _ _ Bound Le)Max)). }
destruct(YIQ(w2n h)x t _ M(ex_intro _ h(conj P(conj(N.le_refl _)Max)))Run Logic.I)as(top&Pt&More&Cap).
destruct(Y2t x t _ M(ex_intro _ h(conj P A))Run Logic.I)as(q&Q&Al);rewrite Pt in Q;injection Q as<-.
intros Pre Low G Read Fr((Tables&Cat) &Links)C0 Stack.
pose proof Tables as(h0&old&fresh&warm&Layout).
pose proof(Ydo x h h0 P(proj1 Layout))as Eq0;subst h0.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(Keys:forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)nm=FLOOKUP(globals x)nm).
{ intros nm[<-|[<-|[<-|[<-|[]]]]];lazymatch goal with|- FLOOKUP _ ?name=_=>exact(YbU _ _(YbM name 10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)x t _(proj1 M)Run)end. }
assert(Post:YbK t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes/\Yav t/\Read t).
{ refine(Yiiy x t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes h top old fresh warm sel M Layout(conj Tables Cat)Links C0 Pt Al(conj More Cap)Keys D Byte _ Low).
pose proof Layout as(_&_&_&_&_&_&_&_&_&_&Bl&Tr&W&Gr&_).
intros a A0.
assert(Fz:YfPC x h bs tx msg owns a)by(exists old,fresh,warm;auto).
pose proof(YfPD x h bs tx msg fence first owns Tables P a Fz)as Bound.
apply(Yf83 x t tab ok on oo key a oc size stride value ret Rx M T K V Run).
- exists h;exact(conj P(conj Bound Max)).
- assert(Hd:forall off,off<88 ->Yl x tab off=Yl s tab off).
{ intros off Small;unfold Yl;apply Keep;left.
pose proof Order as(_&_&_&_&Room);pose proof(w2n_lt ev).
rewrite Yq by lia;lia. }
intros keys nodes ord cap A1 A2 A3 A4 Small.
rewrite Hd in A1,A2,A3,A4 by lia.
exact(Ygol s x h owns ev rec tail bs tx msg fence first hp tab ok on oo oc size stride a Res H Pub Order R(N.le_trans _ _ _ Bound Max)Pre Fz keys nodes ord cap A1 A2 A3 A4 Small).
}
destruct Post as(Reg&L&New).
split;[exact(conj Reg L)|split;[exact New|]].
refine(YfxX x t ev rec(w2n ev)Fr(N.le_refl _)_ _ Stack).
- intros nm[<-|[<-|[<-|[<-|[<-|[]]]]]];lazymatch goal with|- FLOOKUP _ ?name=_=>exact(YbU _ _(YbM name 10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)x t _(proj1 M)Run)end.
- intros p Big;refine(Yf6R x t tab ok on oo key p oc size stride value ret Rx M T K V Run(N.le_trans _ _ _(proj1 Fr)Big)_).
destruct Order as(Floor&O&N&Kt&Tab);unfold YGl,Yuk;lia.
Qed.
End Qcc0.
Module Qcc1.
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
Import QbYY QbZU QAC QbZ Qbid QeS Qci QZ QT QIv QE1 Qcu Qwr Qap QfB QaG Qzp QQ Qkl Qac Qbr Qaq QJ Qey QN SiteTracker Qc9 Qjf Qae Qak.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcc0 Qct QkD QcG Qcp QcZt Qcbt.
Import QiD QbZR QAC QbZQ QblR QbYi QbiV QbiX Qdl QbZ QI8 Qbid Qh0 Qas QZ QT Qag Qcu Qan Qmj QaF QfB QaG Qah QcLU QaE QQ Qba Qbu Qac Qai QJ QcVR QDe QY Qnc QN Qc5 Qat SiteTracker QG.
Import Qcbs Qfb Qbie Qll Qab Qaq QaR Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Theorem Yij1(s h x t:S)ev rec tail bs tx msg fence first hp site args body ls rt ret pl rows n bo arr log buf cell dir floor owns packet(stop:word 64)sel:mapped h ->YF h ev ->YH ev ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yn s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->YcG s ev rec ->QbYY.covered_step s x tx msg ->memaddrs x=memaddrs s -> (forall tab,Yl s ev 136=Word tab ->forall a,Yzu s tab ev a ->memory x a=memory s a) ->YgZ x ->lreach opcode h site x ->YJ site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return ret),t) ->Ycb s x bs tx msg fence first -> (forall a,w2n a+8<=w2n tx ->memory t a=memory x a) ->let G:=fun u=>YbK u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yav u in let Read:=YfH dir(w2n arr+128)(w2n tx)sel(F:=HostMemory.HostMemory)in G x ->Read x ->Ya9 x ev rec ->G t/\Read t/\Ya9 t ev rec.
Proof.
intros M Ev Fr Res H Msg Tx(tab&ok&on&oo&oc&size&stride&Pub&R&Order&_&BoundRec&_)Step Dom Keep Heap At Here(vs&Args&Look&Tick)Run.
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Mu.
pose proof(eq_trans(proj2(Yo2 _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Yvw At))Ev)as Eu.
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mu)setter_decl Look)as Eq;subst body.
rewrite(proj1 Mu)in Look;destruct(Y2u _ _ _ Look)as(d&key&val& -> &T&K&V).
pose proof(Ygi _ _ _ _ _ _ At Here)as In;rewrite deletion_arguments in In.
destruct In as[<-|[]].
destruct(QeS.mmap_nth _ _ _ 0%nat _ Args eq_refl)as(w& [= <-] &Arg).
assert(Slot:Yl x ev 136=Word tab).
{ unfold Yl;rewrite(Keep tab Pub _(or_intror(or_introl eq_refl)));exact Pub. }
change(eval x(Yhb 136)=Some(ValWord d))in Arg.
rewrite(Yfl x ev 136 tab Eu(Ycr x ev 136 Mu Fr ltac:(lia)eq_refl)Slot)in Arg.
injection Arg as<-.
set(y:=set_locals ls(dec_clock x)).
pose proof(YHC s x y tx msg Step(YOE x y tx msg eq_refl eq_refl eq_refl))as Sy.
intros Pre Low G Read Reg Covered Stack.
exact(Yij0 s y t ev rec tail bs tx msg fence first hp tab ok on oo oc size stride key(Word val)ret pl rows n bo arr log buf cell dir floor owns packet(w2n stop-w2n packet)sel Res H Msg Tx Pub Order R BoundRec Sy Dom(fun a D=>Keep tab Pub a(or_intror(or_intror D)))Mu Heap T K V Run(Yfr s x y _ _ _ _ _ Pre(Ya0 x y _ _ _ _ _ eq_refl))Low Fr(Yvf bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x y eq_refl Reg) (Yo8 dir(w2n arr+128) (w2n tx)sel x y eq_refl Covered)(YiU x y ev rec eq_refl Stack)).
Qed.
Theorem Yij2 input ctxt initial k kb ws X cell dir floor packet(stop:word 64) (owns:word 64->N->Prop)s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yz in let builder:=BuilderKeyBuffer buf in Ykl s bs tx msg fence first ev ->Y7 s bs tx msg fence first X -> (forall p len,YcF s ev p len ->X p len) ->reached QG.entry_call boot main s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->eval s Yar=Some(ValWord(n2w 255)) ->Yco s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcA bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->let G:=fun u=>YbK u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yav u in let R:=YfH dir(w2n arr+128)(w2n tx)X(F:=HostMemory.HostMemory)in forall h site args x body ls rt v z,reached main s opcode h ->Yj h=Yj s ->lreach opcode h site x ->YJ site(strlit "htab_set")args ->Yjw x bs pl rows n bo arr tx log buf msg fence first ws kb X ->G x ->R x ->Ya9 x ev rec ->QJ.entry_call x(strlit "htab_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yjw z bs pl rows n bo arr tx log buf msg fence first ws kb X/\G z/\R z/\Ya9 z ev rec.
Proof.
intros D boot main builder Log R0 Incl Sys U P Before After M Fetch B Loc Order Floor Time Init Journal G Read.
intros h site args x body ls rt v z Hit Eq At Here Old Reg Covered Stack En Call Bound.
assert(Words:forall watch,w2n watch+8<=w2n tx ->Yjw z bs pl rows n bo arr tx log buf msg fence first ws kb X/\memory z watch=memory x watch).
{ intros watch End;exact(Yiis input ctxt initial k kb ws X watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Log R0 Incl End Sys U P Before After M Fetch B Loc Order Floor Time Init Journal h site args x body ls rt v z Hit Eq At Here Old En Call Bound). }
split;[exact(proj1(Words bs ltac:(lia)))|].
pose proof(reached_root Yz s)as Site.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:YcG s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaK _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Prev:Ycb s x bs tx msg fence first).
{ refine(YgSs h x site args(fun u=>Ycb s u bs tx msg fence first)Mh _ _ _ At Here).
- intros u w Data Dm By Pre own0 Rtmp.
refine(Yji u w bs tx msg fence first own0(Pre own0 Rtmp)Dm By _ _).
+intros name _;now rewrite(f_equal snd Data:globals w=globals u).
+intros p _;now rewrite(f_equal fst Data:memory w=memory u).
- intros mid Path own0 Rtmp.
exact(proj1(Ygte input ctxt initial k main s h mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path own0 Rtmp)).
- intros q u argv p ls0 rt0 w val A C Ent R Pre.
pose proof(YKM input ctxt initial k main s h u s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDo h u q argv A C))as Prefix.
assert(Slot:Yl s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YGY s u ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ guestAst _ initial D)).
pose proof(Y8 _ _ _ _ A)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeF _ _ _ _ _ _ _ _ _ Trail C Ent)as Into.
pose proof(eq_trans(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Yvw Trail))Eh)as Ex.
destruct Ent as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of R with evaluate(_,?st)=_=>set(y:=st)in*end.
exact(Ygok input ctxt initial k s y w ev rec bs tx msg fence first val D M0(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit Into))Fr Ex Packet Log Header(Yfr s u y _ _ _ _ _ Pre(Ya0 u y _ _ _ _ _ eq_refl))R). }
destruct(Yi3l input ctxt initial k main s s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log(fun h' mid H E Path=>Y15 input ctxt initial k main s h' mid s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)h site args x Hit Eq At Here)as(Hx&Cov&Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
pose proof(path_mapped _ _ _ _ Mh(Y8 _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1(proj2(proj1(proj2 B))))as Chain.
pose proof(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))as Dom.
exact(Yij1 s h x z ev rec tail bs tx msg fence first hp site args body ls rt v pl rows n bo arr log buf cell dir floor owns packet stop X Mh Eh Fr Chain Ptr ltac:(lia)ltac:(lia)Packet Cov Dom Cells Hx At Here En Call Prev(fun p H0=>proj2(Words p H0))Reg Covered Stack).
Qed.
End Qcc1.
Module Qcc2.
Import QAC Qg0 Qab QaK Qaa QZ QaO QbVJ QbVn QbVm Qct.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbf QMm QbVH QbVI Qh0 QT Qcu Qap Qcf QaV Qbo Qzp QpI QQ QbF Qac QdF Qaj Qaq QJ Qfz QN SiteTracker.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Lemma Yij3 {F}(h x z:state 64 F)ev rec q r:code h=Yi ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->YH ev ->YI8 q=true ->lreach opcode h q x ->evaluate(q,x)=(r,z) ->YaX r ->Ya9 x ev rec ->Ya9 z ev rec.
Proof.
intros C Ev(Lo&Hi&_)Check At Run Flow Live.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply orb_true_iff in Check as[Check|Sq].
- assert(Read:YmY(fun _=>false)q=true).
{ destruct q;cbn[Yqe]in Check;try discriminate Check;cbn[Qaj.YmY Qab.YmY];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false))by(intros f Impossible;discriminate Impossible).
pose proof(YgH _ NoCalls q Read x z r(Ydb _ _ _ _ C At)Run)as Eq.
exact(YiU x z ev rec Eq Live).
- destruct q;try discriminate Sq.
lazymatch type of Sq with YwN _ ?a ?e=true=>rename a into dstExp;rename e into valExp end.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dstExp)as[[[dst]| |]|]eqn:A,(eval x valExp)as[v|]eqn:V;try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YB8 _ _ _ x ev dst v Sq Ev A V)as(i&wv&In& -> & ->).
refine(YgJs x z ev rec(proj2(Ybr _ _ _ _ Run))_ Live).
intros j J;unfold QZ.Yl.
apply(proj2(proj2(YbT _ _ _ _ _ _ A V Run)));intro Eq.
destruct In as[<-|[]];change scratchEnd with 2965299200 in Hi.
apply(f_equal w2n)in Eq;cbn[List.In]in J.
rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem Yij4 {F}(h t:state 64 F)ev rec(P:state 64 F->Prop)r lower:mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev -> (forall x y,mapped x ->YlR x y ->P x ->P y) -> (forall site f args x body ls rt v z,List.In f YOK ->lreach opcode h site x ->YJ site f args ->P x ->Ya9 x ev rec ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->P z/\Ya9 z ev rec) ->P h ->Ya9 h ev rec ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->P t/\Ya9 t ev rec.
Proof.
intros M Ev Fr Move Write Init Entry Run Good Time.
assert(Active:forall q x,lreach opcode h q x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev)).
{ intros q x L;exact(eq_trans(proj2(Yo2 _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Yvw L))Ev). }
refine(YEx opcode h(fun u=>P u/\Ya9 u ev rec)YI8 Yzv M _ _ _ destruct_checked r t(conj Init Entry)Run _).
- intros x y Mx Eq D B(Px&Sx);split;[|exact(YiU x y ev rec Eq Sx)]. refine(Move x y Mx _ Px).
refine(conj(f_equal snd Eq)(conj D(conj B _)));intros;now rewrite(f_equal fst Eq:memory y=memory x).
- intros q Check x o z L(Px&Sx)Body Flow.
split;[|exact(Yij3 h x z ev rec q o(proj1 M)(proj1 Sx)Fr Check L Body Flow Sx)].
exact(Move x z(path_mapped _ _ _ _ M(Y8 _ _ _ _ L)) (YgQI h x z ev q o(proj1 M)(Active q x L)Fr Check L Body Flow)Px).
- intros site f args Check Here x body ls rt o z L(Px&Sx)En Body Flow.
pose proof(Y8 _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold Yzv in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[[Read|Gas]|Mask]|W].
+destruct En as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
pose proof(Yb3 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)as Eq.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split;[|exact(YiU x z ev rec Eq Sx)].
refine(Move x z Mx(conj(f_equal snd Eq)(conj D(conj B _)))Px);intros;now rewrite(f_equal fst Eq:memory z=memory x).
+split;[|exact(YgJt x z ev rec f args body ls rt o Mx Fr Sx Gas En Body Flow)].
exact(Move x z Mx(YU0 x z ev f args body ls rt o Mx Fr(Active site x L)Gas En Body Flow)Px).
+apply bool_decide_spec in Mask;subst f.
split;[exact(Move x z Mx(YSx x ev(strlit "to_address_masked")args 0 body ls rt o z eq_refl Mx Fr(Active site x L)En Body Flow)Px)|].
destruct(YcD x z(strlit "to_address_masked")args body ls rt o(proj1 Mx)ltac:(vm_compute;reflexivity)En Body Flow)as(v& ->).
assert(Look:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Look)as ->.
pose proof Fr as(_&Hi&_);change scratchEnd with 2965299200 in Hi.
destruct(Yxy(set_locals ls(dec_clock x))z ev v(proj1 Mx) (Active site x L)ltac:(change(dimword 64)with 18446744073709551616;lia)Body)as(G&W).
refine(YgJs x z ev rec G _ Sx).
intros j J;unfold QZ.Yl;apply W;left;cbn[List.In]in J.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+apply Ync in W.
pose proof((proj1(List.forallb_forall _ _))YgQJ f W)as Quiet.
destruct(YcD _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v& ->).
pose proof(YeF _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya7 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
exact(Write site f args x body ls rt v z W L Here Px Sx En Body ltac:(lia)).
- destruct r;exact Good||contradiction.
Qed.
End Qcc2.
Module Qcc3.
Import Qcc2 QAC Qct QaD QcZu.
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
Import QbUv QbUy QbVJ Qas QT Qap QaE QaV QQ Qaq QJ Qfb Qsv QN SiteTracker.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Import QtD Qlj QcZv QcZt QcXJ QkD Qas QcG Qcp Qb3 Qae Qab.
Import QMm.
Theorem Yij5(h t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log buf msg fence first kb ws lower r cell dir floor packet stop(owns sel:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in let G:=fun u=>YbK u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yav u in let Read:=YfH dir(w2n arr+128)(w2n tx)sel(F:=HostMemory.HostMemory)in let I:=fun x=>Yjw x bs pl rows n bo arr tx log buf msg fence first ws kb sel/\G x/\Read x in(forall p len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop p len ->owns p len) ->w2n msg+176<=w2n packet ->mapped h ->YH ev ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (forall site f args x body ls rt v z,List.In f YOK ->lreach opcode h site x ->YJ site f args ->I x ->Ya9 x ev rec ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->I z/\Ya9 z ev rec) ->I h ->Ya9 h ev rec ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->I t/\Ya9 t ev rec.
Proof.
intros builder G Read I Sub Room M Fr Before After Writers Init Stack Run Good Time.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
assert(Older:forall x y:state 64 HostMemory.HostMemory,mapped x ->memaddrs y=memaddrs x ->be y=be x -> (forall k,List.In k Yjt ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) -> (forall p,w2n p+8<=scratchStart ->memory y p=memory x p) ->G x ->G y/\(Read x ->Read y)).
{ intros x y Mx D B Keys W Rx.
pose proof(proj1(proj1 Rx))as(hp&os&fs&wm&Ptr&_&Max&BL&TL&MF&Fst&Limit&_).
change(w2n hp<=scratchStart)in Max.
split;[exact(Yi1D bs pl rows n bo arr tx log buf cell dir floor msg fence first packet _ owns x y hp Mx Owned Room D B Ptr Keys(fun a Bound=>W a(N.le_trans _ _ _ Bound Max))Rx)|].
intro C;refine(YPz dir tx(w2n arr+128)sel x y Mx C _ D B _ _ _).
- intros p H;exists p;split;[unfold Yn;rewrite Keys by(cbn;tauto);exact H|lia].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros p len O _ End q(_&Eq);apply W;lia. }
assert(Move:forall x y,mapped x ->YlR x y ->I x ->I y).
{ intros x y Mx Op(Pre&Rx&C).
pose proof Op as(Gl&D&B&W).
destruct(Older x y Mx D B ltac:(intros;now rewrite Gl)W Rx)as(Ry&Cy).
exact(conj(YyU x y bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After Op Pre)(conj Ry(Cy C))). }
exact(Yij4 h t ev rec I r lower M(proj1 Stack)Fr Move Writers Init Stack Run Good Time).
Qed.
End Qcc3.
Module Qcc4.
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
Import QiD QAC QbZQ QblR QbYi QbiV Qdl QI8 Qas QT Qan Qmj QaF QaE QQ Qba Qbu Qac Qai QJ Qll QDe QN Qc5 Qat SiteTracker QG.
Import QcVW Qfb Qab QaR Qcbp Qcbq Qcac Qcal Qcbr Qcbt Qcbu QbR.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Import Qcbv Qcam Qcbw Qcbx Qcbz Qcc1 Qcc3 Qzq QdZ Qdv QkD QcG Qcp Qb3 QaD Qbu Qct QaV Qaz QAC.
Theorem Yij6 input ctxt initial k kb ws(X:word 64->N->Prop)cell dir floor packet stop(owns:word 64->N->Prop)s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yz in let builder:=BuilderKeyBuffer buf in Ya1 boot ws ->reached QG.entry_call boot main s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->eval s Yar=Some(ValWord(n2w 255)) ->Yco s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcA bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->YbC s log ->Ya9 s ev rec ->let G:=fun u=>YbK u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yav u in let R:=YfH dir(w2n arr+128)(w2n tx)X(F:=HostMemory.HostMemory)in Yg0 boot main s ->Ybe boot pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbW bs tx log bo arr floor ->w2n(YE bs)+59<=w2n tx ->w2n msg+176<=w2n packet -> (forall p len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop p len ->owns p len) -> (forall p len,X p len ->owns p len) ->Ykl s bs tx msg fence first ev ->Y7 s bs tx msg fence first X -> (forall p len,YcF s ev p len ->X p len) ->forall h t r,reached main s opcode h ->Yj h=Yj s ->Yjw h bs pl rows n bo arr tx log buf msg fence first ws kb X ->G h ->R h ->Ya9 h ev rec ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->G t/\Ya9 t ev rec.
Proof.
intros D boot main builder Cache Sys U P Before After M Fetch B Loc Order Floor Time Init Journal Start G R Out Nib Sp Pl Bounds Gap Room Sub Incl Res R0 Pack.
intros h t r Hit Eq Seed Gh Rh Sh Run Good Cut.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Ygj s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)as Bh.
destruct(YaK _ _ _(proj1 B))as((Fr&_&_) &_).
assert(Base:forall p len,YS bs pl rows n bo arr tx log builder fence first p len ->owns p len)by(intros p len O;exact(Sub p len(or_introl O))).
refine((fun result=>conj(proj1(proj2(proj1 result)))(proj2 result)) (Yij5 h t ev rec bs pl rows n bo arr tx log buf msg fence first kb ws lower r cell dir floor packet stop owns X Sub Room Mh Fr Before After _(conj Seed(conj Gh Rh))Sh Run Good Cut)).
intros site f args x body ls rt v z Name At Here(Old&Reg&Covered)Stack En Call Bound.
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- destruct(Yiiv s bs pl rows n bo arr tx log buf msg fence first kb ws X Before After cell dir floor packet(w2n stop-w2n packet)owns h x z root stack ev rec tail l a b site args body ls rt v Base Incl Mh Bh At Here En Call Old Reg Covered Stack)as(Post&Gz&Rz&Sz).
exact(conj(conj Post(conj Gz Rz))Sz).
- destruct(YihA input ctxt initial k s h x z s root stack ev rec tail l a b site args body ls rt v lower kb bs pl rows n bo arr tx log buf msg fence first ws X cell dir floor packet stop owns D Sys Hit U P Bound Floor Before After Cache Mh Bh At Here En Call Out Nib Sp Pl Bounds Gap Room Sub Old Reg Covered Stack)as(Post&Gz&Rz&Sz).
exact(conj(conj Post(conj Gz Rz))Sz).
- destruct(Yiiw input ctxt initial k s h x z s root stack ev rec tail l a b site args body ls rt v lower kb bs pl rows n bo arr tx log buf msg fence first ws X cell dir floor packet stop owns D Sys Hit U P Floor Before After Cache Mh Bh Eq Loc Order At Here En Call Bound Out Nib Sp Pl Bounds Gap Room Sub Old Reg Covered Stack)as(Post&Gz&Rz&Sz).
exact(conj(conj Post(conj Gz Rz))Sz).
- destruct(Yiix input ctxt initial k kb ws X cell dir floor packet stop owns s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Cache Sys U P Before After M Fetch B Loc Order Floor Time Init Journal Start Out Nib Sp Pl Bounds Gap Room Sub h site args x body ls rt v z Hit Eq At Here Old Reg Covered Stack En Call Bound)as(Post&Gz&Rz&Sz).
exact(conj(conj Post(conj Gz Rz))Sz).
- destruct(Yiiz input ctxt initial k kb ws X cell dir floor packet stop owns s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Res R0 Pack Sys U P Before After M Fetch B Loc Order Floor Time Init(proj1 Journal)Base h site args x body ls rt v z Hit Eq At Here Old Reg Covered Stack En Call Bound)as(Post&Gz&Rz&Sz).
exact(conj(conj Post(conj Gz Rz))Sz).
- destruct(Yij2 input ctxt initial k kb ws X cell dir floor packet stop owns s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Res R0 Pack Sys U P Before After M Fetch B Loc Order Floor Time Init(proj1 Journal)h site args x body ls rt v z Hit Eq At Here Old Reg Covered Stack En Call Bound)as(Post&Gz&Rz&Sz).
exact(conj(conj Post(conj Gz Rz))Sz).
Qed.
End Qcc4.
Module Qcc5.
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
Import QcD Qju Qe5 QeK QEU Qas QDW Qvo Qmj QWi Qn9 QfJ Qux Qey QaR Qau Qat Qfb Qlp Q9Y.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Theorem Yij7(s:S)bs pl rows n bo arr tx log buf msg fence first frames ws item kb(sel:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in Yf9 bs pl rows n bo arr tx log buf msg fence first s frames -> (exists owns,Y7 s bs tx msg fence first owns/\ forall p r,List.In(p,r)frames ->forall b len,YcF s p b len ->owns b len/\w2n msg+176<=w2n b) ->Y7 s bs tx msg fence first sel ->Yga sel s ->(forall b len,sel b len ->(w2n b+len<=w2n tx \/ (b=msg/\len=176))) ->Ycx s bs tx msg fence first frames ->w2n bs<=w2n log ->YbV s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yjw s bs pl rows n bo arr tx log buf msg fence first ws kb(fun b len=>sel b len \/YnF s frames b len).
Proof.
intros builder((w0&i0&Gaps&Place&Cache&Tables) &Loc&High&address&lo&prior&Low&R&Fl&Apart) (owns&Own&Full)RT Clean Ends Res Before Prefix.
pose proof(proj1 Prefix)as CC.
destruct(live_cache_unique s ws item w0 i0 CC Cache)as(-> & ->).
destruct(Y7F s bs pl rows n bo arr tx log buf address msg fence first lo prior R Fl)as(inner&Prev&Reg).
pose proof Prev as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_&Ext&_) &_).
set(X:=fun b len=>(sel b len \/YnF s frames b len) \/YoH ws item b len).
assert(Clear:forall q,List.In q inner ->Yau X q).
{ intros q I.
pose proof(proj1(YE6 s bs pl rows n bo arr tx log builder msg fence first inner q Ext I hp old fresh warm Lay))as Rq.
intros b len d size Watch Seg.
destruct Watch as[[Selected|W]|Curr].
{ destruct(Ends b len Selected)as[Old|[-> ->]].
2:{ pose proof(proj2(YE6 s bs pl rows n bo arr tx log builder msg fence first inner q Ext I hp old fresh warm Lay)fence(w2n first-w2n fence)d size(or_introl(or_intror(conj eq_refl eq_refl)))Seg)as Sep.
pose proof Lay as(_&_&_&_&_&Fm&Size&_).
unfold YU in*;lia. }
left;pose proof(Fl _(Reg q I))as Min.
pose proof(proj1(YKA s hp q d size Rq Seg));lia. }
{ exact(Apart hp q(proj1 Lay)Rq(Reg q I)b len d size(or_introl(conj Res W))Seg). }
destruct(N.lt_ge_cases lo(w2n b+len))as[Large|Small].
- apply(Apart hp q(proj1 Lay)Rq(Reg q I)b len d size);[|exact Seg].
destruct Curr as[(-> & ->)|S].
+pose proof(Yk9 s ws bs item Cache Place);lia.
+right;split;[exact Large|exists ws,item;auto].
- left;pose proof(Fl _(Reg q I))as Min.
pose proof(proj1(YKA s hp q d size Rq Seg));lia. }
assert(Base:YbN s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner).
{ destruct Prev as(pr&Data&Floor).
exists pr;split;[exact Data|intros p RegP;exact(N.le_trans _ _ _ Low(Floor p RegP))]. }
split.
- refine(YrV s bs tx msg fence first sel(YnF s frames)RT _).
refine(YeA s bs tx msg fence first _ _ Own _).
intros b len(p&r&I&Rel);exact(proj1(Full p r I b len Rel)).
- exists item,address,inner.
refine(conj(conj Place Prefix)(conj Gaps(conj(Loc ws item Cache)(conj _(conj Base Clear))))).
intros b len[Selected|(p&r&I&Rel)]c k Seg.
{ exact(Clean ws item Cache b len Selected c k Seg). }
destruct(proj2(proj2(Gaps c k Seg)))as[Above|Below].
+exact(High Res ws item Cache p r I b len Rel c k Seg Above).
+right;pose proof(proj2(Full p r I b len Rel));lia.
Qed.
Theorem Yij8(s:S)bs pl rows n bo arr tx log buf msg fence first frames ws item kb(sel:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in Yf9 bs pl rows n bo arr tx log buf msg fence first s frames -> (exists owns,Y7 s bs tx msg fence first owns/\ forall p r,List.In(p,r)frames ->forall b len,YcF s p b len ->owns b len/\w2n msg+176<=w2n b) ->Y7 s bs tx msg fence first sel ->Yga sel s ->(forall b len,sel b len ->w2n b+len<=w2n tx) ->Ycx s bs tx msg fence first frames ->w2n bs<=w2n log ->YbV s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yjw s bs pl rows n bo arr tx log buf msg fence first ws kb(fun b len=>sel b len \/YnF s frames b len).
Proof.
intros builder Head Own RT Clean Ends.
exact(Yij7 s bs pl rows n bo arr tx log buf msg fence first frames ws item kb sel Head Own RT Clean(fun b len W=>or_introl(Ends b len W))).
Qed.
End Qcc5.
Module Qcc6.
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
Import QiD QAC QbZQ QblR QbYi QbiV Qdl QI8 Qas QT Qan Qmj QaF QaE QQ Qba Qbu Qac Qai QJ Qll QDe QN Qau Qc5 Qat SiteTracker QG.
Import QcVW Qfb Qab QaR Qcbp Qcbq Qcac Qcal Qcbr Qcbt Qcbu QbR QzD.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Theorem history_destruction_cases input ctxt initial k kb ws(X:word 64->N->Prop)base len(watch:word 64)s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yz in let builder:=BuilderKeyBuffer buf in Ya1 boot ws ->X base len ->YD base len watch ->w2n log+YP<=w2n base ->Ykl s bs tx msg fence first ev ->Y7 s bs tx msg fence first X -> (forall p len,YcF s ev p len ->X p len) -> (w2n watch+8<=w2n tx \/w2n watch+8<=w2n msg+176) ->reached QG.entry_call boot main s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->eval s Yar=Some(ValWord(n2w 255)) ->Yco s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcA bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Yiin s watch(fun q=>Yjw q bs pl rows n bo arr tx log buf msg fence first ws kb X)main s lower.
Proof.
intros D boot main builder Cache Reg Cell Low Res R0 Incl EndWatch Sys U P Before After M Fetch B Loc Order Floor Time Init Journal.
intros h site f args x body ls rt v z Hit Eq Name At Here(Old&Word)En Call Bound.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Ygj s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)as Bh.
assert(T:QzD.tracked X bs watch)by(split;[unfold YD in Cell;lia|exists base,len;auto]).
change(Yjw z bs pl rows n bo arr tx log buf msg fence first ws kb X/\memory z watch=memory s watch).
rewrite<-Word.
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- destruct(Yih2 s bs pl rows n bo arr tx log buf msg fence first kb ws X Before After h x z root stack ev rec tail l a b site args body ls rt v Mh Bh At Here En Call Old)as(Post&Keep).
exact(conj Post(Keep base len watch Reg Cell)).
- destruct(history_destruction_alive input ctxt initial k s h x z s root stack ev rec tail l a b site args body ls rt v lower kb bs pl rows n bo arr tx log buf msg fence first ws X D Sys Hit U P Bound Floor Before After Cache Mh Bh At Here En Call Old)as(Post&Keep).
exact(conj Post(Keep watch T)).
- destruct(history_destruction_getter input ctxt initial k s h x z s root stack ev rec tail l a b site args body ls rt v lower kb bs pl rows n bo arr tx log buf msg fence first ws X D Sys Hit U P Floor Before After Cache Mh Bh Eq Loc Order At Here En Call Bound Old)as(Post&Keep).
exact(conj Post(Keep watch T)).
- exact(history_destruction_transfer_region input ctxt initial k kb ws X base len watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Cache Reg Cell Low EndWatch Sys U P Before After M Fetch B Loc Order Floor Time Init Journal h site args x body ls rt v z Hit Eq At Here Old En Call Bound).
- exact(Yiit input ctxt initial k kb ws X watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Res R0 Incl EndWatch Sys U P Before After M Fetch B Loc Order Floor Time Init Journal h site args x body ls rt v z Hit Eq At Here Old En Call Bound).
- exact(Yiir input ctxt initial k kb ws X watch s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Res R0 Incl EndWatch Sys U P Before After M Fetch B Loc Order Floor Time Init Journal h site args x body ls rt v z Hit Eq At Here Old En Call Bound).
Qed.
End Qcc6.
Module Qcc7.
Import QcK4 QcK5 QcK3 QaF QbUM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QbNX QbIf QbNW QbIy QbIc QbIz QT QgJ QQ Qac Qai Qcc Qk2 Q6S Qaq QJ QaU QbR QD5 QY QN SiteTracker QG QarI QbIZ Qae QFs Qar Qad Qcr.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import Ast.
Import Parameters SourceSemantics.
Import panProps.
Theorem Yij9 input ctxt s0 k sys s h lower ws item x z v sp floor bs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Ycy s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->Yn s h ->w2n h<=w2n Yy ->YbY s h ws item ->lower<=clock(snd(evaluate(Ycy,s))) ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yy ->reached Ycy s YLM x ->Ym8 sp(globals x) ->scratchStart<=floor ->w2n sp<=floor ->evaluate(YLM,x)=(Some(panSem.Return v),z) ->Ywx x z floor.
Proof.
intros D start main M Base Sys Pre U P Work Heap0 Lim WC Time Bs Limit At Ptr High Low Run.
pose proof(reached_trans _ _ _ _ _ _ Sys Pre)as H.
pose proof(reached_trans _ _ _ _ _ _ H At)as RootX.
pose proof(reached_trans _ _ _ _ _ _ Pre At)as Visit.
pose proof(YaP _ _ _ _ At)as T0;rewrite Run in T0;cbn[snd]in T0.
assert(EndX:lower<=clock z)by lia.
refine(YfgQ x z floor sp v(path_mapped _ _ _ _ M RootX)Ptr Low _ _ Run).
- intros site y args L Here.
pose proof(Y8 _ _ _ _ L)as LocalSite.
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ H At)LocalSite)as Root.
pose proof(YaP _ _ _ _ LocalSite)as End;rewrite Run in End;cbn[snd]in End.
destruct(evaluate(site,y))as[o u]eqn:E;cbn[snd]in End.
pose proof(evaluate_clock _ _ _ _ E)as Tick.
assert(Check:YdPL site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity. }
refine(Yld YdPL start y site lower(proj1 rlp_excluded)(proj2 rlp_excluded)eq_refl eq_refl _ _ _ M Base U P Check Root ltac:(lia)).
+vm_compute;reflexivity.
+destruct tag;reflexivity.
+intros tag tail;destruct tag;reflexivity.
- assert(Trie:YfvG x sp lower floor).
{ intros site y args b ls rt zz val L Here En K T Body.
pose proof(reached_trans _ _ _ _ _ _ At(Y8 _ _ _ _ L))as Site.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ H Site))as My.
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(proj1 My)En cache_decl)as ->.
pose proof(reached_child _ _ _ _ _ _ Site(Qk2.call_child _ _ _ _ _ _ _ Here En))as Call.
set(e:=set_locals ls(dec_clock y))in*.
pose proof(reached_trans _ _ _ _ _ _ H Call)as Path.
destruct(Yhz2 input ctxt s0 k sys s e h lower ws item D Sys Pre U P Work Heap0 Lim WC Time Call)as(hp&Heap&Ready).
assert(WS:sourceBase<=w2n ws)by(pose proof(proj1 Work)as Floor;refine(N.le_trans _ _ _ _ Floor);vm_compute;discriminate).
assert(A:YZ e).
{ refine(Yld Yffu start e Ywa lower(proj1 trie_entry_excluded)(proj2 trie_entry_excluded)eq_refl eq_refl _ _ _ M Base U P _ Path _).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
- vm_compute;reflexivity.
- exact(N.le_trans _ _ _ T(evaluate_clock _ _ _ _ Body)). }
destruct A as(h0&fp&sp0&Pt&O).
assert(E:Yn e h0)by exact(proj1 Pt).
unfold Yn in E,Heap;rewrite Heap in E;injection E as<-.
change(FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord sp))in K.
rewrite(proj2(proj2 Pt))in K;injection K as ->.
intros a Big;exact(Yfgj e zz hp fp sp ws item val(path_mapped _ _ _ _ M Path)Pt O WS Ready Body a(N.le_trans _ _ _ Low Big)). }
pose proof(YfhZ input ctxt s0 k x floor D RootX High(Yhz7 input ctxt s0 k sys x z sp lower v bs floor D M Base Sys Visit U P Bs Limit Ptr EndX Run High Low Trie))as Writers.
intros q y f inputs body local sh u rv L Call Leaf Entry Body.
destruct Leaf as[Root|[Read|[Hash| ->]]].
+exact(Writers q y f inputs body local sh u rv L Call(or_introl Root)Entry Body).
+exact(Writers q y f inputs body local sh u rv L Call(or_intror(or_introl Read))Entry Body).
+exact(Writers q y f inputs body local sh u rv L Call(or_intror(or_intror Hash))Entry Body).
+intros a A;exact(Yhz8 input ctxt s0 k sys x u bs inputs body local sh rv D M Sys Visit Bs Limit q y L Entry Body a(N.le_trans _ _ _ High A)).
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QbIc QbCY QT FirstDirectRows QgJ QQ Qac Qai QdF Qk2 Q6S QJ QbR Qaj Qdx QD5 QY QN SiteTracker QG Qae QFs Qad Qcr.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import Ast.
Import Parameters SourceSemantics.
Import panProps.
Import HostMemory.
Import ListNotations.
Theorem YijA input ctxt s0 k sys s h lower ws item t ret sp floor bs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Ycy s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->Yn s h ->w2n h<=w2n Yy ->YbY s h ws item ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yy ->Ym8 sp(globals s) ->scratchStart<=floor ->w2n sp<=floor ->evaluate(Ycy,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ywx s t floor.
Proof.
intros D start main M Base Sys Pre U Pair Work Heap Lim WC Bs Limit Ptr Low Bound Run Time.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Pre))as Ms.
set(P:=fun x:state 64 HostMemory.HostMemory=>Ywx s x floor).
assert(Same:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq _ _ H a A;rewrite(f_equal fst Eq:memory y=memory x);exact(H a A). }
refine(YfIB Ycy s P Same YgHi _ Ms(proj1 YgHj)_ t(fun _ _=>eq_refl)Run Logic.I).
intros site f args Allowed Here x b ls rt r z L H En Body Flow a High.
pose proof(Ydb _ _ _ _(proj1 Ms)L)as C.
rewrite<-(H a High).
unfold YgHi in Allowed;apply orb_true_iff in Allowed as[Reader|Writer].
- now rewrite(proj1(reader_entry x z f args b ls rt r C Reader En Body)).
- apply bool_decide_spec in Writer;subst f.
destruct(YcD x z(strlit "ws_get_storage")args b ls rt r C ltac:(vm_compute;reflexivity)En Body Flow)as(v& ->).
assert(Fn:FLOOKUP Yi(strlit "ws_get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(YLM,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
pose proof(YfgM s x Ycy sp site Ms Ptr(proj2 YgHj)L)as K.
exact(Yij9 input ctxt s0 k sys s h lower ws item(set_locals ls(dec_clock x))z v sp floor bs D M Base Sys Pre U Pair Work Heap Lim WC ltac:(rewrite Run;exact Time)Bs Limit(reached_child _ _ _ _ _ _(Y8 _ _ _ _ L)(Qk2.call_child _ _ _ _ _ _ _ Here En))K Low Bound Body a High).
Qed.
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
Import QD4 Qju QyT QbTc QbUN QA1 Q8D Qbhf Qup QbOO QbUK QbUM Qas QT QU FirstDirectRows Qap QQ Qac Qai Qct Q6S QgV QJ QaU QbR Qab QD5 QY QaJ QN Qat QG Qae Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Local Abbreviation original:=(Yh guestFn_get_storage_original).
Theorem YijB input ctxt s0 k lower sys mark marked before done_ bs pl rows n bo arr tx log builder msg fence first addr value v ws item kb ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Ycy before ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yy ->YH ev ->Ya9 mark ev rec ->mapped mark ->Yak mark bs pl rows n bo arr tx log builder msg fence first ->YbV mark ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yhw mark bs addr ->Ya mark(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,mark)=(Some(panSem.Return value),marked) ->Yj before=Yj marked ->evaluate(Ycy,before)=(Some(panSem.Return v),done_) ->lower<=clock done_ ->Ya9 done_ ev rec.
Proof.
intros D start main Map Base Sys Visit U P Work Bs Limit Fr Stack Mk Tk Cache Key K Write Next Read End.
pose proof(YgHf mark marked bs pl rows n bo arr tx log builder msg fence first ev rec value Mk Fr Stack Tk Write)as Live.
pose proof(YrO marked before ev rec Next Live)as Sb.
pose proof Sb as(_&_&_&base&sp&cap&fp&top&_&_&_&_&_&_&_&Ptr&_&_&_&Bound).
pose proof(Y6l mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr value Cache Key Mk K Write)as Ck.
pose proof(YcV marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
pose proof(proj1 Cb)as(hp&Heap&_&Lim&_&WC).
refine(YfxX before done_ ev rec(w2n ev)Fr(N.le_refl _)_ _ Sb).
- exact(YgHg before done_ top v(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Visit))Ptr Read).
- exact(YijA input ctxt s0 k sys before hp lower ws item done_ v top(w2n ev)bs D Map Base Sys Visit U P Work Heap Lim WC Bs Limit Ptr(proj1 Fr)Bound Read End).
Qed.
Theorem YijC input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first addr v ws item kb ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys original c ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yy ->YH ev ->Ya9 c ev rec ->Yak c bs pl rows n bo arr tx log builder msg fence first ->YbV c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yhw c bs addr ->Ya c(strlit "addr")addr ->evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->Ya9 t ev rec.
Proof.
intros D start main Map Base Sys At U P Work Bs Limit Fr Live R Cache Key Addr Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys At))as M.
destruct(Y3O original c c t addr v(reached_root _ _) (proj1 M)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- exact(YrO c t ev rec Frame Live).
- apply(YrO done_ t ev rec Exit).
pose proof(YaP _ _ _ _ AtWitness)as Bound;rewrite Run,Read in Bound;cbn[snd]in Bound.
refine(YijB input ctxt s0 k lower sys mark marked before done_ bs pl rows n bo arr tx log builder msg fence first addr value v ws item kb ev rec D Map Base Sys(reached_trans _ _ _ _ _ _ At AtWitness)U P Work Bs Limit Fr(YrO c mark ev rec Entry Live)(path_mapped _ _ _ _ M AtMark)_(YcV c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache) (Yiy c mark bs addr Entry Key)K Write Next Read ltac:(lia)).
exact(YgW c mark _ _ _ _ _ _ _ _ _ _ _ _ R(f_equal(@memory 64 _)Entry)(f_equal(@globals 64 _)Entry) (f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry)).
Qed.
End Qcc7.
Module Qcc8.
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
Import Q9L QD4 Qju QbNn QbNf QbNm QA1 Q8D Qup QbOO QbFj QbFk QbFi Qas QZ QT QEW QU Qbg Qeu FirstDirectRows Qwr QwW Qap QgJ Qsl QQ Qba Qac Qct QJ Qab QkM QN Qat SiteTracker Qaz Qbz QIJ QaA QanS Qad.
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
Import Q9L QD4 Qju QbaB QbaC QbFk QbaD QqS QbFi QZ QT QEW QU Qbg Qeu FirstDirectRows QwW Qaa QgJ QQ Qba Qab QaJ QN SiteTracker Qaz Qbz QIJ QaT QdB Qa0 QaA.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem YijD {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr v ws cache kb:mapped c ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->Yak c bs pl rows n bo arr tx log builder msg fence first ->Yb7 c tx ->YgC c tx ->YbV c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhw c bs addr ->evaluate(Ygf,c)=(Some(panSem.Return v),t) ->exists mid last,lreach Ygf c YDz mid/\ evaluate(YDz,mid)=(Some(panSem.Return v),last) /\Yj t=Yj last/\ (forall ev rec,YH ev ->Ya9 c ev rec ->Ya9 mid ev rec) /\ Ya mid(strlit "addr")addr/\Yhw mid bs addr/\ YbV mid ws cache kb bs pl rows n bo arr tx log builder msg fence first/\ Yak mid bs pl rows n bo arr tx log builder msg fence first/\ Yl mid msg 32=Yl c msg 32/\YgC mid tx.
Proof.
intros M Addr Sk Order Rc0 Fields Links Cache Key Run.
pose proof(proj1 M)as C.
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
- intros ev rec Fr Stack.
pose proof Rc0 as(hp&_&_&_&_&_&Lim&_&TF&FM&MF&FH&_).
assert(Bound:w2n(YE bs)+52<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;destruct Order;lia).
pose proof(lrs _ _ _ _ _ _ L(l_seql _ _ _))as Site.
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ Site))as Mx.
destruct(YbP _ _ x1 mid None Mark Logic.I)as(vs&b2&ls2&rt2&rv&y&A&D&E&_& ->).
lazymatch type of Mark with evaluate(panLang.Call _ _ ?xs,_)=_=>assert(Enter:QJ.entry_call x1(strlit "htab_set")xs b2 ls2 rt2)end.
{ exists vs;exact(conj A(conj D(Y2O _ _ _ _ _ Mark))). }
pose proof(YeWH c x1 _ _ _ b2 ls2 rt2 bs pl rows n bo arr tx log builder msg fence first _ _ M Rc0 Sk Order(N.le_refl _) (N.le_refl _)Site(conj eq_refl eq_refl)(or_introl eq_refl)Enter)as Ready.
refine(YfxX c(set_locals(locals x1)y)ev rec scratchStart Fr(proj1 Fr)_ _ Stack).
+intros key I.
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)Enter QwW.YeXI)as ->.
exact(eq_trans(YXd(set_locals ls2(dec_clock x1))y _(proj1 Mx)E key I) (f_equal(fun gs=>FLOOKUP gs key)G1)).
+intros a High;exact(eq_trans(YfZ8 x1 y _ b2 ls2 rt2 rv _ _ Mx Enter Ready E a High) (U1 a(or_intror(N.le_trans _ _ _ Bound High)))).
- split.
+destruct(YbP _ _ x1 mid None Mark Logic.I)as(vs&p2&ls2&rt2&v2&u2&_&_&_&_& ->).
change(Ya x1(strlit "addr")addr);apply Yat;[discriminate|exact Addr].
+pose proof(YgW c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YIL c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(YgW z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl)as Rx.
pose proof(YgmP c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1(Yiy c c1 bs addr eq_refl Key))as Kz.
assert(Mx:mapped x1)by exact(YI _ _ _ _ Run1 M).
split;[exact(YgmR x1 mid bs pl rows n bo arr tx log builder msg fence first addr(YE bs)Rx(Yiy z1 x1 bs addr eq_refl Kz)Mx(YaS _ _ _)Mark)|].
pose proof(YgU2 c x1 bs pl rows n bo arr tx log builder msg fence first(proj1 Order)(proj2 Order)G1 D1 B1 U1 Rc0)as Keep.
pose proof(proj2 Keep Links)as Lx.
assert(Fx:Yb7 x1 tx).
{ apply(Yic c x1 tx Fields).
intros spec In.
assert(Off:record_offset spec<=64)by(unfold tx_rows in In;cbn[List.In]in In;repeat destruct In as[<-|In];cbn;lia).
pose proof Rc0 as(hp&_&_&_&_&_&_&_&TF&FM&Top&Fit0&_).
unfold Yl;apply U1;right;rewrite Yq by(pose proof(w2n_lt hp);lia);destruct Order;lia. }
pose proof(Y68 c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first(YcV c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache)Order G1 D1 B1 U1)as Cz.
split;[exact(YgU3 x1 mid bs pl rows n bo arr tx log builder msg fence first ws cache kb Rx Fx Lx(YcV z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz)Order Mx(YaS _ _ _)Mark)|].
destruct(YgU4 x1 mid bs pl rows n bo arr tx log builder msg fence first(YE bs)Rx Fx Lx(proj2 Order)Mx(YaS _ _ _)Mark)as(Rm&Same&Lm).
exact(conj Rm(conj(eq_trans Same(proj1 Keep))Lm)).
Qed.
End Qcc8.
Module Qcc9.
Import FirstDirectRows.
Import QaT Qcc7 Qcc8 QaF Qcp Q8D QaJ.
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
Import QA1 Qup QbFk QbOS Qas QT QU QQ Qba Qac QgV QJ Qab QN SiteTracker Qaz Qbz.
Import Qju QD4.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QbUN QbNm Qap Qct QY QG QbR Qai Qad QaU.
Theorem YijE input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first addr v ws cache kb ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Ygf c ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yy ->YH ev ->Ya9 c ev rec ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->YbV c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhw c bs addr ->Yav c ->evaluate(Ygf,c)=(Some(panSem.Return v),t) ->lower<=clock t ->Ya9 t ev rec.
Proof.
intros D start main Map Base Sys At U P Work Bs Limit Fr Stack Addr Sk Order Cache Key Links Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys At))as M.
pose proof Cache as(_&_&_&hp&o&f&w&R&_).
assert(RM:Yak c bs pl rows n bo arr tx log builder msg fence first)by(exists hp,o,f,w;exact R).
pose proof RM as(_&_&_&_&_&_&_&_&_&_&_&_&B&T&_).
destruct(Links bs tx B T)as(Fields&Rows&_).
destruct(YijD c t bs pl rows n bo arr tx log builder msg fence first addr v ws cache kb M Addr Sk Order RM Fields(conj(Rows(Build_record_table 24 52 56 32)ltac:(cbn;tauto)) (Rows(Build_record_table 56 20 24 8)ltac:(cbn;tauto)))Cache Key Run)as(mid&last&L&End&Close&StackMid&A&Km&Cm&Rm&_).
apply(YrO last t ev rec Close).
pose proof(StackMid ev rec Fr Stack)as Live.
pose proof(Y8 _ _ _ _ L)as Visit.
destruct(YfyQ Ygf c mid last addr v Visit(proj1(path_mapped _ _ _ _ M Visit))A End)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- exact(YrO mid last ev rec Frame Live).
- apply(YrO done_ last ev rec Exit).
pose proof(YaP _ _ _ _ AtWitness)as Bound;rewrite Run,Read in Bound;cbn[snd]in Bound.
exact(YijB input ctxt s0 k lower sys mark marked before done_ bs pl rows n bo arr tx log builder msg fence first addr value v ws cache kb ev rec D Map Base Sys(reached_trans _ _ _ _ _ _ At AtWitness)U P Work Bs Limit Fr(YrO mid mark ev rec Entry Live)(path_mapped _ _ _ _ M AtMark) (YgW mid mark _ _ _ _ _ _ _ _ _ _ _ _ Rm(f_equal(@memory 64 _)Entry)(f_equal(@globals 64 _)Entry) (f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry)) (YcV mid mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Cm) (Yiy mid mark bs addr Entry Km)K Write Next Read ltac:(lia)).
Qed.
End Qcc9.
Module QccA.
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
Import QfZ Qbaf QbZ Qc8w QZ QU Qvo QaE QQ QcF QcKG QaR Qau Qat QaxX QaT QbE Qa0 Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.
Theorem history_storage_update {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret X:mapped s ->YbN s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address -> (Yci s bs tx msg fence first target \/w2n target<=w2n log \/ (w2n Yy<=w2n target/\w2n target+20<=dimword 64)) ->evaluate(YeJ5,s)=(Some(panSem.Return ret),t) ->Y7 s bs tx msg fence first X -> (forall q,List.In q items ->Yau X q) ->forall base len watch,X base len ->w2n log+YP<=w2n base ->YD base len watch ->memory t watch=memory s watch.
Proof.
intros M R B A Addr Key Table Pos Run RX Away base len watch Own High Cell.
destruct(Yhzi s t bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret M R B A Addr Key Table Run)as(en&fin&hp&outer&registry&count&_&Entry&Me&Re&Ad&K&T&Selected&Update&Exit).
rewrite(f_equal(@memory _ _)Exit:memory t=memory fin),<-(f_equal(@memory _ _)Entry:memory en=memory s).
refine(YhZI en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret X(Ya0 s en bs tx msg fence first Entry X RX)Away Me Re Selected Ad K T _ Update base len watch Own _ Cell).
2:{ right;exact High. }
intro Miss.
destruct Selected as(_&_&_&Live&_).
pose proof Live as(_&Slot&_&_&H&_&_&_& (Ro&_) &_).
destruct Pos as[Created|[Early|[HighT End]]].
- right;left;exact(YgUg en bs tx msg fence first hp outer target(Yca s en bs tx msg fence first target(Ya0 s en bs tx msg fence first Entry)Created) (proj2 Slot)H Ro).
- exact(or_introl Early).
- right;right;split;[exact HighT|].
destruct(Ya0 s en bs tx msg fence first Entry X RX)as(top&old&fresh&warm&_&_&_&_&_&_&_&_&_&_&_&Tx&_&G&_).
set(active:=(old++fresh)++warm)in*.
assert(Width:Yaw outer=20).
{ destruct(Ybv _ _ _ _(Build_record_table 32 20 24 8)Tx ltac:(cbn[tx_rows List.In];tauto))as(pre&q&post&E&Bind&Size&_).
assert(Iq:List.In q active)by(apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt).
assert(Same:Yo outer=Yo q)by(pose proof(proj2 Slot)as So;pose proof(proj2 Bind)as Sq;change(Yl en tx 32=Word(Yo q))in Sq;congruence).
rewrite(Yba en hp top outer q(proj1 Ro)(proj1(proj1 G q Iq))Same);exact Size. }
now rewrite Width.
Qed.
End QccA.
Module QccB.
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
Import QfZ QbUp QbZ Q9M QFa QbUO Qas QT QU FirstDirectRows Qan Qvo QaF Qah QaE QQ QbF QtJ Qnz QbA4 Qac Qai QJ Qec Qnu QY QaR QN Qau Qat QG QaT Qad.
Import QbVf Qcak QccA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_set_storage).
Theorem history_write_rows input ctxt s0 k lower s t bs pl rows n bo arr tx log builder msg fence first prior address items target kb ret X sys:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys body s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YbN s bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items ->Y7 s bs tx msg fence first X ->(forall q,List.In q items ->Yau X q) ->w2n kb+128<=w2n log ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb -> ((Yci s bs tx msg fence first target/\Yb0 s bs tx) \/ (account_key_phase true s tx target/\Yfv s bs target/\ (w2n target<=w2n log \/ (w2n Yy<=w2n target/\w2n target+20<=dimword 64)))) ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->forall base len watch,X base len ->w2n log+YP<=w2n base ->YD base len watch ->memory t watch=memory s watch.
Proof.
intros D start Sys FromSys U P Rows RT Away Room Sponge B L Addr Key Route Run Time base len watch Own High Cell.
pose proof(QY.reached_trans _ _ _ _ _ _ Sys FromSys)as Visit.
pose proof Rows as(pr& (rn&Count&Cap&Dir&Hist&Tables&_) &_).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Visit)as M.
destruct(YgHo s t target kb ret M Addr Key Run)as(account&after&v&en&fin&At&Arg&Read&Entry&Frame&Exit&Width&Ad&K&Outer&Tail).
pose proof(YgW s account _ _ _ _ _ _ _ _ _ _ _ _ Tables(f_equal(@memory 64 _)Entry) (f_equal(@globals 64 _)Entry)(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry))as Ta.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Read)as Cut.
set(R:=fun x:state 64 HostMemory=>YbN x bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items).
pose proof(Yc2 s account bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items B L Entry Rows)as Rc.
assert(Mode:account_key_phase true account tx target/\Yfv account bs target \/Yfp account tx 8 20 target/\Yfp account bs 72 20 target).
{ destruct Route as[(Created&Ix)|(Phase&Block&Pos)].
- right;exact(YlJ account bs tx msg fence first target(Yca s account bs tx msg fence first target(Ya0 s account bs tx msg fence first Entry)Created) (Yek s account bs tx Entry Ix)).
- left;exact(conj(account_key_phase_frame true s account tx target Entry Phase) (Yi7 s account bs target Entry Block)). }
pose proof(history_optional input ctxt s0 k account after v lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge target Mode Arg Ta)as Pass.
assert(Both:R after/\ (Yci en bs tx msg fence first target \/w2n target<=w2n log \/ (w2n Yy<=w2n target/\w2n target+20<=dimword 64))).
{ destruct Route as[(Created&Ix)|(Phase&Block&Pos)].
- pose proof(Yca s account bs tx msg fence first target(Ya0 s account bs tx msg fence first Entry)Created)as Ca.
destruct(YlJ account bs tx msg fence first target Ca(Yek s account bs tx Entry Ix))as(Kp&Kb).
split.
{ exact(YgZL input ctxt s0 k account after v lower bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items D(QY.reached_trans _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge B L target Kp Kb Arg Rc). }
left.
apply(Yca after en bs tx msg fence first target(Ya0 after en bs tx msg fence first Frame)).
exact(Yca account after bs tx msg fence first target(fun Y R=>proj1(Pass Y R))Ca).
- split.
{ exact(YgIV input ctxt s0 k account after v lower bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items D(QY.reached_trans _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge B L target(account_key_phase_frame true s account tx target Entry Phase) (Yi7 s account bs target Entry Block)Arg Rc). }
right;exact Pos. }
destruct Both as(Ra&Pos).
destruct(Pass X(Ya0 s account _ _ _ _ _ Entry X RT))as(RaX&Keep).
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc&Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:Ya en(strlit "outer")address).
{ destruct Ra as(reg& (rn2&_&_& (hp&outer&members&_&_&Id& (Ts2&Slot&_) &_) &_) &_).
subst address;exact(Outer tx _ Ts2 Slot). }
pose proof(Yc2 after en bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items B L Frame Ra)as Re.
assert(Stable:memory after watch=memory account watch).
{ apply Keep;split;[unfold YD in Cell;lia|exists base,len;auto]. }
rewrite(f_equal(@memory _ _)Exit:memory t=memory fin),<-(f_equal(@memory _ _)Entry:memory account=memory s), <-Stable,<-(f_equal(@memory _ _)Frame:memory en=memory after).
exact(history_storage_update en fin bs pl rows n bo arr tx log builder msg fence first prior kb address(w2n tx)items target ret X Me(YCQ en bs pl rows n bo arr tx prior log(n2w 0)kb address builder msg fence first(w2n tx)items ltac:(lia)Re)B L Ad K Ox Pos Tail(Ya0 after en _ _ _ _ _ Frame X RaX)Away base len watch Own High Cell).
Qed.
End QccB.
Module QccC.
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
Import Qjr QbZd QfZ QbaA QbZ QbaP Qh0 Qas QZ QT Qan QaF Qap QmG Qf8 QQ QtJ Qnz Qai Qaq QJ QbR Qec QcL3 QcKr Qfb Qsv QY QN SiteTracker QG Qad.
Import QccB QaE Qau Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem history_write_site input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log buf msg fence first X target kb ws ev cm site args p ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let s:=set_locals ls(dec_clock x)in reached QG.entry_call start Yz sys ->reached Yz sys(Yh guestFn_op_sstore)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->w2n kb+128<=w2n log ->mapped h ->YH ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->Yst ev cm kb ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->lreach(Yh guestFn_op_sstore)h site x ->YJ site(strlit "set_storage")args ->QJ.entry_call x(strlit "set_storage")args p ls rt ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YyG x bs pl rows n bo arr tx log builder msg fence first kb(h,target,((fun addr _=>w2n tx+72<=w2n addr):row_guard)) ->evaluate(p,s)=(Some(panSem.Return v),z) ->lower<=clock z ->Yjw x bs pl rows n bo arr tx log buf msg fence first ws kb X ->forall base len watch,X base len ->w2n log+YP<=w2n base ->YD base len watch ->memory z watch=memory x watch.
Proof.
intros D start builder s Sys Path U Pair Work Room Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L(Input&Mode0)Run Time Bundle.
destruct(YRS h x ev cm target kb site args p ls rt Map Fr Ev Kb Fit Safe Ptr Cell At Here En)as(Body&Addr&Key);subst p.
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ At)Here En)as Visit.
pose proof(YyU x s bs pl rows n bo arr tx log buf msg fence first ws kb X B L(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Bundle)as Init.
pose proof Init as(_&_&_&_&_&_&_&_& (_& (_&_&_&_&_&Tables&_) &_) &_).
pose proof(Yek x s bs tx eq_refl(proj1 Input))as Ix.
pose proof(proj2(Yi1y x s bs tx msg fence first(h,target,((fun addr _=>w2n tx+72<=w2n addr):row_guard)) (Ya0 x s bs tx msg fence first eq_refl)Mode0))as Query.
change(Ycv bs target \/Yci s bs tx msg fence first target)in Query.
assert(ModeKey:(Yci s bs tx msg fence first target/\Yb0 s bs tx) \/ (account_key_phase true s tx target/\Yfv s bs target/\ (w2n target<=w2n log \/ (w2n Yy<=w2n target/\w2n target+20<=dimword 64)))).
{ destruct Query as[Sep|Created];[right|left;exact(conj Created Ix)].
assert(Mode:Qf8.Yet s bs tx target).
{ destruct Sep as[Early|High];[exact(transfer_low_key s bs pl rows n bo arr tx log builder msg fence first target Tables Ix Early)|now left]. }
destruct(Ygo s bs tx target Ix Mode)as(T&Bl).
refine(conj T(conj Bl _));destruct Sep;[left;lia|now right].
}
destruct Init as(RT&item&address&inner&_&_&_&_&Rows&Sep).
refine(history_write_rows input ctxt s0 k lower s z bs pl rows n bo arr tx log builder msg fence first first address inner target kb v X sys D Sys(reached_trans _ _ _ _ _ _ Path Visit)U Pair Rows RT _ Room Low B L Addr Key ModeKey Run Time).
intros q I b n0 d size R;exact(Sep q I b n0 d size(or_introl R)).
Qed.
End QccC.
Module QccD.
Import Qae Qcp QccC QcXJ QkD QcVI Qdv QcG QaD QeK Qcw Qev Qag Qac Qb5.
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
Import QfZ QbaA QbaP Qas QZ QT Qan QaF Qap QQ Qai Qaq QJ QbR QcL3 QcKr Qfb QN SiteTracker QG.
Import QaE Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YijF input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log buf msg fence first X target kb ws ev cm site args p ls rt v cell dir floor packet(stop:word 64)(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let s:=set_locals ls(dec_clock x)in reached QG.entry_call start Yz sys ->reached Yz sys(Yh guestFn_op_sstore)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->w2n kb+128<=w2n log ->mapped h ->YH ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->Yst ev cm kb ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->lreach(Yh guestFn_op_sstore)h site x ->YJ site(strlit "set_storage")args ->QJ.entry_call x(strlit "set_storage")args p ls rt ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YyG x bs pl rows n bo arr tx log builder msg fence first kb(h,target,((fun addr _=>w2n tx+72<=w2n addr):row_guard)) ->evaluate(p,s)=(Some(panSem.Return v),z) ->lower<=clock z ->Yjw x bs pl rows n bo arr tx log buf msg fence first ws kb X ->let G:=fun u=>YbK u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yav u in let R:=YfH dir(w2n arr+128)(w2n tx)X(F:=HostMemory.HostMemory)in(forall a len,YS bs pl rows n bo arr tx log builder fence first a len ->owns a len) ->YbW bs tx log bo arr floor ->G x ->R x ->G z ->Yjw z bs pl rows n bo arr tx log buf msg fence first ws kb X/\G z/\R z.
Proof.
intros D start builder s Sys Path U Pair Work Room Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L Track Run Time Bundle G R Sub Bounds Rx Reads Rz.
split.
{ exact(proj1(YiUV input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log buf msg fence first X target kb ws ev cm site args p ls rt v D Sys Path U Pair Work Room Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L Track Run Time(YeA z bs tx msg fence first _ owns(proj1(proj1 Rz))Sub)Bundle)). }
split;[exact Rz|].
pose proof(history_write_site input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log buf msg fence first X target kb ws ev cm site args p ls rt v D Sys Path U Pair Work Room Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L Track Run Time Bundle)as Hold.
destruct(YRS h x ev cm target kb site args p ls rt Map Fr Ev Kb Fit Safe Ptr Cell At Here En)as(Body&Addr&Key);subst p.
pose proof(path_mapped _ _ _ _ Map(Y8 _ _ _ _ At))as Mx.
pose proof(proj1(proj1 Rx))as(hp&os&fs&wm&Ptr0&_&Max&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YPz dir tx(w2n arr+128)X x z Mx Reads _ Dom Byte _ _ _).
- intros h0 H;unfold Yn in H,Ptr0;rewrite Ptr0 in H;injection H as<-.
destruct(Yie(Yh guestFn_set_storage)s z(w2n hp)v(proj1 Mx)ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity) (ex_intro _ hp(conj Ptr0(conj(N.le_refl _)Max)))Run)as(q&Q&Span).
exists q;exact(conj Q(proj1 Span)).
- refine(Yao(strlit "bal_accounts")Yht _(Yh guestFn_set_storage,s)(proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
- refine(Yao(Yag false)Yht _(Yh guestFn_set_storage,s)(proj1 Mx)_ _ _ Run);vm_compute;reflexivity.
- intros b len O Lo _ a WordAt;destruct Bounds as(_&JB&BA&_);exact(Hold b len a O ltac:(lia)WordAt).
Qed.
End QccD.
Module QccE.
Import QbaW Qbaf QbUN QbUs Qbi6 QcKG Qct Qap.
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
Import QfZ QbUp QVT QbZ Q9M QFa QbUO Qas QT QU FirstDirectRows Qan Qvo QaF Qah QaE QQ QbF QtJ Qnz QbA4 Qac Qai QJ Qec Qnu QY QaR QN Qau Qat QG QaT Qcp Qad.
Import QbVf Qcak.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_set_storage).
Import Qca8 QcXJ QkD QcZt Qdv QcG QaD Qb3 Qcw Qev Qag Qb5 Qae QmG QaxX Qzq QdZ Qaz.
Theorem YijG input ctxt s0 k lower s t bs pl rows n bo arr tx log buf msg fence first prior address items target kb ret X sys cell dir floor packet(stop:word 64)(owns:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in let G:=fun u=>YbK u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yav u in let C:=YfH dir(w2n arr+128)(w2n tx)X(F:=HostMemory.HostMemory)in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys body s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YbN s bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items ->Y7 s bs tx msg fence first X ->(forall q,List.In q items ->Yau X q) ->w2n kb+128<=w2n log ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb -> ((Yci s bs tx msg fence first target/\Yb0 s bs tx) \/ (account_key_phase true s tx target/\Yfv s bs target/\ (w2n target<=w2n log \/ (w2n Yy<=w2n target/\w2n target+20<=dimword 64)))) ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t -> (Ycv bs target \/Yci s bs tx msg fence first target) ->Yg0 start body s ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbW bs tx log bo arr floor ->w2n(YE bs)+59<=w2n tx ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) ->G s ->C s -> (forall en fin,mapped en ->G en ->C en ->YbN en bs pl rows n bo arr tx prior log kb address builder msg fence first(w2n tx)items ->Ya en(strlit "addr")target ->Ya en(strlit "key")kb ->Ya en(strlit "outer")address -> (Yci en bs tx msg fence first target \/w2n target<=w2n log \/ (w2n Yy<=w2n target/\w2n target+20<=dimword 64)) ->evaluate(YeJ5,en)=(Some(panSem.Return ret),fin) ->G fin) ->G t/\ (forall ev rec,YH ev ->Ya9 s ev rec ->YHa s ->Ya9 t ev rec).
Proof.
intros builder G C D start Sys FromSys U P Rows RT Away Room Sponge B L Addr Key Route Run Time Query(out&Init&Origin)Nib Sp Pl Bounds Gap Space Sub Gs Cs Update.
pose proof(QY.reached_trans _ _ _ _ _ _ Sys FromSys)as Visit.
pose proof Rows as(pr& (rn&Count&Cap&Dir&Hist&Tables&_) &_).
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Visit)as M.
destruct(YgHo s t target kb ret M Addr Key Run)as(account&after&v&en&fin&At&Arg&Read&Entry&Frame&Exit&Width&Ad&K&Outer&Tail).
pose proof(YgW s account _ _ _ _ _ _ _ _ _ _ _ _ Tables(f_equal(@memory 64 _)Entry) (f_equal(@globals 64 _)Entry)(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry))as Ta.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Read)as Cut.
set(R:=fun x:state 64 HostMemory=>YbN x bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items).
pose proof(Yc2 s account bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items B L Entry Rows)as Rc.
assert(Mode:account_key_phase true account tx target/\Yfv account bs target \/Yfp account tx 8 20 target/\Yfp account bs 72 20 target).
{ destruct Route as[(Created&Ix)|(Phase&Block&Pos)].
- right;exact(YlJ account bs tx msg fence first target(Yca s account bs tx msg fence first target(Ya0 s account bs tx msg fence first Entry)Created) (Yek s account bs tx Entry Ix)).
- left;exact(conj(account_key_phase_frame true s account tx target Entry Phase) (Yi7 s account bs target Entry Block)). }
pose proof(history_optional input ctxt s0 k account after v lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge target Mode Arg Ta)as Pass.
assert(Both:R after/\ (Yci en bs tx msg fence first target \/w2n target<=w2n log \/ (w2n Yy<=w2n target/\w2n target+20<=dimword 64))).
{ destruct Route as[(Created&Ix)|(Phase&Block&Pos)].
- pose proof(Yca s account bs tx msg fence first target(Ya0 s account bs tx msg fence first Entry)Created)as Ca.
destruct(YlJ account bs tx msg fence first target Ca(Yek s account bs tx Entry Ix))as(Kp&Kb).
split.
{ exact(YgZL input ctxt s0 k account after v lower bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items D(QY.reached_trans _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge B L target Kp Kb Arg Rc). }
left.
apply(Yca after en bs tx msg fence first target(Ya0 after en bs tx msg fence first Frame)).
exact(Yca account after bs tx msg fence first target(fun Y R=>proj1(Pass Y R))Ca).
- split.
{ exact(YgIV input ctxt s0 k account after v lower bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items D(QY.reached_trans _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge B L target(account_key_phase_frame true s account tx target Entry Phase) (Yi7 s account bs target Entry Block)Arg Rc). }
right;exact Pos. }
destruct Both as(Ra&Pos).
destruct(Pass X(Ya0 s account _ _ _ _ _ Entry X RT))as(RaX&Keep).
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc&Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:Ya en(strlit "outer")address).
{ destruct Ra as(reg& (rn2&_&_& (hp&outer&members&_&_&Id& (Ts2&Slot&_) &_) &_) &_).
subst address;exact(Outer tx _ Ts2 Slot). }
pose proof(Yc2 after en bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items B L Frame Ra)as Re.
pose proof Bounds as(_&JB&BA&_&AF).
pose proof(Yvf bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns s account Entry Gs)as Ga.
assert(Next:G after).
{ refine(YigI input ctxt s0 k lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns account after v target D U P Nib Sp Pl ltac:(lia)ltac:(lia) (ex_intro _ out(conj Init(QY.reached_trans _ _ _ _ _ _ Origin At))) (QY.reached_trans _ _ _ _ _ _ Visit At)Read ltac:(lia)Space Sub Gap Arg _(proj1 Ga)(proj2 Ga)).
destruct Query as[Sep|Cr];[now left|right].
exact(Yca s account bs tx msg fence first target(Ya0 s account bs tx msg fence first Entry)Cr). }
assert(Ca:C after).
{ pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(proj1(proj1 Ga))as(hp&os&fs&wm&Ptr&_&Max&_).
destruct(evaluate_invariants _ _ _ _ Read)as(Dom&_&Byte&_).
refine(YPz dir tx(w2n arr+128)X account after Ma(Yo8 _ _ _ _ s account Entry Cs)_ Dom Byte _ _ _).
- intros h H;unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
destruct(Yie(Yh guestFn_get_account_optional)account after(w2n hp)v(proj1 Ma)ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity) (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Read)as(q&Q&Span).
exists q;exact(conj Q(proj1 Span)).
- refine(Yao(strlit "bal_accounts")Yht _(Yh guestFn_get_account_optional,account)(proj1 Ma)_ _ _ Read);vm_compute;reflexivity.
- refine(Yao(Yag false)Yht _(Yh guestFn_get_account_optional,account)(proj1 Ma)_ _ _ Read);vm_compute;reflexivity.
- intros base len Own High _ watch Cell;apply Keep;split;[unfold YD in Cell;lia|exists base,len;auto]. }
split.
2:{ intros ev rec Fr Stack Four.
assert(Live:Ya9 after ev rec).
{ pose proof(YrO s account ev rec Entry Stack)as LiveA.
destruct Mode as[(Phase&_)|(Resident&_)].
- exact(YgIZ input ctxt s0 k account after target v lower bs pl rows n bo arr tx log builder msg fence first ev rec D Map(QY.reached_trans _ _ _ _ _ _ Visit At)Ta Phase Arg Fr LiveA U P Read ltac:(lia)).
- exact(Ygnh input ctxt s0 k account after target v lower bs pl rows n bo arr tx log builder msg fence first ev rec D Map(QY.reached_trans _ _ _ _ _ _ Visit At)Ta Resident Arg Fr LiveA U P Read ltac:(lia)). }
destruct(Yhzi en fin bs pl rows n bo arr tx log builder msg fence first prior kb address(w2n tx)items target ret Me(YCQ en bs pl rows n bo arr tx prior log(n2w 0)kb address builder msg fence first(w2n tx)items ltac:(lia)Re)B L Ad K Ox Tail)as(u&w&hp&outer&registry&count&Width2&Shift&Mu&Ru&Au&Ku&Tu&Selected&Write&Final).
apply(YrO w t ev rec(eq_trans Exit Final)).
pose proof(YrO after u ev rec(eq_trans Shift Frame)Live)as StackU.
destruct Pos as[Created|Pos].
- exact(proj1(YgUh u w bs pl rows n bo arr tx log buf msg fence first prior kb address(w2n tx)items hp outer registry count target ret ev rec Mu Ru Selected L(Yca en u bs tx msg fence first target(Ya0 en u bs tx msg fence first Shift)Created)Au Ku Tu(Width2(Width Four))Fr StackU Write)).
- exact(proj1(YgUS u w bs pl rows n bo arr tx log buf msg fence first prior kb address(w2n tx)items hp outer registry count target ret ev rec Mu Ru Selected L Pos Au Ku Tu(Width2(Width Four))Fr StackU Write)). }
refine(Yvf bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns fin t Exit _).
exact(Update en fin Me(Yvf bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns after en Frame Next) (Yo8 _ _ _ _ after en Frame Ca) (YCQ en bs pl rows n bo arr tx prior log(n2w 0)kb address builder msg fence first(w2n tx)items ltac:(lia)Re)Ad K Ox Pos Tail).
Qed.
End QccE.
Module QccF.
Import Qa6 Qc6Q.
Import pan_commonProps.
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
Import QaD QbUX Qbhr QbUk QbUf QU QPU Qvo QaE Qaxh QQ QcF QaJ QN Qau Qat QH6 Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb5 QcXL QkD QcSS QazI QcG Qcp QbOs QcXM QeK QeR Qas Qev Qag Qdv Qab.
Import panProps.
  Theorem YijH {F}(s t:state 64 F)bs pl rows n bo arr tx prior log kb address buf msg fence first items hp outer registry count ret cell dir floor packet bytes(wide X:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in let G:=fun u=>YbK u bs pl rows n bo arr tx log buf cell dir floor msg fence first wide packet bytes/\Yav u in(forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->wide b len) -> (forall b len,X b len ->wide b len) ->YbW bs tx log bo arr floor ->mapped s ->G s ->YfH dir(w2n arr+128)(w2n tx)X s ->YbN s bs pl rows n bo arr tx prior log kb address builder msg fence first(w2n tx)items -> (forall q,List.In q items ->Yau X q) ->YHr s tx prior log kb address(w2n tx)items hp outer registry count ->Ya s(strlit "key")kb ->eval s YFV<>Some(ValWord(n2w 1)) ->evaluate(YrQ,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros builder G Sub Incl(B&JB&BA&AT&AF)M((Wide&Cat) &Links)Read(pr& (rn&_&_&_&_&_&Owners&Ext&_) &_)Away(Count&_&Id&Live&Targets&Ptr&Keys&Inner&_&Cover&Choice)K Hit Run.
destruct Choice as[Bad|(r&I&W&Pair)];[contradiction|].
pose proof Live as(_&Slot&Base&Al&H&Fit&J&Cap& (Ro&_&Each&_) &_).
pose proof Wide as(top&old&fresh&warm&Full).
change(YIA s bs tx msg fence first top old fresh warm wide)in Full.
pose proof Full as(P&_&_&BT&TF&FM&MF&FH&Bs&Ts&_).
unfold Yn in H,P;rewrite H in P;injection P as<-.
assert(Lay:Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm).
{ destruct Full as(_&Ah&L&_&_&_&_&_&_&_&Block&Tx&Warm& (Gr&Sep) &ND&Size).
do 13(split;[assumption|]).
split;[split;[|exact Sep]|split;[exact ND|intros b len O;exact(Size b len(Sub b len O))]].
intros q Iq;destruct(Gr q Iq)as(A&C);split;[exact A|intros b len c k O;exact(C b len c k(Sub b len O))]. }
pose proof(QeK.YeA s bs tx msg fence first X wide Wide Incl)as RX.
destruct(Ext hp old fresh warm Lay)as(_&Ne).
destruct(YgnD s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm items X Lay Ext RX Away)as(Gr&Bounds).
set(owns:=fun b len=>YS bs pl rows n bo arr tx log builder fence first b len \/X b len).
set(active:=(old++fresh)++warm)in*.
assert(Log:owns log YP)by(left;left;left;right;right;right;left;right;split;reflexivity).
destruct(Each r I)as(Tr&Earlier&_).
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
destruct(YgI0 s t hp log r kb ret owns(rest++active)M H Fit J Cap Tr Q Pair K Group Diff Bounds Log Run)as(stop&row&Pt&Align&Grow&HitId&_&_&Gt&Keep&Peers).
destruct Read as(h0&parts&records&zones&ix&H0&Frozen&Areas).
unfold Yn in H0;rewrite H in H0;injection H0 as<-.
assert(Cells:forall a,Yi1 bs tx msg active a ->memory t a=memory s a).
{ intros a[C|[C|[C|(q0&b&len&InQ&Sg&C)]]].
- apply(Keep bs 80 a);[left;left;left;left;auto|left;lia|exact C].
- apply(Keep tx 72 a);[left;left;right;auto|right;lia|exact C].
- apply(Keep fence(w2n first-w2n fence)a);[left;right;auto|right;lia|unfold YD in*;lia].
- exact(Peers q0 b len a(List.in_or_app _ _ _(or_intror InQ))Sg C). }
assert(Cold:forall a,Yi1 bs tx msg(old++fresh)a ->memory t a=memory s a).
{ intros a C;apply Cells.
destruct C as[A|[T|[MsgCell|(i&b&n0&Ii&Seg&Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists i,b,n0;split;[apply List.in_or_app;now left|auto]. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")).
{ refine(Yao(strlit "bs")YdE _(YrQ,s)(proj1 M)_ _ _ Run);vm_compute;reflexivity. }
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts")).
{ refine(Yao(strlit "ts")YhVi _(YrQ,s)(proj1 M)_ _ _ Run);vm_compute;reflexivity. }
split.
- split.
+exact(YiZd s bs tx msg fence first hp old fresh warm wide Full t stop Pt Align Grow BG TG Dom Byte Cells).
+refine(YiZc s t bs pl rows n bo arr tx log buf cell dir floor msg fence first wide packet bytes hp stop old fresh warm(w2n tx)parts records zones ix M Cat Full Cold Pt(proj1 Grow)_ _ Dom Byte Frozen _).
*refine(Yao(strlit "bal_accounts")Yht _(YrQ,s)(proj1 M)_ _ _ Run);vm_compute;reflexivity.
*refine(Yao(Yag false)Yht _(YrQ,s)(proj1 M)_ _ _ Run);vm_compute;reflexivity.
*intros b len Pick a C;destruct(Areas b len Pick)as(O&Lo&_);refine(Keep b len a(or_intror O)_ C);right;lia.
- exact(YiMz s t bs tx msg fence first hp stop old fresh warm wide Full Cold Pt(proj1 Grow) (eq_trans BG Bs)(eq_trans TG Ts)Dom Byte Links).
Qed.
End QccF.
Module QccG.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import ListNotations.
Import string.
Import mlstring.
Import Parameters.
Import pan_commonProps.
Import QZ Qbi QaJ QayF Qat QaT QbE Qa0.
Open Scope N_scope.
Import QJ2 Qb9h Qa9.
Lemma YijI {F}(s:state 64 F)tx fresh address tab off:List.Forall2(YaU s tx)tx_rows fresh ->List.NoDup(map Yo fresh) ->Yl s tx 32=Word address ->List.In off[8;24;40;56] ->Yl s tx off=Word tab ->tab<>address.
Proof.
intros Tr Unique Cell I Slot.
assert(Row:exists i a,List.nth_error tx_rows i=Some a/\record_offset a=off/\i<>3%nat).
{ destruct I as[<-|[<-|[<-|[<-|[]]]]];[exists 0%nat,(Build_record_table 8 20 24 32) |exists 2%nat,(Build_record_table 24 52 56 32)|exists 4%nat,(Build_record_table 40 52 56 8)|exists 6%nat,(Build_record_table 56 20 24 8)];repeat split;discriminate. }
destruct Row as(i&a&A& <- &Diff).
destruct(YFv _ _ _ i a Tr A)as(u&U& (_&Su) &_).
destruct(YFv _ _ _ 3%nat(Build_record_table 32 20 24 8)Tr eq_refl)as(v&V& (_&Sv) &_).
cbn[record_offset]in Sv;rewrite Slot in Su;rewrite Cell in Sv;injection Su as ->;injection Sv as ->.
intros Eq;apply Diff;apply(proj1(List.NoDup_nth_error _)Unique i 3%nat).
- apply List.nth_error_Some;rewrite List.nth_error_map,U;discriminate.
- rewrite !List.nth_error_map,U,V;cbn;congruence.
Qed.
Lemma YijJ {F}(s:state 64 F)tx old fresh warm address:List.Forall2(YaU s tx)tx_rows fresh ->List.NoDup(map Yo((old++fresh)++warm)) ->Yl s tx 32=Word address -> (forall r,List.In r old ->Yo r<>address) /\ (forall i,List.In i[8;24;40;56] ->Yl s tx i<>Word address).
Proof.
intros Tr Unique Slot.
rewrite List.map_app in Unique;apply YOZ in Unique as(U&_).
split.
- intros r I;destruct(Ybv s tx _ _(Build_record_table 32 20 24 8)Tr ltac:(cbn[tx_rows List.In];tauto))as(pre&item&post&Eq& (_&V) &_).
cbn[record_offset]in V;rewrite Slot in V;injection V as ->.
exact(Qb9h.nodup_app_apart Yo old fresh r item U I ltac:(rewrite Eq;apply List.in_elt)).
- intros i I V;rewrite List.map_app in U;apply YOZ in U as(_&N).
exact(YijI s tx fresh address address i Tr N Slot I V eq_refl).
Qed.
Lemma YijK {F}(t:state 64 F)(hp top:word 64)r q:Ybl t top q ->Yo q=Yo r -> (q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) ->forall b len,YV q b len ->YV r b len \/w2n hp<=w2n b.
Proof.
intros(_&_&_&Live)Id[->|Low]b len Seg;[now left|].
destruct Live as(_&_&_&_&_&pos&nx&live&slots&Lay&_).
destruct Lay as((F0&N0&O0) &K0&K1&_).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;left;auto|right;lia|right;lia|right;lia].
Qed.
End QccG.
Module QccH.
Import QPU Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT QiN Qab QJ QaJ Qau Qae Qad.
Open Scope N_scope.
Import Qbm QbE Qdq Qa0 Qa9 QaT.
Import QazI QcG QbOs Qzz QbUk Qat.
Import ListNotations.
Definition YijL(row q:table_instance):=if decide(Yo q=Yo row)then row else q.
Lemma YijM(row:table_instance)xs: (forall q,List.In q xs ->Yo q=Yo row ->Yaw q=Yaw row/\table_stride q=table_stride row) ->List.Forall2 Ycyc xs(List.map(YijL row)xs).
Proof.
induction xs as[|q xs IH];intros Sizes;cbn;constructor.
- unfold Ycyc,YijL;destruct(decide _)as[E|E];[exact(conj E(Sizes q(or_introl eq_refl)E))|auto].
- exact(IH(fun r I=>Sizes r(or_intror I))).
Qed.
Lemma YijN row xs q:List.In q(List.map(YijL row)xs) -> (q=row/\exists r,List.In r xs/\Yo r=Yo row) \/ (List.In q xs/\Yo q<>Yo row).
Proof.
intros M;apply List.in_map_iff in M as(r& <- &I);unfold YijL.
destruct(decide _)as[E|E];[left;split;[reflexivity|exists r;auto]|right;auto].
Qed.
Lemma YijO {F}(s:state 64 F)bs tx msg fence first hp old fresh warm owns row:YIA s bs tx msg fence first hp old fresh warm owns ->forall(t:state 64 F)stop,Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s -> (forall a,YD bs 80 a \/YD tx 72 a \/YD msg 176 a ->memory t a=memory s a) -> (forall q,List.In q((old++fresh)++warm) ->Yo q=Yo row ->Yaw q=Yaw row/\table_stride q=table_stride row) ->Ydn t stop owns(row::YTp row((old++fresh)++warm)) ->YIA t bs tx msg fence first stop(List.map(YijL row)old)(List.map(YijL row)fresh)(List.map(YijL row)warm)owns.
Proof.
intros(H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds).
intros t stop Stop Al Span BG TG Dom Byte Keep Sizes Group.
pose proof(YijM row old(fun q I=>Sizes q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))as O.
pose proof(YijM row fresh(fun q I=>Sizes q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))as T.
pose proof(YijM row warm(fun q I=>Sizes q(in_or_app _ _ _(or_intror I))))as W.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- refine(Ycyf t bs _ _ _ _ O). apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity].
- split.
+refine(Ycyf t tx _ _ _ _ T). apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*refine(Ycyf t msg _ _ _ _ W). apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;exact V]|exact Warm].
intros spec[<-|[<-|[]]];vm_compute;discriminate.
*split.
-- refine(YxY t stop owns _ _ _ Group).
intros q I;rewrite<-!List.map_app in I.
destruct(YijN _ _ _ I)as[(-> &_)|M];[now left|right;now apply YrZ].
-- split;[|intros b len P;specialize(Bounds b len P);lia].
rewrite<-!List.map_app,<-(Ycyg _ _(YijM row _ Sizes));exact Unique.
Qed.
End QccH.
Module QccI.
Import QEf.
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
Import QcC QcF Qat QeX Qau QfS Qae QaJ QaD QaT Qa9 QQ QT QJ QZ QaQ Qb5 Qld QeB QiN QdO Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaD QZ QT Qaa QiN QQ Qab QJ QaJ Qau Qae.
Open Scope N_scope.
Import Qa9 QqA Qmu QlO Qk3 QazI QayS Qld QeB.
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
Import QdO QaD Qb5 Qas Qld QT QeB Qk3 QQ Qab QcSj QcG QjJ Qau Qat Qae Qa9 QeX QaJ QcF QcC.
Import Qe9 QlO.
Open Scope N_scope.
  Import QccG QccH Qb52 Qb5C Qb8x QPU Qa9.
Theorem YijP {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp top old fresh warm ceiling more others zs ix row:mapped s ->YnC s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->YIA s bs tx msg fence first hp old fresh warm owns -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YIA t bs tx msg fence first top(List.map(YijL row)old)(List.map(YijL row)fresh)(List.map(YijL row)warm)owns ->Yl s tx 32=Word(Yo row) -> (forall r,List.In r(old++fresh) ->Yo r=Yo row ->row=r \/w2n hp<=w2n(array_keys(table_arrays_at row))) -> (forall a,YD tx 72 a ->memory t a=memory s a) -> (forall r,List.In r(old++fresh) ->Yo r<>Yo row ->forall b len a,YV r b len ->YD b len a ->memory t a=memory s a) ->Yn t top ->w2n hp<=w2n top ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->memaddrs t=memaddrs s ->be t=be s ->Yr9 s dir ceiling more others zs ix -> (forall b len,YeW s hp dir more others zs b len \/YV ix b len ->forall a,YD b len a ->memory t a=memory s a) ->YnC t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M(h&parts&records&zones&os&fs&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions&Registered&IndexAway) (Ptr&Al&Max&BL&TL&MF&Fst&Limit&BG&TG&Block&Tx&Warm&Gr&ND&Bounds)Sub Post Slot32 Moves Cells RowWords Stop Grow Accounts Key Dom Byte(m&Alt&AltLimit&Id&Live)Keep.
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
assert(Full:forall r,List.In r(old++fresh) ->Ybl s hp r).
{ intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))). }
assert(EqB:os=old).
{ apply(Yif s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|apply Full;apply in_or_app;auto]. }
assert(EqT:fs=fresh).
{ apply(Yif s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|apply Full;apply in_or_app;auto]. }
subst os fs.
destruct(YijJ s tx old fresh warm(Yo row)Tx ND Slot32)as(NoBlock&NoMark).
pose proof Post as(_&_&_&_&_&_&_&_&_&_&Bl&Tr&_&PostGroup&_).
set(new:=List.map(YijL row)old++List.map(YijL row)fresh).
assert(ReadyNew:forall q,List.In q new ->Ybl t top q).
{ intros q I;exact(proj1(proj1 PostGroup q(in_or_app _ _ _(or_introl I)))). }
assert(Pick:forall q,List.In q new ->exists r,List.In r(old++fresh) /\Yo q=Yo r/\ (q=r \/w2n hp<=w2n(array_keys(table_arrays_at q)))).
{ intros q I;unfold new in I;rewrite<-List.map_app in I.
destruct(YijN _ _ _ I)as[(-> &r&Ir&IdR)|(Iq&_)].
- exists r;exact(conj Ir(conj(eq_sym IdR)(Moves r Ir IdR))).
- exists q;auto. }
pose proof(proj1 Alt)as A;unfold Yn in A;rewrite Ptr in A;injection A as<-.
assert(ix=index).
{ refine(Yba s hp hp ix index(YaQ _ _ _ Live) (YaQ _ _ _ Ready)_);rewrite Name in Id;now injection Id. }
subst ix.
pose proof(YhaG parts records others zones)as Shrink.
set(common:=fun v=>records v/\others v).
pose proof(YhaF s hp dir parts records zones more others zs Dir Alt)as Both.
assert(Pieces:forall b len,YeW s hp dir parts common zones b len ->forall a,YD b len a ->memory t a=memory s a).
{ intros b len P;apply Keep;left.
apply(YxF s s hp hp dir more parts others zs Alt(fun _ _ _ _ _=>eq_refl)).
destruct P as[J|[([_ L] &N)|(v&k& [_ L] &Slot&N)]].
- now left.
- right;left;auto.
- right;right;exists v,k;auto. }
set(ext:=YxX parts hp top).
assert(Shape:ext=parts \/ (ext=YqW parts hp top/\w2n hp+24<=w2n top)).
{ unfold ext,YxX;destruct(decide _);auto. }
pose proof(YqC s t hp top dir parts ext common zones Both M Dom Byte Stop Grow Shape Accounts Pieces)as Dt.
assert(Extend:forall b len,YcP parts records zones b len ->YcP ext common zones b len).
{ intros b len P;destruct(Shrink b len P)as((p&size&Cover&L&R) &Separated).
split;[exists p,size;split;[unfold ext,YxX;destruct(decide _);[left|];exact Cover|lia]|exact Separated]. }
exists top,ext,common,zones,(List.map(YijL row)old),(List.map(YijL row)fresh),index.
do 4(split;[assumption|]).
split.
- refine(Yf12 t top _ owns _(fun b len P=>Sub b len(or_introl P))_).
refine(YxY t top owns _ _ _ PostGroup);intros;apply in_or_app;now left.
- split.
+intros q I Case.
assert(Pre:List.In q(old++fresh) /\Yo q<>Yo row/\ (List.In q old \/exists i,List.In i[8;24;40;56] /\Yl s tx i=Word(Yo q))).
{ destruct Case as[Old|(i&Off&Slot)].
- destruct(YijN _ _ _ Old)as[(_&r&Ir&Eq)|(O&Diff)].
+contradiction(NoBlock r Ir Eq).
+split;[apply in_or_app;now left|auto].
- assert(SlotS:Yl s tx i=Word(Yo q)).
{ unfold Yl in*;rewrite<-Slot;symmetry;apply Cells.
unfold YD;assert(i+8<=72)by(cbn in Off;lia).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
rewrite<-List.map_app in I.
destruct(YijN _ _ _ I)as[(-> &_)|(O&Diff)].
+contradiction(NoMark i Off SlotS).
+split;[exact O|split;[exact Diff|right;exists i;auto]]. }
destruct Pre as(Iq&Diff&StrongQ).
exact(YeMT s t hp top q(Strong q Iq StrongQ)Grow Dom Byte(fun b len a S=>RowWords q Iq Diff b len a S)).
+split.
*intros q I;destruct(Pick q I)as(r&Ir&Eq&Move).
exact(Yes7 s t hp top dir parts common zones r q Both(fun b len P=>Shrink b len(Sep r Ir b len P)) (ReadyNew q I)Eq Move).
*split;[now rewrite Key|split;[exact Width|split;[exact Start|split]]].
-- exact(YeMT s t hp top index Ready Grow Dom Byte(fun b len a S=>Keep b len(or_intror S)a)).
-- split.
++intros b len c k[Prefix|[Record|(q&I&Seg)]]Sg.
**exact(Apart b len c k(or_introl Prefix)Sg).
**exact(Apart b len c k(or_intror(or_introl Record))Sg).
**destruct(Pick q I)as(r&Ir&Eq&Move).
destruct(YijK t hp top r q(ReadyNew q I)Eq Move b len Seg)as[Old|Above].
--- apply(Apart b len c k);[right;right;exists r;auto|exact Sg].
--- right;pose proof(YesS s hp index Ready c k Sg);lia.
++split;[exact Scratch|split].
**intros b len P;exact(Extend b len(Safe b len P)).
**split.
--- destruct Floor as(L&R&Z);split;[exact L|split].
+++intros ad[AA _];exact(R ad AA).
+++intros ad k b len[AA _];exact(Z ad k b len AA).
--- split;[exact(N.le_trans _ _ _ Bound Grow)|split].
+++destruct Regions as(C&D&E&G&I).
exact(conj(Extend _ _ C)(conj(Extend _ _ D)(conj(Extend _ _ E)(conj(Extend _ _ G)(Extend _ _ I))))).
+++exact(conj(Extend _ _ Registered)IndexAway).
Qed.
End QccI.
Module QccJ.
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
Import Qa9 Qat QaJ Qad QT QU QQ QN Qha Qab QaT QJ Qau Qaa Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qef.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import Qdr QlH QiN QaE QZ QaQ.
Import QcU QuP QpN QIc Qks Qfu QNP Qac QKw Qae7 Qbki QcF.
Theorem YijQ {F}(s t:state 64 F)hp log outer key value ret:let a:=table_arrays_at outer in YaT s hp outer ->Yn s hp ->w2n hp<=w2n Yy ->w2n log+YP<=dimword 64 ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->Yau(fun b n=>b=log/\n=YP)outer ->YBS s hp outer key ->mapped s ->Ya s(strlit "t")(Yo outer) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->forall last row,Ybl t last row ->Yo row=Yo outer ->row=outer \/table_stride row=table_stride outer/\w2n hp<=w2n(array_keys(table_arrays_at row)).
Proof.
intros a Row H Fit Bound J Cap Away Query M T K V Run.
destruct(Y2i _ s s t hp log _ key _ ret M H Fit Bound J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&n&At&SetRun&Frame&_&Te&Ke&Ve&A&Grow&_&Names&Dom&Byte&Mem).
assert(Old:forall b len x,YV outer b len ->YD b len x ->memory en x=memory s x).
{ intros b len x Seg Cell;pose proof(Yjz s hp outer b len Row Seg);pose proof(Away log YP b len(conj eq_refl eq_refl)Seg).
apply Mem;unfold YD in Cell;unfold YU in*;lia. }
assert(P:Yn en next)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped en)by exact(path_mapped _ _ _ _ M At).
intros last row Ready Id.
assert(R:YaT en next outer)by exact(Ysp en hp next outer(Yfc s en hp outer Row Dom Byte Old)(proj1 Grow)).
assert(Same:YaT fin next outer ->row=outer).
{ intros Same;exact(Yba t last next row outer Ready(proj1(YiZ fin t next outer Frame Same))Id). }
assert(Move:forall ns ord ht,YaT fin ht(relocated_row outer next ns ord) ->table_stride row=table_stride outer/\w2n hp<=w2n(array_keys(table_arrays_at row))).
{ intros ns ord ht Live.
rewrite(Yba t last ht row _ Ready(proj1(YiZ fin t ht _ Frame Live))Id).
split;[reflexivity|exact(proj1 Grow)]. }
destruct Query as[Query|(High&KeyFit)].
2:{ destruct(YdEz en fin next outer key(Word value)rv R P A(proj2 Grow)High KeyFit Me Te Ke Ve SetRun)as[OldRow|(ns&ord&ht&Ht&_&Moved)].
- left;exact(Same OldRow).
- right;exact(Move ns ord ht Moved). }
assert(Q:YeB en(Yo outer) \/YpU(Yo outer)next(array_keys a)(array_nodes a)(array_order a)(Yde a)(table_stride outer)key(Yaw outer)).
{ destruct Query as[Empty|Query].
- left;unfold YeB,Yl in*;rewrite(Old(Yo outer)88);[exact Empty|left;auto|].
pose proof(Yjz s hp outer(Yo outer)88 Row(or_introl(conj eq_refl eq_refl)));unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;destruct Query as(Allocated&Fit' &Disjoint);split;[intros x I;destruct(Allocated x I);split;[lia|assumption]|split;[lia|exact Disjoint]]. }
destruct Q as[Z|Res].
- left;exact(Same(proj2(Yd4u en fin next outer(Word value)rv(proj1 R)Z Me Te Ve SetRun))).
- destruct(YeIx en fin next outer key value rv R P A(proj2 Grow)Res Me Te Ke Ve SetRun)as[OldRow|(ns&ord&ht&Ht&_&Moved)].
+left;exact(Same OldRow).
+right;exact(Move ns ord ht Moved).
Qed.
End QccJ.
Module QccK.
Import Qa9 QbUT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import panProps.
Import Parameters.
Import QaB QbUU QbUW QeA QT Qag QU Qa6 QaE QQ QaJ QN Qau Qat QH6 QHq Qae QcU Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation js:=(Yh guestFn_jset).
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import panProps.
Import Parameters.
Import QbUT QZ QT QU Qaxf Qdr QO7 Qaa QC5 QaE QaL QQ QPc QJO Qab QR8 QNP Qbh QaJ QN Qau Qat QQ3 QHq Qae Qfu QcU Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qbki QbaV QccJ.
Local Lemma YijR {F}(s t:state 64 F)hp log target key val ret owns peers:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->YaT s hp target ->YBS s hp target key ->Ya s(strlit "t")(Yo target) ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->Ydn s hp owns(target::peers) -> (forall q,List.In q peers ->Yo target<>Yo q) -> (forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->owns log YP ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->exists top row,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\ Yo row=Yo target/\Yaw row=Yaw target/\ YaT t top row/\Ydn t top owns(row::peers) /\ (forall b len a,owns b len ->YU b len log YP ->YD b len a ->memory t a=memory s a) /\ (forall q b len a,List.In q peers ->YV q b len ->YD b len a ->memory t a=memory s a).
Proof.
intros M H Fit J Cap Tr[Q|[High End]]T K V Group Ne Bounds Log Run.
- exact(YgHw s t hp log target key val ret owns peers M H Fit J Cap Tr Q T K V Group Ne Bounds Log Run).
- exact(YgUP s t hp log target key val ret owns peers M H Fit J Cap Tr High End T K V Group Ne Bounds Log Run).
Qed.
Local Lemma YijS {F}(s t:state 64 F)hp log target key owns peers:mapped s ->Yn s hp ->sourceBase<=w2n hp ->aligned 3 hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->YaT s hp target ->YBS s hp target key ->Ya s(strlit "outer")(Yo target) ->Ya s(strlit "addr")key ->Ydn s hp owns(target::peers) -> (forall q,List.In q peers ->Yo target<>Yo q) -> (forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->owns log YP ->evaluate(Yq6,s)=(None,t) ->exists top row src,Yn t top/\YaT t top row/\(row=target \/table_stride row=table_stride target/\w2n hp<=w2n(array_keys(table_arrays_at row))) /\aligned 3 top/\w2n hp+88<=w2n top<=w2n Yy/\ Yo row=Yo target/\Yaw row=Yaw target/\ Yo src=hp/\Yaw src=32/\YaT t top src/\YeB t(Yo src) /\ Ya t(strlit "inner")(Yo src) /\ (forall k,k<>strlit "inner" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\ Ydn t top owns(src::row::peers) /\ (forall q,List.In q(row::peers) ->Yo src<>Yo q) /\ (forall b len a,owns b len ->YU b len log YP ->YD b len a ->memory t a=memory s a) /\ (forall q b len a,List.In q peers ->YV q b len ->YD b len a ->memory t a=memory s a).
Proof.
intros M H Base Al Fit J Cap Tr Q T K Group Ne Bounds Log Run.
unfold Yq6 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YeH4,s))as[[res|]mid]eqn:Alloc in Run;[discriminate Run|].
destruct(YeGs s mid(strlit "inner")hp owns _ M H Base Fit Al Group(fun b len O=>proj2(proj2(Bounds _ _ O)))Alloc)as(Loc&G&Keep0&h&src&Ptr&A&Span&Name&Addr&Width&_&Ready&Others&Peers).
destruct(YeIt mid t target hp key(strlit "outer")(strlit "addr")(strlit "inner") (YI _ _ _ _ Alloc M)ltac:(unfold Ya;rewrite Loc by discriminate;exact T)ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Name Run)as(en&fin&rv&Entry&Exit&Tab&Key&Val&Ev).
assert(Old:forall a,w2n a+8<=w2n hp ->memory en a=memory s a).
{ intros a L;change(memory(Yj en)a=memory s a);rewrite Entry;exact(Keep0 a L). }
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact(YI _ _ _ _ Alloc M)).
assert(He:Yn en h)by(change(Yn(Yj en)h);rewrite Entry;exact Ptr).
assert(Gl:globals en=globals mid)by exact(f_equal(@globals 64 F)Entry).
destruct(evaluate_invariants _ _ _ _ Alloc)as(D&_&B&_).
assert(Dom:memaddrs en=memaddrs s)by exact(eq_trans(f_equal(@memaddrs 64 F)Entry)D).
assert(Byte:be en=be s)by exact(eq_trans(f_equal(@be 64 F)Entry)B).
assert(Ge:Ydn en h owns(target::src::peers)).
{ eapply(YlZ mid en h h owns _(YeXR mid h owns(src::target::peers) (target::src::peers)ltac:(intros;cbn;tauto)Peers) (N.le_refl _)(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)).
- intros r b len a I Seg W;exact(f_equal(fun z:state 64 F=>memory z a)Entry). }
assert(Re:YaT en h target).
{ apply(Ysp en hp h target);[apply(Yfc s en hp target Tr Dom Byte)|lia].
intros b len x Seg W;apply Old;pose proof(YCN s hp target b len Tr Seg);unfold YD in W;lia. }
assert(Qe:YBS en h target key).
{ destruct Q as[Q|High];[left|now right]. destruct Q as[Z|(Allocated&Pre&Apart)].
- left;unfold YeB,Yl;rewrite Old;[exact Z|].
pose proof(YCN s hp target _ _ Tr(or_introl(conj eq_refl eq_refl)));rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- right;split;[intros b Ib;destruct(Allocated b Ib);split;[lia|assumption]|split;[lia|exact Apart]]. }
assert(Ne':forall q,List.In q(src::peers) ->Yo target<>Yo q).
{ intros q[<-|I];[rewrite Addr;exact(Others target(or_introl eq_refl))|exact(Ne q I)]. }
destruct(YijR en fin h log target key hp rv owns(src::peers)Me He(proj2 Span)ltac:(rewrite Gl,G by(cbn;tauto);exact J)ltac:(rewrite Gl,G by(cbn;tauto);exact Cap)Re Qe Tab Key Val Ge Ne' ltac:(intros b len O;specialize(Bounds _ _ O);lia)Log Ev)as(top&row&P&At&Grow&Id&Size&Done&Gf&Keep&Rest).
assert(Rel:row=target \/table_stride row=table_stride target/\w2n hp<=w2n(array_keys(table_arrays_at row))).
{ assert(Away:Yau(fun b n=>b=log/\n=YP)target).
{ intros b n c k[-> ->]Seg;exact(proj2(proj1 Group target(or_introl eq_refl))_ _ _ _ Log Seg). }
destruct(YijQ en fin h log target key hp rv Re He(proj2 Span)ltac:(pose proof(w2n_lt hp);specialize(Bounds _ _ Log);lia)ltac:(rewrite Gl,G by(cbn;tauto);exact J)ltac:(rewrite Gl,G by(cbn;tauto);exact Cap)Away Qe Me Tab Key Val Ev top row(proj1 Done)Id)as[Same|(Stride&High)];[now left|right;split;[exact Stride|lia]]. }
assert(Same:forall b len a,YV src b len ->YD b len a ->memory t a=memory mid a).
{ intros b len a S W;change(memory(Yj t)a=memory(Yj mid)a);rewrite Exit,<-Entry;exact(Rest src b len a(or_introl eq_refl)S W). }
assert(Z:Yan mid(Yo src)24(n2w 0))by(rewrite Addr;exact(YeJ4 s mid(strlit "inner")hp M H Base Fit Al Alloc)).
destruct(YeJP mid h src Ready Z)as(Src&Empty&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dt&_&Bt&_).
exists top,row,src;split;[change(Yn(Yj t)top);rewrite Exit;exact P|].
split;[exact(YiZ fin t top row Exit Done)|].
split;[exact Rel|split;[exact At|split;[lia|split;[exact Id|split;[exact Size|split;[exact Addr|split;[exact Width|]]]]]]].
split;[exact(Ysp t h top src(Yfc mid t h src Src Dt Bt Same)(proj1 Grow))|].
split.
- unfold YeB,Yl;rewrite(Same(Yo src)88);[exact Empty|left;auto|].
unfold YD;rewrite Addr,Yq by(pose proof(w2n_lt h);lia);lia.
- split;[unfold Ya;rewrite(kl _ _(strlit "inner")_ Run eq_refl),Addr;exact Name|].
split;[intros k Diff;rewrite(kl _ _ k _ Run eq_refl);exact(Loc k Diff)|].
split.
+eapply(YlZ fin t top top owns _(YeXR fin top owns(row::src::peers) (src::row::peers)ltac:(intros;cbn;tauto)Gf) (N.le_refl _)(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit)).
*intros r b len a I Seg W;exact(f_equal(fun z:state 64 F=>memory z a)Exit).
+split.
*intros q[<-|I];rewrite Addr;[rewrite Id;exact(not_eq_sym(Others target(or_introl eq_refl)))|exact(not_eq_sym(Others q(or_intror I)))].
*split.
-- intros b len a O Gap W;change(memory(Yj t)a=memory s a);rewrite Exit.
exact(eq_trans(Keep _ _ _ O Gap W)(Old a ltac:(specialize(Bounds _ _ O);unfold YD in W;lia))).
-- intros q b len a I Seg W;change(memory(Yj t)a=memory s a);rewrite Exit.
destruct(proj1(proj1 Group q(or_intror I)))as(Bq&Wq&Wide&Rep).
pose proof(YcE s hp _ _ _ _ Rep Bq Wide b len Seg).
exact(eq_trans(Rest q b len a(or_intror I)Seg W)(Old a ltac:(unfold YD in W;lia))).
Qed.
Theorem YijT {F}(s t:state 64 F)hp log target key valuekey ret owns peers:mapped s ->Yn s hp ->sourceBase<=w2n hp ->aligned 3 hp ->w2n hp<=w2n Yy ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->YaT s hp target ->YBS s hp target key ->Ya s(strlit "outer")(Yo target) ->Ya s(strlit "addr")key ->Ydn s hp owns(target::peers) -> (forall q,List.In q peers ->Yo target<>Yo q) -> (forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->owns log YP ->Ya s(strlit "key")valuekey ->eval s YFV=Some(ValWord(n2w 1)) ->evaluate(YrQ,s)=(Some(panSem.Return ret),t) ->exists top row src,Yn t top/\YaT t top row/\(row=target \/table_stride row=table_stride target/\w2n hp<=w2n(array_keys(table_arrays_at row))) /\aligned 3 top/\w2n hp+88<=w2n top<=w2n Yy/\ Yo row=Yo target/\Yaw row=Yaw target/\ Yo src=hp/\Yaw src=32/\YaT t top src/\ Ydn t top owns(src::row::peers) /\ (forall q,List.In q(row::peers) ->Yo src<>Yo q) /\ (forall b len a,owns b len ->YU b len log YP ->YD b len a ->memory t a=memory s a) /\ (forall q b len a,List.In q peers ->YV q b len ->YD b len a ->memory t a=memory s a).
Proof.
intros M H Base Al Fit J Cap Tr Q T K Group Ne Bounds Log KV Guard Run.
destruct(YaG YCp _ s t ret eq_refl Run)as(u&Sel&Tail).
unfold YCp in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Guard in Sel;change(evaluate(Yq6,s)=(None,u))in Sel.
destruct(YijS s u hp log target key owns peers M H Base Al Fit J Cap Tr Q T K Group Ne Bounds Log Sel)as(h&row&src&Ptr&TrRow&Rel&A&Grow&Id&Width&Addr&Size&Ready&Empty&Name&Loc&Gu&Nu&Keep&Rest).
assert(Stable:forall k,Y90 k ->keeps_key k YdE Yq6=true ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k(_&Table)Checked;exact(Yao _ _ Table(_,s)(proj1 M)Checked _ _ Sel). }
destruct journal_globals_fixed as(Jf&Cf).
destruct(YgHz u t h log src valuekey ret owns(row::peers) (YI _ _ _ _ Sel M)Ptr(proj2 Grow)ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf eq_refl);exact Cap)Ready(or_introl Empty)Name ltac:(unfold Ya;rewrite Loc by discriminate;exact KV)Gu Nu ltac:(intros b len O;specialize(Bounds _ _ O);lia)Log Tail)as(top&updated&Pt&At&Span&Eq&W&Rt&Gt&Keep' &Rest').
assert(EndRow:YaT t top row).
{ destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&B&_).
apply(Ysp t h top row);[apply(Yfc u t h row TrRow D B)|lia].
intros b len a;exact(Rest' row b len a(or_introl eq_refl)). }
exists top,row,updated;split;[exact Pt|split;[exact EndRow|]]. split;[exact Rel|split;[exact At|split;[lia|split;[exact Id|split;[exact Width|]]]]].
split;[exact(eq_trans Eq Addr)|split;[exact(eq_trans W Size)|split;[exact Rt|split;[exact Gt|]]]].
split;[rewrite Eq;exact Nu|split].
- intros b len a O Gap Cell;exact(eq_trans(Keep' b len a O Gap Cell)(Keep b len a O Gap Cell)).
- intros q b len a I Seg Cell;exact(eq_trans(Rest' q b len a(or_intror I)Seg Cell)(Rest q b len a I Seg Cell)).
Qed.
End QccK.
Module QccL.
Import panLang.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qbm QZ QlN Qaa QcF QazI QN Qau Qat QaT Qae QdB QbE Qa0 Qfu QcU Qcp.
Open Scope N_scope.
Import lemmas.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Import SourceSemantics Parameters.
Local Opaque evaluate Yi.
Lemma YijU {F}(s t:state 64 F)bs tx msg fence first hp top old fresh warm owns row:YIA s bs tx msg fence first hp old fresh warm owns ->YaT t top row -> (forall r,List.In r(old++fresh) ->Yo r=Yo row ->Yaw r=Yaw row) -> (forall a,YD bs 80 a \/YD tx 72 a ->memory t a=memory s a) -> (forall r,List.In r(old++fresh) ->Yo r<>Yo row ->forall b len a,YV r b len ->YD b len a ->memory t a=memory s a) ->Yn t top ->w2n hp<=w2n top ->FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx) ->memaddrs t=memaddrs s ->be t=be s ->Yav s ->Yav t.
Proof.
intros(H&Al&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Done Width Cold Peer Stop Grow BG TG Dom Byte Links b u B U.
pose proof H as Ptr;unfold Yn in Ptr.
rewrite BG in B;injection B as<-;rewrite TG in U;injection U as<-.
destruct(Links bs tx Bs Ts)as(Order&Fields&hb&q&Pb&Sb&Rb&Wb).
assert(Row:forall base spec r, (base=tx/\List.In spec tx_rows \/base=bs/\spec=YaL) ->Yl s base(record_offset spec)=Word(Yo r) ->YaT s hp r ->exists q,Yo q=Yo r/\Yaw q=Yaw r/\YaT t top q).
{ intros base spec r Kind Slot Tr.
assert(Member:exists item,List.In item(old++fresh) /\ Yl s base(record_offset spec)=Word(Yo item)).
{ destruct Kind as[[->I]|[-> ->]].
- destruct(Ybv s tx _ _ spec Tx I)as(pre&item&post&Eq& (_&Sl) &_).
exists item;split;[apply in_or_app;right;rewrite Eq;apply in_elt|exact Sl].
- assert(I:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ _ _ Block I)as(pre&item&post&Eq& (_&Sl) &_).
exists item;split;[apply in_or_app;left;rewrite Eq;apply in_elt|exact Sl]. }
destruct Member as(item&I&Cell).
destruct(proj1 Gr item(in_or_app _ _ _(or_introl I)))as(Ready&Apart).
assert(Eq:item=r)by(apply(Yba s hp hp item r Ready(proj1 Tr));congruence).
subst item;destruct(decide(Yo r=Yo row))as[Same|Diff].
- exists row;exact(conj(eq_sym Same)(conj(eq_sym(Width r I Same))Done)).
- exists r;split;[reflexivity|split;[reflexivity|]];apply(YrR t hp top r Grow);apply(Yfc s t hp r Tr Dom Byte).
exact(Peer r I Diff). }
assert(Cells:forall spec,List.In spec tx_rows ->Yl t tx(record_offset spec)=Yl s tx(record_offset spec)).
{ intros spec I;pose proof(transaction_field_fits spec I).
unfold Yl;apply Cold;right;unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[exact(Yic s t tx Order Cells)|split].
- intros spec I;destruct(Fields spec I)as(hr&r&Pr&Sr&Tr).
unfold Yn in Pr;rewrite Ptr in Pr;injection Pr as<-.
destruct(Row tx spec r(or_introl(conj eq_refl I))Sr Tr)as(next&Id&_&Ready).
exists top,next;split;[exact Stop|split;[now rewrite Id,Cells|exact Ready]].
- unfold Yn in Pb;rewrite Ptr in Pb;injection Pb as<-.
destruct(Row bs YaL q(or_intror(conj eq_refl eq_refl))(proj2 Sb)Rb)as(next&Id&Size&Ready).
exists top,next;split;[exact Stop|split].
+rewrite Id.
destruct Sb as(D&Val);split;[now rewrite Dom|unfold Yl;rewrite Cold;[exact Val|]].
left;unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+exact(conj Ready(eq_trans Size Wb)).
Qed.
End QccL.
Module QccM.
Import Qa6 Qc6Q.
Import pan_commonProps.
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
Import QaD Qbki QbUk QbUj QbUf QU QPU QQ9 Qvo QaE QQ QcF QaJ QN Qau Qat QH6 Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb5 QkD QazI QcG Qcp QbOs QeR Qas Qev Qag Qdv Qab Qad.
Import panProps.
Import QccI QccK QccL QccH Qa9.
Theorem YijV {F}(s t:state 64 F)bs pl rows n bo arr tx prior log kb address buf msg fence first items hp outer registry count target ret cell dir floor packet bytes(wide X:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in let G:=fun u=>YbK u bs pl rows n bo arr tx log buf cell dir floor msg fence first wide packet bytes/\Yav u in(forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->wide b len) -> (forall b len,X b len ->wide b len) ->YbW bs tx log bo arr floor ->mapped s ->G s ->YfH dir(w2n arr+128)(w2n tx)X s ->YbN s bs pl rows n bo arr tx prior log kb address builder msg fence first(w2n tx)items ->YHr s tx prior log kb address(w2n tx)items hp outer registry count ->Ya s(strlit "key")kb ->Ya s(strlit "addr")target ->Ya s(strlit "outer")address -> (w2n target<=w2n log \/YBS s hp outer target) ->eval s YFV=Some(ValWord(n2w 1)) ->evaluate(YrQ,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros builder G Sub Incl(B&JB&BA&AT&AF)M((Wide&Cat) &Links)Read(pr& (rn&_&_&_&_&_&Owners&Ext&_) &_) (Count&_&Id&Live&Targets&Ptr&Keys&Inner&_&Cover&Choice)K Addr Table Query Miss Run.
subst address.
pose proof Live as(_&Slot&Base&Al&H&Fit&J&Cap& (Ro&_&Each&_) &_).
pose proof Wide as(top&old&fresh&warm&Full).
change(YIA s bs tx msg fence first top old fresh warm wide)in Full.
pose proof Full as(P&_&_&BT&TF&FM&MF&FH&Bs&Ts&_).
unfold Yn in H,P;rewrite H in P;injection P as<-.
assert(Lay:Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm).
{ destruct Full as(_&Ah&L&_&_&_&_&_&_&_&Block&Tx&Warm& (Gr&Sep) &ND&Size).
do 13(split;[assumption|]).
split;[split;[|exact Sep]|split;[exact ND|intros b len O;exact(Size b len(Sub b len O))]].
intros q Iq;destruct(Gr q Iq)as(A&C);split;[exact A|intros b len c k O;exact(C b len c k(Sub b len O))]. }
pose proof Full as(_&_&_&_&_&_&_&_&_&_&_&_&_&Gr&_&Bounds).
set(active:=(old++fresh)++warm)in*.
destruct(YeXi s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO&Apart).
assert(Q:YBS s hp outer target).
{ destruct Query as[Early|Q];[left;exact(YgIK s tx hp log kb outer registry target Live Early)|exact Q]. }
set(rest:=YTp outer active).
assert(Group:Ydn s hp wide(outer::rest)).
{ refine(YxY s hp wide active _ _ Gr).
intros q[<-|I0];[exact InO|exact(proj1(proj1(YrZ _ _ _)I0))]. }
assert(Diff:forall q,List.In q rest ->Yo outer<>Yo q)by(intros q I;exact(not_eq_sym(proj2(proj1(YrZ _ _ _)I)))).
assert(Log:wide log YP)by(apply Sub;left;left;right;right;right;left;right;split;reflexivity).
destruct(YijT s t hp log outer target kb ret wide rest M H Base Al Fit J Cap Ro Q Table Addr Group Diff Bounds Log K Miss Run)as(stop&row&src&Pt&Done&Rel&Align&Grow&Eq&Size&New&_&_&Gt&Unique&Keep&Peers).
assert(Sizes:forall q,List.In q active ->Yo q=Yo row ->Yaw q=Yaw row/\table_stride q=table_stride row).
{ intros q I E;rewrite(Yba s hp hp q outer(proj1(proj1 Gr q I))(proj1 Ro)(eq_trans E Eq)).
split;[exact(eq_sym Size)|destruct Rel as[->|[Stride _]];congruence]. }
assert(Moves:forall q,List.In q(old++fresh) ->Yo q=Yo row ->row=q \/w2n hp<=w2n(array_keys(table_arrays_at row))).
{ intros q I E;rewrite(Yba s hp hp q outer(proj1(proj1 Gr q(List.in_or_app _ _ _(or_introl I))))(proj1 Ro)(eq_trans E Eq)).
destruct Rel as[R|[_ R]];auto. }
assert(Cells:forall a,YD bs 80 a \/YD tx 72 a \/YD msg 176 a ->memory t a=memory s a).
{ intros a[C|[C|C]].
- apply(Keep bs 80 a);[apply Sub;left;left;left;auto|left;lia|exact C].
- apply(Keep tx 72 a);[apply Sub;left;right;auto|right;lia|exact C].
- apply(Keep fence(w2n first-w2n fence)a);[apply Sub;right;auto|right;lia|unfold YD in*;lia]. }
assert(Other:forall r,List.In r(old++fresh) ->Yo r<>Yo row ->forall b len a,YV r b len ->YD b len a ->memory t a=memory s a).
{ intros r I Ne b len a;apply Peers with(q:=r);unfold rest;apply YrZ;split;[apply List.in_or_app;now left|congruence]. }
destruct Read as(h0&parts&records&zones&ix&H0&Frozen&Areas).
unfold Yn in H0;rewrite H in H0;injection H0 as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")).
{ refine(Yao(strlit "bs")YdE _(YrQ,s)(proj1 M)_ _ _ Run);vm_compute;reflexivity. }
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts")).
{ refine(Yao(strlit "ts")YhVi _(YrQ,s)(proj1 M)_ _ _ Run);vm_compute;reflexivity. }
assert(Span:w2n hp<=w2n stop<=w2n Yy)by lia.
assert(After:Ydn t stop wide(row::YTp row active)).
{ refine(YxY t stop wide _ _ _ Gt).
intros q[<-|I];[right;now left|right;right].
apply YrZ in I as(A&D);apply YrZ;split;[exact A|congruence]. }
pose proof(YijO s bs tx msg fence first hp old fresh warm wide row Full t stop Pt Align Span BG TG Dom Byte Cells Sizes After)as Post.
split.
- split.
+exists stop,(List.map(YijL row)old),(List.map(YijL row)fresh),(List.map(YijL row)warm);exact Post.
+refine(YijP s t bs pl rows n bo arr tx log buf cell dir floor msg fence first wide packet bytes hp stop old fresh warm(w2n tx)parts records zones ix row M Cat Full Sub Post _ Moves(fun a C=>Cells a(or_intror(or_introl C)))Other Pt(proj1 Span)_ _ Dom Byte Frozen _).
*rewrite Eq;exact(proj2 Slot).
*refine(Yao(strlit "bal_accounts")Yht _(YrQ,s)(proj1 M)_ _ _ Run);vm_compute;reflexivity.
*refine(Yao(Yag false)Yht _(YrQ,s)(proj1 M)_ _ _ Run);vm_compute;reflexivity.
*intros b len Pick a C;destruct(Areas b len Pick)as(O&Lo&_);refine(Keep b len a(Incl b len O)_ C);right;lia.
- refine(YijU s t bs tx msg fence first hp stop old fresh warm wide row Full Done _ _ Other Pt(proj1 Span) (eq_trans BG Bs)(eq_trans TG Ts)Dom Byte Links).
+intros q I E;exact(proj1(Sizes q(List.in_or_app _ _ _(or_introl I))E)).
+intros a[C|C];apply Cells;auto.
Qed.
End QccM.
Module QccN.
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
Import QfZ Qbaf QbZ QZ QU Qvo QaE QQ QcF QcKG Qat QaxX QaT QbE Qa0 Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.
Import QccF QccM QcZt QkD QcG Qcp Qas QaD Qdv QH6 QeK.
Theorem YijW {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first prior kb address items target ret X cell dir floor packet(stop:word 64)(wide:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in let G:=fun u=>YbK u bs pl rows n bo arr tx log buf cell dir floor msg fence first wide packet(w2n stop-w2n packet) /\Yav u in(forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->wide b len) -> (forall b len,X b len ->wide b len) ->YbW bs tx log bo arr floor ->G s ->YfH dir(w2n arr+128)(w2n tx)X s ->mapped s ->YbN s bs pl rows n bo arr tx prior log kb address builder msg fence first(w2n tx)items ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address -> (Yci s bs tx msg fence first target \/w2n target<=w2n log \/ (w2n Yy<=w2n target/\w2n target+20<=dimword 64)) ->evaluate(YeJ5,s)=(Some(panSem.Return ret),t) -> (forall q,List.In q items ->Yau X q) ->G t.
Proof.
intros builder G Sub Incl Bounds Gs Read M R B A Addr Key Table Pos Run Away.
pose proof(YeA s bs tx msg fence first X wide(proj1(proj1 Gs))Incl)as RX.
destruct(Yhzi s t bs pl rows n bo arr tx log builder msg fence first prior kb address(w2n tx)items target ret M R B A Addr Key Table Run)as(en&fin&hp&outer&registry&count&_&Entry&Me&Re&Ad&K&T&Selected&Update&Exit).
pose proof(Yvf bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wide s en Entry Gs)as Ge.
pose proof(Yo8 _ _ _ _ s en Entry Read)as Ce.
refine(Yvf bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wide fin t Exit _).
destruct(classic(eval en YFV=Some(ValWord(n2w 1))))as[Miss|Hit].
2:{ exact(YijH en fin bs pl rows n bo arr tx prior log kb address buf msg fence first items hp outer registry count ret cell dir floor packet _ wide X Sub Incl Bounds Me Ge Ce Re Away Selected K Hit Update). }
refine(YijV en fin bs pl rows n bo arr tx prior log kb address buf msg fence first items hp outer registry count target ret cell dir floor packet _ wide X Sub Incl Bounds Me Ge Ce Re Selected K Ad T _ Miss Update).
destruct Selected as(_&_&_&Live&_).
pose proof Live as(_&Slot&_&_&H&_&_&_& (Ro&_) &_).
destruct Pos as[Created|[Early|[HighT End]]].
- right;left;exact(YgUg en bs tx msg fence first hp outer target(Yca s en bs tx msg fence first target(Ya0 s en bs tx msg fence first Entry)Created) (proj2 Slot)H Ro).
- exact(or_introl Early).
- right;right;split;[exact HighT|].
destruct(Ya0 s en bs tx msg fence first Entry X RX)as(top&old&fresh&warm&_&_&_&_&_&_&_&_&_&_&_&Tx&_&Group&_).
set(active:=(old++fresh)++warm)in*.
assert(Width:Yaw outer=20).
{ destruct(Ybv _ _ _ _(Build_record_table 32 20 24 8)Tx ltac:(cbn[tx_rows List.In];tauto))as(pre&q&post&E&Bind&Size&_).
assert(Iq:List.In q active)by(apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt).
assert(Same:Yo outer=Yo q)by(pose proof(proj2 Slot)as So;pose proof(proj2 Bind)as Sq;change(Yl en tx 32=Word(Yo q))in Sq;congruence).
rewrite(Yba en hp top outer q(proj1 Ro)(proj1(proj1 Group q Iq))Same);exact Size. }
now rewrite Width.
Qed.
End QccN.
Module QccO.
Import QbUO QbUN Qct QccD QccE QccN QcZt Qzq QdZ Qaz Qcp Qad QkD Qdv QcG QaD.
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
Import Qjr QbZd QfZ QbaA QbZ QbaP Qh0 Qas QZ QT Qan QaF Qap QmG Qf8 QQ QtJ Qnz Qai Qaq QJ QbR Qec QcL3 QcKr Qfb Qsv QY QN SiteTracker QG Qad.
Import QaE Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YijX input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log buf msg fence first X target kb ws ev cm site args p ls rt v cell dir floor packet(stop:word 64)(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let s:=set_locals ls(dec_clock x)in reached QG.entry_call start Yz sys ->reached Yz sys(Yh guestFn_op_sstore)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->w2n kb+128<=w2n log ->mapped h ->YH ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->Yst ev cm kb ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->lreach(Yh guestFn_op_sstore)h site x ->YJ site(strlit "set_storage")args ->QJ.entry_call x(strlit "set_storage")args p ls rt ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YyG x bs pl rows n bo arr tx log builder msg fence first kb(h,target,((fun addr _=>w2n tx+72<=w2n addr):row_guard)) ->evaluate(p,s)=(Some(panSem.Return v),z) ->lower<=clock z ->Yjw x bs pl rows n bo arr tx log buf msg fence first ws kb X ->let G:=fun u=>YbK u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yav u in let R:=YfH dir(w2n arr+128)(w2n tx)X(F:=HostMemory.HostMemory)in(forall a len,YS bs pl rows n bo arr tx log builder fence first a len ->owns a len) ->YbW bs tx log bo arr floor ->Yg0 start Yz sys ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n(YE bs)+59<=w2n tx ->w2n msg+176<=w2n packet ->owns packet(w2n stop-w2n packet) -> (forall b len,X b len ->owns b len) ->G x ->R x -> (Yjw z bs pl rows n bo arr tx log buf msg fence first ws kb X/\G z/\R z) /\ (forall rec,Ya9 x ev rec ->Ya9 z ev rec).
Proof.
intros D start builder s Sys Path U Pair Work Room Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L Track Run Time Bundle G R Sub Bounds(out&InitOut&Root)Nib Sp Pl Gap Space Packet Incl Rx Reads.
enough(Post:G z/\ (forall rec,Ya9 x ev rec ->Ya9 z ev rec)).
{ split;[|exact(proj2 Post)].
refine(YijF input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log buf msg fence first X target kb ws ev cm site args p ls rt v cell dir floor packet stop owns D Sys Path U Pair Work Room Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L Track Run Time Bundle Sub Bounds Rx Reads(proj1 Post)). }
destruct Track as(Input&Mode0).
destruct(YRS h x ev cm target kb site args p ls rt Map Fr Ev Kb Fit Safe Ptr Cell At Here En)as(Body&Addr&Key);subst p.
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ At)Here En)as Visit.
pose proof(YyU x s bs pl rows n bo arr tx log buf msg fence first ws kb X B L(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Bundle)as Init.
pose proof Init as(_&_&_&_&_&_&_&_& (_& (_&_&_&_&_&Tables&_) &_) &_).
pose proof(Yek x s bs tx eq_refl(proj1 Input))as Ix.
pose proof(proj2(Yi1y x s bs tx msg fence first(h,target,((fun addr _=>w2n tx+72<=w2n addr):row_guard)) (Ya0 x s bs tx msg fence first eq_refl)Mode0))as Query.
change(Ycv bs target \/Yci s bs tx msg fence first target)in Query.
assert(ModeKey:(Yci s bs tx msg fence first target/\Yb0 s bs tx) \/ (account_key_phase true s tx target/\Yfv s bs target/\ (w2n target<=w2n log \/ (w2n Yy<=w2n target/\w2n target+20<=dimword 64)))).
{ destruct Query as[Sep|Created];[right|left;exact(conj Created Ix)].
assert(Mode:Qf8.Yet s bs tx target).
{ destruct Sep as[Early|High];[exact(transfer_low_key s bs pl rows n bo arr tx log builder msg fence first target Tables Ix Early)|now left]. }
destruct(Ygo s bs tx target Ix Mode)as(T&Bl).
refine(conj T(conj Bl _));destruct Sep;[left;lia|now right].
}
destruct Init as(RT&item&address&inner&_&_&_&_&Rows&Sep).
assert(Away:forall q,List.In q inner ->Yau X q).
{ intros q I b n0 d size O;exact(Sep q I b n0 d size(or_introl O)). }
enough(RowsPost:G z/\ (forall child rec,YH child ->Ya9 s child rec ->YHa s ->Ya9 z child rec)).
{ split;[exact(proj1 RowsPost)|].
intros rec Live.
exact(proj2 RowsPost ev rec Fr(YrO x s ev rec eq_refl Live) (YgHn x args ls rt(Ydb _ _ _ _(proj1 Map)At)En)). }
refine(YijG input ctxt s0 k lower s z bs pl rows n bo arr tx log buf msg fence first first address inner target kb v X sys cell dir floor packet stop owns D Sys(reached_trans _ _ _ _ _ _ Path Visit)U Pair Rows RT Away Room Low B L Addr Key ModeKey Run Time Query(ex_intro _ out(conj InitOut(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Path Visit))))Nib Sp Pl Bounds Gap Space _(Yvf bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x s eq_refl Rx) (Yo8 _ _ _ _ x s eq_refl Reads)_).
- intros b len[A|(-> & ->)];[exact(Sub b len A)|exact Packet].
- intros en fin M Ge Ce Re Ad K Ox Pos Tail.
exact(YijW en fin bs pl rows n bo arr tx log buf msg fence first first kb address inner target v X cell dir floor packet stop owns Sub Incl Bounds Ge Ce M Re B L Ad K Ox Pos Tail Away).
Qed.
End QccO.
Module QccP.
Import QbVJ QbVn QbVm Qct.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbf QMm QbVH QbVI Qh0 QT Qcu Qap Qcf QaV Qzp QpI QQ QbF Qac QdF Qaq QJ QN SiteTracker.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Theorem YijY {F}(h t:state 64 F)ev rec(P:state 64 F->Prop)r lower:mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev -> (forall x y,mapped x ->YlR x y ->P x ->P y) -> (forall site f args x body ls rt v z,List.In f YX3 ->lreach opcode h site x ->YJ site f args ->P x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->P z) -> (forall site f args x body ls rt v z,List.In f YX3 ->lreach opcode h site x ->YJ site f args ->P x ->Ya9 x ev rec ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Ya9 z ev rec) ->P h ->Ya9 h ev rec ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->P t/\Ya9 t ev rec.
Proof.
intros M Ev Fr Move Write Stack Init Entry Run Good Time.
assert(Active:forall q x,lreach opcode h q x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev)).
{ intros q x L;exact(eq_trans(proj2(Yo2 _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YBu L))Ev). }
refine(YEx opcode h(fun u=>P u/\Ya9 u ev rec)YFq YgJ9 M _ _ _ YgJA r t(conj Init Entry)Run _).
- intros x y Mx Eq D B(Px&Sx);split;[|exact(YiU x y ev rec Eq Sx)]. refine(Move x y Mx _ Px).
refine(conj(f_equal snd Eq)(conj D(conj B _)));intros;now rewrite(f_equal fst Eq:memory y=memory x).
- intros q Check x o z L(Px&Sx)Body Flow.
split;[|exact(YgJu h x z ev rec q o(proj1 M)(proj1 Sx)Fr Check L Body Flow Sx)].
exact(Move x z(path_mapped _ _ _ _ M(Y8 _ _ _ _ L)) (YgJB h x z ev q o(proj1 M)(Active q x L)Fr Check L Body Flow)Px).
- intros site f args Check Here x body ls rt o z L(Px&Sx)En Body Flow.
pose proof(Y8 _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold YgJ9 in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Read|Gas]|W].
+destruct En as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
pose proof(Yb3 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)as Eq.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split;[|exact(YiU x z ev rec Eq Sx)].
refine(Move x z Mx(conj(f_equal snd Eq)(conj D(conj B _)))Px);intros;now rewrite(f_equal fst Eq:memory z=memory x).
+split;[|exact(YgJt x z ev rec f args body ls rt o Mx Fr Sx Gas En Body Flow)].
exact(Move x z Mx(YU0 x z ev f args body ls rt o Mx Fr(Active site x L)Gas En Body Flow)Px).
+apply Ync in W.
pose proof((proj1(List.forallb_forall _ _))YgJC f W)as Quiet.
destruct(YcD _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v& ->).
pose proof(YeF _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya7 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
split;[|exact(Stack site f args x body ls rt v z W L Here Px Sx En Body ltac:(lia))].
exact(Write site f args x body ls rt v z W L Here Px En Body ltac:(lia)).
- destruct r;exact Good||contradiction.
Qed.
End QccP.
Module QccQ.
Import QbVJ QccP QbVo QMm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbVm QbVn QbIn QZ QT QwW Qaa Qap QgJ QaV QQ Qbe Qct Qaq QJ QN SiteTracker Qaz Qbz.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Theorem YijZ {F}(h t:state 64 F)ev rec r lower kb bs(P:state 64 F->Prop):mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev -> (forall x y,mapped x ->YlR x y ->P x ->P y) -> (forall site f args x body ls rt v z,List.In f YX3 ->lreach opcode h site x ->YJ site f args ->P x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->P z) ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->w2n(YE bs)+52<=scratchStart -> (forall q x,lreach opcode h q x ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs))) -> (forall site f args x body ls rt v z,List.In f YgJw ->lreach opcode h site x ->YJ site f args ->P x ->Ya9 x ev rec ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Ya9 z ev rec) ->P h ->Ya9 h ev rec ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->P t/\Ya9 t ev rec.
Proof.
intros M Ev Fr Move Step Key Fit Room Sk Write Pre Init Run Good Time.
refine(YijY h t ev rec P r lower M Ev Fr Move Step _ Pre Init Run Good Time).
intros site f args x body ls rt v z W L Here Ix Px En Body Bound.
assert(NoWrap:w2n(YE bs)+52<=dimword 64).
{ change(dimword 64)with 18446744073709551616;change scratchStart with 2952790016 in Room;lia. }
assert(Effect:globals z=globals x/\ (Yeh x z(w2n kb)32 \/Yeh x z(w2n(YE bs))52) \/Ya9 z ev rec).
{ destruct W as[<-|[<-|I]].
- destruct(Yxe guestFn_op_sstore h x z site args body ls rt _ kb(or_intror(or_introl eq_refl))(proj1 M)Key Fit L Here En Body Logic.I)as(G&Frame).
exact(or_introl(conj G(or_introl Frame))).
- pose proof(Ydb _ _ _ _(proj1 M)L)as C.
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En YJU)as ->.
destruct(YLe(set_locals ls(dec_clock x))z v(YE bs)C(Sk site x L)NoWrap Body)as(G&_&_&_&Frame&_).
exact(or_introl(conj G(or_intror Frame))).
- right;exact(Write site f args x body ls rt v z I L Here Ix Px En Body Bound). }
destruct Effect as[[G Effect]|Done];[|exact Done].
refine(YgJs x z ev rec G _ Px);intros j J.
destruct Fr as(Lo&Hi&_);change scratchEnd with 2965299200 in Hi.
assert(Off:w2n(ev+n2w j)%w=w2n ev+j).
{ apply Yq;change(dimword 64)with 18446744073709551616;cbn[List.In]in J;lia. }
unfold Yl;destruct Effect as[KB|SK].
- apply KB;right;lia.
- apply SK;right;lia.
Qed.
End QccQ.
Module QccR.
Import QccQ QbVo Qct Qac QaD QcZu.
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
Import QbhV QbO9 QyT Qbhh QbUv QbUy QbVJ QbUz QbO5 QEU Qas QT Qcu Qap QaE QaV Qzp QQ Qba Qaq QJ Qfb Qsv QN SiteTracker Qaz Qbz Qad.
Import QcUu.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Import QtD Qlj QcZv QcZt QcXJ QkD Qas QcG Qcp Qdv Qb3 Qae Qad Qab.
Import QcZp Qb4w QAq QMm.
Theorem Yija(h t:state 64 HostMemory.HostMemory)ev bs pl rows n bo arr tx log buf msg fence first kb ws lower r cell dir floor packet stop(owns sel:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in let G:=fun u=>YbK u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yav u in let Read:=YfH dir(w2n arr+128)(w2n tx)sel(F:=HostMemory.HostMemory)in let I:=fun x=>Yjw x bs pl rows n bo arr tx log buf msg fence first ws kb sel/\G x/\Read x in(forall p len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop p len ->owns p len) ->w2n msg+176<=w2n packet ->YbW bs tx log bo arr floor ->w2n(YE bs)+64<=w2n arr+128 ->mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->w2n kb+32<=w2n ws ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx -> (forall site x,lreach opcode h site x ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs))) -> (forall site f args x body ls rt v z, (f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage") ->lreach opcode h site x ->YJ site f args ->I x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->I z) ->I h ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->I t/\ (forall rec,Ya9 h ev rec ->w2n kb+32<=scratchStart ->w2n(YE bs)+52<=scratchStart -> (forall site f args x body ls rt v z,List.In f YgJw ->lreach opcode h site x ->YJ site f args ->I x ->Ya9 x ev rec ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Ya9 z ev rec) ->Ya9 t ev rec).
Proof.
intros builder G Read I Sub Room Bounds AreaBound M Ev Fr Kb K88 KB Floor Order Before Gap After All Writers Init Run Good Time.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
assert(Older:forall x y:state 64 HostMemory.HostMemory,mapped x ->memaddrs y=memaddrs x ->be y=be x -> (forall k,List.In k Yjt ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) -> (forall p,w2n p+8<=scratchStart ->memory y p=memory x p) ->G x ->G y/\(Read x ->Read y)).
{ intros x y Mx D B Keys W Rx.
pose proof(proj1(proj1 Rx))as(hp&os&fs&wm&Ptr&_&Max&BL&TL&MF&Fst&Limit&_).
change(w2n hp<=scratchStart)in Max.
split;[exact(Yi1D bs pl rows n bo arr tx log buf cell dir floor msg fence first packet _ owns x y hp Mx Owned Room D B Ptr Keys(fun a Bound=>W a(N.le_trans _ _ _ Bound Max))Rx)|].
intro C;refine(YPz dir tx(w2n arr+128)sel x y Mx C _ D B _ _ _).
- intros p H;exists p;split;[unfold Yn;rewrite Keys by(cbn;tauto);exact H|lia].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros p len O _ End q(_&Eq);apply W;lia. }
assert(Move:forall x y,mapped x ->YlR x y ->I x ->I y).
{ intros x y Mx Op(Pre&Rx&C).
pose proof Op as(Gl&D&B&W).
destruct(Older x y Mx D B ltac:(intros;now rewrite Gl)W Rx)as(Ry&Cy).
exact(conj(YyU x y bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After Op Pre)(conj Ry(Cy C))). }
enough(Step:forall site f args x body ls rt v z,List.In f YX3 ->lreach opcode h site x ->YJ site f args ->I x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->I z).
{ split;[exact(YgJD h t ev I r lower M Ev Fr Move Step Init Run Good Time)|].
intros rec Stack Fit RoomSk Keep.
exact(proj2(YijZ h t ev rec r lower kb bs I M Ev Fr Move Step Kb Fit RoomSk All Keep Init Stack Run Good Time)). }
- intros site f args x body ls rt v z In At Here Pre En Body End.
cbn[YX3 List.map List.In]in In.
assert(Split:prefix_call f=true \/f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage").
{ destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[left;reflexivity|left;reflexivity| | | | ];right;auto. }
destruct Split as[Allowed|Other].
2:{ exact(Writers site f args x body ls rt v z Other At Here Pre En Body End). }
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Mx.
pose proof Pre as(Bundle&Rx&ReadX).
destruct Bundle as(RT&item&address&inner& (Place&Prefix) &Loc&High&Clear&Rows&Sep).
pose proof Rows as(_& (_&_&_&_&_&RM&_) &_).
pose proof RM as(hp&old&fresh&warm&Ptr&_&Lim&BT&TF&FM&MF&FH&_).
pose proof(Yk9 x ws bs item(proj1 Prefix)Place)as(_&Bound).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n hp<=scratchStart)in Lim;lia).
pose proof(eq_trans(proj2(Yo2 _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YBu At))Ev)as Ex.
destruct(YHi h x z ev kb bs site f args body ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)At Here Allowed En Body Ex(All site x At))as(Gl&Eff).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
destruct Eff as[S|W].
{ refine(Move x z Mx _ Pre).
refine(conj Gl(conj D(conj B _))). intros a EndA;apply S;intro Bad;pose proof(Yul ev a Fr Bad);change(w2n a+8<=w2n Yy)in EndA;lia. }
split.
2:{ assert(Rz:Read z).
{ refine(YPz dir tx(w2n arr+128)sel x z Mx ReadX _ D B _ _ _).
- intros h0 H;exists h0;split;[unfold Yn;now rewrite Gl|lia].
- now rewrite Gl.
- now rewrite Gl.
- intros p len O Lo _ y(Ly&_);pose proof Bounds as(_&JBound&ArrBound&_);destruct W as[W|W];apply W;right;lia. }
split;[|exact Rz].
destruct W as[Words|Block].
2:{ exact(Yifn x z bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet _ Mx Gl D B Block(fun p len O=>Sub p len(or_introl O))AreaBound Bounds Rx). }
pose proof Bounds as(_&JBound&ArrBound&TxBound&FloorBound).
assert(SafePrefix:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;left;right;right;right;right;right;auto).
pose proof(proj1(proj1 Rx))as(hp0&os&fs&warm0&H&Al&Max&BL&TL&MF0&Fst&Limit&_).
split.
*refine(Yerm x z bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) (w2n bs) (path_mapped _ _ _ _ M(Y8 _ _ _ _ At)) (proj1 Rx)SafePrefix(N.le_refl _)ltac:(lia)ltac:(lia)_ D B _).
-- intros;now rewrite Gl.
-- intros;apply Words;right;lia.
*assert(show_fence:w2n fence<=w2n hp0)by lia. refine(YN7 x z bs tx msg fence first hp0 hp0 owns hp0 0(w2n bs) (proj1(proj1 Rx))H _(N.le_refl _) (or_introl(show_fence)) (or_intror eq_refl)_ _ D B(N.le_refl _) (or_intror SafePrefix)_(proj2 Rx)).
-- unfold Yn;now rewrite Gl.
-- now rewrite Gl.
-- now rewrite Gl.
-- intros;apply Words;right;lia.
}
destruct(YgmY x z bs pl rows n bo arr tx log builder msg fence first ws item kb K88 KB Order Prefix Gl D B(or_intror W))as(_&_&_&_&Post).
split.
*refine(YKm x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 KB Order Gl D B _ sel RT).
intros a _ Away Safe;destruct W as[Early|Block];[exact(Early a Away)|exact(Block a Safe)].
*exists item,address,inner;refine(conj(conj _ Post)(conj Loc(conj High(conj Clear(conj _ Sep))))).
-- apply(Yhg x z ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Place).
intros u L H;destruct W as[Early|Block];[apply Early;right|apply Block;left];destruct Order;lia.
-- destruct W as[Early|Block].
++exact(Y5j x z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner kb K88 ltac:(lia)Before After Gl D B Early Rows).
++exact(YD2 x z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner(proj1 Order)Gap After Gl D B Block Rows).
Qed.
End QccR.
Module QccS.
Import Qas.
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
Import QaD QbIl QT Qx5 FirstDirectRows QwW Qap QgJ QsI QdJ QQ Qba Qhl Qbe Qac Qaq QJ Qab QkM QN Qat SiteTracker Qaz Qbz QaT.
Import QC5.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import QcZs QkD QcZt QcZu QcG Qcp Qdv Qlj QeK Qab.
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
Import Qju Qas QT Qx5 QwW Qap QgJ QaE QdJ QQ Qba Qac Qaq QJ QcKD Qfb QN SiteTracker Qaz Qbz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Import QcUz.
Theorem Yijb(h x z:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first ev kb a b ws cache(sel owns:word 64->N->Prop)site args body ls rt v cell dir floor packet(stop:word 64):let builder:=BuilderKeyBuffer buf in mapped h ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->Yaj bs tx -> (forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->YbV h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->lreach opcode h site x ->YJ site(strlit "warm_storage_key")args ->Yjw x bs pl rows n bo arr tx log buf msg fence first ws kb sel ->QJ.entry_call x(strlit "warm_storage_key")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->let G:=fun u=>YbK u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yav u in let Read:=YfH dir(w2n arr+128)(w2n tx)sel(F:=HostMemory.HostMemory)in(forall p len,YS bs pl rows n bo arr tx log builder fence first p len ->owns p len) -> (forall p len,sel p len ->owns p len) ->w2n(YE bs)+64<=w2n arr+128 ->YbW bs tx log bo arr floor ->G x ->Read x ->Yjw z bs pl rows n bo arr tx log buf msg fence first ws kb sel/\G z/\Read z.
Proof.
intros builder M Links Ev Fr Kb Low Fit Order All Cache Before Gap After Lex Here Pre En Run G Read Sub Incl Early Bounds Rx ReadX.
split;[exact(proj1(YiU5 h x z bs pl rows n bo arr tx log buf msg fence first ev kb a b ws cache sel site args body ls rt v M Links Ev Fr Kb Low Fit Order All Cache Before Gap After Lex Here Pre En Run))|].
destruct(proj1(Yhze h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache M Links Ev Fr Kb Low Fit Order All Cache)x site args Lex Here)as(Name&Prefix&c&d&_& (fl&Car) &L).
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ Lex))as Mx.
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yxg)as ->.
set(e:=set_locals ls(dec_clock x))in*.
pose proof(Yvf bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x e eq_refl Rx)as Rc.
destruct(Yifs e z bs pl rows n bo arr tx log buf msg fence first ev fl c d v cell dir floor packet _ owns sel ltac:(lia)Mx Fr Name(All site x Lex) (Yi5 x e fl ev c d eq_refl Car)L Order(YeA e bs tx msg fence first _ owns(proj1(proj1 Rc))Sub)Run Sub Early Bounds Incl(conj(proj1 Rc)(conj(proj2 Rc)(Yo8 _ _ _ _ x e eq_refl ReadX))))as(R&LinksZ&ReadZ).
exact(conj(conj R LinksZ)ReadZ).
Qed.
End QccS.
Module QccT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qdc QJ QN Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import list.
Import QbFk Qju Q1K QcKL QcKN QaF Qai QG QbR Qat Qba Qbz Qaz QQ Qah Qac QY SiteTracker QaJ.
Import ListNotations.
Import QcKO QaD QbhV QbZ Qau QaR Qas.
Import lemmas.
Theorem history_current_word input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first v ws item kb X base len watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys Ygf c ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yz,sys))) ->Ya1 start ws ->w2n ws<=w2n base ->Yau(Yi05 base len)item ->YbV c ws item kb bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->216<=w2n bs ->Y7 c bs tx msg fence first X ->X base len ->w2n(YE bs)+64<=w2n base ->YD base len watch ->evaluate(Ygf,c)=(Some(panSem.Return v),t) ->memory t watch=memory c watch.
Proof.
intros D start Sys At U P Cut Work Low Sep Cache Sk Order Floor RT Own High Cell Run.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys At))as M.
pose proof Cache as(_&_&_&hp&o&f&w&R&_).
assert(RM:Yak c bs pl rows n bo arr tx log builder msg fence first)by(exists hp,o,f,w;exact R).
refine(storage_read_word c t bs pl rows n bo arr tx log builder msg fence first watch v M RM Sk Order ltac:(unfold YD in Cell;lia)_ _ Run).
- intros x Rx G Dm B W.
pose proof(YKm c x(n2w 88)bs pl rows n bo arr tx log builder msg fence first RM(N.le_refl 88)Floor Order G Dm B(fun p _ _ H=>W p H)X RT)as RTx.
set(base_regions:=YS bs pl rows n bo arr tx log builder fence first).
exists(fun p n=>base_regions p n \/X p n),base,len.
split;[exact(Yi6 x bs tx msg fence first base_regions X Rx RTx)|].
split;[left;left;left;left;auto|exact(conj(or_intror Own)Cell)].
- destruct RT as(top&_&_&_&Ptr&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
destruct(Bounds base len Own)as(_&Size&End).
refine(current_world_word input ctxt s0 k lower sys c bs pl rows n bo arr tx log builder msg fence first ws item kb base len watch D Sys At U P Cut Work Low Sep Cache Sk Order Cell Size _).
intros h H;unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-;exact End.
Qed.
End QccT.
Module QccU.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Q1K QcD Qb9z Qb9l QbU0 Qci Qag QO1 Qaw Qb9a QaF Qah QhB QeR QQ Qac Qai Q6S Qaq QJ QbR QcL0 Qcw QY Qbh QN Qau Qat QG Qae Qan QcL1.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import QeB Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaD QT QiN QeR QQ Qac Qab QJ QaJ QN Qau Qae.
Open Scope N_scope.
Import Qbh Qa9 QaT.
Import QcXL QkD QcSS QazI QcG Qcp QbOs QcXM Qlp.
Theorem Yijc input ctxt s0 fuel sys s t lower ws item bs pl rows n bo arr tx log buf msg fence first ret cell dir floor packet bytes(owns sel:word 64->N->Prop)hp old fresh warm:let builder:=BuilderKeyBuffer buf in let G:=fun u=>YbK u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes/\Yav u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in reached QG.entry_call start Yz sys ->reached Yz sys Ycy s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->w2n ws<=w2n bs ->Yay s ws item ->YgH8 s ws ->YIA s bs tx msg fence first hp old fresh warm owns -> (forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->Yau(read_segments bs tx msg((old++fresh)++warm))item ->YfH dir(w2n arr+128) (w2n tx)sel s ->Yga sel s ->(forall b len,sel b len ->24<=len) ->w2n bs<=w2n arr+128 ->G s ->evaluate(Ycy,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t.
Proof.
intros builder G D start Sys At U P Work WS Live Reader Lay Sub Away Read ClearCache Sizes Early((_&Cat) &Links)Run Time.
pose proof Live as(h&Ptr&_&_&Min&WC).
set(tables:=(old++fresh)++warm)in*.
pose proof Lay as(H&Align&Limit&BT&TF&FM&MF&FH&Bs&Ts&_&_&_&Gr&_).
assert(Group:Ydn s hp(YS bs pl rows n bo arr tx log builder fence first)tables).
{ split;[|exact(proj2 Gr)].
intros r I;destruct(proj1 Gr r I)as(R&Sep);split;[exact R|].
intros b len x size O Seg;exact(Sep b len x size(Sub b len O)Seg). }
destruct Read as(h0&parts&records&zones&ix&H0&Frozen&Areas).
unfold Yn in H0,H;rewrite H in H0;injection H0 as<-.
set(X:=fun b len=>read_segments bs tx msg tables b len \/ (YeW s hp dir parts records zones b len \/YV ix b len)).
assert(Clear:Yau X item).
{ intros b len x size[R|R]Seg;[exact(Away b len x size R Seg)|].
exact(ClearCache ws item Live b len(proj1(Areas b len R))x size Seg). }
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof Work as(Sponge&_&_&nib&K&Space).
pose proof(Y22 input ctxt s0 fuel sys Ycy s D Sys At)as Eq.
assert(Nib:FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib))by exact(eq_trans Eq K).
assert(Fit:forall b len,X b len ->w2n bs<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[[(-> & ->)|[(-> & ->)|[(-> & ->)|(r&I&Sg)]]]|Selected];try solve[lia].
2:{ destruct(Areas b len Selected)as(Pick&Lo&Hi);specialize(Sizes b len Pick);lia. }
pose proof(Yf32 s bs pl rows n bo arr tx log builder fence first hp tables r b len Group I Sg)as Start.
destruct(proj1 Group r I)as((Base&_&Stride&Ready) &_).
pose proof(YcE s hp _ _ _ _ Ready Base Stride b len Sg);lia. }
assert(Width:forall b len,X b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len I;specialize(Fit b len I);change(w2n YG)with 2701132496 in Sponge;lia. }
destruct(Yi2b input ctxt s0 fuel sys s t lower hp ws item X ret D Sys At U P Work H WC Reader Clear Width Run Time)as(stop&next&Top&Ready&AwayPost&Keep).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(proj1 Ms)as Code.
assert(LowHp:sourceBase<=w2n hp)by lia.
assert(Range:YgZ s)by(exists hp;split;[exact H|exact(conj LowHp(conj Limit Align))]).
destruct(YxZ QG.entry_call start 0(proj1 M)Base(Yxd start M Base)(Ycy,s)Root eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Al).
unfold Yn in Top;rewrite Top in Ptr;injection Ptr as<-.
assert(Names:forall k,List.In k Yf3y ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name In;pose proof(ProofBatch0080.Qb9z.storage_witness_frame_keys)as All;apply List.forallb_forall with(x:=name)in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed&AtKey);exact(Yao _ _ Closed(Ycy,s)(proj1 Ms)AtKey _ _ Run). }
destruct(Yie Ycy s t(w2n hp)ret Code eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(q&Q&Span).
unfold Yn in Q;rewrite Top in Q;injection Q as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Frame:forall b len a,X b len ->YD b len a ->memory t a=memory s a).
{ intros b len a I Cell;specialize(Fit b len I).
refine(Keep b len a I Cell _ _);unfold YD in Cell;[lia|].
intros ptr Val;rewrite Nib in Val;injection Val as<-;lia. }
assert(Cells:forall a,Yi1 bs tx msg tables a ->memory t a=memory s a).
{ intros a[C|[C|[C|(r&b&len&I&Sg&C)]]].
+apply(Frame bs 80 a);[left;left;auto|exact C].
+apply(Frame tx 72 a);[left;right;left;auto|exact C].
+apply(Frame msg 176 a);[left;right;right;left;auto|exact C].
+apply(Frame b len a);[left;do 3 right;exists r;auto|exact C]. }
assert(Cold:forall a,Yi1 bs tx msg(old++fresh)a ->memory t a=memory s a).
{ intros a C;apply Cells.
destruct C as[B|[T|[MsgCell|(i&b&n0&I&Seg&Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists i,b,n0;split;[apply in_or_app;now left|auto]. }
assert(BG:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(apply Names;unfold Yf3y;cbn;tauto).
assert(TG:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(apply Names;unfold Yf3y;cbn;tauto).
split.
- split.
+refine(YiZd s bs tx msg fence first hp old fresh warm owns Lay t stop Top Al Span BG TG Dom Byte _).
exact Cells.
+refine(YiZc s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp stop old fresh warm(w2n tx)parts records zones ix Ms Cat Lay Cold Top(proj1 Span) (Names _ _) (Names _ _)Dom Byte Frozen _).
*unfold Yf3y;cbn;tauto.
*unfold Yf3y;cbn;tauto.
*intros b len Pick a C;exact(Frame b len a(or_intror Pick)C).
- exact(YiMz s t bs tx msg fence first hp stop old fresh warm owns Lay Cold Top(proj1 Span) (eq_trans BG Bs)(eq_trans TG Ts)Dom Byte Links).
Qed.
End QccU.
Module QccV.
Import List.
Import Qb3.
Import ListNotations.
Import QJ Qab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QhA Qbm QT QU Qb4X QcK QQ Qek Qb9P QN QaT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import Parameters.
Import QaD QbNf QbNg Qb9N Qas QZ Qca1 QcG Qat Qae Qa0 QcU Qcp Qfu QZn.
Import Qrz Q8D QcZt.
Theorem Yijd {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop key result(owns:word 64->N->Prop):let G:=fun u=>YbK u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yav u in(forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->mapped s ->Yhw s bs key ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return result),t) ->G s ->G t.
Proof.
intros G Sub M Ready K Run Init.
pose proof(proj1(proj1 Init))as Tables.
pose proof Tables as(hp&os&fs&warm&H&A&Lim&_&_&_&_&_&Bsg&_).
destruct(YgmL s bs key hp H A Ready)as(tab&Slot&Target).
destruct(Yp7 s t bs tab result(proj1 M)Bsg Slot Run)as(en&fin&ret&addr&Entry&Exit&Input&T&Key&V&Body).
unfold Ya in K,Input;rewrite K in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(SlotE:Yl en bs 72=Word tab)by(change(Yl(Yj en)bs 72=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h&r&P&Rq&Row&Q);exists h,r;split.
- change(Yn(Yj en)h);now rewrite Entry.
- exact(conj Rq(conj(YiZ s en h r Entry Row)Q)). }
destruct(Yvf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns s en Entry Init)as(Live&Links).
apply(Yvf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns fin t Exit).
split.
- exact(proj1(Yig4 en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop tab key(n2w 1)ret owns Sub Me Live(or_introl SlotE) (Yfw2 en owns tab key TargetE)T Key V Body)).
- assert(B:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(T0:owns tx 72)by(apply Sub;left;left;right;auto).
exact(Yf2W en fin bs tx msg fence first owns true YaL tab key(n2w 1)ret(proj1 Live)B T0 Links(fun _=>eq_refl)ltac:(apply in_or_app;right;left;reflexivity)SlotE Me T Key V(or_introl TargetE)Body).
Qed.
End QccV.
Module QccW.
Import QcXJ QkD Qb5 Qa4 Qij QyT Qhe QeK QaT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QeO QaD Qio Q9L Qju Qhe QyT Q8D QbFk QbFi QT QEW QU Qbg Qeu FirstDirectRows QwW QgJ QQ Qba Qbe Qab QcLB QN Qau SiteTracker Qaz Qbz QIJ QbAX Qae QaA.
Import QkM.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQ Qab QN QT QJ Qr5 Qaz Qef Qba.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qas QaD QaJ QhA Qau Qat Qa0 Qae QZ Qa9 QaT QU Qb3 QbE QaQ.
Import lemmas.
Import Qb7j Qio Qas QeO.
Import alignment.
Import QcZp QcaD QcZt Qdv QcG Qcp.
Section Lookup.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:YbW bs tx log bo arr floor.
Theorem Yije(c t:state 64 F)addr v:mapped c ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->w2n(YE bs)+64<=w2n arr+128 ->G c ->evaluate(Ygf,c)=(Some(panSem.Return v),t) ->exists mid last,lreach Ygf c YDz mid/\ evaluate(YDz,mid)=(Some(panSem.Return v),last) /\Yj t=Yj last/\ Ya mid(strlit "addr")addr/\G mid/\(Yhw c bs addr ->Yhw mid bs addr) /\ (forall w item kb sel,88<=w2n w ->YbV c w item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Ycm c w bs ->YfH dir(w2n arr+128) (w2n tx)sel c -> (forall b len,sel b len ->owns b len) ->YbV mid w item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ Ycm mid w bs/\YfH dir(w2n arr+128) (w2n tx)sel mid).
Proof.
intros M Addr Sk Order Early Inv Run.
assert(Sub:forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len)by(intros;apply Cover;now left).
pose proof(proj1 M)as C.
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
- destruct(YbP _ _ x1 mid None Mark Logic.I)as(vs&p2&ls2&rt2&v2&u2&_&_&_&_& ->).
change(Ya x1(strlit "addr")addr);apply Yat;[discriminate|exact Addr].
- pose proof(Yifn c x1 bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes M G1 D1 B1(fun ptr W=>U1 ptr W)Sub Early Bounds Inv)as Iu.
assert(Mu:mapped x1)by exact(YI _ _ _ _ Run1 M).
assert(K:Ya x1(strlit "k")(YE bs))by apply YaS.
destruct(proj1(proj1 Iu))as(h&os&fs&warm&_&_&_&_&_&_&_&_&_&Ts&_&Rows&_).
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybv x1 tx _ _ spec Rows Member)as(xs&q&ys&Eq&Slot&Width&Str).
destruct(Ymj x1 mid 24 "k" tx(Yo q) (YE bs) (proj1 Mu)Ts Slot K Mark)as(en&fin&r&Tab&Key&Val&Entry&Ev&Exit).
pose proof(Yvf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns x1 en Entry Iu)as Ie.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mu).
assert(Bound:Yl en tx(record_offset spec)=Word(Yo q)).
{ change(Yl(Yj en)tx 24=Word(Yo q));rewrite Entry;exact(proj2 Slot). }
pose proof(Yift bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover Room en Ie)as Query.
destruct(YigO en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop(Yo q) (YE bs) (n2w 1)r owns spec Cover Me(proj1 Ie)(proj2 Ie)Member ltac:(cbn;tauto)Bound Query Tab Key Val Ev)as(Done&_).
pose proof(Yvf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns fin mid Exit Done)as EndReg.
split;[exact EndReg|].
set(builder:=BuilderKeyBuffer buf).
assert(Rc0:Yak c bs pl rows n bo arr tx log builder msg fence first)by exact(YeA c bs tx msg fence first _ owns(proj1(proj1 Inv))Sub).
pose proof(YgW c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YIL c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(YgW z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl)as Rx.
split.
{ intro Original.
pose proof(YgmP c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1(Yiy c c1 bs addr eq_refl Original))as Kz.
exact(YgmR x1 mid bs pl rows n bo arr tx log builder msg fence first addr(YE bs)Rx(Yiy z1 x1 bs addr eq_refl Kz)Mu K Mark). }
intros w item kb sel Low Cache Placed Read Inc.
pose proof(proj1 Iu)as(Tables&_).
pose proof Tables as(hp&os0&fs0&wa0&H&Al&Lim&_&_&_&_&_&Bsg&Tsg&_).
destruct(proj2 Iu bs tx Bsg Tsg)as(_&Fields&_).
destruct(Yi35 x1 mid bs tx msg fence first owns ltac:(apply Sub;left;left;left;auto)ltac:(apply Sub;left;right;auto)ltac:(apply Sub;right;auto)Mu Tables ltac:(apply Sub;left;apply active_key_region) (Fields(Build_record_table 24 52 56 32)ltac:(cbn;tauto))Order K Mark)as(_&Hold&Preserve).
split;[exact(Preserve w item kb pl rows n bo arr log builder(Y68 c x1 w item kb bs pl rows n bo arr tx log builder msg fence first Cache Order G1 D1 B1 U1))|].
split.
+refine(Yhg c mid w bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed _).
intros a LowA HighA;transitivity(memory x1 a).
*apply(Hold(n2w 88)(w2n bs+80-88));[apply Sub;left;left;do 5 right;auto|].
unfold YD;change(w2n(n2w 88:word 64))with 88;lia.
*apply U1;left;destruct Order;lia.
+destruct(Yf73(Yep 24 "k")x1 mid hp None ltac:(vm_compute;reflexivity)Mu H Al Lim Mark Logic.I)as(top&Ptr&_&Grow&_).
destruct(evaluate_invariants _ _ _ _ Mark)as(Dom&_&Byte&_).
assert(Gx:globals x1=globals c)by exact G1.
refine(YPz dir tx(w2n arr+128)sel c mid M Read _(eq_trans Dom D1) (eq_trans Byte B1)_ _ _).
*intros h1 E;unfold Yn in E,H;rewrite Gx,E in H;injection H as<-;exists top;auto.
*transitivity(FLOOKUP(globals x1)(strlit "bal_accounts"));[|now rewrite Gx].
exact(YbU _ _(@Yoh F(strlit "bal_accounts")) (Yep 24 "k")ltac:(vm_compute;reflexivity)x1 mid _(proj1 Mu)Mark).
*transitivity(FLOOKUP(globals x1)(Yag false));[|now rewrite Gx].
exact(YbU _ _(@Yoh F(Yag false)) (Yep 24 "k")ltac:(vm_compute;reflexivity)x1 mid _(proj1 Mu)Mark).
*intros b0 len O Lo _ a Cell;rewrite(Hold b0 len a(Inc b0 len O)Cell).
apply U1;right;unfold YD in Cell;lia.
Qed.
End Lookup.
End QccW.
Module QccX.
Import Qb3.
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
Import QD4 Qju Qhe QbTc Q8D Qbhk Qbhf QbFk QbOS QT QU QaF Qah QQ Qba Qac Qai Q6S Qaf QJ QaU QbR Qab Qd3 QcKx QcKy QN Qau Qat QG Qae QkM QaD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Q1K QaF Qah QQ Qba Qac Qai Q6S QJ QbR QN Qau Qat QG Qae Qd3 Qe5.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qb5 Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaD QT QU QiN QQ Qac Qab QJ QN Qau Qae.
Open Scope N_scope.
Import Qa9 QaT.
Import QkD QcG Qcp QbOs Qlp QccU QccV QcXJ QcZt QqA Qa4 Qij QbAX Qas.
Theorem Yijf body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws item v cell dir floor packet stop(owns sel:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in let G:=fun u=>YbK u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yav u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in(body=Yh guestFn_get_storage_original \/body=YDz) ->reached QG.entry_call start Yz sys ->reached Yz sys body c ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->w2n ws<=w2n bs ->YbV c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ycm c ws bs ->YuW bs tx msg item ->Yaj bs tx ->Yhw c bs addr ->Ya c(strlit "addr")addr -> (forall b len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) ->YfH dir(w2n arr+128) (w2n tx)sel c ->Yga sel c -> (forall b len,sel b len ->owns b len) ->w2n bs<=w2n arr+128 ->G c ->evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(Yz,sys))) ->G t.
Proof.
intros builder G D start Choice Sys At U P Work WS Cache Placed Loc Order Key Addr Sub Cover Clear Incl Early Init Run Cut.
assert(Frame:forall u z,Yj z=Yj u ->G u ->G z)by(intros u z;apply(Yvf bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns)).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
assert(PathCases:Yj t=Yj c \/exists en fin before last rv,reached Yz sys(Yh guestFn_record_pre_state_read)en/\Yj en=Yj c/\Ya en(strlit "addr")addr/\ evaluate(Yh guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\ Yj before=Yj fin/\Ya before(strlit "addr")addr/\ reached Yz sys Ycy before/\evaluate(Ycy,before)=(Some(panSem.Return v),last) /\Yj t=Yj last).
{ destruct Choice as[->| ->].
- exact(Y3O _ sys c t addr v At(YN _ _(proj1 Ms)_ _ At)Addr Run).
- exact(YfyQ _ sys c t addr v At(YN _ _(proj1 Ms)_ _ At)Addr Run). }
destruct PathCases as[E|(mark&marked&before&done_&val&AtMark&Entry&A&Write&Next&_&Path&Read&Exit)].
- exact(Frame c t E Init).
- pose proof(path_mapped _ _ _ _ Ms AtMark)as Mm.
pose proof(Yiy c mark bs addr Entry Key)as Rk.
pose proof(Y6l mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr val(YcV c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)Rk Mm A Write)as Ck.
pose proof(YcV marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
destruct(Yi2T c mark marked before ws item kb bs pl rows n bo arr tx log builder msg fence first addr val Cache Placed Mm Entry A Write Next Cb)as(lo&hi&Minimum&Bound&Forest).
assert(Time:lower<=clock done_).
{ pose proof(YaP _ _ _ _ Path)as Time;rewrite Read in Time;exact(N.le_trans _ _ _ Cut Time). }
assert(Clock:lower<=clock before)by exact(N.le_trans _ _ _ Time(evaluate_clock _ _ _ _ Read)).
pose proof(Yi2V input ctxt s0 k sys before lower ws lo hi D Sys Path U P Work Clock Minimum Bound Forest)as Ready.
pose proof(Frame c mark Entry Init)as Rm.
pose proof(Frame marked before Next(Yijd mark marked bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr val owns Sub Mm Rk A Write Rm))as Rb.
assert(Cov:YfH dir(w2n arr+128)(w2n tx)sel marked).
{ pose proof(proj1(proj1 Rm))as(hp&os&fs&wa&H&Al&Lim&_).
destruct(Yf73(Yh guestFn_record_pre_state_read)mark marked hp(Some(panSem.Return val))ltac:(vm_compute;reflexivity)Mm H Al Lim Write Logic.I)as(top&Ptr&_&Grow&_).
destruct(evaluate_invariants _ _ _ _ Write)as(Dom&_&Byte&_).
refine(YPz dir tx(w2n arr+128)sel mark marked Mm(Yo8 _ _ _ _ c mark Entry Cover)_ Dom Byte _ _ _).
- intros h E;unfold Yn in E,H;rewrite H in E;injection E as<-;exists top;auto.
- exact(YbU _ _(@Yoh HostMemory.HostMemory(strlit "bal_accounts")) (Yh guestFn_record_pre_state_read)ltac:(vm_compute;reflexivity)mark marked _(proj1 Mm)Write).
- exact(YbU _ _(@Yoh HostMemory.HostMemory(Yag false)) (Yh guestFn_record_pre_state_read)ltac:(vm_compute;reflexivity)mark marked _(proj1 Mm)Write).
- intros b len O _ _ a Cell.
exact(proj2(Ygmk mark marked bs tx msg fence first addr val owns Mm Rk A Write(proj1(proj1 Rm))ltac:(apply Sub;left;left;left;left;auto)ltac:(apply Sub;left;left;right;auto)ltac:(apply Sub;left;right;auto))b len a(Incl b len O)Cell). }
pose proof(proj1 Cache)as Live.
destruct Cb as(Lb&_&_&hq&old2&fresh2&warm2& (_&_&_&_&_&_&_&_&_&_&Bl2&Tr2&Wa2&G2&_) &Sep).
pose proof(proj1(proj1 Rb))as(hp&old&fresh&warm&Lay).
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&BlT&TrT&WaT&GT&_&Bounds).
assert(Eo:old2=old).
{ apply(Yif before hq hp bs _ _ _ Bl2 BlT);intros q Iq; [exact(proj1(proj1 G2 q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl Iq))))))|exact(proj1(proj1 GT q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl Iq))))))]. }
assert(Ef:fresh2=fresh).
{ apply(Yif before hq hp tx _ _ _ Tr2 TrT);intros q Iq; [exact(proj1(proj1 G2 q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror Iq))))))|exact(proj1(proj1 GT q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror Iq))))))]. }
assert(Ew:warm2=warm).
{ apply(Yif before hq hp msg _ _ _ Wa2 WaT);intros q Iq; [exact(proj1(proj1 G2 q(in_or_app _ _ _(or_intror Iq))))|exact(proj1(proj1 GT q(in_or_app _ _ _(or_intror Iq))))]. }
subst old2 fresh2 warm2.
apply(Frame done_ t Exit).
refine(Yijc input ctxt s0 k sys before done_ lower ws item bs pl rows n bo arr tx log buf msg fence first v cell dir floor packet _ owns sel hp old fresh warm D Sys Path U P Work WS Lb Ready Lay(fun b len O=>Sub b len(or_introl O))_(Yo8 _ _ _ _ marked before Next Cov)_(fun b len O=>proj1(proj2(Bounds b len(Incl b len O))))Early Rb Read Time).
+intros b len d size I Seg.
destruct I as[(-> & ->)|[(-> & ->)|[(-> & ->)|(r&In&Part)]]].
*destruct(proj1(Loc d size Seg));destruct Order;unfold YU;lia.
*exact(proj1(proj2(Loc d size Seg))).
*exact(proj2(proj2(Loc d size Seg))).
*destruct(Sep r In d size b len(or_intror Seg)Part);[right|left];assumption.
+intros w q L;destruct(live_cache_unique before ws item w q Lb L)as(-> & ->);exact(Clear ws item Live).
Qed.
End QccX.
Module QccY.
Import Qb3.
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
Import Qju Qhe Q8D QbFk QT QU QaF Qah QQ Qba Qac Qai QJ QbR Qab Qd3 QN Qat QG QaD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Q1K QaF Qah QQ Qba Qac Qai QJ QbR QY QN Qat QG Qaz Qd3 Qe5.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaD QT QU QiN QQ Qac Qab QJ QN.
Open Scope N_scope.
Import Qa9 QaT.
Import QkD QcG Qcp QbOs Qlp QcZt Qas.
Import QccW QccX Qdv SiteTracker Qbz.
Theorem Yijg input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws item v cell dir floor packet stop(owns sel:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in let G:=fun u=>YbK u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yav u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->w2n(YE bs)+64<=w2n arr+128 ->YbW bs tx log bo arr floor ->w2n msg+176<=w2n packet ->88<=w2n ws ->reached QG.entry_call start Yz sys ->reached Yz sys Ygf c ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->w2n ws<=w2n bs ->YbV c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ycm c ws bs ->YuW bs tx msg item ->Yaj bs tx ->Yhw c bs addr ->Ya c(strlit "addr")addr -> (forall b len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) ->YfH dir(w2n arr+128) (w2n tx)sel c ->Yga sel c -> (forall b len,sel b len ->owns b len) ->G c ->evaluate(Ygf,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(Yz,sys))) ->G t.
Proof.
intros builder G D start Sk Early Bounds Room Low Sys At U P Work WS Cache Placed Loc Order Key Addr Sub Cover Clear Incl Init Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Sys)At)as Mc.
destruct(Yije bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns Sub Room Bounds c t addr v Mc Addr Sk Order Early Init Run)as(mid&last&Path&Tail&Exit&Name&I&Keep&Carry).
destruct(Carry ws item kb sel Low Cache Placed Cover Incl)as(Cm&Pm&Rm).
apply(Yvf bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns last t Exit).
refine(Yijf YDz input ctxt s0 k lower sys mid last bs pl rows n bo arr tx log buf msg fence first kb addr ws item v cell dir floor packet stop owns sel D(or_intror eq_refl)Sys(reached_trans _ _ _ _ _ _ At(Y8 _ _ _ _ Path))U P Work WS Cm Pm Loc Order(Keep Key)Name Sub Rm _ Incl ltac:(destruct Order;lia)I Tail Cut).
intros w q L;destruct(live_cache_unique mid ws item w q(proj1 Cm)L)as(-> & ->).
exact(Clear ws item(proj1 Cache)).
Qed.
End QccY.
Module QccZ.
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
Import Q8D QbFk QqS QEU Qas QT QU QaF QaE Qba Qai QJ QbR Q8r Qfb QN Qau Qat QG Qaz Qbz QcV9 QccT QcKP QcKN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem history_store_read body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws v X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys body c ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yaj bs tx ->Yhw c bs addr ->Ya c(strlit "addr")addr ->88<=w2n kb ->w2n kb+128<=w2n bs -> (body=Yh guestFn_get_storage_original \/ (body=Ygf/\w2n(YE bs)+64<=w2n log/\YgC c tx/\ FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)))) ->evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(Yz,sys))) ->Yjw c bs pl rows n bo arr tx log buf msg fence first ws kb X ->Yjw t bs pl rows n bo arr tx log buf msg fence first ws kb X/\Yq8 c t/\ forall base len watch,X base len ->w2n(YE bs)+64<=w2n base ->YD base len watch ->memory t watch=memory c watch.
Proof.
intros D start Sys At U P Work B L Order Key Addr K88 KB Choice Run Cut Init.
destruct(YiUJ body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws v X D Sys At U P Work B L Order Key Addr K88 KB Choice Run Cut Init)as(Next&Move).
split;[exact Next|split;[exact Move|]].
intros base len watch Own High Cell.
destruct Init as(RT&item&address&inner& (Place&Cache) &_&_&Clear&_).
pose proof(Yk9 c ws bs item(proj1 Cache)Place)as(_&Bound).
assert(Low:w2n ws<=w2n base)by(destruct Order;lia).
assert(Sep:Yau(Yi05 base len)item).
{ intros u m d size(-> & ->);exact(Clear base len Own d size). }
destruct Choice as[->|(-> &_&_&Sk)].
- exact(original_packet_word input ctxt s0 k lower sys c t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first addr v ws item kb X base len watch D Sys At U P Cut Work Low Sep Cache RT Own Cell Key Addr Run).
- exact(history_current_word input ctxt s0 k lower sys c t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first v ws item kb X base len watch D Sys At U P Cut Work Low Sep Cache Sk Order ltac:(lia)RT Own High Cell Run).
Qed.
End QccZ.
Module Qcca.
Import Qag Qev.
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
Import Q8D QbFk QqS Qas QT QU QaF QaE Qba Qai QJ QbR Q8r Qfb QN Qau Qat QG Qaz Qbz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb3.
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
Import Q8D QbFk QT QU QaF Qah QaE QQ Qba Qac Qai QJ QbR Qab Qcw QN Qau Qat QG Qae QkM QaD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Q1K Qag QaF Qah QQ Qba Qac Qai QJ QbR Qcw QN Qau Qat QG Qaz Qae Qe5 QaE.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Qb5 Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaD QT QU QaE QiN QQ Qac Qab QJ QN Qau Qae.
Open Scope N_scope.
Import Qa9 QaT.
Import QkD QcG Qcp QbOs Qlp QcXJ QcZt Qas.
Import QccW QccX Qdv SiteTracker Qbz.
Import QccY QccZ.
Theorem Yijh body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws v cell dir floor packet stop(owns sel:word 64->N->Prop):let G:=fun u=>YbK u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yav u in let R:=YfH dir(w2n arr+128)(w2n tx)sel(F:=HostMemory.HostMemory)in(forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) -> (forall b len,sel b len ->owns b len) ->w2n msg+176<=w2n packet ->YbW bs tx log bo arr floor ->w2n(YE bs)+64<=w2n log ->88<=w2n ws ->w2n ws<=w2n bs ->G c ->R c ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys body c ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yaj bs tx ->Yhw c bs addr ->Ya c(strlit "addr")addr ->88<=w2n kb ->w2n kb+128<=w2n bs -> (body=Yh guestFn_get_storage_original \/ (body=Ygf/\w2n(YE bs)+64<=w2n log/\YgC c tx/\ FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)))) ->evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(Yz,sys))) ->Yjw c bs pl rows n bo arr tx log buf msg fence first ws kb sel ->Yjw t bs pl rows n bo arr tx log buf msg fence first ws kb sel/\Yq8 c t/\ G t/\R t/\ forall base len watch,sel base len ->w2n(YE bs)+64<=w2n base ->YD base len watch ->memory t watch=memory c watch.
Proof.
intros G R Sub Incl Room Bounds Buffer Low WS Reg Reads D start Sys At U P Work B L Order Key Addr K88 KB Choice Run Cut Init.
pose proof Bounds as(_&JB&BA&_).
assert(Early:w2n(YE bs)+64<=w2n arr+128)by lia.
destruct(history_store_read body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws v sel D Sys At U P Work B L Order Key Addr K88 KB Choice Run Cut Init)as(Next&Move&Hold).
refine(conj Next(conj Move(conj _(conj _ Hold)))).
- destruct Init as(_&item&address&inner& (Place&Cache) &Loc&_&Clear&_).
assert(Safe:Yga sel c).
{ intros w q Lq;destruct(live_cache_unique c ws item w q(proj1 Cache)Lq)as(-> & ->);exact Clear. }
destruct Choice as[->|(-> &_&_&Sk)].
+exact(Yijf _ input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws item v cell dir floor packet stop owns sel D(or_introl eq_refl)Sys At U P Work WS Cache Place Loc Order Key Addr Sub Reads Safe Incl ltac:(lia)Reg Run Cut).
+exact(Yijg input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws item v cell dir floor packet stop owns sel D Sk Early Bounds Room Low Sys At U P Work WS Cache Place Loc Order Key Addr Sub Reads Safe Incl Reg Run Cut).
- assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Sys)At)as Mc.
pose proof(proj1(proj1 Reg))as(hp&os&fs&wm&Ptr&_&Max&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YPz dir tx(w2n arr+128)sel c t Mc Reads _ Dom Byte _ _ _).
+intros h H;unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
destruct(Yie body c t(w2n hp)v(proj1 Mc)ltac:(destruct Choice as[->|(-> &_)];reflexivity)ltac:(destruct Choice as[->|(-> &_)];reflexivity)ltac:(destruct Choice as[->|(-> &_)];reflexivity) (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Run)as(q&Q&Span).
exists q;exact(conj Q(proj1 Span)).
+refine(Yao(strlit "bal_accounts")Yht _(body,c)(proj1 Mc)_ _ _ Run);destruct Choice as[->|(-> &_)];vm_compute;reflexivity.
+refine(Yao(Yag false)Yht _(body,c)(proj1 Mc)_ _ _ Run);destruct Choice as[->|(-> &_)];vm_compute;reflexivity.
+intros b len O Lo _ a Cell;exact(Hold b len a O ltac:(lia)Cell).
Qed.
End Qcca.
Module Qccb.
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
Import QcD Qju Qe5 QEU Qas QDW Qvo QWi Qn9 QfJ Qux QaR Qau Qat Qfb Qlp.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yiji(s:S)bs pl rows n bo arr tx log buf msg fence first frames ws item kb(sel:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in Yf9 bs pl rows n bo arr tx log buf msg fence first s frames ->Y7 s bs tx msg fence first sel ->Yga sel s ->(forall b len,sel b len ->(w2n b+len<=w2n tx \/ (w2n fence<=w2n b/\w2n b+len<=w2n first))) ->w2n bs<=w2n log ->YbV s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yjw s bs pl rows n bo arr tx log buf msg fence first ws kb sel.
Proof.
intros builder((w0&i0&Gaps&Place&Cache&Tables) &Loc&High&address&lo&prior&Low&R&Fl&Apart)Own Clean Ends Before Prefix.
pose proof(proj1 Prefix)as CC.
destruct(live_cache_unique s ws item w0 i0 CC Cache)as(-> & ->).
destruct(Y7F s bs pl rows n bo arr tx log buf address msg fence first lo prior R Fl)as(inner&Prev&Reg).
pose proof Prev as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_&Ext&_) &_).
set(X:=fun b len=>sel b len \/YoH ws item b len).
assert(Clear:forall q,List.In q inner ->Yau X q).
{ intros q I.
pose proof(proj1(YE6 s bs pl rows n bo arr tx log builder msg fence first inner q Ext I hp old fresh warm Lay))as Rq.
intros b len d size Watch Seg.
destruct Watch as[W|Curr].
{ destruct(Ends b len W)as[Old|[From To]].
2:{ pose proof(proj2(YE6 s bs pl rows n bo arr tx log builder msg fence first inner q Ext I hp old fresh warm Lay)fence(w2n first-w2n fence)d size(or_introl(or_intror(conj eq_refl eq_refl)))Seg)as Sep.
unfold YU in*;lia. }
left;pose proof(Fl _(Reg q I))as Min.
pose proof(proj1(YKA s hp q d size Rq Seg));lia. }
destruct(N.lt_ge_cases lo(w2n b+len))as[Large|Small].
- apply(Apart hp q(proj1 Lay)Rq(Reg q I)b len d size);[|exact Seg].
destruct Curr as[(-> & ->)|S].
+pose proof(Yk9 s ws bs item Cache Place);lia.
+right;split;[exact Large|exists ws,item;auto].
- left;pose proof(Fl _(Reg q I))as Min.
pose proof(proj1(YKA s hp q d size Rq Seg));lia. }
assert(Base:YbN s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner).
{ destruct Prev as(pr&Data&Floor).
exists pr;split;[exact Data|intros p RegP;exact(N.le_trans _ _ _ Low(Floor p RegP))]. }
split;[exact Own|].
exists item,address,inner.
exact(conj(conj Place Prefix)(conj Gaps(conj(Loc ws item Cache)(conj(Clean ws item Cache)(conj Base Clear))))).
Qed.
Theorem Yijj(s:S)bs pl rows n bo arr tx log buf msg fence first frames ws item kb(sel:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in Yf9 bs pl rows n bo arr tx log buf msg fence first s frames ->Y7 s bs tx msg fence first sel ->Yga sel s ->(forall b len,sel b len ->w2n b+len<=w2n tx) ->w2n bs<=w2n log ->YbV s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yjw s bs pl rows n bo arr tx log buf msg fence first ws kb sel.
Proof.
intros builder Storage Own Clean Ends.
exact(Yiji s bs pl rows n bo arr tx log buf msg fence first frames ws item kb sel Storage Own Clean(fun b len W=>or_introl(Ends b len W))).
Qed.
End Qccb.
Module Qccc.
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
Import QaD Qio QbhV QbZ QbIl QbIr QbIm QbIn QbOC QEo QjU Qb2 QZ QT QEW Qx5 Qeu FirstDirectRows QwW QFl Qap QbOQ QgJ QaV QsI QJy Qj7 Qs4 QcJy QdJ QQ Qba Qhl Qbe Qf2 Qax Q8c Qx7 Qac QaC QdF Qaq QJ Qab QcK1 Qbv QkM QaJ Qnc QaR QN Qau Qat SiteTracker QMy Qaz Qbz QIJ QaT Qae QaA Qad.
Import QC5.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
  Definition history_buffer_reservations {F}(x y:state 64 F)bs tx msg fence first(sel:word 64->N->Prop):Prop:=forall X,Y7 x bs tx msg fence first X ->Y7 y bs tx msg fence first X/\ forall b len a,X b len ->sel b len ->w2n(YE bs)+64<=w2n b ->YD b len a ->memory y a=memory x a.
Lemma history_buffer_reservations_frame {F}(x y:state 64 F)bs tx msg fence first sel:Yj y=Yj x ->history_buffer_reservations x y bs tx msg fence first sel.
Proof.
intros E X R;split;[exact(Ya0 x y bs tx msg fence first E X R)|].
intros;now rewrite(f_equal(@memory _ _)E:memory y=memory x).
Qed.
Lemma history_buffer_reservations_trans {F}(x y z:state 64 F)bs tx msg fence first sel:history_buffer_reservations x y bs tx msg fence first sel ->history_buffer_reservations y z bs tx msg fence first sel ->history_buffer_reservations x z bs tx msg fence first sel.
Proof.
intros A B X Rx;destruct(A X Rx)as(Ry&I);destruct(B X Ry)as(Rz&J).
split;[exact Rz|intros b len a O S L C;exact(eq_trans(J b len a O S L C)(I b len a O S L C))].
Qed.
Lemma history_buffer_reservations_low {F}(x y:state 64 F)bs tx msg fence first sel:Ycb x y bs tx msg fence first -> (forall a,w2n(YE bs)+64<=w2n a ->w2n a+8<=w2n Yy ->memory y a=memory x a) ->history_buffer_reservations x y bs tx msg fence first sel.
Proof.
intros R K X Rx;split;[exact(R X Rx)|].
destruct Rx as(h&_&_&_&_&_&Lim&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
intros b len a O S L(Lo&Hi);destruct(Fit b len O)as(_&_&Bound);apply K;lia.
Qed.
  Lemma history_warm_storage {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev fl a b v:216<=w2n bs ->mapped c ->YH ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->YfF c fl ev a b ->Ybi c ev msg ->Yaj bs tx ->Yak c bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yh guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->history_buffer_reservations c t bs tx msg fence first(fun _ _=>True).
Proof.
intros Floor M Fr Ev Sk Car Links Order Rx Run.
pose proof(proj1 M)as C.
pose proof Car as(_&_&_&Wb0&_).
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
change(Yl e msg 160=Word(Yo b))in Field.
assert(InB:List.In b((old++fresh)++warm))by(apply in_or_app;right;rewrite Warm;right;now left).
pose proof(proj2(proj1 Gr b InB))as Apart.
assert(Reg:YS bs pl rows n bo arr tx log builder fence first(YE bs)64)by(left;apply active_key_region).
assert(Q:Yfx6 b hp(YE bs)).
{ right;refine(Yecq hp b _ 8 _ _ _ _).
- apply aligned_align.
- rewrite Wb0;lia.
- exact(proj2(proj2(Bounds _ _ Reg))).
- intros p len x size(-> & ->)Seg;exact(Apart _ _ x size Reg Seg). }
pose proof Layout as(_&_&_&_&TF&FM&_).
pose proof(proj2 Order)as BT.
rewrite<-Tb in T.
assert(Final:Yj(YcX c u1(strlit "k"))=Yj u2).
{ change(Yj u1=Yj u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _<-;reflexivity. }
assert(Pre:Ycb c e bs tx msg fence first).
{ refine(YKm c e(n2w 88)bs pl rows n bo arr tx log builder msg fence first Rx(N.le_refl 88)_ Order G1 D1 B1(fun ptr _ _ W=>U1 ptr W)).
change(w2n(n2w 88:word 64))with 88;lia. }
refine(history_buffer_reservations_trans c e _ bs tx msg fence first(fun _ _=>True) (history_buffer_reservations_low c e _ _ _ _ _ _ Pre _)_).
{ intros ptr LoP _;apply U1;right;lia. }
refine(history_buffer_reservations_trans e u2 _ bs tx msg fence first(fun _ _=>True)_(history_buffer_reservations_frame u2 _ bs tx msg fence first(fun _ _=>True)Final)).
intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(Ow:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yi6 e bs tx msg fence first base X Re RX)as Tables.
assert(BsR:Ow bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:Ow tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:Ow fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(Yfx7 e u2 bs tx msg fence first b hp _ _ v2 Ow BsR TxR MsgR Me Tables(or_intror Field)Tb2 Hp Q T K V Run2)as(Post&Keep&_).
split;[exact(Yen u2 bs tx msg fence first Ow X(fun ptr len I=>or_intror I)Post)|].
intros ptr size loc Hit _ _ Cell;exact(Keep ptr size loc(or_intror Hit)Cell).
Qed.
Theorem history_load_writer {F} sel(h x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b site f args body ls rt r:let Pass:=fun s t=>history_buffer_reservations s t bs tx msg fence first sel in mapped h ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs -> (forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yaj bs tx ->Yhyk f=true ->lreach(Yh guestFn_op_sload)h site x ->YJ site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->qbb h ev rec x ->Pass h x -> (f=strlit "get_storage" ->forall v,r=Some(panSem.Return v) ->Pass x z) ->Pass x z.
Proof.
intros Pass M Links Ev Fr Kb K88 KB All Order Allow At Here En Body Flow Bank P Get.
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Mx.
pose proof(proj1 Mx)as C.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
assert(RM:Yak x bs pl rows n bo arr tx log builder msg fence first)by exact(proj1(P _(proj1 Links))).
pose proof RM as(hp&old&fresh&warm&Ptr&_&Lim&BT&TF&FM&MF&FH&_).
pose proof Order as(Lo&Hi).
pose proof(All _ _(Y8 _ _ _ _ At))as Sx.
assert(Buf:globals z=globals x -> (Yeh x z(w2n kb)32 \/Yeh x z(w2n(YE bs))52) ->Pass x z).
{ intros G W;refine(history_buffer_reservations_low x z _ _ _ _ _ _(YKm x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 KB Order G D B _)_).
- intros p End A H;destruct W as[Key|Block];auto.
- intros p High End;destruct W as[Key|Block];[apply Key|apply Block];right;lia. }
unfold Yhyk in Allow;apply orb_true_iff in Allow as[Key|Other].
- apply bool_decide_spec in Key;subst f.
destruct(Yxe guestFn_op_sload h x z site args body ls rt r kb ltac:(unfold YFa;cbn[List.In];tauto)(proj1 M)Kb ltac:(change(w2n hp<=scratchStart)in Lim;lia)At Here En Body Flow)as(G&W).
exact(Buf G(or_introl W)).
- apply bool_decide_spec in Other.
assert(Quiet:YeU f=true)by(destruct Other as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v& ->).
destruct Other as[->|[->| ->]].
+pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En YJU)as ->.
destruct(YLe(set_locals ls(dec_clock x))z v(YE bs)C Sx ltac:(pose proof(w2n_lt tx);lia)Body)as(G&_&_&_&W&_).
exact(Buf G(or_intror W)).
+pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En Yxg)as ->.
pose proof(YUr h bs pl rows n bo arr tx log builder msg fence first ev kb a b Links K88 KB)as Cold.
destruct(Y8S h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 Links)Ev Fr(proj2(proj2 Links))Kb K88 KB(All _ _(reached_root _ _))Order Cold x site _ args At Here(or_introl eq_refl))as((_&_&_&L) &_&Ready).
destruct(Ready eq_refl)as(fl&a' &b' &Car&_).
set(c:=set_locals ls(dec_clock x)).
refine(history_buffer_reservations_trans x c z bs tx msg fence first _(history_buffer_reservations_frame x c _ _ _ _ _ _ eq_refl)_).
pose proof(history_warm_storage c z bs pl rows n bo arr tx log builder msg fence first ev fl a' b' v ltac:(lia)Mx Fr(proj1(proj1(proj1(proj1 Bank))))Sx(Yi5 x c fl ev a' b' eq_refl Car)L Order(YgW x c _ _ _ _ _ _ _ _ _ _ _ _ RM eq_refl eq_refl eq_refl eq_refl)Body)as AllWords.
intros X Init;destruct(AllWords X Init)as(Post&Keep);split;[exact Post|].
intros ptr len addr Owned _;exact(Keep ptr len addr Owned Logic.I).
+exact(Get eq_refl v eq_refl).
Qed.
Definition history_load_words {F}(x z:state 64 F)bs tx msg fence first(sel:word 64->N->Prop):=forall X,Y7 x bs tx msg fence first X ->forall b len addr,X b len ->sel b len ->w2n(YE bs)+64<=w2n b ->YD b len addr ->memory z addr=memory x addr.
Theorem history_load_body {F} sel(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o:let Pass:=fun s t=>history_buffer_reservations s t bs tx msg fence first sel in mapped h ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs -> (forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yaj bs tx ->YQT h rec bs pl rows n bo arr tx log builder msg fence first ev -> (forall x z site args body ls rt v,lreach(Yh guestFn_op_sload)h site x ->YJ site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->qbb h ev rec x ->Pass h x ->history_load_words x z bs tx msg fence first sel) ->qbb h ev rec h ->evaluate(Yh guestFn_op_sload,h)=(o,t) ->Yah o ->qbb h ev rec t/\history_load_words h t bs tx msg fence first sel.
Proof.
intros Pass M Links Ev Fr Gap Kb Lo Hi All Order Frames Get Q Run Good.
  set(Done:=history_load_words h t bs tx msg fence first sel).
set(I:=fun x=>Pass h x \/Done).
assert(End:qbb h ev rec t/\I t).
2:{ destruct End as(Stack&End);split;[exact Stack|]. destruct End as[PassT|Result];[intros X R;exact(proj2(PassT X R))|exact Result]. }
refine(Yhyp I h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o M Links Ev Fr Gap Kb Lo Hi All Order Frames _ _ _(or_introl(history_buffer_reservations_frame h h _ _ _ _ _ _ eq_refl))Q Run Good).
- intros x z E D B[Prior|Result];[left|now right].
refine(history_buffer_reservations_trans h x z _ _ _ _ _ _ Prior(history_buffer_reservations_low x z _ _ _ _ _ _ _ _)).
+intros owns R;refine(Yji x z _ _ _ _ _ owns R D B _ _).
*intros k _;now rewrite(f_equal snd E:globals z=globals x).
*intros addr _;now rewrite(f_equal fst E:memory z=memory x).
+intros addr _ _;now rewrite(f_equal fst E:memory z=memory x).
- intros site f args Stack Here x body ls rt r z At(Bank&Prior)En Body Flow.
split;[exact(YX5 _ h h ev rec site f args M Fr Gap Stack Here x body ls rt r z At Bank En Body Flow)|].
destruct Prior as[Prior|Result];[left|now right].
destruct(YDF _ h x ev rec M Fr site f args Stack Here x body ls rt r z At(conj(proj1(proj1(proj1 Bank)))(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(_&Keys&LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
refine(history_buffer_reservations_trans h x z _ _ _ _ _ _ Prior(history_buffer_reservations_low x z _ _ _ _ _ _ _(fun u _ H=>LowW u H))).
intros X Tx.
pose proof Tx as(hp&_&_&_&Hp&A&Lim&_).
refine(YuI x z bs tx msg fence first X hp hp Tx _).
constructor;[exact Hp|unfold Yn;rewrite Keys by(cbn;tauto);exact Hp|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros addr End;apply LowW;exact(N.le_trans _ _ _ End Lim).
- intros x z(site&f&args&body&ls&rt&r&Writer&At&Here&En&Body&Flow)Bank[Prior|Result]Keys Words;[|now right].
destruct(bool_decide(f=strlit "get_storage"))eqn:Test.
{ apply bool_decide_spec in Test;subst f;right.
pose proof(Ydb _ _ _ _(proj1 M)At)as C.
assert(Quiet:YeU(strlit "get_storage")=true)by(vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v& ->).
pose proof(YDV h x z ev rec Fr Gap Keys Words(proj1 Bank)(proj2 Bank))as Bz.
pose proof(Yhyu h t x z ev rec site args body ls rt o v M Fr(proj1(proj1(proj1 Bz)))Run Good At Here En Body)as Last.
intros X R base len addr Own Sel Floor Cell.
destruct(Prior X R)as(Rx&Eq).
rewrite Last.
- rewrite(Get x z site args body ls rt v At Here En Body Bank Prior X Rx base len addr Own Sel Floor Cell).
exact(Eq base len addr Own Sel Floor Cell).
- destruct R as(top&_&_&_&_&_&Bound&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof(proj2(proj2(Bounds base len Own)))as Fit;change(w2n top<=scratchStart)in Bound.
unfold YD in Cell;lia. }
left;refine(history_buffer_reservations_trans h x z _ _ _ _ _ _ Prior(history_load_writer sel h x z bs pl rows n bo arr tx log builder msg fence first ev rec kb a b site f args body ls rt r M Links Ev Fr Kb Lo Hi All Order Writer At Here En Body Flow Bank Prior _)).
intros ->;discriminate Test.
Qed.
End Qccc.
Module Qccd.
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
Import Qju Qas QT Qx5 QwW Qap QgJ QaE QdJ QQ Qba Qac Qaq QJ QcKD Qfb Qsv QN SiteTracker Qaz Qbz.
Import Qccc Qau Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Theorem history_warm_site(h x z:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first ev kb a b ws cache X site args body ls rt v:let builder:=BuilderKeyBuffer buf in mapped h ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->Yaj bs tx -> (forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->YbV h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->lreach opcode h site x ->YJ site(strlit "warm_storage_key")args ->Yjw x bs pl rows n bo arr tx log buf msg fence first ws kb X ->QJ.entry_call x(strlit "warm_storage_key")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->forall base len watch,X base len ->w2n log+YP<=w2n base ->YD base len watch ->memory z watch=memory x watch.
Proof.
intros builder M Links Ev Fr Kb Low Fit Order All Cache Before Gap After Lex Here Pre En Run.
destruct(proj1(Yhze h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache M Links Ev Fr Kb Low Fit Order All Cache)x site args Lex Here)as(Name&Prefix&c&d&_& (fl&Car) &L).
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ Lex))as Mx.
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yxg)as ->.
set(e:=set_locals ls(dec_clock x))in*.
pose proof(YyU x e bs pl rows n bo arr tx log buf msg fence first ws kb X Before After(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Pre)as Init.
destruct Init as(RT&_&_&_&_&_&_&_& (_& (_&_&_&_&_&RM&_) &_) &_).
pose proof(history_warm_storage e z bs pl rows n bo arr tx log builder msg fence first ev fl c d v ltac:(lia)Mx Fr Name(All site x Lex) (Yi5 x e fl ev c d eq_refl Car)L Order RM Run X RT)as Pass.
intros base len watch Own High Cell.
exact(proj2 Pass base len watch Own I ltac:(lia)Cell).
Qed.
End Qccd.
Module Qcce.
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
Import QbhV QbO9 QyT Qbhh QbUv QbUy QbVJ QbUz QbO5 QEU Qas QT Qcu Qap QaE QaV Qzp QQ Qba Qaq QJ Qfb Qsv QN SiteTracker Qaz Qbz Qad.
Import QcUu.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Theorem history_store_flow(h t:state 64 HostMemory.HostMemory)ev bs pl rows n bo arr tx log buf msg fence first kb ws X lower r watch:let I:=fun x=>Yjw x bs pl rows n bo arr tx log buf msg fence first ws kb X/\memory x watch=memory h watch in w2n watch+8<=scratchStart ->w2n log<=w2n watch ->mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->w2n kb+32<=w2n ws ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx -> (forall site x,lreach opcode h site x ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs))) -> (forall site f args x body ls rt v z, (f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage") ->lreach opcode h site x ->YJ site f args ->I x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->I z) ->I h ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->I t.
Proof.
intros I Below Upper M Ev Fr Kb K88 KB Floor Order Before Gap After All Writers Init Run Good Time.
refine(YgJD h t ev I r lower M Ev Fr _ _ Init Run Good Time).
- intros x y _ Op(Pre&Same).
split;[exact(YyU x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Op Pre)|].
exact(eq_trans(proj2(proj2(proj2 Op))watch Below)Same).
- intros site f args x body ls rt v z In At Here Pre En Body End.
cbn[YX3 List.map List.In]in In.
assert(Split:prefix_call f=true \/f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage").
{ destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[left;reflexivity|left;reflexivity| | | | ];right;auto. }
destruct Split as[Allowed|Other].
2:{ exact(Writers site f args x body ls rt v z Other At Here Pre En Body End). }
destruct Pre as(Pre&Motion).
destruct Pre as(RT&item&address&inner& (Place&Prefix) &Loc&High&Clear&Rows&Sep).
set(builder:=BuilderKeyBuffer buf).
pose proof Rows as(_& (_&_&_&_&_&RM&_) &_).
pose proof RM as(hp&old&fresh&warm&Ptr&_&Lim&BT&TF&FM&MF&FH&_).
pose proof(Yk9 x ws bs item(proj1 Prefix)Place)as(_&Bound).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n hp<=scratchStart)in Lim;lia).
pose proof(eq_trans(proj2(Yo2 _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YBu At))Ev)as Ex.
destruct(YHi h x z ev kb bs site f args body ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)At Here Allowed En Body Ex(All site x At))as(G&Eff).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split.
2:{ transitivity(memory x watch);[|exact Motion].
destruct Eff as[S|[Early|Block]].
- apply S;intro Bad;pose proof(Yul ev watch Fr Bad);change(w2n watch+8<=w2n Yy)in Below;lia.
- apply Early;right;lia.
- apply Block;right;lia. }
destruct Eff as[S|W].
+refine(YyU x z bs pl rows n bo arr tx log buf msg fence first ws kb X Before After(conj G(conj D(conj B _))) (conj RT _)).
*intros a EndA;apply S;intro Bad;pose proof(Yul ev a Fr Bad);change(w2n a+8<=w2n Yy)in EndA;lia.
*exists item,address,inner;exact(conj(conj Place Prefix)(conj Loc(conj High(conj Clear(conj Rows Sep))))).
+destruct(YgmY x z bs pl rows n bo arr tx log builder msg fence first ws item kb K88 KB Order Prefix G D B(or_intror W))as(_&_&_&_&Post).
split.
*refine(YKm x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 KB Order G D B _ X RT).
intros a _ Away Safe;destruct W as[Early|Block];[exact(Early a Away)|exact(Block a Safe)].
*exists item,address,inner;refine(conj(conj _ Post)(conj Loc(conj High(conj Clear(conj _ Sep))))).
-- apply(Yhg x z ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Place).
intros u L H;destruct W as[Early|Block];[apply Early;right|apply Block;left];destruct Order;lia.
-- destruct W as[Early|Block].
++exact(Y5j x z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner kb K88 ltac:(lia)Before After G D B Early Rows).
++exact(YD2 x z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner(proj1 Order)Gap After G D B Block Rows).
Qed.
End Qcce.
Module Qccf.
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
Import QbNd QFa Qas QT QU QaF Qap QaE QaV QcKR QQ Qbc Qay Qct QJ Qab Qaj Qfb QtD Qgz QN QJ8 Qao QcUu.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yijk(s t:S)ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X watch:let builder:=BuilderKeyBuffer buf in let I:=fun x=>Yjw x bs pl rows n bo arr tx log buf msg fence first ws kb X/\memory x watch=memory s watch in w2n watch+8<=scratchStart ->eval s Yar=Some(ValWord(n2w 85)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) -> (forall h y r,reached Yz s(Yh guestFn_op_sstore)h ->Yj h=Yj s ->evaluate(Yh guestFn_op_sstore,h)=(r,y) ->Yah r -> (forall ret,r=Some(panSem.Return ret) ->Yj t=Yj y) ->I y/\Ya9 y ev rec) ->evaluate(Yz,s)=(None,t) ->memory t watch=memory s watch.
Proof.
intros builder I Below Fetch M Fe Gap Low Before After Ws Body Call.
set(en_d:=Ya2 s(n2w 85)).
pose proof(Yjn Yz s s t _(proj1 M)(reached_root _ _)Fetch Call)as Dispatch.
destruct(Yaz YA Yz s)as(k&W).
destruct(YhL s t _ k(proj1 M)Fetch Call W)as(z&j&J&Result).
assert(Good:exists r,evaluate(dispatcher,en_d)=(r,z) /\Yah r).
{ destruct Result as[(rv&Run&_)|(exn&h&Run&_)];[eexists;exact(conj Run Logic.I)|eexists;exact(conj Run eq_refl)]. }
destruct Good as(r&Run&Ok).
assert(Found:exists y,Yj z=Yj y/\I y/\Ya9 y ev rec).
{ assert(Hop:Ya en_d(strlit "op")(n2w 85)).
{ unfold Ya,en_d,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YBO Yz s en_d z 85 _ _ ret sstore_route sstore_fn(proj1 M)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exists y;split;[exact Fin|].
refine(Body h y _ Visit Eq Eval Logic.I _).
intros _ _;destruct Result as[(rv&R& -> &_)|(exn&hd&R&_)].
+exact Fin.
+fold en_d in R;rewrite Run in R;discriminate R.
- change(tag=strlit "EvmErr")in Ok;subst tag.
destruct(YBN Yz s en_d z 85 _ _ exn sstore_route sstore_fn(proj1 M)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exists y;exact(conj Fin(Body h y _ Visit Eq Eval eq_refl(fun ret E=>ltac:(discriminate E)))). }
destruct Found as(y&SF& ((RT&item&address&inner& (Place&Prefix) &Loc&High&Clear&Rows&Sep) &Same) &Stack).
set(Q:=fun x:S=>memaddrs x=memaddrs y/\be x=be y/\ (forall name,List.In name Yjt ->FLOOKUP(globals x)name=FLOOKUP(globals y)name) /\ (forall a,w2n a+8<=scratchStart ->memory x a=memory y a)).
assert(Keep:forall u v,YW3 u v ->(forall a,w2n a+8<=scratchStart ->memory v a=memory u a) ->Q u ->Q v).
{ intros u v Frame Write(Dom&Byte&Keys&Words).
assert(Data:memaddrs v=memaddrs u/\be v=be u/\ (forall name,List.In name Yjt ->FLOOKUP(globals v)name=FLOOKUP(globals u)name)).
{ destruct Frame as[E|(_&D&B&K&_)];[|exact(conj D(conj B K))].
split;[exact(f_equal(@memaddrs 64 _)E)|split;[exact(f_equal(@be 64 _)E)|]].
intros;now rewrite(f_equal(@globals 64 _)E:globals v=globals u). }
destruct Data as(D&B&K).
split;[now rewrite D|split;[now rewrite B|split]].
- intros name A;now rewrite K,Keys by exact A.
- intros a H;now rewrite Write,Words by exact H. }
destruct(Yfvq bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner Before After Q Keep s t _ ev rec Fetch M Fe Low Gap ltac:(intros z' r' Eval _;change(evaluate(dispatcher,en_d)=(r',z'))in Eval;rewrite Run in Eval;injection Eval as<- <-;split;[exact(Yc2 y z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner Before After SF Rows)|];split;[refine(Keep y z(or_introl SF)_ _);[intros;now rewrite(f_equal(@memory 64 _)SF:memory z=memory y)|unfold Q;repeat split;intros;reflexivity]|exact(YiU y z ev rec(f_equal(@Yx _)SF)Stack)])Call)as(Next& (Dm&Byte&Keys&Words) &_).
now rewrite(Words watch Below).
Qed.
End Qccf.
Module Qccg.
Import QpF QcbO Qcbl Qcbm Qcbn Qft Qcbo QiM QcZw Qq7 Qqi Qb4 Qcc4 QhO Qdl QI8 Qas QhH QdM QaF QbJ QbD Qah QaE Qpf QQ Qbu Qac Qai QJ Qd3 Qlp Qcc5 Qcc6 Qcbp Qk4 QIa QfJ Qux Qfb Qey QN QG Qaw QcKD QbVo Qzq QdZ QaV QccR QccS QcZt QkD Qlj QcG QaD Qdv Qb3 QeK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import QaD Qdl QeK Qas QT QhH QdM Qan QaF Qap QbD Qah QaE Qfp QdJ QQ QbF Qac Qai QJ Qab Qd3 QcV2 QcL3 QfJ Qux Qfb QcUw QcVG QcUz QcLK Qey QN SiteTracker QG Qaz QaT Qcp.
Import QcVJ Qccd Qcce Qlp.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem Yijl op input ctxt s0 k lower(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak root stack cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yad s ev ->YcA bs tx msg fence first s ev ->(op=240 \/op=245) ->lower<=clock t ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Yf9 bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail) ->YaC s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Ykl s bs tx msg fence first ev ->YtB s msg ->Ytn s bs tx msg fence first ->YbC s log ->YfM s bs pl rows n bo arr tx log builder msg fence first ->let G:=fun u=>YbK u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yav u in let sel:=fun p len=>chosen p len/\w2n p+len<=w2n tx in let R:=YfH dir(w2n arr+128)(w2n tx)sel(F:=HostMemory.HostMemory)in(forall p len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop p len ->owns p len) -> (forall p len,chosen p len ->owns p len) ->w2n msg+176<=w2n packet ->YbW bs tx log bo arr floor ->Yga chosen s ->YfH dir(w2n arr+128)(w2n tx)chosen s ->w2n YG<=w2n bs ->Yg0 start Yz s ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->let opcode:=Yh(Yax op)in forall h z r,reached Yz s opcode h ->Yj h=Yj s ->evaluate(opcode,h)=(r,z) ->Yah r ->G h ->G z/\Ycs z.
Proof.
intros D start builder Site Fetch Run X Fr Gap L U Pair Buf Target Kind Time Before Buffer After Storage Chain Nest C Log Stack PacketOwner Journal(Floor&Order&Handles)G sel R Sub Pick Room Bounds Clear Cover Sponge Under Nib Sp Pl opcode h z r At E Body Flow Gh.
assert(Incl:forall b len,sel b len ->owns b len)by(intros b len H;exact(Pick b len(proj1 H))).
assert(Ends:forall b len,sel b len ->w2n b+len<=w2n tx)by(intros b len H;exact(proj2 H)).
assert(Clean:Yga sel s)by(intros a b H p len O;exact(Clear a b H p len(proj1 O))).
assert(Rs:R s).
{ destruct Cover as(hp&parts&records&zones&index&H&Seed&C0).
exists hp,parts,records,zones,index;split;[exact H|split;[exact Seed|]].
intros p len O;destruct(C0 p len O)as(P&Lo&Hi);exact(conj(conj P Hi)(conj Lo Hi)). }
pose proof(Yvf bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns h s(eq_sym E)Gh)as Gs.
pose proof(YeA s bs tx msg fence first sel owns(proj1(proj1 Gs))Incl)as Owner.
pose proof Bounds as(_&JB&BA&_).
set(frames:=(ev,rec)::tail).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as Tables.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
pose proof(proj1(proj1 X))as Startup.
destruct(Yhm input ctxt s0 k s D Site)as(block&kb&Low&Al&BlockName&Key&Hb).
destruct(Yje input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site(proj1 Storage)Key)as(_&ws&item&_&Work&_&_&_&Cache&_).
set(O:=fun p size=>sel p size \/YnF s frames p size).
set(Inv:=fun q:state 64 HostMemory.HostMemory=>Yjw q bs pl rows n bo arr tx log buf msg fence first ws kb O).
assert(Seed:Inv s).
{ refine(Yij8 s bs pl rows n bo arr tx log buf msg fence first frames ws item kb sel Storage _ Owner Clean Ends C ltac:(lia)Cache).
destruct PacketOwner as(own0&Rt&Full).
exists own0;split;[exact Rt|].
intros p r0 I d sz Item;exact(conj(Full ev rec tail Chain p r0 I d sz Item)(Stack ev rec tail Chain p r0 I d sz Item)). }
destruct(YXz bs pl rows n bo arr tx log buf msg fence first ws kb O s Seed)as(tag&Pin).
destruct(proj2 L)as((fl&Rows) &Child).
destruct(YyV s fl ev aa ak msg Rows Child)as(W1&W2).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
pose proof(Yvk start s lower M(Qaw.Yaa _ _ _ D)U Pair Site ltac:(lia))as Arena.
set(d:=(op=?245)%N).
assert(Which:op=(if d then 245 else 240))by(unfold d;destruct Kind as[->| ->];reflexivity).
assert(Decl:opcode=YfB d)by(unfold opcode;rewrite Which;destruct d;reflexivity).
rewrite Decl in At,Body.
destruct(YiiA input ctxt s0 k lower s t h z d r owns fl aa ak ev rec bs pl rows n bo arr tx log builder msg fence first D U Pair Site Run Time(proj1 X)Fr Gap Buf Arena(proj1 Handles)Target(proj1(proj1 Gs)) (proj2 Gs)Rows Child(proj1 Journal)At E Body Flow)as(Ctx&Sender&_).
destruct(Yiii tag O ws kb root stack tail l input ctxt s0 k lower s t h z ev rec bs pl rows n bo arr tx log msg fence first buf d r cell dir floor packet stop owns sel D Work(proj1 Work)Before After Pin Buffer Journal U Pair Site At Run Time E Nest X Arena Buf(conj Floor(conj Order Handles))Target C Ctx Body Flow Sender Under Nib Sp Pl Bounds Room Sub Incl(conj Gh(Yo8 _ _ _ _ s h E Rs)))as((Post&_) &Placed).
exact(conj Post Placed).
Qed.
End Qccg.
Module Qcch.
Import Qcbm Qcbn Qft Qcbo QiM QcZw Qq7 Qqi Qb4 Qcc4 QhO Qdl QI8 Qas QhH QdM QaF QbJ QbD Qah QaE Qpf QQ Qbu Qac Qai QJ Qd3 Qlp Qcc5 Qcc6 Qcbp Qk4 QIa QfJ Qux Qfb Qey QN QG Qaw QcKD QbVo Qzq QdZ QaV QccR QccS QcZt QkD Qlj QcG QaD Qdv Qb3 QeK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import QaD Qdl QeK Qas QT QhH QdM Qan QaF Qap QbD Qah QaE Qfp QdJ QQ QbF Qac Qai QJ Qab Qd3 QcV2 QcL3 QfJ Qux Qfb QcUw QcVG QcUz QcLK Qey QN SiteTracker QG Qaz QaT Qcp.
Import QcVJ Qccd Qcce Qlp.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem Yijm op input ctxt s0 k lower(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak root stack cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yad s ev ->YcA bs tx msg fence first s ev ->(op=241 \/op=242) ->lower<=clock t ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Yf9 bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail) ->YaC s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Ykl s bs tx msg fence first ev ->YtB s msg ->Ytn s bs tx msg fence first ->YbC s log ->YfM s bs pl rows n bo arr tx log builder msg fence first ->let G:=fun u=>YbK u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yav u in let sel:=fun p len=>chosen p len/\w2n p+len<=w2n tx in let R:=YfH dir(w2n arr+128)(w2n tx)sel(F:=HostMemory.HostMemory)in(forall p len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop p len ->owns p len) -> (forall p len,chosen p len ->owns p len) ->w2n msg+176<=w2n packet ->YbW bs tx log bo arr floor ->Yga chosen s ->YfH dir(w2n arr+128)(w2n tx)chosen s ->w2n YG<=w2n bs ->Yg0 start Yz s ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->let opcode:=Yh(Yax op)in forall h z r,reached Yz s opcode h ->Yj h=Yj s ->evaluate(opcode,h)=(r,z) ->Yah r ->G h ->G z/\Ycs z.
Proof.
intros D start builder Site Fetch Run X Fr Gap L U Pair Buf Target Kind Time Before Buffer After Storage Chain Nest C Log Stack PacketOwner Journal(Floor&Order&Handles)G sel R Sub Pick Room Bounds Clear Cover Sponge Under Nib Sp Pl opcode h z r At E Body Flow Gh.
assert(Incl:forall b len,sel b len ->owns b len)by(intros b len H;exact(Pick b len(proj1 H))).
assert(Ends:forall b len,sel b len ->w2n b+len<=w2n tx)by(intros b len H;exact(proj2 H)).
assert(Clean:Yga sel s)by(intros a b H p len O;exact(Clear a b H p len(proj1 O))).
assert(Rs:R s).
{ destruct Cover as(hp&parts&records&zones&index&H&Seed&C0).
exists hp,parts,records,zones,index;split;[exact H|split;[exact Seed|]].
intros p len O;destruct(C0 p len O)as(P&Lo&Hi);exact(conj(conj P Hi)(conj Lo Hi)). }
pose proof(Yvf bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns h s(eq_sym E)Gh)as Gs.
pose proof(YeA s bs tx msg fence first sel owns(proj1(proj1 Gs))Incl)as Owner.
pose proof Bounds as(_&JB&BA&_).
set(frames:=(ev,rec)::tail).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as Tables.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
pose proof(proj1(proj1 X))as Startup.
destruct(Yhm input ctxt s0 k s D Site)as(block&kb&Low&Al&BlockName&Key&Hb).
destruct(Yje input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site(proj1 Storage)Key)as(_&ws&item&_&Work&_&_&_&Cache&_).
set(O:=fun p size=>sel p size \/YnF s frames p size).
set(Inv:=fun q:state 64 HostMemory.HostMemory=>Yjw q bs pl rows n bo arr tx log buf msg fence first ws kb O).
assert(Seed:Inv s).
{ refine(Yij8 s bs pl rows n bo arr tx log buf msg fence first frames ws item kb sel Storage _ Owner Clean Ends C ltac:(lia)Cache).
destruct PacketOwner as(own0&Rt&Full).
exists own0;split;[exact Rt|].
intros p r0 I d sz Item;exact(conj(Full ev rec tail Chain p r0 I d sz Item)(Stack ev rec tail Chain p r0 I d sz Item)). }
destruct(YXz bs pl rows n bo arr tx log buf msg fence first ws kb O s Seed)as(tag&Pin).
destruct(proj2 L)as((fl&Rows) &Child).
destruct(YyV s fl ev aa ak msg Rows Child)as(W1&W2).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
pose proof(Yvk start s lower M(Qaw.Yaa _ _ _ D)U Pair Site ltac:(lia))as Arena.
destruct(Yiik tag input ctxt s0 k lower s t h z op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb O cell dir floor packet stop owns sel D Under Nib Sp Pl Bounds Sub At U Pair Run Time Fetch Kind E Body Flow Work Buffer Ms Chain Nest X Buf Arena Incl Room Pin(conj Gh(Yo8 _ _ _ _ s h E Rs))Tables(conj Floor(conj Order Handles))Child W1 W2 Target(proj1 Journal) (fun b len H=>or_introl H) (fun en mid=>Yiij tag input ctxt s0 k lower s en mid ev rec bs pl rows n bo arr tx log buf msg fence first ws kb O cell dir floor packet stop owns sel D Under Nib Sp Pl Bounds Sub U Pair(proj1 Work)Fr Gap Incl Room))as((Post&_) &Placed).
exact(conj Post Placed).
Qed.
End Qcch.
Module Qcci.
Import Qft Qcbo QiM QcZw Qq7 Qqi Qb4 Qcc4 QhO Qdl QI8 Qas QhH QdM QaF QbJ QbD Qah QaE Qpf QQ Qbu Qac Qai QJ Qd3 Qlp Qcc5 Qcc6 Qcbp Qk4 QIa QfJ Qux Qfb Qey QN QG Qaw QcKD QbVo Qzq QdZ QaV QccR QccS QcZt QkD Qlj QcG QaD Qdv Qb3 QeK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import QaD Qdl QeK Qas QT QhH QdM Qan QaF Qap QbD Qah QaE Qfp QdJ QQ QbF Qac Qai QJ Qab Qd3 QcV2 QcL3 QfJ Qux Qfb QcUw QcVG QcUz QcLK Qey QN SiteTracker QG Qaz QaT Qcp.
Import QcVJ Qccd Qcce Qlp.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem Yijn op input ctxt s0 k lower(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak root stack cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yad s ev ->(op=244 \/op=250) ->lower<=clock t ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Yf9 bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail) ->YaC s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Ykl s bs tx msg fence first ev ->YtB s msg ->Ytn s bs tx msg fence first ->YbC s log ->YfM s bs pl rows n bo arr tx log builder msg fence first ->let G:=fun u=>YbK u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yav u in let sel:=fun p len=>chosen p len/\w2n p+len<=w2n tx in let R:=YfH dir(w2n arr+128)(w2n tx)sel(F:=HostMemory.HostMemory)in(forall p len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop p len ->owns p len) -> (forall p len,chosen p len ->owns p len) ->w2n msg+176<=w2n packet ->YbW bs tx log bo arr floor ->Yga chosen s ->YfH dir(w2n arr+128)(w2n tx)chosen s ->w2n YG<=w2n bs ->Yg0 start Yz s ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->let opcode:=Yh(Yax op)in forall h z r,reached Yz s opcode h ->Yj h=Yj s ->evaluate(opcode,h)=(r,z) ->Yah r ->G h ->G z/\Ycs z.
Proof.
intros D start builder Site Fetch Run X Fr Gap L U Pair Buf Kind Time Before Buffer After Storage Chain Nest C Log Stack PacketOwner Journal(Floor&Order&Handles)G sel R Sub Pick Room Bounds Clear Cover Sponge Under Nib Sp Pl opcode h z r At E Body Flow Gh.
assert(Incl:forall b len,sel b len ->owns b len)by(intros b len H;exact(Pick b len(proj1 H))).
assert(Ends:forall b len,sel b len ->w2n b+len<=w2n tx)by(intros b len H;exact(proj2 H)).
assert(Clean:Yga sel s)by(intros a b H p len O;exact(Clear a b H p len(proj1 O))).
assert(Rs:R s).
{ destruct Cover as(hp&parts&records&zones&index&H&Seed&C0).
exists hp,parts,records,zones,index;split;[exact H|split;[exact Seed|]].
intros p len O;destruct(C0 p len O)as(P&Lo&Hi);exact(conj(conj P Hi)(conj Lo Hi)). }
pose proof(Yvf bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns h s(eq_sym E)Gh)as Gs.
pose proof(YeA s bs tx msg fence first sel owns(proj1(proj1 Gs))Incl)as Owner.
pose proof Bounds as(_&JB&BA&_).
set(frames:=(ev,rec)::tail).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as Tables.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
pose proof(proj1(proj1 X))as Startup.
destruct(Yhm input ctxt s0 k s D Site)as(block&kb&Low&Al&BlockName&Key&Hb).
destruct(Yje input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site(proj1 Storage)Key)as(_&ws&item&_&Work&_&_&_&Cache&_).
set(O:=fun p size=>sel p size \/YnF s frames p size).
set(Inv:=fun q:state 64 HostMemory.HostMemory=>Yjw q bs pl rows n bo arr tx log buf msg fence first ws kb O).
assert(Seed:Inv s).
{ refine(Yij8 s bs pl rows n bo arr tx log buf msg fence first frames ws item kb sel Storage _ Owner Clean Ends C ltac:(lia)Cache).
destruct PacketOwner as(own0&Rt&Full).
exists own0;split;[exact Rt|].
intros p r0 I d sz Item;exact(conj(Full ev rec tail Chain p r0 I d sz Item)(Stack ev rec tail Chain p r0 I d sz Item)). }
destruct(YXz bs pl rows n bo arr tx log buf msg fence first ws kb O s Seed)as(tag&Pin).
destruct(proj2 L)as((fl&Rows) &Child).
destruct(YyV s fl ev aa ak msg Rows Child)as(W1&W2).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
pose proof(Yvk start s lower M(Qaw.Yaa _ _ _ D)U Pair Site ltac:(lia))as Arena.
destruct(Yiil tag input ctxt s0 k lower s t h z op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb O cell dir floor packet stop owns sel D Under Nib Sp Pl Bounds Sub At U Pair Run Time Fetch Kind E Body Flow Work Buffer Ms Chain Nest X Buf Arena Incl Room Pin(conj Gh(Yo8 _ _ _ _ s h E Rs))Tables(conj Floor(conj Order Handles))Child W1 W2)as((Post&_) &Placed).
exact(conj Post Placed).
Qed.
End Qcci.
Module Qccj.
Import Qcc4 QbZ QkM QhO QiD Qdl QI8 Qas QhH QdM QaF QbJ Qah QaE Qpf QQ Qbu Qac Qai QJ Qd3 Qlp Qcc5 Qcc6 Qcbp Qk4 QIa QfJ Qux Qfb Qsv Qey QN Qc5 QG QcKD QbVo Qct Qzq QdZ QaV QccR QccS QcZt QkD Qlj QcG QaD Qdv Qb3 QeK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import QaD Qdl QbZ QeK Qas QT QhH QdM Qan QaF Qap Qah QaE Qfp QdJ QQ QbF Qac Qai QJ Qab Qaj Qd3 QcV2 QcL3 QfJ Qux Qfb QcUw Qsv QcVG QcUz QcLK Qey QN SiteTracker QG Qaz QaT Qcp.
Import QcVJ Qccd Qcce Qlp.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem Yijo input ctxt s0 k lower(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak root stack cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->evaluate(Yz,s)=(None,t) ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yav s ->YcA bs tx msg fence first s ev ->lower<=clock t ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Yf9 bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail) ->YaC s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Ykl s bs tx msg fence first ev ->YtB s msg ->Ytn s bs tx msg fence first ->YbC s log ->YfM s bs pl rows n bo arr tx log builder msg fence first ->let G:=fun u=>YbK u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yav u in let sel:=fun p len=>chosen p len/\w2n p+len<=w2n tx in let R:=YfH dir(w2n arr+128)(w2n tx)sel(F:=HostMemory.HostMemory)in(forall p len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop p len ->owns p len) -> (forall p len,chosen p len ->owns p len) ->w2n msg+176<=w2n packet ->YbW bs tx log bo arr floor ->Yga chosen s ->YfH dir(w2n arr+128)(w2n tx)chosen s ->w2n YG<=w2n bs ->Yg0 start Yz s ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->forall h z r,reached Yz s opcode h ->Yj h=Yj s ->evaluate(opcode,h)=(r,z) ->Yah r ->G h ->G z/\Ya9 z ev rec.
Proof.
intros D start builder Site Fetch Run X Fr Gap L U Pair Links Target Time Before Buffer After Storage Chain Nest C Log Stack PacketOwner Journal(Floor&Order&Handles)G sel R Sub Pick Room Bounds Clear Cover Sponge Under Nib Sp Pl h z r At E Body Flow Gh.
assert(Incl:forall b len,sel b len ->owns b len)by(intros b len H;exact(Pick b len(proj1 H))).
assert(Ends:forall b len,sel b len ->w2n b+len<=w2n tx)by(intros b len H;exact(proj2 H)).
assert(Clean:Yga sel s)by(intros a b H p len O;exact(Clear a b H p len(proj1 O))).
assert(Rs:R s).
{ destruct Cover as(hp&parts&records&zones&index&H&Seed&C0).
exists hp,parts,records,zones,index;split;[exact H|split;[exact Seed|]].
intros p len O;destruct(C0 p len O)as(P&Lo&Hi);exact(conj(conj P Hi)(conj Lo Hi)). }
pose proof(Yvf bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns h s(eq_sym E)Gh)as Gs.
pose proof(YeA s bs tx msg fence first sel owns(proj1(proj1 Gs))Incl)as Owner.
pose proof Bounds as(_&JB&BA&_).
set(frames:=(ev,rec)::tail).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as Tables.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
pose proof(proj1(proj1 X))as Startup.
assert(B:Yco s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak s).
{ exact(conj Nest(conj(conj X(conj C(fun _ _=>eq_refl)))(conj(conj Startup L)Handles))). }
destruct(Links bs tx Bs Ts)as(Fields&Linked&_).
assert(Init:Ybu s bs pl rows n bo arr tx log builder msg fence first)by exact(conj Tables(conj(proj2(proj2(proj1 Handles)))(conj Fields Linked))).
assert(Cut:lower<=clock(snd(evaluate(Yz,s))))by(rewrite Run;exact Time).
destruct(Yhm input ctxt s0 k s D Site)as(block&kb&Low&Al&BlockName&Key&Hb).
destruct(Yje input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site(proj1 Storage)Key)as(_&ws&item&_&Work&_&_&_&Cache&_).
set(O:=fun p size=>sel p size \/YnF s frames p size).
set(Inv:=fun q:state 64 HostMemory.HostMemory=>Yjw q bs pl rows n bo arr tx log buf msg fence first ws kb O).
assert(Seed:Inv s).
{ refine(Yij8 s bs pl rows n bo arr tx log buf msg fence first frames ws item kb sel Storage _ Owner Clean Ends C ltac:(lia)Cache).
destruct PacketOwner as(own0&Rt&Full).
exists own0;split;[exact Rt|].
intros p r0 I d sz Item;exact(conj(Full ev rec tail Chain p r0 I d sz Item)(Stack ev rec tail Chain p r0 I d sz Item)). }
set(wide:=fun p len=>owns p len \/O p len).
pose proof(Yi6 s bs tx msg fence first owns O(proj1(proj1 Gs))(proj1 Seed))as Wide.
assert(Sh:Inv h).
{ refine(YyU s h bs pl rows n bo arr tx log buf msg fence first ws kb O Before After _ Seed).
split;[exact(f_equal(@globals 64 _)E)|split;[exact(f_equal(@memaddrs 64 _)E)|split;[exact(f_equal(@be 64 _)E)|]]].
intros;now rewrite(f_equal(@memory 64 _)E:memory h=memory s). }
pose proof(Yvf bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wide s h E(conj(conj Wide(proj2(proj1 Gs)))Links))as WideH.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Body)as Bound.
destruct(Yij6 input ctxt s0 k kb ws O cell dir floor packet stop wide s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower D Work Site U Pair Before After Ms Fetch B Target Order Floor Cut Init Journal Startup Under Nib Sp Pl Bounds ltac:(lia)Room(fun p len H=>or_introl(Sub p len H))(fun p len H=>or_intror H)Log(proj1 Seed)ltac:(intros p size Rel;right;exists ev,rec;split;[now left|exact Rel])h z r At E Sh WideH(Yo8 _ _ _ _ s h E(YPA s dir(w2n arr+128) (w2n tx)sel O(fun p len H=>or_introl H)Rs)) (YiU s h ev rec(f_equal(@Yx _)E)Startup)Body Flow ltac:(lia))as(((T&Cat) &Names) &St).
exact(conj(conj(conj(Yen z bs tx msg fence first wide owns(fun p len H=>or_introl H)T)Cat)Names)St).
Qed.
End Qccj.
Module Qcck.
Import Qcc9 Qaw Qcc7 QbUN QbOO QcKD QbVo Qct QccO Qzq QdZ QaV QccR QccS Qcca QcZt QkD Qlj QcG QaD Qdv Qb3 QeK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import QaD QgA QD4 QI5 Qe5 QyT Q8D Qdl QbZ QeK QbVf QFa QbFk QqS Qh0 Qas QZ QT QhH QBS QeY QdM Qan QaF Qap Qah Qzs Qyf QaE Qfp QdJ QQ QbF Qac QhV Qai Qaq QJ Qec Qab Qaj QcL6 Qd3 QcV2 QTe QcL2 QcL3 QcKr QfJ Qux Qfb QcUw Qsv QcVG QcUz QcLK QY QN SiteTracker QG Qaz Qbz QaT Qcp.
Import Q8r QcVJ Qccb Qccd Qcce Qlp Qau.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Theorem Yijp input ctxt s0 k lower(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak frames cell dir floor packet(stop:word 64)(owns chosen:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yav s ->YcA bs tx msg fence first s ev ->lower<=clock t ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Yf9 bs pl rows n bo arr tx log buf msg fence first s frames ->let G:=fun u=>YbK u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yav u in let sel:=fun p len=>chosen p len/\w2n p+len<=w2n tx in let R:=YfH dir(w2n arr+128)(w2n tx)sel(F:=HostMemory.HostMemory)in(forall p len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop p len ->owns p len) -> (forall p len,chosen p len ->owns p len) ->w2n msg+176<=w2n packet ->YbW bs tx log bo arr floor ->Yga chosen s ->YfH dir(w2n arr+128)(w2n tx)chosen s ->w2n YG<=w2n bs ->Yg0 start Yz s ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->forall h z r,reached Yz s opcode h ->Yj h=Yj s ->evaluate(opcode,h)=(r,z) ->Yah r ->G h ->G z/\Ya9 z ev rec.
Proof.
intros D start builder Site Fetch Run X Fr Gap L U Pair Links Target Time Before Buffer After Storage G sel R Sub Pick Room Bounds Clear Cover Sponge Under Nib Sp Pl h z r At E Body Flow Gh.
assert(Incl:forall b len,sel b len ->owns b len)by(intros b len H;exact(Pick b len(proj1 H))).
assert(Ends:forall b len,sel b len ->w2n b+len<=w2n tx)by(intros b len H;exact(proj2 H)).
assert(Clean:Yga sel s)by(intros a b H p len O;exact(Clear a b H p len(proj1 O))).
assert(Rs:R s).
{ destruct Cover as(hp&parts&records&zones&index&H&Seed&C).
exists hp,parts,records,zones,index;split;[exact H|split;[exact Seed|]].
intros p len O;destruct(C p len O)as(P&Lo&Hi);exact(conj(conj P Hi)(conj Lo Hi)). }
pose proof(Yvf bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns h s(eq_sym E)Gh)as Gs.
pose proof(YeA s bs tx msg fence first sel owns(proj1(proj1 Gs))Incl)as Owner.
pose proof Bounds as(_&JB&BA&_).
assert(Early:w2n(YE bs)+64<=w2n arr+128)by lia.
pose proof X as(St&_).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as(hp&old&fresh&warm&Hp&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yhm input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
destruct(YfT input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as(Left&Right).
change(w2n hp<=scratchStart)in Lim.
destruct(Yje input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site(proj1 Storage)Key)as(Order&ws&item&WS&Work&PW&Loc&Placed&Cache&_).
pose proof(Yijj s bs pl rows n bo arr tx log buf msg fence first frames ws item kb sel Storage Owner Clean Ends ltac:(lia)Cache)as Init.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Body)as Bound.
assert(All:forall p u,reached(Yh guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u Here;pose proof(reached_trans _ _ _ _ _ _ At Here)as Path.
destruct(Ykt input ctxt s0 k s p u D Site Path)as(b&Hb&Sk).
rewrite(Yvm s u _(proj1 Ms)Path),Bs in Hb;injection Hb as<-;exact Sk. }
assert(K:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite(f_equal(@globals _ _)E:globals h=globals s)).
assert(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev)).
{ rewrite(f_equal(@globals _ _)E:globals h=globals s);exact(proj1(proj1 St)). }
change sourceBase with 2701131776 in Lo.
set(Ix0:=fun u=>Yjw u bs pl rows n bo arr tx log buf msg fence first ws kb sel/\G u/\R u).
enough(Rules: (forall site f args x body ls rt v y, (f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage") ->lreach opcode h site x ->YJ site f args ->Ix0 x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->lower<=clock y ->Ix0 y/\ (Ya9 x ev rec ->Ya9 y ev rec)) /\Ix0 h).
{ destruct Rules as(Writers&Entry).
destruct(Yija h z ev bs pl rows n bo arr tx log buf msg fence first kb ws lower r cell dir floor packet stop owns sel Sub Room Bounds Early Mh Ev Fr K ltac:(lia)Space ltac:(lia)Order Before Buffer After(fun site x Lex=>All site x(Y8 _ _ _ _ Lex)) (fun site f args x body ls rt v y Choice Lex Here Pre En RunY EndY=>proj1(Writers site f args x body ls rt v y Choice Lex Here Pre En RunY EndY))Entry Body Flow ltac:(lia))as(Post&Stack).
split;[exact(proj1(proj2 Post))|].
refine(Stack rec(YiU s h ev rec(f_equal(@Yx _)E) (proj1 St))ltac:(lia)ltac:(lia)_).
intros site f args x body ls rt v y Choice Lex Here Pre Live En RunY EndY.
assert(Case:f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage").
{ destruct Choice as[<-|[<-|[<-|[<-|[]]]]];auto. }
exact(proj2(Writers site f args x body ls rt v y Case Lex Here Pre En RunY EndY)Live). }
split.
{ intros site f args x body ls rt v y Choice Lex Here(Pre&Rx&ReadX)En RunY EndY.
pose proof(Ynt s h bs pl rows n bo arr tx log builder msg fence first ev aa ak(f_equal(@Yx _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Lh.
pose proof(YcV s h ws item kb bs pl rows n bo arr tx log builder msg fence first E Cache)as Ch.
destruct Choice as[->|[->|Other]].
- split;[|].
2:{ intro Live;destruct(proj1(Yhze h bs pl rows n bo arr tx log builder msg fence first ev kb aa ak ws item Mh Lh Ev Fr K ltac:(lia)Space Order(fun q u Reach=>All q u(Y8 _ _ _ _ Reach))Ch)x site args Lex Here)as(_&_&c&d&Tables).
exact(YfxY x y bs pl rows n bo arr tx log builder msg fence first ev rec c d args body ls rt v(path_mapped _ _ _ _ Mh(Y8 _ _ _ _ Lex))Fr Live Tables(All site x(Y8 _ _ _ _ Lex))Order En RunY). }
exact(Yijb h x y bs pl rows n bo arr tx log buf msg fence first ev kb aa ak ws item sel owns site args body ls rt v cell dir floor packet stop Mh Lh Ev Fr K ltac:(lia)Space Order(fun q u Reach=>All q u(Y8 _ _ _ _ Reach))Ch Before Buffer After Lex Here Pre En RunY(fun p len O=>Sub p len(or_introl O))Incl Early Bounds Rx ReadX).
- pose proof(Yu6 s bs pl rows n bo arr tx log builder msg fence first(proj1 L)Links ltac:(lia))as Ix.
destruct(YES s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Target)as(cm&addr&Ptr&Cell&Safe&Read).
assert(Gas:forall p i,Yl h p i=Yl s p i)by(intros p i;change(Yl(Yj h)p i=Yl s p i);now rewrite E).
destruct(Yi2f h x bs pl rows n bo arr tx log builder msg fence first ev kb aa ak ws item cm addr site args body ls rt Mh Lh Ev Fr K ltac:(lia)Space Order(fun q u Reach=>All q u(Y8 _ _ _ _ Reach))Safe(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell) (Yiy s h bs addr E Read)Ch(Ypg s h ws bs E Placed)PW Lex Here En)as(-> &_&Cx&Ready&Arg).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ Lex)Here En)as Visit.
split.
2:{ intro Live.
refine(YijC input ctxt s0 k lower s c y bs pl rows n bo arr tx log builder msg fence first addr v ws item kb ev rec D M(Yaa _ _ _ D)Site(reached_trans _ _ _ _ _ _ At Visit)U Pair Work Bs ltac:(change(w2n bs<=scratchStart);lia)Fr(YrO x c ev rec eq_refl Live)_ Cx Ready Arg RunY EndY).
destruct Cx as(_&_&_&height&os&fs&wm&Rm&_).
exists height,os,fs,wm;exact Rm. }
assert(Take:Yjw y bs pl rows n bo arr tx log buf msg fence first ws kb sel/\Yq8 c y/\ G y/\R y/\ forall base len watch,sel base len ->w2n(YE bs)+64<=w2n base ->YD base len watch ->memory y watch=memory c watch).
2:{ exact(conj(proj1 Take)(conj(proj1(proj2(proj2 Take)))(proj1(proj2(proj2(proj2 Take)))))). }
refine(Yijh(Yh guestFn_get_storage_original)input ctxt s0 k lower s c y bs pl rows n bo arr tx log buf msg fence first kb addr ws v cell dir floor packet stop owns sel Sub Incl Room Bounds Buffer ltac:(lia)WS(Yvf bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x c eq_refl Rx) (Yo8 _ _ _ _ x c eq_refl ReadX)D Site(reached_trans _ _ _ _ _ _ At Visit)U Pair Work Before After Order Ready Arg ltac:(lia)Space(or_introl eq_refl)RunY _ _).
+rewrite Run;exact Time.
+exact(YyU x c bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Pre).
- pose proof(Yu6 s bs pl rows n bo arr tx log builder msg fence first(proj1 L)Links ltac:(lia))as Ix.
destruct(YES s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Target)as(cm&addr&Ptr&Cell&Safe&Read).
assert(Gas:forall p i,Yl h p i=Yl s p i)by(intros p i;change(Yl(Yj h)p i=Yl s p i);now rewrite E).
set(Gd:=(fun a _=>w2n tx+72<=w2n a):row_guard).
assert(Source:Yi3I s bs pl rows n bo arr tx log builder msg fence first Gd/\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log)).
{ destruct Init as(_&it&address&inner& (_&C0) &_&Log&_&Rows&Sep).
destruct(live_cache_unique s ws item ws it(proj1 Cache)(proj1 C0))as(_& ->).
pose proof Rows as(pr& (rn&_&_&Dir&_) &_).
destruct Dir as(hp0&outer&members&_&_&Id& (_& (_&Slot) &_&_&_&_&J&_) &_).
split;[|exact J].
split;[exact(proj1 Storage)|exists ws,item,(n2w 0);split;[exact(proj1 C0)|]].
split;[exact Log|exists first,address,(w2n tx),inner;split].
- apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address);[cbn;auto 8|rewrite<-Id;exact Slot].
- split;[exact Rows|intros q I p width c sz Part;exact(Sep q I p width c sz(or_intror(or_intror Part)))]. }
assert(L0:YgC h tx).
{ apply(proj2(YgX s h tx msg E)).
destruct(Links bs tx Bs Ts)as(_&Marks&_).
split;apply Marks;cbn;tauto. }
assert(Initial:Y6C h bs pl rows n bo arr tx log builder msg fence first kb item Gd).
{ destruct Init as(_&it&address&inner& (_&C0) &_&Log&_&Rows&Sep).
destruct(live_cache_unique s ws item ws it(proj1 Cache)(proj1 C0))as(_& ->).
split;[exact Log|exists first,address,(w2n tx),inner;split].
- pose proof Rows as(pr& (rn&_&_&Dir&_) &_).
destruct Dir as(hp0&outer&members&_&_&Id& (_& (_&Slot) &_) &_).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address);[cbn;auto 8|rewrite<-Id;exact Slot].
- split.
+exact(Yc2 s h bs pl rows n bo arr tx first log kb address builder msg fence first(w2n tx)inner Before After E(YCQ s bs pl rows n bo arr tx first log(n2w 0)kb address builder msg fence first(w2n tx)inner ltac:(lia)Rows)).
+intros q I p width c sz Part;exact(Sep q I p width c sz(or_intror(or_intror Part))). }
assert(Tracked:YyG h bs pl rows n bo arr tx log builder msg fence first kb(h,addr,Gd)).
{ split.
- split;[exact(Yek s h bs tx E(proj2(proj2 Ix)))|].
destruct Initial as(_&prior&a&lo&inner&OK&Rows&_).
exists prior,a,lo,inner;exact(conj OK Rows).
- split;[exact(Ya0 h h bs tx msg fence first eq_refl)|].
destruct(Yfh bs tx msg fence first s h ev E Target)as(p&value&Pm&Cm&KeyAt&_).
rewrite Gas,Ptr in Pm;injection Pm as<-.
rewrite Gas,Cell in Cm;injection Cm as<-;exact KeyAt. }
assert(Cut:lower<=clock(snd(evaluate(Yz,s))))by(rewrite Run;exact Time).
destruct Other as[->| ->].
2:{ assert(Warm:Ym3 bs pl rows n bo arr tx log builder msg fence first s).
{ exists ev,rec,aa,ak;exact(conj Fr(conj(YcS s ev rec St)(conj Gap(conj(proj1 St)L)))). }
assert(Core:YkS s)by(exists bs,tx;exact(conj Bs(conj Ts(proj2 Ix)))).
pose proof(Yi3K input ctxt s0 k lower s ev bs pl rows n bo arr tx log builder msg fence first Gd D Site(proj1(proj1 St))Warm Core Links Target U Pair Cut Ms(proj2 Source) (proj1 Source)h At E kb cm addr K(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell))as Calls.
assert(Track:YyG x bs pl rows n bo arr tx log builder msg fence first kb(h,addr,Gd)).
{
refine(Yi2o h z ev bs pl rows n bo arr tx log builder msg fence first kb(h,addr,Gd)lower r site x args Mh Ev Fr K ltac:(lia)Space ltac:(lia)Order Buffer After(fun q u Reach=>All q u(Y8 _ _ _ _ Reach))_ Tracked Body ltac:(lia)Lex Here).
intros site0 f0 args0 x0 body0 ls0 rt0 v0 z0 Cases Lex0 Here0 Tx En0 Run0 Low0.
exact(proj1(Calls site0 f0 args0 x0 body0 ls0 rt0 v0 z0 Cases Lex0 Here0 En0 Run0 Low0)Tx). }
destruct(YijX input ctxt s0 k lower s h x y bs pl rows n bo arr tx log buf msg fence first sel addr kb ws ev cm site args body ls rt v cell dir floor packet stop owns D Site At U Pair Work ltac:(lia)Mh Fr Ev K ltac:(lia)Safe(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell)Lex Here En Sponge Before After Track RunY EndY Pre(fun p len O=>Sub p len(or_introl O))Bounds Under Nib Sp Pl ltac:(lia)Room(Sub _ _(or_intror(conj eq_refl eq_refl)))Incl Rx ReadX)as(RegY&KeepStack).
exact(conj RegY(KeepStack rec)). }
destruct(YiU8 input ctxt s0 k lower s h x bs pl rows n bo arr tx log builder msg fence first ev kb aa ak ws item cm addr site args body ls rt Gd D Site At U Pair Cut Work WS Before After Loc Mh L0 Lh Ev Fr K ltac:(lia)Space Order(fun q u Reach=>All q u(Y8 _ _ _ _ Reach))Safe(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell) (Yiy s h bs addr E Read)Ch(Ypg s h ws bs E Placed)PW Buffer Initial Tracked Lex Here En)as(-> &Arg&Rem&Ready).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ Lex)Here En)as Visit.
split.
2:{ intro Live.
destruct Pre as(_&it&address&inner& (_&Cx) &_).
refine(YijE input ctxt s0 k lower s c y bs pl rows n bo arr tx log builder msg fence first addr v ws it kb ev rec D M(Yaa _ _ _ D)Site(reached_trans _ _ _ _ _ _ At Visit)U Pair Work Bs ltac:(change(w2n bs<=scratchStart);lia)Fr(YrO x c ev rec eq_refl Live)Arg(All site x(Y8 _ _ _ _ Lex))Order(YcV x c ws it kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Ready(proj2(Yvf bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x c eq_refl Rx))RunY EndY). }
assert(Take:Yjw y bs pl rows n bo arr tx log buf msg fence first ws kb sel/\Yq8 c y/\ G y/\R y/\ forall base len watch,sel base len ->w2n(YE bs)+64<=w2n base ->YD base len watch ->memory y watch=memory c watch).
2:{ exact(conj(proj1 Take)(conj(proj1(proj2(proj2 Take)))(proj1(proj2(proj2(proj2 Take)))))). }
refine(Yijh Ygf input ctxt s0 k lower s c y bs pl rows n bo arr tx log buf msg fence first kb addr ws v cell dir floor packet stop owns sel Sub Incl Room Bounds Buffer ltac:(lia)WS(Yvf bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x c eq_refl Rx) (Yo8 _ _ _ _ x c eq_refl ReadX)D Site(reached_trans _ _ _ _ _ _ At Visit)U Pair Work Before After Order Ready Arg ltac:(lia)Space(or_intror(conj eq_refl(conj Buffer(conj Rem(All site x(Y8 _ _ _ _ Lex))))))RunY Cut _).
exact(YyU x c bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Pre).
}
split;[|exact(conj Gh(Yo8 _ _ _ _ s h E Rs))].
refine(YyU s h bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After _ Init).
split;[exact(f_equal(@globals 64 _)E)|split;[exact(f_equal(@memaddrs 64 _)E)|split;[exact(f_equal(@be 64 _)E)|]]].
intros;now rewrite(f_equal(@memory 64 _)E:memory h=memory s).
Qed.
End Qcck.
Module Qccl.
Import Qaj QaT QaD QMy.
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
Import QlK QVT QbIr QT Qa4 Qap QbOQ QaE QaV Qj7 Qs4 QcJy QdJ QQ Qba Qf2 Qac QdF Qaq QJ Qd3 QcUT QcUU Qb5m QN SiteTracker QMy Qaz Qbz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Example stack_ws:forallb(preserves_key(strlit "ws")7)Y5d=true.
Proof. vm_compute;reflexivity. Qed.
Import QtD Qlj QcUQ QcZv QcZt QcXJ QkD Qas QcG Qcp Qdv Qb3 Qae Qab.
Theorem Yijq {F}(h t:state 64 F)bs pl rows n bo arr tx log buf msg fence first ev rec kb a b o ws cache prior kbuf address lo items addr base cell dir floor packet stop(owns sel:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in let G:=fun u=>YbK u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yav u in let Read:=YfH dir(w2n arr+128)(w2n tx)sel(F:=F)in(forall p len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop p len ->owns p len) ->w2n msg+176<=w2n packet ->YbW bs tx log bo arr floor -> (forall p len,sel p len ->owns p len) ->w2n(YE bs)+64<=w2n arr+128 ->G h ->Read h ->let P:=fun x=>YiTG x bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base in w2n kb+32<=w2n ws ->88<=w2n ws ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YuW bs tx msg cache ->P h ->mapped h ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs -> (forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yaj bs tx ->YQT h rec bs pl rows n bo arr tx log builder msg fence first ev -> (forall x z site args body ls rt v,lreach(Yh guestFn_op_sload)h site x ->YJ site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->P x ->G x ->Read x ->G z) ->qbb h ev rec h ->evaluate(Yh guestFn_op_sload,h)=(o,t) ->Yah o ->qbb h ev rec t/\G t.
Proof.
intros builder G Read Sub Room Bounds Incl Early Gh Rh P Floor Low Before Buffer After Loc Init M Links Ev Fr Gap Kb Lo Hi All Order Frames Get Q Run Good.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
assert(Older:forall x y:state 64 F,mapped x ->memaddrs y=memaddrs x ->be y=be x -> (forall k,List.In k Yjt ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) -> (forall p,w2n p+8<=scratchStart ->memory y p=memory x p) ->G x ->G y/\(Read x ->Read y)).
{ intros x y Mx D B Keys W Rx.
pose proof(proj1(proj1 Rx))as(hp&os&fs&wm&Ptr&_&Max&BL&TL&MF&Fst&Limit&_).
change(w2n hp<=scratchStart)in Max.
split;[exact(Yi1D bs pl rows n bo arr tx log buf cell dir floor msg fence first packet _ owns x y hp Mx Owned Room D B Ptr Keys(fun a Bound=>W a(N.le_trans _ _ _ Bound Max))Rx)|].
intro C;refine(YPz dir tx(w2n arr+128)sel x y Mx C _ D B _ _ _).
- intros p H;exists p;split;[unfold Yn;rewrite Keys by(cbn;tauto);exact H|lia].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros p len O _ End q(_&Eq);apply W;lia. }
set(J:=fun x=>P x/\G x/\Read x \/G t).
  set(I:=fun x:state 64 F=>forall z:state 64 F,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->J z).
assert(Close:forall x,mapped x ->J x ->I x).
{ intros x Mx[(Prior&Rx&C)|Result]z E D B;[left|now right].
destruct(Older x z Mx D B ltac:(intros;now rewrite(f_equal snd E:globals z=globals x))ltac:(intros;now rewrite(f_equal fst E:memory z=memory x))Rx)as(Rz&Cz).
split;[|exact(conj Rz(Cz C))].
refine(YiTI x z bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base Before After _ _ _ D B _ Prior).
all:try(intros;now rewrite(f_equal snd E:globals z=globals x)).
intros;now rewrite(f_equal fst E:memory z=memory x). }
assert(End:qbb h ev rec t/\I t).
2:{ destruct End as(Stack&End);destruct(End t eq_refl eq_refl eq_refl)as[(R&Result&_)|Result];exact(conj Stack Result). }
refine(Yhyp I h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o M Links Ev Fr Gap Kb Lo Hi All Order Frames _ _ _(Close h M(or_introl(conj Init(conj Gh Rh))))Q Run Good).
- intros x z E D B H u Eq Dom Byte;exact(H u(eq_trans Eq E)(eq_trans Dom D)(eq_trans Byte B)).
- intros site f args Stack Here x body ls rt r z At(Bank&Previous)En Body Flow.
split;[exact(YX5 _ h h ev rec site f args M Fr Gap Stack Here x body ls rt r z At Bank En Body Flow)|].
apply(Close z(YI _ _ _ _ Body(path_mapped _ _ _ _ M At))).
destruct(Previous x eq_refl eq_refl eq_refl)as[(Prior&Rx&C)|Result];[left|now right].
destruct(YDF _ h x ev rec M Fr site f args Stack Here x body ls rt r z At(conj(proj1(proj1(proj1 Bank)))(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(_&Keys&LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
destruct(Older x z(path_mapped _ _ _ _ M At)Dom Byte(fun k I=>Keys k(in_or_app _ _ _(or_intror I)))LowW Rx)as(Rz&Cz).
split;[|exact(conj Rz(Cz C))].
pose proof(path_mapped _ _ _ _ M At)as Mx.
refine(YiTI x z bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base Before After _ _ _ Dom Byte LowW Prior).
+intros k' In;apply Keys;apply in_or_app;right;apply in_or_app;now left.
+destruct En as(vs&_&Lookup&_);rewrite(proj1 Mx)in Lookup.
exact(YbM _ 7 f((proj1(forallb_forall _ _))stack_ws f(YCc f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z r(proj1 Mx)Body).
+intros key In;destruct En as(vs&_&Lookup&_).
rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(YbM key 7 f((proj1(forallb_forall _ _))Check f(YCc f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z r(proj1 Mx)Body).
- intros x z(site&f&args&body&ls&rt&r&Writer&At&Here&En&Body&Flow)Bank Previous Keys Words.
apply(Close z(YI _ _ _ _ Body(path_mapped _ _ _ _ M(Y8 _ _ _ _ At)))).
destruct(Previous x eq_refl eq_refl eq_refl)as[(Prior&Rx&Cov)|Result];[|now right].
destruct(bool_decide(f=strlit "get_storage"))eqn:Test.
{ apply bool_decide_spec in Test;subst f;right.
pose proof(Ydb _ _ _ _(proj1 M)At)as C.
assert(Quiet:YeU(strlit "get_storage")=true)by(vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v& ->).
pose proof(YDV h x z ev rec Fr Gap Keys Words(proj1 Bank)(proj2 Bank))as Bz.
refine(YiTD G h t x z ev rec site args body ls rt o v _ _ M Fr(proj1(proj1(proj1 Bz)))Run Good At Here En Body(Get x z site args body ls rt v At Here En Body Prior Rx Cov)).
- intros u w;apply(Yvf bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns).
- intros stmt u w res Check Mu Fr0 St Action Flow0 R.
destruct(Yt0 stmt u w ev rec 5 res Check Mu Fr0 St Action Flow0)as(_&K&W).
destruct(evaluate_invariants _ _ _ _ Action)as(D&_&B&_).
exact(proj1(Older u w Mu D B(fun k I=>K k(in_or_app _ _ _(or_intror I)))W R)). }
left;destruct(YiTH h x z bs pl rows n bo arr tx log builder msg fence first ev rec kb a b site f args body ls rt r ws cache prior kbuf address lo items addr base Floor Low Before Buffer After M Links Ev Fr Kb Lo Hi All Order Writer At Here En Body Flow Bank Prior ltac:(intros ->;discriminate Test))as(Data&Step).
split;[exact Data|].
exact(Yifw bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns Sub Room Bounds sel Incl h x z ev rec kb a b site f args body ls rt r M Links Ev Fr Kb Lo Hi All Order Writer At Here En Body Flow Early ltac:(intros ->;discriminate Test)Bank Rx Cov).
Qed.
End Qccl.
Module Qccm.
Import Qaq QaT QaD.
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
Import QVT Q8D QbO8 QbOJ Qh0 QZ QT QaF Qap QdG QQ Qba Qai QJ QbR Qd3 QcUT QY QN Qat SiteTracker QG Qaz Qbz.
Import QbaA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QccY Qlp QkD QcZt Qdv QcG Qcp Qb3 Qas Qe5 Qab.
Theorem Yijr input ctxt s0 k lower sys h bs pl rows n bo arr tx log buf msg fence first ev kb ws cache prior kbuf address lo items addr base cm cell dir floor packet stop(owns sel:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in let G:=fun u=>YbK u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yav u in let P:=fun x=>YiTG x bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys(Yh guestFn_op_sload)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->w2n ws<=w2n bs ->88<=w2n ws ->lower<=clock(snd(evaluate(Yz,sys))) ->Yst ev cm kb ->Yl h ev 112=Word cm ->Yl h cm 32=Word addr ->mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart -> (forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yaj bs tx ->YuW bs tx msg cache ->w2n(YE bs)+64<=w2n arr+128 ->YbW bs tx log bo arr floor ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop b len ->owns b len) -> (forall b len,sel b len ->owns b len) ->Yga sel h ->P h ->forall x z site args body ls rt v,lreach(Yh guestFn_op_sload)h site x ->YJ site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->P x ->G x ->YfH dir(w2n arr+128) (w2n tx)sel x ->G z.
Proof.
intros builder G P D start Sys At U Pair Work WS Low Cut Safe Ptr Cell M Ev Fr Kb Fit All Order Loc Early Bounds Room Sub Incl Clear(_& (_&Ch) &_)x z site args body ls rt v Lex Here En Body(_&Pl&_&Read&_)Rx Covered.
pose proof(proj2(Yfx0 h x(fun _=>True)site args(proj1 M)Logic.I ltac:(unfold YlE;intros;exact Logic.I)Lex Here))as ->.
pose proof(YgU1 h x ev cm addr kb M Fr Ev Kb Fit Safe Ptr Cell Lex)as Target.
destruct(YfxN x addr args body ls rt(Ydb _ _ _ _(proj1 M)Lex)Target Here En)as(-> &Arg).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ Lex)Here En)as Hit.
destruct(YoN x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Pl)as(Place&Prefix).
refine(Yijg input ctxt s0 k lower sys c z bs pl rows n bo arr tx log buf msg fence first kb addr ws cache v cell dir floor packet stop owns sel D(All _ _ Hit)Early Bounds Room Low Sys(reached_trans _ _ _ _ _ _ At Hit)U Pair Work WS Prefix Place Loc Order(Yiy x c bs addr eq_refl Read)Arg Sub(Yo8 _ _ _ _ x c eq_refl Covered)_ Incl(Yvf bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop owns x c eq_refl Rx)Body Cut).
intros w q L;destruct(live_cache_unique c ws cache w q(proj1 Prefix)L)as(-> & ->).
exact(Clear ws cache(proj1 Ch)).
Qed.
End Qccm.
Module Qccn.
Import QaV QaT QaD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import QI5 QVT Q8D Qdl QFa QqS QZ QT Qag QhH Qsm QcKB QdM QaF Qap QbD Qah Qa6 Qzs Qyf QaE Qj7 Qs4 QdJ QQ Qac Qai Qdf QJ Qab Qaj Qd3 QcLN QTe QY QN Qat QG Qaz Qbz Qae Qcp.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Example load_keeps_bs:keeps_key(strlit "bs")YdE Yz=true.
Proof. vm_compute;reflexivity. Qed.
Import QfJ QWi Qccl Qccm Qlp QkD QcUT QcZt Qdv QcG Qb3 Qas QVT QhO.
Theorem Yijs input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log buf msg fence first tail l a b cell dir floor packet stop(owns sel:word 64->N->Prop):let builder:=BuilderKeyBuffer buf in let G:=fun u=>YbK u bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet(w2n stop-w2n packet) /\Yav u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->Yad s ev ->Yf9 bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail) ->Yav s ->YcA bs tx msg fence first s ev ->w2n(YE bs)+64<=w2n log ->YbW bs tx log bo arr floor ->w2n msg+176<=w2n packet -> (forall p len,Yai(YS bs pl rows n bo arr tx log builder fence first)packet stop p len ->owns p len) -> (forall p len,sel p len ->owns p len) ->Yga sel s ->YfH dir(w2n arr+128) (w2n tx)sel s ->forall g y r,reached Yz s(Yh guestFn_op_sload)g ->Yj g=Yj s ->evaluate(Yh guestFn_op_sload,g)=(r,y) ->Yah r ->G g ->qbb g ev rec y/\G y.
Proof.
intros builder G D start Site Fetch Run X Fr Gap L U P Time Buf(Owner&_&_&address&lo&prior&_&State&Fl&_)Links Target Buffer Bounds Room Sub Incl Clear Cover g y r Hit E Act Flow Init.
pose proof Bounds as(Before&JB&BA&AT&AF).
assert(After:w2n log+YP<=w2n tx)by lia.
assert(Early:w2n(YE bs)+64<=w2n arr+128)by lia.
destruct(Y7F s bs pl rows n bo arr tx log buf address msg fence first lo prior State Fl)as(items&Rows&_).
destruct(Yi3R input ctxt s0 k s ev rec bs pl rows n bo arr tx log builder msg fence first a b D Site L Owner)as(Head&_).
pose proof X as(St&_&Place).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ _ _ _ D)]).
pose proof(proj1 L)as(hp&old&fresh&warm&Hp&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yhm input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
destruct(Yje input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site Owner Key)as(_&ws&cache&WS&Work&Floor&Loc&Placed&Prefix&_).
assert(Pl:YoV s ws cache kb bs pl rows n bo arr tx log builder msg fence first)by exact(conj Placed Prefix).
rewrite Bs in B;injection B as<-.
pose proof(YfT input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(YhzZ input ctxt s0 k s t ev rec lower D U P Site Run Time St Fr Head)as Cache.
pose proof(YhzY input ctxt s0 k s t ev rec lower D U P Site Run Time St Cache)as Frames.
assert(Sk:forall p u,reached Yz s p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u R.
destruct(Ykt input ctxt s0 k s p u D Site R)as(block&B&K).
rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)load_keeps_bs R))in B.
rewrite Bs in B;injection B as<-;exact K. }
assert(LoK:88<=w2n kb)by(change sourceBase with 2701131776 in Lo;lia).
pose proof(Yu6 s bs pl rows n bo arr tx log builder msg fence first(proj1 L)Links ltac:(lia))as Ix.
destruct(YES s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Target)as(cm&addr&Ptr&Cell&Safe&Read).
destruct(Links bs tx Bs Ts)as(_&Marks&_).
assert(Re:YgC s tx)by(split;apply Marks;cbn;tauto).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mg.
pose proof(Ynt s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)E) (f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Rg.
assert(Q:qbb g ev rec g).
{ destruct(Yho s s g ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))as((Sg&_) &Bg).
exact(conj(conj Sg(fun _ _=>eq_refl))Bg). }
assert(Kg:FLOOKUP(globals g)(strlit "evm_key_buf")=Some(ValWord kb))by(rewrite(f_equal(@globals _ _)E:globals g=globals s);exact Key).
assert(Sg:forall p u,reached(Yh guestFn_op_sload)g p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))by(intros p u At;exact(Sk p u(reached_trans _ _ _ _ _ _ Hit At))).
pose proof(Frames g Hit E _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rg)as Fg.
assert(Pg:YiTG g bs pl rows n bo arr tx log builder msg fence first ws cache kb first(n2w 0)address lo items addr hp).
{ refine(conj(Yc2 s g bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After E Rows) (conj(YoN s g ws cache kb bs pl rows n bo arr tx log builder msg fence first E Pl) (conj(proj2(YgX s g tx msg E)Re)(conj(Yiy s g bs addr E Read)_)))).
exists hp;split;[change(Yn(Yj g)hp);now rewrite E|lia]. }
refine(Yijq g y bs pl rows n bo arr tx log buf msg fence first ev rec kb a b r ws cache first(n2w 0)address lo items addr hp cell dir floor packet stop owns sel Sub Room Bounds Incl Early Init(Yo8 _ _ _ _ s g E Cover)ltac:(lia)ltac:(lia)Before Buffer After Loc Pg Mg Rg(proj1(proj1(proj1(proj1 Q))))Fr Gap Kg LoK Space Sg Order Fg _ Q Act Flow).
refine(Yijr input ctxt s0 k lower s g bs pl rows n bo arr tx log buf msg fence first ev kb ws cache first(n2w 0)address lo items addr hp cm cell dir floor packet stop owns sel D Site Hit U P Work WS ltac:(lia)_ Safe _ _ Mg(proj1(proj1(proj1(proj1 Q))))Fr Kg _ Sg Order Loc Early Bounds Room Sub Incl(YiZO sel s g E Clear)Pg).
- rewrite Run;exact Time.
- change(Yl(Yj g)ev 112=Word cm);rewrite E;exact Ptr.
- change(Yl(Yj g)cm 32=Word addr);rewrite E;exact Cell.
- change(w2n hp<=scratchStart)in Lim;lia.
Qed.
End Qccn.
Module Qcco.
Import QT.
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
Import Qdl Q2r QC0 Qb1 Qan Qap QP6 QFc Qah Qf8 Qfp QQ QbF Qbc Qac Qw7 QQH QWL Qai QJ QP3 QQz QY QN Qkc QYd QG Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qca3 Qca4 Q3d Qzq QaD Qb3 Qas QcG Qcp QdZ QcZt Qlj QMy Qaz QeK QaV Qdv Qab Qb1.
Section Self.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:S=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Theorem Yijt input ctxt s0 k lower(h t:S)ev rec r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yg0 start(Yh guestFn_op_selfbalance)h ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbW bs tx log bo arr floor ->w2n(YE bs)+59<=w2n tx ->YaE h ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yd5 h bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first h ev ->G h ->evaluate(Yh guestFn_op_selfbalance,h)=(r,t) ->Yah r ->lower<=clock t ->YaE t ev rec/\G t.
Proof.
intros D start builder U P(out&Init&Path)Nib SpongePl Pl(BL&LB&BA&AT&AF)GapKey St Fr Gap Ix T Rh Body Good Low.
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
refine(Ygm3 _ h h t ev cm target r(fun x=>YaE x ev rec/\G x) (reached_root _ _)Mh Fr Range Ptr Name(fun x Q=>proj1(proj1(proj1 Q)))_ _ _(conj St Rh)Body Good).
- intros x y Eq(Stx&Rx);split.
+change(YaE(Yj y)ev rec);now rewrite Eq.
+exact(Yvf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns x y Eq Rx).
- intros stmt x y o fuel Check Mx(Stx&Rx)Step Flow.
destruct(Yt0 stmt x y ev rec fuel o Check Mx Fr(proj1 Stx)Step Flow)as(_&Keys&W).
destruct(evaluate_invariants _ _ _ _ Step)as(Dom&_&Bt&_).
split.
+assert(L:w2n(n2w 0:word 64)+8<=scratchStart)by(vm_compute;discriminate).
destruct(YYo x ev rec _ Fr Gap Stx L)as(Clear&_&Cell).
exact(proj1(Y56 stmt x y ev rec fuel o _ _ Check Mx Fr Gap Clear Cell Step Flow)).
+pose proof(proj1(proj1 Rx))as(hp&os&fs&wm&H&_&Max&_).
refine(Yi1D bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x y hp Mx Own Room Dom Bt H _ _ Rx).
*intros i I;apply Keys;apply in_or_app;now right.
*intros p Bound;apply W;exact(N.le_trans _ _ _ Bound Max).
- intros en z v Site(mid&Fee&Eq)Arg Q Get.
pose proof(Y62 h mid en ev Mh(proj1(proj1 St))Fr Fee Eq)as Outer.
pose proof Outer as(Dom&B&Keys&Words).
pose proof(proj1(proj1 St))as A;pose proof(proj1(proj1(proj1 Q)))as Ae.
pose proof(YFQ ev bs pl rows n bo arr tx log builder msg fence first h en(conj A Ix)Keys(eq_trans Ae(eq_sym A))Dom B(fun q H=>Words q(or_introl H)))as EnIx.
pose proof EnIx as(_&Live&_&Reads).
pose proof(proj2(YCl h en ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer))as Pass.
pose proof(YwL bs tx msg fence first en target(Ymd bs tx msg fence first h en target Pass Key)Reads)as Query.
assert(Phase:YH4 true en tx target).
{ destruct Query as[[L|H]|[R _]].
- left;right;exact(Yi4S en bs pl rows n bo arr tx log builder msg fence first target Live Reads L).
- left;left;exact(conj(proj1 Reads)H).
- right;exact R. }
destruct(Yft en ev rec(proj1 Q))as(sp&Sp&SpBound&Cap).
pose proof(Ya7 _ _ _ _ _ _ _ _ Site Body Get)as Time.
pose proof(reached_trans _ _ _ _ _ _ Root Site)as Hit.
pose proof(path_mapped _ _ _ _ Map Hit)as Men.
assert(High:forall x,w2n rec<=w2n x ->memory z x=memory en x)by(intros x X;exact(YKL input ctxt s0 k en z v x sp lower bs pl rows n bo arr tx log builder msg fence first D Hit Live target Phase Arg Sp ltac:(lia)ltac:(lia)U P Get ltac:(lia))).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+exact(Yua en z _(proj1 Men)Get _(or_introl eq_refl)).
+exact(Yua en z _(proj1 Men)Get _(or_intror(or_introl eq_refl))).
+exact(Yua en z _(proj1 Men)Get _(or_intror(or_intror(or_introl eq_refl)))).
+exact(Yua en z _(proj1 Men)Get _(or_intror(or_intror(or_intror eq_refl)))).
+pose proof(YK9 en z sp v Men Sp Get)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Sp]. }
pose proof(YKu en z ev rec Fr Gap Gk High(proj1 Q))as Stack.
split;[exact Stack|].
assert(O:Yg0 start(Yh guestFn_get_account)en).
{ exists out;exact(conj Init(reached_trans _ _ _ _ _ _ Path Site)). }
destruct(Ymd bs tx msg fence first h en target Pass Key)as[Sep|Created].
+refine(Yig7 _(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en z v target D U P Nib SpongePl Pl ltac:(lia)ltac:(lia)O Hit Get ltac:(lia)Room Cover Arg _(proj1(proj2 Q))(proj2(proj2 Q))).
intros call dst R L Slot.
exact(Yig9 call bs pl rows n bo arr tx log builder msg fence first dst target(YeA call bs tx msg fence first _ owns R(fun p len H=>Cover p len(or_introl H)))L GapKey Slot Sep).
+exact(YigB input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en z v target D U P Nib SpongePl Pl ltac:(lia)ltac:(lia)O Hit Get ltac:(lia)Room Cover Arg Created(proj1(proj2 Q))(proj2(proj2 Q))).
Qed.
End Self.
End Qcco.
Module Qccp.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qfa QiD QbIR QXo Qbax QbIM Qs6 Qas Qgu QZ QU Qaw Qc0 QbD Qah QrX QaV Qbo QtB QdE QQ QbF Qbu Qfx Qac Qai QJ Qab QcaB QcaA Qbj QY QN QG Qar.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem history_copy_charge input ctxt s0 k q h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(copy_prefix q)h ->Yad h ev ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n addr+8<=scratchStart ->read_watch h bs tx msg fence first addr h ->evaluate(copy_prefix q,h)=(r,t) ->Yah r ->lower<=clock t ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\read_watch h bs tx msg fence first addr t \/YA5(copy_prefix q)h ev(strlit "warm_after_charge") /\ (exists u last aa ak,reached(copy_prefix q)h q u/\mapped u/\Yad u ev/\YZ u/\ Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\read_watch h bs tx msg fence first addr u/\ Ya u(strlit "addr")(ev+n2w 240)%w/\evaluate(q,u)=(r,last) /\Yj t=Yj last).
Proof.
intros D start Root Buf Bh U P Lim Init Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
destruct(YgV5 h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)as[(Done& (K&H) &_)|(u3&l3&c&S3&M3&Buf3&B3& (K3&H3) &A3&C3&R3&F3)].
{ left;exact(conj Done(watch_operand h bs tx msg fence first addr h t Lim H Init)). }
pose proof(watch_operand h bs tx msg fence first addr h u3 Lim H3 Init)as W3.
assert(Ch:Yeo(effect_function YcN 2)Ye7=true/\ keeps_local(strlit "addr")Ye7=true/\keeps_local(strlit "acc")Ye7=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YlH _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ left;split.
2:{ exact(QcaB.watch_frame h bs tx msg fence first addr l3 t F3(QcaB.watch_stack h bs tx msg fence first addr Ye7 u3 l3 ev rec 2 _ Lim Cc M3 Fr(proj1 LF3)E Lf W3)). }
apply(Ygj h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(YOx h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ye7 2 _ Cc M3 B3 E Lf). }
pose proof(QcaB.watch_stack h bs tx msg fence first addr Ye7 u3 u4 ev rec 2 _ Lim Cc M3 Fr(proj1 LF3)E Logic.I W3)as W4.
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
split;[|exact(conj A5(conj R5 F3))].
destruct W4 as(Prev&owns&R&Tr).
destruct(YigN u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 owns R)as(Post&Keep).
split;[|exists owns;auto].
destruct Tr as(_&ptr&len&O&Cell);exact(eq_trans(Keep ptr len addr O Cell)Prev).
Qed.
End Qccp.
Module Qccq.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qfa QiD QXo Q7W QbWp QrV Qs6 Qgu QZ QT Ql5 Qi9 QbIY Qaa QbD QAb QaV Qfp Qbo QtB QQ Qbu Qfx Qhq Qx7 Qac Qaq QJ QbK Qaj QcaB QP3 QN Qkc Qdu QG QdU Qae Qak Qar.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Lemma history_copy_expand {F}(start x t o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args ls rt rv addr:let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in panSem.code start=Yi ->reached QG.entry_call start site x ->mapped x ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yad x ev ->YZ x ->QJ.entry_call x(strlit "extend_memory")args Ydm ls rt ->evaluate(Ydm,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->w2n addr+8<=scratchStart ->read_watch o bs tx msg fence first addr x ->read_watch o bs tx msg fence first addr t.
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
assert(K:forall k,List.In k Ynv ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)by(intros k I;apply Keys;cbn in I|-*;tauto).
intros Lim W;refine(watch_forward o bs tx msg fence first addr x t _(Low addr Lim)W).
intros owns G;exists owns;split;[|auto].
pose proof G as(hp&_&_&_&H&A&Max&_).
refine(YuI x t bs tx msg fence first owns hp hp G _).
constructor;[exact H| |exact A|exact(conj(N.le_refl _)Max)|apply K;cbn;tauto|apply K;cbn;tauto|exact Dom|exact Be|].
+unfold Yn;rewrite(K(strlit "heap_ptr")ltac:(cbn;tauto));exact H.
+intros q End;apply Low;exact(N.le_trans _ _ _ End Max).
Qed.
Section Window.
Context {F:Type}(h:state 64 F)(root:word 64)(stack:list(word 64))(ev rec:word 64)(tail:list(word 64*word 64))(l bs tx msg fence first addr:word 64).
Hypothesis Nest:nested_frames root stack((ev,rec)::tail).
Hypothesis Lim:w2n addr+8<=scratchStart.
Definition history_copy_end_inv(x:state 64 F):=rj_inv h ev rec tail l bs tx msg fence first x/\Yad x ev/\cellP x ev rec addr(memory h addr).
Lemma history_buffer_end(x z:state 64 F)args p ls rt r:panSem.code x=Yi ->history_copy_end_inv x ->copy_span x ev args ->QJ.entry_call x(strlit "buffer_read")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->history_copy_end_inv z.
Proof.
intros Cy(J&Buf&Cell)Span En Body Flow.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs&_&Found&_);pose proof(Yal _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(Ylq _(YkU 6)(Yh guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(YfOQ x z args p ls rt rv ev Cy En Span Buf Body)as(G&W).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
pose proof Buf as(fp&Fp&Base&Len&Cap).
destruct(Yft x ev rec(proj1(proj1 J)))as(sp&Top&_&Bound).
destruct(proj1(proj1(proj1 J)))as(_&_&_&base&ht&cap&fp0&top&_&_&_&_&_&_&_&T&Fp0&_&Le&_).
rewrite T in Top;injection Top as<-;rewrite Fp0 in Fp;injection Fp as<-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
pose proof(Yffr x z h root stack ev rec tail l bs tx msg fence first Nest J G D B Low High)as Jz.
split;[exact Jz|split].
- refine(YjP x z ev _ _ Buf).
+now rewrite G.
+intros i I;unfold Yl;apply High;unfold Yn8 in I.
pose proof Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- exact(Y1d z ev rec addr _ Lim(proj1(proj1 Jz)) (eq_trans(Low addr Lim)(proj2(proj2 Cell)))).
Qed.
Lemma history_copy_end(x z:state 64 F)r:mapped x ->history_copy_end_inv x -> (forall site args u,reached copy_guard x site u ->YJ site(strlit "buffer_read")args ->Yad u ev ->copy_span u ev args) ->evaluate(YAi,x)=(r,z) ->Yah r ->history_copy_end_inv z.
Proof.
intros M B Span Run Good.
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=history_copy_end_inv).
assert(Move:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t E D H(I&Fp&K);exact(conj(YXN h s t root stack ev rec tail l bs tx msg fence first Nest E D H I) (conj(Yem s t ev E Fp)(cellP_data s t ev rec addr _ E K))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:Yeo Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->YJ site f args ->YcR copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I&Fp&K)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
exact(history_buffer_end u y args p ls rt o(proj1(path_mapped _ _ _ _ M At)) (conj I(conj Fp K))(Span site args u At Here Fp)Entry Body Flow). }
pose proof(YvW copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
destruct(YlH _ x x z copy_guard copy_pc r(reached_root _ _)Run)as[(o&E& ->)|(y&E&S&R)].
- exact(Guard _ _(reached_root _ _)B E Lf).
- destruct(Guard _ _(reached_root _ _)B E Logic.I)as(I&Buf&K).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ M S)as My.
assert(CheckPC:Yeo(effect_function YcN 3)copy_pc=true)by(vm_compute;reflexivity).
split;[exact(YuY y z h root stack ev rec tail l bs tx msg fence first copy_pc 3 r CheckPC My Nest I R Lf)|].
split;[exact(proj2(Ytd copy_pc y z ev rec 3 r CheckPC My Fr(conj(proj1(proj1(proj1 I)))Buf)R Lf))|].
exact(Y56 copy_pc y z ev rec 3 r addr _ CheckPC My Fr Gap(proj1(YYo y ev rec addr Fr Gap(proj1(proj1 I))Lim))K R Lf).
Qed.
End Window.
End Qccq.
Module Qccr.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr Qx1 QiD QbYs Qc2K QbZ Qas QT QU QbIP Qan Qah QRI QRs Qf8 Qul QQ QbF Qba Qac Qai QJ Qec QgY Qab QcaB QcaC Q0J QY QaJ QN QG Qaz Qak Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem history_ext_watch input ctxt s0 k ex ef v lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->Yak ex bs pl rows n bo arr tx log builder msg fence first ->Ygz ex tx(YE bs) ->Yb0 ex bs tx ->Yaj bs tx ->Ya ex(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->forall origin addr,w2n(YE bs)+64<=w2n addr ->read_watch origin bs tx msg fence first addr ex ->read_watch origin bs tx msg fence first addr ef.
Proof.
intros D start At U P Time Sponge RM C Idx Order Addr Hi Fit Run origin addr Above Watch.
assert(Mode:Yet ex bs tx target)by(left;auto).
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
assert(Key:Yet en bs tx target).
{ destruct Mode as[H|(A&B)];[now left|right].
exact(conj(YJS true ex en tx target eq_refl A)(YDU ex en bs target eq_refl B)). }
destruct(Ygo en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yak en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycu ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
pose proof(YhP1(fun _ _=>True)input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia)RMen Sponge target Kp Kb Kaddr)as CacheZ.
pose proof(watch_frame origin bs tx msg fence first addr ex en eq_refl Watch)as We.
destruct We as(Front&owns&R&Tr).
pose proof(proj1(CacheZ owns R))as Rz.
pose proof(history_getter_tracked input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia)Sponge target(or_introl(or_intror(conj Hi Fit)))Kaddr(conj RMen(conj(Yj5 ex en _ _ eq_refl C)Idxen))owns R addr Tr)as Kept.
destruct(Y7I input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(Yj5 ex en _ _ eq_refl C)Idxen Order Kaddr Key Body)as(RMz&Cz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
assert(RM1:Yak u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycu z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:Ygz u1 tx(YE bs))by exact(Yj5 z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(watch_frame origin bs tx msg fence first addr last1 ef Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yir _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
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
pose proof(history_code_word en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2 C2(proj1 Order)(proj2 Order)Me2 Sk Body2)as Keep.
destruct(Keep owns(Ya0 z en2 bs tx msg fence first eq_refl owns Rz))as(R2&Words).
apply(watch_frame origin bs tx msg fence first addr last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
assert(Final:Yj last2=Yj u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _<-;reflexivity. }
apply(watch_frame origin bs tx msg fence first addr u2 last2 Final).
apply(watch_frame origin bs tx msg fence first addr z2 u2 eq_refl).
split;[|exists owns;auto].
destruct Tr as(_&ptr&len&O&Cell).
exact(eq_trans(Words ptr len addr O Above Cell)(eq_trans Kept Front)).
Qed.
End Qccr.
Module Qccs.
Import Qaj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qfa QiD QXh QbIR QMm QbIM Qas Qgu QU QoG Qaw Qan Qap Qc0 Qah QrX QaV Qbo QtB QdE QQ QbF Qbu Qfx Qac Qai Qct QJ Qab QY QN QG QMy.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qlj QkD QcZr QcG Qcp QtD Qau Qae.
Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\ Yav s/\YfH dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s/\Ya9 s ev rec.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Lemma account_frame s t:Yj t=Yj s ->Ready s ->Ready t.
Proof.
intros Same(A&St);split.
- exact(warm_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s t Same A).
- exact(YiU s t ev rec(f_equal(@Yx _)Same)St).
Qed.
Lemma Yiju(s t:S):mapped s ->memaddrs t=memaddrs s ->be t=be s -> (forall k,List.In k Yjt ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->Ya9 t ev rec ->Ready s ->Ready t.
Proof.
intros M D B Keys W St((Reg&Links&Covered) &_).
pose proof(proj1 Reg)as(hp&os&fs&wm&Ptr&_&Max&BL&TL&MF&Fst&Limit&_).
change(w2n hp<=scratchStart)in Max.
destruct(Yi1D bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s t hp M Owned Room D B Ptr Keys(fun a Bound=>W a(N.le_trans _ _ _ Bound Max))(conj Reg Links))as(Rt&Lt).
split;[split;[exact Rt|split;[exact Lt|]]|exact St].
pose proof Covered as(h&parts&records&zones&ix&P&Frozen&Areas).
assert(h=hp)by(unfold Yn in Ptr,P;rewrite Ptr in P;now injection P).
subst h.
refine(covered_step dir(w2n arr+128) (w2n tx)owns s t hp hp parts records zones ix Covered Frozen M Ptr _(N.le_refl _)D B _ _ _).
- unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr.
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros b len Pick a C;apply W.
destruct(Areas b len Pick)as(_&_&End).
unfold YD in C;clear -C End TL MF Fst Limit Max;lia.
Qed.
Lemma Yijv stmt s t fuel r:Yeo(effect_function YcN fuel)stmt=true ->mapped s ->YH ev ->evaluate(stmt,s)=(r,t) ->YaX r ->Ready s ->Ready t.
Proof.
intros Static M Fr Run Flow Init.
destruct(Yt0 stmt s t ev rec fuel r Static M Fr(proj2 Init)Run Flow)as(St&Keys&W).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(Yiju s t M D B(fun k I=>Keys k(in_or_app _ _ _(or_intror I)))W St Init).
Qed.
Lemma account_operand s t:mapped s ->YlR s t ->Ya9 t ev rec ->Ready s ->Ready t.
Proof.
intros M(G&D&B&W);apply(Yiju s t M D B);[intros;now rewrite G|exact W].
Qed.
Theorem Yijw input ctxt s0 k fb T chg(ext:bool)h t r lower root stack tail l(builder:Qas.builder_region)a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[] (panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")] (panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")] (panLang.Seq chg(panLang.Seq YxC(panLang.DecCall(if ext then strlit "code" else strlit "a")(YRe ext)(Yxh ext)[panLang.Var Local(strlit "addr")]T))))) ->Yeo(effect_function YcN 3)T=true -> (Yeo(effect_function YcN 2)chg=true/\ keeps_local(strlit "addr")chg=true/\keeps_local(strlit "c")chg=true) ->reached QG.entry_call start fb h ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Ready h ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t -> (forall en z v aa ak,reached fb h(YCV ext)en ->reached QG.entry_call start(YCV ext)en ->lower<=clock z ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en ->Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(YCV ext,en)=(Some(panSem.Return v),z) ->Ready en ->Ready z) ->Ready t.
Proof.
intros D start Shape Ct Ch Root BsR TxR MsgR Init Bh Sponge U P Run Good Low Code.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaK _ _ _ N)as((Fr&_&_) &_).
rewrite Shape in Root,Run,Code.
pose proof Run as Run0.
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(Yff1 _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)as[(Final& (_&Done) &_)|(u1&l1&_&S1&M1&B1& (_&Keep1) &_&_&R1&F1)];[exact(account_operand h t Ms Done(proj1(proj1(proj2(proj2 Final))))Init)|apply(account_frame l1 t F1)].
pose proof(account_operand h u1 Ms Keep1(proj1(proj1(proj2(proj2 B1))))Init)as Rows1.
destruct(Yff4 _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2& (_&Keep2) &_&A2&_&R2&F2);apply(account_frame l2 l1 F2).
pose proof(account_operand u1 u2 M1 Keep2(proj1(proj1(proj2(proj2 B2))))Rows1)as Rows2.
destruct(Yff2 _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)as[(Final& (_&Done) &_)|(u3&l3&c&S3&M3&B3& (_&Keep3) &_&Loc3&R3&F3)];[exact(account_operand u2 l2 M2 Done(proj1(proj1(proj2(proj2 Final))))Rows2)|apply(account_frame l3 l2 F3)].
pose proof(account_operand u2 u3 M2 Keep3(proj1(proj1(proj2(proj2 B3))))Rows2)as Rows3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YlH _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(Yijv chg u3 l3 2 _ Cc M3 Fr E Lf Rows3). }
pose proof(Yijv chg u3 u4 2 _ Cc M3 Fr E Logic.I Rows3)as Rows4.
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
assert(Rows5:Ready u5).
{ split;[|exact(proj1(proj1(proj2(proj2 B5))))].
exact(Yifr bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns u4 u5 h root stack ev rec tail l builder a b c(strlit "c")M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 BsR TxR MsgR(proj1 Rows4)). }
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
apply(account_frame last l3 Ft).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Ygj h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
pose proof(QY.reached_trans _ _ _ _ _ _ Root In)as Site.
pose proof(Code en z v aa ak In Site ltac:(lia)Ben Kaddr Body(account_frame u5 en eq_refl Rows5))as HZ.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
exact(Yijv T u6 last 3 r Ct(path_mapped _ _ _ _ Ms Next)Fr Tail Lf(account_frame z u6 eq_refl HZ)).
Qed.
End Account.
End Qccs.
Module Qcct.
Import Qct.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qfa QiD QbIR QXo Qbax QbIM Qs6 Qas Qgu QZ QU Qaw Qc0 QbD Qah QrX QaV Qbo QtB QdE QQ QbF Qbu Qfx Qac Qai QJ Qab Qbj QY QN QG Qar.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qccs Qlj QkD QcZr QcG Qcp.
Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\ Yav s/\YfH dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s/\Ya9 s ev rec.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Theorem Yijx input ctxt s0 k q h t r lower root stack tail l(builder:builder_region)a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(copy_prefix q)h ->Yad h ev ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->Ready h ->evaluate(copy_prefix q,h)=(r,t) ->Yah r ->lower<=clock t ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\Ready t \/YA5(copy_prefix q)h ev(strlit "warm_after_charge") /\ (exists u last aa ak,reached(copy_prefix q)h q u/\mapped u/\Yad u ev/\YZ u/\ Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\Ready u/\ Ya u(strlit "addr")(ev+n2w 240)%w/\evaluate(q,u)=(r,last) /\Yj t=Yj last).
Proof.
intros D start Root Buf Bh U P BsR TxR MsgR Init Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
destruct(YgV5 h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)as[(Done& (K&H) &_)|(u3&l3&c&S3&M3&Buf3&B3& (K3&H3) &A3&C3&R3&F3)].
{ left;exact(conj Done(account_operand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room h t Ms H(proj1(proj1(proj2(proj2 Done))))Init)). }
pose proof(account_operand bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room h u3 Ms H3(proj1(proj1(proj2(proj2 B3))))Init)as W3.
assert(Ch:Yeo(effect_function YcN 2)Ye7=true/\ keeps_local(strlit "addr")Ye7=true/\keeps_local(strlit "acc")Ye7=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YlH _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ left;split.
2:{ exact(account_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec l3 t F3(Yijv bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room Ye7 u3 l3 2 _ Cc M3 Fr E Lf W3)). }
apply(Ygj h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(YOx h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ye7 2 _ Cc M3 B3 E Lf). }
pose proof(Yijv bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room Ye7 u3 u4 2 _ Cc M3 Fr E Logic.I W3)as W4.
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
split;[|exact(conj A5(conj R5 F3))].
split;[|exact(proj1(proj1(proj2(proj2 B5))))].
exact(Yifr bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns u4 u5 h root stack ev rec tail l builder a b c(strlit "acc")M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 BsR TxR MsgR(proj1 W4)).
Qed.
End Account.
End Qcct.
Module Qccu.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD QT Ql5 Qi9 QbD QAb Qfp QQ Qbu Qhq QJ QN Qdu QG Qar.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qccs Qct Qev Qag Qb5 Qlj QkD QcZr QcG Qcp.
Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\ Yav s/\YfH dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s/\Ya9 s ev rec.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Lemma Yijy(start x t o:S)root stack tail l(builder:Qas.builder_region)a b args ls rt rv:let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in panSem.code start=Yi ->reached QG.entry_call start site x ->mapped x ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yad x ev ->YZ x ->QJ.entry_call x(strlit "extend_memory")args Ydm ls rt ->evaluate(Ydm,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->Ready x ->Ready t.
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
assert(K:forall k,List.In k Ynv ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)by(intros k I;apply Keys;cbn in I|-*;tauto).
intros W;refine(Yiju bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room x t M Dom Be _ Low(proj1 Sz)W).
intros key I;apply in_app_or in I as[A|[<-|[<-|[]]]].
- exact(K key A).
- refine(Yao(strlit "bal_accounts")Yht _(Ydm,u)(proj1 M)_ _ _ Body);vm_compute;reflexivity.
- refine(Yao(Yag false)Yht _(Ydm,u)(proj1 M)_ _ _ Body);vm_compute;reflexivity.
Qed.
End Account.
End Qccu.
Module Qccv.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qfa QiD QXo Q7W QbWp QrV Qs6 Qgu QZ QT Ql5 QbIY Qaa QbD QaV Qfp Qbo QtB QQ Qbu Qfx Qac Qaq QJ QbK Qaj QN Qkc QG QdU Qak.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import HostMemory.
Import Qccs Qct SiteTracker Qdx QbK.
Import Qlj QkD QcZr QcG Qcp.
Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\ Yav s/\YfH dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s/\Ya9 s ev rec.
Hypothesis Owned:owns packet bytes.
Hypothesis Room:w2n msg+176<=w2n packet.
Context(h:S)(root:word 64)(stack:list(word 64))(tail:list(word 64*word 64))(l:word 64).
Hypothesis Nest:nested_frames root stack((ev,rec)::tail).
Definition copy_end_ready(x:S):=rj_inv h ev rec tail l bs tx msg fence first x/\Yad x ev/\Ready x.
Lemma Yijz(x z:S)args p ls rt r:mapped x ->copy_end_ready x ->copy_span x ev args ->QJ.entry_call x(strlit "buffer_read")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->copy_end_ready z.
Proof.
intros Mx(J&Buf&Cell)Span En Body Flow;pose proof(proj1 Mx)as Cy.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs&_&Found&_);pose proof(Yal _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(Ylq _(YkU 6)(Yh guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(YfOQ x z args p ls rt rv ev Cy En Span Buf Body)as(G&W).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
pose proof Buf as(fp&Fp&Base&Len&Cap).
destruct(Yft x ev rec(proj1(proj1 J)))as(sp&Top&_&Bound).
destruct(proj1(proj1(proj1 J)))as(_&_&_&base&ht&cap&fp0&top&_&_&_&_&_&_&_&T&Fp0&_&Le&_).
rewrite T in Top;injection Top as<-;rewrite Fp0 in Fp;injection Fp as<-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
pose proof(Yffr x z h root stack ev rec tail l bs tx msg fence first Nest J G D B Low High)as Jz.
split;[exact Jz|split].
- refine(YjP x z ev _ _ Buf).
+now rewrite G.
+intros i I;unfold Yl;apply High;unfold Yn8 in I.
pose proof Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- exact(Yiju bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room x z Mx D B ltac:(intros;now rewrite G)Low(proj1(proj1(proj1 Jz)))Cell).
Qed.
Lemma Yik0(x z:S)r:mapped x ->copy_end_ready x -> (forall site args u,reached copy_guard x site u ->YJ site(strlit "buffer_read")args ->Yad u ev ->copy_span u ev args) ->evaluate(YAi,x)=(r,z) ->Yah r ->copy_end_ready z.
Proof.
intros M B Span Run Good.
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=copy_end_ready).
assert(Move:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E D H(I&Fp&K);pose proof(YXN h s t root stack ev rec tail l bs tx msg fence first Nest E D H I)as It;exact(conj(YXN h s t root stack ev rec tail l bs tx msg fence first Nest E D H I) (conj(Yem s t ev E Fp)(Yiju bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room s t Ms D H ltac:(intros;now rewrite(f_equal snd E:globals t=globals s))ltac:(intros;now rewrite(f_equal fst E:memory t=memory s)) (proj1(proj1(proj1 It)))K))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:Yeo Allow copy_guard=true)by(vm_compute;reflexivity).
set(Lift:=fun y:S=>exists u,mapped u/\P u/\Yx y=Yx u/\memaddrs y=memaddrs u/\be y=be u).
assert(Shift:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->Lift u ->Lift v).
{ intros u v E D B0(w&Mw&Pw&Ew&Dw&Bw);exists w;rewrite E,D,B0;auto. }
assert(Extract:forall u,Lift u ->P u).
{ intros u(w&Mw&Pw&Ew&Dw&Bw);exact(Move w u Mw Ew Dw Bw Pw). }
assert(Calls:forall site f args,Allow f=true ->YJ site f args ->YcR copy_guard x Lift site f args).
{ intros site f args A Here u p ls rt o y At L Entry Body Flow.
destruct(Extract u L)as(I&Fp&K).
unfold Allow in A;apply bool_decide_spec in A;subst f.
pose proof(path_mapped _ _ _ _ M At)as Mu.
exists y;split;[exact(YI _ _ _ _ Body Mu)|split;[|auto]].
exact(Yijz u y args p ls rt o Mu(conj I(conj Fp K))(Span site args u At Here Fp)Entry Body Flow). }
assert(Guard:forall r t,P x ->evaluate(copy_guard,x)=(r,t) ->YaX r ->P t).
{ intros o t Px E Flow;apply Extract.
exact(YvW copy_guard x Lift Shift Allow Calls M copy_guard Check x o t(reached_root _ _)(ex_intro _ x(conj M(conj Px(conj eq_refl(conj eq_refl eq_refl)))))E Flow). }
destruct(YlH _ x x z copy_guard copy_pc r(reached_root _ _)Run)as[(o&E& ->)|(y&E&S&R)].
- exact(Guard _ _ B E Lf).
- destruct(Guard _ _ B E Logic.I)as(I&Buf&K).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ M S)as My.
assert(CheckPC:Yeo(effect_function YcN 3)copy_pc=true)by(vm_compute;reflexivity).
split;[exact(YuY y z h root stack ev rec tail l bs tx msg fence first copy_pc 3 r CheckPC My Nest I R Lf)|].
split;[exact(proj2(Ytd copy_pc y z ev rec 3 r CheckPC My Fr(conj(proj1(proj1(proj1 I)))Buf)R Lf))|].
exact(Yijv bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns ev rec Owned Room copy_pc y z 3 r CheckPC My Fr R Lf K).
Qed.
End Account.
End Qccv.
Module Qccw.
Import QcaF QV9 Qccr Qcw Qdv Qba Qaz Qzq Qb5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD Qas QU Qan Qaa Qap Qah QQ QbF Qbu Qac Qai Qct QJ Qab QN Qkc QG Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qlj QkD QcZr QcG Qcp Qae.
Import Qij Qa4 QaD Qb3 QdZ QkY Qan Qah QT.
Local Abbreviation getter:=(Yh guestFn_ext_code_of).
Example external_index_key:call_global_check(Yag false) (enabled(YHB(Yag false)))getter=true.
Proof. vm_compute;reflexivity. Qed.
Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\ Yav s/\YfH dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s/\Ya9 s ev rec.
Theorem Yik1 input ctxt s0 k lower h root stack tail l aa ak en z v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbW bs tx log bo arr floor ->Yaj bs tx ->w2n(YE bs)+64<=w2n arr+128 ->Yg0 start getter en ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->reached QG.entry_call start getter en ->lower<=clock z ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak en ->Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(getter,en)=(Some(panSem.Return v),z) ->Ready en ->Ready z.
Proof.
intros D start U P Nib Sponge Pl Bounds Order Early O Room Sub Site Time Ben Kaddr Body((Reg&Links&Covered) &St).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Ben as(N&Ien&_&Ix&_).
destruct(YaK _ _ _ N)as((Fr&_&_) &_).
destruct(Yft en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(YigQ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Sub Room Bounds input ctxt s0 k en z v lower _ D O U P Time Nib Sponge Pl Early Kaddr Hi Fit Body(conj Reg Links))as(Rz&Lz).
destruct Ix as(RM&Cache&Idx).
pose proof(proj1 Order)as Above.
split;[split;[exact Rz|split;[exact Lz|]]|].
- pose proof Covered as(hp&parts&records&zones&ix&Ptr&Frozen&Areas).
pose proof(proj1 Reg)as(h0&os&fs&wm&H&_&Max&_).
assert(h0=hp)by(unfold Yn in Ptr,H;rewrite Ptr in H;now injection H).
subst h0.
destruct(Yie getter en z(w2n hp)v(proj1 M)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity) (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Body)as(top&End&Grow&_).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
refine(covered_step dir(w2n arr+128) (w2n tx)owns en z hp top parts records zones ix Covered Frozen M Ptr End Grow Dom Byte _ _ _).
+destruct Frozen as(_& (_&Name&_) &_).
destruct(proj2 Rz)as(? & ? & ? & ? & ? & ? & ? &_& (_&NameZ&_) &_).
now rewrite Name,NameZ.
+exact(YbU _ _(Yoh _)_ external_index_key en z _(proj1 M)Body).
+intros b len Pick a C.
destruct(Areas b len Pick)as(Own&Low&_).
pose proof C as(LowA&_).
refine(proj1(history_ext_watch input ctxt s0 k en z v lower bs pl rows n bo arr tx log _ msg fence first _ D Site U P Time ltac:(lia)RM Cache Idx Order Kaddr Hi Fit Body en a ltac:(lia)_)).
split;[reflexivity|exists owns;split;[exact(proj1 Reg)|split;[lia|exists b,len;auto]]].
- pose proof(YffH input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log _ msg fence first _ D Site U P Time ltac:(lia)N Ien RM Cache Idx Order Kaddr Hi Fit Body)as Iz.
exact(proj1(proj1(proj1 Iz))).
Qed.
End Account.
End Qccw.
Module Qccx.
Import Qzq Qb5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr QiD Qas QU Qan Qaa Qap Qah Qf8 QQ QbF Qbu Qac Qai Qct QJ Qab Q0J QN Qkc QG Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qlj QkD QcZr QcG Qcp Qae.
Import Qca3 QP6 Qij Qa4 QaD Qb3 QdZ QkY Qan Qah QT.
Local Abbreviation getter:=(Yh guestFn_get_account).
Example getter_index_key:call_global_check(Yag false) (enabled(YHB(Yag false)))getter=true.
Proof. vm_compute;reflexivity. Qed.
Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\ Yav s/\YfH dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s/\Ya9 s ev rec.
Theorem Yik2 input ctxt s0 k lower h root stack tail l aa ak en z v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->w2n bs<=w2n arr+128 ->Yg0 start getter en ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->reached QG.entry_call start getter en ->lower<=clock z ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak en ->Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(getter,en)=(Some(panSem.Return v),z) ->Ready en ->Ready z.
Proof.
intros D start U P Nib Sponge Pl Floor Arr Base O Room Sub Site Time Ben Kaddr Body((Reg&Links&Covered) &St).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Ben as(N&Ien&_&Ix&_).
destruct(YaK _ _ _ N)as((Fr&_&_) &_).
destruct(Yft en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(Yig8 getter(or_intror(or_introl eq_refl))input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en z v _ D U P Nib Sponge Pl Floor Arr O Site Body Time Room Sub Kaddr Hi Fit Reg Links)as(Rz&Lz).
split;[split;[exact Rz|split;[exact Lz|]]|].
- pose proof Covered as(hp&parts&records&zones&ix&Ptr&Frozen&Areas).
pose proof(proj1 Reg)as(h0&os&fs&wm&H&_&Max&_).
assert(h0=hp)by(unfold Yn in Ptr,H;rewrite Ptr in H;now injection H).
subst h0.
destruct(YfYp en z(w2n hp)v(proj1 M) (ex_intro _ hp(conj Ptr(conj(N.le_refl _)Max)))Body)as(top&End&Grow&_).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
refine(covered_step dir(w2n arr+128) (w2n tx)owns en z hp top parts records zones ix Covered Frozen M Ptr End Grow Dom Byte _ _ _).
+destruct Frozen as(_& (_&Name&_) &_).
destruct(proj2 Rz)as(? & ? & ? & ? & ? & ? & ? &_& (_&NameZ&_) &_).
now rewrite Name,NameZ.
+exact(YbU _ _(Yoh _)_ getter_index_key en z _(proj1 M)Body).
+intros b len Pick a C.
destruct(Areas b len Pick)as(Own&Low&_).
apply(history_getter_tracked input ctxt s0 k en z v lower bs pl rows n bo arr tx log _ msg fence first D Site U P Body Time ltac:(lia)_(or_introl(or_intror(conj Hi Fit)))Kaddr Ix owns(proj1 Reg)a).
split;[destruct C;lia|exists b,len;auto].
- assert(Key:Yet en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(Ygo en bs tx _(proj2(proj2 Ix))Key)as(Kp&Kb).
pose proof(YQF input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log _ msg fence first sp D Site U P Body Time N Ien(proj1(proj2(proj1(proj2(proj2 Ben)))))ltac:(lia)_ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
exact(proj1(proj1(proj1 Iz))).
Qed.
End Account.
End Qccx.
Module Qccy.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QiD QXo QbIX QbTO QbTT QbTU Q7W QbZC Qas QZ QT QU Qkq QoG Qi9 QV9 Qan Qaa QbD Qah QaV Qfp Qj7 QYc QQ QbF Qba Qbu Qac Qai Qaq QJ Qaj Qbj QY QN QG QdU Qaz Qak Qar Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qcct Qccu Qccv Qct Qas Qccw QV9 Qdv Qba Qaz Qzq Qaj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD Qas QU Qkq QoG Qan Qaa Qap Qah QaV QQ QbF Qbu Qac Qai Qct QJ Qab QY QN QG Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import Qlj QkD QcZr QcG Qcp.
Import QaD Qb3 QdZ QkY Qan Qah QT Qccx Qccs.
Section Account.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(stop:word 64)(owns:word 64->N->Prop).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Let Active:=fun s:S=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\ Yav s/\YfH dir(w2n arr+128) (w2n tx)owns s.
Variables ev rec:word 64.
Let Ready:=fun s:S=>Active s/\Ya9 s ev rec.
Theorem Yik3 input ctxt s0 k lower h root stack tail l aa ak fb z0 r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->YbW bs tx log bo arr floor ->Yaj bs tx ->w2n(YE bs)+64<=w2n arr+128 ->Yg0 start fb h ->w2n msg+176<=w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->fb=Yh guestFn_op_extcodecopy ->YeD h ->Yad h ev ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak h ->evaluate(fb,h)=(r,z0) ->Yah r ->lower<=clock z0 ->Ready h ->Ready z0.
Proof.
intros D start U P Nib Sp Pl Bounds Order Early(out&Init&Path)Room Sub ->Copy Buf Bh Run Good Low Rh.
pose proof(QY.reached_trans _ _ _ _ _ _ Init Path)as Root.
set(fb:=Yh guestFn_op_extcodecopy)in*.
set(builder:=BuilderKeyBuffer buf)in*.
assert(Sponge:w2n YG<=w2n bs)by lia.
assert(Own:owns packet(w2n stop-w2n packet))by(apply Sub;right;auto).
assert(B:owns bs 80)by(apply Sub;left;left;left;left;auto).
assert(T:owns tx 72)by(apply Sub;left;left;right;auto).
assert(Fn:owns fence(w2n first-w2n fence))by(apply Sub;left;right;auto).
pose proof Bh as(N&_).
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
destruct(Yijx bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns ev rec Own Room input ctxt s0 k Ytf h z0 r lower root stack tail l builder aa ak D Root Buf Bh U P B T Fn Rh Run Good Low)as[Done|(Warm&x&last&a1&b1&S&M&Bf&Ba&Bx&WatchX&Addr&Rx&F)].
{ exact(proj2 Done). }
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
pose proof(Yijy bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns ev rec Own Room start x y h root stack tail l builder a1 b1 _ ls0 rt0 rv C Hit M Bx Bf Ba Ent Eval WatchX)as WatchY.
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
assert(FnCode:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),FnCode in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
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
pose proof(reached_trans _ _ _ _ _ _ Root In)as CodeSite.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run Body)as Ct.
pose proof(proj1(proj2 Ben))as Jen.
pose proof(YffH input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w D CodeSite U P ltac:(lia)Sponge N Jen RM CodeCache Idx Order Kaddr Hi Fit Body)as Jz.
pose proof(YgRs input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w D CodeSite U P ltac:(lia)Sponge N Jen RM CodeCache Idx Order Kaddr Hi Fit Body)as HighZ.
assert(Q:qbb h ev rec en)by exact(conj(conj(proj1(proj1 Jen))(proj2(proj2 Jen)))Buf5).
destruct(Yi3x input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D CodeSite U P ltac:(lia)Sponge Fr Gap Q RM Idx Order Kaddr(or_introl(conj Hi Fit))Body)as((_&Bz) &_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
assert(Code:YA5 fb h ev(strlit "ext_code_of")).
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(Yh guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yl;apply HighZ.
rewrite Yq by(change(dimword 64)with 18446744073709551616;intuition lia);lia. }
pose proof(account_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns ev rec y en Frame WatchY)as WatchEn.
assert(O:Yg0 start(Yh guestFn_ext_code_of)en).
{ exists out;exact(conj Init(reached_trans _ _ _ _ _ _ Path In)). }
pose proof(Yik1 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ev rec input ctxt s0 k lower h root stack tail l a1 b1 en z v D U P Nib Sp Pl Bounds Order Early O Room Sub CodeSite ltac:(lia)Ben Kaddr Body WatchEn)as WatchZ.
pose proof(path_mapped _ _ _ _ Ms Root)as Mh.
assert(Span:forall site args w,reached copy_guard u site w ->YJ site(strlit "buffer_read")args ->Yad w ev ->copy_span w ev args).
{ intros site args w Here AtCall Bw.
exact(Y9I h ev rec Mh Fr Gap(proj1(proj1(proj1(proj2 Bh))))Buf Copy h eq_refl(YgEQ h ev(proj1 Mh)Warm Code)u Next site args w Here AtCall Bw). }
destruct(Yik0 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns ev rec Own Room h root stack tail l N u fin r(path_mapped _ _ _ _ Mh Next) (conj(Ykm z u h root stack ev rec tail l bs tx msg fence first N eq_refl Jz)(conj Bz(account_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns ev rec z u eq_refl WatchZ)))Span Tail Good)as(_&_&Field).
exact(account_frame bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns ev rec fin z0(eq_trans F Ft)Field).
Qed.
End Account.
End Qccy.
Module Qccz.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QiD QXo QbIX QbTO QbTT QbTU Q7W QbZC Qas QZ QT QU Qkq QoG Qi9 QV9 Qan Qaa QbD Qah QaV Qfp QtB Qj7 QYc QQ QbF Qba Qbu Qac Qai Qaq QJ Qaj QcaB Qccp Qccq Qccr QP3 Qbj QY QN QG QdU Qaz Qak Qar Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem history_copy_handler input ctxt s0 k h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let fb:=Yh guestFn_op_extcodecopy in reached QG.entry_call start fb h ->YeD h ->Yaj bs tx ->Yad h ev ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n(YE bs)+64<=w2n addr ->w2n addr+8<=scratchStart ->read_watch h bs tx msg fence first addr h ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t ->rj_inv h ev rec tail l bs tx msg fence first t/\cellP t ev rec addr(memory h addr).
Proof.
intros D start fb Root Ready Order Buf Bh Sponge U P Above Lim Init Run Good Low.
pose proof Bh as(N&_).
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
destruct(history_copy_charge input ctxt s0 k Ytf h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr D Root Buf Bh U P Lim Init Run Good Low)as[Done|(Warm&x&last&a1&b1&S&M&Bf&Ba&Bx&WatchX&Addr&Rx&F)].
{ exact(conj(proj1(proj2(proj1 Done)))(Y1d t ev rec addr _ Lim(proj1(proj1(proj1(proj2(proj1 Done)))))(proj1(proj2 Done)))). }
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
pose proof(history_copy_expand start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv addr C Hit M Bx Bf Ba Ent Eval Lim WatchX)as WatchY.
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
pose proof(reached_trans _ _ _ _ _ _ Root In)as CodeSite.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run Body)as Ct.
pose proof(proj1(proj2 Ben))as Jen.
pose proof(YffH input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w D CodeSite U P ltac:(lia)Sponge N Jen RM CodeCache Idx Order Kaddr Hi Fit Body)as Jz.
pose proof(YgRs input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w D CodeSite U P ltac:(lia)Sponge N Jen RM CodeCache Idx Order Kaddr Hi Fit Body)as HighZ.
assert(Q:qbb h ev rec en)by exact(conj(conj(proj1(proj1 Jen))(proj2(proj2 Jen)))Buf5).
destruct(Yi3x input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D CodeSite U P ltac:(lia)Sponge Fr Gap Q RM Idx Order Kaddr(or_introl(conj Hi Fit))Body)as((_&Bz) &_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
assert(Code:YA5 fb h ev(strlit "ext_code_of")).
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(Yh guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yl;apply HighZ.
rewrite Yq by(change(dimword 64)with 18446744073709551616;intuition lia);lia. }
pose proof(QcaB.watch_frame h bs tx msg fence first addr y en Frame WatchY)as WatchEn.
pose proof(history_ext_watch input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first _ D CodeSite U P ltac:(lia)Sponge RM CodeCache Idx Order Kaddr Hi Fit Body h addr Above WatchEn)as WatchZ.
pose proof(Y1d z ev rec addr _ Lim(proj1(proj1 Jz)) (proj1 WatchZ))as Cz.
pose proof(path_mapped _ _ _ _ Ms Root)as Mh.
assert(Span:forall site args w,reached copy_guard u site w ->YJ site(strlit "buffer_read")args ->Yad w ev ->copy_span w ev args).
{ intros site args w Here AtCall Bw.
exact(Y9I h ev rec Mh Fr Gap(proj1(proj1(proj1(proj2 Bh))))Buf Ready h eq_refl(YgEQ h ev(proj1 Mh)Warm Code)u Next site args w Here AtCall Bw). }
destruct(history_copy_end h root stack ev rec tail l bs tx msg fence first addr N Lim u fin r(path_mapped _ _ _ _ Mh Next) (conj(Ykm z u h root stack ev rec tail l bs tx msg fence first N eq_refl Jz)(conj Bz Cz))Span Tail Good)as(Last&_&Field).
exact(conj(Ykm fin t h root stack ev rec tail l bs tx msg fence first N(eq_trans F Ft)Last) (cellP_data fin t ev rec addr _(f_equal(@Yx _) (eq_trans F Ft))Field)).
Qed.
End Qccz.
Module Qcd0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import QiD QbZ QbTN QeY QdM Qan QaF Qah QtB QdJ QQ QbF Qbu Qbc QeU Qac Qai QJ QcaB QP3 QQz Qey QY QN QJ8 QG QV9 Qccr Qaz Qba Qaa Qad.
Import BBCopy QaG Qab QbD Qccz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.
Theorem history_account_cell input ctxt s0 k s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in((op=49 \/op=63 \/op=59) \/op=60) ->(op=60 ->YeD s) ->Yad s ev ->reached QG.entry_call start Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n bs ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yff s bs pl rows n bo arr tx log builder msg fence first ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->Yaj bs tx ->forall addr,w2n(YE bs)+64<=w2n addr ->w2n addr+8<=scratchStart ->read_watch s bs tx msg fence first addr s ->memory t addr=memory s addr.
Proof.
intros D start Kind Copy Buf At U V Floor N X0 R0 Ix L Fetch Call Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1 X0)as St.
pose proof(YcS s ev rec St)as Lo.
intros Order addr Above Lim Watch.
destruct(YYo s ev rec addr Fr Gap St Lim)as(_&Hand&_).
assert(Byte:List.In op YDf)by(destruct Kind as[[->|[->| ->]]| ->];cbn;auto 8).
refine(YZu Yz s s t ev rec op addr Byte(reached_root _ _)Fetch Ms Fr Gap Lo Hand _ Call).
intros h y r Site Eq Run Good.
pose proof(QY.reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(Ya7 _ _ _ _ _ _ _ _ Site Call Run)as Ty0.
assert(Ty:lower<=clock y)by lia.
destruct(Ygj s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq(conj N(conj(conj X0(conj R0(fun _ _=>eq_refl)))(conj(conj(proj1 St)L)Ix))))as(_& (X&R&_) &LF&Ih).
assert(Bh:Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h)by exact(conj N(conj(conj X(conj R(fun _ _=>eq_refl)))(conj LF Ih))).
assert(Init:read_watch h bs tx msg fence first addr h).
{ destruct Watch as(_&owns&Rw&Tr).
split;[reflexivity|exists owns;exact(conj(Ya0 s h bs tx msg fence first Eq owns Rw)Tr)]. }
destruct Kind as[Kind| ->].
2:{ pose proof(Copy eq_refl)as Ready.
assert(BufH:Yad h ev)by(change(Yad(Yj h)ev);rewrite Eq;exact Buf).
assert(Rh:YeD h).
{ intros child A;change(YzO(memory(Yj h))child=true);rewrite Eq.
apply Ready;change(YF(Yj s)child);rewrite<-Eq;exact A. }
rewrite<-(f_equal(@memory _ _)Eq:memory h=memory s).
exact(proj2(history_copy_handler input ctxt s0 k h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr D Visit Rh Order BufH Bh Floor U V Above Lim Init Run Good Ty)). }
assert(I:rj_inv h ev rec tail l bs tx msg fence first y).
{ destruct Kind as[->|[->| ->]].
*exact(Yfer input ctxt s0 k h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Visit Bh Floor U V Run Good Ty).
*exact(Yfeq input ctxt s0 k h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Visit Bh Floor U V Run Good Ty).
*exact(YffM input ctxt s0 k h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Order Visit Bh Floor U V Run Good Ty).
}
refine(Y1d y ev rec addr _ Lim(proj1(proj1 I))_).
transitivity(memory h addr);[|exact(f_equal(fun x=>memory x addr)Eq)].
destruct Kind as[->|[->| ->]].
- refine(proj1(history_account_tail input ctxt s0 k _ YBD Yka false h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr D op_balance_shape(proj1 account_tails_checked)YzL Visit Lim Init Bh Floor U V Run Good Ty _)).
intros Bad;discriminate Bad.
- refine(proj1(history_account_tail input ctxt s0 k _ QiD.hash_tail Yka false h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr D op_extcodehash_shape(proj2 account_tails_checked)YzL Visit Lim Init Bh Floor U V Run Good Ty _)).
intros Bad;discriminate Bad.
- refine(proj1(history_account_tail input ctxt s0 k _ size_tail YAy true h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b addr D op_extcodesize_shape(proj1 size_checks) (proj2 size_checks)Visit Lim Init Bh Floor U V Run Good Ty _)).
intros _ en z v aa ak Hit TimeZ Ben Kaddr Body We.
destruct Ben as(_&Ien&_& (RM&Cache&Idx) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
split.
+pose proof(YffH input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first _ D Hit U V TimeZ Floor N Ien RM Cache Idx Order Kaddr Hi Fit Body)as Iz.
exact(proj1(proj1(proj1 Iz))).
+exact(history_ext_watch input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first _ D Hit U V TimeZ Floor RM Cache Idx Order Kaddr Hi Fit Body h addr Above We).
Qed.
End Qcd0.
Module Qte.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QfY QeJ QcE QaF Qcm FrameIterationWork Qa3 QbS Qam Qbp QaP QaH QkJ Qay Qb4 QJ QN Qao Qr6.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import QY QdL QgQ Qb1 Qap QG.
Definition YyB {F}(Live:state 64 F->Prop)(s a b:state 64 F)lower:=exists pre pc,let y:=Yku(dec_clock pre)b pc in Qbp.driver_prefix s pre/\live_history Live s pre/\ Yam Yap pre=true/\evaluate(YR,dec_clock pre)=(None,y) /\ Yam Yap y=true/\lower<clock y/\ a=Ybp(YaZ(dec_clock pre))pc/\ eval(dec_clock pre)(Ybc(strlit "ev")0)=Some pc/\ forall j,~YbS(dec_clock pre)y j.
Lemma Yik4(start head a b:state 64 HostMemory.HostMemory)Live lower(op:word 8)byte precondition:reached QG.entry_call start driver head -> (forall x,live_history Live head x ->Yam Yap x=true ->lower+1<=clock x ->Yb4 start x) ->dispatch_ready byte precondition start(lower+1) ->YyB Live head a b lower ->reached driver head Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye6 a op ->List.In(w2n op)Yf2 ->evaluate(Yz,a)=(None,b) ->w2n op=byte ->forall ev rec,YaE a ev rec ->YH ev ->w2n rec+104<=w2n ev ->precondition a ev rec.
Proof.
intros Root Heads Ready(x&pc&Prefix&Past&On&Run&Again&Time& -> &Pc&NC)Site Fetch No Writer Body Byte ev rec Ex Fr Gap.
set(y:=Yku(dec_clock x)b pc)in*.
destruct(Yaz YA YR(dec_clock x))as(j&W).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(YBk(dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(Yw5 _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
refine(Ready head x y j Root Prefix On Run Again ltac:(lia) (Heads x Past On ltac:(lia))W pc b op AS(NC j)N1 N2 _ NK Pc(reached_trans _ _ _ _ _ _ Root Site)Body eq_refl Fetch Byte ev rec Ex Fr Gap).
intros[I _];contradiction.
Qed.
End Qte.
Module Qcd1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QfL QU QaF FrameIterationWork QQ QaH Qac Qb4 QJ QcG QkS QN Qae Qby Qcp.
Import Qbp Qb7 QaP Qa3 QbS QkJ QaC Qct Qaf Qab Qad Qap QgQ Qlj Qcj Qe9 Qtx QoW Qau Qa9 Ql7 QdO Qat Qb5 QkD Qte QcTc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 F=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let L:=fun s=>G s/\Ycs s.
Let Limit:=fun x:state 64 F=>YfH dir(w2n arr+128) (w2n tx)sel x.
Let Keep:=fun x y:state 64 F=>exists hp parts records zones index,Yn x hp/\w2n hp<=w2n Yy/\ Yr9 x dir(w2n tx)parts records zones index/\ (forall b len,(sel b len/\w2n arr+128<=w2n b/\w2n b+len<=w2n tx) ->forall a,YD b len a ->memory y a=memory x a).
Lemma older_read_keep(x y:state 64 F)hp:L x ->Limit x ->Yn x hp ->w2n hp<=w2n Yy -> (forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->Keep x y.
Proof.
intros Live Bound H Max Words.
destruct Bound as(h&parts&records&zones&index&Ptr&Frozen&Span).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
pose proof(proj1(proj1(proj1 Live)))as(top&_&_&_&P&_&_&_&T&Fm&M&End&_).
unfold Yn in P;rewrite H in P;injection P as<-.
intros b len(_&_&Stop)a[Lo Hi];apply Words;lia.
Qed.
Definition history_read_sites(s:state 64 F)lower:= (forall a b,reached driver s Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower<clock b ->Yd4 L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b) /\ (forall a b(op:word 8),YyB L s a b lower ->reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye6 a op ->evaluate(Yz,a)=(None,b) ->lower<clock b ->Yd4 L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b).
Lemma read_keep_same(x y a b:state 64 F):Yj a=Yj x ->Yj b=Yj y ->Keep a b ->Keep x y.
Proof.
intros E D(hp&parts&records&zones&index&H&Max& (h&Dir&Reads&Name&Ready) &Words).
exists hp,parts,records,zones,index.
split;[change(Yn(Yj x)hp);now rewrite<-E|split;[exact Max|split]].
- exists h;split;[exact(YuX a x h dir parts records zones(eq_sym E)Dir)|].
change(Y9y(Yj x)h dir parts records zones(w2n tx) /\ FLOOKUP(globals(Yj x))(Yag false)=Some(ValWord(Yo index)) /\ YaB(Yj x)h index).
rewrite<-E;auto.
- intros base len Piece addr In.
change(memory(Yj y)addr=memory(Yj x)addr);rewrite<-E,<-D.
exact(Words base len Piece addr In).
Qed.
Definition history_observed_step(s:state 64 F)lower:=forall x y,Qbp.driver_prefix s x ->live_history L s x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<clock y ->L x ->L y ->Limit x ->Keep x y.
Theorem history_observed_from_sites(s:state 64 F)lower:mapped s ->history_read_sites s lower ->history_observed_step s lower.
Proof.
intros M(Finish&Other)pre y Prefix History On0 Iter On Cut Old Next Bound.
assert(Gf:forall x y0,Yj y0=Yj x ->G x ->G y0).
{ intros x y0 E(R&W);split;[exact(YgR x y0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
exact(Ycc x y0 E W). }
assert(Lf:forall x y0,Yj y0=Yj x ->L x ->L y0).
{ intros x y0 E(R&ev&rec&Fr&Low&Gap&Stack);split;[exact(Gf x y0 E R)|exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(Ya9(Yj y0)ev rec);now rewrite E]]]]. }
destruct(Yfo _ On0)as(w0&Guard0&NZ&Pos0).
pose proof(evaluate_clock _ _ _ _ Iter)as ClockBound;change(clock y<=clock pre-1)in ClockBound.
assert(Above:lower+1+1<=clock pre)by lia.
pose proof(Lf pre(dec_clock pre)eq_refl Old)as Before.
pose proof(reached_child _ _ _ _ _ _(Yck s pre Prefix)(while_body_run _ _ _ w0 Guard0 NZ Pos0))as At.
destruct(YiR0 driver s(dec_clock pre)y(YN _ _(proj1 M)_ _ At)At Iter)as[(mid&fin&Site&_&Done&Frame&End& ->)|(pc&out&Site&Body& -> &Pc&NC)].
+assert(Origin:Yd4 L s mid(lower+1))by(exists pre;exact(conj Prefix(conj On0(conj Above(conj Frame History))))).
refine(read_keep_same pre(YcX(dec_clock pre)fin(strlit "done"))mid fin Frame eq_refl(Finish mid fin Site Done End Cut Origin(Lf pre mid Frame Old) (Lf(YcX(dec_clock pre)fin(strlit "done"))fin eq_refl Next) (Yo8 dir(w2n arr+128) (w2n tx)sel pre mid Frame Bound))).
+set(a:=Ybp(YaZ(dec_clock pre))pc)in*.
pose proof(Lf(dec_clock pre)a eq_refl Before)as La;destruct(YVI a out Body)as(op&Fetch).
assert(Origin:Yd4 L s a(lower+1))by(exists pre;exact(conj Prefix(conj On0(conj Above(conj eq_refl History))))).
refine(read_keep_same pre(Yku(dec_clock pre)out pc)a out eq_refl eq_refl _).
destruct(classic(Ye6 a op))as[Test|No].
*pose proof La as(Ga&ev&rec&Fr&Low&Gap&St).
pose proof(proj1(proj1 Ga))as(hp&os&fs&ws0&Ptr&_&Max&_).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YH0 a out ev rec hp op Test Fetch Ma Fr Low Gap St Ptr Max Body)as(S&K&W).
exact(older_read_keep a out hp La(Yo8 dir(w2n arr+128) (w2n tx)sel pre a eq_refl Bound)Ptr Max W).
*assert(Edge0:YyB L s a out lower).
{ exists pre,pc;exact(conj Prefix(conj History(conj On0(conj Iter(conj On(conj Cut(conj eq_refl(conj Pc NC)))))))). }
exact(Other a out op Edge0 Site Fetch No Body Cut Origin La(Lf(Yku(dec_clock pre)out pc)out eq_refl Next) (Yo8 dir(w2n arr+128) (w2n tx)sel pre a eq_refl Bound)).
Qed.
  Theorem history_reads_from_sites(s:state 64 F)lower:mapped s ->history_read_sites s lower ->YiZS L s dir(w2n tx)lower(w2n arr+128)sel.
Proof.
intros M Sites x y Prefix Past On Run Next Time A B Bound.
destruct(history_observed_from_sites s lower M Sites x y Prefix Past On Run Next Time A B Bound)as(hp&_&_&_&_&H&Cap&_&Words).
destruct Bound as(h&ps&rs&zs&ix&Ptr&Frozen&Cover).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
exists hp,ps,rs,zs,ix;refine(conj H(conj Cap(conj Frozen _))).
intros b len Piece;exact(Words b len(Cover b len Piece)).
Qed.
Theorem history_observed_prefix(s:state 64 F)lower:mapped s ->history_read_sites s lower ->Limit s ->forall x,live_history L s x ->Yam Yap x=true ->lower<clock x ->forall b len,sel b len ->w2n arr+128<=w2n b ->w2n b+len<=w2n tx ->forall p,YD b len p ->memory x p=memory s p.
Proof.
intros M Sites Seed x Hist;induction Hist as[|a y Past IH Prefix On Run A B];intros Next Cut b len Pick Low High p Cell.
- reflexivity.
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock a-1)in Le.
pose proof(YAO L s dir(w2n tx)lower(w2n arr+128)sel M Seed(history_reads_from_sites s lower M Sites)a Past On ltac:(lia))as Bound.
destruct(history_observed_from_sites s lower M Sites a y Prefix Past On Run Next Cut A(B Next)Bound)as(hp&_&_&_&_&_&_&_&Words).
exact(eq_trans(Words b len(conj Pick(conj Low High))p Cell)(IH On ltac:(lia)b len Pick Low High p Cell)).
Qed.
End Driver.
End Qcd1.
Module Qcd2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QU QaF FrameIterationWork QQ QaH Qac Qb4 QJ QcG QN Qae Qby Qcp.
Import Qbp QaP Qa3 QY Qab Qad Qap QgQ Qlj Qe9 Qau Qa9 QdO Qat.
Import SourceSemantics.
Import HostMemory.
Import Qcd1 Qdv Q1E QbW1 QbW6 Qf3 QG Qgn Qag Qa6 QazD Qyf Qaz Qbz QbEZ QgP QkD Qte.
Open Scope N_scope.
Local Example tload_keeps_bs:keeps_key(strlit "bs")YdE Yz=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 F=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let L:=fun s=>G s/\Ycs s.
Let Limit:=fun x:state 64 F=>YfH dir(w2n arr+128) (w2n tx)sel x.
Let Keep:=fun x y:state 64 F=>exists hp parts records zones index,Yn x hp/\w2n hp<=w2n Yy/\ Yr9 x dir(w2n tx)parts records zones index/\ (forall b len,(sel b len/\w2n arr+128<=w2n b/\w2n b+len<=w2n tx) ->forall a,YD b len a ->memory y a=memory x a).
Lemma band_read_keep(x y:state 64 F):L x ->Limit x ->w2n arr+128<=floor -> (forall a,w2n arr+128<=w2n a ->w2n a+8<=w2n tx ->memory y a=memory x a) ->Keep x y.
Proof.
intros Live(hp&parts&records&zones&index&H&Frozen&Span)_ Words.
pose proof(proj1(proj1(proj1 Live)))as(h&os&fs&ws0&Ptr&_&Max&_).
assert(h=hp)by(unfold Yn in H,Ptr;rewrite H in Ptr;now injection Ptr).
subst h;exists hp,parts,records,zones,index.
refine(conj H(conj Max(conj Frozen _))).
intros b len Q a[Lo Hi];destruct Q as(_&Base&End);apply Words;lia.
Qed.
End Driver.
Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let L:=fun s=>G s/\Ycs s.
Let Limit:=fun x:state 64 HostMemory.HostMemory=>YfH dir(w2n arr+128) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>exists hp parts records zones index,Yn x hp/\w2n hp<=w2n Yy/\ Yr9 x dir(w2n tx)parts records zones index/\ (forall b len,(sel b len/\w2n arr+128<=w2n b/\w2n b+len<=w2n tx) ->forall a,YD b len a ->memory y a=memory x a).
Definition history_writer_sites(s:state 64 HostMemory.HostMemory)lower:= (forall a b,reached driver s Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower<clock b ->Yd4 L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b) /\ (forall a b(op:word 8),YyB L s a b lower ->reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye6 a op ->~Ylf op ->w2n op<>64 ->w2n op<>92 ->YIE(w2n op) ->evaluate(Yz,a)=(None,b) ->lower<clock b ->Yd4 L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b).
Theorem history_reads_from_writers input ctxt s0 k s lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start driver s ->Yis start pl ->w2n pl<=w2n arr+128 ->w2n(YE bs)+64<=w2n arr+128 ->YbW bs tx log bo arr floor ->history_writer_sites s lower ->history_read_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel s lower.
Proof.
intros D start M Head Digit Pl KeyEnd(Bl&End&Gap&Arr&Floor) (Fin&Writers).
split;[exact Fin|].
intros a b op Edge0 At Fetch No Call Cut Origin Live Next Bound.
pose proof(reached_trans _ _ _ _ _ _ Head At)as Site.
pose proof Live as(((Reg&_) &_) &Stack).
destruct Reg as(hp&os&fs&warm&H&Al&Max&BL&TL&MF&Fst&LimitHp&Bs&_).
change(w2n hp<=scratchStart)in Max.
destruct(classic(Ylf op))as[Ar|Ar].
{ destruct(YgKP input ctxt s0 k a b op pl D M Site Ar Fetch Call Digit Stack)as(_&_&_&_&W).
refine(band_read_keep bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel a b Live Bound Floor _).
intros x Lo Hi;apply W;lia. }
destruct(N.eq_dec(w2n op)64)as[Hash|Hash].
{ change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Hash in Fetch.
destruct Stack as(ev&rec&Fr&Small&Space&St).
destruct(YgKF start a b ev rec _ bs M Site ancestor_byte_checked Fetch Fr Small Space St Bs ltac:(lia)Call)as(_&_&W).
refine(band_read_keep bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel a b Live Bound Floor _).
intros x Lo Hi;apply W;[right|];lia. }
destruct(N.eq_dec(w2n op)92)as[Temp|Temp].
2:{ exact(Writers a b op Edge0 At Fetch No Ar Hash Temp(YgBh a op Ar Hash Temp No)Call Cut Origin Live Next Bound). }
unfold w2w in Fetch;rewrite Temp in Fetch.
destruct Stack as(ev&rec&Fr&Small&Space&St).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YM5 input ctxt s0 k a D Site)as(bs0&kb&A&B&Key&Before).
rewrite Bs in B;injection B as<-.
assert(Sk:forall q u,reached Yz a q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u R;destruct(Ykt input ctxt s0 k a q u D Site R)as(b' &B' &K').
rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ma)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as<-;exact K'. }
destruct(YfTB input ctxt s0 k a b ev rec kb(YE bs)D Site Fetch Fr Small Space St Key Sk ltac:(lia)ltac:(lia)Call)as(_&_&W).
refine(band_read_keep bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel a b Live Bound Floor _).
intros x Lo Hi;apply W;[unfold YWy;lia|lia].
Qed.
End History.
End Qcd2.
Module Qcd3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QU QaF FrameIterationWork QQ QaH Qac Qb4 QJ QcG QN Qae Qby Qcp.
Import Qbp QaP Qa3 QY Qab Qad Qap QgQ Qlj Qcj Qe9 Qau Qa9 QdO Qat.
Import SourceSemantics.
Import HostMemory.
Import Qcd1 Q1E Qf3 QG.
Import Qcd2 QcSX QfY QeJ Qmg BBCopy QhK Qai Qan QfW.
Import QdN QcLP QcLQ QbOy QbBR QbJ Qb1 Qaw Qbu QbD Qar Qcc QkD Qte.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let L:=fun s=>G s/\Ycs s.
Let Limit:=fun x:state 64 HostMemory.HostMemory=>YfH dir(w2n arr+128) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>exists hp parts records zones index,Yn x hp/\w2n hp<=w2n Yy/\ Yr9 x dir(w2n tx)parts records zones index/\ (forall b len,(sel b len/\w2n arr+128<=w2n b/\w2n b+len<=w2n tx) ->forall a,YD b len a ->memory y a=memory x a).
Definition history_mutation_sites(s:state 64 HostMemory.HostMemory)lower:= (forall a b,reached driver s Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower<clock b ->Yd4 L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b) /\ (forall a b(op:word 8),YyB L s a b lower ->reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye6 a op ->~Ylf op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)Yf2 -> ~List.In(w2n op)Yoi ->evaluate(Yz,a)=(None,b) ->lower<clock b ->Yd4 L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b).
  Theorem history_memory_sites input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n YG<=w2n arr+128 ->w2n arr+128<=floor ->YkT head lower L -> (forall x,live_history L head x ->Yam Yap x=true ->lower+1<=clock x ->YhM start head bs pl rows n bo arr tx log buf msg fence first L x) ->history_mutation_sites head lower ->history_writer_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start M U P Root Low Floor Fuel Heads(Finish&Write).
split;[exact Finish|].
intros a b op Edge0 At Fetch No Ar Hash Temp Cases E Time Origin Live Next Bound.
destruct(classic(List.In(w2n op)Yf2))as[Writer|Reader].
{ destruct(classic(List.In(w2n op)Yoi))as[InLog|Other].
2:{ exact(Write a b op Edge0 At Fetch No Ar Hash Temp Writer Other E Time Origin Live Next Bound). }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_) &_) & ((_&Full) &Floors&_) &_).
assert(Chain:YaC pre ev rec tail)by exact(conj(proj1(proj1 X))(conj(proj1(proj2(proj1 X)))Spill)).
destruct(Full ev rec tail Chain)as((l&Inv) &_).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Logs:YOq(Yj a)ev rec l)by(rewrite Eq;exact(Yfzy pre ev rec tail l Fr Inv)).
pose proof(Yi3W pre a ev msg rec l(f_equal(@memory 64 _)Eq) (Floors ev rec tail Chain ev rec(or_introl eq_refl))Logs)as After.
pose proof(proj1(YHX start a pre(proj1 M)Site Eq(Fuel pre Prefix On Cut History a op Eq At Fetch(or_intror(or_intror InLog)))))as Copy.
pose proof(Yme start pre Yce lower M(Yaa guestAst _ s0 D)U P eq_refl(reached_trans _ _ _ _ _ _ Root(Yck head pre Prefix))ltac:(lia))as A.
assert(Arena:YZ a)by(change(YZ(Yj a));now rewrite Eq).
assert(Entry:YaE a ev rec)by(change(YaE(Yj a)ev rec);now rewrite Eq).
assert(Bf:Yad a ev)by(change(Yad(Yj a)ev);now rewrite Eq).
assert(Range:160<=w2n op<=164)by(destruct InLog as[H|[H|[H|[H|[H|[]]]]]];lia).
pose proof(proj1(proj1(proj1 Live)))as(hp&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Fst&LimitHp&_).
change(w2n hp<=scratchStart)in Max.
assert(Storage:YHI a ev l hp(fun x=>w2n x+8<=w2n tx)).
{ change(YOq a ev rec l)in Logs.
destruct Logs as((_&l' &data&n0&cap&Slot&Vec&Min&High&Pos&Fit&End&_) &_&Addr).
rewrite Addr in Slot;injection Slot as<-.
exists data,n0,cap;refine(conj Ptr(conj Max(conj Vec(conj Pos(conj Fit(conj Min(conj High(conj End _)))))))).
intros c Small;split;[lia|left].
destruct(N.lt_ge_cases(w2n data)scratchStart)as[Heap|Scratch];[|lia].
specialize(After l data Addr(proj1 Vec)Heap);lia. }
destruct(Yi3T start a b ev rec l(w2n op)hp _ Storage M Site Range Fetch(path_mapped _ _ _ _ M Site)Fr Gap Entry Logs Bf Arena Copy E)as(_&_&_&W&_).
refine(band_read_keep bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel a b Live Bound Floor _).
intros x _ Hi;exact(W x Hi). }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
pose proof(proj1(proj1(Heads pre History On Cut)))as Bank.
assert(Kind:Ynd a(w2n op)).
{ unfold Ynd.
destruct Cases as[Bad|[Ranges|[LoadOp|[HashOp|[Ret|Rev]]]]].
- contradiction.
- destruct(YHX start a pre(proj1 M) (reached_trans _ _ _ _ _ _ Root At)Eq(Fuel pre Prefix On Cut History a op Eq At Fetch(or_introl Ranges)))as(Copy&Store).
assert(Split:(w2n op=55 \/w2n op=57 \/w2n op=62 \/w2n op=94) \/ (w2n op=82 \/w2n op=83)).
{ cbn in Ranges;intuition congruence. }
destruct Split as[C|S];[right;left;exact(conj C Copy)|right;right;right;right;exact(conj S Store)].
- right;right;now left.
- now left.
- right;right;right;left;exists false;exact Ret.
- right;right;right;left;exists true;exact Rev. }
pose proof Live as((((hp&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Fst&LimitHp&_) &_) &_) &Stack).
destruct(YiNF input ctxt s0 k head pre a b lower(w2n op)hp D M U P Root At Prefix Cut Eq Bank Ptr Max Stack Kind Fetch E)as(_&_&W).
refine(band_read_keep bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel a b Live Bound Floor _).
intros x Lo Hi;apply W;lia.
Qed.
End History.
End Qcd3.
Module Qcd4.
Import QaR.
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
Import QdN QfL QeJ Qf3 Qas QU Qdv Qb1 QaF FrameIterationWork Qa3 QaE QaP QaH Qbu Qb4 Qct QJ Qab Qe9 Qcd3 QZF Qlj QhK QgQ QcKJ QcSG QcG QkS QY QN Qau Qat QG Qaz Qae Qcp Qad.
Import QkD QeK Qte.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let L:=fun s=>G s/\Ycs s.
Let Limit:=fun x:state 64 HostMemory.HostMemory=>YfH dir(w2n arr+128) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>exists hp parts records zones index,Yn x hp/\w2n hp<=w2n Yy/\ Yr9 x dir(w2n tx)parts records zones index/\ (forall b len,(sel b len/\w2n arr+128<=w2n b/\w2n b+len<=w2n tx) ->forall a,YD b len a ->memory y a=memory x a).
Lemma history_journal_words a b:Y7 a bs tx msg fence first sel ->Y4c bs arr tx msg fence first dir a ->w2n(YE bs)+64<=w2n arr+128 ->w2n log+YP<=w2n arr+128 -> (forall x,w2n arr+128<=w2n x ->w2n x+8<=w2n tx ->journal_word a bs tx log msg fence first x ->memory b x=memory a x) ->Keep a b.
Proof.
intros Group(hp&parts&records&zones&index&H&Max&Frozen&_&Span)Key End Words.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
intros c size Piece x C;pose proof C as(LeftEnd&U);destruct Piece as(Piece&Lo&Hi).
apply Words;[lia|lia|].
refine(ex_intro _ _(ex_intro _ c(ex_intro _ size(conj Group(conj Piece(conj _ C)))))).
right;split;[lia|left;lia].
Qed.
Definition history_table_sites(s:state 64 HostMemory.HostMemory)lower:= (forall a b,reached driver s Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower<clock b ->Yd4 L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b) /\ (forall a b(op:word 8),YyB L s a b lower ->reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye6 a op ->~Ylf op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)Yf2 -> ~List.In(w2n op)Yoi ->evaluate(Yz,a)=(None,b) ->lower<clock b ->Yd4 L s a(lower+1) ->L a ->L b ->Limit a ->w2n op<>93 ->Keep a b).
Theorem history_tstore_sites input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in(forall c len,sel c len ->owns c len) ->reached QG.entry_call start driver head ->w2n(YE bs)+64<=w2n arr+128 ->YbW bs tx log bo arr floor -> (forall x,live_history L head x ->Yam Yap x=true ->lower+1<=clock x ->YhM start head bs pl rows n bo arr tx log buf msg fence first L x) ->history_table_sites head lower ->history_mutation_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start Incl Root Key(Bl&End&Gap&Arr&Floor)Heads(Fin&Sites).
split;[exact Fin|].
intros a b op Edge0 At Fetch No Ar Hash Temp Writer Other E Time Origin Live Next Bound.
destruct(N.eq_dec(w2n op)93)as[Store|Miss].
2:{ exact(Sites a b op Edge0 At Fetch No Ar Hash Temp Writer Other E Time Origin Live Next Bound Miss). }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&_) &_) &_&_&Journal).
destruct(YaK _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:YaE a ev rec)by(change(YaE(Yj a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(YgR a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycc a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya9(Yj pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(Tables&_&_&_&_&_&_&J&Cap).
unfold w2w in Fetch;rewrite Store in Fetch.
apply(history_journal_words a b(YeA a _ _ _ _ _ sel owns(proj1(proj1(proj1 Live)))Incl) (YiO9 a bs arr tx msg fence first dir sel(YeA a _ _ _ _ _ sel owns(proj1(proj1(proj1 Live)))Incl)Bound)Key ltac:(lia)).
intros x _ _ Mode.
exact(transient_packet_observe input ctxt s0 k a b ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first x D(reached_trans _ _ _ _ _ _ Root At)Fetch E Entry Fr Space Tables Bl ltac:(lia)J Cap Mode).
Qed.
End History.
End Qcd4.
Module Qcd5.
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
Import Qdl Q2r QC0 QeY Qb1 Qan QaF Qap QP6 QFc Qah Qf8 Qfp QrE QQ QbF Qbc Qac Qw7 QQH QWL Qai QJ Qaj Q0J QP3 QQz QY QaR QN Qau Qkc QYd QG Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem history_selfbalance_cell input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(n2w 71)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YaE a ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yd5 a bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first a ev ->w2n YG<=w2n bs ->forall owns,Y7 a bs tx msg fence first owns ->forall addr,w2n bs<=w2n addr ->w2n addr+8<=scratchStart -> (exists p len,owns p len/\YD p len addr) ->memory u addr=memory a addr.
Proof.
intros D start U P Root Fetch Run Low St Fr Gap Ix T.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
pose proof(YcS a ev rec St)as Floor.
intros Sponge owns Tabs addr AddrLo Top Piece.
destruct(YYo a ev rec addr Fr Gap St Top)as(Clear&Hand&LiveCell).
refine(YZu Yz a a u ev rec 71 addr(or_introl eq_refl) (reached_root _ _)Fetch M Fr Gap Floor Hand _ Run).
intros h t r At E Body Good.
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(cellP_data a h ev rec addr _(f_equal(@Yx _)E)LiveCell)as I.
destruct(Yfh bs tx msg fence first a h ev E T)as(cm&target&Ptr&Name&Key&Lim).
assert(Range:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Lim as[->|L];[left|now right].
pose proof(proj1 Ix)as(hp&_&_&_&_&_&Cap&_&_&_&Fit&CapEnd&_).
change(w2n Yy)with scratchStart in Cap;lia. }
refine(Ygm3 Yz a h t ev cm target r(fun x=>cellP x ev rec addr(memory a addr))At Mh Fr Range Ptr Name(fun x Q=>proj1(proj1(proj1 Q))) (fun x y Eq=>cellP_data x y ev rec addr _(f_equal(@Yx _)Eq))_ _ I Body Good).
- intros stmt x y o fuel Check Mx Current Step Flow.
exact(Y56 stmt x y ev rec fuel o addr _ Check Mx Fr Gap Clear Current Step Flow).
- intros en z v Site(mid&Fee&Eq)Arg Q Get.
pose proof(Y62 h mid en ev Mh(proj1(proj1(proj1 I)))Fr Fee Eq)as Outer.
pose proof(Y0p a h en ev(YNf a h ev(f_equal Yx E)(f_equal memaddrs E)(f_equal be E))Outer)as All.
pose proof(proj1(proj1 St))as A;pose proof(proj1(proj1(proj1 Q)))as Ae.
destruct(All)as(Dom&B&Keys&Words).
pose proof(YFQ ev bs pl rows n bo arr tx log builder msg fence first a en(conj A Ix)Keys(eq_trans Ae(eq_sym A))Dom B(fun q H=>Words q(or_introl H)))as EnIx.
pose proof EnIx as(_&Live&_&Reads).
pose proof(proj2(YCl h en ev bs pl rows n bo arr tx log builder msg fence first(proj1(Yfg a h _ _ _ _ _ _ _ _ _ _ _ _ E Ix))Outer))as Pass.
pose proof(YwL bs tx msg fence first en target(Ymd bs tx msg fence first h en target Pass Key)Reads)as Query.
assert(Phase:YH4 true en tx target).
{ destruct Query as[[L|H]|[R _]].
- left;right;exact(Yi4S en bs pl rows n bo arr tx log builder msg fence first target Live Reads L).
- left;left;exact(conj(proj1 Reads)H).
- right;exact R. }
destruct(Yft en ev rec(proj1 Q))as(sp&Sp&SpBound&Cap).
pose proof(Ya7 _ _ _ _ _ _ _ _ Site Run Get)as Time.
pose proof(reached_trans _ _ _ _ _ _ Root Site)as Hit.
pose proof(path_mapped _ _ _ _ Map Hit)as Men.
assert(High:forall x,w2n rec<=w2n x ->memory z x=memory en x)by(intros x X;exact(YKL input ctxt s0 k en z v x sp lower bs pl rows n bo arr tx log builder msg fence first D Hit Live target Phase Arg Sp ltac:(lia)ltac:(lia)U P Get ltac:(lia))).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+exact(Yua en z _(proj1 Men)Get _(or_introl eq_refl)).
+exact(Yua en z _(proj1 Men)Get _(or_intror(or_introl eq_refl))).
+exact(Yua en z _(proj1 Men)Get _(or_intror(or_intror(or_introl eq_refl)))).
+exact(Yua en z _(proj1 Men)Get _(or_intror(or_intror(or_intror eq_refl)))).
+pose proof(YK9 en z sp v Men Sp Get)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Sp]. }
pose proof(YKu en z ev rec Fr Gap Gk High(proj1 Q))as Stack.
pose proof(Yi63 a en bs tx msg fence first owns Tabs Dom B Keys(fun q H=>Words q(or_introl H)))as Re.
pose proof(history_getter_tracked input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first D Hit U P Get ltac:(lia)Sponge target Query Arg(proj2 EnIx)owns Re addr(conj AddrLo Piece))as Kept.
exact(Y1d z ev rec addr _ Top Stack(eq_trans Kept(proj2(proj2 Q)))).
Qed.
End Qcd5.
Module Qcd6.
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
Import QdN QfL QeJ Qf3 Qdl Qas QZ QU Qdv Qb1 Qan QaF FrameIterationWork Qa3 QbJ QaG QmE QaP QaH Qbu Qai Qb4 Qct QJ Qab Qaj Qe9 QkD Qcd4 Qcd5 Qlj QhK QgQ QTe QjV Qim Qi4 QcG QkS QY QN Qau Qat QG Qa2 Qaz Qae Qcp Qad.
Import Qte.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section History.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns sel:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let L:=fun s=>G s/\Ycs s.
Let Limit:=fun x:state 64 HostMemory.HostMemory=>YfH dir(w2n arr+128) (w2n tx)sel x.
Let Keep:=fun x y:state 64 HostMemory.HostMemory=>exists hp parts records zones index,Yn x hp/\w2n hp<=w2n Yy/\ Yr9 x dir(w2n tx)parts records zones index/\ (forall b len,(sel b len/\w2n arr+128<=w2n b/\w2n b+len<=w2n tx) ->forall a,YD b len a ->memory y a=memory x a).
Definition history_after_self(s:state 64 HostMemory.HostMemory)lower:= (forall a b,reached driver s Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->lower<clock b ->Yd4 L s a(lower+1) ->L a ->L b ->Limit a ->Keep a b) /\ (forall a b(op:word 8),YyB L s a b lower ->reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye6 a op ->~Ylf op ->w2n op<>64 ->w2n op<>92 ->List.In(w2n op)Yf2 -> ~List.In(w2n op)Yoi ->evaluate(Yz,a)=(None,b) ->lower<clock b ->Yd4 L s a(lower+1) ->L a ->L b ->Limit a ->w2n op<>93 ->w2n op<>71 -> (forall ev,YF a ev ->YvA(w2w op)<=Ybw a ev 16/\0<Ybw a ev 16) ->Yx a<>Yx s ->Keep a b).
Theorem history_self_sites input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall c len,sel c len ->owns c len) ->reached QG.entry_call start driver head ->w2n(YE bs)+64<=w2n arr+128 ->YbW bs tx log bo arr floor ->w2n YG<=w2n bs ->Yjv head msg owns -> (forall ev,YF head ev ->Ybw head ev 16=0) -> (forall x,live_history L head x ->Yam Yap x=true ->lower+1<=clock x ->YhM start head bs pl rows n bo arr tx log buf msg fence first L x) ->history_after_self head lower ->history_table_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns sel head lower.
Proof.
intros D start U P Incl Root Key(Bl&End&Gap&Arr&Floor)Sponge Query EmptyHead Heads(Fin&Sites).
split;[exact Fin|].
intros a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss.
destruct(N.eq_dec(w2n op)71)as[Byte|Missing].
2:{ assert(Ne:w2n op<>74)by(intro Yes;apply NotAr;right;rewrite Yes;cbn;auto).
assert(Operands:forall ev,YF a ev ->YvA(w2w op)<=Ybw a ev 16/\0<Ybw a ev 16).
{ intros ev Active;destruct(YerX a op ev No Active)as(Enough&Empty).
split;[exact Enough|].
destruct(N.eq_dec(Ybw a ev 16)0)as[Zero|Pos];[|lia].
destruct(Empty Zero)as[Same|[Bad|[]]];congruence. }
refine(Sites a b op Edge0 At Fetch No NotAr Hash Temp Writer Other E Time Origin Live Next Bound Miss Missing Operands _).
intro Same;pose proof(f_equal snd Same:globals a=globals head)as Gl;pose proof(f_equal fst Same:memory a=memory head)as Mem.
destruct Live as(_&ev&rec&Fr&Small&Space&St).
pose proof(proj1 St)as Ev;pose proof(proj2(Operands ev Ev))as Positive.
assert(EvH:YF head ev)by(unfold YF;now rewrite<-Gl).
specialize(EmptyHead ev EvH);unfold Ybw,Yl in Positive,EmptyHead;rewrite Mem,EmptyHead in Positive;lia. }
destruct Origin as(pre&Prefix&On&StrongCut&Eq&History).
assert(Cut:lower+1<=clock pre)by lia.
destruct(Heads pre History On Cut)as(((ev&rec&tail&root&stack&X&Nest&Spill&_) &Keys) &_&Targets&Journal).
destruct(YaK _ _ _ Nest)as((Fr&Space&_) &_).
assert(Entry:YaE a ev rec)by(change(YaE(Yj a)ev rec);now rewrite Eq).
assert(Pre:L pre).
{ unfold L,G;destruct Live as((R&Links) &Stack);split.
- split;[exact(YgR a pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)R)|].
exact(Ycc a pre(eq_sym Eq)Links).
- destruct Stack as(p&r&Fp&Lo&Hi&St);exists p,r.
split;[exact Fp|split;[exact Lo|split;[exact Hi|change(Ya9(Yj pre)p r);now rewrite<-Eq]]]. }
destruct(Journal Prefix Pre a Eq)as(Tables&_).
pose proof(Yu6 a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Tables(proj2(proj1 Live))ltac:(lia))as Ix.
pose proof(proj1 X)as(Ev&Cur&_).
assert(Chain:YaC pre ev rec tail)by exact(conj Ev(conj Cur Spill)).
assert(Target:YiQ bs tx msg fence first pre ev).
{ destruct(classic(YtC pre ev rec tail))as[Saved|Missing].
- exact(Yuz pre bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(YuM head pre bs tx msg fence first ev owns Query(proj1(proj1(proj1 Pre))) (YuQ head bs msg pre ev rec tail(proj1 Targets)Chain Missing)). }
unfold w2w in Fetch;rewrite Byte in Fetch.
pose proof(proj1(proj1(proj1 Live)))as R.
pose proof R as(h&os&fs&ws0&Ptr&_&Max&_&Tf&Fm&Mf&Fh&_).
destruct Bound as(hp&parts&records&zones&index&H&Frozen&Span).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
exists hp,parts,records,zones,index;refine(conj H(conj Max(conj Frozen _))).
intros c len Piece addr WordIn.
destruct Piece as(Own&Lo&Hi).
pose proof WordIn as(Low&High);change(w2n Yy)with scratchStart in Max.
refine(history_selfbalance_cell input ctxt s0 k lower a b ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D U P(reached_trans _ _ _ _ _ _ Root At)Fetch E ltac:(lia)Entry Fr Space Ix(Yfh bs tx msg fence first pre a ev Eq Target)Sponge owns R addr ltac:(lia)ltac:(lia)_).
exists c,len;exact(conj(Incl c len Own)WordIn).
Qed.
End History.
End Qcd6.
Module Qcd7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaD QbhV Q1K QD4 Qju QbZ QbIl QbIm QbUF QbFk QT QhH QBS Qb1 FirstDirectRows QaF Qap Qah Qzs Qyf QgJ Qj7 QdJ QQ Qac Qai Q6S Qaq QJ Qab Qaj Qd3 Qlp Qccc QcKL QcKN QY QN Qau SiteTracker QG Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import alignment.
Import list.
Import ListNotations.
Local Opaque evaluate.
Definition history_load_reads(s:state 64 HostMemory.HostMemory)lower bs tx msg fence first ev rec(sel:word 64->N->Prop):=let Pass:=fun x y=>history_buffer_reservations x y bs tx msg fence first sel in forall g,reached Yz s(Yh guestFn_op_sload)g ->Yj g=Yj s ->forall x z site args body ls rt v,lreach(Yh guestFn_op_sload)g site x ->YJ site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->qbb g ev rec x ->Pass g x ->history_load_words x z bs tx msg fence first sel.
Theorem dispatch_history_reads input ctxt s0 k lower sys ev rec(sel:word 64->N->Prop)bs pl rows n bo arr tx log builder msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yz,sys))) ->YaE sys ev rec ->YH ev ->Ydk sys bs pl rows n bo arr tx log builder msg fence first ev a b ->Yj1 sys bs pl rows n bo arr tx log builder msg fence first ->Yga sel sys ->(forall base len,sel base len ->24<=len/\w2n base+len<=w2n first) ->history_load_reads sys lower bs tx msg fence first ev rec sel.
Proof.
intros D start Site U P Cut St Fr L Owner Disjoint Sizes.
intros h At E x z site args bd ls rt v Lex Call En Run _ _ _.
intros X RX base len watch Own Pick High Cell.
destruct(Sizes base len Pick)as(SizeB&TopB).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ _ _ _ D)]).
pose proof(proj1 L)as(h0&old&fresh&warm&Ptr&_&Bound&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yhm input ctxt s0 k sys D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
pose proof(YfT input ctxt s0 k sys bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(Ynt sys h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)E) (f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Rh.
destruct(Ykt input ctxt s0 k sys _ _ D Site At)as(block&B&Sk).
rewrite(Yvm sys h _(proj1 Ms)At),Bs in B;injection B as<-.
assert(G:globals h=globals sys)by exact(f_equal(@globals _ _)E).
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(Ydb _ _ _ _(proj1 Mh)Lex)as C.
assert(Fn:FLOOKUP Yi(strlit "get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Ygf,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
assert(Enter:reached(Yh guestFn_op_sload)h Ygf(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact(Y8 _ _ _ _ Lex)|].
clear -Call En;destruct site;cbn[YJ]in Call;try contradiction;destruct Call as[-> ->]; [eapply called_run|eapply bound_run];exact En. }
destruct(Yje input ctxt s0 k sys bs pl rows n bo arr tx log builder msg fence first kb D Site Owner Key)as(_&ws&item&Low&Work&_&_&_&Prefix&_).
pose proof(Disjoint ws item(proj1 Prefix)base len Pick)as Sep.
assert(Kb:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite G).
assert(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev))by(rewrite G;exact(proj1(proj1 St))).
change sourceBase with 2701131776 in Lo.
assert(PreH:YbV(Yj h)ws item kb bs pl rows n bo arr tx log builder msg fence first)by(rewrite E;exact(YcV sys(Yj sys)ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl Prefix)).
pose proof(YfZT(Yj h)h ws item kb bs pl rows n bo arr tx log builder msg fence first PreH ltac:(lia)Space Order eq_refl eq_refl eq_refl(fun _ _ _ _=>eq_refl))as Input.
pose proof(YUr h bs pl rows n bo arr tx log builder msg fence first ev kb a b Rh ltac:(lia)Space)as Ready.
destruct(QbIl.Yfh6 h bs pl rows n bo arr tx log builder msg fence first ev kb Mh(proj1 Rh)Ev Fr(proj2(proj2 Rh))Kb ltac:(lia)Space Sk Order Ready x site(strlit "get_storage")args Lex Call(or_intror eq_refl))as((Mx&Rx& (_&Skx) &_) &Out).
pose proof(YgW x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rx'.
pose proof Order as(KeyLo&KeyHi).
refine(storage_read_word(set_locals ls(dec_clock x))z bs pl rows n bo arr tx log builder msg fence first watch v Mx Rx' Skx Order ltac:(unfold YD in Cell;lia)_ _ Run).
- intros u Ru Gu Du Bu Wu.
pose proof(Ya0 x(set_locals ls(dec_clock x))_ _ _ _ _ eq_refl X RX)as RT.
pose proof(YKm(set_locals ls(dec_clock x))u(n2w 88)bs pl rows n bo arr tx log builder msg fence first Rx' (N.le_refl 88)ltac:(change(216<=w2n bs);lia)Order Gu Du Bu(fun p _ _ H=>Wu p H)X RT)as RTu.
set(base_regions:=YS bs pl rows n bo arr tx log builder fence first).
exists(fun p n=>base_regions p n \/X p n),base,len.
split;[exact(Yi6 u bs tx msg fence first base_regions X Ru RTu)|].
split;[left;left;left;left;auto|exact(conj(or_intror Own)Cell)].
- refine(dispatch_world_word input ctxt s0 k lower sys _ base len watch D Site(reached_trans _ _ _ _ _ _ At Enter)U P Cut _).
intros y Inside.
pose proof(reached_trans _ _ _ _ _ _ Enter(Y8 _ _ _ _ Inside))as ToY.
assert(Ph:Yn h h0)by(unfold Yn;rewrite G;exact Ptr).
destruct(YgHa h y h0(proj1 Mh)Ph Bound ToY)as(top&Htop&Grow&Max).
pose proof(proj1(proj2 Input))as Apart.
pose proof(YfZP x(set_locals ls(dec_clock x))ws item bs pl rows n bo arr tx log builder msg fence first(Out eq_refl ws item Input)Apart Order eq_refl eq_refl eq_refl(fun _ _=>eq_refl))as Layout.
destruct(YfZQ(set_locals ls(dec_clock x))y ws item bs pl rows n bo arr tx log builder msg fence first Ycy[Var Local(strlit "addr");Var Local(strlit "key")] (path_mapped _ _ _ _ Mh Enter)Apart Layout Skx Order Inside(conj eq_refl eq_refl))as(last&Heap&_&Limit&_&Cache).
unfold Yn in Htop,Heap;rewrite Htop in Heap;injection Heap as<-.
split;[exact Cell|];split;[exact SizeB|].
exists ws,item,top;refine(conj Work(conj Htop(conj Max(conj Cache(conj _(conj _ _))))));try lia.
intros u m c l(-> & ->)Hit;exact(Sep c l Hit).
Qed.
End Qcd7.
Module Qcd8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import QbZ QT Qag QhH Qsm QcKB QeY QdM QaF Qap QbD Qah Qa6 Qzs Qyf Qj7 Qs4 QdJ QQ QbF Qac Qai Qdf Qaq QJ Qaj Qd3 Qlp Qccc Qcd7 QcLN QP3 QQz QY QN SiteTracker QG Qaz Qbz Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example load_keeps_bs:keeps_key(strlit "bs")YdE Yz=true.
Proof. vm_compute;reflexivity. Qed.
Theorem history_sload_region input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first tail l a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->Yad s ev ->Yj1 s bs pl rows n bo arr tx log builder msg fence first ->forall sel,Yga sel s ->(forall base len,sel base len ->24<=len/\w2n base+len<=w2n first) ->history_load_words s t bs tx msg fence first sel.
Proof.
intros D start Site Fetch Run X Fr Gap L U P Time Buf Owner sel Clear Sizes.
pose proof(proj1(Yi3R input ctxt s0 k s ev rec bs pl rows n bo arr tx log builder msg fence first a b D Site L Owner))as Head.
assert(Get:history_load_reads s lower bs tx msg fence first ev rec sel).
{ refine(dispatch_history_reads input ctxt s0 k lower s ev rec sel bs pl rows n bo arr tx log builder msg fence first a b D Site U P _(proj1 X)Fr L Owner Clear Sizes).
rewrite Run;exact Time. }
pose proof X as(St&_&Place).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ _ _ _ D)]).
pose proof(proj1 L)as(hp&old&fresh&warm&Hp&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yhm input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
pose proof(YfT input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(YhzZ input ctxt s0 k s t ev rec lower D U P Site Run Time St Fr Head)as Cache.
pose proof(YhzY input ctxt s0 k s t ev rec lower D U P Site Run Time St Cache)as Frames.
assert(Sk:forall p u,reached Yz s p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u R.
destruct(Ykt input ctxt s0 k s p u D Site R)as(block&B&K).
rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)load_keeps_bs R))in B.
rewrite Bs in B;injection B as<-;exact K. }
assert(LoK:88<=w2n kb)by(change sourceBase with 2701131776 in Lo;lia).
intros owns R ptr len addr Own Pick Above Cell.
destruct(Sizes ptr len Pick)as(_&Bound).
pose proof Cell as(_&End);change(w2n Yy)with scratchStart in Lim.
assert(Below:w2n addr+8<=scratchStart)by lia.
destruct(YYo s ev rec addr Fr Gap St Below)as(_&Hand&_).
refine(YZu Yz s s t ev rec 84 addr ltac:(cbn;tauto) (reached_root _ _)Fetch Ms Fr Gap(YcS s ev rec St)Hand _ Run).
intros g y r Hit E Act Flow.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mg.
pose proof(Ynt s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)E) (f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Rg.
assert(Q:qbb g ev rec g).
{ destruct(Yho s s g ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))as((Sg&_) &Bg).
exact(conj(conj Sg(fun _ _=>eq_refl))Bg). }
assert(Kg:FLOOKUP(globals g)(strlit "evm_key_buf")=Some(ValWord kb))by(rewrite(f_equal(@globals _ _)E:globals g=globals s);exact Key).
assert(Sg:forall p u,reached(Yh guestFn_op_sload)g p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))by(intros p u At;exact(Sk p u(reached_trans _ _ _ _ _ _ Hit At))).
assert(Post:qbb g ev rec y/\history_load_words g y bs tx msg fence first sel).
{ refine(history_load_body sel g y bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r Mg Rg(proj1(proj1(proj1(proj1 Q))))Fr Gap Kg LoK Space Sg Order(Frames g Hit E _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rg)_ Q Act Flow).
intros x z site args body ls rt v Lex Call En Body.
refine(Get g Hit E x z site args body ls rt v Lex Call En Body _).
assert(Enter:reached(Yh guestFn_op_sload)g body(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact(Y8 _ _ _ _ Lex)|].
clear -Call En;destruct site;cbn[YJ]in Call;try contradiction;destruct Call as[-> ->]; [eapply called_run|eapply bound_run];exact En. }
exact(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Hit Enter)Run Body)). }
apply(Y1d y ev rec addr _ Below(proj1(proj1(proj1 Post)))).
rewrite(proj2 Post owns(Ya0 s g _ _ _ _ _ E owns R)ptr len addr Own Pick Above Cell).
exact(f_equal(fun x=>memory x addr)E).
Qed.
Theorem history_sload input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first tail l a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->Yad s ev ->Yj1 s bs pl rows n bo arr tx log builder msg fence first ->forall sel,Yga sel s ->(forall base len,sel base len ->24<=len/\w2n base+len<=w2n tx) ->history_load_words s t bs tx msg fence first sel.
Proof.
intros D start Site Fetch Run X Fr Gap L U P Time Buf Owner sel Clear Sizes.
refine(history_sload_region input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first tail l a b D Site Fetch Run X Fr Gap L U P Time Buf Owner sel Clear _).
pose proof(proj1 L)as(hp&old&fresh&warm&_&_&_&_&Thp&Fm&Size&_).
intros base len Pick;specialize(Sizes base len Pick);lia.
Qed.
End Qcd8.
Module Qcd9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import QgA QD4 QI5 Qe5 QyT Q8D Qdl QbZ QbVf QFa QbFk QqS Qh0 Qas QZ QT QhH QBS QeY QdM Qan QaF Qap QaG QbD Qah Qzs Qyf QaE Qfp Qs4 QdJ QQ QbF Qac QhV Qai Qaq QJ Qec Qab Qaj QcL6 Qd3 QcV2 QTe QcL2 QcL3 QcKr QfJ Qfb QcUw Qsv QcVG QcS8 QcUz QcVI QcLK QY QaJ QaR QN SiteTracker QG Qaz Qbz QoX QaT Qcp.
Import Q8r QcVJ Qccb QccZ QccC Qccd Qcce Qccf Qlp Qau.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Theorem history_store_dispatch_region input ctxt s0 k lower(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak frames(sel:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yav s ->YcA bs tx msg fence first s ev ->lower<=clock t ->Yxx lower s ev rec ->Yad s ev ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Yf9 bs pl rows n bo arr tx log buf msg fence first s frames ->Y7 s bs tx msg fence first sel ->Yga sel s ->(forall b len,sel b len ->(w2n b+len<=w2n tx \/ (w2n fence<=w2n b/\w2n b+len<=w2n first))) ->w2n YG<=w2n bs ->Yak t bs pl rows n bo arr tx log builder msg fence first ->forall base len watch,sel base len ->w2n log+YP<=w2n base ->YD base len watch ->memory t watch=memory s watch.
Proof.
intros D start builder Site Fetch Run X Fr Gap L U Pair Links Target Time Memory Buf Before Buffer After Storage Owner Clean Ends Sponge Regions base len watch Own High CellW.
pose proof X as(St& (Act&_) &Place).
pose proof(Yi0X input ctxt s0 k s ev rec lower bs pl rows n bo arr tx log builder msg fence first aa ak D Site St Fr L Memory)as Frames.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as(hp&old&fresh&warm&Hp&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yhm input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
destruct(YfT input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as(Left&Right).
change(w2n hp<=scratchStart)in Lim.
destruct(Yje input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site(proj1 Storage)Key)as(Order&ws&item&WS&Work&PW&Loc&Placed&Cache&_).
pose proof(Yiji s bs pl rows n bo arr tx log buf msg fence first frames ws item kb sel Storage Owner Clean Ends ltac:(lia)Cache)as Init.
assert(Below:w2n watch+8<=scratchStart)by(pose proof(Ends base len Own);unfold YD in CellW;lia).
assert(Above:w2n log<=w2n watch)by(unfold YD in CellW;lia).
pose proof(proj1 Cache)as(_&_&_&_&_&Name&_).
refine(Yijk s t ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel watch Below Fetch Ms Fr Gap(YcS s ev rec St)Before After Name _ Run).
intros h z r At E Body Flow Returned.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Body)as Bound.
assert(All:forall p u,reached(Yh guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u Here;pose proof(reached_trans _ _ _ _ _ _ At Here)as Path.
destruct(Ykt input ctxt s0 k s p u D Site Path)as(b&Hb&Sk).
rewrite(Yvm s u _(proj1 Ms)Path),Bs in Hb;injection Hb as<-;exact Sk. }
assert(K:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite(f_equal(@globals _ _)E:globals h=globals s)).
assert(Start:store_scratch s ev rec l z).
{ refine(YiMK s h z ev rec kb bs lower r l Mh Fr Gap K ltac:(lia)ltac:(lia)All(Frames h At E)_ Body Flow ltac:(lia)).
split;[exact(Yho s s h ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))|].
split;[exact(placeP_data s h ev rec l(f_equal(@Yx _)E)(conj St Place))|].
intros p _ _ _ Cell;exact(cellP_data s h ev rec p _(f_equal(@Yx _)E)Cell). }
assert(Writers:forall site args x body ls rt v y,lreach opcode h site x ->YJ site(strlit "set_storage")args ->QJ.entry_call x(strlit "set_storage")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->Yak y bs pl rows n bo arr tx log builder msg fence first).
{ intros site args x body ls rt v y Lex Here En Writer.
destruct(YiUQ h x y z site args body ls rt v r(proj1 Mh)Body Flow Lex Here En Writer)as(ret&u&fin&Result&U0&Cu&Ep&Z).
refine(YiUR y u fin t ret ev bs pl rows n bo arr tx log builder msg fence first U0 Cu Ep(eq_trans(Returned ret Result)Z)_ _ Regions).
- unfold YF;rewrite<-(f_equal(@globals 64 _)Z:globals z=globals fin).
exact(proj1(proj1(proj1(proj1(proj1 Start))))).
- pose proof(YcS s ev rec St);lia. }
split;[|exact(proj1(proj1(proj1(proj1 Start))))].
enough(Post:Yjw z bs pl rows n bo arr tx log buf msg fence first ws kb sel/\memory z watch=memory h watch).
{ split;[exact(proj1 Post)|exact(eq_trans(proj2 Post)(f_equal(fun x=>memory x watch)E))]. }
assert(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev)).
{ rewrite(f_equal(@globals _ _)E:globals h=globals s);exact(proj1(proj1 St)). }
change sourceBase with 2701131776 in Lo.
refine(history_store_flow h z ev bs pl rows n bo arr tx log buf msg fence first kb ws sel lower r watch Below Above Mh Ev Fr K ltac:(lia)Space ltac:(lia)Order Before Buffer After(fun site x Lex=>All site x(Y8 _ _ _ _ Lex))_ _ Body Flow ltac:(lia)).
{ intros site f args x body ls rt v y Choice Lex Here(Pre&Prior)En RunY EndY.
set(BundleY:=Yjw y bs pl rows n bo arr tx log buf msg fence first ws kb sel).
assert(Still:BundleY/\ (forall origin,Yq8 origin x ->Yq8 origin y) ->memory y watch=memory x watch ->BundleY/\memory y watch=memory h watch).
{ intros(R&_)Eq;exact(conj R(eq_trans Eq Prior)). }
assert(ReadStep:BundleY/\Yq8 x y/\ (forall ptr width a,sel ptr width ->w2n(YE bs)+64<=w2n ptr ->YD ptr width a ->memory y a=memory x a) ->BundleY/\memory y watch=memory h watch).
{ intros(R&_&Keep);exact(conj R(eq_trans(Keep base len watch Own ltac:(lia)CellW)Prior)). }
pose proof(Ynt s h bs pl rows n bo arr tx log builder msg fence first ev aa ak(f_equal(@Yx _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Lh.
pose proof(YcV s h ws item kb bs pl rows n bo arr tx log builder msg fence first E Cache)as Ch.
destruct Choice as[->|[->|Other]].
- refine(Still(YiU5 h x y bs pl rows n bo arr tx log buf msg fence first ev kb aa ak ws item sel site args body ls rt v Mh Lh Ev Fr K ltac:(lia)Space Order(fun q u Reach=>All q u(Y8 _ _ _ _ Reach))Ch Before Buffer After Lex Here Pre En RunY)_).
exact(history_warm_site h x y bs pl rows n bo arr tx log buf msg fence first ev kb aa ak ws item sel site args body ls rt v Mh Lh Ev Fr K ltac:(lia)Space Order(fun q u Reach=>All q u(Y8 _ _ _ _ Reach))Ch Before Buffer After Lex Here Pre En RunY base len watch Own High CellW).
- pose proof(Yu6 s bs pl rows n bo arr tx log builder msg fence first(proj1 L)Links ltac:(lia))as Ix.
destruct(YES s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Target)as(cm&addr&Ptr&Cell&Safe&Read).
assert(Gas:forall p i,Yl h p i=Yl s p i)by(intros p i;change(Yl(Yj h)p i=Yl s p i);now rewrite E).
destruct(Yi2f h x bs pl rows n bo arr tx log builder msg fence first ev kb aa ak ws item cm addr site args body ls rt Mh Lh Ev Fr K ltac:(lia)Space Order(fun q u Reach=>All q u(Y8 _ _ _ _ Reach))Safe(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell) (Yiy s h bs addr E Read)Ch(Ypg s h ws bs E Placed)PW Lex Here En)as(-> &_&_&Ready&Arg).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ Lex)Here En)as Visit.
apply ReadStep;refine(history_store_read(Yh guestFn_get_storage_original)input ctxt s0 k lower s c y bs pl rows n bo arr tx log buf msg fence first kb addr ws v sel D Site(reached_trans _ _ _ _ _ _ At Visit)U Pair Work Before After Order Ready Arg ltac:(lia)Space(or_introl eq_refl)RunY _ _).
+rewrite Run;exact Time.
+exact(YyU x c bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Pre).
- pose proof(Yu6 s bs pl rows n bo arr tx log builder msg fence first(proj1 L)Links ltac:(lia))as Ix.
destruct(YES s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Target)as(cm&addr&Ptr&Cell&Safe&Read).
assert(Gas:forall p i,Yl h p i=Yl s p i)by(intros p i;change(Yl(Yj h)p i=Yl s p i);now rewrite E).
set(Gd:=(fun a _=>w2n tx+72<=w2n a):row_guard).
assert(Source:Yi3I s bs pl rows n bo arr tx log builder msg fence first Gd/\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log)).
{ destruct Init as(_&it&address&inner& (_&C0) &_&Log&_&Rows&Sep).
destruct(live_cache_unique s ws item ws it(proj1 Cache)(proj1 C0))as(_& ->).
pose proof Rows as(pr& (rn&_&_&Dir&_) &_).
destruct Dir as(hp0&outer&members&_&_&Id& (_& (_&Slot) &_&_&_&_&J&_) &_).
split;[|exact J].
split;[exact(proj1 Storage)|exists ws,item,(n2w 0);split;[exact(proj1 C0)|]].
split;[exact Log|exists first,address,(w2n tx),inner;split].
- apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address);[cbn;auto 8|rewrite<-Id;exact Slot].
- split;[exact Rows|intros q I p width c sz Part;exact(Sep q I p width c sz(or_intror(or_intror Part)))]. }
assert(L0:YgC h tx).
{ apply(proj2(YgX s h tx msg E)).
destruct(Links bs tx Bs Ts)as(_&Marks&_).
split;apply Marks;cbn;tauto. }
assert(Initial:Y6C h bs pl rows n bo arr tx log builder msg fence first kb item Gd).
{ destruct Init as(_&it&address&inner& (_&C0) &_&Log&_&Rows&Sep).
destruct(live_cache_unique s ws item ws it(proj1 Cache)(proj1 C0))as(_& ->).
split;[exact Log|exists first,address,(w2n tx),inner;split].
- pose proof Rows as(pr& (rn&_&_&Dir&_) &_).
destruct Dir as(hp0&outer&members&_&_&Id& (_& (_&Slot) &_) &_).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address);[cbn;auto 8|rewrite<-Id;exact Slot].
- split.
+exact(Yc2 s h bs pl rows n bo arr tx first log kb address builder msg fence first(w2n tx)inner Before After E(YCQ s bs pl rows n bo arr tx first log(n2w 0)kb address builder msg fence first(w2n tx)inner ltac:(lia)Rows)).
+intros q I p width c sz Part;exact(Sep q I p width c sz(or_intror(or_intror Part))). }
assert(Tracked:YyG h bs pl rows n bo arr tx log builder msg fence first kb(h,addr,Gd)).
{ split.
- split;[exact(Yek s h bs tx E(proj2(proj2 Ix)))|].
destruct Initial as(_&prior&a&lo&inner&OK&Rows&_).
exists prior,a,lo,inner;exact(conj OK Rows).
- split;[exact(Ya0 h h bs tx msg fence first eq_refl)|].
destruct(Yfh bs tx msg fence first s h ev E Target)as(p&value&Pm&Cm&KeyAt&_).
rewrite Gas,Ptr in Pm;injection Pm as<-.
rewrite Gas,Cell in Cm;injection Cm as<-;exact KeyAt. }
assert(Cut:lower<=clock(snd(evaluate(Yz,s))))by(rewrite Run;exact Time).
destruct Other as[->| ->].
2:{ assert(Warm:Ym3 bs pl rows n bo arr tx log builder msg fence first s).
{ exists ev,rec,aa,ak;exact(conj Fr(conj(YcS s ev rec St)(conj Gap(conj(proj1 St)L)))). }
assert(Core:YkS s)by(exists bs,tx;exact(conj Bs(conj Ts(proj2 Ix)))).
pose proof(Yi3K input ctxt s0 k lower s ev bs pl rows n bo arr tx log builder msg fence first Gd D Site(proj1(proj1 St))Warm Core Links Target U Pair Cut Ms(proj2 Source) (proj1 Source)h At E kb cm addr K(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell))as Calls.
assert(Track:YyG x bs pl rows n bo arr tx log builder msg fence first kb(h,addr,Gd)).
{
refine(Yi2o h z ev bs pl rows n bo arr tx log builder msg fence first kb(h,addr,Gd)lower r site x args Mh Ev Fr K ltac:(lia)Space ltac:(lia)Order Buffer After(fun q u Reach=>All q u(Y8 _ _ _ _ Reach))_ Tracked Body ltac:(lia)Lex Here).
intros site0 f0 args0 x0 body0 ls0 rt0 v0 z0 Cases Lex0 Here0 Tx En0 Run0 Low0.
exact(proj1(Calls site0 f0 args0 x0 body0 ls0 rt0 v0 z0 Cases Lex0 Here0 En0 Run0 Low0)Tx). }
refine(Still(YiUV input ctxt s0 k lower s h x y bs pl rows n bo arr tx log buf msg fence first sel addr kb ws ev cm site args body ls rt v D Site At U Pair Work ltac:(lia)Mh Fr Ev K ltac:(lia)Safe(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell)Lex Here En Sponge Before After Track RunY EndY(Writers site args x body ls rt v y Lex Here En RunY)Pre)_).
exact(history_write_site input ctxt s0 k lower s h x y bs pl rows n bo arr tx log buf msg fence first sel addr kb ws ev cm site args body ls rt v D Site At U Pair Work ltac:(lia)Mh Fr Ev K ltac:(lia)Safe(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell)Lex Here En Sponge Before After Track RunY EndY Pre base len watch Own High CellW). }
destruct(YiU8 input ctxt s0 k lower s h x bs pl rows n bo arr tx log builder msg fence first ev kb aa ak ws item cm addr site args body ls rt Gd D Site At U Pair Cut Work WS Before After Loc Mh L0 Lh Ev Fr K ltac:(lia)Space Order(fun q u Reach=>All q u(Y8 _ _ _ _ Reach))Safe(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell) (Yiy s h bs addr E Read)Ch(Ypg s h ws bs E Placed)PW Buffer Initial Tracked Lex Here En)as(-> &Arg&Rem&Ready).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ Lex)Here En)as Visit.
apply ReadStep;refine(history_store_read Ygf input ctxt s0 k lower s c y bs pl rows n bo arr tx log buf msg fence first kb addr ws v sel D Site(reached_trans _ _ _ _ _ _ At Visit)U Pair Work Before After Order Ready Arg ltac:(lia)Space(or_intror(conj eq_refl(conj Buffer(conj Rem(All site x(Y8 _ _ _ _ Lex))))))RunY Cut _).
exact(YyU x c bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Pre).
}
split;[|reflexivity].
refine(YyU s h bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After _ Init).
split;[exact(f_equal(@globals 64 _)E)|split;[exact(f_equal(@memaddrs 64 _)E)|split;[exact(f_equal(@be 64 _)E)|]]].
intros;now rewrite(f_equal(@memory 64 _)E:memory h=memory s).
Qed.
Theorem history_store_dispatch input ctxt s0 k lower(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak frames(sel:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yav s ->YcA bs tx msg fence first s ev ->lower<=clock t ->Yxx lower s ev rec ->Yad s ev ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Yf9 bs pl rows n bo arr tx log buf msg fence first s frames ->Y7 s bs tx msg fence first sel ->Yga sel s ->(forall b len,sel b len ->w2n b+len<=w2n tx) ->w2n YG<=w2n bs ->Yak t bs pl rows n bo arr tx log builder msg fence first ->forall base len watch,sel base len ->w2n log+YP<=w2n base ->YD base len watch ->memory t watch=memory s watch.
Proof.
intros D start builder Site Fetch Run X Fr Gap L U Pair Links Target Time Memory Buf Before Buffer After Storage Owner Clean Ends.
exact(history_store_dispatch_region input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak frames sel D Site Fetch Run X Fr Gap L U Pair Links Target Time Memory Buf Before Buffer After Storage Owner Clean(fun b len W=>or_introl(Ends b len W))).
Qed.
End Qcd9.
Module QcdA.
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
Import Qgl Qdz QU Qdv QsB QfD FrameIterationWork QQ QJ Qe9 QcXI QkD QfJ Qm2 QN Qau Qat Qae Qcp Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section Finish.
Context {F:Type}(bs pl rows n bo arr tx log buf msg fence first dir:word 64)(floor:N)(sel:word 64->N->Prop).
Theorem history_finish_words(a b:state 64 F)frames:mapped a ->Yav a ->YbW bs tx log bo arr floor ->Yf9 bs pl rows n bo arr tx log buf msg fence first a frames ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) -> (forall ep,evaluate(Qdz.epilogue_call,a)=(None,ep) ->eval ep Yl5=Some(ValWord(n2w 0)) ->reached Ybo a Ygx ep ->evaluate(Ygx,ep)=(None,b) ->forall base len p,sel base len ->w2n arr+128<=w2n base ->w2n base+len<=w2n tx ->YD base len p ->memory b p=memory ep p) -> (forall base len,sel base len ->24<=len) ->YfH dir(w2n arr+128) (w2n tx)sel a ->exists hp parts records zones index,Yn a hp/\w2n hp<=w2n Yy/\ Yr9 a dir(w2n tx)parts records zones index/\ (forall base len,(sel base len/\w2n arr+128<=w2n base/\w2n base+len<=w2n tx) ->forall p,YD base len p ->memory b p=memory a p).
Proof.
intros M Links Bounds Storage Done Run Child Sizes(hp&parts&records&zones&index&H&Frozen&Span).
pose proof Storage as((ws&item&_&_&_&Tables) &_).
destruct(YeuV a b Done Run)as(ep&_&Epi&Exit).
exists hp,parts,records,zones,index.
refine(conj H(conj _(conj Frozen _))).
- destruct Tables as(h&_&_&_&Q&_&Max&_).
unfold Yn in Q;rewrite H in Q;injection Q as<-;exact Max.
- intros base len Piece p Cell.
destruct Piece as(Pick&Low&High).
transitivity(memory ep p).
+destruct Exit as[(_&Root)|(Kind&Path&Arm)].
*now rewrite(YO6 _ _ Root).
*exact(Child ep Epi Kind Path Arm base len p Pick Low High Cell).
+exact(YiZX a ep bs pl rows n bo arr tx log buf msg fence first frames floor M Links Bounds Storage Epi base len ltac:(lia) (Sizes base len Pick)High p Cell).
Qed.
End Finish.
End QcdA.
Module QcdB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaD Qfa Qbf Qtq QbO7 QbIn QbIq QbOa QbIp Qas QT QD2 Qap QgJ QaE QaV QsI QQ Qba Qzo Qf2 Qac QdF Qk2 Qct QJ Qaj Qfz QY QN QzW SiteTracker QG QMy Qaz Qbz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcZt QcZu QcG Qcp Qdv Qb3 Qlj QAq Qb4w QeK QKZ QKm QaJ Qab.
Section Driver.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 F=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let base:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Hypothesis Cover:forall b len,base b len ->owns b len.
Hypothesis Room:w2n msg+176<=w2n packet.
Hypothesis Bounds:YbW bs tx log bo arr floor.
Theorem Yik5(start h t:state 64 F)ev rec kb r:let builder:=BuilderKeyBuffer buf in mapped start ->reached QG.entry_call start(Yh guestFn_op_tstore)h ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->w2n(YE bs)+64<=w2n log ->YbC h log ->FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->Ya9 h ev rec ->G h ->evaluate(Yh guestFn_op_tstore,h)=(r,t) ->Yah r ->G t/\Ya9 t ev rec.
Proof.
intros builder M0 Site Fr Gap Kb Low Kgap KeyGap(J&Cap)Sk Order Live Init Run Good.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Bounds as(Before&JB&BA&AT&AF).
assert(After:w2n log+YP<=w2n tx)by lia.
assert(Fit:w2n kb+32<=scratchStart).
{ pose proof(proj1(proj1 Init))as(hp&_&_&_&_&_&Max&Bl&Tl&Fm&Mf&Fh&_).
change(w2n hp<=scratchStart)in Max;lia. }
assert(R:Yak h bs pl rows n bo arr tx log builder msg fence first)by(exact(YeA h bs tx msg fence first _ owns(proj1(proj1 Init)) (fun b len A=>Cover b len(or_introl A)))).
pose proof(YRM h bs pl rows n bo arr tx log builder msg fence first kb Low Kgap)as Apart.
pose proof(YRO h bs pl rows n bo arr tx log builder msg fence first ev kb(YRN h _ _ _ _ _ _ _ _ _ _ _ _ _ R Apart))as Rh.
pose proof(proj1 Live)as Ev.
assert(Owned:owns packet bytes)by(exact(Cover _ _(or_intror(conj eq_refl eq_refl)))).
set(P:=fun x=>G x/\Ya9 x ev rec).
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx E D B(Rx&Current).
split;[|exact(YiU x y ev rec E Current)].
pose proof(proj1(proj1 Rx))as(top&_&_&_&Ptr&_).
refine(Yi1D bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x y top Mx Owned Room D B Ptr _ _ Rx);intros;injection E as Mem Gl;[now rewrite Gl|now rewrite Mem]. }
refine(Y1j(Yh guestFn_op_tstore)h P Move YLJ _ M tstore_checked r t(conj Init Live)Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here.
unfold YLJ in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:YAS f=true \/f=strlit "charge_gas").
{ unfold Yux in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcN f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply Ytz;intros x b ls rt o z At(Rx&Current)En Body Flow.
destruct(YDF _ h x ev rec M Fr site f args Stack Here x b ls rt o z At(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(StackZ&Keys&LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split;[|exact StackZ].
pose proof(proj1(proj1 Rx))as(top&_&_&_&Ptr&_&Lim&_).
refine(Yi1D bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns x z top(path_mapped _ _ _ _ M At)Owned Room D B Ptr(fun k I=>Keys k(List.in_or_app _ _ _(or_intror I)))_ Rx).
intros a End;apply LowW;exact(N.le_trans _ _ _ End Lim).
- intros x b ls rt o z At W(vs&A&Lk&_)Body Flow.
pose proof(Ydb _ _ _ _(proj1 M)At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(Move x z(path_mapped _ _ _ _ M(Y8 _ _ _ _ At)) (Yb3 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x))z o C Body)D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx&Current)En Body Flow.
destruct(Yxe guestFn_op_tstore h x z site args b ls rt o kb ltac:(unfold YFa;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(Gl&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split.
+assert(Prefix:owns(n2w 88)(w2n bs+80-88))by(apply Cover;left;left;left;right;right;right;right;right;auto).
pose proof(proj1(proj1 Rx))as(hp&os&fs&warm&H&Al&Max&BL&TL&MF&Fst&Limit&_).
split.
*refine(Yerm x z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes(w2n bs) (path_mapped _ _ _ _ M(Y8 _ _ _ _ At)) (proj1 Rx)Prefix(N.le_refl _)ltac:(lia)ltac:(lia)_ D B _).
-- intros;now rewrite Gl.
-- intros;apply Words;right;lia.
*assert(show_fence:w2n fence<=w2n hp)by lia. refine(YN7 x z bs tx msg fence first hp hp owns hp 0(w2n bs) (proj1(proj1 Rx))H _(N.le_refl _) (or_introl(show_fence)) (or_intror eq_refl)_ _ D B(N.le_refl _) (or_intror Prefix)_(proj2 Rx)).
-- unfold Yn;now rewrite Gl.
-- now rewrite Gl.
-- now rewrite Gl.
-- intros;apply Words;right;lia.
+apply(YfyW x z ev rec Fr Current);[intros k _;now rewrite Gl|].
intros a A;exact(Words a(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx&Current)En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(YeW8 h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt M Rh Ev Fr Kb Fit64 At Here En)as(_&_&Gl).
pose proof(Ydb _ _ _ _(proj1 M)At)as C.
pose proof(YfyW x z ev rec Fr Current(Yfh8 x z args b ls rt o C En Body) (YfhC h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow))as End.
assert(Quiet:YeU(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(ret& ->).
pose proof(QzW.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En YeW9)as ->.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Site(Y8 _ _ _ _ At))as Hit.
split;[|exact End].
refine(Yifv bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Cover Room Bounds start en z ret M0(reached_child _ _ _ _ _ _ Hit(Qk2.call_child _ _ _ _ _ _ _ Here En))Order KeyGap ltac:(rewrite Gl;exact Sk)So _(Yvf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns x en eq_refl Rx)Body).
unfold YbC;rewrite Gl;exact(conj J Cap).
Qed.
End Driver.
End QcdB.
Module Qp5.
Import QcbL QhO QdN Qq1 QoF QqG Qoz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QeJ Qf3 Qas QaF FrameIterationWork Qa3 QaG QmE QaP QQ QaH Qb4 QJ Qaj QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qjx QcG QN Qa2 Qcp.
Import QpX QdL QcJ QfI Qn8 QgZ Qbp Qac QT Qq6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let L:=fun s=>G s/\Ycs s.
Definition Yik6(start s:state 64 HostMemory.HostMemory)lower:= (forall a b(op:word 8),reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye6 a op ->~Ylf op ->w2n op<>64 ->YIE(w2n op) ->~(w2n op=71/\Yny owns a) -> (forall ev,YF a ev ->YvA(w2w op)<=Ybw a ev 16/\(Ybw a ev 16=0 ->w2n op=71)) ->Yx a<>Yx s ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->Yiee bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s a op lower ->L a -> (List.In(w2n op)Yf2 ->forall wide:word 64->N->Prop,(wide=owns \/YQQ a(w2n op) \/List.In(w2n op)Ypd) -> (forall p len,owns p len ->wide p len) ->Y0t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide a op lower)).
Lemma YDX start s lower:mapped s ->Yik6 start s lower ->YLP bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s lower.
Proof.
intros M Supply a b op At Fetch No Ar Hash Cases Missing Ops Diff E Time Origin Live Writer wide Why Incl.
exact(handler_leaf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide a op lower(path_mapped _ _ _ _ M At)Writer(Supply a b op At Fetch No Ar Hash Cases Missing Ops Diff E Time Origin Live Writer wide Why Incl)).
Qed.
End Driver.
End Qp5.
Module Qp6.
Import Qb3 QY QcbL QhO QdN Qq1 QoF QqG Qoz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD QeJ Qf3 Qas Qdv QaF FrameIterationWork Qa3 QaG QmE QaP QQ QaH Qb4 QJ Qaj QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qjx QcG QN QG Qa2 Qcp.
Import QpX QdL QcJ QfI Qn8 QgZ Qbp QT Qq6 Qcj.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QhH Qzs Qyf QcdB Qp5 QcbL Qtw QG Qap Qab QcK.
Import SourceSemantics.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let L:=fun s=>G s/\Ycs s.
Definition Yik7(start s:state 64 HostMemory.HostMemory)lower:= (forall a b(op:word 8),reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye6 a op ->~Ylf op ->w2n op<>64 ->YIE(w2n op) ->~(w2n op=71/\Yny owns a) -> (forall ev,YF a ev ->YvA(w2w op)<=Ybw a ev 16/\(Ybw a ev 16=0 ->w2n op=71)) ->Yx a<>Yx s ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->Yiee bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s a op lower ->L a -> (List.In(w2n op)Yf2 ->w2n op<>93 ->forall wide:word 64->N->Prop,(wide=owns \/YQQ a(w2n op) \/List.In(w2n op)Ypd) -> (forall p len,owns p len ->wide p len) ->Y0t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide a op lower)).
Theorem YDZ input ctxt s0 k head lower stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start driver head ->bytes=w2n stop-w2n packet -> (forall b len,Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->w2n msg+176<=w2n packet ->YbW bs tx log bo arr floor -> (forall x,reached driver head Yce x ->YbC x log) ->Yik7 start head lower ->Yik6 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start head lower.
Proof.
intros D start M Root Size Base Room Bounds Journal Other a b op At Fetch No Ar Hash Cases Missing Ops Diff E Time Origin Live Writer wide Why Incl.
destruct(N.eq_dec(w2n op)93)as[Byte|Ne].
2:{ exact(Other a b op At Fetch No Ar Hash Cases Missing Ops Diff E Time Origin Live Writer Ne wide Why Incl). }
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site.
destruct Origin as(pre&Past&On&Cut&Same&Hist&_).
pose proof(Journal pre(Yck head pre Past))as Names.
assert(J:YbC a log)by(unfold YbC;rewrite(f_equal globals Same:globals a=globals pre);exact Names).
pose proof(proj1(proj1(proj1 Live)))as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfT input ctxt s0 k a bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(Yhm input ctxt s0 k a D Site)as(block&kb&Low&Al&B&Key&Hi).
rewrite Bs in B;injection B as<-.
destruct(Ykt input ctxt s0 k a _ _ D Site(reached_root _ _))as(bs0&B&K0).
rewrite Bs in B;injection B as<-.
assert(Lo:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof(YvM input ctxt s0 k a bs tx log D M Site Bs Ts(proj1 J)BT)as KeyGap.
unfold Y0t;rewrite Byte;cbn[Yii6];cbv zeta.
intros ls rt r z Enter Call Run Flow Cost(Reg&ev&rec&Fr&Small&Gap&Stack).
assert(Name:Ypj(strlit "op_tstore")=Yh guestFn_op_tstore)by(vm_compute;reflexivity).
rewrite Name in Call,Run.
unfold L,G in*;rewrite Size in Reg|-*.
destruct(Yik5 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide(fun p len R=>Incl p len(Base p len R))Room Bounds start _ z ev rec kb r M(reached_trans _ _ _ _ _ _ Site Call)Fr Gap Key Lo Hi KeyGap J K0 Order Stack Reg Run Flow)as(Result&End).
exact(conj Result(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Small(conj Gap End)))))).
Qed.
End Driver.
End Qp6.
Module QcdC.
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
Import QbOy QZ QT QU Qee Qap QbD QaV Qbo QQ Qbu Qbc QJ Qab QN QG Qar QbTB Qae Qad QbTE Qb1.
Import QbTA Qco BBCopy.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qac QcCX QI8 Qb5 Qev Qag QfB QbDq QeR Qb4 Qe9 QcXL QcSS QcG Q4X QazI Qcp Qau.
Local Example log_directory_checks:forallb(entry_ok(strlit "bal_accounts")Yht)(functions guestAst)=true/\ keeps_key(strlit "bal_accounts")Yht(Yh guestFn_op_log)=true/\ forallb(entry_ok(Yag false)Yht)(functions guestAst)=true/\ keeps_key(Yag false)Yht(Yh guestFn_op_log)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
  Section Log.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 F=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Theorem Yik8(start a t:state 64 F)ev rec l nt r:mapped start ->reached QG.entry_call start(Yh guestFn_op_log)a ->Ya a(strlit "ntopics")nt ->w2n nt<=4 ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YaE a ev rec ->YOq(Yj a)ev rec l ->YcG a ev rec ->Yl a ev 88=panSem.Word l ->Ykl a bs tx msg fence first ev ->Yad a ev ->YZ a ->YeD a ->YAP a dir(w2n tx) ->evaluate((Yh guestFn_op_log),a)=(r,t) ->Yah r ->G a ->G t/\Ycs t.
Proof.
intros M Site Nt Nb Fr Low Gap St Logs Full Slot Res Buf A Copy Limit Call Flow((Group&Catalog) &Links).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof Group as(hp&os&fs&wm&L).
change(YIA a bs tx msg fence first hp os fs wm owns)in L.
pose proof L as(H&Al&Max&BL&TL&MF&Fst&LimitHp&BG&TG&Block&Tx&Warm&Gr&ND&Bounds).
pose proof(Yhg7 a ev rec l bs tx msg fence first hp owns Full Slot Res Group H)as Storage.
set(Q:=fun c=>w2n c+8<=w2n tx \/YfPC a hp bs tx msg owns c)in*.
pose proof Storage as(data&count&cap&_&Hi&_&_&_&_&_&_&Cells).
assert(Below:forall c,Q c ->w2n c+8<=w2n hp)by(intros c W;exact(proj1(Cells c W))).
pose proof(proj1(proj1 St))as Ev.
destruct(Ywc a ev Buf A(Copy ev Ev))as(H32&G64&Gas&AlignLen&_).
assert(Aligned:YdU a ev)by(eexists;exact(conj H32 AlignLen)).
pose proof(YgDL start a ev rec l nt _ _ hp Q H Hi Below M Site Ma Fr Gap Nt Nb Ev A(Ybx a ev 16)G64 Gas)as Body.
assert(Lf:YaX r)by(destruct r;[exact Flow|contradiction Flow]).
assert(L0:Y75 a ev rec l a).
{ split;[exact(conj St Logs)|].
split;[exact Buf|split;[exact A|split;[intros c _;reflexivity|]]].
split;[exact(conj St Aligned)|apply N.le_refl]. }
assert(Init:log_guard a ev rec l(w2n hp)Q a).
{ split;[exact L0|split;[reflexivity|split;[reflexivity|split;[intros;reflexivity|split;[intros;reflexivity|]]]]].
exists hp;split;[lia|]. split;[apply YgDB|exact Storage]. }
destruct(Body a r t(reached_root _ _)Init Call Lf)as(((Sz&_) &_&Arena&_) &Bs&Ts&Keep&High&top&Le&_&_&_&_&Pt&Lim&_).
destruct Arena as(v&fp&sp& (Hh&_) &_&_&_&_&_&Align&_).
unfold Yn in Pt;rewrite Hh in Pt;injection Pt as<-.
pose proof(proj1 Sz)as Stack.
assert(Span:w2n hp<=w2n v<=w2n Yy)by exact(conj Le Lim).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
assert(Cold:forall c,Yi1 bs tx msg(os++fs)c ->memory t c=memory a c).
{ intros c C;apply Keep;right;exists os,fs,wm;do 4(split;[assumption|]).
destruct C as[B|[T|[Msg|(i&b&n0&I&Seg&Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists i,b,n0;split;[apply in_or_app;now left|auto]. }
split;[|exists ev,rec;auto].
split.
- split.
+apply(YexI a t bs tx msg fence first hp v _ Group H Hh Align Span Bs Ts Dom Byte).
intros o f w O F0 W G0 c C;apply Keep;right;exists o,f,w;auto.
+destruct Limit as(h&parts&records&zones&D&Read).
assert(h=hp)by(pose proof(proj1 D)as P;unfold Yn in H,P;rewrite H in P;now injection P).
subst h.
pose proof Catalog as(q&ps&rs&zs&old&fresh&ix&PtrQ&_&_&_&_&_&_&Name&_&_&Ready&_).
assert(q=hp)by(unfold Yn in H,PtrQ;rewrite H in PtrQ;now injection PtrQ).
subst q.
destruct log_directory_checks as(C&K&I&J).
refine(YiZc a t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp v os fs wm(w2n tx)parts records zones ix Ma Catalog L Cold Hh(proj1 Span) (Yao _ _ C((Yh guestFn_op_log),a)(proj1 Ma)K _ _ Call) (Yao _ _ I((Yh guestFn_op_log),a)(proj1 Ma)J _ _ Call)Dom Byte(ex_intro _ hp(conj D(conj Read(conj Name Ready))))_).
intros b len P c Cell;apply Keep;left.
assert(Fit:w2n b+len<=w2n tx)by(destruct P as[P|P];[exact(proj1 Read b len P)|exact(proj2 Read ix Name Ready b len P)]).
unfold YD in Cell;lia.
- exact(YiMz a t bs tx msg fence first hp v os fs wm owns L Cold Hh(proj1 Span) (eq_trans Bs BG)(eq_trans Ts TG)Dom Byte Links).
Qed.
End Log.
End QcdC.
Module QcdD.
Import QY QeY QU QT QfB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdN BBCopy Qp2 QZ Qgp QaF QbJ QbD QQ Qbu Qac QCW QJ Qab QcKu Q5b Qk4 QIa QN QG Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbOy Qp2 QcE QcK Qb1 Qap Qe9 Qtx QcdC QcbL.
Import lemmas.
Import asm.
Import list.
Import extra.
Lemma Yik9(a:S) (op:word 8)ls rt:mapped a ->160<=w2n op<=164 ->let s:=Ya2 a(w2w op)in QJ.entry_call s(strlit "op_log") [panLang.Op asm.Sub[Var Local(strlit "op");panLang.Const(n2w 160)]] (Yh guestFn_op_log)ls rt ->exists nt,Ya(set_locals ls(dec_clock s))(strlit "ntopics")nt/\w2n nt<=4.
Proof.
intros M Range s(vs&Args&Code&_).
assert(Op:Ya s(strlit "op")(n2w(w2n op)))by reflexivity.
set(args:=([panLang.Op asm.Sub[Var Local(strlit "op");panLang.Const(n2w 160)]]:list(exp 64))).
set(topics:=(n2w(w2n op)-n2w 160:word 64)%w).
assert(Tval:w2n topics=(w2n op)-160).
{ unfold topics;rewrite word_sub_w2n;[rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);reflexivity|].
apply WORD_LS;change(160<=w2n(n2w(w2n op):word 64));rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(A:extra.OPT_MMAP(eval s)args=Some[ValWord topics])by(unfold args;cbn[eval extra.OPT_MMAP];rewrite Op;reflexivity).
set(bound:=(FEMPTY|+ (strlit "ntopics",ValWord topics)) :fmap mlstring(panSem.v 64)).
assert(Look:lookup_code Yi(strlit "op_log")[ValWord topics]=Some((Yh guestFn_op_log),(bound,One))).
{ assert(Fn:FLOOKUP Yi(strlit "op_log")=Some([(strlit "ntopics",One)],((Yh guestFn_op_log),One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite Fn;assert(B:bool_decide(list.LIST_REL(fun vs:mlstring*shape=>eq(snd vs) ∘ shape_of) [(strlit "ntopics",One)] [ValWord topics])=true)by(apply bool_decide_spec;constructor;[reflexivity|constructor]);rewrite B;reflexivity. }
change(extra.OPT_MMAP(eval s)args=Some vs)in Args;rewrite A in Args;injection Args as<-.
assert(Cs:code s=Yi)by exact(proj1 M). rewrite Cs,Look in Code;injection Code as<- <-.
exists topics;split;[reflexivity|rewrite Tval;lia].
Qed.
Theorem YikA(start pre a:S)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns(op:word 8)lower:mapped start ->reached QG.entry_call start Yz a ->List.In(w2n op)Yoi ->Yj a=Yj pre ->Yb4 start pre ->Yv2 start pre ->YtB pre msg ->Ytn pre bs tx msg fence first ->YZ pre ->YeD a ->YAP pre dir(w2n tx) ->Y0t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower.
Proof.
intros M Site In Same(ev&rec&tail&root&stack&X&Nest&Spill&_&_&Buf&_)Full Floor Own Arena Copy Limit.
assert(Chain:YaC pre ev rec tail)by exact(conj(proj1(proj1 X))(conj(proj1(proj2(proj1 X)))Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&Inv) &_).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcS pre ev rec X)as Low.
pose proof(proj2(Ygt start pre bs tx msg fence first Full Floor Own)ev rec tail Chain ev rec(or_introl eq_refl))as Res.
assert(Range:160<=w2n op<=164)by(generalize In;generalize(w2n op);clear;intros v H;cbn in H;lia).
assert(Name:Yii6(w2n op)=(strlit "op_log", [panLang.Op asm.Sub[Var Local(strlit "op");panLang.Const(n2w 160)]])).
{ destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity. }
unfold Y0t;rewrite Name;cbv zeta.
intros ls rt r z Entry Call Run Flow Cost(Reg&_).
assert(Body:Ypj(strlit "op_log")=Yh guestFn_op_log)by(vm_compute;reflexivity).
rewrite Body in Entry,Call,Run.
destruct(Yik9 a op ls rt(path_mapped _ _ _ _ M Site)Range Entry)as(nt&Nt&Small).
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Eq:Yj en=Yj pre)by exact Same.
refine(Yik8 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start en z ev rec l nt r M(reached_trans _ _ _ _ _ _ Site Call)Nt Small Fr Low Gap _ _ _ _(Yta pre en bs tx msg fence first ev Eq Res)_ _ Copy(Yti pre en dir _ Eq Limit)Run Flow Reg).
- change(YaE(Yj en)ev rec);now rewrite Eq.
- rewrite Eq;exact(Yfzy pre ev rec tail l Fr Inv).
- change(QfB.YcG(Yj en)ev rec);rewrite Eq;exact(proj1(proj1(proj2 Inv))).
- change(Yl(Yj en)ev 88=panSem.Word l);rewrite Eq;exact(proj2(proj2(proj2 Inv))).
- change(Yad(Yj en)ev);now rewrite Eq.
- change(YZ(Yj en));now rewrite Eq.
Qed.
End QcdD.
Module Qp7.
Import QkD Qp6 QcdD Qcc Qaw Qai QY QcbL QhO QdN Qq1 QoF QqG Qoz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QeJ Qf3 Qas QaF FrameIterationWork Qa3 QaG QmE QaP QQ QaH Qai Qb4 QJ Qaj QnZ Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qjx QcG QN QG Qa2 Qcp.
Import QpX QdL QcJ QfI Qn8 QgZ Qbp QT Qq6 Qcj.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcdB Qp5 QcbL QG Qap Qab QcK.
Import SourceSemantics.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let L:=fun s=>G s/\Ycs s.
Definition YikB(start s:state 64 HostMemory.HostMemory)lower:= (forall a b(op:word 8),reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye6 a op ->~Ylf op ->w2n op<>64 ->YIE(w2n op) ->~(w2n op=71/\Yny owns a) -> (forall ev,YF a ev ->YvA(w2w op)<=Ybw a ev 16/\(Ybw a ev 16=0 ->w2n op=71)) ->Yx a<>Yx s ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->Yiee bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start s a op lower ->L a -> (List.In(w2n op)Yf2 ->w2n op<>93 ->~List.In(w2n op)Yoi ->forall wide:word 64->N->Prop,(wide=owns \/YQQ a(w2n op) \/List.In(w2n op)Ypd) -> (forall p len,owns p len ->wide p len) ->Y0t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide a op lower)).
Theorem YDY input ctxt s0 k head lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start driver head ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YikB start head lower ->Yik7 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns start head lower.
Proof.
intros D start M Root U P Other a b op At Fetch No Ar Hash Cases Missing Ops Diff E Time Origin Live Writer Ne wide Why Incl.
destruct(classic(List.In(w2n op)Yoi))as[InLog|Outside].
2:{ exact(Other a b op At Fetch No Ar Hash Cases Missing Ops Diff E Time Origin Live Writer Ne Outside wide Why Incl). }
destruct Origin as(pre&Past&On&Cut&Same&Hist& ((Bank&_) & (Full&Floors&Owner&_) &_) &_&Copy&Limit&_).
pose proof(Yme start pre Yce lower M(Qaw.Yaa guestAst _ s0 D)U P eq_refl(reached_trans _ _ _ _ _ _ Root(Yck head pre Past))ltac:(lia))as Arena.
exact(YikA start pre a bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide op lower M(reached_trans _ _ _ _ _ _ Root At)InLog Same Bank Full Floors Owner Arena(Copy(or_intror InLog)) (Y7j _ _ _ _ _ Limit)).
Qed.
End Driver.
End Qp7.
